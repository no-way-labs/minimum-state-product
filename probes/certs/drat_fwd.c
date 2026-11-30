/*
 * drat_fwd.c: small forward checker for DRAT refutations in the binary
 * format (as written by kissat and cadical).
 *
 * This is NOT an established tool.  It was written for this directory
 * because no DRAT checker (drat-trim, dpr-trim, cake_lpr, gratchk) is
 * installed or available as a Homebrew formula.  It is independent of the
 * SAT solvers and deliberately simple: every lemma of the proof is checked
 * in order, none is skipped.
 *
 * State: a set of active clauses, and a set of literals that are true
 * "at top level" (derived by unit propagation, kept for ever).
 *
 *   a C  The lemma C is accepted if
 *          (1) C contains a literal that is true at top level, or C is a
 *              tautology, or
 *          (2) RUP: assigning all literals of C false and running unit
 *              propagation over the active clauses gives a conflict, or
 *          (3) RAT on the first literal p of C: p is not false at top
 *              level, and for every active clause D containing -p the
 *              resolvent C + (D minus -p) passes (1) or (2).
 *        An accepted lemma becomes an active clause.  If it is unit under
 *        the top-level assignment, its literal becomes true at top level
 *        and unit propagation runs; a conflict there, or an empty lemma,
 *        means that the empty clause is derived: the formula is refuted.
 *   d C  One active clause with exactly the literals of C is removed.
 *        Top-level literals are never retracted (the usual treatment of
 *        unit deletions), deletions of clauses with fewer than two
 *        literals are ignored, and a deletion that matches no active
 *        clause is counted and ignored.
 *
 * Soundness.  Let F be the active clauses together with one unit clause
 * for each top-level literal.  Steps (1), (2) add a clause implied by F,
 * step (3) adds a clause whose addition preserves satisfiability of F
 * (resolution asymmetric tautology; the unit clauses of F are covered by
 * the test "p is not false at top level" and by scanning all active
 * clauses), top-level propagation adds implied units, and deletions only
 * remove clauses.  So if the input formula is satisfiable, F stays
 * satisfiable, and the empty clause is never derived.
 *
 * Memory: deleted clauses are removed from the clause store when they
 * occupy more than half of it, so the store stays proportional to the
 * number of active clauses.
 *
 * Usage: drat_fwd FILE.cnf FILE.drat
 * Prints statistics and "s VERIFIED" (exit 0) or "s NOT VERIFIED" (exit 1).
 */
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define NEG(l) ((l) ^ 1)
#define HDR 4 /* size, deleted flag, hash chain next, hash */
#define HBITS 20

static int maxvar = 0;
static signed char *val; /* per literal 2*v+s: 1 true, -1 false, 0 unassigned */
static int **watch, *wsize, *wcap;
static unsigned *mark, stamp = 0;
static int *trail, tsize = 0, qhead = 0, top = 0;
static int *arena;
static long asize = 0, acap = 0, dead_ints = 0;
static int htab[1 << HBITS];
static int refuted = 0;
static unsigned long long nlemma = 0, nrat = 0, nratcand = 0, ndel = 0, nmissing = 0,
                          nignored = 0, nprop = 0, ncompact = 0;

static void die(const char *msg)
{
    fprintf(stderr, "drat_fwd: %s\n", msg);
    printf("s NOT VERIFIED\n");
    exit(2);
}

static void ensure_var(int v)
{
    int old = maxvar, i;
    if (v <= maxvar) return;
    if (v > (1 << 28)) die("variable index too large");
    maxvar = v > 2 * maxvar ? v : 2 * maxvar;
    val = realloc(val, 2 * (size_t)(maxvar + 1));
    watch = realloc(watch, 2 * (size_t)(maxvar + 1) * sizeof *watch);
    wsize = realloc(wsize, 2 * (size_t)(maxvar + 1) * sizeof *wsize);
    wcap = realloc(wcap, 2 * (size_t)(maxvar + 1) * sizeof *wcap);
    mark = realloc(mark, 2 * (size_t)(maxvar + 1) * sizeof *mark);
    trail = realloc(trail, (size_t)(maxvar + 1) * sizeof *trail);
    if (!val || !watch || !wsize || !wcap || !mark || !trail) die("out of memory");
    for (i = old ? 2 * (old + 1) : 0; i < 2 * (maxvar + 1); i++) {
        val[i] = 0;
        watch[i] = NULL;
        wsize[i] = wcap[i] = 0;
        mark[i] = 0;
    }
}

static void push_watch(int lit, int o)
{
    if (wsize[lit] == wcap[lit]) {
        wcap[lit] = wcap[lit] ? 2 * wcap[lit] : 4;
        watch[lit] = realloc(watch[lit], (size_t)wcap[lit] * sizeof(int));
        if (!watch[lit]) die("out of memory");
    }
    watch[lit][wsize[lit]++] = o;
}

static void assign(int lit)
{
    val[lit] = 1;
    val[NEG(lit)] = -1;
    trail[tsize++] = lit;
}

static void backtrack(void)
{
    while (tsize > top) {
        int l = trail[--tsize];
        val[l] = val[NEG(l)] = 0;
    }
    qhead = top;
}

/* unit propagation; returns 1 on conflict */
static int propagate(void)
{
    while (qhead < tsize) {
        int p = trail[qhead++], f = NEG(p), i, j = 0, k, n = wsize[f];
        int *ws = watch[f];
        nprop++;
        for (i = 0; i < n; i++) {
            int o = ws[i], *L = arena + o + HDR, sz = arena[o], found = 0;
            if (arena[o + 1]) continue; /* deleted: drop the watcher */
            if (L[0] == f) {
                L[0] = L[1];
                L[1] = f;
            }
            if (L[1] != f) continue; /* stale watcher */
            if (val[L[0]] > 0) {
                ws[j++] = o;
                continue;
            }
            for (k = 2; k < sz; k++)
                if (val[L[k]] >= 0) {
                    L[1] = L[k];
                    L[k] = f;
                    push_watch(L[1], o);
                    found = 1;
                    break;
                }
            if (found) continue;
            ws[j++] = o;
            if (val[L[0]] < 0) { /* conflict */
                for (i++; i < n; i++) ws[j++] = ws[i];
                wsize[f] = j;
                qhead = tsize;
                return 1;
            }
            assign(L[0]);
        }
        wsize[f] = j;
    }
    return 0;
}

static unsigned hash_lits(const int *c, int n)
{
    unsigned s = 0, x = 0, p = 1;
    int i;
    for (i = 0; i < n; i++) {
        unsigned l = (unsigned)c[i];
        s += l * 2654435761u;
        x ^= l * 40503u + 0x9e3779b9u;
        p *= 2u * l + 1u;
    }
    return (s ^ (x << 7) ^ (p * 0x85ebca6bu)) + (unsigned)n;
}

/* store an accepted clause and update the top-level state */
static void add_clause(const int *c, int n)
{
    int o, i, nf = 0, t, *L;
    unsigned h = hash_lits(c, n);
    if (asize > INT_MAX - HDR - n - 1) die("clause arena overflow");
    if (asize + HDR + n > acap) {
        acap = acap ? 2 * acap : (1L << 20);
        while (asize + HDR + n > acap) acap *= 2;
        arena = realloc(arena, (size_t)acap * sizeof(int));
        if (!arena) die("out of memory");
    }
    o = (int)asize;
    asize += HDR + n;
    arena[o] = n;
    arena[o + 1] = 0;
    arena[o + 2] = htab[h >> (32 - HBITS)];
    arena[o + 3] = (int)h;
    htab[h >> (32 - HBITS)] = o;
    L = arena + o + HDR;
    for (i = 0; i < n; i++) L[i] = c[i];
    for (i = 0; i < n; i++)
        if (val[L[i]] >= 0) {
            t = L[nf];
            L[nf] = L[i];
            L[i] = t;
            nf++;
        }
    for (i = 0; i < nf; i++)
        if (val[L[i]] > 0) {
            t = L[0];
            L[0] = L[i];
            L[i] = t;
            break;
        }
    if (n >= 2) {
        push_watch(L[0], o);
        push_watch(L[1], o);
    }
    if (nf == 0) {
        refuted = 1;
        return;
    }
    if (val[L[0]] > 0) return;
    if (nf == 1) {
        assign(L[0]);
        if (propagate()) {
            refuted = 1;
            return;
        }
        top = tsize;
        qhead = tsize;
    }
}

static void delete_clause(const int *c, int n)
{
    unsigned h = hash_lits(c, n);
    int *prev = &htab[h >> (32 - HBITS)], o, i;
    if (n < 2) {
        nignored++;
        return;
    }
    stamp++;
    for (i = 0; i < n; i++) mark[c[i]] = stamp;
    for (o = *prev; o >= 0; prev = &arena[o + 2], o = *prev) {
        int same = arena[o] == n && arena[o + 3] == (int)h;
        for (i = 0; same && i < n; i++)
            if (mark[arena[o + HDR + i]] != stamp) same = 0;
        if (same) {
            *prev = arena[o + 2];
            arena[o + 1] = 1;
            dead_ints += HDR + n;
            ndel++;
            return;
        }
    }
    nmissing++;
}

/*
 * Remove the deleted clauses from the store.  Called between proof steps,
 * when no temporary assignment exists.  The watched literals of a clause
 * are always its first two literals, so the watch lists and the hash
 * chains are rebuilt from the clauses.
 */
static void compact(void)
{
    long o, w = 0, next;
    int i;
    for (i = 0; i < 2 * (maxvar + 1); i++) wsize[i] = 0;
    for (i = 0; i < (1 << HBITS); i++) htab[i] = -1;
    for (o = 0; o < asize; o = next) {
        int sz = arena[o], dead = arena[o + 1];
        next = o + HDR + sz;
        if (dead) continue;
        if (w != o) memmove(arena + w, arena + o, (size_t)(HDR + sz) * sizeof(int));
        {
            unsigned h = (unsigned)arena[w + 3];
            arena[w + 2] = htab[h >> (32 - HBITS)];
            htab[h >> (32 - HBITS)] = (int)w;
        }
        if (sz >= 2) {
            push_watch(arena[w + HDR], (int)w);
            push_watch(arena[w + HDR + 1], (int)w);
        }
        w += HDR + sz;
    }
    asize = w;
    dead_ints = 0;
    ncompact++;
}

/* 1 if the clause is satisfied at top level or has the RUP property */
static int check_rup(const int *c, int n)
{
    int i, conflict;
    for (i = 0; i < n; i++)
        if (val[c[i]] > 0) return 1;
    for (i = 0; i < n; i++)
        if (val[c[i]] == 0) assign(NEG(c[i]));
    conflict = propagate();
    backtrack();
    return conflict;
}

static int check_rat(const int *c, int n, int pivot)
{
    long o;
    int i;
    if (n == 0 || val[pivot] < 0) return 0;
    for (o = 0; o < asize; o += HDR + arena[o]) {
        int sz = arena[o], has = 0, sat = 0, conflict;
        if (arena[o + 1]) continue;
        for (i = 0; i < sz; i++)
            if (arena[o + HDR + i] == NEG(pivot)) has = 1;
        if (!has) continue;
        nratcand++;
        for (i = 0; i < n; i++)
            if (val[c[i]] == 0) assign(NEG(c[i]));
        for (i = 0; i < sz && !sat; i++) {
            int d = arena[o + HDR + i];
            if (d == NEG(pivot)) continue;
            if (val[d] > 0) sat = 1; /* resolvent satisfied or tautological */
            else if (val[d] == 0) assign(NEG(d));
        }
        conflict = sat ? 1 : propagate();
        backtrack();
        if (!conflict) return 0;
    }
    return 1;
}

/* remove repeated literals; returns 1 if the clause is a tautology */
static int normalise(int *c, int *n)
{
    int i, k = 0, taut = 0;
    stamp++;
    for (i = 0; i < *n; i++) {
        if (mark[c[i]] == stamp) continue;
        if (mark[NEG(c[i])] == stamp) taut = 1;
        mark[c[i]] = stamp;
        c[k++] = c[i];
    }
    *n = k;
    return taut;
}

static int *buf;
static int bufcap = 0;

static void buf_push(int *n, int lit)
{
    if (*n == bufcap) {
        bufcap = bufcap ? 2 * bufcap : 1024;
        buf = realloc(buf, (size_t)bufcap * sizeof(int));
        if (!buf) die("out of memory");
    }
    buf[(*n)++] = lit;
}

static void read_cnf(const char *path)
{
    FILE *f = fopen(path, "r");
    int ch, n = 0, nv = 0, nc = 0, seen = 0, x;
    if (!f) die("cannot open the CNF file");
    for (;;) {
        ch = getc(f);
        if (ch == EOF) break;
        if (ch == 'c') {
            while ((ch = getc(f)) != EOF && ch != '\n') {}
            continue;
        }
        if (ch == 'p') {
            if (fscanf(f, " cnf %d %d", &nv, &nc) != 2) die("bad DIMACS header");
            ensure_var(nv > 0 ? nv : 1);
            continue;
        }
        if (ch == ' ' || ch == '\n' || ch == '\t' || ch == '\r') continue;
        ungetc(ch, f);
        if (fscanf(f, "%d", &x) != 1) die("bad DIMACS token");
        if (x == 0) {
            if (!normalise(buf, &n) && !refuted) add_clause(buf, n);
            seen++;
            n = 0;
        } else {
            int v = x < 0 ? -x : x;
            ensure_var(v);
            buf_push(&n, 2 * v + (x < 0));
        }
    }
    fclose(f);
    if (n) die("last clause not terminated");
    if (seen != nc) die("clause count differs from the DIMACS header");
    printf("c formula: %d variables, %d clauses\n", nv, nc);
}

int main(int argc, char **argv)
{
    FILE *pf;
    int op, n, pivot, taut, i;
    double t0 = (double)clock() / CLOCKS_PER_SEC;
    if (argc != 3) {
        fprintf(stderr, "usage: drat_fwd FILE.cnf FILE.drat\n");
        return 2;
    }
    for (i = 0; i < (1 << HBITS); i++) htab[i] = -1;
    ensure_var(1);
    bufcap = 1024; /* allocate the literal buffer */
    buf = malloc((size_t)bufcap * sizeof(int));
    if (!buf) die("out of memory");
    read_cnf(argv[1]);
    pf = fopen(argv[2], "rb");
    if (!pf) die("cannot open the proof file");
    while (!refuted && (op = getc(pf)) != EOF) {
        if (op != 'a' && op != 'd') die("not a binary DRAT proof (step does not start with 'a' or 'd')");
        n = 0;
        for (;;) {
            unsigned u = 0;
            int shift = 0, ch;
            for (;;) {
                ch = getc(pf);
                if (ch == EOF) die("proof ends inside a step");
                u |= (unsigned)(ch & 0x7f) << shift;
                if (!(ch & 0x80)) break;
                shift += 7;
                if (shift > 28) die("literal too large in the proof");
            }
            if (u == 0) break;
            if (u < 2) die("bad literal in the proof");
            ensure_var((int)(u >> 1));
            buf_push(&n, (int)u);
        }
        pivot = n ? buf[0] : 0;
        taut = normalise(buf, &n);
        if (op == 'd') {
            delete_clause(buf, n);
            if (dead_ints > (1L << 20) && dead_ints > asize / 2) compact();
            continue;
        }
        nlemma++;
        if (!taut && !check_rup(buf, n)) {
            if (!check_rat(buf, n, pivot)) {
                printf("c lemma %llu is neither RUP nor RAT\n", nlemma);
                printf("s NOT VERIFIED\n");
                return 1;
            }
            nrat++;
        }
        if (!taut) add_clause(buf, n);
    }
    fclose(pf);
    printf("c lemmas checked: %llu (RAT: %llu, RAT candidates: %llu)\n", nlemma, nrat, nratcand);
    printf("c deletions applied: %llu, ignored (fewer than 2 literals): %llu, without a match: %llu\n",
           ndel, nignored, nmissing);
    printf("c propagations: %llu, compactions: %llu, cpu: %.2f s\n", nprop, ncompact,
           (double)clock() / CLOCKS_PER_SEC - t0);
    if (refuted) {
        printf("s VERIFIED\n");
        return 0;
    }
    printf("c the empty clause was not derived\n");
    printf("s NOT VERIFIED\n");
    return 1;
}
