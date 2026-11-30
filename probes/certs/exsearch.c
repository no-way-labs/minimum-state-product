/*
 * exsearch.c: exhaustive search for valid systems on a state vector,
 * straight from the definition.  No SAT solver and no encoding.
 *
 * Definition (same as defcheck.py).  Ring of n sites, site i has m[i] >= 2
 * states and a rule f_i(left, self, right) -> new self.  A site is
 * privileged at a configuration when its rule changes its value.  The
 * configuration graph has one edge for each privileged site of each
 * configuration.  The system is valid when the graph has no sink and
 * exactly one directed cycle, and every site fires on that cycle.
 *
 * Search.  Depth-first over the rule entries (i, a, x, b), one entry per
 * level, all m[i] values tried.  The "definite graph" of a partial
 * assignment has the edges of the assigned entries.  A branch is cut when
 * no completion can be valid:
 *   P1  the definite graph has two or more directed cycles
 *       (completing the tables only adds edges);
 *   P2  some configuration has all its entries assigned and no edge (sink);
 *   P3  the definite graph has a directed cycle and one of its
 *       configurations has two definite edges.  (In a valid system the
 *       cycle is the only one, and a second edge at a cycle configuration
 *       leads, as there is no sink, back to the cycle: a second cycle.)
 *   P5  the definite graph has a directed cycle on which some site never
 *       fires (that cycle is the only cycle of every valid completion).
 * With --noprune no branch is cut: every total rule family is generated
 * and checked.  With --base only systems whose cycle contains the
 * configuration 0^n are searched for (see README for the justification);
 * then additionally a branch is cut when the definite cycle misses 0^n or
 * when a configuration reached from 0^n by definite edges has two definite
 * edges.
 *
 * Every total assignment that is reached is checked by full_check(), which
 * shares no code with the pruning: it rebuilds the graph, computes strongly
 * connected components (Tarjan) and, for at most 16 configurations, also
 * counts directed cycles by plain enumeration.  The program aborts if
 * full_check() and the peeling classification used for pruning disagree.
 *
 * Usage: exsearch [--all] [--noprune] [--base] [--maxsec S] [--list FILE]
 *                 [--fix i,a,x,b,y]... m0,m1,...,m(n-1)
 * Output: RESULT VALID|NONE|TIMEOUT ... and, if found, SYSTEM <tables>
 * (per site the outputs f_i(a,x,b) in lexicographic (a,x,b) order).
 * Exit status: 10 valid system found, 20 none exists, 0 time limit.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXN 6
#define MAXP 128
#define MAXE 2048
#define MAXIN 64

static int n, m[MAXN], w[MAXN], P;
static int dig[MAXP][MAXN];
static int nent, ebase[MAXN];
static int ent_site[MAXE];
static int ent_of[MAXP][MAXN];
static int out[MAXE];

static int opt_prune = 1, opt_base = 0, opt_all = 0;
static double maxsec = 0.0;
static FILE *listf = NULL;
static unsigned long long nodes = 0, leaves = 0, nvalid = 0;
static int stop = 0, timed_out = 0, have_first = 0;
static int first[MAXE];

/* definite graph of the current partial assignment */
static int nsucc[MAXP], succ[MAXP][MAXN], ssite[MAXP][MAXN];

static double cpu(void) { return (double)clock() / CLOCKS_PER_SEC; }

static void die(const char *msg)
{
    fprintf(stderr, "exsearch: %s\n", msg);
    exit(3);
}

static void setup(void)
{
    int i, c, a, x, b, tot = 0;
    if (n < 3 || n > MAXN) die("need 3 to 6 sites");
    w[0] = 1;
    for (i = 0; i < n; i++) {
        if (m[i] < 2 || m[i] > 9) die("need 2 to 9 states per site");
        if (i) w[i] = w[i - 1] * m[i - 1];
        tot += m[i] - 1;
    }
    if (tot > MAXIN) die("too many states");
    if ((long)w[n - 1] * m[n - 1] > MAXP) die("too many configurations");
    P = w[n - 1] * m[n - 1];
    for (c = 0; c < P; c++)
        for (i = 0; i < n; i++) dig[c][i] = (c / w[i]) % m[i];
    nent = 0;
    for (i = 0; i < n; i++) {
        int l = m[(i + n - 1) % n], r = m[(i + 1) % n];
        ebase[i] = nent;
        if (nent + l * m[i] * r > MAXE) die("too many rule entries");
        for (a = 0; a < l; a++)
            for (x = 0; x < m[i]; x++)
                for (b = 0; b < r; b++) ent_site[nent++] = i;
    }
    for (c = 0; c < P; c++)
        for (i = 0; i < n; i++) {
            a = dig[c][(i + n - 1) % n];
            x = dig[c][i];
            b = dig[c][(i + 1) % n];
            ent_of[c][i] = ebase[i] + (a * m[i] + x) * m[(i + 1) % n] + b;
        }
    for (i = 0; i < nent; i++) out[i] = -1;
}

static void build_definite(void)
{
    int c, i, y;
    for (c = 0; c < P; c++) {
        nsucc[c] = 0;
        for (i = 0; i < n; i++) {
            y = out[ent_of[c][i]];
            if (y >= 0 && y != dig[c][i]) {
                succ[c][nsucc[c]] = c + (y - dig[c][i]) * w[i];
                ssite[c][nsucc[c]] = i;
                nsucc[c]++;
            }
        }
    }
}

static int complete(int c)
{
    int i;
    for (i = 0; i < n; i++)
        if (out[ent_of[c][i]] < 0) return 0;
    return 1;
}

/*
 * Directed cycles of the definite graph by peeling: delete, until nothing
 * changes, every vertex without incoming or without outgoing edge among
 * the remaining ones.  cyc = 0: no cycle; 1: exactly one; 2: two or more.
 * For cyc == 1: len = its length, fair = every site fires on it, deg1 =
 * each of its configurations has exactly one definite edge, has0 = it
 * contains configuration 0.
 */
typedef struct { int cyc, len, fair, deg1, has0; } Cls;

static Cls classify(void)
{
    static int indeg[MAXP], outdeg[MAXP], alive[MAXP], stk[MAXP];
    static int npred[MAXP], pred[MAXP][MAXIN];
    Cls r = {0, 0, 0, 0, 0};
    int c, k, sp = 0, v, t, kcount = 0, start = -1, sites = 0, len = 0;
    for (c = 0; c < P; c++) {
        indeg[c] = 0;
        npred[c] = 0;
        alive[c] = 1;
        outdeg[c] = nsucc[c];
    }
    for (c = 0; c < P; c++)
        for (k = 0; k < nsucc[c]; k++) {
            t = succ[c][k];
            indeg[t]++;
            pred[t][npred[t]++] = c;
        }
    for (c = 0; c < P; c++)
        if (indeg[c] == 0 || outdeg[c] == 0) {
            alive[c] = 0;
            stk[sp++] = c;
        }
    while (sp) {
        v = stk[--sp];
        for (k = 0; k < nsucc[v]; k++) {
            t = succ[v][k];
            if (alive[t] && --indeg[t] == 0) {
                alive[t] = 0;
                stk[sp++] = t;
            }
        }
        for (k = 0; k < npred[v]; k++) {
            t = pred[v][k];
            if (alive[t] && --outdeg[t] == 0) {
                alive[t] = 0;
                stk[sp++] = t;
            }
        }
    }
    for (c = 0; c < P; c++)
        if (alive[c]) {
            kcount++;
            if (start < 0) start = c;
            if (outdeg[c] != 1) {
                r.cyc = 2;
                return r;
            }
        }
    if (kcount == 0) return r;
    r.deg1 = 1;
    v = start;
    do {
        t = -1;
        for (k = 0; k < nsucc[v]; k++)
            if (alive[succ[v][k]]) {
                t = succ[v][k];
                sites |= 1 << ssite[v][k];
            }
        if (t < 0) die("internal error in classify");
        if (nsucc[v] != 1) r.deg1 = 0;
        if (v == 0) r.has0 = 1;
        v = t;
        len++;
    } while (v != start && len <= P);
    if (len != kcount) {
        r.cyc = 2;
        return r;
    }
    r.cyc = 1;
    r.len = len;
    r.fair = (sites == (1 << n) - 1);
    return r;
}

/* 1 if the current partial assignment may still have a valid completion */
static int state_ok(void)
{
    int c, step;
    Cls k;
    build_definite();
    for (c = 0; c < P; c++)
        if (nsucc[c] == 0 && complete(c)) return 0;             /* P2 */
    k = classify();
    if (k.cyc >= 2) return 0;                                   /* P1 */
    if (k.cyc == 1) {
        if (!k.deg1) return 0;                                  /* P3 */
        if (!k.fair) return 0;                                  /* P5 */
        if (opt_base && !k.has0) return 0;
    }
    if (opt_base) {
        c = 0;
        for (step = 0; step <= P; step++) {
            if (nsucc[c] >= 2) return 0;
            if (nsucc[c] == 0) break;
            c = succ[c][0];
            if (c == 0) break;
        }
    }
    return 1;
}

/* ---- full check of a total assignment, independent of the code above ---- */

static int fs_n[MAXP], fs_to[MAXP][MAXN], fs_site[MAXP][MAXN];
static int tj_idx[MAXP], tj_low[MAXP], tj_on[MAXP], tj_stk[MAXP];
static int tj_sp, tj_cnt, comp[MAXP], ncomp, csize[MAXP];
static int naive_cnt;

static void tarjan(int v)
{
    int k, t;
    tj_idx[v] = tj_low[v] = ++tj_cnt;
    tj_stk[tj_sp++] = v;
    tj_on[v] = 1;
    for (k = 0; k < fs_n[v]; k++) {
        t = fs_to[v][k];
        if (!tj_idx[t]) {
            tarjan(t);
            if (tj_low[t] < tj_low[v]) tj_low[v] = tj_low[t];
        } else if (tj_on[t] && tj_idx[t] < tj_low[v]) {
            tj_low[v] = tj_idx[t];
        }
    }
    if (tj_low[v] == tj_idx[v]) {
        do {
            t = tj_stk[--tj_sp];
            tj_on[t] = 0;
            comp[t] = ncomp;
            csize[ncomp]++;
        } while (t != v);
        ncomp++;
    }
}

/* directed cycles whose least vertex is s, by enumeration of simple paths */
static void naive(int s, int v, unsigned visited)
{
    int k, t;
    for (k = 0; k < fs_n[v] && naive_cnt < 2; k++) {
        t = fs_to[v][k];
        if (t == s)
            naive_cnt++;
        else if (t > s && !((visited >> t) & 1u))
            naive(s, t, visited | (1u << t));
    }
}

static int full_check(int *has0)
{
    int c, i, k, y, sink = 0, nbig = 0, big = -1, one = 0, fair = 0;
    for (c = 0; c < P; c++) {
        fs_n[c] = 0;
        for (i = 0; i < n; i++) {
            y = out[ent_of[c][i]];
            if (y < 0 || y >= m[i]) die("internal error: bad entry at a leaf");
            if (y != dig[c][i]) {
                fs_to[c][fs_n[c]] = c + (y - dig[c][i]) * w[i];
                fs_site[c][fs_n[c]] = i;
                fs_n[c]++;
            }
        }
        if (fs_n[c] == 0) sink = 1;
    }
    tj_sp = tj_cnt = ncomp = 0;
    memset(tj_idx, 0, sizeof tj_idx);
    memset(tj_on, 0, sizeof tj_on);
    memset(csize, 0, sizeof csize);
    for (c = 0; c < P; c++)
        if (!tj_idx[c]) tarjan(c);
    for (k = 0; k < ncomp; k++)
        if (csize[k] > 1) {
            nbig++;
            big = k;
        }
    *has0 = 0;
    if (nbig == 1) {
        int edges = 0, sites = 0;
        for (c = 0; c < P; c++)
            if (comp[c] == big)
                for (k = 0; k < fs_n[c]; k++)
                    if (comp[fs_to[c][k]] == big) {
                        edges++;
                        sites |= 1 << fs_site[c][k];
                    }
        if (edges == csize[big]) {
            one = 1;
            fair = (sites == (1 << n) - 1);
            *has0 = (comp[0] == big);
        }
    }
    if (P <= 16) {
        naive_cnt = 0;
        for (c = 0; c < P && naive_cnt < 2; c++) naive(c, c, 1u << c);
        if ((naive_cnt == 1) != one) die("internal error: cycle counts disagree");
    }
    return !sink && one && fair;
}

static void print_system(FILE *f, const int *o)
{
    int i, e, end;
    for (i = 0; i < n; i++) {
        end = (i + 1 < n) ? ebase[i + 1] : nent;
        for (e = ebase[i]; e < end; e++) fputc('0' + o[e], f);
        fputc(i + 1 < n ? '/' : '\n', f);
    }
}

static void leaf(void)
{
    int has0, valid, c, sink = 0;
    Cls k;
    leaves++;
    valid = full_check(&has0);
    build_definite();
    k = classify();
    for (c = 0; c < P; c++)
        if (nsucc[c] == 0) sink = 1;
    if (valid != (!sink && k.cyc == 1 && k.fair) || (valid && has0 != k.has0))
        die("internal error: full check and peeling disagree");
    if (valid && opt_base && !has0) valid = 0;
    if (!valid) return;
    nvalid++;
    if (!have_first) {
        memcpy(first, out, sizeof(int) * nent);
        have_first = 1;
    }
    if (listf) print_system(listf, out);
    if (!opt_all) stop = 1;
}

static int first_unassigned(int c)
{
    int i;
    for (i = 0; i < n; i++)
        if (out[ent_of[c][i]] < 0) return ent_of[c][i];
    return -1;
}

/*
 * Next entry to branch on (any choice is complete).  Follow the definite
 * edges from configuration 0; then prefer successors of complete
 * configurations; then the least incomplete configuration.
 */
static int select_entry(void)
{
    static int seen[MAXP];
    int c = 0, e, k, step;
    memset(seen, 0, sizeof(int) * P);
    for (step = 0; step <= P; step++) {
        if ((e = first_unassigned(c)) >= 0) return e;
        if (seen[c] || nsucc[c] == 0) break;
        seen[c] = 1;
        c = succ[c][0];
    }
    for (c = 0; c < P; c++) {
        if (first_unassigned(c) >= 0) continue;
        for (k = 0; k < nsucc[c]; k++)
            if ((e = first_unassigned(succ[c][k])) >= 0) return e;
    }
    for (c = 0; c < P; c++)
        if ((e = first_unassigned(c)) >= 0) return e;
    return -1;
}

static void dfs(void)
{
    int e, i, y;
    nodes++;
    if ((nodes & 0x3FFF) == 0 && maxsec > 0 && cpu() > maxsec) {
        timed_out = 1;
        return;
    }
    build_definite();
    e = select_entry();
    if (e < 0) {
        leaf();
        return;
    }
    i = ent_site[e];
    for (y = 0; y < m[i]; y++) {
        out[e] = y;
        if (!opt_prune || state_ok()) dfs();
        if (stop || timed_out) break;
    }
    out[e] = -1;
}

int main(int argc, char **argv)
{
    int k, i, a, x, b, y, e, nfix = 0;
    int fix[256][5];
    const char *vec = NULL, *listname = NULL;
    for (k = 1; k < argc; k++) {
        if (!strcmp(argv[k], "--all")) opt_all = 1;
        else if (!strcmp(argv[k], "--noprune")) opt_prune = 0;
        else if (!strcmp(argv[k], "--base")) opt_base = 1;
        else if (!strcmp(argv[k], "--maxsec") && k + 1 < argc) maxsec = atof(argv[++k]);
        else if (!strcmp(argv[k], "--list") && k + 1 < argc) listname = argv[++k];
        else if (!strcmp(argv[k], "--fix") && k + 1 < argc) {
            if (nfix >= 256) die("too many --fix");
            if (sscanf(argv[++k], "%d,%d,%d,%d,%d", &fix[nfix][0], &fix[nfix][1],
                       &fix[nfix][2], &fix[nfix][3], &fix[nfix][4]) != 5)
                die("bad --fix, expected i,a,x,b,y");
            nfix++;
        } else if (argv[k][0] == '-') die("unknown option");
        else vec = argv[k];
    }
    if (!vec) die("usage: exsearch [options] m0,m1,...");
    n = 0;
    {
        const char *p = vec;
        while (*p) {
            if (n >= MAXN) die("too many sites");
            m[n++] = (int)strtol(p, (char **)&p, 10);
            if (*p == ',') p++;
            else if (*p) die("bad state vector");
        }
    }
    setup();
    for (k = 0; k < nfix; k++) {
        i = fix[k][0]; a = fix[k][1]; x = fix[k][2]; b = fix[k][3]; y = fix[k][4];
        if (i < 0 || i >= n || a < 0 || a >= m[(i + n - 1) % n] || x < 0 || x >= m[i] ||
            b < 0 || b >= m[(i + 1) % n] || y < 0 || y >= m[i])
            die("--fix out of range");
        e = ebase[i] + (a * m[i] + x) * m[(i + 1) % n] + b;
        if (out[e] >= 0 && out[e] != y) die("contradictory --fix");
        out[e] = y;
    }
    if (listname && !(listf = fopen(listname, "w"))) die("cannot open the list file");
    if (!opt_prune || state_ok()) dfs();
    if (listf) fclose(listf);
    printf("RESULT %s m=%s prune=%d base=%d all=%d fixed=%d nodes=%llu leaves=%llu valid=%llu cpu=%.2f\n",
           timed_out ? "TIMEOUT" : (nvalid ? "VALID" : "NONE"), vec, opt_prune, opt_base,
           opt_all, nfix, nodes, leaves, nvalid, cpu());
    if (have_first) {
        printf("SYSTEM ");
        print_system(stdout, first);
    }
    if (timed_out) return 0;
    return nvalid ? 10 : 20;
}
