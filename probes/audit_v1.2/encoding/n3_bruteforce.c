/* Exhaustive comparison on the state vector (2,2,2): all 2^24 rule families.

   A rule family is a 24-bit word F: bit 8*i + 4*left + 2*self + right says
   that site i changes its value in that context.  Configuration c has site 0
   in bit 2, site 1 in bit 1, site 2 in bit 0.

   For every family without a sink the program decides validity twice.
   (a) Literally: it tries all 256 sets G of configurations against the six
       properties (2) mutual exclusion on G, (3) closure, (4) no closed walk
       through a configuration outside G, (5) fairness of every cycle inside
       G, (6) connectedness of G; (1) is the absence of sinks.
   (b) By the graph criterion: exactly one directed cycle, and every site
       moves on it.
   It also decides the convention without property (6) twice: literally
   (some G with (1) to (5)) and by the criterion "every configuration on a
   directed cycle has one privileged site, and every directed cycle moves
   every site".

   Output: counts on stdout; the families valid under (b), one per line as
   "F cyclemask priv0", in the file given as argv[1] (cyclemask: bit c set
   when configuration c is on the cycle; priv0: bit i set when site i is
   privileged at 000).

   Build and run:  cc -O2 -o n3_bruteforce n3_bruteforce.c
                   ./n3_bruteforce n3_valid.txt > n3_bruteforce.out        */
#include <stdio.h>
#include <stdint.h>

static int ctx[8][3];
static const int flip[3] = {4, 2, 1};
static uint8_t adjg[8];
static int ncyc, firstcyc;

static void dfs(int s, int v, int visited) {
    uint8_t nb = adjg[v];
    for (int w = s; w < 8; w++) if (nb >> w & 1) {
        if (w == s) { ncyc++; if (ncyc == 1) firstcyc = visited; if (ncyc >= 2) return; }
        else if (!(visited >> w & 1)) { dfs(s, w, visited | (1 << w)); if (ncyc >= 2) return; }
    }
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: n3_bruteforce OUTFILE\n"); return 2; }
    for (int c = 0; c < 8; c++) for (int i = 0; i < 3; i++) {
        int v[3] = {(c >> 2) & 1, (c >> 1) & 1, c & 1};
        ctx[c][i] = v[(i + 2) % 3] * 4 + v[i] * 2 + v[(i + 1) % 3];
    }
    FILE *out = fopen(argv[1], "w");
    if (!out) { fprintf(stderr, "cannot write %s\n", argv[1]); return 2; }
    long nosink = 0, nlit = 0, ngraph = 0, mismatch = 0, multiG = 0, Gneq = 0, deg2 = 0;
    long nlit5 = 0, ngraph5 = 0, mismatch5 = 0;
    long lenhist[9] = {0};
    for (uint32_t F = 0; F < (1u << 24); F++) {
        int T[3] = {(int)(F & 255), (int)((F >> 8) & 255), (int)((F >> 16) & 255)};
        int priv[8], live = 1;
        for (int c = 0; c < 8 && live; c++) {
            priv[c] = 0;
            for (int i = 0; i < 3; i++) if (T[i] >> ctx[c][i] & 1) priv[c] |= 1 << i;
            if (!priv[c]) live = 0;
        }
        if (!live) continue;                       /* a sink: property (1) fails */
        nosink++;
        uint8_t adj[8], reach[8];
        for (int c = 0; c < 8; c++) {
            adj[c] = 0;
            for (int i = 0; i < 3; i++) if (priv[c] >> i & 1) adj[c] |= (uint8_t)(1 << (c ^ flip[i]));
            reach[c] = adj[c];
        }
        for (int k = 0; k < 8; k++) for (int c = 0; c < 8; c++) if (reach[c] >> k & 1) reach[c] |= reach[k];
        /* (a) literal properties, all subsets G; nG6 with (6), nG5 without */
        int nG6 = 0, nG5 = 0, theG = -1;
        for (int G = 0; G < 256; G++) {
            int ok = 1, conn = 1;
            for (int c = 0; c < 8 && ok; c++) {
                if (G >> c & 1) {
                    if (__builtin_popcount(priv[c]) != 1) ok = 0;             /* (2) */
                    else if (adj[c] & ~G) ok = 0;                             /* (3) */
                    else if (((reach[c] | (1 << c)) & G) != G) conn = 0;      /* (6) */
                } else {
                    if (reach[c] >> c & 1) ok = 0;                            /* (4) */
                }
            }
            if (!ok) continue;
            for (int c = 0; c < 8 && ok; c++) if ((G >> c & 1) && (reach[c] >> c & 1)) {   /* (5) */
                int movers = 0, v = c, steps = 0;
                do { movers |= priv[v]; v = __builtin_ctz(adj[v]); steps++; } while (v != c && steps < 9);
                if (movers != 7) ok = 0;
            }
            if (!ok) continue;
            nG5++;
            if (conn) { nG6++; theG = G; }
        }
        /* (b) graph criterion */
        for (int c = 0; c < 8; c++) adjg[c] = adj[c];
        ncyc = 0; firstcyc = 0;
        for (int s = 0; s < 8 && ncyc < 2; s++) dfs(s, s, 1 << s);
        int gvalid = 0;
        if (ncyc == 1) {
            int movers = 0, one = 1;
            for (int v = 0; v < 8; v++) if (firstcyc >> v & 1) {
                if (__builtin_popcount(priv[v]) != 1) one = 0;
                for (int i = 0; i < 3; i++)
                    if ((priv[v] >> i & 1) && (firstcyc >> (v ^ flip[i]) & 1)) movers |= 1 << i;
            }
            if (!one) deg2++;
            gvalid = (movers == 7);
        }
        /* criterion without (6) */
        int g5 = 1;
        for (int c = 0; c < 8 && g5; c++) if (reach[c] >> c & 1) {
            if (__builtin_popcount(priv[c]) != 1) { g5 = 0; break; }
        }
        for (int c = 0; c < 8 && g5; c++) if (reach[c] >> c & 1) {
            int movers = 0, v = c, steps = 0;
            do {
                if (__builtin_popcount(priv[v]) != 1) { g5 = 0; break; }
                movers |= priv[v]; v = __builtin_ctz(adj[v]); steps++;
            } while (v != c && steps < 9);
            if (g5 && (v != c || movers != 7)) g5 = 0;
        }
        if (nG6 > 1) multiG++;
        if ((nG6 >= 1) != gvalid) mismatch++;
        if ((nG5 >= 1) != g5) mismatch5++;
        if (nG5 >= 1) nlit5++;
        if (g5) ngraph5++;
        if (nG6 >= 1) { nlit++; if (theG != firstcyc) Gneq++; }
        if (gvalid) {
            ngraph++;
            lenhist[__builtin_popcount(firstcyc)]++;
            fprintf(out, "%u %d %d\n", F, firstcyc, priv[0]);
        }
    }
    fclose(out);
    printf("state vector (2,2,2): rule families %u\n", 1u << 24);
    printf("families with no sink: %ld\n", nosink);
    printf("valid by the literal six properties (some G): %ld\n", nlit);
    printf("valid by the graph criterion (one directed cycle, every site moves on it): %ld\n", ngraph);
    printf("disagreements between the two: %ld\n", mismatch);
    printf("families with more than one admissible G: %ld\n", multiG);
    printf("valid families whose G is not the vertex set of the cycle: %ld\n", Gneq);
    printf("families with one directed cycle and a cycle configuration of out-degree above 1: %ld\n", deg2);
    for (int l = 0; l <= 8; l++) if (lenhist[l]) printf("good-cycle length %d: %ld families\n", l, lenhist[l]);
    printf("without property (6): valid literally (some G with (1) to (5)): %ld\n", nlit5);
    printf("without property (6): valid by the cycle criterion: %ld\n", ngraph5);
    printf("without property (6): disagreements: %ld\n", mismatch5);
    return 0;
}
