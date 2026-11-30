# Literature search for version 1.2: prior work on state counts for Dijkstra's self-stabilizing ring

Date of search: 2026-11-30. Scope: published work, 1974 to today, that implies, overlaps or
contradicts claims (A) to (D) of the paper.

- (A) For n >= 5, no self-stabilizing system on the bidirectional ring has four cyclically
  consecutive two-state processors.
- (B) M_n >= 2^(n - ceil(n/4)) 3^(ceil(n/4)) >= 24^(n/4), so liminf M_n^(1/n) >= 24^(1/4) > 2.
- (C) M_3 = 8, M_4 = 24, M_5 = 96, M_6 = 288 (central daemon); M_n <= 32 * 3^(n-4) for 5 <= n <= 10.
- (D) The (2,3,...,3) family is self-stabilizing under subset moves for 3 <= n <= 13.

## 1. Conclusion

No published proof of (A) was found in the sources listed below: the only places where the
"four two-state processors in a row" statement was found are the 1985 Stanford report itself
(p. 75, an unproved remark by "RFC") and the special case of an all-two-state ring, which is
proved in Tchuente 1981 (Proposition 2.1) and in the 1985 report (p. 74-75, five processors).
In the first pass no published lower bound on the product M_n beyond M_n > 2^n (report p. 68,
which follows from Tchuente 1981), no exact value of M_n for a non-uniform ring, and no
(2,3,...,3) family were found. The second pass (section 7) found one announced lower bound on
the number of configurations in a related model, 2^2 * 3^(n-2) (Villain 1998), of which only
the abstract was obtained; whether it bears on (B) in the subset-move model is not decided.
Nothing found implies (A), (C) or (D). One point on models: Tchuente 1981 (Prop. 2.1) and the report (p. 71, 75) give an
all-two-state solution on the 4-ring, with 16 configurations, in the model where the
legitimate configurations may form several cycles. The paper states this as
M_4^sub = M_4^rel = 16 < 24 = M_4; the value 24 is for Dijkstra's setting, in which the
legitimate configurations form one cycle.

This is a statement about the sources searched. Several relevant items could not be read
(section 6), in particular the full text behind Villain's 1998 abstract (section 7.1). Ghosh's
1990 technical report and Ghosh 1993 were read in the second pass (section 7.2).

## 2. The 1985 report, p. 68-80 (local copy, PDF page = report page + 4)

Read with `pdftotext -layout`. The scan has OCR damage: a digit before "-state" is sometimes
printed as "%", "&" or "S". Quotes below are verbatim except for that repair, marked [2] or [3].
The initials are those of the report. By the list of participants of the report, RFC is Roger F. Crew, ARG is
Anil R. Gangolli, AG is Andrew R. Golding and RWH is Ramsey W. Haddad.

### Statements about M_n and lower bounds

- p. 68 (problem statement): "Let M_n be the minimum value of the product m_0 m_1 ... m_{n-1},
  the total number of configurations. Dijkstra has shown that M_n <= 3^n; it can be shown that
  M_n > 2^n when n > 4. Is it possible to prove that limsup M_n^{1/n} < 3, and/or that
  liminf M_n^{1/n} > 2?" No credit is given for "M_n > 2^n when n > 4" in the problem statement.
- p. 68 (notes): "RWH reported to DEK that he could show that it wasn't possible with all
  [2]-state processors." Then: "In his Ph.D. thesis, Maurice Tchuente showed that, if all the
  processors had the same number of states, you needed 3-state processors to meet all of
  Dijkstra's conditions. [See RAIRO Inf. Theor. 15 (1981), 47-66.]"
- p. 73: "Can we beat 3^n states? If we do, we will need to stick in at least one 2-state
  processor. Note that replacing two 3-state processors by one 2-state and one [4]-state
  processor, reduces the total number of states." (No bound is derived.)
- No lower bound on M_n other than M_n > 2^n appears on p. 68-80. No value of M_n for a fixed n
  is stated as such.

### Model (relevant to (C))

- p. 69: master clock; "if a processor could move, that didn't mean that it had to"; "we were
  going to assume that at least one processor does move at each time step" (subset moves).
  Five conditions: at least one processor can move; in a good configuration exactly one can
  move; a move from a good configuration gives a good configuration; no cycle of bad moves;
  every cycle of moves includes a move by each processor.
- p. 70: "DEK mentioned that Dijkstra's original problem statement was slightly different; in
  it, Dijkstra had required that you get from any 'good' configuration to any other. DEK had
  relaxed the condition for this problem."

### Statements about two-state processors

- p. 70: n = 3, m = 2: the Gray code cycle 000, 001, 011, 010, 110, 111, 101, 100 with all 8
  configurations good ("this case turned out to be easy"). Suggested by "AG".
- p. 70: "DEK explained that for sufficiently large n, it can't be done; but, it can be done for
  a few small n's."
- p. 71: n = 4, m = 2: the good cycle "must be" 0000, 1000, 1100, 1110, 1111, 0111, 0011, 0001;
  DEK "thought that [the other eight configurations] could be formed into another cycle of
  'good' configurations that was parallel to and co-existed with the one that we had found.
  Hence, we could get by with m = 2 for n = 4." (Two good cycles, so this uses the relaxed
  condition of p. 70.)
- p. 74: first steps of the all-two-state impossibility (ARG, AGT, DEK): in an all-2-state
  system the movement keeps one direction; DEA exhibits a bad cycle for five 2-state processors.
- p. 75: "This completes the proof that five 2-state processors cannot achieve stability."
- p. 75: "RFC said that with a slight variation, you could show that any larger circuit can't
  have four 2-state processors in a row." This is the only statement of (A) in the report. It is
  a remark with no proof. Read literally it concerns circuits larger than five; the case n = 5
  with four two-state processors and one processor of more than two states is not covered by the
  class proof (which has five two-state processors) and is not mentioned separately.
- p. 75: DEK: "it looks like we can prove a general result that if the system has three 2-state
  processors, then there must be a [3]-state processor through which the movement is
  uni-directional." (The digit is damaged in the scan.)
- p. 75: "ARG didn't think that we would be able to prove what we wanted this way, since we knew
  that there was a solution with four 2-state processors."
- p. 75: DEK: the system [2,4,2,4,2,4] has two good cycles and, by program, "a bad cycle of
  length 32".
- p. 75-76: MDD (with RFC/ARG): "a 2-state processor could either reflect the baton, or else the
  baton could go across the 2-state processor in one direction - but then, the baton could never
  come back in the opposite direction."
- p. 76: DEK: "Dijkstra had a [2,4,4,...,4,2] solution where the two processors on the ends don't
  look at each other." AAM: with "[..., p0, 2, 2, p1, ...] then information would be lost in
  passing the baton from p0 to p1 through the 2-state processors."
- p. 76: DEK's sub-problems include "(2) What is the best that we can do for 5 processors?"
- p. 76: "RFC said that they had tried to do a disproof for systems with four 2-state
  processors, with other processors between them. But there was no apparent way to force a
  counterexample."
- p. 77: "Then, we believed that having three 2-state processors would prevent the system from
  working." JFW: "someone had discovered a bug in what ARG had done". Analysis of two 2-state
  processors separated by blocks alpha, beta (p. 77-78), with a mistake found by DEK (p. 78).
- p. 78: JIW (with DEA and ARG): conjecture "that you never lose an active wave". AAM "asked if
  anyone had tried to construct a solution of size 5".
- p. 79 (Review of Solutions, ARG with DEA and AAM, the only written partial solution):
  "ARG made the conjecture that there were no working schemes with more than a constant number
  of [2]-state processors (as n gets large)." An argument that with 2-state processors "every
  good cycle is quasi-unidirectional". And: "in any valid scheme allowing 2N non-adjacent 2-state
  processors, the least common multiple, L, of the numbers of states in each of the blocks
  intervening between the 2-state processors must be at least N + 1."

Consequences for the attribution in the paper: (A) is credited in the report to RFC as a remark
(p. 75); the all-binary case is credited to Tchuente and, independently, RWH (p. 68), with the
class proof on p. 74-75; the constant-number conjecture and the LCM statement are ARG's (p. 79).
The report does not say that anyone proved (A).

## 3. Works found, with classification

Classification: "implies", "partially overlaps", "different model", "unrelated".

### 3.1 Read in full or in the relevant part

1. M. Tchuente, "Sur l'auto-stabilisation dans un réseau d'ordinateurs", RAIRO Informatique
   théorique 15(1) (1981), 47-66. Read: Numdam PDF (OCR text).
   Model: arbitrary graph, each machine a finite automaton reading its neighbours; an activation
   moves a nonempty subset J of the privileged machines (p. 49-50); legitimate = exactly one
   privileged machine; machines may differ, and results count states per machine.
   Proposition 2.1 (p. 53): "Soit une boucle de N+1 machines dont chacune a deux états possibles.
   On peut y définir un algorithme d'exclusion mutuelle auto-stabilisant si et seulement si
   N <= 3." (The inequality sign is damaged in the OCR; the necessity proof on p. 54 starts "Si on
   avait une solution pour N >= 4", which fixes it.) The sufficiency proof uses "les algorithmes
   où toutes les configurations sont légitimes". Corollary 2.2: Dijkstra's three-state ring
   algorithm is optimal in the number of states. Proposition 3.1: on a chain of N+1 two-state
   machines a solution exists iff N = 1. Section 4: a chain algorithm with two-state end machines
   and four-state inner machines.
   Classification: partially overlaps (A). It proves the special case "all n processors
   two-state, n >= 5". It has no statement about a run of two-state processors inside a ring with
   larger processors, and no product bound. It gives M_n > 2^n for n >= 5 only. Relevant to (C):
   it gives a 4-ring with four two-state machines (16 configurations, all legitimate, two
   cycles), consistent with M_3 = 8 but in tension with M_4 = 24 unless the paper's model requires
   more than Tchuente's (for example Dijkstra's requirement that every legitimate configuration
   be reachable from every other, which the report p. 70 says was relaxed).

2. R. W. Haddad and D. E. Knuth, "A Programming and Problem-Solving Seminar", STAN-CS-85-1055,
   Stanford, June 1985. See section 2. Classification: partially overlaps (A) (states it as an
   unproved remark, p. 75; proves the five-binary case, p. 74-75); poses (B) as open; partially
   overlaps (C) only through the n = 3 and n = 4 all-binary constructions (p. 70-71).

3. M. Schneider, "Self-stabilization", ACM Computing Surveys 25(1) (1993), 45-67. Read: p. 53-54
   (text extracted from a course copy of the PDF).
   p. 53: "Ghosh [1990b] shows that the minimum number of states per machine possible in a
   self-stabilizing token ring, assuming a central demon and deterministic execution, is three.
   However, Ghosh [1990a] demonstrates the existence of a nontrivial self-stabilizing system
   which requires two states. In order to achieve this solution a high atomicity is used in each
   action. In particular, each of the nonexceptional machines must read from three of its
   neighbors." p. 54: "In order for self-stabilizing systems with two states to be obtained, it is
   necessary to either relax the requirement of self-stabilization to probabilistic
   self-stabilization and use randomized actions, or use a nonring topology with higher
   atomicity. The exact relationships between these properties has yet to be determined."
   Ghosh 1990b is "Understanding self-stabilization in distributed systems", Tech. Rep. TR-9002,
   Univ. of Iowa. The survey cites Tchuente 1981 only for convergence span. It does not cite the
   1985 report in the passages read.
   Classification: partially overlaps (A) at second hand (the uniform statement "three states
   per machine", same content as Tchuente Cor. 2.2 as far as the survey reports it). No mixed
   state counts, no product bound.

4. F. E. Fich and C. Johnen, "A space optimal, deterministic, self-stabilizing, leader election
   algorithm for unidirectional rings", DISC 2001. Read: introduction (author's PDF).
   States: Dijkstra's algorithms are for "a bidirectional ring, assuming the existence of a
   leader"; "On a unidirectional ring with a leader, Gouda and Haddix can perform self-stabilizing
   token circulation using 8 states per processor"; Burns and Pachl use O(n^2) and O(n^2 / log n)
   states per processor on unidirectional rings; "Beauquier, Gradinariu, and Johnen proved a
   lower bound of n states per processor for any deterministic self-stabilizing leader election
   algorithm on a unidirectional ring of size n. They also mentioned a similar lower bound of
   (n-1)/2 states per processor for token circulation due to Jaap-Henk Hoepman."
   Classification: different model (anonymous, uniform, unidirectional rings of prime size;
   per-processor bounds that grow with n; no distinguished processor). Does not bear on (A)-(D).

5. A. Klinkhamer and A. Ebnenasir, "Synthesizing Self-Stabilization Through Superposition and
   Backtracking", Michigan Tech CS-TR-14-01 (2014; conference version SSS 2014, LNCS 8756), and
   A. Klinkhamer, "On the Limits and Practice of Automatically Designing Self-Stabilization",
   PhD dissertation, Michigan Tech, 2016. Read: keyword passages of both PDFs.
   The report studies a unidirectional token ring with a binary token variable plus a superposed
   variable; one candidate "is stabilizing for rings of size N = 2,...,7 but contains a livelock
   when N = 8" and "given this topology and underlying protocol, no self-stabilizing token ring
   exists for N >= 8". The dissertation lists synthesized protocols: "2-state maximal matching on
   bidirectional rings, 5-state token passing on unidirectional rings, 3-state token passing on a
   bidirectional chains", re-synthesizes Dijkstra's "3-State Token Ring" for sizes 2 to 5
   (verified 6 to 15), and says each new protocol is one "that we conjecture uses the minimal
   number of states per process". It cites Burns and Pachl for the impossibility of symmetric
   deterministic token rings.
   Classification: different model for the negative results (fixed topology templates,
   symmetric non-distinguished processes plus one distinguished, same domain for all processes).
   Partially related to (C) and (D) in method only (exhaustive search over small rings). No
   mixed state counts, no product, no two-state run result.

6. K. R. Apt and E. Shoja, "Self-stabilization through the lens of game theory", arXiv
   1901.04709 (2019). Read: section 5 and references. Describes the four-state solution "due to
   [Ghosh 1993] that uses per machine a single variable that can take four values. ... The
   variable of machine 1 now ranges over {1, 3}, of machine n over {0, 2}". Bounds proved there
   are on the number of steps. Classification: unrelated to (A)-(D) (step counts); useful as a
   secondary description of Ghosh 1993 (array, two-state end machines, four-state inner ones).

7. T. Herman, "Comprehensive Self-Stabilization Bibliography" (selfstabilization.org copy). Read:
   the entry list, scanned for binary / two-state / three-state / lower bound / Tchuente / Knuth.
   It lists HK85 (the 1985 report), T81 (Tchuente), G91a (Ghosh, "Binary self-stabilization in
   distributed systems", IPL 40 (1991) 153-159), FD94 (Flatebo and Datta), AD96 (Alari and Datta,
   "Almost two-state self-stabilizing algorithm for token rings"). No entry title mentions a
   bound on consecutive two-state machines or on a product of state counts. Classification: index
   only.

8. D. E. Knuth, "Recent News" web page (2026). It recalls Problem 4 of the 1985 seminar and
   links to version 1.0 of this repository, which claimed exact values up to n = 9. That is
   the earlier release of this work and is not independent prior work; `CORRECTION.md`
   records what versions 1.1 and 1.2 changed.

### 3.2 Known only from an abstract, a search-engine summary or a secondary description

9. S. Ghosh, "An alternative solution to a problem on self-stabilization", ACM TOPLAS 15(4)
   (1993), 735-742. ACM returned HTTP 403. From the ACM abstract as quoted by the search engine:
   an alternative solution of Dijkstra's problem "with four-state machines"; three-state proofs
   are attributed there to Kessels and Tchuente. From Apt and Shoja (item 6): an array with
   two-state end machines and four-state inner machines. Classification (provisional):
   different model (line, an upper-bound construction); not known to contain a lower bound.
   The list of 40 citing papers returned by Semantic Scholar for this DOI was read (titles only):
   none concerns state-count lower bounds for rings.

10. S. Ghosh, "Understanding self-stabilization in distributed systems", TR-9002, Univ. of Iowa,
    1990 (Schneider's [1990b]). Not found online. According to Schneider p. 53 it shows that
    three states per machine is the minimum for a deterministic token ring under a central
    demon. Classification (provisional): partially overlaps (A) in the uniform case only, as far
    as the secondary description goes. Whether it treats rings with mixed state counts is not
    known. This is the item most worth obtaining.

11. S. Ghosh, "Self-stabilizing distributed systems with binary machines", Proc. 28th Allerton
    Conf. (1990), 988-997, and "Binary self-stabilization in distributed systems", IPL 40(3)
    (1991), 153-159. Secondary descriptions (Schneider p. 53-54; a ResearchGate summary): a
    two-state self-stabilizing system exists "at the expense of a larger atomicity", on a
    non-ring topology where machines read three neighbours. Classification: different model
    (not a ring; more neighbours). It does not contradict (A), which is about the ring.

12. M. Flatebo and A. K. Datta, "Two-state self-stabilizing algorithms for token rings", IEEE
    Trans. Software Eng. 20(6) (1994), 500-504. Abstract and Schneider p. 54: two states per
    machine with a "randomized central demon"; the ring algorithm is probabilistic,
    unidirectional and asymmetric. Classification: different model (randomized). It does not
    contradict (A), which is deterministic.

13. G. Alari and A. K. Datta, "Almost two-state self-stabilizing algorithm for token rings",
    IEEE SPDP 1996, 52-59. Abstract (secondary): a probabilistic two-state token ring stabilizes
    only under a bound on process speed ratios; an "almost two-state" algorithm for
    unidirectional rings in which one exceptional process has an extra O(n) variable.
    Classification: different model (probabilistic, unidirectional, speed assumptions).

14. J. Beauquier, M. Gradinariu, C. Johnen, "Memory space requirements for self-stabilizing
    leader election protocols", PODC 1999, 199-208. Known through Fich and Johnen (item 4):
    lower bound of n states per processor for deterministic leader election on unidirectional
    rings, and Hoepman's (n-1)/2 bound for token circulation. Classification: different model
    (anonymous unidirectional rings).

15. J. E. Burns and J. Pachl, "Uniform self-stabilizing rings", ACM TOPLAS 11(2) (1989),
    330-344. Abstract and secondary descriptions (items 4 and 5): no uniform deterministic
    self-stabilizing ring exists for composite size; a protocol for prime size with Theta(n^2)
    and Theta(n^2 / ln n) states per processor. Classification: different model (uniform,
    unidirectional). A search summary suggested that this paper cites the 1985 report; this
    could not be verified.

16. M. G. Gouda and F. F. Haddix, "The stabilizing token ring in three bits", JPDC 35 (1996).
    Known through item 4: 8 states per processor on a unidirectional ring with a leader.
    Classification: different model (unidirectional, upper bound).

17. F. Faghih and B. Bonakdarpour, "SMT-based synthesis of distributed self-stabilizing
    systems" (SSS 2014; ACM TAAS 2015), and F. Faghih, B. Bonakdarpour, S. Tixeuil, S. Kulkarni,
    "Automated synthesis of distributed self-stabilizing protocols", LMCS 14(1:12) (2018).
    Search-engine summary of the full text: SMT synthesis that recovers Dijkstra's token ring,
    including the three-state solution, for fixed small sizes; sound and complete for the given
    finite search space. Classification: partially related to (C) in method only. No minimum
    product, no mixed state counts reported in what was read.

18. W. Fokkink, J.-H. Hoepman, J. Pang, "A note on K-state self-stabilization in a ring with
    K = N", Nordic J. Computing 12 (2005), and J.-H. Hoepman's earlier note (arXiv cs/9909013).
    Abstract: Dijkstra's K-state algorithm stabilizes when K = N and fails for K = N - 1.
    Classification: different model (the K-state unidirectional algorithm, a fixed algorithm).

19. "On the self-stabilization of Dijkstra's asynchronous token circulation", CP 2026 (LIPIcs
    379, paper 32). Abstract and reference list read: studies the K-state algorithm on rooted
    directed rings. No occurrence of Knuth, Tchuente, two-state or product in the extracted
    text. Classification: different model.

20. E. W. Dijkstra, "A belated proof of self-stabilization", Distributed Computing 1 (1986);
    J. L. W. Kessels, "An exercise in proving self-stabilization with a variant function", IPL
    29 (1988); Chernoy, Shalom, Zaks on three-state algorithms (DISC 2007, SSS 2008); Beauquier
    and Debas 1995. Abstracts and secondary descriptions: correctness proofs and stabilization
    time bounds for three-state ring algorithms in which every machine has three states.
    Classification: unrelated to (A)-(C); none describes a (2,3,...,3) variant, so nothing was
    found that overlaps (D).

## 4. Citation trails

- 1985 report: listed in Herman's bibliography (HK85). No paper was found that cites it for a
  statement on two-state processors or on M_n. Semantic Scholar and OpenAlex lookups for the
  report failed (rate limits; the title match returned the 1991 seminar report of Chang,
  Phillips and Ullman instead). Web searches for the report number and for the authors with
  "self-stabilizing" returned only the report, Knuth's pages and an index of the seminar series.
- Tchuente 1981: cited by Ghosh 1993 (for a three-state proof, per the ACM abstract), by
  Schneider 1993 (for convergence span), and by the 1985 report. Search results also show it in
  the reference lists of papers on Dijkstra's third algorithm (Chernoy, Shalom, Zaks) and on
  group communication (Dolev, Schiller), which concern stabilization time or other problems.
  The Numdam "Cité par" tab could not be read (the page returned the reference list only), and
  zbMATH returned nothing usable.
- Ghosh 1993: 40 citing titles read (section 3.2, item 9); none is on state-count lower bounds.
- Follow-ups by seminar participants on this problem: none found. The first pass searched
  under a wrong name for ARG ("A. Goldberg"); the second pass (section 7.4) searched for
  A. R. Gangolli, A. R. Golding, R. F. Crew and R. W. Haddad.
- OEIS search for 8, 24, 96, 288: the request returned no readable result; not checked.

## 5. Queries run

Web search queries:

1. self-stabilizing ring lower bound number of states "two-state" machines consecutive Dijkstra bidirectional ring Tchuente
2. Knuth "Programming and Problem-Solving Seminar" 1985 self-stabilizing Problem 4 "M_n" minimum product of states ring
3. Tchuente 1981 "Sur l'auto-stabilisation dans un réseau d'ordinateurs" RAIRO result two states three states ring cited by
4. Ghosh 1993 "An alternative solution to a problem on self-stabilization" TOPLAS four-state machines "two-state" impossibility minimum states neighbors
5. self-stabilizing mutual exclusion bidirectional ring "non-uniform" "binary" OR "two-state" processors lower bound "three states" necessary central daemon proof
6. "STAN-CS-85-1055" OR "Haddad and Knuth" OR "Haddad, Knuth" self-stabilizing cited Dijkstra token ring states
7. synthesis enumeration all self-stabilizing token ring protocols small state bidirectional ring three-state Dijkstra SAT SMT "token ring" minimal states exhaustive search
8. Flatebo Datta "Two-state self-stabilizing algorithms for token rings" IEEE Transactions on Software Engineering 1994 abstract model randomized daemon
9. "New Tools and Lower Bounds for Self-Stabilizing Mutual Exclusion" OR "lower bound" self-stabilizing mutual exclusion ring "number of states" per process deterministic bidirectional ring constant
10. Dijkstra three-state self-stabilizing ring variant "two states" bottom OR top machine fewer states "2·3^(n-1)" OR "one two-state" OR "state of the bottom machine" binary reduction
11. Ghosh "Binary self-stabilization in distributed systems" Information Processing Letters 1991 OR "Self-stabilizing distributed systems with binary machines" Allerton 1990 result ring neighbors
12. Klinkhamer Ebnenasir "3-state token passing on bidirectional chains" OR "token ring" bidirectional ring synthesis "no protocol exists" OR "impossible" states per process dissertation
13. Roger Crew OR "Andrew Goldberg" Stanford 1985 Knuth seminar self-stabilizing "2-state processors" Dijkstra ring conjecture constant number of two-state processors follow-up
14. memory space lower bound self-stabilizing token circulation OR mutual exclusion ring "bits" per processor Beauquier Gradinariu Johnen; Israeli Jalfon; Fich Johnen; Blin Tixeuil; Burns Pachl lower bound states
15. self-stabilizing ring "mixed" OR "heterogeneous" number of states per machine "two-state" and "three-state" machines Dijkstra three-state algorithm modified distinguished machine two states minimal total configurations
16. Alari Datta "Almost two-state self-stabilizing algorithm for token rings" 1996 abstract; Ghosh "Binary self-stabilization in distributed systems" abstract
17. Dijkstra token ring "minimum state product" OR "product of the numbers of states" OR "total number of configurations" self-stabilizing ring Knuth problem lower bound 2025 2026
18. Ghosh 1993 TOPLAS "alternative solution" self-stabilization four-state machines "two neighbors" OR "array" abstract "minimum" three-state ring Tchuente optimal
19. impossibility self-stabilizing token ring "binary" processes adjacent "two-state" processors bidirectional ring non-uniform deterministic "cannot" stabilize proof three-state necessary Ghosh "minimum number of states"
20. Hoepman lower bound "(n-1)/2" states token circulation ring; Beauquier Gradinariu Johnen PODC 1999 abstract; Israeli Jalfon token management lower bound states
21. "Tchuente" self-stabilizing "three states" OR "three-state" optimal "number of states" ring chain cites "Sur l'auto-stabilisation" lower bound two-state machines impossible ring more than four
22. "Haddad" "Knuth" "A programming and problem-solving seminar" 1985 self-stabilization reference Dijkstra three-state proof cited in paper

Direct reads: numdam.org (Tchuente PDF), cse.psu.edu copy of Schneider 1993, labri.fr (Fich and
Johnen), mtu.edu (CS-TR-14-01 and the Klinkhamer dissertation), arxiv.org 1901.04709,
drops.dagstuhl.de (CP 2026 paper), selfstabilization.org (Herman bibliography), cs.uic.edu
(lecture slides that repeat Schneider's sentence on Ghosh), www-cs-faculty.stanford.edu (Knuth
news page), api.semanticscholar.org (citations of Ghosh 1993).

## 6. Works not accessed, or accessed only at second hand

- Ghosh Allerton 1990 and IPL 1991. (Ghosh 1993 and Ghosh TR 90-02 were not accessed in the
  first pass and were read in the second, section 7.2.)
- Ghosh, Gupta, Herman, Pemmaraju, "Fault-containing self-stabilizing algorithms" (PODC 1996):
  not read. No search result connected it to state-count lower bounds.
- Flatebo and Datta 1994; Alari and Datta 1996; Burns and Pachl 1989; Beauquier, Gradinariu,
  Johnen 1999; Gouda and Haddix 1996: abstracts or secondary descriptions only.
- Israeli and Jalfon (PODC 1990); Johnen's papers on BFS trees and on service-time optimal token
  circulation; Blin and Tixeuil on compact leader election; Huang, "Leader election in uniform
  rings"; Hoepman, "Uniform deterministic self-stabilizing ring-orientation"; Dolev's book
  "Self-Stabilization" (2000); Dijkstra's EWD 391, 392, 396 and the 1974 CACM paper (the
  transcription page returned no text); Dijkstra 1986; Kessels 1988; Ebnenasir and Farahat,
  "Swarm synthesis of convergence for symmetric protocols"; Klinkhamer and Ebnenasir, "Verifying
  livelock freedom on parameterized rings" and "On the hardness of adding nonmasking fault
  tolerance"; Bloem et al.: not read in this search. Their titles and the secondary
  descriptions found place them in other models (uniform or anonymous rings, unidirectional
  rings, randomized protocols, other problems, or synthesis for uniform templates), but their
  contents were not checked and no claim about them is made here.
- An abstract "New Tools and Lower Bounds for Self-Stabilizing Mutual Exclusion" in a Dagstuhl
  seminar report (Seminar Report 220), which a search summary associated with "strongly fair
  central daemon" and "a lower bound of 2^n": the PDF could not be fetched (certificate error)
  and an exact-title search found nothing else. The second pass obtained this abstract from an archived copy (section 7.1).
- Google Scholar, MathSciNet and zbMATH "cited by" lists for Tchuente 1981 and for the 1985
  report: not obtained.
- The public pull request "formalize Dijkstra's K-state token ring and composite-ring
  impossibility" (a Lean library, 2026) appeared in search results; it concerns the K-state
  algorithm and uniform rings according to its title and was not read.

## 7. Second pass (2026-11-30)

Same rules as the first pass. Sources marked "read" were read in the primary text at the URL
given; everything else is marked as secondary.

### 7.1 V. Villain, "New Tools and Lower Bounds for Self-Stabilizing Mutual Exclusion"

Abstract read in full: Dagstuhl Seminar Report 220 (seminar 98331, "Self-Stabilization",
17-21 August 1998), p. 8, archived at
https://web.archive.org/web/20220520141040/https://www.dagstuhl.de/Reports/98/98331.pdf .
The abstract changes Dijkstra's definition of privilege to "A processor has the mutual
exclusion privilege if and only if it is enabled to make a particular move". It states: "We
first present a synchronous algorithm which needs only n * 2^(n-1) configurations. Then we
show that with a strongly fair central daemon, the lower bound is 2^n configurations.
Finally, we prove that the lower bound of the number of configurations in the general case is
2^2 * 3^(n-2)", and "We present several mutual exclusion algorithms which match the above
lower bound." (The exponents were restored from the layout of the PDF text.) It also states
that "Tchuente proved that with this definition of privilege, the two algorithms of Dijkstra
(as mentioned above) have the minimal number of configurations", namely 3^n on rings and
2^2 * 4^(n-2) on linear arrays.

The abstract names neither the topology nor the daemon of the bound 2^2 * 3^(n-2). A report
of F. Petit and V. Villain, "Optimality and Self-Stabilization Over Acyclic Distributed
Systems" (1998; read in an archived PostScript copy,
https://web.archive.org/web/19980524062256/http://www.laria.u-picardie.fr:80/~petit/publi/Optimal.ps.gz ),
describes it as "a new global state requirement lower bound over bidirectionnal rings or
linear arrays, i.e. 2^2 x 3^(n-2) states", with two optimal algorithms, in a model that
dissociates "the enableness of a guarded move from the enjoyness of a privilege".

Not obtained: the full text (V. Villain, "A Key Tool for Optimality in the State Model",
DIMACS Workshop on Distributed Data and Structures, 1999, pp. 133-148; LaRIA reports RR97-17
and RR98-08). Tried: the author's page, three web searches, HAL, archived listings of the
LaRIA pages, the publisher (HTTP 403).

Classification. (A): different model. (B): a stronger bound on the same quantity is
announced, for a model whose hypotheses we could not read. (C): the systems of the paper have
fewer configurations than 2^2 * 3^(n-2) for 3 <= n <= 10 under the central daemon (8 < 12,
24 < 36, 32 * 3^(n-4) < 36 * 3^(n-4)) and are kernel-checked, so the bound does not hold on
rings under the central daemon with Dijkstra's definition of privilege; its hypotheses differ
from the model of the paper, and how they differ is not determined. In the subset-move model
the systems of the 1985 report at n = 3 and n = 4 have 8 and 16 configurations; for n >= 5
the paper neither confirms nor refutes the bound there. (D): no conflict, since
2 * 3^(n-1) > 2^2 * 3^(n-2).

On the attribution to Tchuente: Corollaire 2.2 of Tchuente 1981 (re-read on Numdam) concerns
the number of states of each machine when all machines have the same number; it is not a
statement on the product for machines with different numbers of states.

### 7.2 Ghosh

- S. Ghosh, "Understanding Self-Stabilization in Distributed Systems, Part I", Technical
  Report 90-02, University of Iowa, 1990. Read
  (https://publications.iowa.gov/47452/). Ring, central demon. "Theorem 4.4: The minimum
  number of states that a machine should have in a self-stabilizing system of ring topology
  is three", argued for systems that satisfy the axioms of its section 4 ("These axioms
  reflect one of the possible strategies only"). All machines have the same number of states.
  Classification: partially overlaps (A) in the case of equal state counts; unrelated to (B),
  (C), (D).
- S. Ghosh, ACM TOPLAS 15(4) (1993), 735-742. Read (archived copy of the publisher's PDF). A
  solution with four-state machines on a linear array whose two end machines have two states.
  No lower bound. Classification: different model.
- S. Ghosh, "Binary self-stabilization in distributed systems", IPL 40(3) (1991): not
  obtained. Secondary descriptions place it in a model in which machines read beyond their
  nearest neighbours.

### 7.3 Citation trails

- Works citing Tchuente 1981: 38 titles in one open citation index; none, by title or
  abstract, proves a lower bound on state counts for non-uniform bidirectional rings.
- J. E. Burns and J. Pachl, ACM TOPLAS 11(2) (1989), concluding section, read: "The lower
  bound for the bidirectional case is even more elusive. Tchuente [15] has shown (for the
  nonuniform case) that if all processors have the same number of states then three states
  are necessary. Some partial results on systems which do not require all processors to have
  the same number of states appear in [10]", where [10] is the 1985 Stanford report. This
  replaces the statement of the first pass that the citation "could not be verified". No
  other research paper citing the 1985 report was found.
- Google Scholar, MathSciNet and zbMATH were not accessible.

### 7.4 Follow-up work by participants of the 1985 seminar

Searched under the names A. R. Gangolli, A. R. Golding, R. F. Crew and R. W. Haddad (web
searches with the terms self-stabilizing, ring, two-state processors, Dijkstra, Knuth seminar;
author searches in two open publication indexes and in arXiv). Nothing on Problem 4,
self-stabilization, token rings or mutual exclusion was found under any of the four names.
Technical reports and unpublished notes are poorly indexed.

