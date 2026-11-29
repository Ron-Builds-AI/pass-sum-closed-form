## 2. The criteria, the job's checks and the compare rule, written before any row runs

Job cert2, the certified path, step 4. Builder: claude-fable-5-2. Library: python-flint 0.9.0 (Arb ball arithmetic).
This section was written before step 4 computed any row, any cell, any winding or any zero box, and before any step 4
code for them existed. It is stamped by its sha256 and is not edited after the stamp.

### 2.1 What is certified, and on what

Phi, as the first tool's record states it (BUILD_RECORD_certified_2026-11-27.md lines 41 to 45 and 176 to 178):
with u = s - p and L = log 2,
  A_0(s) = 1, A_(n+1)(s) = A_n(s) (s + n)/(n + 1), A_(-1) = A_(-2) = 0,
  Q_n(s) = A_n(s) + 4 A_(n-1)(s) + A_(n-2)(s),
  rho_n(u) = 1/(2^(n + u) - 1),
  Phi(s) = sum over n >= 0 of Q_n(s) rho_n(u), the whole infinite sum.
A row is one p of the 10-25 map (77 rows). p is the exact decimal row label (5.05 means 505/100). The box is
p - ceil(p + 12) - 1/2 <= Re s <= p + 2, |Im s| <= 5 pi / L. The cells are the grid of that record's lines 71 to 73:
with N0 = ceil(p + 12) and PER = 2 pi / L, the columns are cut at u = -n + 1/2 for n = N0 + 1 down to 0 and at u = 2,
and the rows at Im u = (k + 1/2) PER for k = -3 to 2. Cell (i, j) is column i from the left and row j from the bottom.
Each cell but those of the last column holds one candidate pole site u = -n + i k PER (n = N0 - i, k = j - 2).

### 2.2 A row is CERTIFIED BY STEP 4 only if every one of these holds

a. Every cell's winding number is certified. Every grid edge is covered by pieces that join end to end. For each
   piece, an Arb enclosure B of Phi over the whole piece (tail included) lies inside the sector of half-angle under
   60 degrees about its own midpoint c, tested in ball arithmetic as Re(B conj(c)) > |c|^2 / 2, certainly true. The
   change of argument along such a piece is then the principal argument of the quotient of Phi at its two ends.
   The cell's winding number is the sum of these changes round its four edges over 2 pi; that sum, as a ball, must
   have radius under 0.01 and hold exactly one whole number.
b. Every candidate pole site is decided: PRESENT when the Arb ball for Q_n(s) at the site excludes 0, or when exact
   rational arithmetic gives a nonzero Q_n(s); ABSENT only when exact rational arithmetic gives Q_n(s) = 0, which
   is tried only for a whole p and k = 0 (a removable site). Anything else is UNDECIDED and its cell is not certified.
c. A cell's count is its winding number plus its present poles. The cells' counts add up to the box's own winding
   number, walked again on the four outer edges with a different piece layout, plus the present poles in the box.
d. Every counted zero has a closed square X for which the Krawczyk image K(X), computed in ball arithmetic from Phi
   at the centre and an enclosure of Phi' over X (tail and its derivative bound included), lies in the interior of X.
   That proves exactly one zero of Phi in X, a simple one. X lies inside its open cell. The counted squares of a cell
   are pairwise disjoint. In every cell the number of counted squares equals the cell's count. The starting points
   are the 10-25 map's located zeros and step 4's own search; step 4 never takes a starting point, a centre or a
   count from the first tool's results.
e. The tail bound covers every enclosure used in a and d: each includes a proven bound on the terms past N for the
   region it covers, and a region where the bound's own conditions fail is not used.
f. The batteries (tail, inclusion, known answers, planted negatives) passed in the same code: the sha256 of the core
   file and of the tests file that the passing battery names are the ones the row's result names.
Anything else is NOT REACHED BY STEP 4 for that row, with its reasons beside it. A NOT REACHED row says nothing
against the first tool's result for that row; it says step 4 did not confirm it.

### 2.3 The compare rule

The row's step 4 result is fixed and written before the compare reads anything of the first tool's (cert1,
program1/run_cert1/ beside this program's folder). The program that computes rows never opens that folder.
Then, per row: the certified count, the box's winding number, the present poles in the box and the number of cells
must be the same as cert1's. Per cell (i, j): the site, the pole word (present, absent, none), the winding number,
the pole count, the cell's count and the number of zero boxes must be the same. Per zero: each step 4 square must
meet (share at least one point with, by exact whole-number comparison) exactly one cert1 box of the same cell, and
each cert1 box must be met by exactly one step 4 square.
Every difference is written in RESULTS and in the READ with both values, the row and the cell. No difference is
dropped, averaged, rounded away or explained away. A row's compare word is AGREES (step 4 certified it and nothing
differs), DIFFERS (at least one difference, each listed) or NOT REACHED (step 4 did not certify it; its partial
numbers are still compared and any difference listed).

### 2.4 The job's checks, split before the run (the author's job-checks rule of 2026-11-12)

MUST-PASS (a failure fails the job; one that could not be read closes the job UNMEASURED, never PASSED):
- MP1 the tail battery: at sample points and small regions over every row's box the bound is at least the size of
  the terms it covers, summed far past N at higher precision by separate code; 0 violations.
- MP2 the inclusion battery: the enclosures of Phi and Phi' at points and over regions, and the piece models on
  edges, hold the higher-precision reference computed by separate code; 0 misses.
- MP3 the known answers and the planted negatives: test functions with known zeros and poles are counted right and
  every zero boxed; an edge through a zero refuses; an edge through a pole refuses; a square round no zero fails; a
  square holding two zeros fails; a square on a double zero fails; a cell short of a zero is not certified; an
  undecided site is not certified; a planted fault in the piece model is caught by the inclusion check; planted
  differences in a copy of a cert1 row (a count, a pole word, a moved box) are each caught by the compare.
- MP4 the criteria applied as written: a second reading of each row's result re-derives its verdict from its cell
  and zero data alone and must agree; every row is listed once with its verdict and reasons; this section's sha256
  equals its stamp.
- MP5 no contradiction: no row that step 4 certifies differs from cert1 in any compared item. A difference between
  two certified computations means one instrument is wrong; it fails the job and is listed in full.
- Every row ran: if any of the 77 rows did not run (the cap, a crash), MP5 could not be read for it and the job
  closes UNMEASURED.
- Crisis first: not applicable. A math job with no reply to any person (the author's scoping of 2026-11-13).

READ-AND-REPORT (written in the READ and beside the END word; never fails the job): the rows NOT REACHED with
their reasons and their partial differences; run time; the largest N, the degrees, depths, patch and piece counts;
how many zeros came from the 10-25 map's list and how many from step 4's own search; how many cert1 boxes lie
wholly inside the step 4 square that meets them; memory; each row's count beside cert1's and the measured count.

The END word: PASSED when every must-pass check passed, with the number of rows that AGREE and the rows NOT REACHED
named beside it; FAILED when a must-pass check failed; UNMEASURED when a must-pass check could not be read. No
check moves between the two kinds after a result is seen.

Scope of a step 4 certified count: the zeros of Phi as the whole infinite series, at the exact decimal row label,
inside the box of 2.1. What it rests on (trusted, not proven here): Arb's inclusion property in FLINT as shipped
in python-flint 0.9.0 (add, subtract, multiply, divide, exp, log 2, pi, the argument, and power series multiply,
inverse and exp), exact Python whole numbers and fractions, and this program being right.
