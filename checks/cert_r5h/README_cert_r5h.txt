checks/cert_r5h: the two programs of Appendix B of the paper (revision r5h), their inputs, and what they printed

WHAT THIS FOLDER IS

Appendix B of the paper proves, by a computer-assisted proof, the number of zeros of Phi in each of the 77 boxes of part (B) of
Section 6.6, 6,229 zeros in all, and puts each zero in a proven square of its own that holds exactly one zero, a simple one. The
proof was made twice, by two programs written separately. This folder holds both programs, the two input files they read, and
everything each run printed. It is under the MIT License, as all of checks/ is (checks/LICENSE).

THE FILES

inputs/zero_map_2026-10-25.json
    The second search of part (B), 25 October 2026: the 77 boxes, the zeros it located and its counts. Both programs start Newton's
    method from its zeros. Its line ends were changed from CRLF to LF for this repository; its parsed content is unchanged.
inputs/zeros_found_2026-11-27.csv
    The 113 zeros that the search of 25 October missed, as a rerun at 30 digits found them on 27 November 2026. The first program
    starts from them as well; the second program finds them by its own search.
program1/  the first program: exact integers with balls of its own at 256 fraction bits, and mpmath 1.3.0's interval functions
    cert1_core_2026-11-27.py     the method: enclosures, the bound on the terms past N, cells, winding numbers, Krawczyk's test
    cert1_tests_2026-11-27.py    the test batteries, with reference values computed by separate code
    cert1_run_2026-11-27.py      the run: the batteries, the smoke row compared, the 77 rows, a second reading of every verdict,
                                 then READ, RESULTS, CERTIFIED_ROWS and, last, END
    SMOKE_ROW_ref.json           the row p = -3.05 from the smoke; the full run computes it again and compares the two files byte
                                 for byte (its check MP4)
    run_smoke1/                  the smoke that made SMOKE_ROW_ref.json
    run_cert1/                   the full run. END_cert1.txt is the verdict; READ_cert1.txt says in words what was found and what
                                 it rests on; CERTIFIED_ROWS_cert1.txt lists the 77 counts; rows/ has one file per row with every
                                 cell and every square, and one timing file per row
program2/  the second program: Arb ball arithmetic in FLINT, through python-flint 0.9.0, at 256 bits
    cert2_core_2026-11-28.py, cert2_tests_2026-11-28.py, cert2_compare_2026-11-28.py, cert2_run_2026-11-28.py
    cert2_criteria_2026-11-28.md    its criteria, written before any of its rows ran
    cert2_criteria_SHA256.txt       the stamp the run checks the criteria against
    run_cert2/                   the full run. END_step4.txt is the verdict; READ_cert2.txt says in words what was found, what it
                                 rests on, and how it compares with the first program; rows/ has one file per row

In their printouts the second program calls itself "step 4" (its place in the plan of the work) and calls the first program
"the first tool" or "cert1"; the first program calls itself "cert1". The sixth line of READ_cert1.txt, and the same words in
RESULTS_cert1.json, end "No second library has re-checked these rows yet (step 4).": the first program printed that at its first
run, on 27 November 2026, before the second program had run, and its copy here prints it unchanged; the second program, on Arb, has
since re-checked all 77 rows, and the second line of READ_cert2.txt reads "rows AGREE with cert1 77 of 77". Where the first line
of cert2_core_2026-11-28.py calls the second program "a second, independent certification", and in the "Independence" line of
READ_cert2.txt, read the word as Appendix B of the paper gives it: the two programs were written separately, the second without
opening the first's code, though its builder read the first's written record of the method, and a mistake shared by both would
not show.

The printouts also keep the words of the author's way of running a job. MUST-PASS marks a check whose failure fails the run, and
READ-AND-REPORT marks what is only written down and never fails it. "Crisis first: not applicable" is there because the author's
rules put a crisis check first in a job that puts a reply in front of a person; these programs reply to no one. FIX 1, "(fix 1)"
in the version strings and the labels beside it in the comments (m5, T1 and the like) mark the changes made after each program's
first checks and before its first counted run, and name the checkers' findings they answer. The two model ids in READ_cert2.txt
(claude-opus-5-5 and claude-fable-5-2) say which Claude model wrote each program: the AI disclosure of the work.

THE CRITERIA AND THEIR STAMP

cert2_criteria_2026-11-28.md is a copy of section 2 of the second program's build record, which was stamped by its sha256 on
28 November 2026 at 15:27:45 EST, before any row of the second program ran (sha256
4b5375527130c3c889508a22f62ae9d42263f0064873ca47ab0b9c92f595d72e). In the copy only names were changed: two job numbers became
cert1 and cert2, a local folder became program1/run_cert1/, and the author's first name became "the author". The copy was stamped
again on 28 November 2026 at 20:53:37 EST, before the rerun below; cert2_criteria_SHA256.txt holds that stamp, and the READ prints
whether the criteria still equal it. The run also looks for the build record beside it, which is not in this repository; the READ
says so in words (RESULTS_cert2.json holds null there), and the program allows it: only a record that differs fails MP4.

The first program's criteria, which the fourth line of READ_cert1.txt names, are section 2 of its own build record, written and
stamped by the clock on 27 November 2026 at 18:49:35 EST, before any counted row ran. Before the stamp, development probes measured
the code's speed while it was being written, and one of them ran the whole of row p = -3.05 once; nothing in the criteria was set
from that probe. That record is not in this repository and stays in the author's records: its criteria lines name the author's
machines and job numbers and use his first name, and no fingerprint of the section was taken at its stamp, so a copy here could not
be shown equal to it. The first program applies those criteria to every row and, as MP5, a second time from each row file.

THE RUNS

The first program first ran on 27 November 2026 under Python 3.12.10, and the second on 28 November 2026 under Python 3.14.5. The
files here come from a rerun of both on 28 November 2026, on one Windows 11 machine, under Python 3.14.5, from copies that differ
from the programs of those first runs only in names, paths, comments and printed text, one added import for a relative path, no
machine name in what they write, and LF line ends in their output files. The rerun gave the same results as the first runs:
every row file the same, apart from the fingerprints of the program files it names and, for the second program, the seconds and
memory each row took; the same certified rows; and the same battery results and numbers of checks. The first runs' files, and the
build records, checks and rechecks of both programs, are in the author's records and not in this repository. Three other scripts
that these files name are kept out of this release as well: two in the fourth line of program1/cert1_core_2026-11-27.py, whose
formula it uses, and one under parallel/driver in inputs/zero_map_2026-10-25.json, the search that made the map. Each program was
written with one Claude model and checked by another before its first run.

HOW TO RUN THEM

They ran on Windows 11; other systems were not tried. Work in a copy of this folder. The second program refuses to start when its
run folder exists, and the first when that run's END file exists, so give each run a new tag. The wall time of each run is on the
first line of its READ file.

1. The first program needs Python 3 with mpmath 1.3.0. From program1/:
       python -B -I cert1_run_2026-11-27.py --tag mine1 --workers 6 --cap-hours 2
   It writes run_mine1/ beside itself. The first word of END_mine1.txt is PASSED, FAILED or UNMEASURED.
2. The second program needs Python 3 with python-flint 0.9.0. From program2/:
       python -B -I cert2_run_2026-11-28.py --tag mine2 --rows all --workers 6 --cap-hours 2
   It writes run_mine2/ and compares its rows with the first program's rows in ../program1/run_cert1/. The first word of
   run_mine2/END_step4.txt is PASSED, FAILED or UNMEASURED.
3. The first program's test batteries also run on their own, without the run. From program1/:
       python -B -I cert1_tests_2026-11-27.py --battery all
   It prints what each battery found, then a last line, BATTERY with PASSED or FAILED and its time, and it exits 0 only when
   every battery passed. The full run repeats them, larger, as its first stage.

The row files hold no clock. The first program's check MP4 compares one row, computed in two processes, byte for byte.

WHAT THE PROOF RESTS ON

Exact integer and rational arithmetic in Python. For the first program, mpmath 1.3.0 returning e^x, ln 2 and pi within relative
error 2^-300, and cos x and sin x within absolute error 2^-300, at 320 bits (a premise read from mpmath's source and tested, not
proved), and its interval addition, subtraction, multiplication and division rounding outward. For the second, the inclusion
property of Arb in FLINT as shipped in python-flint 0.9.0. And each program doing what its text says, which AI checkers read and the
tests exercised. A fault in one library that changed a result would show as a difference between the two programs, and there is
none; a mistake shared by both would not show. No mathematician has read either program.

Drafted with AI assistance and verified against my records. Reviewed and approved by Ron Hampton.
