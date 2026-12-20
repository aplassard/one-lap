# One Lap research files

Start with [Deterministic Switching Networks](papers/networks.pdf) ([LaTeX](papers/networks.tex)), an independent working paper by Andrew Plassard, 20 December 2026. The three shorter notes from 19 December remain as introductions. AI assistance was used in mathematical exploration, drafting, implementation and formal proof development. The paper makes no priority claim and has not been submitted to arXiv or peer reviewed.

## Research paper

| Result | Evidence and scope |
| --- | --- |
| Theorem 1 and Corollary 2 | The general feasibility criterion with U-turns has a written proof. Lean checks the equivalence without U-turns in `Criterion.finite_iff`. The linear-time feasibility constructor is in `tools/railway.py`. |
| Theorem 3 | `lean/Optimal.lean` proves existence of a maximum matching, a universal lower bound, and a covering lap attaining it without U-turns. `shortest_lap` quantifies over all competitor wirings and periods. The linear-time implementation is in `tools/optimal.py`. |
| Lemma 5 and Theorem 6 | `lean/Restricted.lean` proves `two_steps` and `reduction`. Given a stem pairing, an allowed directed Hamiltonian cycle exists iff a legal covering wiring does. The degree bound, even-order transformation, NP membership and application of Plesník's hardness result are paper arguments. |
| Theorem 7 and Corollary 8 | The Euler-tour algorithm, BEST count and parameterized analysis have written proofs. `tools/restricted.py` implements them. |

The Lean proofs use the standard library only and do not certify execution time, the search engines, game code or external results. The audit prints each main theorem's axioms. `Criterion.Ready` and `Criterion.Packed` now carry a block count for the length invariant.

## Reproduce the optimal-lap result

Use Python 3.10+ and a C++17 compiler. For the small example the two Y switches have stems first and three tracks. The shortest period has four arrivals. The second command produces a three-traversal solution for a different six-port rule. Each successful solver output lists the physical tracks and one cyclic word of arrivals, both indexed from zero.

```sh
python3 tools/optimal.py 1 0 0 4 3 3
python3 tools/optimal.py 2 3 4 4 5 4
python3 -m unittest discover -s tools -v
g++ -O3 -Wall -std=c++17 -fopenmp tools/lengths.cpp -o /tmp/one-lap-lengths
OMP_NUM_THREADS=6 /tmp/one-lap-lengths 8 > /tmp/one-lap-lengths.csv
diff tools/lengths.csv /tmp/one-lap-lengths.csv
```

The independent C++ comparison checks all 5,780,508 labeled no-U-turn functions for even sizes 2 through 8. It compares brute-force orbit lengths with subset enumeration of internal matchings. The Python tests independently check the constructive optimizer against all wirings through six ports, plus larger examples. The optimizer rejects U-turns explicitly. Use the general solver for those.

## Reproduce Figure 3

Use 0 through 5 for A through F, with adjacent stem pairs. Row i gives possible next switch labels after two moves, so its physical left port is the selected arm of the stem partner of i. The commands correspond to the two diagrams, with one winning wiring and zero respectively.

```sh
python3 tools/restricted.py '[[1],[0,2],[3,4],[2,0],[5],[4,3]]'
python3 tools/restricted.py '[[1,3],[0,2],[3,5],[2,4],[5,0],[4,1]]'
```

Every permission component must be complete bipartite or of maximum degree two. Counts refer to labeled physical wirings with fixed stems, up to rotation of the lap. Add `--first` for the decision and witness algorithm without exact counting. The running time is exponential in the number of permission cycles with at least six vertices. The test suite compares both modes with enumeration on all 7,343 four-switch matrices of row and column sums at most two. It also checks larger examples including complete blocks, parallel arcs and loops.

## Introductory notes and proof auditing

Each paper has a PDF and a standalone LaTeX file with embedded TikZ drawings and bibliography. Compile each source twice with pdfLaTeX, or use the included make targets in the full site repository. A TeX distribution providing Latin Modern, geometry, microtype, AMS, fancyhdr, booktabs, TikZ and hyperref is sufficient.

| Paper | Main Lean files | Verification boundary |
| --- | --- | --- |
| I. Covering circuits on fixed Y switches | SwitchTracks.lean, Game.lean | Existence, structure, period length, starting directions, obstructions and three game solutions are formalized. Counting and matching distance have written proofs. |
| II. From Y switches to arbitrary port rules | HigherSwitches.lean, Criterion.lean | Forced entry, fan impossibility, the even-degree construction and the itinerary criterion are formalized. |
| III. A criterion for deterministic railway wiring | Criterion.lean | The no-U-turn equivalence is formalized. The unrestricted numerical bound has a written proof. The Python and C++ programs are independent implementations. |

Install Lean 4.19.0 or use elan with the pinned toolchain. Only Lean's standard library is needed. From the extracted one-lap directory run

```sh
cd lean
lake build
lake env lean AuditY.lean
lake env lean AuditPorts.lean
lake env lean Audit.lean
lake env lean AuditResearch.lean
lake env lean Game.lean
lake env lean --run Demo.lean 6
cd ..
```

The audit files print the dependencies of key declarations. They also check positive and negative instances. Board ports use labels starting at 1. Each consecutive triple is ordered selected, stem, unselected. The corresponding Lean switch index starts at 0. The formal model pairs every port exactly once and allows tracks between two ports on the same switch. A crossing is a bridge. The model abstracts away geometry and assumes both branches can merge into the stem without disturbing the switch.

## Run the experiments

Use Python 3.10 or newer. The puzzle enumerator verifies winning counts, constructs solutions and checks the minimum number of moves for each starting position by comparing with all winning targets. The terminal solver uses zero-based exit lists. The first example works, the second fails, and the third represents two Y switches with the stem listed first in each triple.

```sh
python3 tools/puzzles.py
python3 tools/railway.py 2 3 4 4 5 4
python3 tools/railway.py 2 2 4 4 5 4
python3 tools/railway.py 1 0 0 4 3 3
python3 -m unittest discover -s tools -v
cd lean
python3 ../tools/make_proof.py 2 3 4 4 5 4 > Example.lean
lake env lean Example.lean
cd ..
```

The generator emits a concrete proof for a small feasible table, including U-turns, or for an infeasible table without U-turns. For negative cases involving U-turns use the proof in Paper III. When a witness is returned, approach the first arrival along its incident track. Other starting directions need not succeed for arbitrary rules.

## Reproduce Paper III

The brute-force search enumerates all labeled tables of sizes 1 through 8 and tests matchings and cycles independently of the numerical test. The Python comparison separately checks all decisions and replays each positive result. The two CSV files contain summaries by size. The full run includes 17,650,828 maps, with 10,824,262 feasible ones and no disagreements. The output reference file has one byte per map.

```sh
cd tools
g++ -O3 -Wall -std=c++17 -fopenmp exhaustive.cpp -o exhaustive
OMP_NUM_THREADS=6 ./exhaustive 8 reference.bin > rerun-exhaustive.csv
python3 compare.py 8 reference.bin 6 > rerun-constructor.csv
diff exhaustive.csv rerun-exhaustive.csv
diff constructor.csv rerun-constructor.csv
```

For a short run replace 8 by 6 in both commands and compare the first six data rows. Changing the number of threads or worker processes does not change the expected counts.
