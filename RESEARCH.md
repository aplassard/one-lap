# One Lap research files

Three independent preprints by Andrew Plassard, dated 19 December 2026. The series grew from a puzzle about a toy train with fixed switches. AI assistance was used in mathematical exploration, drafting, implementation and formal proof development. No claim of peer review, arXiv endorsement, or priority is made.

## Reading and checking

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
