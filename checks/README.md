# Verification record

All checks below run locally. `python integrity.py` compares the source files, strategy data and verification record with the [SHA-256 manifest](SHA256SUMS). The manifest is an integrity check for a copy of this work. Authenticating a release would also require a trusted source for the manifest. Start in the repository root. The logs in this directory retain the commands and their output. Absolute paths to the interpreter, compiler and working directories have been replaced by portable names. Times are measurements from one machine and vary with workload. A nonzero child exit in a deliberate failure test is expected. Each top-level command must exit with status 0.

## Proof terms

The [general replay](../replay_triples.py) builds the triple-system proof and the visit theorem without any of the `UT3` files. The [agreement replay](../replay_agreement.py) imports the ordinary rules and their packed representation. It translates the general theorem without importing the existing proof of the ordinary game. The [main replay](../replay_kernel.py) copies only the named Lean source files into a fresh project and builds them without cached project objects. The [extended replay](../replay_path.py) adds the optimal-opening statements. The [graph replay](../replay_visits.py) has only one mathematical source file, [VisitControl.lean](../lean/VisitControl.lean). It imports Lean's `Init` and is independent of the game development.

| Command | Rust declarations checked | Uncompressed export, bytes | Transcript |
|---|---:|---:|---|
| `python replay_triples.py --save tmp/geometry.jsonl.gz` | 6,082 | 46,637,137 | [Triple systems, geometries and reductions](geometry.log) |
| `python replay_agreement.py --save tmp/agreement.jsonl.gz` | 5,724 | 46,588,295 | [Agreement of rules](agreement.log) |
| `python replay_kernel.py --save tmp/main.jsonl.gz` | 5,454 | 44,689,503 | [Main game](main.log) |
| `python replay_path.py --save tmp/openings.jsonl.gz` | 10,566 | 130,811,267 | [Game and opening supplement](openings.log) |
| `python replay_visits.py --save tmp/graph.jsonl.gz` | 2,089 | 7,620,297 | [Graph theorem](graph.log) |

For each run, Lean first replays the imported environment from scratch. The exported dependencies of the designated theorems are checked by the Rust implementation nanoda and by both `leanchecker` and `leanchecker-paranoid`. The scripts check the axiom list. They then preserve the theorem statement and replace its proof term with `Prop`. Every reader must reject the edited file for the expected reason.

SHA-256 of the uncompressed exports from these runs follows. These hashes identify specific output files. No precomputed proof term is needed to build the proofs.

```text
2574783868c9168f6c316fcd1de85c46a946e9d1675ca39a7e697d910ff490c2  geometry.jsonl
fc80b69256452f7f23e3d540dd5d5c70060326c14cc9365837130a138dacab0b  agreement.jsonl
aac4d1eb3787b8f15cb64a70a2f4d7b3653a31260855c46bcf441e901ea0938a  main.jsonl
750ac9f983e38a36c93660ebe4519e1fad8d8e6038425786679e01821d4c722a  openings.jsonl
039fc5fefe23202c4ca39707854eb01950123221a0bb27a7fffe42b7988d1572  graph.jsonl
```

For example, after creating the graph export you can rerun only the Rust check with `python replay_visits.py --read tmp/graph.jsonl.gz --rust-only`. The exported bytes are machine-checkable proof terms. They are distinct from the strategy data under [certs](../certs/SHA256SUMS).

## Where to look in the general proof

The numbering below refers to the [full manuscript](../TRIPLES.md). Unless indicated, the files are under [lean/Triples](../lean/Triples).

| Statement | Formal entry points |
|---|---|
| Rules and time | [Count](../lean/Triples/Count.lean) defines the point list and triples. [Game](../lean/Triples/Game.lean) defines legal moves, permanent field ownership and `Force`. [Criterion](../lean/Triples/Criterion.lean) defines `Exact` and `first`. |
| Theorem 1 | [Nine](../lean/Triples/Nine.lean) uses the eight ordinary triples. `nine` proves the value, and `by45` rules out all 80 other openings through 45. |
| Equivalence of rules | [Agreement](../lean/Agreement.lean) proves `same_game` for all horizons and boards with valid entries. `opening_cutoff` and `packed_cutoff` give the same test through ply 45 for the usual representations. |
| Theorem 2 | [Split](../lean/Triples/Split.lean) proves `first_iff` and `fast_iff` even in the absence of a universal point. [Range](../lean/Triples/Range.lean) gives the cutoff for each universal double and the classification of all optimal openings. |
| Attack and defence | [Launch](../lean/Triples/Launch.lean), [Lower](../lean/Triples/Lower.lean) and [LastChoice](../lean/Triples/LastChoice.lean) handle the initial returns, departures and the final free choice. [Criterion](../lean/Triples/Criterion.lean) combines the bounds. |
| Lemma 3 and Theorem 4 | [VisitControl](../lean/VisitControl.lean) proves `scatter` and `visit_iff`. [Bridge](../lean/Triples/Bridge.lean) connects the routing and game descriptions. |
| Lemmas 5 and 6 | [Core](../lean/Triples/Core.lean) counts the available visits including the surplus. [Bonus](../lean/Triples/Bonus.lean) handles one extra pair of arcs. |
| Theorem 7 | [Design](../lean/Triples/Design.lean) proves `design` for point-transitive Steiner triple systems. |
| Corollaries 8 and 9 | [Ternary](../lean/Triples/Ternary.lean) relates winning time to progression-free subsets in dimension `k+2`. [Binary](../lean/Triples/Binary.lean) gives the projective formula on nonzero vectors in dimension `k+3`. The offsets allow the Lean parameter to start at zero. |
| Theorem 10 | [PlaneBound](../lean/Triples/PlaneBound.lean) proves the secant bound for ternary caps. [Twist](../lean/Triples/Twist.lean) constructs the binary extension. [Exceptions](../lean/Triples/Exceptions.lean) proves the complete formula and count for one switch, starting at order 55. |
| Theorem 11 | [VertexCover](../lean/Triples/VertexCover.lean) and [Degree](../lean/Triples/Degree.lean) prove the construction, time, optimal opening and degree bound. [SmallDegree](../lean/Triples/SmallDegree.lean) gives the maximum matching formula. The polynomial running time of Edmonds' algorithm and the NP-completeness of subcubic Vertex Cover are standard external results used in the written proof. |
| Theorem 12 | [Support](../lean/Triples/Support.lean) controls independent sets when only a small part of the base is switched. [Packing](../lean/Triples/Packing.lean) constructs distinct labels. [Encode](../lean/Triples/Encode.lean) proves the equality of cover sizes. [FullReduction](../lean/Triples/FullReduction.lean) proves the order and time. [Thresholds](../lean/Triples/Thresholds.lean) collects all three values in `Packing.three_values`. |
| Corollary 13 | [Thresholds](../lean/Triples/Thresholds.lean) proves `Packing.rational_gap` for each of the three kinds of rational estimates, given the stated graph gap and size bounds. The graph gap theorem of Berman and Karpinski, polynomial running times and the implications for complexity classes are used in the written proof. |
| Theorem 14 | [Choice](../lean/Triples/Choice.lean) proves the omission criterion, the exact two-ply delay and the existence of the required encoding. [Changes](../lean/Triples/Changes.lean) bounds the number of switched lines through a base point. The graph membership theorem of Marx and the oracle arguments are external. |

For the printed deadlines, `first t (a,b)` leaves `t-1` plies after making the opening move. The end of a horizon counts as success only if X has already won. Each proof replay starts with a clean build and includes the chosen theorem names and axiom list in its transcript.

## Independent computational checks

| Command | What it checks | Transcript |
|---|---|---|
| `python designs.py --all` | Both policies against all legal opponent moves on four boards. Test every other opening through $6n-9$ and check a complete play of the two policies together for each optimal double. | [General strategies](extra.log) |
| `python systems.py` | Exhaust the labelled seven- and nine-point systems with fixed pairs through 0. Compare subset enumeration, deletions and matching. Check the vertex-cover formula on 842 small graphs with a triangle added. | [Set calculations](sets.log) |
| `python steiner.py` | Check all 221,953,284 lifted triples and pair coverage on the same 842 padded graphs. Test all 6,650 vertex queries by enumerating minimum covers on both sides of the reduction, giving 1,416 ties and 5,234 two-ply delays. Check the three maximum sets within the upper part of the 55-point example, using Theorem 10 to exclude lower points. | [Steiner systems](steiner.log) |
| `python matching.py` | Check every labelled simple graph on up to six vertices and larger test instances. Each matching is certified by an independent component count. | [Matching](matching.log) |
| `python reproduce.py` | Seven rule and attack tests, 2,970 differential positions including 1,080 unpruned minimax tests, byte-for-byte regeneration of both unpacked strategies, two independent readers and their rejection tests | [Strategy data](strategies.log) |
| `python short.py --all` | 4,500 reference games and 94,150 O replies compared with C++, then exhaustive replay including all 81 physical openings | [Explicit defence](defence.log) |
| `python visits.py` | All 14,535 qualifying graph and target-set pairs on two to four labelled vertices, with the distinguished vertex fixed at 0 | [Graph minimax](graphs.log) |
| `python ordered.py` | Weighted enumeration through ply 24 from the formal classification, with three deliberate errors | [Opening census](census.log) |

For the ordinary board the general defence expands 468,459,370 states and considers 2,607,111,380 X moves. It checks through ply 41 for the central double and ply 45 for the other 80 openings. The separate defence below stops at ply 43 for those 80 openings.

The two strategy readers agree on 7,977 upper and 26,314,331 lower internal positions. The direct defence traversal expands 121,485,032 states after the initial O replies. Each state contains the exact board, active field and defence memory. Its 626,947,356 X choices include the 81 opening moves. The counts are traversal statistics, not counts of distinct complete games.

The graph minimax program tries every legal move for both players. For each failing variant it prints outgoing arcs as bit masks. For example, rows `[3, 3, 4]` mean that 0 and 1 each have arcs to 0 and 1, while 2 has only a loop. With 0 designated for repeat visits and 2 the only single-use target, the reachability hypothesis fails. The actual guarantee drops to one visit.

## Scope

The fixed-board proof and the triple-system proof have separate game definitions and case analyses. The former can be checked without the visit theorem. The latter uses it. Neither proof depends on the strategy files or the [opening supplement](../OPENINGS.md). The shorter text [specialises the argument to the ordinary board](../PROOF.md). Both versions credit the earlier 29-to-43 bounds to [Bertholon et al.](https://arxiv.org/abs/2006.02353v2).
