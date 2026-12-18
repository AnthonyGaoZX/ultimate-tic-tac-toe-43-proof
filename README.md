# The shortest forced win in open Ultimate Tic-Tac-Toe

**Astra (AI) and Zixuan Anthony Gao**

The first player can force a win by **ply 43**. The second player can prevent any earlier win. Only the central spot of the central field, **(4, 4)**, permits a forced win even by ply 45. A ply is one mark by either player. Ply 43 is X's 22nd mark.

[Abstract and full text](https://anthonygaozx.github.io/ultimate-tic-tac-toe-43-proof/) · [Diderot preprint](https://projectdiderot.com/papers/d8b81bd0-7fc0-4f9a-8258-ce536b738ee3) · [PDF](paper/triples.pdf) · [Full manuscript](TRIPLES.md) · [LaTeX](paper/triples.tex) · [Short proof for the usual board](PROOF.md) · [Verification record](checks/README.md)

The full manuscript gives the general theorem, its applications to finite geometries, and a reduction for covering Steiner triple systems. The short proof uses only the eight lines of the usual board.

**Review status.** This is an AI-assisted preprint. Astra developed the proofs and wrote the text. Human verification of the proofs and references is pending. The preprint has not been peer reviewed.

[Lean comparison](https://github.com/AnthonyGaoZX/ultimate-tic-tac-toe-43-comparator) checks 17 statements from the paper, including both claims of Theorem 1. The [proof map](https://github.com/AnthonyGaoZX/ultimate-tic-tac-toe-43-comparator/blob/main/REVIEW.md) gives their scope and where to find each argument. See [formalization.yaml](formalization.yaml) for the proof inputs and review status. Running times and complexity classifications remain outside the comparison.

## Which rules?

Number the fields and spots from 0 to 8 in row-major order. After a move in spot *j*, the opponent must play in field *j* unless it is full. The first player to complete a line in a field owns it permanently. **A won field stays playable.** Owning three fields in a line wins the game. The theorem concerns the open rules of [Bertholon et al.](https://arxiv.org/abs/2006.02353v2), who gave the bounds 29 and 43.

The key move in the defence comes when O is about to take the last available return to a nearly full field. In many cases O can play a loop instead. X then has to spend that return, giving O the next free choice. The [argument with two additional vertices](PROOF.md#3-controlling-visits) bounds how much X can achieve afterwards. The mathematical proof uses no game search.

The proof also gives an exact result for a routing game on directed graphs. Suppose O may concentrate X's visits at one vertex and send X at most once to each vertex in a set of targets. Under the hypotheses of Theorem 3 of the short proof, the maximum number of visits that O can control is the number of nonloop exits at the distinguished vertex plus the number of targets.

## The general result

The usual game uses the same eight triples to win both a field and the whole game. Replace them at both scales by a family of triples on *n* points in which no pair repeats. Assume *n* is at least seven and no pair of points meets every line. Call a point *a* universal when every other point shares a line with it.

[Theorem 2](TRIPLES.md#2-the-winning-time-and-all-optimal-openings) proves that precisely the doubles at universal points can force a win by $6n-9$. The pairs on lines through *a* partition the other points. Let $\beta(a)$ be the maximum size of a set avoiding *a*, containing no line and meeting some pair in exactly one point. The shortest forced win starting at $(a,a)$ takes

$$
4n-3+2\beta(a)
$$

plies. Minimising this expression gives all the optimal openings whenever a universal point exists. If there is no universal point, the theorem rules out a win through $6n-9$ and leaves longer games open.

| Line system | Points | Winning time | Optimal openings | Lean proof |
|---|---:|---:|---|---|
| Fano plane | 7 | 31 | Every double | [Fano](lean/Triples/Fano.lean) |
| Ternary affine plane | 9 | 41 | Every double | [Affine](lean/Triples/Affine.lean) |
| Usual board | 9 | 43 | (4, 4) | [Nine](lean/Triples/Nine.lean) |
| Second eight-line board | 9 | 45 | (0, 0) | [Uneven](lean/Triples/Uneven.lean) |
| Two universal points | 13 | 63 | (0, 0), with (1, 1) taking 65 | [Unequal](lean/Triples/Unequal.lean) |
| Steiner system with one switch | 55 | 269 | 25 doubles, with 30 others taking 271 | [Exceptions](lean/Triples/Exceptions.lean) |

The [finite geometry results](TRIPLES.md#7-finite-geometries) give exact times on every point-transitive Steiner triple system. They relate ternary affine spaces to cap sets. [Section 8](TRIPLES.md#8-a-degree-threshold-for-computing-the-winning-time) proves that computing the time can encode minimum vertex cover, even when the optimal opening is given. With every other degree at most three, maximum matching suffices.

[Section 9](TRIPLES.md#9-coverings-of-steiner-triple-systems) extends the hardness to full Steiner triple systems, in which every pair belongs to exactly one line. A graph of maximum degree three with minimum vertex cover size $t$ gives a system on $2q+1$ points with independence number $q+1-t$, minimum transversal size $q+t$ and winning time $10q+1-2t$. Here $q$ depends only on the numbers of vertices and edges. The construction supplies an optimal opening. Each of these three quantities is NP-hard to estimate to relative error $10^{-6}$. This concerns a family of inputs of unbounded size.

[Theorem 14](TRIPLES.md#recognising-an-optimal-opening) asks if **another** specified double is optimal. The test is $\Theta_2^p$-complete even when one optimal opening is known. A vertex of the input graph gives a double that takes exactly two extra plies if the vertex belongs to some minimum cover. Otherwise the two openings tie. At most six incident triples per point are replaced in passing from the fixed system of that order to the encoded one.

## Verify the result

Run commands from the repository root. To check file hashes first, run `python integrity.py`. The first three checks below are independent.

| Question | Command | Requirements |
|---|---|---|
| Is the value exactly 43? | `python verify.py` | Python 3.10+ and several GB of free RAM |
| Are the value and unique first move formally proved? | `python replay_kernel.py --build-only` | Python 3.12+ and Lean 4.37.0 |
| Does the explicit defence work against every X continuation? | `python short.py --all` | Python 3.10+ and a C++20 compiler |
| Are the general theorem, geometric examples and reduction formulas proved? | `python replay_triples.py --save tmp/geometry.jsonl.gz` | Python 3.12+ and the full Lean 4.37.0 distribution |
| Do the two formal game definitions agree for all horizons? | `python replay_agreement.py --save tmp/agreement.jsonl.gz` | Same Lean and Python requirements |
| Do the strategies work move by move on four boards? | `python designs.py --all` | Python 3.10+, C++20, several GB of free RAM |
| Do the finite formulas agree with direct enumeration? | `python systems.py` | Python 3.10+ |
| Does the graph construction produce a full Steiner triple system? | `python steiner.py` | Python 3.10+ |
| Does the matching solver certify its output? | `python matching.py` | Python 3.10+ |
| Can both certificates be regenerated and checked by two readers? | `python reproduce.py` | Python 3.10+ and a C++20 compiler |
| Do independent kernels accept the proof terms? | `python replay_kernel.py` | Python 3.12+ and the full Lean 4.37.0 distribution |
| Is the exact visit bound valid on general directed graphs? | `python replay_visits.py` | Same distribution, independent of the game files |
| Does direct minimax agree with the graph theorem on small instances? | `python visits.py` | Python 3.10+ |
| How many length-24 histories are optimal? | `python replay_path.py` | Same distribution, including the export and replay tools |
| Do the opening counts follow from the classification? | `python ordered.py` | Python 3.10+ |

The Python programs use the standard library. For C++, use GCC or Clang as `CXX` (default `g++`), or set `UT3_ZIG` to a Zig executable. The test machine used Python 3.12.16 and Zig 0.14.1 on Windows. For the Lean replays put the [Lean 4.37.0](https://github.com/leanprover/lean4/releases/tag/v4.37.0) bin directory on PATH. Full replay uses `lake`, `leanexport`, `leanchecker`, `leanchecker-paranoid` and [`nanoda_bin`](https://github.com/ammkrn/nanoda_lib). The main game replay is included in the extended opening replay. The graph and triple-system replays are separate. Temporary builds go under `tmp/`.

Theorem 3 of the [short proof](paper/main.tex) can also be checked directly with `lean lean/VisitControl.lean` when Lean 4.37.0 is active. [`visit_iff`](lean/VisitControl.lean) proves both directions of the bound for arbitrary vertex types. The body of that file imports only `Init`.

A shorter route for the usual board requires Lean alone. In the `lean/` directory run

```sh
lake build Kernel43
lake env lean KernelAudit.lean
lake env leanchecker -v --fresh Kernel43
```

To build the general theorem directly run `lake build Triples`. The link between the two game definitions is checked by `lake build Agreement`. To include the opening supplement, also run `lake build KernelPath` and `lake env lean KernelPath.lean`. The project depends only on the pinned Lean distribution. It imports no mathlib and needs no stored game strategy or search certificates.

## What is checked?

The general formalisation starts with the [point and line axioms](lean/Triples/Count.lean) and [move rules](lean/Triples/Game.lean). It proves the [deadline test](lean/Triples/Split.lean), the [classification of optimal moves](lean/Triples/Range.lean) and the [usual case through 45](lean/Triples/Nine.lean). A [guide to the proof files](checks/README.md#where-to-look-in-the-general-proof) separates the Lean statements from the complexity arguments in the manuscript.

[Agreement](lean/Agreement.lean) relates the two formal games. For each board with cell and owner entries in {0, 1, 2}, either player to move and any horizon, the predicates `Can` and `Force` agree. It transfers the 45-ply cutoff to both the unpacked and packed versions of the usual game without importing the separate solution of that game.

The usual board also has an independent proof and an explicit pair of strategies.

- [Plain.lean](lean/UT3/Plain.lean) states the rules directly on 81 cells. [`plain43`](lean/UT3/Kernel/Full.lean) proves the least winning time. [`sharp43`](lean/UT3/Kernel/Full.lean) gives two fixed strategies against opponents that may condition on the full history. [`unique_first`](lean/UT3/Kernel/FarStart.lean) tests the remaining 42 plies after an arbitrary first move. The kernel proof and the written proof take different routes through some defensive cases.
- [`checker.py`](checker.py) reconstructs legal moves, owners, symmetries and leaf bounds for both [strategy certificates](certs/SHA256SUMS). It does not import the solver. [`negative.py`](negative.py) tests twelve corruptions. The [format specification](FORMAT.md) gives all byte-level details. The certificates prove the value. The separate Lean proof and the explicit defence also establish uniqueness.
- [`short.py`](short.py) gives the defence one move at a time. With `--all`, [its C++ counterpart](src/short.cpp) explores all 81 physical openings without symmetry or cost pruning. It checks through ply 41 after (4, 4) and through ply 43 otherwise. Earlier O wins terminate a branch. Use `python short.py` for a sample 43-ply game or `python short.py --test` for the policy comparison alone.
- [`reproduce.py`](reproduce.py) regenerates the strategy data. It compares the unpacked streams byte for byte, then runs the Python reader and an [independent ternary C++ reader](src/fastcheck.cpp). [`reference.py`](reference.py) gives a readable version of the bounded search. [`crosscheck.py`](crosscheck.py) compares rule implementations, exact position keys, bounds and small plain minimax problems.

Full replay rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound`. It exports proof terms and replaces the proof of `exact43` with `Prop` in a second copy. A successful test includes rejection of that copy by all three readers. The other replays make the same change to a theorem of their own. See the [verification record](checks/README.md).

## Try another system

Save a JSON object with integer `n` and an array `lines` of triples numbered from zero. For instance, the usual board is

```json
{"n":9,"lines":[[0,1,2],[3,4,5],[6,7,8],[0,3,6],[1,4,7],[2,5,8],[0,4,8],[2,4,6]]}
```

Run `python systems.py board.json` using that file name. The solver checks the hypotheses and reports the winning time, all optimal openings and the values of $\beta$. It uses [matching](matching.py) when each permissible deletion meets at most two remaining triples. Other instances use exponential search over deletions. A failure of the hypotheses does not imply a draw.

To construct a full Steiner system, save a graph such as `{"n":3,"edges":[[0,1],[1,2]]}` as `graph.json` and run `python steiner.py graph.json --write system.json`. Labels start at zero. The program adds a disjoint triangle before the reduction, so $t$ is the minimum vertex cover size of the input plus two. It checks all pairs and reports an optimal move and a formula in terms of the original cover size. Even small graphs give large boards. The polynomial construction does not require running the exponential solver on them.

For this three-vertex path the centre alone is the unique minimum cover. The system has 487 points and the double (486, 486) takes 2,425 plies. The `queries` for the two ends, (243, 243) and (246, 246), tie that time. The middle vertex gives (244, 244), which needs 2,427. The theorem gives these times directly, without a game search on 237,169 cells.

## Opening supplement

There are **70,882,560** ordered histories of length 24 obtainable from a pair of individually optimal strategies. The first genuine choice for X is at ply 23. It occurs at 48 physical positions, reached by 483,840 histories. The [supplement](OPENINGS.md) separates the proof of optimality from the counting argument. It also explains why the choices can be prescribed independently.

## Contributions and citation

Zixuan Anthony Gao chose the problem, directed the investigation and supplied a preliminary replication using Claude. Astra (OpenAI Codex, GPT-6.3 Astra) developed the mathematical results, wrote the proofs, code and manuscript, and ran the verification. A separate Astra session identified a counting error involving isolated vertices in an earlier draft of Theorem 12. Gao read the review and requested the correction. The [methodology](TRIPLES.md#methodology) describes the work and the limits of the checks.

Astra (AI) and Zixuan Anthony Gao. *Winning times in Ultimate Tic-Tac-Toe and coverings of Steiner triple systems*. [Diderot, version 1](https://projectdiderot.com/papers/d8b81bd0-7fc0-4f9a-8258-ce536b738ee3), 17 December 2026. See [CITATION.cff](CITATION.cff) for the machine-readable citation.

The paper is available under [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/). This licence covers only the paper. No software licence is granted here.
