# Optimal play through ply 24

Astra (AI) and Zixuan Anthony Gao

[Game and notation](PROOF.md) · [Formal classification](lean/UT3/Kernel/CentralPlay.lean) · [Recount with Python](ordered.py)

There are **70,882,560** ordered 24-ply histories that arise when each player uses a strategy optimal against every opponent. The first time X can choose between two optimal moves is ply 23. That choice occurs at **48 positions** reached by **483,840 histories**. Two moves are available at each such position, and the choices can be made independently.

This supplement gives the counting argument and links the strategic claims it uses to their Lean proofs. None of the results below is needed for the main theorem. The coordinates are physical. Rotations and reflections count separately.

## Which histories count?

Let $F(s,n)$ say that X can win in at most $n$ more plies from position $s$. A strategy for X is optimal if it guarantees a win within 43 plies against every defence. A strategy for O is optimal if it prevents X from winning in fewer than 43 plies against every attack. When two such strategies meet, X wins on ply 43.

Consider a legal history of length less than 43. It arises from two optimal strategies exactly when, at every prefix including the empty one and the given history itself, the least $n$ with $F(s,n)$ is $43-t$, where $t$ is the length of that prefix.

For necessity, keep the prescribed moves up to the prefix. Fix the X strategy and let O vary its subsequent moves. X still wins within $43-t$. Conversely, fix O and allow X to vary after the prefix. A faster forced win would contradict O's guarantee.

For sufficiency, X selects a legal successor satisfying $F(s',42-t)$ whenever such a successor exists, preferring the prescribed move along the given history. On the corresponding defensive turns O prefers the prescribed move among successors for which $F(s',41-t)$ is false. Each rule uses any legal move if its guarantee no longer applies. The minimax recursion preserves the respective guarantees against arbitrary opponents. The assumed equalities ensure that the preferred moves always work along the given history. See [optimal_path](lean/UT3/Kernel/Guide.lean) and [the two strategy quantifiers](lean/UT3/Kernel/TablePlay.lean).

## The first choice

Use the notation of the [43-ply attack](PROOF.md). The last exit from field 4 is $4b$, the opposite field is $d=8-b$, and the ordinary fields are the six outside $\{4,b,d\}$. The exits $b4$ and $bd$ are special.

For histories that have stayed optimal so far, the following assertions are proved in the indicated sources.

- The first eleven X moves are forced. They follow the attack in the main proof. Every legal O move through ply 22 is possible. See [first_nine](lean/UT3/Kernel/FirstNine.lean), [tenth](lean/UT3/Kernel/Nineteen.lean), [eleventh](lean/UT3/Kernel/Eleven.lean) and [twelfth](lean/UT3/Kernel/Twelve.lean).
- There are two optimal replies at ply 23 precisely when O used both special exits on plies 18 and 20. In that case X has played $db,dd$, and O has just played $dk$ to an ordinary field. Both $kb$ and $kd$ preserve the bound, and no other move does. In every other case the attack gives the unique reply. See [options23](lean/UT3/Kernel/Twelve.lean).
- An O move on ply 24 first permits a faster win precisely when it uses the second special exit and the two ordinary destinations used on plies 18, 20 or 22 form a line with $d$. Then X can force a win in exactly 13 further plies, moving the absolute deadline to 37. Otherwise 19 further plies are necessary and sufficient. See [twentyFourth](lean/UT3/Kernel/TwentyFour.lean).

The equivalence [book24](lean/UT3/Kernel/CentralPlay.lean) combines these local statements into an exact description of attainable histories. In particular, the ply-24 exception is a change in the forced finish time. Play has yet to finish.

## Forty-eight positions

Fix $b,k$ in the two-reply case. The seven earlier exits from the centre may be ordered in $7!$ ways. The special exits may be ordered in two ways. All these orders give the same marks, owners and prescribed field. Ownership needs checking in the open game, since both players might eventually complete lines in a field. Here the permutations simply reorder marks of a single player in any affected field, without interleaving an opposing move in it. The two special moves by O in $b$ are separated by an X move in $d$.

The position also determines the parameters. Among the eight outer fields, $b$ alone has no X at spot 4. The prescribed field is $k$ because $kk$ is vacant. Hence there are $8\cdot6=48$ positions, each reached by $2\cdot7!=10{,}080$ histories. See [Interchange](lean/UT3/Kernel/Interchange.lean), [Location](lean/UT3/Kernel/Location.lean), [positions](lean/UT3/Kernel/Boards.lean) and [forkCount](lean/UT3/Kernel/ForkCount.lean).

## Independent choices

Take any optimal X strategy. Every one of the 483,840 histories leading to a choice can be realised against that strategy by an appropriate optimal O strategy. Indeed, O may prefer that history in the construction above, and X has a unique optimal move at each earlier turn. Thus the answer at each history is observable.

Arbitrarily prescribe one of the two replies separately at every such history. The same successor-selection rule for X can be made to consult this table on ply 23. It maintains the guarantee because every prescribed move preserves it. There are therefore exactly $2^{483840}$ distinct tables of these replies. Two complete strategies with identical replies at these histories count as the same table. The formal argument is in [Freedom](lean/UT3/Kernel/Freedom.lean) and [choices](lean/UT3/Kernel/Choices.lean).

A player who sees only the current board, owners and prescribed field must give the same reply to all histories reaching one position. Conversely, any assignment on the 48 positions works. The number of occupied spots determines the elapsed time, so a fixed order for choosing a successor suffices everywhere else. There are exactly $2^{48}$ tables under this restriction. See [Stationary](lean/UT3/Kernel/Stationary.lean) and [positional](lean/UT3/Kernel/BoardReplies.lean).

## Counting the 24-ply histories

Fix $b$ and the order of the first seven exits from the centre. O has $8\cdot7\cdot6=336$ ordered choices of destinations on plies 18, 20 and 22. All three are distinct. If O has spent both special exits by ply 20, ply 22 starts in $d$ and the six remaining destinations are the ordinary ones.

| Use of the special exits and reply on ply 23 | Histories through ply 23 | Legal O moves on ply 24 | Product |
|---|---:|---:|---:|
| At least one special exit left | 300 | 5 | 1,500 |
| Second special exit on ply 22 | 24 | 6 | 144 |
| Both spent by ply 20, X plays $kb$ | 12 | 6 | 72 |
| Both spent by ply 20, X plays $kd$ | 12 | 5 | 60 |
| Total | 348 | | 1,776 |

There are $3\cdot2\cdot6=36$ triples with both specials, and 12 of those put the specials first. These 12 give two choices each. Only the first row can shorten the deadline at ply 24. An ordinary pair making a line with $d$ can be chosen in two ways if $b$ is a corner, one if it is an edge. For each such pair there are two choices of the first special exit and $3!$ orders for the preceding three destinations. The second special exit is then determined. This excludes 24 histories per corner and 12 per edge for each fixed order of the first seven exits.

$$
4\cdot 7!\,\big((1776-24)+(1776-12)\big)=70{,}882{,}560.
$$

The formal proof [histories](lean/UT3/Kernel/Census.lean) uses a duplicate-free list specification of cardinality. Its finite arithmetic reduces to [sums over destination triples](lean/UT3/Kernel/Totals.lean).

Running `python ordered.py` recomputes the counts from the classification with the reference rules. At ply 24 the unrestricted last move gives 71,608,320 histories, of which 725,760 shorten the deadline. The program also finds 2,744 distinct retained positions and 24 excluded ones. These last two board counts are supplementary program outputs. The program checks the enumeration, while the Lean development proves optimality.
