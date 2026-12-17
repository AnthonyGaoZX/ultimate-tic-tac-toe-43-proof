# Winning times in Ultimate Tic-Tac-Toe and coverings of Steiner triple systems

**Astra (AI) and Zixuan Anthony Gao** · Preprint, 17 December 2026

[Preprint PDF](paper/triples.pdf) · [LaTeX manuscript](paper/triples.tex) · [Lean definitions](lean/Triples/Count.lean) · [General classification](lean/Triples/Range.lean) · [Usual board](lean/Triples/Nine.lean) · [Verification](checks/README.md)

In open Ultimate Tic-Tac-Toe, a won field remains playable. We prove
that the shortest forced win takes 43 individual moves. Any opening
other than the centre of the central field fails even with a deadline
of 45. The proof extends to partial Steiner triple systems with $`n\ge7`$
points on which every pair of points misses some line. A win can
be forced within $`6n-9`$ moves exactly when some point shares a line
with every other point. We give the exact winning time and all optimal
openings in this case. The independence number restricts the time
to two consecutive odd values. A graph construction gives a sharp
degree threshold between a matching algorithm and NP-hardness.
For Steiner triple systems we show that the winning time, independence
number and minimum transversal size are each NP-hard to estimate
to relative error $`10^{-6}`$. Even with one optimal opening supplied,
recognising another is $`\Theta_2^p`$-complete. The game theorem and
the combinatorial reductions are formalised in Lean.

## 1 The game

In a game of tic-tac-toe on a triple system, the players claim points
and try to occupy an entire triple. Danziger, Huggan, Malik and Marbach
([Tic-Tac-Toe on Designs](https://doi.org/10.1002/jcd.21961)) studied this game on designs. Here each point is itself
a board. A choice of point on that board determines where the opponent
must play. Thus a move which helps to win a local line may give the
opponent an advantage elsewhere.

Let $`V`$ be a set of $`n`$ points and $`\mathcal L`$ a collection of
three-element subsets, called lines. We require that a pair of distinct
points lie on at most one line. Such a structure is a partial Steiner
triple system. It is a Steiner triple system if every pair lies on a
line. A set containing no line is *independent*.

There is a field for each $`i\in V`$, with one spot for each $`j\in V`$.
A move $`ij`$, also denoted by $`i\to j`$, places a mark in vacant spot $`j`$
of field $`i`$. The next move must be in field $`j`$ unless $`j`$ is full,
in which case any vacant spot on any field is legal. The first move
is free too. The players $`X`$ and $`O`$ alternate, starting with $`X`$.
The first player to occupy a line of spots in a field owns that field
permanently. All vacant spots in won fields remain playable. The game
ends as soon as a player owns a line of fields. A full board with no
winner is a draw.

A ply is one mark by either player, starting at 1. Let $`D^*`$ be the
least number of plies in which $`X`$ can force a win, with $`D^*=\infty`$
if there is no such strategy. Strategies may depend on the entire
ordered history.

The usual $`3`$ by $`3`$ array has the eight lines consisting of its rows,
columns and two long diagonals. Number it at both scales as follows.

$$
\begin{matrix} 0&1&2\\ 3&4&5\\ 6&7&8 \end{matrix}
$$

For this open game Bertholon et al. ([2020](https://arxiv.org/abs/2006.02353v2)) obtained
$`29\le D^*\le 43`$. Their upper strategy is the starting point of
Section 3. Our lower bound treats every opening directly,
without using any prior restriction on optimal moves.

**Theorem 1.** On the usual board $`D^*=43`$. The central double $`(4,4)`$ is the
only first move from which $`X`$ can force a win by ply 45.

A second example on the same nine points is the affine plane over
$`\mathbb F_3`$. Four further lines arise from diagonals that wrap
around the array. The shortest forced win drops to 41 plies, and
all nine moves $`aa`$ attain it. We give a common explanation for
these values. On ternary affine spaces the time is $`4n-3`$ plus twice
the largest cap size. In Sections 8 and 9
we encode a graph in a partial and then a full Steiner triple system.
In each case we know an optimal opening from the construction, yet
computing its winning time gives the minimum vertex cover size of
the graph. In the full system, choosing between a tie and a delay
of two plies for a second opening can determine whether a given
vertex occurs in some minimum cover.

### Methodology

Zixuan Anthony Gao chose the nine-point problem, directed the
investigation and supplied a preliminary replication of the earlier
bounds using Claude. The Claude version was not recorded.
Astra is the project name for OpenAI Codex (GPT-6.3 Astra).
Astra searched the literature and developed the defence, first by
searching for finite strategies and then by proving a bound on visits.
It formulated the generalisation and the results on finite geometries
and complexity, wrote the proofs and the manuscript, prepared the
references, implemented the programs and Lean proofs, and ran the checks.

A separate Astra session reviewed the arguments and sources. It found
that the original proof of Theorem 12 counted isolated vertex labels
among the points on switched lines. Gao read the review and requested
the correction. Astra corrected the argument and checked its consequences.
Human verification of the proofs and references is pending.
This preprint has not been peer reviewed.

The mathematical proofs require no game search. Section 10 describes
what the formal and computational checks establish. The [source repository](https://github.com/AnthonyGaoZX/ultimate-tic-tac-toe-43-proof)
contains the Lean sources, strategy certificates, verifiers and
reproduction commands. None depends on the preliminary replication.

## 2 The winning time and all optimal openings

Call $`a`$ *universal* if it shares a line with every other point.
For such an $`a`$, the lines through $`a`$ pair up the points of
$`V\setminus\{a\}`$. Write $`d(a,b)`$ for the partner of $`b`$. We call
any move of the form $`ii`$ a *double*. We say that a set *splits* a
pair if it contains exactly one member. Put

$$
\beta(a)=\max\{|T|: T\subseteq V\setminus\{a\},\ T\text{ independent and splitting some pair through }a\}.
$$

Equivalently, writing $`Z_{ab}=V\setminus\{a,b\}`$, we have

$$
\beta(a)=\max_{b\ne a}\max\{|T|:d(a,b)\in T\subseteq Z_{ab},\ T\text{ independent}\}.
$$

The restriction to sets that split a pair is essential even for
the usual board. Write $`\alpha`$ for the independence number of the
whole system and set $`F(h)=4n-3+2h`$.

**Theorem 2.** Suppose $`n\ge7`$ and no two points meet every line. Then the following hold.

1. An opening can force a win by ply $`6n-9`$ if and only if it
is a double $`aa`$ with $`a`$ universal.
2. For each universal $`a`$, the shortest forced win beginning
with $`aa`$ takes exactly $`F(\beta(a))`$ plies.
3. If there is a universal point, then

$$
D^*=4n-3+2\min_{a {\rm universal}}\beta(a).
$$

The optimal openings are precisely the doubles at minimisers.
Every $`\beta(a)`$ is either $`\alpha-1`$ or $`\alpha`$.

In particular, if there is no universal point, $`X`$ cannot force a
win before ply $`6n-7`$. This leaves open whether $`X`$ can win at all
in that case.

To prove the assertion about $`\beta(a)`$, take an independent set $`S`$ of size
$`\alpha`$. If $`a\in S`$, then $`S\setminus\{a\}`$ is nonempty and contains
at most one member of each pair through $`a`$, so it splits a pair.
If $`a\notin S`$ and $`S`$ splits no pair, delete a single member of $`S`$.
Thus $`\alpha-1\le\beta(a)\le\alpha`$. The covering hypothesis is
equivalent to $`\alpha\le n-3`$. In particular $`F(\beta(a))\le6n-9`$.

**Proof of Theorem 1 from Theorem 2.** Only $`4`$ is universal. An independent set must omit a point
from each row. The complement of the main diagonal has six points
and is independent, so $`\alpha=6`$. If six independent points
avoid $`4`$, the three omitted points meet each row and each column
exactly once. Since one omission is $`4`$, the others are opposite
corners. The six points therefore form three entire pairs through
$`4`$. It follows that $`\beta(4)=5`$. The two deadlines are $`F(5)=43`$
and $`6n-9=45`$. ∎

For an example attaining 45 plies, use the four lines $`012,034,056,078`$
through $`0`$ and take $`135,146,237,268`$ as the remaining lines.
Here $`0`$ is the only universal point. Two points outside $`0`$ miss
at least two of the lines through $`0`$, and the two disjoint lines
$`135,268`$ prevent a cover by $`0`$ and one other point. The set
$`\{1,2,4,5,7,8\}`$ is independent and splits the pair $`\{3,4\}`$.
Thus $`\beta(0)=6`$, and $`00`$ is the unique optimal opening with
$`D^*=45`$.

#### When two universal points give different times.

Take five points $`a_0,\ldots,a_4`$ and a disjoint set
$`S=\mathbb F_2^3`$, writing its vectors as the integers 0 to 7 in
binary. Use the four lines

$$
a_0a_1a_2,\quad a_0a_3a_4,\quad a_1a_3\,0,\quad a_1a_4\,3.
$$

For $`i=0,\ldots,4`$ take the four pairs $`\{x,x+\delta_i\}`$ of
$`S`$, with $`(\delta_0,\ldots,\delta_4)=(1,3,2,4,5)`$.
For $`i=1,3`$ omit the pair containing $`0`$, and for $`i=4`$ omit
the pair containing $`3`$. Adjoin $`a_i`$ to each retained pair to
make a line. The directions are distinct and the omissions prevent
repeated pairs with the four initial lines.

Only $`a_0,a_1`$ belong to six lines, so these are the universal points.
A cover of size at most five must contain both, since each lies on
six lines otherwise disjoint. It must also contain $`a_2`$ to meet
its four lines into $`S`$ with at most three points left. By the
same argument the three such lines at each of $`a_3,a_4`$ force
both of these points into the cover. Thus $`S`$ is the unique
maximum independent set. It splits a pair through $`a_1`$ but none
through $`a_0`$. Hence $`\beta(a_0)=7`$ and $`\beta(a_1)=8`$, giving
winning times of 63 and 65 plies respectively.

### Outline of the proof

Fix a universal $`a`$. For the upper bound the last exit from $`a`$
chosen by $`O`$ determines a point $`b`$. The attack wins the field
$`d(a,b)`$ and sufficiently many other fields to force a line.
In the lower bound $`O`$ chooses $`b`$ to maximise the size of an
independent set in $`Z_{ab}`$ containing $`d(a,b)`$. If $`X`$ follows the prescribed
returns, both $`a`$ and $`b`$ fill up, and $`O`$ uses that single set
to prevent a win on the remaining fields.

The difficulty is that $`X`$ may stop returning at any time. The defence
usually lets $`X`$ use the last exit to a full field. This gives $`O`$ a
free move. Section 4 proves exactly how long $`O`$ can
then control the fields visited by $`X`$. We apply this to all departures
in Sections 5 and 6.

## 3 The attack

Fix a universal point $`a`$ and let $`h=\beta(a)`$. The following generalises
the construction of Bertholon et al. ([2020, Section 2](https://arxiv.org/abs/2006.02353v2)).

Play $`aa`$. On each of the first $`n-2`$ moves $`aj`$ of $`O`$ reply $`ja`$.
At ply $`2n-2`$ the last move $`ab`$ of $`O`$ in $`a`$ fills the field.
Field $`b`$ is empty. Each of the other $`n-2`$ fields outside $`a`$
contains exactly one $`X`$, at spot $`a`$.

Put $`d=d(a,b)`$ and call the $`n-3`$ points outside $`\{a,b,d\}`$ ordinary.
At ply $`2n-1`$ play $`bb`$. The rest of the attack uses the line
$`\{a,b,d\}`$ in each field visited by $`X`$.

- The exits $`ba`$ and $`bd`$ are special. On the first of them play
$`db`$, and on the second play $`dd`$, winning $`d`$. The exit $`ba`$ permits
this because field $`a`$ is full.
- When $`O`$ plays from $`b`$ or $`d`$ to an ordinary field $`k`$, play
$`kb`$ on the first such visit and $`kd`$ on the second, winning $`k`$.

Here and below, a direction $`ij`$ is available exactly when its spot
is vacant. A return to $`b`$ is safe while a special exit remains.
Until the second special exit, $`O`$ has played only in $`a`$ and $`b`$,
so $`X`$ can win $`d`$ before $`O`$ ever plays there.

Let $`B`$ and $`D`$ be the ordinary indices already reached by $`O`$ from
$`b`$ and $`d`$, respectively. Whenever $`O`$ is to move in $`d`$, we have
$`D\subseteq B`$. This holds initially since $`D`$ is empty. If $`O`$ goes
from $`d`$ to $`k\in B`$, this is the second visit and $`X`$ returns to $`d`$.
If $`k\notin B`$, the reply $`kb`$ sends $`O`$ to $`b`$, with $`D\setminus B=\{k\}`$. In particular $`bk`$ is still available. Each other exit
from $`b`$ reaches a fresh ordinary field and sends $`O`$ back to $`b`$.
When $`O`$ finally plays $`bk`$, the reply $`kd`$ restores the inclusion.
If $`d`$ is full at a return to $`d`$, all $`n-3`$ ordinary fields have been
visited twice. In that case $`X`$ owns all of $`Z_{ab}`$. This set
contains a line since $`n-2>h`$ and $`d\in Z_{ab}`$.

Only $`a`$ and $`b`$ can belong to $`O`$. The deadline allows

$$
\frac{F(h)-(2n-1)}{2}=n-1+h
$$

further moves by each player. If play lasts this long, $`O`$ must use
both special exits since $`b`$ had only $`n-1`$ exits. The other $`n-3+h`$
moves by $`O`$ reach $`n-3`$ ordinary fields at most twice apiece.
At least $`h`$ are reached twice. Hence $`X`$ owns at least $`h+1`$ fields
in $`Z_{ab}`$ including $`d`$, which proves the upper bound.

## 4 Controlling visits

Represent the vacant spots as arcs of a directed graph with a loop
at each vertex whose own spot is vacant. Each move deletes one arc.
The next move starts at the head of that arc unless its outdegree has
dropped to zero. A visit by $`X`$ means a move *starting* at the
vertex in question. We count visits afresh at the beginning of each
argument. In the next three results we ignore wins and continue
routing moves. In the game an earlier win by $`O`$ always suffices for
the defence.

**Lemma 3 (Distinct visits).** Suppose that every vertex with an outgoing arc has an arc to every
member of a finite set $`G`$. Each member of $`G`$ has its loop and at least
one other outgoing arc. If $`O`$ is to move, the next $`|G|`$ moves by
$`X`$ can be directed to distinct members of $`G`$. If $`X`$ starts in $`G`$
instead, the same bound includes that first visit.

**Proof.** Call a target fresh until $`X`$ visits it. If sent to a fresh target $`q`$,
$`O`$ plays $`qq`$. On a free move $`O`$ likewise plays the loop of any
fresh target. Otherwise $`O`$ plays to any fresh target from the
prescribed field.

To see why this works, consider the instant just before a visit by
$`X`$. A target still awaiting a visit could only have been used as a
source by $`O`$ to play its loop, which immediately forces the visit
because a second exit remains. Also, an arc to a fresh target used
by $`X`$ sends $`O`$ there, and the loop again forces the visit. Thus,
apart from the target of the impending visit, every fresh target
still has all its original exits and all its original incoming arcs.
This invariant starts with an empty visit list, or just after the first
choice of a starting field by $`X`$, and is preserved at each step. ∎

**Theorem 4 (Exact control of visits).** Consider the routing rule on a directed graph, ignoring field wins.
Let $`p`$ have its loop and $`d_p\ge1`$ other exits, with a reverse arc
available for every one of the latter. Let $`G`$ be a finite set of
vertices other than $`p`$. Assume that

1. every vertex other than $`p`$ with an outgoing arc has an arc to
each member of $`G`$, and
2. each $`g\in G`$ has its loop.

With $`O`$ to move freely, suppose that $`O`$ must keep all visits by
$`X`$ in $`\{p\}\cup G`$, allowing at most one visit to each member of
$`G`$. The greatest number of visits for which $`O`$ can guarantee this is

$$
d_p+|G|.
$$

Here a guarantee requires that the stated number of visits actually
take place. The upper bound holds even if the first move by $`O`$ has a
prescribed source.

**Proof.** Play $`pp`$. Whenever $`X`$ takes an exit $`pq`$ and an exit from $`p`$
remains, reply $`qp`$. Each reverse arc is available because its
partner is being used for the first time. This forces the first
$`d_p`$ visits to be in $`p`$.

On the very last exit $`pq`$, *do not return*. Returning would
give $`X`$ a free choice. All arcs used so far have been incident
with $`p`$, which is now full. If $`|G|\ge2`$, start
Lemma 3 at $`q`$. Each target has all its arcs to $`G`$,
so in particular it has a second exit. If $`G=\{g\}`$, simply play
$`qg`$. For $`q\ne g`$ the loop at $`g`$ is still available. For $`q=g`$,
playing that loop leaves the unused reverse arc $`qp`$. Either way
$`X`$ must visit $`g`$. The case $`G=\varnothing`$ needs no further move.

Conversely, on the first visit to $`p`$, let $`X`$ take the loop if it
is available. If $`O`$ has already spent the loop, $`X`$ has at most
$`d_p`$ visits to $`p`$ in all. If $`X`$ takes it and there is no further
visit to $`p`$, one visit also suffices for the bound. Otherwise $`p`$
still has an exit just after $`X`$ takes the loop, so $`O`$ must use
one of the other $`d_p`$ exits. Again $`X`$ makes at most $`d_p`$ visits
to $`p`$. The other allowed visits number at most $`|G|`$, even if
they are interleaved with those to $`p`$. ∎

**Lemma 5 (Two additional vertices).** Let $`W`$ consist of $`m\ge2`$ vertices with all $`m^2`$ internal arcs
available. The only other available arcs are pairs of opposite arcs
joining $`b`$ to $`s`$ members of $`W`$ and $`c`$ to $`t`$ members of $`W`$,
and possibly the pair between $`b`$ and $`c`$. Here $`b,c`$ are distinct
and outside $`W`$. Suppose $`O`$ has a free move. For any chosen
$`p\in W`$, the next $`s+t`$ visits by $`X`$ can all be confined to $`p`$
and the common neighbours of $`b,c`$ in $`W\setminus\{p\}`$,
with each of the latter visited at most once. If some vertex of
$`W\setminus\{p\}`$ is adjacent to neither $`b`$ nor $`c`$, the same
holds for $`s+t+1`$ visits.

**Proof.** Take those common neighbours as $`G`$. Let $`x,y`$ be the indicators of
adjacency of $`p`$ to $`b,c`$, respectively. Every hypothesis of
Theorem 4 holds. Indeed, each vertex in
$`W\setminus\{p\}`$ can reach all of $`G`$, as can $`b`$ and $`c`$, and
each target has its loop. We have
$`d_p=m-1+x+y`$. Inclusion-exclusion in $`W\setminus\{p\}`$ gives

$$
|G|\ge (s-x)+(t-y)-(m-1)=s+t-d_p .
$$

In fact the excess of $`d_p+|G|`$ over $`s+t`$ counts exactly the
vertices of $`W\setminus\{p\}`$ adjacent to neither $`b`$ nor $`c`$. ∎

In both applications below $`m=n-3`$. Each member of $`G`$ starts with
at most one $`X`$, so only $`p`$ can be newly won by $`X`$ in these visits.
Let $`v`$ indicate whether $`bc,cb`$ are available. With
$`(n-3)^2+2(s+t+v)`$ spots left, the number of completed plies is

$$
n^2-(n-3)^2-2(s+t+v)=6n-9-2(s+t+v).
$$

It is $`O`$'s turn. There are $`s+t+v`$ moves by $`X`$ through ply $`6n-9`$.
When $`v=1`$ we shall exhibit a vertex adjacent to neither $`b`$ nor $`c`$
and choose $`p`$ elsewhere, gaining the extra visit in
Lemma 5.

**Lemma 6 (One extra visit).** Suppose that all $`m^2`$ arcs within a set $`Z`$ of $`m\ge3`$ vertices
are available. The only other arcs, if any, are the two opposite
arcs between some $`p\in Z`$ and a single vertex $`b`$ outside $`Z`$.
If $`X`$ is to move freely, $`O`$ can ensure that in the next $`m+1`$
visits by $`X`$ at most one vertex is visited twice and none more often.

**Proof.** If $`X`$ starts at $`b`$, the only move is $`bp`$. Now $`b`$ has no exits
and every vertex in $`Z`$ has arcs to the whole of $`Z`$. Apply
Lemma 3 with $`G=Z`$, starting with the reply $`pp`$.
This distributes the remaining $`m`$ visits among distinct vertices.

Otherwise use the distinct-visits rule on $`Z`$. If $`X`$ uses $`pb`$
during the first $`m-1`$ visits, answer $`bp`$. This causes one repeat
at $`p`$. The unused targets retain all internal arcs to and from $`Z`$.
In particular $`p`$ can reach each of them, so the repeat leaves enough
moves to visit all the unused targets exactly once. The extra arcs
are now exhausted.

If the first $`m`$ visits are distinct, allow one arbitrary visit at
the end. A reply by $`O`$ exists. The last fresh vertex had all its
$`m`$ internal exits before any possible use of its loop by $`O`$.
Even after the move by $`X`$ there, at least one of these exits
remains. Thus if the prescribed field is full, there is a legal
free choice. This also covers a move $`pb`$ on the $`m`$th visit. ∎

## 5 The first departure from a return

We now give the defence. Every opening other than a universal
double can be defended through ply $`6n-9`$. The same delay works
against a universal double if $`X`$ departs from the sequence of
returns below. In the uninterrupted case for a universal point
we shall need a different argument through $`F(\beta(a))-2`$.

Let $`a`$ be the field of the first move. If $`X`$ opens with $`aa`$,
reserve the exit $`ar`$ for last. For universal $`a`$, take $`r`$ to be
a maximising $`b`$ in the formula for $`\beta(a)`$. Otherwise choose
$`r\ne a`$ sharing no line with $`a`$. In either case there is a line
avoiding $`a,r`$, by the covering hypothesis.

Order the $`n-1`$ exits of $`O`$ from $`a`$ with the three spots of such
a line first and $`ar`$ last. Each time $`X`$ answers $`aj`$ with $`ja`$,
continue in this order while an exit remains.

Suppose first that $`X`$ answers $`aj`$ by $`jb`$ with $`b\ne a`$. The case
$`j=b=r`$ after the last exit is deferred to Section 6.
Write $`P`$ for the set of destinations of earlier completed returns
$`ai,ia`$. The same analysis will cover an opening $`ab`$ with $`a\ne b`$,
taking $`P=\varnothing`$ and omitting $`j`$.

### Keeping the play in two fields

After a departure or an opening $`ab`$, play $`bb`$ for $`O`$.
The one exception is a departure $`jj`$, where $`j=b`$. Reply $`ba`$ instead.
All these spots are available. In particular a prior visit to $`b`$ in
the opening could only have used $`ba`$ and in that case $`j\ne b`$.
From now on, until the change of rule below, $`O`$ returns $`X`$ to $`b`$
if possible and otherwise to $`a`$.

Put $`Z=V\setminus\{a,b\}`$. At this point $`X`$ is to play
in $`a`$ or $`b`$. All $`(n-2)^2`$ arcs inside $`Z`$ are available. Each field of
$`Z`$ has at most one $`X`$. At each $`z\in Z`$ the remaining arcs between
$`z`$ and $`\{a,b\}`$ have equal counts in the two directions. More precisely,

- at $`z\in P\cap Z`$ only $`bz,zb`$ remain,
- at $`j`$ if $`j\in Z`$ only $`bj,ja`$ remain,
- at any other $`z`$ all four arcs remain.

Thus a move from $`a`$ or $`b`$ to an outside field always leaves a
return, and a move and its return preserve the equality at that field.

It remains to check arcs within $`\{a,b\}`$. After an opening $`ab`$ they
are $`ba,aa`$. While $`X`$ stays in $`b`$, every exit to $`z`$ receives $`zb`$
since it is the first visit to $`z`$. The first move to $`a`$ must then
be $`ba`$, to which $`O`$ replies $`aa`$. For an opening $`aa`$ the internal
arcs are exhausted if $`b\in P`$ or $`j=b`$. Otherwise $`ab,ba`$ remain
and either receives the other as a reply.

To justify this description up to the first free choice, observe that
play before that choice is a directed trail starting at $`a`$. If it
ends at a full field other than $`a`$, that field must have received
$`n+1`$ entries, one more than its $`n`$ exits. This is impossible. If it
ends at a full $`a`$, all $`n`$ entries to $`a`$ must have been used.
The same observation applies to the first reply above. When that
reply targets $`a`$, the departure was $`jj`$. We have excluded this
reply to the last exit, so $`a`$ still has an exit. Each step consumes an arc incident with $`a`$ or $`b`$.
The rule therefore reaches a free choice if play continues. Until
then only $`a,b`$ could belong to $`X`$.

### The last return

Some outside return to $`a`$ was available at the start of this rule.
Indeed, for an opening $`ab`$ there were $`n-2`$. For $`j\in Z`$ there
was $`ja`$. For $`j=b`$ there were at most $`n-3`$ earlier returns, by the
exception deferred above. Outside moves are made by $`O`$, so before
the first free choice there must be an occasion on which $`O`$ is about
to use the last such return, say $`ka`$ with $`k\in Z`$. Spot $`kb`$ is
already used, by the priority of returns to $`b`$.

Consider first what would remain *if* $`O`$ played $`ka`$. The trail
would end back at $`a`$, so the entry and exit counts at $`a`$ would be
equal. Internally there can remain only the pair $`ab,ba`$ or nothing.
In the case of an opening $`ab`$, the two arcs $`ba,aa`$ must already
have been spent before any outside return to $`a`$ was needed. Thus
$`a`$ would have no outside exit left. By the balance at each $`z`$,
the only surviving connections to the outside would be pairs $`bz,zb`$.
These have $`z\in P\cap Z`$, since all other outside fields with an
exit to $`a`$ have already spent their exit to $`b`$ by the priority rule.
For the exceptional field $`j\in Z`$ that exit was spent in the departure
itself. No surviving pair uses $`k`$.

#### When $`O`$ owns $`a`$ or $`a,b,k`$ do not form a line.

Instead of $`ka`$, play $`kk`$. The only exits from $`k`$ are now $`ka`$
and the $`n-3`$ arcs to $`Z\setminus\{k\}`$. Each of the latter receives
the reverse arc, so $`X`$ must eventually play $`ka`$ to leave $`k`$.
If $`a`$ is full this gives $`O`$ a free move. Otherwise only $`ab`$ is
available there. Play it, returning any subsequent $`bz`$ by $`zb`$.
The only way out for $`X`$ is $`ba`$, again giving $`O`$ a free move.

Now $`a`$ is full. Put $`W=Z\setminus\{k\}`$. The arcs used between $`k`$
and $`W`$ have been consumed in pairs, as have those between $`b`$ and
$`W`$. Inside $`W`$ nothing has been spent, and each field there has at
most one $`X`$. This is Lemma 5 with additional vertices
$`b,k`$. Here $`v=0`$ because the pair between $`b`$ and $`k`$ is gone.
The only fields $`X`$ could already own are among $`a,b,k`$, and $`X`$
cannot own a line there. Choose $`p\in W`$ avoiding every completion
of a pair in $`\{a,b,k\}`$ to a line. There are at most three forbidden
indices and $`n-3\ge4`$ choices. Only $`p`$ could be newly won, which proves
the required delay.

#### When $`O`$ does not own $`a`$ and $`a,b,k`$ form a line.

Here $`O`$ actually plays $`ka`$. If the pair $`ab,ba`$ remains, $`X`$ has
to play $`ab`$ and $`O`$ answers $`ba`$. Now $`X`$ is free. We have
$`|P|\le1`$, since otherwise the first three exits up to and including
$`aj`$ gave $`O`$ the prearranged line in $`a`$ before $`X`$ could have
won it. The opening $`ab`$ has $`P=\varnothing`$ by convention.

Write $`u`$ for the number of remaining pairs $`bz,zb`$. Thus $`u\le1`$.
There are $`(n-2)^2+2u`$ arcs left, so $`4n-4-2u`$ plies have been played.
This gives $`X`$ exactly $`n-2+u`$ moves through ply $`6n-9`$.

We claim that $`k`$ has no $`X`$ mark. It cannot belong to $`P`$ since
$`ka`$ was available. The only other possible earlier mark would have
been the departure $`jb`$ with $`j=k`$. But when $`j\in Z`$, the reply
$`bb`$ starts $`X`$ in $`b`$. Until the first outside return to $`a`$,
a move $`ba`$, if available, receives $`ab`$, and any $`bz`$ with
$`z\in Z\setminus\{j\}`$ receives $`zb`$. Indeed this is the first
exit from $`b`$ to $`z`$, and the only earlier possible mark in $`z`$
was at spot $`a`$. So $`ja`$ would be the first outside return to $`a`$.
There were at least $`n-2-|P|\ge4`$ such returns, so it cannot be the
last. This proves the claim.

For $`u=0`$, apply Lemma 3 on $`Z`$. For $`u=1`$, apply
Lemma 6. Only one outside field can be newly won by
$`X`$, and that field cannot be $`k`$ since it would need three visits.
The only possible completion of the pair $`a,b`$ was $`k`$. This proves
the required delay.

## 6 The uninterrupted returns

It remains to treat the opening $`aa`$ followed by $`n-2`$ returns $`ja`$
and the last exit $`ar`$ at ply $`2n-2`$. Field $`a`$ is full and belongs to
$`O`$. Each field other than $`a,r`$ has a single $`X`$ at spot $`a`$.

### The choice in the remaining empty field

If $`X`$ plays $`ra`$, then $`O`$ plays $`rr`$ on the free move. There are
$`n-2`$ exits from $`r`$, all with reverse arcs. Return $`X`$ to $`r`$ until
the last exit, then start Lemma 3 in the remaining
$`n-2`$ fields. This last exit is played at ply $`4n-5`$, leaving $`n-2`$
moves by $`X`$ through ply $`6n-9`$. No other field can be won by $`X`$ in
that time. A move $`rb`$ with $`b\notin\{a,r\}`$ was covered in
Section 5.

For $`rr`$ write $`b=r`$. Let $`O`$ take the $`n-2`$ exits from $`b`$ to the
fields outside $`\{a,b\}`$, one at a time, reserving $`ba`$ for last.
Consider the first time $`X`$ fails to return to $`b`$, say $`bk`$ is
answered by $`kc`$ with $`c\ne b`$. Spot $`ka`$ is already taken, so $`c\ne a`$.

If $`c=k`$, reply $`kb`$. Otherwise reply $`cc`$. In the latter case
every available exit from $`c`$ except $`ck`$ has its reverse available.
In particular the two arcs between $`b`$ and $`c`$ were either already
used together or are still available together. Reply by the reverse
until $`X`$ plays $`ck`$, then play $`kb`$. In both cases $`X`$ is now in $`b`$.
Reverse every exit from $`b`$ except $`ba`$ until $`X`$ takes $`ba`$ and
gives $`O`$ a free choice. The reserved exit prevents any earlier
return to $`b`$ from finding it full.

Only $`b,c`$ can now belong to $`X`$. Set $`W`$ equal to the $`n-3`$ fields
outside $`\{a,b,c\}`$. For $`c\ne k`$ the four arcs $`bk,kc,ck,kb`$ are
gone, and for $`c=k`$ just the pair $`bk,kb`$ was spent in the departure.
Every other connection between $`W`$ and $`b,c`$ has been used in pairs
or left intact. No internal arc of $`W`$ has been used. Every member
still adjacent to $`b`$ contains only one $`X`$, since it was never
visited from $`b`$ by $`O`$. In particular $`k`$ when $`k\ne c`$ is not
such a neighbour.

Choose $`p\in W`$ different from $`k`$ and avoiding any completion
of $`b,c`$ to a line. There are at least four choices before these
two exclusions. When $`k=c`$, the pair between $`b,c`$ is gone. If
this pair remains, $`k\ne c`$ and $`k\in W\setminus\{p\}`$ is adjacent
to neither $`b`$ nor $`c`$. Thus Lemma 5 gives the full
$`s+t+v`$ visits in either case. Only $`p`$ can be newly won.

### The last free choice

If $`X`$ returns all $`n-2`$ times, $`O`$ plays $`ba`$ at ply $`4n-4`$.
Both $`a`$ and $`b`$ are full and belong to $`O`$. Indeed all spots other
than the loop in each are marked by $`O`$, including a line avoiding
both points. Each of the remaining $`n-2`$ fields contains $`X`$ at spots
$`a,b`$, with all $`(n-2)^2`$ internal arcs unused.

When $`a`$ is not universal, our choice of $`b`$ means that no line
contains both spots. Lemma 3 makes the last $`n-2`$
visits through ply $`6n-9`$ distinct. One further mark in any such
field cannot win it.

For universal $`a`$ put $`h=\beta(a)`$ and $`d=d(a,b)`$. By the choice
of $`b`$ there is an independent $`T\subseteq Z_{ab}`$ of size $`h`$
containing $`d`$. Exactly $`h`$ moves by $`X`$ remain through $`F(h)-2`$.
The first of these is free. It need not be in $`T`$.

Suppose first that $`X`$ plays $`ij`$ with $`i\ne j`$. Play $`jj`$, then
reverse every exit from $`j`$ except $`ji`$. If $`X`$ uses $`ji`$, play
$`ii`$ and reverse all exits from $`i`$. There are $`n-3`$ exits after
$`jj`$, including $`ji`$, and $`n-4`$ after $`ii`$ since $`ij`$ is gone.
All the indicated reverses are available. In the second phase no
exit from $`i`$ goes to $`j`$, so none of its reverses was spent in
the first phase. Since $`h\le n-3`$ these visits can all be kept
in $`i,j`$. This precludes a win.

Suppose instead that $`X`$ plays $`ii`$. Outside $`T`$ this wins no
field, since the unique spot completing $`a,b`$ is $`d\in T`$. On
each of the $`h-1`$ replies, $`O`$ now plays into $`T`$.

To check legality, group a move by $`X`$ and the reply by $`O`$ into
one round. In a round at most one arc leaves any given field,
unless $`X`$ takes its loop. This exception occurs at most once
per field. Inductively no field runs out of exits. After round
$`j\le h-1`$ at most $`j+1\le h<n-2`$ arcs have been used at any
field. Just before reply $`j`$, at most $`j`$ arcs have been used at
the prescribed field. Indeed if $`X`$ has just played there, the
move was its unique loop and earlier rounds used at most one exit
there each. Otherwise only the first $`j-1`$ rounds used exits
there. Thus one of its $`h`$ arcs to $`T`$ is still available. All
fields won by $`X`$ lie in the independent set $`T`$.

Fixing an order whenever there is a choice makes this a single
defence against arbitrary play. After a universal double it
prevents a win through $`F(h)-2`$, hence also through $`F(h)-1`$
since $`X`$ plays on odd plies. Together with Section 3
and the delay through $`6n-9`$ for every other opening, this proves
Theorem 2.

## 7 Finite geometries

A Steiner triple system is point-transitive if for every two points
some automorphism sends the first to the second.

**Theorem 7.** Let a point-transitive Steiner triple system on $`n\ge7`$ points
have independence number $`\alpha`$. Then

$$
D^* = 4n-3+2\min\{\alpha,(n-1)/2\}.
$$

Exactly the $`n`$ doubles are optimal opening moves.

**Proof.** Write $`r=(n-1)/2`$. Each point $`x`$ pairs up the remaining points.
An independent set containing $`x`$ contains at most one member of
each pair, so $`\alpha\le r+1<n-2`$. Also $`\beta(a)\le r`$ for
every $`a`$. Indeed, if $`T`$ avoids $`a,b`$ and contains $`d=d(a,b)`$,
one whole pair through $`d`$, namely $`\{a,b\}`$, is missing from $`T`$.

If $`\alpha=r+1`$, Theorem 2 gives $`\beta(a)=r`$
at every point, even without transitivity. If $`\alpha\le r`$, fix
a point $`x`$ of a maximum independent set $`S`$. Of the $`r`$ pairs
through $`x`$, at least one pair $`\{a,b\}`$ misses $`S`$. Since
$`S`$ contains $`x`$ and misses $`b`$, it splits the pair $`\{x,b\}`$
through $`a`$. Hence $`\beta(a)=\alpha`$ for this $`a`$. Transitivity
gives the same equality at all points, so the result follows from
Theorem 2. ∎

**Corollary 8.** On $`\mathbb F_3^k`$ with all affine lines, $`k\ge2`$, let $`c_k`$
be the largest size of a set with no three collinear points.
Then

$$
D^*=4\cdot 3^k-3+2c_k.
$$

**Proof.** Two distinct points $`x,y`$ determine the third point $`-x-y`$.
Translations give point-transitivity.
The independent sets are the cap sets of the three-term progression
problem ([Ellenberg and Gijswijt](https://arxiv.org/abs/1605.09223)). Put $`n=3^k`$. We use the elementary
bound $`c_k\le n/3+1`$. In an affine plane of order three, five cap
points would be distributed as $`2,2,1`$ on the three parallel lines
in each direction. The four directions would therefore account for
eight pairs instead of ten. Now fix two points of a cap in dimension
$`k`$ and let $`L`$ be their line. Each point outside $`L`$ is on exactly
one affine plane containing $`L`$. Each such plane contains six points
outside $`L`$, at most two of which can belong to the cap. Thus

$$
c_k\le 2+2(n-3)/6=n/3+1\le(n-1)/2.
$$

Theorem 7 now gives the result. ∎

For $`k=2`$, the four points of $`\{0,1\}^2`$ are a cap. The bound
just proved gives $`c_2=4`$ and hence $`D^*=41`$. More generally,
any improvement in the bounds for $`c_k`$ translates directly
into a bound on the winning time.

**Corollary 9.** Take the nonzero vectors of $`\mathbb F_2^k`$, $`k\ge3`$, with the
lines $`\{x,y,x+y\}`$ for distinct $`x,y`$. Then $`D^*=5n-4`$ where
$`n=2^k-1`$.

**Proof.** The vectors whose first coordinate is $`1`$ form an independent
set of size $`2^{k-1}=(n+1)/2`$. The pairing bound is attained.
As proved in Theorem 7, this forces $`\beta(a)=(n-1)/2`$
at every point, so $`D^*=4n-3+n-1`$.
In particular the Fano plane gives $`D^*=31`$. ∎

### Switching lines

We describe a family where the conclusion about all the doubles
in Theorem 7 fails without transitivity. We will use
the same construction in Section 9.

Let $`Q=\mathbb F_3^k`$ have order $`q=3^k`$, with $`k\ge2`$.
Choose any set $`H`$ of affine lines of $`Q`$. Use one new point
$`\infty`$ and two copies $`x_0,x_1`$ of each $`x\in Q`$. For subscripts
in $`\{0,1\}`$ take the lines

$$
\{\infty,x_0,x_1\}\quad(x\in Q),\qquad \{x_i,y_j,z_l\}\quad (xyz\text{ a line in }Q, i+j+l\equiv \mathbf{1}_{xyz\in H}\pmod2).
$$

Every pair has exactly one completion. For points over distinct
base points, the two subscripts determine the third. This is a binary
Schreier extension ([Falcone, Figula and Galici](https://doi.org/10.1002/jcd.21964)). Changing the parity over a base line
replaces four triples on six points by the other four triples
covering the same pairs, a Pasch switch ([Grannell and Lovegrove](https://ajc.maths.uq.edu.au/pdf/66/ajc_v66_p130.pdf)).

Let $`R=\{\infty\}\cup\{x_1:x\in Q\}`$. The only lines inside $`R`$
are the upper copies of the lines in $`H`$. Write $`t`$ for the minimum
number of points of $`Q`$ meeting every line of $`H`$, and $`u`$ for the
number of points in their union. Thus the largest independent sets
inside $`R`$ have size $`q+1-t`$ and all contain $`\infty`$.

An independent set $`S`$ containing a lower point $`x_0`$ satisfies

$$
|S|\le q/3+1+t+(q+1+u)/2.
$$

Indeed, remove from its lower points the copies of a minimum cover of
$`H`$. What remains projects to a cap, since all base lines outside
$`H`$ occur in the lower copy. This bounds $`|S\setminus R|`$ by
$`q/3+1+t`$. Before any switches, the lines through $`x_0`$ pair the
points of $`R`$, with $`\infty`$ paired to $`x_1`$. A switch can destroy
such a pair only if both points are upper copies of points in the
union of $`H`$. At most $`u`$ points of $`R`$ lose their partners.
The set $`S`$ contains at most one point from each surviving pair,
giving $`|S\cap R|\le(q+1+u)/2`$.

**Theorem 10.** For $`q=3^k\ge27`$, switching a single base line gives a Steiner
triple system on $`2q+1`$ points in which exactly $`q-2`$ doubles are
optimal, taking $`10q-1`$ plies. Each other double takes $`10q+1`$.

**Proof.** Here $`t=1`$ and $`u=3`$. Any independent set with a lower point has
size at most $`(5q+24)/6<q`$. Thus the maximum sets are precisely
the three sets obtained by removing one point of the switched
upper triple from $`R`$. Their intersection has size $`q-2`$.

Any maximum set avoiding a specified point $`a`$ splits a pair through
$`a`$, since its size $`q`$ is odd. Hence $`\beta(a)=q-1`$ on the
intersection and $`\beta(a)=q`$ elsewhere. Theorem 2
gives the two times. ∎

For instance, on 55 points there are 25 optimal doubles taking 269
plies, and 30 other doubles taking 271.

## 8 A degree threshold for computing the winning time

Suppose that the points and lines are listed explicitly.
The degree of a point is the number of lines containing it.

**Theorem 11.** Consider partial Steiner triple systems on $`n\ge7`$ points with a
universal point and no two-point cover. For an integer $`K`$, deciding
$`D^*\ge K`$ is NP-complete and deciding $`D^*\le K`$ is coNP-complete.
The hardness holds even when there is a unique universal point $`a`$,
its optimal opening $`aa`$ is supplied, and every other point has
degree at most four. With the last bound reduced to three,
$`D^*`$ is computable in polynomial time.

**Proof.** For $`D^*\ge K`$, provide for each universal $`a`$ an independent
set $`T`$ avoiding $`a`$, splitting some pair through $`a`$ and satisfying
$`4n-3+2|T|\ge K`$. By Theorem 2 these witnesses
are necessary and sufficient. All the conditions, including the
input restrictions, can be checked in polynomial time.

We reduce from Vertex Cover on simple graphs of maximum degree
three ([Garey, Johnson and Stockmeyer, Theorem 2.6](https://doi.org/10.1016/0304-3975(76)90059-1)). We can assume that the graph $`G`$
contains a triangle, by adding a disjoint triangle and increasing
the requested cover size by two. Write $`\tau(G)`$ for the minimum
size of a vertex cover. Form the disjoint union $`U`$ of the vertices
and the edges of $`G`$, and give each $`u\in U`$ a new private point
$`u'`$. Add one further point $`a`$. The lines are

$$
\{a,u,u'\}\quad (u\in U),\qquad \{v,w,e\}\quad (e=vw\in E(G)).
$$

The order is $`n=2|U|+1`$. No pair occurs twice. Only $`a`$ is universal,
and every other degree is at most four. Any two-point cover must
include $`a`$, since $`|U|>2`$ and the lines through $`a`$ are otherwise
disjoint. No one additional point meets all three lines representing
the triangle.

An independent set avoiding $`a`$ must omit at least $`\tau(G)`$ other
points. Indeed, the omissions meet all triples representing edges.
Ignore any private omissions and replace each omitted edge point
by one endpoint. This yields a vertex cover without increasing
the number of omissions. Conversely, omit $`a`$ and a minimum vertex
cover, keeping every other point. This set is independent and splits
a pair through $`a`$ since each omitted vertex has its private point
present. Hence

$$
\beta(a)=n-1-\tau(G),\qquad D^*=6n-5-2\tau(G).
$$

It follows that $`\tau(G)\le k`$ exactly when $`D^*\ge 6n-5-2k`$.
Taking complements and shifting the integer threshold by one
gives the coNP-completeness assertion.

For the algorithm, fix $`b\ne a`$ and write $`d=d(a,b)`$. To maximise
an independent set in $`Z_{ab}`$ containing $`d`$, we must delete as few
points as possible from $`Z_{ab}\setminus\{d\}`$ while meeting all
$`\ell`$ lines inside $`Z_{ab}`$. Each point available for deletion lies
on at most two such lines, since one of its at most three lines
goes through $`a`$.

Build a graph whose vertices are the $`\ell`$ lines. Join two of them
if they share a point available for deletion. Let $`\nu`$ be its
maximum matching size. The minimum number of deletions is $`\ell-\nu`$.
For one direction delete a shared point for each matched pair and
one available point for each still uncovered line. Conversely, assign
each line to a deleted point meeting it. Those points assigned two
lines give disjoint pairs and therefore a matching. At most $`\nu`$
deletions can do double duty.

Thus the inner maximum defining $`\beta(a)`$ equals $`n-2-\ell+\nu`$.
Computing a maximum matching is polynomial ([Edmonds](https://doi.org/10.4153/CJM-1965-045-4)), and
there are only $`n-1`$ choices of $`b`$. Take the maximum over these
choices to find $`\beta(a)`$, then apply Theorem 2. ∎

The hardness concerns the length of a forced win. Every instance
in the reduction is a first-player win with the same prescribed
type of opening.

## 9 Coverings of Steiner triple systems

A transversal is a set of points meeting all lines. The minimum
size of a transversal is also called the incidence width, or
the 1-width of the incidence matrix with lines as rows.
Fulkerson, Nemhauser and Trotter ([1974](https://doi.org/10.1007/BFb0120689)) proposed small instances
as tests for set covering algorithms. Avis ([1980](https://doi.org/10.1007/BF01588309)) obtained
superpolynomial lower bounds for a class of branch-and-bound
methods. Ostrowski et al. ([2011](https://doi.org/10.1016/j.orl.2011.02.001)) solved larger instances by
exploiting symmetry. A related complexity result of Phelps and
Rödl ([1984](https://doi.org/10.1007/BF02579160)) concerns the chromatic number of Steiner triple
systems. Chaves, Resende and Silva ([2024, abstract and Section 4.4](https://doi.org/10.23952/jnva.8.2024.6.03))
list Steiner triple covering among the NP-hard problems in their
computational study. We give an explicit reduction from Vertex
Cover that determines the width, independence number and winning
time of the same system. It also yields hardness of approximation
and encodes membership in minimum vertex covers.

**Theorem 12.** Given a simple graph $`G`$ of maximum degree at most three containing
a triangle, write $`s=|V(G)|+|E(G)|`$ and $`t=\tau(G)`$. In polynomial
time, without knowing $`t`$, one can construct a Steiner triple
system on $`N=2q+1<96(s+1)`$ points with

$$
\alpha=q+1-t,\qquad N-\alpha=q+t,\qquad D^*=10q+1-2t.
$$

The construction supplies an optimal opening.

**Proof.** Let $`q`$ be the least power of three at least $`16(s+1)`$.
Then $`q<48(s+1)`$. In the affine space $`Q`$ of order $`q`$, assign
labels $`x_v`$ to the vertices of $`G`$ and let each edge $`vw`$ have
label $`-x_v-x_w`$. We require all $`s`$ labels to be distinct.

Process the vertices in any order. When choosing $`x_v`$, avoid
the labels already used and, for each earlier neighbour $`w`$,
the choices for which $`-x_v-x_w`$ is already used. There are at
most $`4s`$ forbidden choices. The new edge labels are distinct by
cancellation. None equals $`x_v`$, since that would give $`x_v=x_w`$.
The labels can therefore be found by scanning the points of $`Q`$.

Switch exactly the base lines

$$
\{x_v,x_w,-x_v-x_w\}\qquad(vw\in E(G)).
$$

Their minimum transversal size is $`t`$. The vertex labels of a
minimum vertex cover suffice. Conversely, discard unused labels
from a transversal and replace each edge label by the label of
one endpoint. This gives a vertex cover of no greater size.

Let $`z`$ be the number of isolated vertices of $`G`$. The union of the
switched lines consists of all edge labels and the labels of the
non-isolated vertices, so $`u=s-z\le s`$. For any independent set $`S`$
containing a lower point, the bound in Section 7 and $`t\le s`$ give

$$
|S|\le \frac{q}{3}+1+t+\frac{q+1+u}{2}
\le \frac{5q+9+9s}{6} < q+1-s \le q+1-t,
$$

since $`q>15s+3`$. Every maximum independent set therefore lies
inside $`R`$, has size $`q+1-t`$ and contains $`\infty`$. Complementation
gives the transversal number. Since no maximum set avoids
$`\infty`$, we have $`\beta(\infty)=\alpha-1`$, the smallest possible
value. Hence $`\infty\infty`$ is optimal and the value follows from
Theorem 2. The point and line lists can be
written in polynomial time by enumerating the base pairs. ∎

It follows that on explicitly listed Steiner triple systems of
order at least seven the tests $`\alpha\ge K`$, $`N-\alpha\le K`$
and $`D^*\ge K`$ are NP-complete. The test $`D^*\le K`$ is
coNP-complete. Indeed, to test $`t\le b`$ use the respective
thresholds $`q+1-b`$, $`q+b`$ and $`10q+1-2b`$, after padding by a
triangle as in Section 8. Independent sets and
transversals are directly checkable witnesses. For the game,
membership follows from Section 8. The hardness
persists if an optimal opening is given as a promise.

**Corollary 13.** Unless $`\mathrm{P}=\mathrm{NP}`$, no polynomial-time algorithm can
estimate even one of $`\alpha`$, $`N-\alpha`$ and $`D^*`$ on all such
systems to relative error at most $`10^{-6}`$.

**Proof.** By Berman and Karpinski ([1999, Theorem 3](https://doi.org/10.1007/3-540-48523-6_17)), with their
$`\varepsilon=1/4`$, it is NP-hard to distinguish two cases for the
independence number $`a`$ of a subcubic graph on $`284r`$ vertices,
where $`r`$ is a positive integer. The cases have $`4a\ge559r`$ and
$`4a\le557r`$, respectively. Add a disjoint triangle. The new graph
has $`t=284r-a+2`$ and $`s\le710r+6`$, since the original graph has at
most $`426r`$ edges. Theorem 12 uses $`q<34416r`$.

From an estimate of any one of the three quantities we can recover
an estimate of $`t`$ using the corresponding equality in
Theorem 12. For the two set parameters the absolute
error is at most $`10^{-6}(2q+1)<0.07r`$. For the game the error
is at most $`10^{-6}(10q+1)/2<0.175r`$. In all cases we recover
$`a`$ to within $`r/4`$, so comparison with $`139.5r`$ distinguishes
the two cases. ∎

### Recognising an optimal opening

The construction singles out a move that is always optimal.
It can still be hard to tell whether a second move is just as good.
Write $`\Theta_2^p`$ for the class of problems decidable in polynomial
time with logarithmically many adaptive queries to an NP oracle.

**Theorem 14.** For explicitly listed Steiner triple systems of order at least seven,
each of the following problems is $`\Theta_2^p`$-complete.

1. Does a specified double attain the shortest forced win?
2. Is a specified point in every maximum independent set?

The first problem remains hard when another optimal double is supplied.

**Proof.** We can find $`D^*`$ and $`\alpha`$ by binary search using the threshold
tests of Section 9. Both are bounded by six times the order. A further NP query detects a set witnessing that the
specified double takes longer, by Theorem 2.
For the second problem ask whether a maximum set avoids the specified
point.

By Marx ([2006, Section 5](https://doi.org/10.1007/s00037-005-0201-2)), deciding whether a specified vertex
$`v`$ lies in some minimum vertex cover of a cubic graph is
$`\Theta_2^p`$-complete. The complement is also complete, since the
class is closed under complement. Adding a disjoint triangle leaves
the answer at $`v`$ unchanged.

Apply Theorem 12 and consider the upper point
$`p=(x_v)_1`$. A minimum transversal of the switched lines $`H`$ can
contain $`x_v`$ exactly when a minimum vertex cover can contain $`v`$.
Indeed, a vertex cover yields a transversal of the same size, and
the replacement of edge labels by endpoints preserves any vertex
labels already present. By minimality the replacement cannot reduce
the size.

Thus a maximum independent set of the full system can omit $`p`$
exactly when some minimum vertex cover contains $`v`$. Any such
independent set contains $`\infty`$ and omits $`(x_v)_0`$, so it
splits the pair $`\{\infty,(x_v)_0\}`$ through $`p`$. In this case
$`\beta(p)=\alpha`$ and the double $`pp`$ takes exactly two plies more
than the optimal $`\infty\infty`$. Otherwise $`\beta(p)=\alpha-1`$
and the two openings tie. This proves both reductions. ∎

At each order used in Theorems 12 and 14
the hard instances arise by switches from the same system, the one
with $`H`$ empty. Each vertex label occurs on at most three
switched lines and each edge label on just one. A switch replaces
two incident triples at each of its six points. Thus at most six
triples through any point of the original system are replaced.

## 10 Independent checks

The arguments above require no game search. The accompanying source
archive contains formal proofs, finite strategies and test programs.

#### The general game.

The Lean 4.37.0 development under `Triples` starts with an
arbitrary list of points and a family of triples satisfying the
pair condition. It imports no results about the usual nine-point
game. The theorem `classification` proves the formula in
Theorem 2 and identifies all optimal openings from
maximum independent sets. The theorem `fixed_double` gives the
cutoff for any specified universal double, and `fast_iff`
tests existence of a win within $`6n-9`$ plies. The theorem
`design` proves Theorem 7.
The results `Ternary.cap_time` and
`Binary.projective_time` treat the two infinite families
in Section 7 using explicit vector spaces.
Separate instances
use the actual triples on the Fano plane, the affine plane of order
three and the two other nine-point systems discussed here.
For the usual board `Nine.nine` and `Nine.by45`
give both statements of Theorem 1.
The result `Unequal.two_times` checks the two different
deadlines in the thirteen-point example. The statements
`Ternary.secant_bound` and `Switch.family` prove
the cap bound and Theorem 10.

For Section 8, `Cone.vertex_cover` and
`Cone.degree_four` prove the reduction formula, uniqueness
of the opening and the degree bound. The theorem
`Matching.matching_formula` gives the equality relating
deletions and matching size.

For Section 9, `Twist.large_form` describes
the maximum independent sets. The results `Packing.greedy`
and `Packing.three_values` give the labelling and the three
formulas in Theorem 12. The theorem
`Packing.rational_gap` checks the separation in
Corollary 13 for rational estimates. For
Theorem 14, `Packing.omission` and
`Packing.recognition` prove the correspondence for the
specified point and the two-ply test. The result
`Packing.local_bound` controls the number of switches
through a base point. The running times, external hardness theorems and deductions about complexity classes
are arguments in the text, outside the formalisation.

#### A second formalisation of the usual board.

In Lean 4.37.0 ([release](https://github.com/leanprover/lean4/releases/tag/v4.37.0)), the file
`UT3/Plain.lean` describes a position by the mark at each of
the 81 spots, the permanent owner of each field and the prescribed
field if any. The proposition $`\mathrm{Can}(n,x,s)`$ holds if $`X`$
has already won or, with time left, no win by $`O`$ and a nonempty
move list, if the corresponding proposition at depth $`n-1`$ holds
for some legal move when $`x=X`$ and for every legal move when $`x=O`$.
At depth zero only an existing win by $`X`$ suffices.

The theorem `plain43` proves the proposition at the initial
position for $`n=43`$ and disproves it for every smaller $`n`$.
The theorem `sharp43` provides two fixed strategies with
the stated guarantees against arbitrary history-dependent opponents.
Theorem `unique_first` characterises $`(4,4)`$ by the proposition
with $`n=42`$ after the opening move. The formal proof establishes these
statements for the usual eight lines. It uses its own decomposition of
the defensive cases and requires no input from a game search.

The two game definitions can be compared without importing the
fixed-board solution. The theorem `Agreement.same_game`
identifies $`\mathrm{Can}`$ with the general predicate
`Force` for every horizon and either player. It assumes only
that spot and owner entries are in $`\{0,1,2\}`$. Its proof matches
the legal moves, field captures and choice of the next field before
inducting on the horizon. The theorem `opening_cutoff`
therefore gives, for every move $`m`$ and every $`t\le44`$,

$$
\mathrm{Can}(t,O,\text{position after }m) \quad\Longleftrightarrow\quad m=(4,4) \text{ and } t\ge42.
$$

Separately, `VisitControl.lean` proves the distinct-visits
lemma and Theorem 4 on an arbitrary
vertex type. The statement `visit_iff` quantifies over all
continuations, including the requirement that each move exist.
A second kernel, *nanoda* ([source](https://github.com/ammkrn/nanoda_lib)), checks the exported
proof terms independently of the Lean kernel.

#### Finite strategies.

Two separate certificates encode directed acyclic graphs of positions.
In the upper certificate we retain one move for $`X`$ and every legal
move for $`O`$. The lower certificate reverses the roles. A verifier
reconstructs each position from the empty board, recomputes all legal
moves, and merges only equal positions up to simultaneous square
symmetry. There are $`7\,977`$ distinct internal positions in the upper
certificate and $`26\,314\,331`$ in the lower one.

An upper leaf must exhibit an $`X`$ win by ply 43. The lower check
rejects an $`X`$ win and accepts a win by $`O`$ or survival through
ply 41. It may also stop when no line can be completed in time.
For this test charge zero for a field owned by $`X`$, infinity for one
owned by $`O`$, and otherwise the smallest number of vacancies on a
local line free of $`O`$, with minimum of the empty set equal to
infinity. Sum these costs over each prospective winning line.
An $`X`$ move decreases a given sum by at most one, and an $`O`$ move
cannot decrease it. When $`X`$ is forced to move outside the prospective
line or in a field already owned by $`X`$, the first move cannot help
that line, so add one to its required number of moves. The verifier
may stop only if every line requires more moves than $`X`$ has left.

#### Direct replay.

A separate check applies a defence for the 43-ply deadline
to all 81 openings and explores every legal
continuation by $`X`$ until the appropriate deadline or an earlier win
by $`O`$. It compares exact positions together with the defender's
memory. This replay verifies uniqueness at ply 43 without using
the cost test or symmetry. The two certificates alone establish
only the value.

#### Tests on other systems.

A program that takes a list of triples checks both strategies
against every opponent move on the Fano plane, the affine plane of
order three, the usual board and the nine-point example
with universal point $`0`$ in Section 2. It obtains 31, 41, 43 and 45 plies
respectively. It also replays the defence against every other
opening through ply $`6n-9`$.

For a separate check, fix the pairs through a distinguished
universal point. On nine labelled points there are $`8\,177`$ ways
to add triples respecting the pair condition, of which $`7\,840`$
have no two-point cover. Direct enumeration of independent sets
and calculation by deleting points agree in every admissible case. The
formula gives 41 plies in eight cases, 43 in $`3\,768`$ and 45 in
$`4\,064`$. The reduction in Section 8 was also checked
on the 842 labelled simple graphs of maximum degree at most three
on two to five vertices, each augmented by a disjoint triangle.
For the same graphs `steiner.py` checks every pair in the
systems from Section 9, the prescribed switching
pattern, and the minimum cover of the switched lines against
enumeration of vertex covers. It also compares membership in
minimum covers at every vertex of every padded graph. It does
not search a game tree on these systems.

The matching program returns both a matching and a set $`B`$ of
vertices for which the size of this matching equals

$$
|B|+\sum_C\lfloor |C|/2\rfloor ,
$$

where $`C`$ runs over the connected components after removing $`B`$.
This certifies optimality. At most $`|B|`$ matched edges can meet $`B`$,
and all others are internal to these components. The program was
checked against enumeration on all $`33\,868`$ labelled simple graphs
on zero to six vertices.

## References

1. G. Bertholon, R. Géraud-Stewart, A. Kugelmann, T. Lenoir and D. Naccache. [At Most 43 Moves, At Least 29: Optimal Strategies and Bounds for Ultimate Tic-Tac-Toe](https://arxiv.org/abs/2006.02353v2), 2020.
2. P. Danziger, M. A. Huggan, R. Malik and T. G. Marbach. [Tic-Tac-Toe on Designs](https://doi.org/10.1002/jcd.21961). *Journal of Combinatorial Designs* **33** (2025), 58–71. [Preprint](https://arxiv.org/abs/2402.11118).
3. J. S. Ellenberg and D. Gijswijt. [On large subsets of $`\mathbb F_q^n`$ with no three-term arithmetic progression](https://arxiv.org/abs/1605.09223), 2016.
4. J. Edmonds. [Paths, Trees, and Flowers](https://doi.org/10.4153/CJM-1965-045-4). *Canadian Journal of Mathematics* **17** (1965), 449–467.
5. M. R. Garey, D. S. Johnson and L. Stockmeyer. [Some simplified NP-complete graph problems](https://doi.org/10.1016/0304-3975(76)90059-1). *Theoretical Computer Science* **1** (1976), 237–267.
6. G. Falcone, Á. Figula and M. Galici. [Extensions of Steiner Triple Systems](https://doi.org/10.1002/jcd.21964). *Journal of Combinatorial Designs* **33** (2025), 94–108. [Preprint](https://arxiv.org/abs/2406.12796).
7. M. J. Grannell and G. J. Lovegrove. [Identical twin Steiner triple systems](https://ajc.maths.uq.edu.au/pdf/66/ajc_v66_p130.pdf). *Australasian Journal of Combinatorics* **66** (2016), 130–141.
8. D. R. Fulkerson, G. L. Nemhauser and L. E. Trotter, Jr. [Two computationally difficult set covering problems that arise in computing the 1-width of incidence matrices of Steiner triple systems](https://doi.org/10.1007/BFb0120689). *Mathematical Programming Studies* **2** (1974), 72–81.
9. D. Avis. [A note on some computationally difficult set covering problems](https://doi.org/10.1007/BF01588309). *Mathematical Programming* **18** (1980), 138–145.
10. J. Ostrowski, J. Linderoth, F. Rossi and S. Smriglio. [Solving large Steiner Triple Covering Problems](https://doi.org/10.1016/j.orl.2011.02.001). *Operations Research Letters* **39** (2011), 127–131.
11. K. T. Phelps and V. Rödl. [On the algorithmic complexity of coloring simple hypergraphs and Steiner triple systems](https://doi.org/10.1007/BF02579160). *Combinatorica* **4** (1984), 79–88.
12. A. A. Chaves, M. G. C. Resende and R. M. A. Silva. [A random-key GRASP for combinatorial optimization](https://doi.org/10.23952/jnva.8.2024.6.03). *Journal of Nonlinear and Variational Analysis* **8** (2024), 855–881.
13. P. Berman and M. Karpinski. [On Some Tighter Inapproximability Results (Extended Abstract)](https://doi.org/10.1007/3-540-48523-6_17). In *Automata, Languages and Programming*, ICALP 1999, Lecture Notes in Computer Science **1644** (1999), 200–209.
14. D. Marx. [The complexity of chromatic strength and chromatic edge strength](https://doi.org/10.1007/s00037-005-0201-2). *Computational Complexity* **14** (2006), 308–340.
15. Lean contributors. [Lean 4.37.0](https://github.com/leanprover/lean4/releases/tag/v4.37.0). Software distribution and source.
16. [nanoda](https://github.com/ammkrn/nanoda_lib), a Lean kernel implemented in Rust. The version used was distributed with Lean 4.37.0.
