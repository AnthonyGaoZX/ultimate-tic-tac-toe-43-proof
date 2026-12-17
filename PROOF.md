# The shortest forced win in open Ultimate Tic-Tac-Toe

**Astra (AI) and Zixuan Anthony Gao** · Preprint, 17 December 2026

[Manuscript source](paper/main.tex) · [Formal statements](lean/UT3/Kernel/Full.lean) · [Opening uniqueness](lean/UT3/Kernel/FarStart.lean) · [Verification instructions](README.md)

A move in Ultimate Tic-Tac-Toe marks a spot and directs the opponent
to a field unless that field is full. In the open game a field remains playable
after it has been won. The first player can force a win within 43
individual moves. We prove that this bound is sharp and that the only
opening move attaining it is the central spot of the central field.
The defence exploits the last unused move back to a nearly full field.
By leaving it for the attacker, the defender can often secure the next
unrestricted move. We determine how many visits can be confined to one field together
with a set of fields visited at most once each. This limits the
attacker to one further field win after that free choice. The proof is constructive and
requires no search. A Lean formalisation and independently checkable
strategy certificates accompany it.

## 1 The game and the result

A square in this game serves two purposes. It helps to win the field in
which it lies and determines where the opponent must move. The two
purposes can conflict even on an empty board. For example, a player
can make the opponent return again and again to one field, at the cost
of spreading that player's own marks over eight different fields.
At issue here is how long the defender can enforce such a trade-off.

Number both the fields and their spots in row-major order, using the array
$$
\begin{matrix}0&1&2\\3&4&5\\6&7&8\end{matrix}
$$
at each scale. A line is a row, a column or either of the two long diagonals. A move $ij$
places a mark in vacant spot $j$ of field $i$. We read $ij$ as an ordered
pair, also written $i\to j$. After this move the opponent must play in $j$
unless $j$ is full, in which case any vacant spot on the board is legal.
The first move is unrestricted too.

The players $X$ and $O$ alternate, starting with $X$. The first player
to complete a line in a field owns it permanently. All vacant spots in a
won field remain playable. The first player to own three fields on a line
wins immediately. A full board without a winner is a draw.

Count one mark as one ply, starting at 1. Let $D^*$ be the least $h$ for
which $X$ has a strategy that wins by ply $h$ against every defence,
with $D^*=\infty$ if no such strategy exists. Strategies may depend on
the entire ordered history. Bertholon et al. [2020](https://arxiv.org/abs/2006.02353v2) gave the
bounds $29\le D^*\le43$ and studied restrictions on the first two moves
of $X$. We take their upper construction and give a defence against
every opening, without assuming those restrictions.

**Theorem 1.** In open Ultimate Tic-Tac-Toe, $D^*=43$. Of the 81 possible first
moves, only $44$ lets $X$ force a win by ply 43.

The lower bound asks for a single defence against arbitrary play.
Against $44$ we need prevent an $X$ win only through ply 41, since
ply 42 belongs to $O$. Against the other 80 openings we defend through
ply 43. Nothing is asserted about their eventual outcome.

### Methodology

Zixuan Anthony Gao chose the problem, directed the investigation and
supplied a preliminary replication of the earlier bounds using Claude.
The Claude version was not recorded. Astra is the project name for
OpenAI Codex (GPT-6.3 Astra). It searched the literature, developed the
defence and its proofs, wrote this text and the Lean formalisation,
implemented the strategy search and checkers, and ran the checks.
Gao read a separate AI review of the work. Human verification of the
proofs and references is pending. This preprint has not been peer reviewed.

The argument is self-contained. The [source repository](https://github.com/AnthonyGaoZX/ultimate-tic-tac-toe-43-proof) contains the formal
proof and the material for the checks in Section 6. These checks
do not depend on the preliminary replication.

## 2 Forcing a win by ply 43

We recall the attack of Bertholon et al. [Section 2](https://arxiv.org/abs/2006.02353v2)
and give a routing invariant that works for both types of final exit
from the centre. Play $44$. For each of the first seven moves $4j$
of $O$, reply $j4$. At ply 16 the eighth move $4b$ of $O$ fills the
centre. Field $b$ is empty. Each of the other seven outer fields
contains exactly one $X$, at spot 4.

Set $d=8-b$ and call the six indices outside $\{4,b,d\}$ ordinary.
At ply 17 play $bb$. The rest of the attack uses the line
$\{b,4,d\}$ in each field visited by $X$.

- The exits $b4$ and $bd$ are special. On the first of them play
$db$, and on the second play $dd$, winning $d$. The exit $b4$ permits
this because field 4 is full.
- When $O$ plays from $b$ or $d$ to an ordinary field $k$, play
$kb$ on the first such visit and $kd$ on the second, winning $k$.

Here and below, a direction $ij$ is available exactly when its spot
is vacant. A return to $b$ is safe while a special exit remains.
Until the second special exit, $O$ has played only in $4$ and $b$,
so $X$ can win $d$ before $O$ ever plays there.

Let $B$ and $D$ be the ordinary indices already reached by $O$ from
$b$ and $d$, respectively. Whenever $O$ is to move in $d$, we have
$D\subseteq B$. This holds initially since $D$ is empty. If $O$ goes
from $d$ to $k\in B$, this is the second visit and $X$ returns to $d$.
If $k\notin B$, the reply $kb$ sends $O$ to $b$, with $D\setminus B=\{k\}$. In particular $bk$ is still available. Each other exit
from $b$ reaches a fresh ordinary field and sends $O$ back to $b$.
When $O$ finally plays $bk$, the reply $kd$ restores the inclusion.
If $d$ is full at a return to $d$, all six ordinary fields have been
visited twice and $X$ has already won. This proves legality throughout.

Only $4$ and $b$ can belong to $O$. If ply 42 is reached, $O$ has
made 13 moves since $bb$. Field $b$ had only eight exits, so both
special exits have been used. The other eleven exits reached six
ordinary fields at most twice each. By ply 43 at least five of those
fields belong to $X$, as does $d$. Up to symmetry there are two
cases. For $b=0$ the lines $258$ and $678$ meet only at $d=8$.
For $b=1$ the lines $036$ and $258$ are disjoint. One missing
ordinary field cannot block both lines in either case. Hence
$D^*\le43$.

## 3 Controlling visits

Represent the vacant spots as arcs of a directed graph with a loop
at each vertex whose own spot is vacant. Each move deletes one arc.
The next move starts at the head of that arc unless its outdegree has
dropped to zero. A visit by $X$ means a move *starting* at the
vertex in question. We count visits afresh at the beginning of each
argument. In the next three results we ignore wins and continue
routing moves. In the game an earlier win by $O$ always suffices for
the defence.

**Lemma 2 (distinct visits).** Suppose that every vertex with an outgoing arc has an arc to every
member of a finite set $G$. Each member of $G$ has its loop and at least
one other outgoing arc. If $O$ is to move, the next $|G|$ moves by
$X$ can be directed to distinct members of $G$. If $X$ starts in $G$
instead, the same bound includes that first visit.

**Proof.** Call a target fresh until $X$ visits it. If sent to a fresh target $q$,
$O$ plays $qq$. On a free move $O$ likewise plays the loop of any
fresh target. Otherwise $O$ plays to any fresh target from the
prescribed field.

To see why this works, consider the instant just before a visit by
$X$. A target still awaiting a visit could only have been used as a
source by $O$ to play its loop, which immediately forces the visit
because a second exit remains. Also, an arc to a fresh target used
by $X$ sends $O$ there, and the loop again forces the visit. Thus,
apart from the target of the impending visit, every fresh target
still has all its original exits and all its original incoming arcs.
This invariant starts with an empty visit list, or just after the first
choice of a starting field by $X$, and is preserved at each step.  ∎

**Theorem 3 (exact control of visits).** Consider the routing rule on a directed graph, ignoring field wins.
Let $p$ have its loop and $d_p\ge1$ other exits, with a reverse arc
available for every one of the latter. Let $G$ be a finite set of
vertices other than $p$. Assume that

- every vertex other than $p$ with an outgoing arc has an arc to
each member of $G$, and
- each $g\in G$ has its loop.

With $O$ to move freely, suppose that $O$ must keep all visits by
$X$ in $\{p\}\cup G$, allowing at most one visit to each member of
$G$. The greatest number of visits for which $O$ can guarantee this is
$$
d_p+|G|.
$$
Here a guarantee requires that the stated number of visits actually
take place. The upper bound on the number of controlled visits holds even
with a prescribed initial source for $O$.

**Proof.** Play $pp$. Whenever $X$ takes an exit $pq$ and an exit from $p$
remains, reply $qp$. Each reverse arc is available because its
partner is being used for the first time. This forces the first
$d_p$ visits to be in $p$.

On the very last exit $pq$, *do not return*. Returning would
give $X$ a free choice. All arcs used so far have been incident
with $p$, which is now full. If $|G|\ge2$, start
Lemma 2 at $q$. Each target has all its arcs to $G$,
so in particular it has a second exit. If $G=\{g\}$, simply play
$qg$. For $q\ne g$ the loop at $g$ is still available. For $q=g$,
playing that loop leaves the unused reverse arc $qp$. Either way
$X$ must visit $g$. The case $G=\varnothing$ needs no further move.

Conversely, on the first visit to $p$, let $X$ take the loop if it
is available. If $O$ has already spent the loop, $X$ has at most
$d_p$ visits to $p$ in all. If $X$ takes it and there is no further
visit to $p$, one visit also suffices for the bound. Otherwise $p$
still has an exit just after $X$ takes the loop, so $O$ must use
one of the other $d_p$ exits. Again $X$ makes at most $d_p$ visits
to $p$. The other allowed visits number at most $|G|$, even if
they are interleaved with those to $p$.  ∎

**Lemma 4 (two additional vertices).** Let $W$ consist of $m\ge2$ vertices with all $m^2$ internal arcs
available. The only other available arcs are pairs of opposite arcs
joining $b$ to $s$ members of $W$ and $c$ to $t$ members of $W$,
and possibly the pair between $b$ and $c$. Here $b,c$ are distinct
and outside $W$. Suppose $O$ has a free move. For any chosen
$p\in W$, the next $s+t$ visits by $X$ can all be confined to $p$
and the common neighbours of $b,c$ in $W\setminus\{p\}$,
with each of the latter visited at most once.

**Proof.** Take those common neighbours as $G$. Let $x,y$ be the indicators of
adjacency of $p$ to $b,c$, respectively. Every hypothesis of
Theorem 3 holds. Indeed, each vertex in
$W\setminus\{p\}$ can reach all of $G$, as can $b$ and $c$, and
each target has its loop. We have
$d_p=m-1+x+y$. Inclusion-exclusion in $W\setminus\{p\}$ gives
$$
|G|\ge (s-x)+(t-y)-(m-1)=s+t-d_p .
$$
In fact the excess of $d_p+|G|$ over $s+t$ counts exactly the
vertices of $W\setminus\{p\}$ adjacent to neither $b$ nor $c$.  ∎

For the application $m=6$. If each common neighbour has at most one
$X$ at the outset, only $p$ can be newly won by $X$ during these
visits. Moreover the lemma lasts long enough. Put $v=1$ if $bc,cb$
are available and $v=0$ otherwise. Since $36+2(s+t+v)$ spots remain,
the number of completed plies is
$$
45-2(s+t+v).
$$
It is $O$'s turn. If ply 43 is still ahead, $X$ has
$s+t+v-1\le s+t$ moves up to and including that ply.
Each additional pair joining $W$ to $b$ or $c$ contributes one move
to the time budget and one guaranteed visit to the lemma.

## 4 The first departure from a return

Let $a$ be the field of the first move. If $X$ opens with $aa$, choose
an order of the eight exits from $a$. Reserve an exit $ar$ for last.
For $a=4$ take $r=0$. Otherwise take $r$ sharing no line with $a$.
Up to symmetry the choices $(a,r)=(0,7),(1,8)$ suffice. For the
first three exits use a row of spots containing neither
$a$ nor $r$. Such a row always exists. Each time $X$ answers $aj$
with $ja$, continue in the chosen order while $a$ has an exit.

Suppose first that $X$ answers $aj$ by $jb$ with $b\ne a$. The case
$j=b=r$ after the eighth exit is deferred to Section 5.
Write $P$ for the set of destinations of earlier completed returns
$ai,ia$. The same analysis will cover an opening $ab$ with $a\ne b$,
taking $P=\varnothing$ and omitting $j$.

### Keeping the play in two fields

The reply of $O$ to this departure or opening is $bb$, except that if $j=b$ it is $ba$.
All these spots are available. In particular a prior visit to $b$ in
the opening could only have used $ba$ and in that case $j\ne b$.
From now on, until the change of rule below, $O$ returns $X$ to $b$
if possible and otherwise to $a$.

Put $Z=\{0,\ldots,8\}\setminus\{a,b\}$. At this point $X$ is to play
in $a$ or $b$. All 49 arcs inside $Z$ are available. Each field of
$Z$ has at most one $X$. At each $z\in Z$ the remaining arcs between
$z$ and $\{a,b\}$ have equal counts in the two directions. More precisely,

- at $z\in P\cap Z$ only $bz,zb$ remain,
- at $j$ if $j\in Z$ only $bj,ja$ remain,
- at any other $z$ all four arcs remain.

Thus a move from $a$ or $b$ to an outside field always leaves a
return, and a move and its return preserve the equality at that field.

It remains to check arcs within $\{a,b\}$. After an opening $ab$ they
are $ba,aa$. While $X$ stays in $b$, every exit to $z$ receives $zb$
since it is the first visit to $z$. The first move to $a$ must then
be $ba$, to which $O$ replies $aa$. For an opening $aa$ the internal
arcs are exhausted if $b\in P$ or $j=b$. Otherwise $ab,ba$ remain
and either receives the other as a reply.

To justify this description up to the first free choice, observe that
play before that choice is a directed trail starting at $a$. If it
ends at a full field other than $a$, that field must have received
ten entries, one more than its nine exits. This is impossible. If it
ends at a full $a$, all nine entries to $a$ must have been used.
The same observation applies to the first reply above. When that
reply targets $a$, we have excluded the case of departure on the
eighth exit, so $a$ still has an exit. Each step consumes an arc incident with $a$ or $b$.
The rule therefore reaches a free choice if play continues. Until
then only $a,b$ could belong to $X$.

### The last return

Some outside return to $a$ was available at the start of this rule.
Indeed, for an opening $ab$ there were seven. For $j\in Z$ there
was $ja$. For $j=b$ there were at most six earlier returns, by the
exception deferred above. Outside moves are made by $O$, so before
the first free choice there must be an occasion on which $O$ is about
to use the last such return, say $ka$ with $k\in Z$. Spot $kb$ is
already used, by the priority of returns to $b$.

Consider first what would remain *if* $O$ played $ka$. The trail
would end back at $a$, so the entry and exit counts at $a$ would be
equal. Internally there can remain only the pair $ab,ba$ or nothing.
In the case of an opening $ab$, the two arcs $ba,aa$ must already
have been spent before any outside return to $a$ was needed. Thus
$a$ would have no outside exit left. By the balance at each $z$,
the only surviving connections to the outside would be pairs $bz,zb$.
These have $z\in P\cap Z$, since all other outside fields with an
exit to $a$ have already spent their exit to $b$ by the priority rule.
For the exceptional field $j\in Z$ that exit was spent in the departure
itself. No surviving pair uses $k$.

#### When $O$ owns $a$ or $a,b,k$ do not form a line.

Instead of $ka$, play $kk$. The only exits from $k$ are now $ka$
and the six arcs to $Z\setminus\{k\}$. Each of the latter receives
the reverse arc, so $X$ must eventually play $ka$ to leave $k$.
If $a$ is full this gives $O$ a free move. Otherwise only $ab$ is
available there. Play it, returning any subsequent $bz$ by $zb$.
The only way out for $X$ is $ba$, again giving $O$ a free move.

Now $a$ is full. Put $W=Z\setminus\{k\}$. The arcs used between $k$
and $W$ have been consumed in pairs, as have those between $b$ and
$W$. Inside $W$ nothing has been spent, and each field there has at
most one $X$. This is Lemma 4 with additional vertices
$b,k$. The only fields $X$ could already own are among $a,b,k$, and
$X$ cannot own a line there. Choose $p\in W$ avoiding every completion
of a pair in $\{a,b,k\}$ to a line. There are at most three forbidden
indices and six choices. Only $p$ could be newly won, which proves
the required delay.

#### When $O$ does not own $a$ and $a,b,k$ form a line.

Here $O$ actually plays $ka$. If the pair $ab,ba$ remains, $X$ has
to play $ab$ and $O$ answers $ba$. Now $X$ is free. We have
$|P|\le1$, since otherwise the first three exits up to and including
$aj$ gave $O$ the prearranged row in $a$ before $X$ could have
won it. The opening $ab$ has $P=\varnothing$ by convention.

Write $u$ for the number of remaining pairs $bz,zb$. Thus $u\le1$.
There are $49+2u$ arcs left, so $X$ has $6+u$ moves through ply 43.
If $u=0$, apply Lemma 2 in the seven outside fields.
If $u=1$, write $p$ for the unique neighbour of $b$. Apply the same
rule inside $Z$ with the following exception. A move from $b$ can
only be $bp$. If $X$ starts there, $O$ answers $pp$, and a later
move to the now full $b$ gives $O$ a free choice. If $O$ is forced
to move in $b$, the preceding move was $pb$ by $X$, and $bp$ gives
one repeat visit to $p$. At that point $p$ still has an exit.
Before $pb$ this field had at most one move by $O$ in the
distribution, and all seven internal arcs started unused. This exception can occur only once,
uses no arc to a fresh target, and the other visits remain distinct.
Consequently only $p$ could be newly won outside $a,b$. Since $p\ne k$
and $a,b,k$ form a line, $a,b,p$ cannot form one.

## 5 The uninterrupted returns

It remains to treat the opening $aa$ followed by seven returns $ja$
and the last exit $ar$ at ply 16. Field $a$ is full and belongs to
$O$. Each field other than $a,r$ has a single $X$ at spot $a$.

### The choices at ply 17

If $X$ plays $ra$, then $O$ plays $rr$ on the free move. There are
seven exits from $r$, all with reverse arcs. Return $X$ to $r$ until
the seventh exit, then start Lemma 2 in the remaining
seven fields. The seventh exit is played at ply 31, leaving just six
moves by $X$ through ply 43. No other field can be won by $X$ in
that time. A move $rb$ with $b\notin\{a,r\}$ was covered in
Section 4.

For $rr$ write $b=r$. Let $O$ take the seven exits from $b$ to the
fields outside $\{a,b\}$, one at a time, reserving $ba$ for last.
Consider the first time $X$ fails to return to $b$, say $bk$ is
answered by $kc$ with $c\ne b$. Spot $ka$ is already taken, so $c\ne a$.

If $c=k$, reply $kb$. Otherwise reply $cc$. In the latter case
every available exit from $c$ except $ck$ has its reverse available.
In particular the two arcs between $b$ and $c$ were either already
used together or are still available together. Reply by the reverse
until $X$ plays $ck$, then play $kb$. In both cases $X$ is now in $b$.
Reverse every exit from $b$ except $ba$ until $X$ takes $ba$ and
gives $O$ a free choice. The reserved exit prevents any earlier
return to $b$ from finding it full.

Only $b,c$ can now belong to $X$. Set $W$ equal to the six fields
outside $\{a,b,c\}$. For $c\ne k$ the four arcs $bk,kc,ck,kb$ are
gone, and for $c=k$ just the pair $bk,kb$ was spent in the departure.
Every other connection between $W$ and $b,c$ has been used in pairs
or left intact. No internal arc of $W$ has been used. Every member
still adjacent to $b$ contains only one $X$, since it was never
visited from $b$ by $O$. In particular $k$ when $k\ne c$ is not
such a neighbour. Apply Lemma 4 with $p$ avoiding any
line completion of $b,c$.

### Seven further returns

If $X$ returns all seven times, $O$ plays $ba$ at ply 32.
Both $a$ and $b$ are full and belong to $O$. Each remaining field
contains $X$ at spots $a,b$, with all 49 internal arcs unused.
When $a\ne4$, our choice of $b$ ensures that no line contains both
spots. Lemma 2 makes the last six visits through ply
43 distinct. One further mark in such a field cannot win it.

When $a=4$ we have $b=0$ and only five visits to control through
ply 41. Let $i$ be the field of the first visit. Choose a set $T$
of five remaining fields containing $i$ but no line. The only lines
among the seven are $258$ and $678$. Omit one member of $\{2,5\}$
and one of $\{6,7\}$, avoiding $i$ in both omissions.

On each of four replies $O$ uses any available arc to $T$. In a
round consisting of a move by $X$ and the reply by $O$, at most
one arc leaves any given field, unless $X$ uses the loop there.
This exception occurs at most once per field. By induction, after
$j\le4$ rounds no field has lost more than $j+1$ of its seven arcs,
so no free move has interrupted the rule. Just before reply $j$,
the field in which $O$ must play has lost at most $j$ arcs. Indeed,
if $X$ has just played in that same field, the move was its unique
loop, and earlier rounds used at most one exit there each. Otherwise
only the first $j-1$ rounds used exits there. Since $j\le4$, one
of the five arcs to $T$ is available. All five visits are confined
to $T$, where $X$ cannot win the game.

This covers every opening and every possible departure. By fixing
an order whenever the defence has a choice, we obtain a single
strategy with the stated guarantees. Combining it with
Section 2 proves Theorem 1.

## 6 Independent checks

The source archive contains three ways to check the result. They
separate questions about mathematical inference from questions about
game search. None is needed for the argument above.

#### Formal proof.

In Lean 4.37.0 ([release](https://github.com/leanprover/lean4/releases/tag/v4.37.0)), the file
`UT3/Plain.lean` describes a position by the mark at each of
the 81 spots, the permanent owner of each field and the prescribed
field if any. The proposition $\mathrm{Can}(n,x,s)$ holds if $X$
has already won or, with time left, no win by $O$ and a nonempty
move list, if the corresponding proposition at depth $n-1$ holds
for some legal move when $x=X$ and for every legal move when $x=O$.
At depth zero only an existing win by $X$ suffices.

The theorem `plain43` proves the proposition at the initial
position for $n=43$ and disproves it for every smaller $n$.
The theorem `sharp43` provides two fixed strategies with
the stated guarantees against arbitrary history-dependent opponents.
Theorem `unique_first` characterises $44$ by the proposition
with $n=42$ after the opening move. The formal proof establishes these
statements for the nine-field game. It uses its own decomposition of
the defensive cases and requires no input from a game search.
Separately, `VisitControl.lean` proves the distinct-visits
lemma, Theorem 3 and Lemma 4 on an arbitrary
vertex type. The statement `visit_iff` quantifies over all
continuations, including the requirement that each move exist.
A second kernel, *nanoda* ([source](https://github.com/ammkrn/nanoda_lib)), checks the exported
proof terms independently of the Lean kernel.

#### Finite strategies.

Two separate certificates encode directed acyclic graphs of positions.
In the upper certificate we retain one move for $X$ and every legal
move for $O$. The lower certificate reverses the roles. A verifier
reconstructs each position from the empty board, recomputes all legal
moves, and merges only equal positions up to simultaneous square
symmetry. There are $7\,977$ distinct internal positions in the upper
certificate and $26\,314\,331$ in the lower one.

An upper leaf must exhibit an $X$ win by ply 43. The lower check
rejects an $X$ win and accepts a win by $O$ or survival through
ply 41. It may also stop when no line can be completed in time.
For this test charge zero for a field owned by $X$, infinity for one
owned by $O$, and otherwise the smallest number of vacancies on a
local line free of $O$, with minimum of the empty set equal to
infinity. Sum these costs over each prospective winning line.
An $X$ move decreases a given sum by at most one, and an $O$ move
cannot decrease it. When $X$ is forced to move outside the prospective
line or in a field already owned by $X$, the first move cannot help
that line, so add one to its required number of moves. The verifier
may stop only if every line requires more moves than $X$ has left.

#### Direct replay.

A third check applies the explicit defence in Sections 4 and 5 to all 81 openings and explores every legal
continuation by $X$ until the appropriate deadline or an earlier win
by $O$. It compares exact positions together with the defender's
memory. It uses neither the cost test nor symmetry. This check also
covers the uniqueness assertion, which does not follow from the
two main certificates alone.

## References

- G. Bertholon, R. Géraud-Stewart, A. Kugelmann, T. Lenoir and D. Naccache. [At Most 43 Moves, At Least 29: Optimal Strategies and Bounds for Ultimate Tic-Tac-Toe](https://arxiv.org/abs/2006.02353v2), 2020.
- [Lean 4.37.0](https://github.com/leanprover/lean4/releases/tag/v4.37.0) and [nanoda](https://github.com/ammkrn/nanoda_lib).
