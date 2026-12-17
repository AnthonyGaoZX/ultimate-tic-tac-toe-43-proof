# Certificate formats for open Ultimate Tic-Tac-Toe

This document specifies the two files checked by `python verify.py`.

## Game and claims

Fields and spots use the same row-major indexing.

```
0 1 2
3 4 5
6 7 8
```

The eight lines are 012, 345, 678, 036, 147, 258, 048, 246. The first player is X. After a legal mark (i,j), use field j unless it is full *after* the mark. When that field is full, or at the start, any vacancy may be used. Only the first line in a field assigns an owner. A captured field stays playable and can never change owners. Three owned fields in a line end the game.

The basic certificate is a byte string, optionally gzip-compressed. It starts with one ASCII line ending in LF. The caller supplies the expected polarity and odd target independently. A changed header cannot change the requested theorem.

| Header | What success proves | Universal layer | Player choosing one edge |
|---|---|---|---|
| `UT3D1 U 43` | X forces a win within 43 plies | O | X |
| `UT3D1 L 43` | O can prevent an X win through ply 41 | X | O |

For general targets T the horizons are T and T−2 respectively. Only X can first win on an odd ply. Both streams start on the empty board.

## Depth-first parsing

Start with an empty set of exact keys. A node receives its board and ply count t from its parent. The first successful test below consumes no bytes.

1. **Leaf**. In U, accept an X win at or before the horizon. Reject an O win or a missed deadline. In L, reject an X win first, then accept an O win, reaching the horizon, or a successful cost cut. In the open files the board cannot run out of moves before the horizons. An empty required move list is rejected.
2. **Join**. Canonicalise the non-leaf position. If its key has already occurred, return success. Every move increases the number of marks by one. A repeated position can never be an ancestor in the current DFS stack, so its first traversal has completed. Insert each new internal key before reading its record.
3. **Expansion**. Read the record below in canonical coordinates and derive each child by a legal move. Recurse in the specified order. A single rejected child fails the entire proof.

The reader must consume the stream exactly, with no missing or trailing bytes.

### Canonical coordinates

A field word is `Xmask | (Omask << 9) | (owner << 18)`, with bit j for spot j. The owner trit is 0, 1 or 2 for none, X or O. Let f be the active field or 9 for a free choice. The key is the lexicographically least integer tuple `(f,w0,w1,w2,w3,w4,w5,w6,w7,w8)` among the eight simultaneous square symmetries. Every symmetry fixes 9. Move (i,j) becomes (p(i),p(j)), with field owners permuted along with fields. Turn and remaining depth follow from the mark count. Use the actual tuple or an injective encoding for equality, even if hashing it to find a bucket. A digest alone is insufficient.

The reader may stay on a representative or invert its chosen permutation before applying a move. A tie gives two copies of the same complete marked board and active field in canonical coordinates. Every child is then determined up to symmetry.

### Node records

- A choice stores a single unsigned byte `9*i+j`, in 0 through 80. Check both the field restriction and vacancy.
- A universal record stores an unsigned little-endian 16-bit vacancy mask for the active field, or nine such masks in order 0 through 8 on a free choice. Compare each mask in full against the exact legal set. The seven high bits are zero. Read **all** masks before visiting children. Enumerate the indicated moves in increasing (field,spot) order.
- There are no separators, node numbers, child lengths or per-leaf opcodes. Every omitted record is forced by a leaf or an exact join.

### Cost cut

Let r(i) be zero for a field owned by X, infinity for one owned by O, and otherwise the minimum number of vacant spots on a line containing no O. An empty minimum is infinite. For each meta-line, sum its three costs. Add one to **that line** when X is to move and the active field is specified and is either outside the line or already owned by X. With a lower horizon H, cut only when every adjusted sum exceeds the number of X moves left, `(H+1)//2 - (t+1)//2`.

A line that will be won by X must reach cost zero. An X move can reduce its sum by at most one and an O move cannot reduce it. The additional unit is charged only when the first X move cannot help that line. Python uses 99 for infinity and the generator uses 40. Both exceed the relevant quotas.

## Expected results

| Quantity | U | L |
|---|---:|---:|
| Bytes in gzip file | 3,947 | 11,071,346 |
| Bytes in the proof stream | 10,147 | 31,959,270 |
| Distinct internal positions | 7,977 | 26,314,331 |
| Universal records | 2,159 | 5,600,848 |
| Edges | 13,139 | 46,338,247 |
| Arrivals at leaves | 270 | 15,889,695 |
| Joins | 4,893 | 4,134,222 |

Expanded positions + arrivals at leaves + joins = edges + 1. Counts are consistency checks. Acceptance depends on the game recursion.

The gzip digests are in `certs/SHA256SUMS`. The SHA-256 digests of the uncompressed streams are

```
fa196c15fe967ede83bcb89ff7c8f8a5bf82be05da81aa66c91fa1863d35c827  upper43
d115b67591382ca032face166ad41cd5a2399d649c56fa8a4a01536b6ecc3a51  lower43
```
