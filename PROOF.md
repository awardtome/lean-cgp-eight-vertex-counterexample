# An Eight-Vertex Counterexample to the Rhombus Conjecture for Chordal Graph Polytopes

**Zuan Fan (范祖桉), Hainan Normal University (海南师范大学)**

We refute [Linusson and Restadh, Conjecture 3.4](https://arxiv.org/html/2305.05275) on eight vertices. Write $c_G(S)=1$ if $S$ is a clique in $G$, and 0 otherwise, for every subset $S$ of size at least two. In the convex hull of these vectors over chordal graphs, the two points constructed below are nonadjacent, although their sum cannot be represented as a different pair of vertices. Each distinct 0–1 generator is extreme: a convex combination producing a 0 or 1 in a coordinate forces that value in every positively weighted summand.

## The construction

The graph vertices are 0 through 7; for example, 01 denotes the undirected edge between 0 and 1. The eight disjoint blocks are:

| Block | Edges |
| --- | --- |
| a | 01, 03, 04, 12, 13, 14, 24, 34 |
| b | 05, 06, 56 |
| c | 07 |
| d | 15 |
| e | 16 |
| f | 23, 26, 36 |
| g | 27 |
| h | 45, 47, 57 |

A word such as `abg` denotes the graph consisting of those blocks. Set A = abg and B = cdefh. A perfect elimination order means each vertex's later neighbors form a clique; the displayed orders certify that the five graphs are chordal.

| Blocks | Maximal cliques | Perfect elimination order |
| --- | --- | --- |
| abg | 0134, 124, 056, 27 | 3,5,6,0,1,4,2,7 |
| cdefh | 07, 15, 16, 236, 457 | 0,2,3,4,6,1,5,7 |
| acde | 0134, 124, 07, 15, 16 | 2,3,4,5,6,1,0,7 |
| cdfgh | 07, 15, 236, 27, 457 | 0,1,3,4,5,6,2,7 |
| befh | 056, 16, 236, 457 | 0,1,2,3,4,6,5,7 |

## Why A and B are not adjacent

Set Z = acde, W = cdfgh and T = befh. In the table every maximal clique lies within one block, so each nontrivial clique coordinate of these five graphs is either zero throughout or is the indicator for a single block. Each block occurs equally often on both sides of the following equation, with multiplicities as displayed:

$$c_Z+c_W+c_T=c_A+2c_B.$$

Dividing by three puts a positive-weight convex combination of Z, W, T on the endpoint segment. But the coordinates 01 and 06 agree with one another along the whole endpoint segment: both equal 1 at A and 0 at B. They differ at Z, so Z is off the segment. If the segment were a face, every positively weighted summand would have to lie on it. Thus it is not an edge.

## Why there is no alternative equal-sum pair

Suppose chordal D and E satisfy $c_D+c_E=c_A+c_B$. The two-element coordinates require D and E to partition exactly the union edges. Every endpoint clique must be fully in one partner, since its coordinate sums to 1. Thus the edges of each block are synchronized: in a, the cliques 0134 and 124 share edge 14; in b, f and h use 056, 236 and 457. The singleton blocks are immediate. An unexpected triangle of the union, absent as a clique in both endpoints, is forbidden in either partner. Likewise neither partner can contain an induced cycle of length at least four.

Triangle 123 forces a and f to be opposite, since its edges use exactly those blocks. Swap D and E so that a is in D and f in E. The remaining obstructions are listed below; for the cycles, the list of blocks identifies every possible chord. In particular the first three displayed cycles have no potential chords in the union, and the last has only chords 12 and 56, which are absent if a and b are absent.

| Forbidden block configuration in either partner | Witness |
| --- | --- |
| abd all present | unexpected triangle 015 |
| abe all present | unexpected triangle 016 |
| abh all present | unexpected triangle 045 |
| ach all present | unexpected triangle 047 |
| agh all present | unexpected triangle 247 |
| bch all present | unexpected triangle 057 |
| acg all present | induced cycle 0–1–2–7–0 |
| bcfg all present | induced cycle 0–6–2–7–0 |
| bfgh all present | induced cycle 2–6–5–7–2 |
| defgh all present and a,b both absent | induced cycle 1–5–7–2–6–1 |

1. If b is in D, triangles 015, 016 and 045 put d, e and h in E. If g were also in E, then E would have the induced five-cycle 1–5–7–2–6–1. So g is in D, and cycle 0–1–2–7–0 puts c in E. Thus D = A and E = B.
2. If b is in E and g were in E, the cycles 0–6–2–7–0 and 2–6–5–7–2 would put c and h in D, creating triangle 047 there. Hence g is in D. Cycle 0–1–2–7–0 and triangle 247 put c and h in E; then E has triangle 057, a contradiction.

This exhausts the cases. The only unordered pair with the proposed sum is the endpoint pair itself. No claim is made that eight vertices are necessary.

