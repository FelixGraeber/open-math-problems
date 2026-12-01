# The minimum for the 3 × 3 × 3 grid is eleven segments

Felix Gräber, with Codex. Marco Ripà gave a twelve-segment covering tree and asked whether it can be improved. Eleven segments suffice, and a finite enumeration proves that ten cannot suffice. A segment may pass through a branch point. The tree may extend outside the grid's bounding box. [Ripà’s original question and construction](https://math.stackexchange.com/questions/4848183)

## An eleven-segment tree

Translate the grid to `{−1,0,1}³` and put `s = √2`. Each row below gives the segment `p + u d` for `−4 ≤ u ≤ 4`. Adding `(1,1,1)` to each segment returns to the original coordinates.

| Segment | p | d |
|---|---|---|
| A | (−1,−1,−1) | (0,1,1) |
| B | (−1,−1,0) | (0,1,−1) |
| C | (−1,−1,1) | (1,0,−1) |
| D | (−1,0,1) | (1,0,0) |
| E | (−1,1,−1) | (1,0,1) |
| F | (−1,1,0) | (1,−1,0) |
| G | (0,−1,−1) | (0,1,0) |
| H | (0,−1,1) | (0,1,0) |
| I | (1,−1,1) | (0,1,−1) |
| J | (1,0,−1) | (0,1,1) |
| K | (0,s,−1) | (1,1,−s) |

For a short coverage check, the three matrices show one covering segment for each point. The matrices correspond to `x = −1, 0, 1` in that order. Within each matrix, rows index `y = −1, 0, 1` and columns index `z = −1, 0, 1`.

```text
A B C       G C H       C F I
B A D       G F D       J I D
E F A       G E H       I J E
```

K meets C, D, A, F, E, G and I at respective values of its parameter `−1−s, −s, −1, −s/2, 1−s, 0, 1`. Among A–J the only intersections are A–B at `(−1,−1/2,−1/2)`, D–H at `(0,0,1)` and I–J at `(1,1/2,−1/2)`. K misses B, H and J. These incidences follow by substitution using `s² = 2`. Thus seven segments attach to K, and the three remaining segments each attach to exactly one of those seven. The union is a tree. The construction alone answers Ripà’s question about improving twelve.

## Why ten segments cannot cover the grid as a tree

Enlarge the segments to their supporting lines. Their intersection graph must be connected if the segments form a tree. Call a support *anchored* when it contains at least two of the 27 grid points. All anchored lines occur among pairs of grid points, and any line contains at most three grid points. Coincident supports can be merged in this necessary condition.

With at most ten supports, two or more unanchored supports can cover at most `8·3 + 2 = 26` points together with the others. If there is exactly one unanchored support, the other nine must cover at least 26 points. If all supports are anchored, it suffices to examine ten distinct anchored lines. A smaller connected cover can be enlarged by adding unused anchored lines, each of which meets the already covered grid.

The accompanying C++20 verifier enumerates the following finite cases by integer arithmetic, without quotienting by symmetry.

| Anchored lines | Grid points covered | Enumeration result |
|---|---|---|
| 10 | 27 | 24,762 distinct families. Every intersection graph has at least 6 components. |
| 9 | exactly 26 | No families, over all 27 choices of the omitted point. |
| 9 | 27 | 27 families. Each consists of nine pairwise disjoint lines and has the obstruction below. |

For each nine-line partition the verifier finds two pairs of parallel lines whose respective containing planes are disjoint and parallel. A line meeting both members of either pair lies in their plane. No line can lie in both planes. Thus the tenth line cannot meet every member of the partition, which would be necessary for connectedness.

To reproduce the enumeration, generate the distinct anchored lines using all pairs from the grid and record their 27-bit incidence masks. At each recursive step choose an uncovered point, and branch on the surviving lines through it. With `m` points missing and `k` slots left, the next line must account for at least `m−3(k−1)` of those points. Assign each cover to the first eligible line through that pivot to avoid repeated branches. If coverage finishes before the budget is used, try every remaining completion. For the middle row, prohibit every line containing the omitted point. The intersection predicate for distinct nonparallel lines `p+u d` and `q+v e` is `(q−p)·(d×e)=0`. The upper-bound check also verifies the segment parameter bounds, doing exact arithmetic in the ring of numbers `a+b√2` with integer `a,b`.

Build and run the standalone verifier with `c++ -std=c++20 -O2 verify.cpp -o verify` followed by `./verify`. The count in [OEIS A319259](https://oeis.org/A319259) gives 12 for the three-dimensional grid of side three. The eleven-segment tree above supplies a counterexample to that entry.

## Formal certificate

The full theorem has also been checked in Lean. It constructs a tree of eleven nondegenerate closed segments and excludes every connected cover of the grid by at most ten closed segments, including covers with cycles, overlapping segments, or degenerate segments. The stock project checker accepted `OMA.solution` locally against the corrected statement. The kernel reported exactly `propext`, `Classical.choice` and `Quot.sound`. This certificate concerns the corrected optimality statement. The project's earlier statement only verified coverage by the twelve segments supplied in the original question.

[Corrected Lean statement](https://github.com/FelixGraeber/open-math-problems/blob/03a1e5c348ae43eb048f0e01eef22e72ce0f452d/statements/mse-4848183.lean) · [Complete Lean proof](https://github.com/FelixGraeber/open-math-problems/blob/d2cf25422c6ceca5717479b7baaea38c9890df3e/proofs/mse-4848183.lean) · [Project submission](https://github.com/lefttosolve2/open-math-agents/pull/80917#issuecomment-7306905395)
