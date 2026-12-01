## An optimal policy for every finite horizon, and a failure of greedy guessing

For Nate River’s [moving-target game](https://mathoverflow.net/questions/464486/hunting-an-invisible-target), one can compute an optimal guess after every history using integer arithmetic alone. An exact consequence is that a posterior-mode guess can be strictly suboptimal, even when **every tie is broken with full knowledge of the remaining horizon**. The first such horizon from the prescribed starting point is seven.

Let $w_z$ be the number of surviving histories at site $z$ before the next target move. Initially $w_0=1$ and all other entries vanish. Put $v_j=w_{j-1}+w_j+w_{j+1}$. On guessing $j$, the hit and miss histograms are $H_j=v_j e_j$ and $M_j=v-H_j$. Write $F_n(w)$ for the maximum sum of future hits over all continuations of these histories through $n$ further moves. Then $F_0(w)=0$, and

$$
F_{n+1}(w)=\max_j\{3^n v_j+ F_n(H_j)+F_n(M_j)\}.
$$

At each turn, guess a maximizer and update the histogram from the yes/no reply. This specifies an exact strategy for every horizon. Its expected score from the origin is $F_N(e_0)/3^N$. Only the finite support of $v$ needs to be tested when it is nonempty. Any guess outside that support certainly misses. One can instead guess a support point and follow the former miss strategy after either answer, earning the same future score and additional immediate hits.

For the proof, fix an arbitrary adaptive policy and condition on its next guess. Every history that reaches the guess earns one hit on each of its $3^n$ continuations. The two resulting branches are disjoint, and their remaining scores are bounded by the two smaller values above. Conversely, joining optimal continuation policies at a maximizing guess attains the bound. Induction proves both assertions. Randomization cannot increase the value, since conditioning on the guesser’s independent random inputs gives a deterministic policy. The target’s one-step distribution and the feedback are the only inputs to this recursion.

For evaluation, translation invariance and homogeneity give $F_n(H_j)=v_j F_n(e_0)$. To compute the best possible greedy score, take the same recursion but allow only $j$ with maximal $v_j$, also optimizing all later ties. The following are **total scores**, each with denominator $3^N$ for its expectation.

| Rounds | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Optimal | 1 | 6 | 26 | 102 | 374 | 1320 | 4537 | 15312 |
| Best greedy | 1 | 6 | 26 | 102 | 374 | 1320 | 4536 | 15309 |

Here is the non-greedy decision inside one optimal seven-turn policy. After misses at $-1,0,2,0,2$, two turns remain. The predicted histogram on sites $-6,\ldots,6$ is $0,1,4,12,18,26,28,21,16,8,9,3,1$. Guessing the unique mode $0$ gives total score 168 for these surviving histories, even with an optimal last guess. Guessing $-1$, with mass 26, gives 169. Optimizing over all reachable tie-breaks still leaves the gap of $1/2187$ in the seven-turn expected score.

The original discussion recognized that a hit restarts the game and suggested a Bellman approach. Genbox’s [earlier formal statement](https://github.com/lefttosolve2/open-math-agents/pull/101892) addresses the two-round problem with first guess fixed at zero. The present result proves a strategy for arbitrary horizons and arbitrary integer guesses, and identifies a concrete cost of greediness.
