# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Can two rooted graphs be indistinguishable in the continuous-time noisy voter model?

## Original statement

    Do there exist two non-isomorphic rooted graphs $(G_1,u_1)$ and $(G_2,u_2)$ and a common noise parameter $\varepsilon\in(0,1)$ for which continuous-time noisy voter observations at the respective roots are asymptotically indistinguishable?
    
    For each positive integer $n$, the observation under hypothesis $i$ is the entire root-opinion path $O_i^{(n)}=(X_t^{(i)}(u_i))_{0\le t\le n}$ in $\{0,1\}^{[0,n]}$, equipped with the product $\sigma$-algebra. The pair is indistinguishable if there is no sequence of measurable decision sets $A_n\subseteq\{0,1\}^{[0,n]}$ such that
    $$
    \mathbb P_1(O_1^{(n)}\in A_n)\longrightarrow 1,\qquad
    \mathbb P_2(O_2^{(n)}\in A_n)\longrightarrow 0
    \quad\text{as }n\to\infty.
    $$
    Here $A_n$ is the region in which the test declares the first rooted graph, and $\mathbb P_i$ is the law of the process on $G_i$.

## Source or original work

    Itai Benjamini, Hagai Helman Tov and Maksim Zhukovskii. Global information from local observations of the noisy voter model on a graph. The Annals of Probability, volume 51, issue 5, pages 1963 to 1992, 2023. The closing question of the opening paragraph of Section Seven point Four, Other models, on page thirty-four of the arXiv version. The graph and observation setup is in Section One on page two.

## Definitions and assumptions

    Each graph is simple, connected, and locally finite, with at least one neighbor at every vertex. Finite and infinite graphs are allowed. An isomorphism of rooted graphs must carry the first root to the second.
    
    At time zero the vertices have independent fair opinions in $\{0,1\}$. Each vertex has an independent rate-one Poisson clock. At each ring, independently of the clocks, initial opinions and other rings' choices, with probability $\varepsilon$ the ringing vertex draws a fresh fair opinion and with probability $1-\varepsilon$ it copies the opinion of a uniformly chosen neighbor immediately before the ring. The opinion after the update is the value at the ring time. The test observes only the opinion at the designated root.
