# Independence probability across nested permutation slices

## Original statement

For positive even $k$, put $m=2^{k/2}$ and $n=m^k$. For a fixed vertex subset $I$ in the random permutation construction, the probability that $I$ is independent is at most $2^{-k|I|}(1+|I|m/n)^{kn/m}$.

## Source or original work

István Tomon, Box-Delaunay graphs of large chromatic number, arXiv fixed edition, Section 2, Lemma 4, pages 4 and 5.

## Definitions and assumptions

Each level divides the positions into interval blocks. Inside a block a slice consists of positions with the same preceding value. Independently sampled binary gadgets supply the new low-order ranks on all slices.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Box-Delaunay graphs of large chromatic number

https://arxiv.org/pdf/2609.01439v1

File SHA-256: 2f71a41348e37191a6a6d6c2fa227c2aa94f1bd3d7e3cb8ae43cdce0dc8a53b2

Section 2, Lemma 4, pages 4 and 5

Lemma 4. Let $I\subset[n]$. The probability that $I$ is an independent set in $G$ is at most $2^{-|I|k}\left(\frac{|I|m}{n}+1\right)^{kn/m}.$
