# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Cameron et al., Question 4.25 (first question) on exponentially many minimal forts

## Original statement

    Does there exist an infinite family of finite simple graphs of unbounded order whose number of inclusion-minimal forts grows exponentially in the order? More precisely, is there a real number $b>1$ such that for every $N\in\mathbb{N}$ there exist $n>N$ and an $n$-vertex graph $G$ with $m(G)\geq b^n$, where $m(G)$ counts its inclusion-minimal forts?

## Source or original work

    Thomas R. Cameron, Leslie Hogben, Franklin H. J. Kenter, Seyed Ahmad Mojallal, and Houston Schuerger, Forts, (fractional) zero forcing, and Cartesian products of graphs, arXiv:2310.17904v1 (2023). Question 4.25, first question, §4, p. 16. The fort and fort hypergraph are defined on p. 3.

## Definitions and assumptions

    Graphs are finite, simple and undirected, with nonempty vertex sets. A fort of $G$ is a nonempty subset $F\subseteq V(G)$ satisfying $|N_G(v)\cap F|\ne 1$ for every $v\notin F$, where $N_G(v)$ is the open neighborhood of $v$. A fort is inclusion-minimal if every proper subset fails to be a fort. The count $m(G)$ is at most $2^{|V(G)|}$, so the question uses a fixed exponential lower bound along unbounded orders.
