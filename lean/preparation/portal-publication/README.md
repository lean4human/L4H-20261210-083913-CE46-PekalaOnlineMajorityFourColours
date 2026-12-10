# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Pękała’s Problem 11 on four-colour online majority edge-colouring

## Original statement

    Is it true that for every $n \in \{5,6,7\}$, Algorithm has a strategy using at most four colours that guarantees a majority edge-colouring of the final graph against every Presenter strategy, when the final graph is required to have $n$ vertices and minimum degree exactly $2$?

## Source or original work

    Paweł Pękała, On-Line Majority Edge-Colourings of Graphs, arXiv:2609.37973v1 (2026). §6, Problem 11, printed and PDF p. 13. The adversarial reveal model is in §1, p. 3, and the known-number-of-vertices setting is introduced in §4, p. 7.

## Definitions and assumptions

    The game starts with an edgeless simple graph on $n$ vertices. Algorithm knows $n$ and the required final minimum degree in advance. Presenter reveals a previously unrevealed edge at each move and may use the full history, including all colours assigned so far. Algorithm must colour that edge immediately and irrevocably from a fixed palette of four colours. Presenter may stop when every vertex has degree at least $2$ and some vertex has degree $2$. In a majority edge-colouring, for every vertex $v$ and colour $c$, at most $\lfloor d(v)/2\rfloor$ edges incident with $v$ have colour $c$, where $d(v)$ is the degree of $v$ in the final graph.
