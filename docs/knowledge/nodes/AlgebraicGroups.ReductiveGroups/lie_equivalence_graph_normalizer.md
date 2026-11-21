---
id: reductive_groups.lie_equivalence_graph_normalizer
title: Normalizer of the graph of a Lie algebra isomorphism
kind: theorem
status: proved
primary_topic: AlgebraicGroups.ReductiveGroups
topics:
- AlgebraicGroups.ReductiveGroups
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.ReductiveGroups.LieEquivalenceGraph
  declarations:
  - Langlands.ReductiveGroups.normalizer_graph_lieEquiv
verification:
  alignment: pending
---

# Normalizer of the graph of a Lie algebra isomorphism

**Proposition.** Let $R$ be a commutative ring and let
$d:\mathfrak g\to\mathfrak h$ be an isomorphism of Lie algebras
over $R$. If $Z(\mathfrak h)=0$, the graph
$\Gamma_d=\{(X,dX)\mid X\in\mathfrak g\}$ is self-normalizing
in $\mathfrak g\times\mathfrak h$.

**Proof.** Let $(X,Y)$ belong to the normalizer of $\Gamma_d$.
For every $U\in\mathfrak g$, the bracket of $(U,dU)$ with $(X,Y)$
belongs to $\Gamma_d$. Therefore
$$
[dU,Y]=d[U,X]=[dU,dX].
$$
Surjectivity of $d$ gives $Y-dX\in Z(\mathfrak h)=0$.
Thus $(X,Y)$ belongs to $\Gamma_d$. The reverse inclusion follows
because $\Gamma_d$ is a Lie subalgebra. $\square$
