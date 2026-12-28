---
id: reductive_groups.lie_equivalence_graph_normalizer
title: Normalizer of the graph of a Lie algebra isomorphism
kind: theorem
status: admitted
primary_topic: AlgebraicGroups.ReductiveGroups
topics:
- AlgebraicGroups.ReductiveGroups
---

# Normalizer of the graph of a Lie algebra isomorphism

**Proposition.** Let $`R`$ be a commutative ring and let
$`d:\mathfrak g\to\mathfrak h`$ be an isomorphism of Lie algebras
over $`R`$. If $`Z(\mathfrak h)=0`$, the graph
$`\Gamma_d=\lbrace(X,dX)\mid X\in\mathfrak g\rbrace`$ is self-normalizing
in $`\mathfrak g\times\mathfrak h`$.

**Proof.** Let $`(X,Y)`$ belong to the normalizer of $`\Gamma_d`$.
For every $`U\in\mathfrak g`$, the bracket of $`(U,dU)`$ with $`(X,Y)`$
belongs to $`\Gamma_d`$. Therefore

$$
[dU,Y]=d[U,X]=[dU,dX].
$$

Surjectivity of $`d`$ gives $`Y-dX\in Z(\mathfrak h)=0`$.
Thus $`(X,Y)`$ belongs to $`\Gamma_d`$. The reverse inclusion follows
because $`\Gamma_d`$ is a Lie subalgebra. $`\square`$

The earlier Lean edition contains the formalization in [`LieEquivalenceGraph.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/AlgebraicGroups/ReductiveGroups/LieEquivalenceGraph.lean#L18).
