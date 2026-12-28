---
id: harish_chandra.graph_inverse
title: Inverse images by composition of graphs
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.inverse_parabolic
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GraphInverse
  declarations:
  - Langlands.HarishChandra.Parabolic.inverse_of_graph
---

# Inverse images by composition of graphs

**Lemma.** Suppose the compact inclusion for a parabolic $`U`$
is the composition of the compact inclusions for an outer
parabolic $`A`$ and an inner parabolic $`B`$. Write $`j_D,r_D`$
for the inclusion and Levi projection of $`D=U,A,B`$.
Assume that for every $`X\in\mathfrak g`$ and $`Y\in\mathfrak m`$
one has

$$
(\exists Z,\space j_U Z=X,\space r_U Z=Y)
\quad\Longleftrightarrow\quad
(\exists V,W,\space j_A V=X,\space r_A V=j_B W,\space r_B W=Y).
$$

Then $`U`$ is the inverse image of $`B`$ under the projection of $`A`$,
with the specified projections.

**Proof.** Apply the forward implication with $`X=j_U Z`$ and
$`Y=r_U Z`$. The resulting $`V`$ and $`W`$ are unique by injectivity
of $`j_A`$ and $`j_B`$. The maps $`Z\mapsto V`$ and $`Z\mapsto W`$
are Lie algebra homomorphisms by the same injectivity. The
reverse implication shows that every $`V`$ with $`r_A V`$ in
$`\mathrm{im}j_B`$ occurs in this manner. $`\square`$
