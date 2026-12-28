---
id: harish_chandra.osborne_killing
title: An invariant choice of representatives for adjoint coordinates
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.killing_coordinates
- harish_chandra.dual_separation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneKilling
  declarations:
  - Langlands.HarishChandra.Osborne.adjoint_conjugate
  - Langlands.HarishChandra.Osborne.killing_transport
  - Langlands.HarishChandra.Osborne.killing_complement
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# An invariant choice of representatives for adjoint coordinates

**Lemma.** Write $B$ for the Killing form. For a reductive complex Lie algebra with the compact action of an algebraic Harish-Chandra pair, $\operatorname{ad}(\operatorname{Ad}(k)X)=\operatorname{Ad}(k)\operatorname{ad}(X)\operatorname{Ad}(k)^{-1}$ and $B(X,\operatorname{Ad}(k)Y)=B(\operatorname{Ad}(k^{-1})X,Y)$. There is a $K$-stable subspace $M$ on which the map $Y\mapsto B(-,Y)$ is injective and whose image contains every linear functional $X\mapsto l(\operatorname{ad}X)$ for $l\in\operatorname{End}(\mathfrak g)^*$.

**Proof.** The first equality follows by preservation of the bracket. The second follows from invariance of trace under change of basis. The right radical of $B$ is therefore $K$-stable. Choose an equivariant projection onto it and let $M$ be the kernel of the projection. This proves injectivity. Represent the required functional by the lemma on Killing coordinates and subtract the projection of its representing vector. $\square$
