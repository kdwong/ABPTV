---
id: harish_chandra.osborne_diagonal
title: Diagonal adjoint coordinates modulo the compact and nilpotent directions
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.killing_coordinates
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneDiagonal
  declarations:
  - Langlands.HarishChandra.Osborne.killing_lift
  - Langlands.HarishChandra.Osborne.diagonal_span
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Diagonal adjoint coordinates modulo the compact and nilpotent directions

**Lemma.** Write $`B`$ for the Killing form, $`L\subseteq\mathfrak g`$ for a linear subspace containing its radical, and $`e`$ for a basis of the finite-dimensional Lie algebra. Every linear functional killing $`L`$ is of the form $`B(X,-)`$ with $`B(X,L)=0`$. Suppose $`\mathrm{ad}(X)`$ is diagonal in $`e`$ whenever $`B(X,L)=0`$. If

$$
 B(X,A_{ij})=(\mathrm{ad}X)_{ij}
$$

for every $`X,i,j`$, then $`A_{ij}\in L`$ for $`i\ne j`$ and the $`A_{ii}`$ span $`\mathfrak g/L`$.

**Proof.** The image of the dual of the map $`X\mapsto B(X,-)`$ is the annihilator of its kernel. Reflexivity and symmetry give the first assertion. Every functional killing $`L`$ therefore vanishes on each off-diagonal element. If it kills the diagonal elements too, the representing $`X`$ satisfies $`\mathrm{ad}X=0`$. Thus $`B(X,-)=0`$. Separation by linear functionals gives both conclusions. $`\square`$
