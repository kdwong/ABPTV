---
id: unitary_shimura.compact_adjoint_invariant_form
title: An adjoint-invariant positive form from a Cartan involution
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cartan_involutions
- unitary_shimura.lie_group_differential
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactAdjointInvariantForm
  declarations:
  - Langlands.RealCoveringGroups.exists_adjointInvariant_bilinForm_of_cartan_fixed
verification:
  alignment: pending
---

# An adjoint-invariant positive form from a Cartan involution

**Proposition.** Let $`G`$ and $`L`$ be real Lie groups, and suppose that
$`\mathfrak g=\mathrm{Lie}(G)`$ is finite-dimensional and semisimple.
Let $`\vartheta`$ be a Cartan involution of $`\mathfrak g`$. Suppose that
$`f\colon L\to G`$ is a smooth homomorphism whose differential
$`d f_1\colon\mathrm{Lie}(L)\to\mathfrak g`$ is injective and takes
values in the fixed subalgebra of $`\vartheta`$. Then
$`\mathrm{Lie}(L)`$ admits a positive definite symmetric bilinear
form invariant under $`\mathrm{Ad}(L)`$.

**Proof.** Let $`\kappa`$ be the Killing form of $`\mathfrak g`$ and define

$$
B(X,Y)=-\kappa(d f_1 X,d f_1 Y).
$$

The symmetry of $`\kappa`$ gives the symmetry of $`B`$. For $`X\ne0`$,
the vector $`d f_1 X`$ is nonzero and fixed by $`\vartheta`$. The Cartan
condition gives

$$
B(X,X)=-\kappa(d f_1 X,\vartheta(d f_1 X))>0.
$$

For every $`l\in L`$, differentiation of the equality
$`f(lxl^{-1})=f(l)f(x)f(l)^{-1}`$ yields
$`d f_1\circ\mathrm{Ad}(l)=\mathrm{Ad}(f(l))\circ d f_1`$.
Since $`\mathrm{Ad}(f(l))`$ preserves the Killing form, it follows
that $`B(\mathrm{Ad}(l)X,\mathrm{Ad}(l)Y)=B(X,Y)`$.
$`\square`$
