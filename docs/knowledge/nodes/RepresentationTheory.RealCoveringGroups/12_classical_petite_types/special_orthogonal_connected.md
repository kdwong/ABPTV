---
id: unitary_shimura.special_orthogonal_connected
title: Path connectedness of the real special orthogonal group
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_compact_weyl
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialOrthogonalConnected
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactConnected
  declarations:
  - Langlands.RealCoveringGroups.pathConnectedSpace_standardSpecialOrthogonal
  - Langlands.RealCoveringGroups.pathConnectedSpace_specialLinearOrthogonalSubgroup
verification:
  alignment: pending
---

# Path connectedness of the real special orthogonal group

**Theorem.** Let $`J`$ be a finite set. The real special orthogonal group on
$`\mathbb R^J`$ is path connected in the subspace topology of the space of
real $`J`$-by-$`J`$ matrices.

**Proof.** For a nonzero vector $`v`$, write
$`R_v(x)=x-2\langle v,x\rangle v/\langle v,v\rangle`$ for the
reflection in $`v^\perp`$. The matrix entries of $`R_v`$ depend continuously
on $`v\ne0`$, and $`R_{-v}=R_v`$. By the Cartan–Dieudonné theorem, every
orthogonal transformation is a product of such reflections. Each
reflection has determinant $`-1`$, so a transformation of determinant one
is a product of pairs $`R_vR_w`$.

For each pair choose the sign of $`w`$ so that $`\langle v,w\rangle\ge0`$.
The segment $`c(t)=(1-t)v+tw`$, for $`0\le t\le1`$, avoids zero. Indeed,
$`\langle v,c(t)\rangle>0`$ for $`t<1`$, and $`c(1)=w\ne0`$.
Thus $`t\mapsto R_vR_{c(t)}`$ is a path in the special orthogonal group
from the identity to $`R_vR_w`$. Multiplication of the paths for all
pairs yields a path from the identity to the given transformation.
$`\square`$

**Corollary.** The image of $`\mathrm{SO}(J,\mathbb R)`$ in
$`\mathrm{SL}(J,\mathbb R)`$ is path connected for the topology
induced by the real special linear group.

**Proof.** The map from the special orthogonal group onto this
image is continuous because it preserves all matrix entries and both
topologies are induced by those entries. A continuous image of a
path connected space is path connected. $`\square`$
