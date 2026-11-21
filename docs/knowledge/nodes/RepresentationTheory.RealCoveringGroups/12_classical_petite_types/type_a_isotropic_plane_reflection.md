---
id: unitary_shimura.type_a_isotropic_plane_reflection
title: Reflection of a coordinate plane in isotropic coordinates
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.orthogonal_isotropic_root_spaces
- unitary_shimura.type_a_orthogonal_block_borel
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAIsotropicPlaneReflection
  declarations:
  - Langlands.RealCoveringGroups.typeAOrthogonalIsotropicChange_reflection
  - Langlands.RealCoveringGroups.orthogonalPairingMonomialMatrix_sandwich_rootVector
verification:
  alignment: pending
---

# Reflection of a coordinate plane in isotropic coordinates

Let $a,b$ denote the two standard coordinates of one of the planes,
and let $C$ be the change of basis with columns $e_a+\mathrm{i}e_b$
and $(e_a-\mathrm{i}e_b)/2$ in that plane. In each other plane
use the same choice of basis. Write $R$ for the coordinate
reflection negating $e_b$ and fixing the other coordinates.

**Proposition.** One has $RC=CD$, where $D$ fixes the isotropic
coordinates outside the indicated plane and sends the two isotropic
coordinate vectors in that plane to $2e_b$ and $e_a/2$ respectively.

More generally, let $i\mapsto\bar i$ be an involutive pairing of
the coordinate labels. Let $\sigma$ be an involution of the labels
commuting with the pairing, and let $D e_i=c_i e_{\sigma i}$.
Suppose $c_{\bar i}=c_{\sigma i}$ for every label $i$. For the
paired matrix unit $Q_{ij}=E_{ij}-E_{\bar j\bar i}$, one has
$$
DQ_{ij}D=c_i c_{\sigma j}Q_{\sigma i,\sigma j}.
$$

**Proof.** The reflection interchanges $e_a+\mathrm{i}e_b$ and
$e_a-\mathrm{i}e_b$, yielding the prescribed two coefficients
in the columns of $CD$. It fixes the other columns.
In the second assertion, $DE_{ij}D=c_i c_{\sigma j}E_{\sigma i,\sigma j}$
follows by evaluating on the coordinate vectors. The analogous
coefficient for $E_{\bar j\bar i}$ is
$c_{\bar j}c_{\sigma\bar i}=c_{\sigma j}c_i$. The displayed equality
follows by subtraction. $\square$
