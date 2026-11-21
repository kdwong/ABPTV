---
id: unitary_shimura.type_a_general_linear_root_family
title: The original rank-one root homomorphisms in type A
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_matrix_diagonal_root_spaces
- unitary_shimura.type_a_matrix_cartan_involution
- unitary_shimura.type_a_general_linear_plane_differential
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGeneralLinearRootFamily
  declarations:
  - Langlands.RealCoveringGroups.exists_typeAGeneralLinearRootData
verification:
  alignment: pending
---

# The original rank-one root homomorphisms in type A

**Proposition.** Let $\alpha$ be a root of the split diagonal Cartan
in the actual real general linear Lie algebra. Write
$\alpha(H)=H_{ii}-H_{jj}$ in units matrix coordinates. There is a
smooth rank-one group homomorphism given by the block on the ordered
plane $(i,j)$ and the identity on the complementary coordinates.
Its differential $\phi$ sends the upper generator to $E_{ij}$ and
the diagonal generator to $E_{ii}-E_{jj}$. In particular, $\phi$
is nonzero, the image of the upper generator lies in the ordinary
$\alpha$-weight space, and the image of the diagonal generator lies
in the split Cartan. The differential commutes with the
negative-transpose involutions. The compact rotation on the same
plane is normalized for $\phi$.

**Proof.** The root classification supplies the distinct coordinates
$i,j$. The matrix block calculation for the smooth plane embedding
gives the two asserted images. The formula for the bracket with a
diagonal matrix proves the ordinary weight equation for $E_{ij}$.
On the Lie algebra the complementary block is zero, so extension by
zero commutes with negative transpose. The rotation normalization
is the one for the same block embedding. $\square$
