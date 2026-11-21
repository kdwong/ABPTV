---
id: unitary_shimura.type_a_two_block_levi_charts
title: Lie group structures on the Borel and compact subgroups of the matrix Levi
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_two_block_levi
- unitary_shimura.type_a_parabolic_lie_group
- unitary_shimura.type_a_orthogonal_cayley_lie_group
- unitary_shimura.type_a_upper_triangular_lie_group
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATwoBlockLeviCharts
  declarations:
  - Langlands.RealCoveringGroups.contMDiff_typeATwoBlockLeviMulEquiv
  - Langlands.RealCoveringGroups.typeATwoBlockLeviCompactChartedSpace
  - Langlands.RealCoveringGroups.lieGroup_typeATwoBlockLeviCompact
  - Langlands.RealCoveringGroups.compactSpace_typeATwoBlockLeviCompact
  - Langlands.RealCoveringGroups.contMDiff_typeATwoBlockLeviCompact_subtypes
  - Langlands.RealCoveringGroups.typeATwoBlockLeviBorelChartedSpace
  - Langlands.RealCoveringGroups.lieGroup_typeATwoBlockLeviBorel
  - Langlands.RealCoveringGroups.contMDiff_typeATwoBlockLeviBorel_subtype
  - Langlands.RealCoveringGroups.exists_typeATwoBlockLeviSmoothFactors
verification:
  alignment: pending
---

# Lie group structures on the Borel and compact subgroups of the matrix Levi

**Proposition.** Let the two nonempty blocks have their induced coordinate
orders. On the original Levi, use the Lie structure from the units of its
matrix subalgebra. The block diagonal comparison with the product of the
two general linear groups is smooth in both directions. The two
topological group isomorphisms for the upper triangular and orthogonal
subgroups endow the original subgroups of the Levi with Lie group
structures. Their inclusions into the Levi are smooth, and the orthogonal
subgroup of the Levi has smooth inclusion into the ambient orthogonal
group. The orthogonal subgroup of the Levi is compact. The Levi admits
smooth Borel and orthogonal factors whose pointwise product is the
identity map on the Levi.

**Proof.** The block diagonal comparison and its inverse are continuous
homomorphisms of finite-dimensional real Lie groups, hence smooth.
Pull the product structures back along the inverse homeomorphisms of
the upper triangular and orthogonal subgroups. The transported structures
are Lie group structures because the homeomorphisms preserve
multiplication and inversion. The inclusion homomorphisms are
continuous in the inherited topologies, hence smooth. The product
of the two compact orthogonal groups is compact, so its homeomorphic
image is compact. For a Levi element, take the smooth triangular and
orthogonal factors of each diagonal block. Apply the two subgroup
isomorphisms to the resulting pairs. These maps are smooth, since
the subgroup isomorphisms are smooth and the block factor maps are
smooth. The product of the resulting two Levi elements is the
original element by multiplicativity of the block isomorphism.
$\square$
