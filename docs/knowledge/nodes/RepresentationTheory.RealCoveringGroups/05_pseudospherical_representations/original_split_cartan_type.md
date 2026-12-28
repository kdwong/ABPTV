---
id: unitary_shimura.original_split_cartan_type
title: Cartan type for splitting Cartans negated by the involution
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.linear_pseudospherical_criteria
- root_data.lie_equiv_cartan_roots
- unitary_shimura.pseudospherical_weyl_invariance
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSplitCartanType
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSplitCartanClassification
  declarations:
  - Langlands.RealCoveringGroups.exists_hasCartanType_of_original_antiFixedCartan
  - Langlands.RealCoveringGroups.exists_original_common_antiFixed_cartan_type
verification:
  alignment: pending
---

# Cartan type for splitting Cartans negated by the involution

**Proposition.** Let $`G`$ be a smooth geometrically connected affine
real algebraic group whose real Lie algebra has nondegenerate Killing
form. Let $`\theta`$ be induced on real points by an algebraic
involution of $`G`$ defining a compact real form. Suppose that
$`\mathfrak a`$ and $`\mathfrak b`$ are splitting Cartan subalgebras of
the real Lie algebra on which $`d\theta`$ acts by minus the identity.
If a base for $`\mathfrak a`$ has Cartan type $`t`$, then a base for
$`\mathfrak b`$ has Cartan type $`t`$.

**Proof.** The compact real form gives a faithful matrix
representation in which the involution acts by inverse transpose.
The two Cartan subalgebras are abelian by nondegeneracy of the
Killing form. The compact conjugacy theorem gives an element of the
identity component of the fixed subgroup whose adjoint action
carries $`\mathfrak a`$ to $`\mathfrak b`$. The corresponding Lie
equivalence transports the root pairing, the chosen base, and the
Cartan matrix. $`\square`$

**Corollary.** Under the original Section 5 hypotheses, the splitting
Cartans negated by the original involution have a common valid Dynkin
type.

**Proof.** The torus compatible with the given Borel and involution
supplies one such Cartan. Its root system is irreducible because the
original real Lie algebra is simple. The root system has a base and the
classification assigns that base a valid Dynkin type. The proposition
transports the base and its type to every splitting Cartan negated by
the involution. $`\square`$
