---
id: unitary_shimura.split_cartan_parity
title: Parity of the split adjoint action on the derived algebra
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.split_cartan
- harish_chandra.compact_form_restriction
- harish_chandra.derived_killing
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.SplitCartanParity
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.SplitCartan.compact_bracket
  - Langlands.RealCoveringGroups.StandardIntegral.SplitCartan.compact_disjoint
---

# Parity of the split adjoint action on the derived algebra

**Lemma.** Let $`\mathfrak p`$ be the noncompact subspace in the split
Cartan decomposition, $`\mathfrak k`$ the compact subalgebra, and set
$`\mathfrak p_0=\mathfrak p\cap[\mathfrak g,\mathfrak g]`$. Then
$`[\mathfrak p,\mathfrak k]\subseteq\mathfrak p_0`$. If $`\mathfrak g`$
is reductive, then $`\mathfrak p_0\cap\mathfrak k=0`$.

**Proof.** Fix $`X\in\mathfrak p`$ and a linear form annihilating
$`\mathfrak p`$. Its value on $`\mathrm{Ad}(k)X`$ is a regular
function of $`k`$ vanishing on the real compact group. It vanishes
identically by density. Differentiate at the identity to obtain the
inclusion in $`\mathfrak p`$. All brackets belong to the derived ideal.
An element of the indicated intersection is orthogonal to both
$`\mathfrak k`$ and $`\mathfrak p`$ for the Killing form and hence to
the whole algebra. In the derived ideal of a reductive algebra such
an element is zero. $`\square`$
