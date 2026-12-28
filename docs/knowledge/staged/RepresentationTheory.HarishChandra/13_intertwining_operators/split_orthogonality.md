---
id: unitary_shimura.split_orthogonality
title: Separation of commuting split elements by fundamental weights
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.restricted_iwasawa
- unitary_shimura.radical_killing
- harish_chandra.derived_killing
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.SplitOrthogonality
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.RestrictedIwasawa.radical_orthogonal
  - Langlands.RealCoveringGroups.StandardIntegral.RestrictedIwasawa.separates
---

# Separation of commuting split elements by fundamental weights

**Lemma.** A vector commuting with every split element is
orthogonal to the positive restricted nilradical for the Killing
form.

**Proof.** Choose an interior split element $`H`$. Every
homogeneous generator $`U`$ of the radical satisfies $`[H,U]=cU`$
with $`c>0`$. If $`[W,H]=0`$ then
$`c\kappa(W,U)=\kappa([W,H],U)=0`$. Extend by linearity. $`\square`$

**Proposition.** Suppose that $`W`$ lies in the derived algebra
and in the noncompact summand of the Cartan decomposition. If
$`W`$ commutes with all split elements and is orthogonal to all
fundamental weight directions, then $`W=0`$.

**Proof.** The split coefficients of $`W`$ in the Iwasawa
decomposition are its pairings with the fundamental weight
directions. Thus $`W`$ is a sum of a compact vector and a vector
in the positive restricted nilradical. Each split element is
orthogonal to both summands, by the Cartan decomposition and
the lemma. The vector $`W`$ itself is orthogonal to the compact
Lie algebra and the nilradical. A second application of the
Iwasawa decomposition gives $`\kappa(W,\mathfrak g)=0`$.
Nondegeneracy on the derived algebra gives $`W=0`$. $`\square`$
