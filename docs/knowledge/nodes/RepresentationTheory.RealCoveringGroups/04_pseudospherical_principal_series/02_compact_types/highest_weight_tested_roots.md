---
id: unitary_shimura.highest_weight_tested_roots
title: The componentwise imaginary-root set in the level criterion
kind: definition
status: formalized
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - root_data.irreducible_root_system_classification
  - root_data.lie_root_system
  - unitary_shimura.fundamental_cartan_normalizer
generality:
  reviewed: true
  prompt: Does the test set retain both signs, the exceptional component types and length comparisons within the original component?
  verdict: Imaginarity is vanishing on the anti-fixed Cartan, and compactness and noncompactness are the two involution signs on the original root space. The exceptional rule applies to B_n with n at least two and odd, and to G2. Otherwise the predicates are noncompact and long, or compact and strictly short. No positivity is imposed. The auxiliary ambient base is independent of the compact positive base and does not affect either set.
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.HighestWeightTestedRoots
  declarations:
    - Langlands.RealCoveringGroups.IsImaginaryRoot
    - Langlands.RealCoveringGroups.IsCompactImaginaryRoot
    - Langlands.RealCoveringGroups.IsNoncompactImaginaryRoot
    - Langlands.RealCoveringGroups.levelRootSet
    - Langlands.RealCoveringGroups.levelCorootSet
    - Langlands.RealCoveringGroups.levelRootSet_eq_of_base
    - Langlands.RealCoveringGroups.levelCorootSet_eq_of_base
    - Langlands.RealCoveringGroups.finite_levelRootSet
    - Langlands.RealCoveringGroups.finite_levelCorootSet
    - Langlands.RealCoveringGroups.isImaginaryRoot_of_rootSpace_scalar
    - Langlands.RealCoveringGroups.isCompactImaginaryRoot_iff_rootSpace_sign
    - Langlands.RealCoveringGroups.isNoncompactImaginaryRoot_iff_rootSpace_sign
    - Langlands.RealCoveringGroups.image_levelCorootSet_eq_of_normalizes
verification:
  definition: accepted
  alignment: aligned
---

# The componentwise imaginary-root set in the level criterion

Let $`\mathfrak g`$ be a complex semisimple Lie algebra belonging to
one irreducible component, let $`\mathfrak b`$ be a Cartan subalgebra,
and let $`\Theta`$ be an involutive Lie automorphism preserving
$`\mathfrak b`$. In the real-group application $`\Theta`$ is the
complexification of the original Cartan involution. Write $`\Phi`$
for the original roots of $`(\mathfrak g,\mathfrak b)`$.

**Definition.** A root $`\beta\in\Phi`$ is imaginary if
$`\beta(H)=0`$ for every $`H\in\mathfrak b`$ with
$`\Theta H=-H`$. An imaginary root is compact if $`\Theta`$ acts
as the identity on its original root space, and noncompact if $`\Theta`$
acts as minus the identity on that root space.

Choose a base $`\Delta`$ of this ambient component root system solely
to read its Cartan type. This base is separate from the compact positive
roots used to specify a highest weight. Let $`\ell(\beta)`$ be the
canonical squared root length in this component. A root is long if
$`\ell(\gamma)\leq\ell(\beta)`$ for every $`\gamma\in\Phi`$,
and strictly short if $`\ell(\beta)<\ell(\gamma)`$ for some
$`\gamma\in\Phi`$.

**Definition.** The component test set $`\mathcal C_\Delta`$ is the
set of all noncompact imaginary roots when the component has valid Cartan
type $`B_n`$ with $`n\geq2`$ odd, or type $`G_2`$. In every other component,
$`\mathcal C_\Delta`$ consists of the noncompact long imaginary roots
and the compact strictly short imaginary roots. Its coroot set is
$`\lbrace\beta^\vee:\beta\in\mathcal C_\Delta\rbrace`$, with the original
canonical Lie coroots. These definitions impose no positivity restriction
on the tested roots.

**Proposition.** These two finite sets are independent of the auxiliary
ambient base $`\Delta`$.

**Proof.** The Cartan type is independent of the base. All other predicates
in the definition refer to the original root, root space, involution, and
canonical length. Finiteness follows from finiteness of the root system.
$`\square`$

For a reductive group the test set is the union of these component sets;
lengths are compared only within their own component.

**Proposition.** Every Cartan-normalizing Lie automorphism commuting with
$`\Theta`$ preserves the component test coroot set.

**Proof.** A scalar action $`\Theta E=\varepsilon E`$, with
$`\varepsilon\ne0`$, on a nonzero root vector forces
$`\beta(H)=0`$ for every anti-fixed Cartan vector $`H`$: applying
$`\Theta`$ to $`[H,E]=\beta(H)E`$ gives
$`-\varepsilon\beta(H)E=\varepsilon\beta(H)E`$.
Thus either root-space sign implies imaginarity. The original normalizer
root equivalence preserves both signs and the canonical root lengths, and
transports the original canonical coroots. Each predicate in the component
test set is consequently preserved. $`\square`$

**Formal proof status.** The definitions are formalized. Base independence,
finiteness, and invariance under Cartan normalizers commuting with the
involution are proved. The highest-weight characterization itself is
[[node:unitary_shimura.highest_weight_level|Lemma 4.18]].
