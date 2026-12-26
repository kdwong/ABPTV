---
id: unitary_shimura.normalized_root_rotations
title: Normalized compact root rotations and prescribed root elements
kind: definition
status: formalized
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.normalized_root_homomorphisms
- unitary_shimura.covering_subgroups
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Equation (4.3), p. 710; equation (4.6) and its following discussion,
      p. 711
generality:
  reviewed: true
  prompt: Are the root vector and root element obtained from the actual normalized one-parameter subgroup rather than independent operators or kernel lifts?
  verdict: The actual compact tangent vector is its derivative and the root element is its value at pi; the differential matching and subgroup membership are explicit supplied conditions. Existence, uniqueness, and exponentiation comparisons remain separate goals.
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RootRotations
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationProjectionDifferential
  declarations:
  - Langlands.RealCoveringGroups.rootCompactGenerator
  - Langlands.RealCoveringGroups.rootCompactGenerator_eq_mfderiv
  - Langlands.RealCoveringGroups.rootCompactGenerator_reverse
  - Langlands.RealCoveringGroups.rootCompactGenerator_comp_monoidHom
  - Langlands.RealCoveringGroups.rootCompactGenerator_eq_or_neg_of_eq_or_reverse
  - Langlands.RealCoveringGroups.IsNormalizedRootRotation
  - Langlands.RealCoveringGroups.IsNormalizedRootRotation.map_neg
  - Langlands.RealCoveringGroups.IsNormalizedRootRotation.reverse_one_parameter
  - Langlands.RealCoveringGroups.IsNormalizedRootRotation.mfderiv_rootCompactGenerator
  - Langlands.RealCoveringGroups.rootCoverElement
  - Langlands.RealCoveringGroups.rootCoverElement_coe
---

# Normalized compact root rotations and prescribed root elements

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Equation (4.3), p. 710; equation (4.6) and its following discussion, p. 711. The compact one-parameter subgroup and its value at pi express the paper's prescribed exponential element. The present definition is on a supplied normalized curve; it does not prove existence or endpoint membership.

Let $`p:\widetilde G\to G`$ be the given central double cover. Fix actual
subgroups $`K,M\subseteq G`$, put $`\widetilde K=p^{-1}(K)`$ and
$`\widetilde M=p^{-1}(M)`$, and give the same carriers their specified
compatible Lie-group structures. Let
$`i:\widetilde K\to G`$ be the actual projection composed with inclusion.
Fix a normalized rank-one Lie homomorphism $`\varphi`$ and put
$`Z=\varphi(J)`$ as in
[[node:unitary_shimura.normalized_root_homomorphisms|rank-one normalization]].

**Definition.** A **normalized compact root rotation** for these choices
is a smooth curve $`\gamma:\mathbb R\to\widetilde K`$ satisfying

$$
\gamma(0)=1,\qquad
\gamma(s+t)=\gamma(s)\gamma(t)\quad(s,t\in\mathbb R),\qquad
d(i\circ\gamma)_0(1)=Z.
$$

Its compact tangent generator and prescribed root element are

$$
\widetilde Z=d\gamma_0(1),\qquad
\widetilde m=\gamma(\pi).
$$

For the latter to be regarded as an element of $`\widetilde M`$, require its
actual membership in that inverse-image subgroup. In particular, the
other element of the same covering fiber is not an interchangeable choice.

**Proposition.** If $`i`$ is smooth, then $`di_1(\widetilde Z)=Z`$.
The reversed curve $`\gamma^-(t)=\gamma(-t)`$ is a smooth one-parameter
subgroup with tangent generator $`-\widetilde Z`$ and value
$`\gamma^-(\pi)=\widetilde m^{-1}`$.

**Proof.** The first identity is the actual manifold chain rule at zero.
Differentiating composition with negation gives the negative tangent
vector. The one-parameter subgroup identity gives
$`\gamma(t)\gamma(-t)=\gamma(0)=1`$, proving the endpoint formula.
$`\square`$

This is the usual one-parameter-subgroup description of the group
exponential at $`\pi Z`$, stated on supplied normalized curves. It does not
construct such curves, prove their uniqueness, or assert their comparison
with the integrated rank-one homomorphisms. Those are retained as separate
structure-theorem goals.

**Proposition.** Every prescribed normalized compact root rotation
restricts to the compact identity component, with the same normalization
relative to the original ambient group.

**Proof.** The rotation is continuous and its image contains the
identity. Since the parameter space is connected, the image lies
in the identity component. This component is open in the compact
Lie group. The restricted atlas makes the same curve smooth as a
map into the component. Its one-parameter law and projected
ambient derivative remain the original ones. $`\square`$

**Lemma.** Let $`c`$ be a smooth homomorphism between Lie groups and
let $`\gamma`$ be a smooth curve through the identity at $`0`$.
The tangent at $`0`$ to $`c\circ\gamma`$ is the image under $`dc`$ of
the tangent at $`0`$ to $`\gamma`$. If two based curves agree up to
reversal of parameter, their tangent generators agree up to sign.

**Proof.** The first assertion is the chain rule at $`0`$. The
differential of $`t\mapsto -t`$ is multiplication by $`-1`$, which
gives the second assertion. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/04_pseudospherical_principal_series/01_root_rotations/05_compact_rotations/normalized_root_rotations.md) includes supplementary proofs for this entry.
