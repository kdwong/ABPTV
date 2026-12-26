---
id: unitary_shimura.petite_type_sets
title: Petite compact types and their Weyl constituents
kind: definition
status: formalized
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.compact_type_level
- unitary_shimura.pseudospherical_types
- unitary_shimura.linear_pseudospherical_criteria
- unitary_shimura.compact_multiplicity_weyl_action
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Definition 10.7 and equation (10.8), p. 728, and the reduction in Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteTypeSets
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ComponentCharacterPetiteTypes
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ComponentCharacterPetiteClassification
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPseudosphericalPetiteClassification
  declarations:
  - Langlands.RealCoveringGroups.petiteCompactTypes
  - Langlands.RealCoveringGroups.compactTypeMk_mem_petiteCompactTypes_iff
  - Langlands.RealCoveringGroups.WeylType
  - Langlands.RealCoveringGroups.weylTypeMk
  - Langlands.RealCoveringGroups.petiteWeylConstituents
  - Langlands.RealCoveringGroups.weylTypeMk_mem_petiteWeylConstituents_iff
  - Langlands.RealCoveringGroups.coveredPetiteCompactTypes
  - Langlands.RealCoveringGroups.coveredPetiteWeylConstituents
  - Langlands.RealCoveringGroups.compactMultiplicityRepresentationEquivCharacterTwist
  - Langlands.RealCoveringGroups.petiteWeylConstituents_eq_characterTwist
  - Langlands.RealCoveringGroups.petiteWeylConstituents_eq_spherical_of_openKernel
  - Langlands.RealCoveringGroups.exists_sphericalPetiteCompact_equiv_of_openKernel
  - Langlands.RealCoveringGroups.PetiteWeylClassification
  - Langlands.RealCoveringGroups.petiteWeylClassification_of_openKernel
  - Langlands.RealCoveringGroups.original_pseudospherical_petiteClassification_of_spherical
  - Langlands.RealCoveringGroups.petiteWeylConstituents_eq_spherical_of_componentCharacter
---

# Petite compact types and their Weyl constituents

Use the subgroups, inducing representation $`\delta`$, and compact
extension $`\mu_0`$ of the [[node:unitary_shimura.compact_multiplicity_weyl_action|multiplicity-space construction]].
Let $`\widehat W`$ be the set of isomorphism classes of irreducible complex
representations of $`W`$. A compact type is petite if its level with
respect to the normalized compact root vectors is at most two.

**Definition.** Let $`\Sigma_K`$ be the set of petite compact types
$`[\mu]`$ such that $`\mu|_M`$ contains $`\delta`$. Define

$$
\Sigma_W=\bigl\lbrace[\sigma]\in\widehat W\mid
\sigma\hookrightarrow V_\mu[\delta]\text{ as a }W\text{-representation for some }
[\mu]\in\Sigma_K\bigr\rbrace.
$$

**Proposition.** Both containment conditions are independent of the
representatives of the isomorphism classes.

**Proof.** An isomorphism of compact representations transports the
inclusion of $`\delta`$ by postcomposition and induces a Weyl isomorphism
on the multiplicity spaces by precomposition with its inverse. An
isomorphism of irreducible Weyl representations transports an inclusion
into the multiplicity space by precomposition with its inverse. $`\square`$

In the covering case, the Cartan and compact subgroup are the inverse
images of $`B\cap\theta(B)`$ and $`G^\theta`$, respectively. The compact
root vectors are the tangent generators of the prescribed normalized
rotations. In the linear case the same definitions apply directly to
$`B\cap\theta(B)`$ and $`G^\theta`$.

**Proposition.** Suppose that a complex character $`\chi`$ of $`K`$ has open kernel. Twisting the inducing representation and its compact extension by $`\chi`$ preserves $`\Sigma_W`$. In particular, if the extension is a character trivial on $`K\cap G^\circ`$ for a locally connected ambient group $`G`$, then $`\Sigma_W(G,\delta)=\Sigma_W(G,1)`$.

**Proof.** For $`M`$-equivariant maps, twisting the source and target by the same character identifies the two spaces by the identity on the underlying linear maps. This identification intertwines the Weyl action because the factors $`\chi(n)`$ and $`\chi(n^{-1})`$ in (10.6) cancel. The twist is locally constant near the identity, so the differential and the spectral level are unchanged. The invariant subspaces of a representation are unchanged by scalar twists. Twisting back by $`\chi^{-1}`$ proves equality. In the last assertion the character kernel contains the open subgroup $`K\cap G^\circ`$. $`\square`$

**Corollary.** Suppose $`\chi`$ has open kernel, $`\delta=\chi|_M`$, and
$`\mu`$ is an irreducible petite compact representation containing
$`\delta`$. Then $`\chi^{-1}\otimes\mu`$ is an irreducible petite compact
representation containing the trivial $`M`$-character. Its spherical
multiplicity is Weyl-isomorphic to $`V_\mu[\delta]`$ for the extension
$`\mu_0=\chi`$.

**Proof.** Twisting the embedding of $`\delta`$ gives an embedding of
the trivial character. The proposition preserves smoothness, level,
irreducibility, and the Weyl action on the multiplicity. $`\square`$


**Corollary.** Suppose both spherical petite assertions hold under a
specified identification of the compact normalizer quotient with the
root Weyl group. Then both assertions hold under the same identification
for the restriction to $`M`$ of any compact character with open kernel.

**Proof.** Equality of the constituent sets after twisting gives the
first assertion. For the second, the equivalence of the whole
multiplicity representations preserves irreducibility and the absence
of the sign representation on each specified rank-two subgroup.
$`\square`$

**Corollary.** Suppose the original split linear group and its
normalized algebraic root family satisfy the hypotheses of
[[node:unitary_shimura.linear_pseudospherical_criteria|linear pseudospherical criterion]].
Let $`m_\alpha\in M`$ be the value of the prescribed
coroot at $`-1`$. If both spherical assertions hold for an identification
of the compact normalizer quotient with the Weyl group and for every
simple base, they hold for every simple base under the same
identification for each character $`\delta`$ satisfying
$`\delta(m_\alpha)\ne-1`$ for every root $`\alpha`$.

**Proof.** By that criterion, $`\delta`$ is the restriction of a character
of $`G/G^\circ`$. Its restriction to $`K`$ is a compact extension with
kernel containing $`K\cap G^\circ`$. This subgroup is open because $`G`$
is locally connected. Apply the preceding corollary to the compact
extension. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/10_weyl_actions/petite_type_sets.md) includes supplementary proofs for this entry.
