---
id: unitary_shimura.pseudospherical_central_character_transfer
title: Central-character transfer for pseudospherical representations
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.normalized_principal_series
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalCentralCharacterTransfer
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.DistinguishedGlobalCentralCharacter
  declarations:
  - Langlands.RealCoveringGroups.pseudospherical_central_character_bijections_of_inducing_bijection
  - Langlands.RealCoveringGroups.normalized_distinguished_globalCentralCharacter
  - Langlands.RealCoveringGroups.pseudospherical_centralCharacter_class_bijections
verification:
  alignment: pending
---

# Central-character transfer for pseudospherical representations

**Proposition.** Let $`D`$ and $`P`$ be the sets of isomorphism classes of genuine
pseudospherical representations of $`\widetilde M`$ and $`\widetilde K`$,
respectively. For a fixed infinitesimal character $`\xi`$, let $`J_\xi`$ be the
set of isomorphism classes of irreducible genuine pseudospherical
representations with infinitesimal character $`\xi`$. Suppose that compact
extension and the distinguished constituent give bijections $`e_K:D\to P`$
and $`e_J:D\to J_\xi`$. Suppose that the central-character map $`c_M`$ of
[[node:unitary_shimura.original_pseudospherical_central_character_bijection|corrected Lemma 5.1(1)]]
is a bijection from $`D`$ to the genuine characters of $`Z(\widetilde G)`$.
Then the central-character maps on $`P`$ and $`J_\xi`$ are the bijections

$$
c_K=c_M\circ e_K^{-1},\qquad c_J=c_M\circ e_J^{-1}.
$$

**Proof.** For $`z\in Z(\widetilde G)\subseteq\widetilde M`$, the compact
extension restricts to the inducing representation, so the two actions
of $`z`$ agree. On the normalized induction, right translation by $`z`$ is
given by $`f(gz)=f(zg)=\widetilde\delta(z)f(g)`$. Consequently the action of
$`z`$ on the distinguished constituent has the inducing scalar as well.
Thus $`c_K\circ e_K=c_M`$ and $`c_J\circ e_J=c_M`$. The stated formulas follow
by composing with the inverse bijections. $`\square`$

The scalar formulas hold for every representative of a class. For a
compact representative apply the inducing scalar formula to its actual
restriction. For a Harish-Chandra representative choose the distinguished
constituent in the same class. A joint intertwining isomorphism carries
the scalar action on that constituent to the given representative.
