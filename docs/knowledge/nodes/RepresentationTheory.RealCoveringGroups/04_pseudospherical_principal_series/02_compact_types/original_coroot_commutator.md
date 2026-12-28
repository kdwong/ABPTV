---
id: unitary_shimura.original_coroot_commutator
title: The commutator of lifted coroot elements
kind: lemma
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.original_cartan_rank_one_calculations
  - unitary_shimura.original_cartan_lattice_center
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanLatticeCenter
  declarations:
    - Langlands.RealCoveringGroups.exists_original_prescribedRootElements_commutator_of_normalized
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
source:
  spans:
    - artifact: abptv-unitary-shimura-2007
      locator: Lemma 4.8, p. 711
---

# The commutator of lifted coroot elements

**Lemma.** Let $`G`$ be the real points of a simple simply connected split
algebraic group and let $`p:\widetilde G\to G`$ be a connected double cover.
Write $`z`$ for the nonidentity element of its kernel. For a root $`\alpha`$
of a split Cartan, let $`\widetilde m_\alpha`$ be the value at $`\pi`$ of the
prescribed lifted rank-one rotation. Call $`\alpha`$ metaplectic if the
lifted rank-one homomorphism fails to descend to $`\mathrm{SL}_2(\mathbb R)`$.
Then the commutator of $`\widetilde m_\alpha,\widetilde m_\beta`$ is
$`z^{\langle\alpha,\beta^\vee\rangle}`$ if both roots are metaplectic, and
$`1`$ otherwise. Here $`\langle\alpha,\beta^\vee\rangle`$ is the integer
specified by $`\alpha(\beta^\vee(s))=s^{\langle\alpha,\beta^\vee\rangle}`$.

**Proof.** The [[node:unitary_shimura.original_cartan_rank_one_calculations|formula for the prescribed lifts]]
applies to the same lifts and supplies the required identities. To recall
the parity argument, the exponent of the commutator in the
[[node:unitary_shimura.original_cartan_lattice_center|centre-image lemma]]
is $`(\alpha^\vee,\beta^\vee)`$. Let $`t(\alpha)`$ denote the
ratio of the squared length of a long root to that of $`\alpha`$. The
[[node:unitary_shimura.original_cartan_rank_one_calculations|rank-one square relation]]
shows that $`\alpha`$ is metaplectic precisely when $`t(\alpha)`$ is odd.
The normalized form satisfies

$$
(\alpha^\vee,\beta^\vee)
=t(\alpha)\langle\alpha,\beta^\vee\rangle
=t(\beta)\langle\beta,\alpha^\vee\rangle.
$$

If both roots are metaplectic, the exponent has the parity of
$`\langle\alpha,\beta^\vee\rangle`$. Otherwise one of the two factors
$`t(\alpha),t(\beta)`$ is even, so the exponent is even. Since $`z^2=1`$,
the asserted formula follows. $`\square`$
