---
id: unitary_shimura.original_cartan_lattice_center
title: The centre image of the original covering compact Cartan
kind: lemma
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.lattice_radical
- unitary_shimura.covering_cartan_endpoint_generation
- unitary_shimura.original_cartan_rank_one_calculations
- unitary_shimura.normalized_coroot_form
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanLatticeCenter
  declarations:
  - Langlands.RealCoveringGroups.exists_original_compact_cartan_lattice_center
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 3.8 and equation (3.9), p. 708
---

# The centre image of the original covering compact Cartan

**Lemma.** Let $`G`$ be the group of real points of a simple simply connected
split algebraic group. Fix a split Cartan subgroup $`A`$ and a compatible
Cartan involution. Let $`M=\lbrace a\in A:a^2=1\rbrace`$. Let $`\widetilde G\to G`$ be the
connected double cover and $`p:\widetilde M\to M`$ its restriction over $`M`$.
Write $`R^\vee`$ for the coroot lattice and
$`P=\mathrm{Hom}_{\mathbb Z}(R^\vee,\mathbb Z)`$ for the weight lattice.
Normalize the Weyl-invariant form $`(\space,\space)`$ on the rational coroot space so
that the coroot of a long root has squared length $`2`$. Define $`\Gamma`$ by
$`(\Gamma(\lambda),x)=\langle\lambda,x\rangle=\lambda(x)`$ for every rational
weight $`\lambda`$ and rational coroot $`x`$. Then evaluation at $`-1`$ induces an
isomorphism $`R^\vee/2R^\vee\to M`$ under which $`p(Z(\widetilde M))`$ corresponds
to $`(2\Gamma(P)\cap R^\vee)/2R^\vee`$.

**Proof.** The algebraic coroots give a homomorphism from $`R^\vee`$ to the
cocharacter lattice of $`A`$ whose differential is the inclusion of $`R^\vee`$
in the Lie algebra of $`A`$. Evaluation at $`-1`$ maps each coroot to the
projection of its prescribed rank-one lift. These lifts generate
$`\widetilde M`$, so evaluation surjects onto $`M`$. If $`r=\mathrm{rank}R^\vee`$,
the split torus of dimension $`r`$ has $`2^r`$ square-one points. Evaluation
kills $`2R^\vee`$ and $`R^\vee/2R^\vee`$ also has order $`2^r`$. The induced map
is therefore an isomorphism. [[node:unitary_shimura.covering_cartan_endpoint_generation]]

Let $`z`$ be the nonidentity element of $`\ker p`$. For each root $`\alpha`$, let
$`\widetilde m_\alpha`$ be its prescribed lift and put
$`t(\alpha)=(\alpha^\vee,\alpha^\vee)/2`$. The rank-one square and signed
conjugation formulas give

$$
[\widetilde m_\alpha,\widetilde m_\beta]
=z^{t(\alpha)\langle\alpha,\beta^\vee\rangle}
=z^{(\alpha^\vee,\beta^\vee)}.
$$

The last equality is the normalized root-to-coroot identity. The coroots
generate $`R^\vee`$, and the
commutator pairing is bimultiplicative. Hence the commutator of lifts of
$`x(-1)`$ and $`y(-1)`$ is $`z^{(x,y)}`$ for every $`x,y\in R^\vee`$.
[[node:unitary_shimura.original_cartan_rank_one_calculations]]

The class of $`x`$ lies in the projected centre precisely when $`(x,y)`$ is
even for every $`y\in R^\vee`$. By the definition of $`\Gamma`$, this is
equivalent to $`\Gamma^{-1}(x/2)\in P`$. The resulting sublattice
$`2\Gamma(P)\cap R^\vee`$ contains $`2R^\vee`$ by integrality of the normalized
form. Its reduction modulo $`2R^\vee`$ is the required subgroup. $`\square`$
[[node:unitary_shimura.lattice_radical]]
