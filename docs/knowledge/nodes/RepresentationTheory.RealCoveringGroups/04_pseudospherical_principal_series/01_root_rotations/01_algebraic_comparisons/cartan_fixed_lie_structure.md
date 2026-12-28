---
id: unitary_shimura.cartan_fixed_lie_structure
title: Lie structures on the original compact subgroups
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.central_double_cover_definition
- unitary_shimura.covering_subgroups
- unitary_shimura.cartan_involutions
- unitary_shimura.rank_one_cover_factorization
- unitary_shimura.real_points_smooth_closed_embedding
- affine_group_schemes.closed_normal_subgroups
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Definition 4.1 and the subgroups preceding (4.3), pp. 709-710; the compact rotation in (4.6), p. 711
  - artifact: milne-shimura-varieties-2005
    locator: Definition of a Cartan involution and Example 1.17(c), pp. 274-275
  - artifact: milne-lie-algebraic-groups-2013
    locator: Chapter III, Theorem 2.1, p. 158, the real-point Lie comparison
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedLieStructure
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedCompactness
  declarations:
  - Langlands.RealCoveringGroups.isClosedEmbedding_complexPoints_closedImmersion
  - Langlands.RealCoveringGroups.isCompact_realForm_of_closedImmersion
generality:
  reviewed: true
  prompt: Are compatible structures constructed on the original fixed subgroup and covering preimage in the full reductive scope?
  verdict: The original algebraic equalizer supplies the embedded Lie structure on the fixed subgroup. The proof constructs the corresponding Lie structure on its original covering preimage, proves compactness and smoothness of both inclusions, and verifies the smooth central double covering and local diffeomorphism.
---

# Lie structures on the original compact subgroups

This is Comparison A1.3 in the Section 4 proof.

Let $`\mathbf G`$ be a connected split reductive real algebraic group, let $`G=\mathbf G(\mathbb R)`$ have its usual compatible finite-dimensional Lie structure, and let $`\theta`$ be a Cartan involution of $`G`$. Let

$$
p:\widetilde G\longrightarrow G
$$

be a smooth central double covering homomorphism of finite-dimensional real Lie groups, with kernel $`\lbrace1,\epsilon\rbrace`$ and $`\epsilon\ne1`$. Define the original subgroups

$$
K=G^\theta,\qquad \widetilde K=p^{-1}(K),
$$

with their inherited topologies and group operations.

The Cartan involution is understood in the algebraic reductive sense. Its real algebraic extension $`\boldsymbol\theta`$ is involutive, and

$$
U=\lbrace g\in\mathbf G(\mathbb C):\boldsymbol\theta(g)=\overline g\rbrace
$$

is compact in the topology of evaluation of global regular functions. The group $`U`$ is the group of real points of the compact real form defined by $`\boldsymbol\theta`$. Here $`\overline g`$ is the action of complex conjugation on the complex points of the original real group. See [Milne, §1, equation (9)](https://www.jmilne.org/math/xnotes/svi2005.pdf).

**Theorem.** The groups $`K`$ and $`\widetilde K`$ are compact and admit their canonical embedded Lie subgroup structures without boundary. Their original inclusions are smooth embeddings. The restriction

$$
p_K:\widetilde K\longrightarrow K
$$

is a smooth central double covering homomorphism and a local diffeomorphism.

**Role in the proof.** Once these structures are established,
[[node:unitary_shimura.cartan_fixed_differential|the proved fixed-subgroup differential theorem]]
identifies the image of the differential of $`K\hookrightarrow G`$, and of the composite $`\widetilde K\to K\hookrightarrow G`$, with the fixed subspace of $`d\theta_1`$. The existing normalized-rotation theorem can then be applied on these original groups.

The present existence assertion is distinct from the already proved differential-range assertion, which assumes the compatible subgroup structures. It supplies the smooth compact group on which the representation differentials in the final spectral assertion are taken.

## Proof

**Proof.** Let $`j:\mathbf G(\mathbb R)\to\mathbf G(\mathbb C)`$ be induced by $`\mathbb R\hookrightarrow\mathbb C`$. Since $`\mathbf G`$ is affine, the points over either field are determined by evaluation of regular functions. For $`a\in\mathbb R[\mathbf G]`$, evaluation of $`a`$ after $`j`$ is the original real evaluation followed by inclusion into $`\mathbb C`$. Conversely, a complex point whose evaluations are all real gives an $`\mathbb R`$-algebra homomorphism $`\mathbb R[\mathbf G]\to\mathbb R`$, hence a real point. Thus the image of $`j`$ is the closed subset on which the imaginary parts of all evaluations vanish. The real parts of these evaluations recover the original real topology, so $`j`$ is a closed embedding. On its image conjugation is the identity and $`\boldsymbol\theta`$ commutes with $`j`$. Therefore

$$
j(K)=j(G)\cap U.
$$

The right-hand side is closed in the compact space $`U`$. Hence $`K`$ is compact in its inherited topology.

Form the algebraic equalizer

$$
\mathbf K=\mathrm{Eq}(\boldsymbol\theta,\mathrm{id}_{\mathbf G}).
$$

For every real algebra $`R`$, its points satisfy

$$
\mathbf K(R)=\lbrace g\in\mathbf G(R):\boldsymbol\theta_R(g)=g\rbrace.
$$

The [[node:affine_group_schemes.closed_normal_subgroups|equalizer-subgroup proposition]] gives a closed immersion into $`\mathbf G`$. The ambient reductive group is smooth, so the algebraic smoothness proposition for involutions applies to $`\mathbf K`$. The [[node:unitary_shimura.real_points_smooth_closed_embedding|real-point closed-embedding theorem]] gives the canonical Lie structure on $`\mathbf K(\mathbb R)=K`$ and makes the original inclusion $`K\hookrightarrow G`$ a smooth closed embedding.

Restriction of a covering map to the full inverse image of a subgroup is a covering map for the inherited topologies. In particular, the original restriction $`p_K:\widetilde K\to K`$ is surjective and is a two-sheeted covering. Its kernel is $`\lbrace1,\epsilon\rbrace`$, with the same distinguished elements as the ambient cover, and that kernel is central.

Pull the charts of $`K`$ back through the local inverse branches of $`p_K`$. The resulting transition maps are restrictions of the transitions on $`K`$, so the original $`\widetilde K`$ is a smooth manifold without boundary and $`p_K`$ is a local diffeomorphism. A continuous map into $`\widetilde K`$ is smooth if its composite with $`p_K`$ is smooth, by composition locally with a smooth inverse of $`p_K`$. This criterion applies to multiplication and inversion since $`p_K`$ is a group homomorphism.

The original ambient covering projection $`p`$ is also a local diffeomorphism, by the proved finite-kernel covering theorem. Write $`i:K\hookrightarrow G`$ and $`\widetilde i:\widetilde K\hookrightarrow\widetilde G`$ for the original inclusions. The equation $`p\circ\widetilde i=i\circ p_K`$ and the ambient local inverses imply smoothness of $`\widetilde i`$. By the chain rule, if a tangent vector lies in the kernel of $`d\widetilde i`$, its image under $`dp_K`$ lies in the kernel of $`di`$. Since $`di`$ is injective and $`dp_K`$ is an isomorphism, the vector is zero. Thus $`\widetilde i`$ is a smooth embedding with the inherited topology. The structures are unique because a continuous group isomorphism between finite-dimensional real Lie groups is a Lie group isomorphism.

The [[node:unitary_shimura.covering_subgroups|properness of the original covering projection]] and compactness of $`K`$ imply compactness of $`\widetilde K=p^{-1}(K)`$. This completes the proof. $`\square`$

**Formal proof.** The earlier [construction of the fixed group](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/CartanFixedLieStructure.lean#L210) applies the smooth closed-embedding theorem to the original algebraic equalizer and transports the structure along its real-point inclusion onto $`K`$. It then constructs the Lie structure on $`\widetilde K`$ and proves the two smooth embeddings, compactness, and the smooth central double covering and local diffeomorphism. The identification of the fixed Lie subalgebra used subsequently is the separate differential theorem cited above.

**Proposition.** Let $`i:\mathbf L\hookrightarrow\mathbf G`$ be a
closed immersion of affine real algebraic groups. Give their complex
points the topology of evaluation of global regular functions. Then
$`i`$ induces a closed embedding on complex points. If $`\boldsymbol\theta`$
preserves $`\mathbf L`$ and the real form $`U`$ defined above is compact,
the corresponding real form for the restriction of $`\boldsymbol\theta`$
to $`\mathbf L`$ is compact.

**Proof.** Pullback of regular functions along $`i`$ is surjective.
Evaluation of lifts of the regular functions on $`\mathbf L`$ thus
recovers the topology of $`\mathbf L(\mathbb C)`$. The image consists
precisely of the complex points annihilating the kernel of pullback,
because their evaluation homomorphisms factor through the quotient
coordinate ring. The image is therefore closed. Since $`i`$ is real
and commutes with the given involutions, its injectivity identifies
the restricted real form with $`i^{-1}(U)`$. This inverse image is
compact because $`i`$ is a closed embedding. $`\square`$
