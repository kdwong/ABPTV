---
id: unitary_shimura.normalized_family_on_split_cartan
title: The normalized root family on the original split Cartan
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.algebraic_cartan_lie_comparison
- unitary_shimura.algebraic_coroot_differential
- unitary_shimura.algebraic_root_homomorphisms
- unitary_shimura.cartan_fixed_lie_structure
- unitary_shimura.compact_cover_connectedness
- unitary_shimura.covering_cartan_endpoint_generation
- unitary_shimura.normalized_algebraic_root_family
- unitary_shimura.root_endpoint_and_weyl_comparisons
- unitary_shimura.semisimple_root_normalization
- tori.cocharacter_differential
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedFamilyOnSplitCartan
  declarations:
  - Langlands.RealCoveringGroups.exists_normalized_family_on_splitCartan
verification:
  alignment: pending
---

# The normalized root family on the original split Cartan

If the real Lie algebra is simple, the normalized family also computes
the full-rotation lifts in every connected double cover of $`G(\mathbb R)`$.
The lift starting at the identity is nonclosed precisely at the long
roots, with all roots included in type $`G_2`$. The same family identifies
the split torus differential with the Cartan and gives the positive and
negative root-space conditions for the differentials of its rank-one
homomorphisms. The latter conditions follow from the normalization of
the upper root vector and the Cartan involution, which negates the split
Cartan and exchanges the two root spaces.
For a prescribed connected double cover the same family supplies the
lifted half-turns in the finite compact Cartan inverse image. These
half-turns generate that inverse image. Conjugation by a lifted quarter
turn reflects the root index, with a possible reversal of the rotation
parameter. The reflection identity holds for the lifted curves by
uniqueness of lifting from the identity.

**Proposition.** Let $`G`$ be a smooth, geometrically connected affine
algebraic group over $`\mathbb R`$ with semisimple real Lie algebra
$`\mathfrak g`$. Let $`T\leq G`$ be a split torus whose complexification
is maximal. Let $`\vartheta`$ be an algebraic involution of $`G`$ such that
$`\lbrace x\in G(\mathbb C)\mid\vartheta(x)=\overline{x}\rbrace`$ is compact, where
the bar denotes complex conjugation. Write $`\theta`$ for the action of
$`\vartheta`$ on $`G(\mathbb R)`$. Suppose that $`B\leq G(\mathbb R)`$ satisfies
$`B\cap\theta(B)=T(\mathbb R)`$. Put $`K=G(\mathbb R)^\theta`$, and let
$`p\colon\widetilde G\to G(\mathbb R)`$ be a central double cover with
connected total group. Write $`\widetilde K=p^{-1}(K)`$ and
$`\widetilde M=p^{-1}(T(\mathbb R)\cap K)`$.

Then $`T(\mathbb R)`$ and $`\widetilde K`$ admit Lie group structures for
their inherited topologies. In these structures the differential of the
Cartan inclusion identifies $`\mathrm{Lie}(T(\mathbb R))`$ with a
split Cartan subalgebra $`\mathfrak a\leq\mathfrak g`$, and
$`p|_{\widetilde K}`$ is smooth. The group $`\widetilde K`$ is compact and
connected. For each root $`\alpha`$ of $`\mathfrak a`$ there are a normalized
rank-one homomorphism $`\phi_\alpha`$, its smooth integration on
$`\mathrm{SL}_2(\mathbb R)`$, a normalized rotation in $`\widetilde K`$
with its endpoint at $`\pi`$ in $`\widetilde M`$, and a cocharacter
$`c_\alpha`$ of $`T`$ with differential $`\phi_\alpha(\mathrm{diag}(1,-1))`$
after inclusion in $`G`$. For every nontrivial algebraic character $`\chi`$
of $`T`$ occurring in the adjoint action of $`T`$ on $`\mathfrak g`$, the
[[node:unitary_shimura.algebraic_coroot_differential|algebraic coroot of $`\chi`$]]
is one of the cocharacters $`c_\alpha`$. The endpoints of the normalized
rotations at $`\pi`$ generate $`\widetilde M`$.

**Proof.** By the
[[node:unitary_shimura.algebraic_cartan_lie_comparison|split Cartan comparison]],
the real inclusion of $`T`$ is an embedded Lie subgroup inclusion with
tangent image $`\mathfrak a`$. Its character differentials identify the
nontrivial algebraic adjoint weights with the roots of $`\mathfrak a`$.
The differential of $`\theta`$ acts by $`-1`$ on $`\mathfrak a`$, and its twisted
Killing form is positive definite on the derived Lie algebra. Since
$`\mathfrak g`$ is semisimple, its derived Lie algebra is $`\mathfrak g`$ itself.
Thus the differential of $`\theta`$ is a Cartan involution of $`\mathfrak g`$.

The [[node:unitary_shimura.cartan_fixed_lie_structure|fixed subgroup comparison]]
makes $`K`$ a compact embedded Lie subgroup of $`G(\mathbb R)`$. Pulling its
atlas back through the restricted covering map makes $`\widetilde K`$ a
compact Lie group with smooth projection. The
[[node:unitary_shimura.compact_cover_connectedness|polar retraction]]
gives connectedness of $`\widetilde K`$. The
[[node:unitary_shimura.normalized_algebraic_root_family|normalized family construction]]
now gives the rank-one homomorphisms, integrations, rotations and
cocharacters $`c_\alpha`$.

Let $`d`$ be the algebraic coroot of a nontrivial algebraic adjoint weight
$`\chi`$, and let $`\alpha`$ be the Lie root corresponding to $`\chi`$. The
[[node:unitary_shimura.algebraic_root_homomorphisms|algebraic rank-one comparison]]
gives a nonzero homomorphism $`\mathfrak{sl}_2(\mathbb R)\to\mathfrak g`$
which sends the upper root line into the $`\alpha`$-weight space,
intertwines negative transpose with $`d\theta`$, and sends the diagonal
generator to the differential of $`d`$ after inclusion in $`G`$. The
[[node:unitary_shimura.semisimple_root_normalization|Lie coroot identity]]
identifies this diagonal image with the Lie coroot of $`\alpha`$.
The cocharacters $`d`$ and $`c_\alpha`$ therefore have equal differentials
after composition with the inclusion in $`G`$. A
[[node:tori.cocharacter_differential|cocharacter is determined by its differential]],
so the composites agree. The inclusion $`T\hookrightarrow G`$ is a
monomorphism, which gives $`d=c_\alpha`$.

For each Lie root choose its corresponding algebraic adjoint weight.
The chain rule identifies the differential of $`c_\alpha`$ in the torus
with the Lie coroot, since the differential of the torus inclusion is
injective. The [[node:unitary_shimura.covering_cartan_endpoint_generation|endpoint generation theorem]]
for the connected compact cover now gives generation of $`\widetilde M`$.
$`\square`$
