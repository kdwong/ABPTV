---
id: unitary_shimura.type_b_middle_exterior_hodge
title: Type B spherical multiplicities in the joint maximal exterior degrees
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.orthogonal_hodge_operator
- unitary_shimura.type_b_exterior_degrees
- unitary_shimura.type_b_exterior_tensor_multiplicity
- unitary_shimura.spherical_multiplicity_dual_invariants
- unitary_shimura.tensor_product_irreducibility
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBMiddleExteriorHodge
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBMiddleExteriorSpherical
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBSphericalExteriorReduction
  declarations:
  - Langlands.RealCoveringGroups.typeBExteriorHodge
  - Langlands.RealCoveringGroups.typeBExteriorHodge_sq
  - Langlands.RealCoveringGroups.typeBExteriorHodge_commutes
  - Langlands.RealCoveringGroups.typeBMiddleHodgeSubrepresentation
  - Langlands.RealCoveringGroups.typeBMiddleHodgeCoordinateEquiv
  - Langlands.RealCoveringGroups.typeBMiddleHodgeFixedEquiv
  - Langlands.RealCoveringGroups.typeBMiddleHodgeSphericalEquiv
  - Langlands.RealCoveringGroups.typeBMiddleHodgeSpherical_irreducible
  - Langlands.RealCoveringGroups.typeB_sphericalMultiplicity_classEquiv_of_exteriorEmbeddings
verification:
  alignment: pending
---

# Type B spherical multiplicities in the joint maximal exterior degrees

Let $`J`$ be a finite ordered set of cardinality $`n`$, and let
$`J^+=\lbrace*\rbrace\sqcup J`$ with $`*`$ preceding $`J`$. Put
$`r=\lfloor(n+1)/2\rfloor`$ and $`s=\lfloor n/2\rfloor`$. On the
representation $`V=\bigwedge^r\mathbb C^{J^+}\otimes \bigwedge^s\mathbb C^J`$ of the compact split normalizer, let $`H`$ act
by the complex-linear Hodge operator on the even-dimensional
coordinate factor and by the identity on the other factor.

**Proposition.** The map $`H`$ commutes with the compact split normalizer
and satisfies $`H^2=(-1)^r\mathrm{id}_V`$. Consequently its
eigenspaces are subrepresentations of the compact split normalizer.

**Proof.** If $`n`$ is even, then $`r=s`$ and the Hodge operator acts
on the right exterior factor, in middle degree $`s`$. If $`n`$ is odd,
then $`r=s+1`$ and it acts on the left exterior factor, in middle
degree $`r`$. In both cases the middle Hodge operator commutes
with the special orthogonal action and has the asserted square.
These identities persist after tensoring with the identity and
restricting to the normalizer. The eigenspace assertion follows
from commutation. $`\square`$

Write $`N`$ for the compact split normalizer and $`M`$ for the kernel of
its action on the split diagonal directions. Let $`Q_j`$ denote the
signed $`j`$-subset representation of $`N/M`$. Put $`a=r-s`$, and let $`L`$
send a function on $`s`$-element subsets to the corresponding sum of
the diagonal tensors $`e_{\widetilde S_a}\otimes e_S`$, where
$`\widetilde S_0=S`$ and $`\widetilde S_1=\lbrace*\rbrace\cup S`$.

**Proposition.** Let $`\lambda^2=(-1)^r`$ and put $`V_\lambda=\ker(H-\lambda)`$.
Projection to diagonal coordinates identifies $`V_\lambda^M`$ with
$`Q_s`$ if $`n`$ is even and with $`Q_{n-s}`$ if $`n`$ is odd, using
complementation of the coefficient functions in the odd case.
The spherical multiplicity $`\mathrm{Hom}_M(V_\lambda,\mathbb C)`$
is isomorphic to the same irreducible representation.

**Proof.** By the fixed-vector support criterion, $`V^M`$ is the direct
sum $`D\oplus C`$, where $`D`$ is the range of $`L`$ and $`C`$ is spanned by the
tensors with complementary shared subsets. The Hodge basis formula
interchanges these two families up to signs. In even shared dimension
it complements the right subset. In odd shared dimension it
complements the left subset, exchanging the presence and absence of
the additional coordinate. Thus $`H(D)=C`$ and $`H(C)=D`$.

For $`x\in D`$ and $`y\in C`$, the equation $`H(x+y)=\lambda(x+y)`$ implies
$`y=\lambda^{-1}Hx`$ by comparing the complementary coordinates.
Conversely $`H^2=\lambda^2\mathrm{id}`$ gives
$`H(x+\lambda^{-1}Hx)=\lambda(x+\lambda^{-1}Hx)`$. Hence the inverse
of the diagonal projection on the fixed eigenspace is
$`f\mapsto Lf+\lambda^{-1}HLf`$. It intertwines the normalizer action
because $`H`$ commutes with that action. The action on $`D`$ is $`Q_s`$
when $`a=0`$ and the total sign twist of $`Q_s`$ when $`a=1`$.
Complementation identifies the latter twist with $`Q_{n-s}`$.

Restriction to the fixed vectors identifies the spherical multiplicity
with the contragredient of $`V_\lambda^M`$. Signed subset representations
are self-dual by the coordinate bilinear form and are irreducible.
$`\square`$

**Corollary.** Let $`J`$ be nonempty. Suppose that the two irreducible
compact factors of an external tensor product admit embeddings in
exterior degrees $`r,s`$ with $`2r\le n+1`$ and $`2s\le n`$. If the
external tensor product has nonzero spherical multiplicity, that
multiplicity is irreducible. It is $`Q_s`$ when $`r=s`$ and $`Q_{n-s}`$
when $`r=s+1`$. These are the only possible degree relations.

**Proof.** Restrict the factor embeddings along the two projections
of the split normalizer and tensor them. Spherical duality gives a
nonzero $`M`$-fixed vector whose image in the exterior tensor is
nonzero. The fixed-vector degree criterion gives $`r=s`$ or $`r=s+1`$.
If the two degrees are jointly maximal, replace the embedding in
the middle-degree factor by an embedding in a Hodge eigenspace.
The resulting tensor embedding takes values in $`V_\lambda`$.
Otherwise use the full exterior tensor in degrees $`r,s`$.
The spherical multiplicity of the ambient representation is
irreducible and has the specified signed subset isomorphism class.
By the [[node:unitary_shimura.spherical_multiplicity_dual_invariants|injective intertwiner comparison]],
precomposition identifies it with the original nonzero multiplicity.
$`\square`$
