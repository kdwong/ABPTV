---
id: unitary_shimura.product_cartan_roots
title: Roots of a product Cartan
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.ambient_cartan_root_normalization
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ProductCartanRoots
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ProductCartanCoroots
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ProductRootSystemBases
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ProductRootSystemWeyl
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ProductSplitCartan
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ProductRootHomomorphisms
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ProductCartanTransport
  declarations:
  - Langlands.RealCoveringGroups.exists_productCartan_rootEquiv
  - Langlands.RealCoveringGroups.exists_productCartan_root_corootEquivalences
  - Langlands.RealCoveringGroups.exists_product_rootSystem_base
  - Langlands.RealCoveringGroups.exists_product_rootSystem_weylEquiv
  - Langlands.RealCoveringGroups.product_rootSystem_adjacency_and_no_embeddedG2
  - Langlands.RealCoveringGroups.isCartanSubalgebra_and_isTriangularizable_prod
  - Langlands.RealCoveringGroups.isKilling_prod
  - Langlands.RealCoveringGroups.productCartan_rootHom_left
  - Langlands.RealCoveringGroups.productCartan_rootHom_right
  - Langlands.RealCoveringGroups.exists_productCartan_root_corootEquivalences_of_lieEquiv
verification:
  alignment: pending
---

# Roots of a product Cartan

**Proposition.** The nonzero adjoint roots of the product of
two splitting Cartans are the disjoint union of the factor
roots. Each factor root is extended by zero on the other factor.

**Proof.** If a root vector has nonzero first projection, then
the second Cartan annihilates this projection. The root therefore
vanishes on the second Cartan, and the first projection is a
root vector for the restriction of the root to the first Cartan.
The same argument applies to a nonzero second projection.
Conversely, inserting a factor root vector into the product realizes
the extension of the factor root. The images of the two sets of
roots are disjoint because each factor root is nonzero. Evaluation
on the corresponding Cartan summand distinguishes roots within
a factor. $\square$

**Corollary.** Suppose the two Lie algebras and their product have
nondegenerate Killing forms. Under the Cartan and dual Cartan
decompositions, the roots and coroots of the product are the
roots and coroots of the two factors inserted in their respective
summands. The evaluation of an element of the dual Cartan on
an element of the Cartan is the sum of the factor evaluations.

**Proof.** Each factor root is extended by zero on the other Cartan.
Insert a factor $\mathfrak{sl}_2$ triple in the same factor of the
product. Its two root vectors remain in the opposite root spaces
of the extended root. The bracket of the two vectors is therefore
the coroot of that root. The statement about evaluation follows
by the duality of the Cartan decomposition. $\square$

**Corollary.** Suppose a Lie isomorphism carries the product
Cartan onto a specified splitting Cartan. The root and coroot
decompositions and the evaluation identity then hold on the
specified Cartan, with the factor root values obtained by
restricting the inverse Lie isomorphism.

**Proof.** The isomorphism respects the adjoint root spaces. The
transported root takes its value on a Cartan element by evaluating
the original root on its inverse image. Indeed, the two weight
equations agree on a transported nonzero root vector. The same
isomorphism preserves the coroots and the dual pairing, so it
transports the preceding corollary. $\square$

**Proposition.** Let $\alpha$ be a root of the first factor, and
extend $\alpha$ to the product by zero on the second Cartan. A
nonzero rank-one Lie homomorphism for the extended root, whose
upper generator lies in the extended root eigenspace and which
intertwines negative transpose with the product involution, has
image in the first factor. Its first projection is nonzero. If
its diagonal generator lies in the product Cartan, the projected
diagonal generator lies in the first Cartan. Its upper generator
has weight $\alpha$, and it intertwines negative transpose with the
first involution. The corresponding statements hold for the second
factor.

**Proof.** Evaluate the weight equation for the upper generator on
an element of the first Cartan on which $\alpha$ is nonzero. Its
second projection has zero bracket with this element. The nonzero
weight equation forces that projection to vanish. The involution
exchanges the two root generators up to sign, so the second
projection of the lower generator also vanishes. Their bracket is
the diagonal generator. These three elements span $\mathfrak{sl}_2$,
so the entire second projection is zero. The first projection
cannot vanish because the original homomorphism is nonzero.
Projecting the diagonal membership, the weight equation, and the
involution identity gives the remaining assertions. The same
argument with the factors exchanged treats a root of the second
factor. $\square$

**Proposition.** Suppose a reduced crystallographic root system
is identified with two summands by a bijection on the roots and by
linear equivalences of the root and coroot spaces. Assume that
the roots and coroots lie in the corresponding summands. The
union of the two simple bases is a simple base of the product.

**Proof.** For the roots, the two linearly independent families
lie in distinct summands. Their union is linearly independent.
A root from either summand, or its negative, is a sum with
nonnegative integer coefficients of its own simple roots. The
same argument applies to the coroots. $\square$

**Corollary.** If evaluation on the product is the sum of the
factor evaluations, the product Weyl group identifies with the
direct product of the factor Weyl groups. Each root reflection
goes to the corresponding reflection in its factor and to the
identity in the other factor.

**Proof.** Under the root-space equivalence, the reflection
formula exhibits each factor reflection as a block automorphism.
Every product reflection belongs to one of the two block families.
These families generate the product of the factor Weyl groups,
which acts faithfully on the product root space. $\square$

**Corollary.** The pairing and adjacency relations restrict to
the factor relations. Roots in distinct factors are orthogonal.
If neither factor has an embedded $G_2$, neither does the product.

**Proof.** Evaluation gives the block formulas for the pairings.
The two root-space inclusions preserve linear independence, so
the formulas give the adjacency relations. A pair with Cartan
integer $-3$ must lie in one factor and determines an embedded
$G_2$ there. $\square$

**Proposition.** The product of two abelian splitting Cartans
is a splitting Cartan in the product Lie algebra. If the two
finite-dimensional Lie algebras have nondegenerate Killing forms,
their product has nondegenerate Killing form.

**Proof.** The product Cartan is abelian. Testing a normalizing
element on each Cartan summand shows that its two components
normalize the respective Cartans. Thus the product is self-normalizing.
The generalized eigenspaces of the two adjoint endomorphisms
embed in the generalized eigenspaces of the product action and span
the product. Finally, the trace of a block diagonal endomorphism is
the sum of its block traces. Hence the Killing form is the direct
sum of the two nondegenerate forms. $\square$
