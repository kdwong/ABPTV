---
id: unitary_shimura.cartan_root_negation
title: Opposite roots of the represented compact Cartan
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.compact_cartan_root_spaces
  - unitary_shimura.cartan_decomposition
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanRootNegation
  declarations:
    - Langlands.RealCoveringGroups.rootSpace_neg_ne_bot_of_invariant_form
    - Langlands.RealCoveringGroups.exists_nondegenerate_invariantForm_of_fixed_image
    - Langlands.RealCoveringGroups.rootSpace_neg_ne_bot_complexified_comap_of_fixed_image
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Opposite roots of the represented compact Cartan

Let $`\mathfrak u`$ be a finite-dimensional complex Lie algebra and let
$`\mathfrak h\subseteq\mathfrak u`$ be nilpotent. Suppose that every
simultaneous generalized adjoint weight space relative to
$`\mathfrak h`$ is its ordinary weight space. Let $`B`$ be a
nondegenerate invariant bilinear form on $`\mathfrak u`$, where
invariance means

$$
B([X,Y],Z)=-B(Y,[X,Z])
\qquad(X,Y,Z\in\mathfrak u).
$$

**Proposition.** If the generalized adjoint weight space of
$`\alpha:\mathfrak h\to\mathbb C`$ is nonzero, then the space of
$`-\alpha`$ is also nonzero.

**Proof.** Choose a nonzero vector $`x`$ of weight $`\alpha`$.
For a vector $`y`$ of weight $`\beta`$, invariance gives

$$
(\alpha(H)+\beta(H))B(x,y)=0\qquad(H\in\mathfrak h).
$$

Consequently $`B(x,y)=0`$ whenever $`\beta\ne-\alpha`$.
If the opposite weight space were zero, the generalized weight
decomposition would imply $`B(x,y)=0`$ for every
$`y\in\mathfrak u`$. Nondegeneracy would give $`x=0`$, a
contradiction. $`\square`$

**Lemma.** Let $`\mathfrak g`$ be a finite-dimensional real semisimple
Lie algebra with Cartan involution $`\theta`$. Let $`\mathfrak u`$
be a finite-dimensional real Lie algebra and let
$`d:\mathfrak u\to\mathfrak g`$ be an injective homomorphism with
$`\theta(dX)=dX`$ for every $`X\in\mathfrak u`$. Then
$`\mathfrak u_{\mathbb C}`$ admits a nondegenerate invariant
complex bilinear form.

**Proof.** Let $`B_{\mathfrak g}`$ be the ambient Killing form.
Its pullback

$$
B(X,Y)=B_{\mathfrak g}(dX,dY)
$$

is invariant and negative definite, since $`d`$ is injective and
its image is fixed by the Cartan involution. In particular it is
nondegenerate. Its complexification remains nondegenerate: in any
real basis its matrix has a nonzero real determinant, which remains
nonzero over $`\mathbb C`$. This complexified form is exactly the
pullback of the ambient complex Killing form through the actual
complexified map. Invariance follows from bracket preservation and
invariance of the ambient form. $`\square`$

**Corollary.** Under the hypotheses of the lemma, let
$`\mathfrak b\subseteq\mathfrak g`$ be a real Cartan subalgebra and put
$`\mathfrak a=(d^{-1}\mathfrak b)_{\mathbb C}`$.
Every nonzero generalized adjoint weight space relative to
$`\mathfrak a`$ in $`\mathfrak u_{\mathbb C}`$ has a nonzero opposite
weight space.

**Proof.** The inverse image embeds into the nilpotent algebra
$`\mathfrak b`$, so $`\mathfrak a`$ is nilpotent. The
[[node:unitary_shimura.compact_cartan_root_spaces|ordinary root-space theorem]]
identifies its generalized adjoint weight spaces with ordinary weight
spaces. The lemma supplies a nondegenerate invariant form on the same
original complexified algebra. The proposition therefore applies.
$`\square`$
