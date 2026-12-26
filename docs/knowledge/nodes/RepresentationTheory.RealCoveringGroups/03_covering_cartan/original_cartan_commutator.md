---
id: unitary_shimura.original_cartan_commutator
title: "The real Hilbert symbol on the split Cartan"
kind: lemma
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.central_cover_pairing
  - unitary_shimura.root_endpoint_and_weyl_comparisons
  - unitary_shimura.original_cartan_rank_one_calculations
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanCommutator
  declarations:
    - Langlands.RealCoveringGroups.exists_original_cartan_commutator_eq_realHilbertSymbol
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
source:
  spans:
    - artifact: abptv-unitary-shimura-2007
      locator: Lemma 3.10 and equation (3.11), pp. 708–709
tags:
  - unitary-shimura
  - abptv
---

# The real Hilbert symbol on the split Cartan

**Lemma (ABPTV 3.10).** Let $`G`$ be the group of real points of a split,
simple, simply connected algebraic group. Let $`B`$ be a real Borel subgroup,
let $`\theta`$ be a Cartan involution of $`G`$, and let $`A=B\cap\theta(B)`$ be
the split Cartan subgroup of real points. Let $`p:\widetilde G\to G`$ be its nontrivial
double cover, and let $`z`$ be the nonidentity element of $`\ker p`$. For a root
$`\alpha`$ of $`A`$, write $`\alpha^\vee`$ for its coroot and $`t(\alpha)`$ for the
ratio of the squared length of a long root to the squared length of $`\alpha`$.
The real Hilbert symbol $`(s,x)_{\mathbb R}`$ is $`-1`$ if $`s,x<0`$ and $`1`$
otherwise. Identify $`-1`$ with $`z`$ in the covering kernel. For every $`a\in A`$
and $`x\in\mathbb R^\times`$, the commutator of any lifts of $`a`$ and
$`\alpha^\vee(x)`$ equals $`(\alpha(a),x)_{\mathbb R}^{t(\alpha)}`$.

**Proof.** The commutator pairing on $`A`$ takes values in $`\ker p`$, so its
bimultiplicativity implies that squares in either argument pair trivially.
Write $`a=m b^2`$ with $`m^2=1`$ and $`b\in A`$. This factorization follows from
the product decomposition of a real split torus into copies of
$`\mathbb R^\times`$. Then $`\alpha(a)`$ and $`\alpha(m)`$ have the same sign.
Every positive real unit is a square, and every negative real unit is
minus a square. It therefore suffices to compute the commutator for $`m`$
and $`\alpha^\vee(-1)`$.

Let $`u`$ be a lift of $`m`$ and let $`v`$ be the value at $`\pi`$ of the lifted
one-parameter root rotation defined in
[[node:unitary_shimura.root_endpoint_and_weyl_comparisons]]. The projection of
$`v`$ is $`\alpha^\vee(-1)`$. The adjoint action of $`m`$ on the root space of
$`\alpha`$ has eigenvalue $`\alpha(m)\in\lbrace1,-1\rbrace`$. The signed conjugation
formula for normalized root rotations therefore gives $`uvu^{-1}=v`$ when
$`\alpha(m)=1`$ and $`uvu^{-1}=v^{-1}`$ when $`\alpha(m)=-1`$. In the second case
the commutator is $`v^{-2}=v^2`$, since $`v^2`$ lies in the kernel of order two.
The rank-one square formula gives $`v^2=z`$ if $`\alpha`$ is metaplectic, meaning
that the lifted rank-one homomorphism sends the nonidentity element of the
rank-one covering kernel to $`z`$, and $`v^2=1`$ otherwise. The
[[node:unitary_shimura.original_cartan_rank_one_calculations|root-length criterion]]
says that $`\alpha`$ is metaplectic precisely when $`t(\alpha)`$ is odd. Thus
$`v^2=z^{t(\alpha)}`$, which proves the formula. $`\square`$
