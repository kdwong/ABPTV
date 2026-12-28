---
id: harish_chandra.dual_separation
title: Separation by the finite contragredient
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.tensor_dual
- harish_chandra.pair_category
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualSeparation
  declarations:
  - Langlands.HarishChandra.equivariant_retraction
  - Langlands.HarishChandra.exists_dual_annihilator
  - Langlands.HarishChandra.dual_annihilator_stable
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Separation by the finite contragredient

**Lemma.** For a semisimple representation of $`K`$, every invariant
subspace admits a $`K`$-equivariant retraction.

**Proof.** Apply the extension property of semisimple modules over the
group algebra to the identity on the submodule. $`\square`$

**Theorem.** Let $`V`$ be an algebraic module for a Harish-Chandra pair
$`(\mathfrak g,K)`$, and let $`S`$ be a submodule. Write $`V^\vee`$ for
the $`K`$-finite contragredient. The annihilator of $`S`$ in $`V^\vee`$
is a submodule. For each $`x\notin S`$ there exists $`\ell\in V^\vee`$
vanishing on $`S`$ with $`\ell(x)\ne0`$.

**Proof.** Invariance follows from the formulas
$`(k\ell)(v)=\ell(k^{-1}v)`$ and $`(X\ell)(v)=-\ell(Xv)`$.
By semisimplicity over $`K`$, choose an equivariant projection $`p`$
onto $`S`$. Then $`y=x-px\ne0`$. Choose a finite-dimensional
$`K`$-submodule $`U`$ containing $`y`$, an equivariant projection $`q`$
onto $`U`$, and a linear functional $`l`$ on $`U`$ with $`l(y)\ne0`$.
The functional $`lq(1-p)`$ has the required properties. Its translates
belong to the image of $`U^*`$ under the transpose of $`q(1-p)`$.
$`\square`$
