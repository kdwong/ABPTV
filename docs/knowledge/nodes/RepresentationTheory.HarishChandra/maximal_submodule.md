---
id: harish_chandra.maximal_submodule
title: Existence of simple quotients for finitely generated pair modules
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.serre
- harish_chandra.joint_chains
- harish_chandra.pair_category
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.MaximalSubmodule
  declarations:
  - Langlands.HarishChandra.joint_coatom
  - Langlands.HarishChandra.irreducible_of_coatom
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Existence of simple quotients for finitely generated pair modules

**Lemma.** Let $`\mathfrak g`$ be finite dimensional. Every nonzero
$`(\mathfrak g,K)`$-module finitely generated over $`U(\mathfrak g)`$
has a maximal proper submodule. More generally the image of any
surjective morphism of representations with maximal proper kernel
is irreducible.

**Proof.** A simultaneous submodule is a $`U(\mathfrak g)`$-submodule.
By the [[node:harish_chandra.serre|Noetherian theorem for the
enveloping algebra]], strictly increasing chains of simultaneous
submodules terminate. The set of proper submodules is nonempty,
so has a maximal element. For the second assertion the inverse
image of any submodule of the target contains the kernel. If the
inverse image equals the kernel, the submodule is zero by surjectivity.
Otherwise the inverse image is the whole source and the submodule
equals the whole target. The target is nonzero as the kernel is
proper. $`\square`$
