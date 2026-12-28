---
id: harish_chandra.bounded_submodules
title: Inheritance of ordinary bounds and the existence of an eigenform
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.bounded_exponents
- harish_chandra.common_eigenform
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.BoundedSubmodules
  declarations:
  - Langlands.HarishChandra.Jacquet.HasBoundedExponents.submodule
  - Langlands.HarishChandra.Jacquet.exists_ordinary_eigenform
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Inheritance of ordinary bounds and the existence of an eigenform

**Lemma.** Uniform ordinary exponent bounds pass to submodules.
If $`D`$ is a proper invariant subspace of finite codimension for
an operator $`A`$, then $`V/D`$ has a nonzero eigenform.

**Proof.** Transport each submodule by the injection and extend
its test form using a linear left inverse of that injection.
The eigenvalue is unchanged. For the second assertion the
annihilator of $`D`$ is a nonzero finite-dimensional space
preserved by the transpose of $`A`$. Take an eigenvector there.
$`\square`$
