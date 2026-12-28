---
id: harish_chandra.submodule_test_form
title: An ordinary eigenform inside every nonzero submodule
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.finite_submodule
- harish_chandra.bounded_submodules
- harish_chandra.iwasawa_grading
- harish_chandra.finite_coinvariants
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.SubmoduleTestForm
  declarations:
  - Langlands.HarishChandra.Jacquet.submodule_test_form
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# An ordinary eigenform inside every nonzero submodule

**Lemma.** Let $`V`$ be an admissible algebraic module for
a reductive pair with integral Iwasawa grading $`H`$. In every
nonzero submodule $`C\subseteq V`$ there is a submodule
$`U\subseteq C`$ on which a nonzero form $`f`$ satisfies
$`f(\mathfrak uU)=0`$ and $`fH=\eta f`$ for some $`\eta\in\mathbb C`$.

**Proof.** Generate $`U`$ by one nonzero element of $`C`$.
This is a Harish-Chandra module. Its first coinvariants
are nonzero, finite dimensional and preserved by $`H`$. Choose
an eigenform on them and extend its pullback linearly to $`V`$.
$`\square`$
