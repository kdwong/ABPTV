---
id: harish_chandra.detect_submodules
title: Detection of submodules by a single nilradical truncation
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.eigenform_depth
- harish_chandra.finite_power
- harish_chandra.submodule_test_form
- harish_chandra.bounded_polynomial
- harish_chandra.bounded_submodules
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.DetectSubmodules
  declarations:
  - Langlands.HarishChandra.Jacquet.HasBoundedExponents.detect
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Detection of submodules by a single nilradical truncation

**Theorem.** Let $`V`$ be an admissible algebraic module with
uniform ordinary exponent bounds $`[b,c]`$ for the integral
Iwasawa grading $`H`$. Suppose $`\mathfrak u`$ is finite dimensional
and nilpotent. If $`c<b+d`$ then no nonzero submodule of $`V`$
is contained in $`\mathfrak u^d V`$.

**Proof.** Suppose $`C\subseteq\mathfrak u^d V`$ is a nonzero
submodule. Choose $`U\subseteq C`$ and an ordinary eigenform $`f`$
on $`U`$ of exponent $`\eta`$, with $`f(v)\ne0`$. Choose a
Harish-Chandra submodule $`X`$ with $`v\in\mathfrak u^d X`$.
The ordinary annihilator on $`X`$ has roots of real part at
least $`b`$. Apply the uniform depth proposition to $`X`$,
$`U\cap X`$ and $`f`$, using $`\mathrm{Re}\eta\le c<b+d`$.
It gives $`f(v)=0`$, a contradiction. $`\square`$
