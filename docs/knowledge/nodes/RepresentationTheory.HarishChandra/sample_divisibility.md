---
id: harish_chandra.sample_divisibility
title: Divisibility on the entire induction from the relative equations
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.sample_equations
- harish_chandra.coordinate_kernel
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.SampleDivisibility
  declarations:
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.sample_divisibility
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Divisibility on the entire induction from the relative equations

**Proposition.** Write $`\mathfrak g=\mathfrak b+\mathfrak k`$
with $`\mathfrak b\subseteq\mathfrak p`$. Suppose that the affine
equations of [[node:harish_chandra.sample_equations]] hold on
$`\ker q`$ for all $`Y\in\mathfrak b`$, with constants depending
only on $`Y`$. Assume the forms annihilate the radical components
of $`\mathfrak b`$ on all vectors. Under the quadratic vanishing
condition of §10, $`\phi L_Y V\subseteq T\phi V`$ for all
$`Y\in\mathfrak b`$.

**Proof.** For every $`X\in\mathfrak g`$ its centered operator
equals that of a member of $`\mathfrak b`$. By the relative
equations $`\phi L_X(\ker q)\subseteq T\phi V`$. Quadratic
vanishing and [[node:harish_chandra.coordinate_kernel]] now give
the conclusion for Levi directions. Apply the last assertion
of [[node:harish_chandra.sample_equations]]. $`\square`$
