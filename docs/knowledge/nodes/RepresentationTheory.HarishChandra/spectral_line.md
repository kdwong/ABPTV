---
id: harish_chandra.spectral_line
title: Polynomial functions on a complex spectral line
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.affine_induction
- harish_chandra.regular_values
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.SpectralLine
  declarations:
  - Langlands.HarishChandra.mem_polynomial_line
  - Langlands.HarishChandra.zero_on_infinite_line
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Polynomial functions on a complex spectral line

Let $`R`$ be the complex algebra of functions on $`\mathbb C`$ generated
by all complex linear forms on $`\mathbb C`$.

**Lemma.** A function $`f`$ belongs to $`R`$ if and only if there exists
$`p\in\mathbb C[Z]`$ such that $`f(z)=p(z)`$ for every $`z`$. A function
in $`R`$ which vanishes on an infinite subset vanishes everywhere.

**Proof.** A complex linear form on the line is $`z\mapsto z\ell(1)`$.
Addition and multiplication of polynomials commute with evaluation,
so $`R`$ consists of polynomial functions. Conversely $`R`$ contains
the constants and the identity function. The final assertion follows
from finiteness of the roots of a nonzero polynomial. $`\square`$
