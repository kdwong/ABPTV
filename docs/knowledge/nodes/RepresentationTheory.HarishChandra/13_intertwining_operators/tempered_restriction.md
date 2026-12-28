---
id: unitary_shimura.tempered_restriction
title: The ordinary exponent bound from the tempered Levi criterion
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.shifted_levi_bound
- harish_chandra.jacquet_ordinary
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.TemperedRestriction
  declarations:
  - Langlands.RealCoveringGroups.tempered_restriction
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The ordinary exponent bound from the tempered Levi criterion

**Theorem.** Let $`D`$ be a module for the ambient pair with grading $`a`$ for a parabolic splitting admitting an opposite, and $`E`$ a module of the Levi. Let $`U\subset D`$ be stable under $`a`$. Suppose the ordinary parabolic restriction of $`D`$ is Harish-Chandra for the Levi and separated for the powers of the positive minimal Levi operators. Assume the split elements commute, the minimal Levi operators satisfy the positive Levi root relations, and the first Levi coinvariants of $`E`$ are finite-dimensional with tempered exponents. Suppose the Bruhat expansion holds with initial space annihilating $`U`$, Weyl-invariant multiplicities and strictly positive parameter and grading outside the Levi. If $`\mathrm{Re}\chi=x(\rho_m)-x(\xi)`$, then some polynomial in $`a`$ which is nonzero everywhere on $`\chi-\mathbb R_{\ge0}`$ sends $`U`$ into $`\mathfrak n D`$.

**Proof.** Applying the Levi representation to the bracket identities gives the required commutation and root relations. The images of the finitely many dimensions of the Levi algebra span a finite-dimensional space of operators. The bound on the successive Bruhat quotients applies. The theorem on ordinary Levi coinvariants then gives the polynomial on the full lower ray. $`\square`$
