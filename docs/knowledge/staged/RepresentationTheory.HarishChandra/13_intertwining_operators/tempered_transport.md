---
id: unitary_shimura.tempered_transport
title: Transport of ordinary tempered exponents through a semilinear map
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.tempered_exponents
- harish_chandra.jacquet_power
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.TemperedTransport
  declarations:
  - Langlands.RealCoveringGroups.HasTemperedExponents.transport
---

# Transport of ordinary tempered exponents through a semilinear map

**Proposition.** Let $`E,E'`$ carry split operators $`H,H'`$ and nilradical operators $`N,N'`$. Suppose $`T:E\to E'`$ is surjective and semilinear for an automorphism $`e`$ of $`\mathbb C`$ preserving real parts. Suppose $`D:X^*\to X^*`$ is surjective, $`(Dy)(\rho_M)=y(\rho_M)`$, and $`(Dy)(\alpha_{\pi(i)})=y(\alpha_i)`$ for a permutation $`\pi`$ of the simple Levi roots. If $`TH_y=H'_{Dy}T`$ and $`T(NE)\subset N'E'`$, the ordinary tempered exponent condition passes from $`E`$ to $`E'`$.

**Proof.** For an ordinary eigenform $`f`$ of $`E'`$ with weight $`\eta`$, the linear form $`v\mapsto e^{-1}(f(Tv))`$ is a nonzero ordinary eigenform of $`E`$ with weight $`y\mapsto e^{-1}(\eta(Dy))`$. Its real part is $`\mathrm{Re}\eta(Dy)`$. Relabel the nonnegative root coefficients by $`\pi`$ and use surjectivity of $`D`$. $`\square`$
