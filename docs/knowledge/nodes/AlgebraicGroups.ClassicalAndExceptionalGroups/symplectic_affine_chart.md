---
id: classical_and_exceptional_groups.symplectic_affine_chart
title: The affine symplectic open chart at the identity
kind: theorem
status: proved
primary_topic: AlgebraicGroups.ClassicalAndExceptionalGroups
topics:
- AlgebraicGroups.ClassicalAndExceptionalGroups
uses:
- classical_and_exceptional_groups.bilinear_stabilizer_scheme
- classical_and_exceptional_groups.symplectic_block_chart
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticAffineChart
  - LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticBlockOpen
  declarations:
  - Langlands.ClassicalAndExceptionalGroups.symplecticBlockChartAlgEquiv
  - Langlands.ClassicalAndExceptionalGroups.symplecticUpperLeftDeterminant_counit
  - Langlands.ClassicalAndExceptionalGroups.symplecticBlockOpenIso
  - Langlands.ClassicalAndExceptionalGroups.symplecticBlockOpen_smooth
verification:
  alignment: pending
---

# The affine symplectic open chart at the identity

**Proposition.** Let $`R`$ be a commutative ring and let $`r\geq0`$. Write $`S`$
for the coordinate ring of the standard symplectic group scheme
$`\mathrm{Sp}_{2r,R}`$ and $`d\in S`$ for the determinant of the upper-left
block of its universal matrix. There is an $`R`$-algebra isomorphism

$$
S[d^{-1}]\simeq
R[\mathrm{GL}_r][P_{ij},Q_{ij}\mid 1\leq i\leq j\leq r],
$$

where $`R[\mathrm{GL}_r]`$ is the coordinate ring of the general
linear group. The counit $`S\to R`$ sends $`d`$ to $`1`$. In particular, the
distinguished open subset $`D(d)`$ of $`\mathrm{Sp}_{2r,R}`$ contains
the identity section. It is isomorphic to the spectrum of the displayed
parameter ring, and its structure morphism to $`\mathrm{Spec}\thinspace R`$
is smooth.

**Proof.** Map the entries of the universal matrix to the entries of the
factored matrix in the
[[node:classical_and_exceptional_groups.symplectic_block_chart|block factorization]],
using the two symmetric matrices determined by the independent
parameters $`P_{ij},Q_{ij}`$. This matrix preserves the standard form and
its upper-left block is the universal general linear matrix. Evaluation
therefore defines a homomorphism on $`S[d^{-1}]`$. In the other direction
use the upper-left block and the upper-triangular entries of
$`CA^{-1}`$ and $`A^{-1}B`$, evaluated in $`S[d^{-1}]`$. The block
factorization shows that these homomorphisms are inverse on the
universal matrices and on the independent parameters, hence on both
rings. At the identity the upper-left block is $`I_r`$, whose determinant
is $`1`$. Taking spectra identifies $`D(d)`$ with the spectrum of the
parameter ring. The general linear coordinate ring is obtained by
inverting the determinant in a polynomial ring, so it is smooth over
$`R`$. Adjoining the finitely many shear parameters preserves smoothness.
$`\square`$
