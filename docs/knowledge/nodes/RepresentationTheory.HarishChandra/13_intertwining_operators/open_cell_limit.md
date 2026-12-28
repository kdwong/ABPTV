---
id: unitary_shimura.open_cell_limit
title: The leading coefficient in the open cell
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- harish_chandra.long_operator
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.OpenCellLimit
  declarations:
  - Langlands.RealCoveringGroups.openCell_rescale
  - Langlands.RealCoveringGroups.openCell_limit
  - Langlands.RealCoveringGroups.openCell_integral_eq_zero
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The leading coefficient in the open cell

**Proposition.** Write $`N^-`$ for the opposite unipotent radical with Haar
measure $`dn`$ and $`a_t=\exp(tH)`$, with every root of $`N`$ positive
on $`H`$. Put $`c_t n=a_t n a_t^{-1}`$. Suppose the coefficient $`m(t)`$
in the open cell satisfies

$$
 e^{-(\nu-\rho_P)(tH)}m(t)=\int_{N^-}B(n,c_t n)\thinspace dn .
$$

Here $`B(n,u)=\langle v(n),f(u)\rangle`$ pairs an induced vector and
a contragredient vector. Assume $`c_t n\to 1`$, continuity in the
second variable at $`1`$, measurability of the integrand and a common
integrable majorant for all sufficiently large $`t`$. Then the left
hand side tends to $`\int_{N^-}B(n,1)\thinspace dn`$.

**Proof.** For each $`n`$, continuity gives $`B(n,c_t n)\to B(n,1)`$.
Apply dominated convergence. $`\square`$

**Corollary.** Assume also that $`m`$ is real analytic on the line and
has Taylor series with coefficients $`f(H^jv)/j!`$ near $`0`$.
If all $`f(H^jv)`$ vanish, then $`\int_{N^-} B(n,1)\thinspace dn=0`$.

**Proof.** The series vanishes near the origin and the identity theorem
gives $`m=0`$. The assertion follows from uniqueness of the limit.
$`\square`$

In ordinary normalized induction the open cell formula follows from the
invariant pairing, $`n a_t=a_t(c_t^{-1}n)`$, and the change of measure
$`d(c_t n)=e^{-2\rho_P(tH)}dn`$. The majorization and realization
of the smooth coefficients are substantive hypotheses. Compare
N. Wallach, *Real Reductive Groups I*, §§5.3.1–5.3.4.
