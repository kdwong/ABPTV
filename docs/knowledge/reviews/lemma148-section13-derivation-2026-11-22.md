# Lemma 14.8: consequences of the accepted Section 13 results

The separate admissions of (13.9) and of a rank-one compact-picture comparison
have been withdrawn. The admitted assertions remain Theorem 13.10,
factorization (13.12), and the previously agreed Section 8 reduction.
The statements below explain the required deductions on the original spaces.
The final original composition and its weak endpoint passed focused verification on 22 November 2026.

## Original multiplicity forms

Let $`G`$ be the prescribed real Lie group, let $`B`$ be its inducing subgroup,
and let $`K`$ be its compact subgroup. Let $`M=B\cap K`$, let
$`\delta:M\longrightarrow\mathbb C^\times`$ be the inducing character, and
let $`I(\delta,\nu)`$ denote the original normalized principal series.
Let $`\mu:K\longrightarrow\mathrm{GL}(U)`$ be the prescribed
finite-dimensional smooth compact representation. Set

$$
\mathcal M=\mathrm{Hom}_M(U|_M,\delta).
$$

For every parameter $`\nu`$, compact Frobenius reciprocity gives the
evaluation isomorphism

$$
E_\nu:\mathrm{Hom}_K(U,I(\delta,\nu))\longrightarrow\mathcal M,
\qquad E_\nu(F)(u)=F(u)(1).
$$

Fix a basis $`(u_j)`$ of $`U`$ and a positive right-invariant Haar measure $`dk`$
on $`K`$. The original multiplicity pairing is

$$
c(f,g)=\sum_j\int_K
  \overline{f(\mu(k)u_j)}\thinspace g(\mu(k)u_j)\thinspace dk.
$$

The compact induction Haar pairing and the injectivity of Frobenius
reciprocity prove that $`c`$ is positive definite. These constructions apply
to every scalar inducing character, including either genuine character
occurring in Lemma 14.8.

**Proposition.** Let
$`L:I(\delta,\nu)\longrightarrow I(\delta,\eta)`$ be the original
compact intertwiner. Let $`B_\nu`$ be an invariant Hermitian form on
$`I(\delta,\nu)`$ satisfying the original formula

$$
B_\nu(v,w)=\int_K\overline{v(k)}\thinspace(Lw)(k)\thinspace dk.
$$

Let $`T=E_\eta\circ L_*\circ E_\nu^{-1}`$, where
$`L_*(F)=L\circ F`$. Then

$$
c(f,Tg)=\sum_j B_\nu(E_\nu^{-1}(f)(u_j),E_\nu^{-1}(g)(u_j)).
$$

Consequently $`c(f,Tg)=\overline{c(g,Tf)}`$. If $`B_\nu(v,v)\geq0`$
for every $`v`$, then $`c(f,Tf)\geq0`$ for every $`f`$.

**Proof.** Compact equivariance and evaluation at the identity give

$$
F(u)(k)=E_\nu(F)(\mu(k)u).
$$

Hence

$$
E_\nu^{-1}(f)(u)(k)=f(\mu(k)u),\qquad
L(E_\nu^{-1}(g)(u))(k)=(Tg)(\mu(k)u).
$$

Substitution in the defining Haar formula proves the displayed trace
identity term by term. Hermitian symmetry follows by conjugating the
finite sum. Nonnegativity follows by applying the nonnegative diagonal
of $`B_\nu`$ to each term. This completes the proof. $`\square`$

The accepted form construction in Theorem 13.10 supplies $`B_\nu`$ for a
real dominant parameter satisfying the longest-element opposition condition.
The proposition therefore proves the required long multiplicity symmetry.
The trace identity and that symmetry are not further admitted assertions.

The permanent declarations are
`exists_character_compactMultiplicity_haar_pairing`,
`exists_character_principalSeries_multiplicity_forms`, and
`character_principalSeries_multiplicity_forms` in
`CharacterPrincipalSeriesMultiplicityForms.lean`. Their focused checks
succeeded; all three axiom reports contain only `propext`, `Classical.choice`,
and `Quot.sound`.

## Associated-root simple factors

For a prescribed root rotation, let $`S(s)`$ be the original normalized
rank-one meromorphic family on the same petite multiplicity. Let $`w`$ be
its original Weyl reflection. Write $`\kappa=0`$ in the nonmetaplectic case
and $`\kappa=1/2`$ in the metaplectic case. Proposition 13.18, proved from
the rank-one integrals of Lemma 13.13, gives

$$
S(s)=\frac{1+\dfrac{s}{1-\kappa}\thinspace w}{1+\dfrac{s}{1-\kappa}}
$$

on its ordinary domain. Substitution of $`s=(1-\kappa)z`$ gives

$$
S((1-\kappa)z)=\frac{1+zw}{1+z}\qquad(z\geq0).
$$

In particular the ordinary value at zero is the identity. Its eigenvalues
on the $`+1`$ and $`-1`$ eigenspaces of $`w`$ are respectively $`1`$ and
$`(1-z)/(1+z)`$. These formulas are consequences of Proposition 13.18;
they are not independently supplied scalar assumptions.

`associated_compact_petite_simple_intertwiner` in
`AssociatedPetiteSimpleFactors.lean` proves this substitution for the
original ordinary family, including zero. Its focused check succeeded
with only the three standard axioms. The further declaration
`associated_compact_petite_simple_intertwiner_ordinary` also passed its
focused check. It proves the formula for the canonical meromorphic ordinary
value directly from the original integral family, without a continuity
premise on an isolated value. No conclusion
about an arbitrarily assigned isolated value follows merely from equality
of meromorphic germs.

## Original metaplectic conclusions

The revised original metaplectic statement combines these comparisons with
Lemma 12.5, factorization (13.12), and the proved reflection obstruction.
The simple factors and long form must be those of this same original
principal-series family. Both original conclusions passed the final focused check with only
`propext`, `Classical.choice`, and `Quot.sound`. The subsequent theta deduction chooses an auxiliary rank above the fixed
parameter and therefore uses this metaplectic bound alone. It supplies the
theta prerequisite of Corollary 14.12 without the original orthogonal bound.
See [the corrected theta and detection review](corollary1412-verification-2026-11-22.md).


The checked source is
`lean/tmp/cor1412/MetaplecticPrincipalSeriesBoundExplicitFactorsAudit.lean`,
with SHA-256
`99ce3708da358d4214f758907625e9c093b5e9649d8701a20958b7115641e06c`.
The check completed with exit status zero, unchanged source, and no
`sorryAx`. The installed mathematical declarations are the same; only
diagnostic commands were removed and explanatory comments added.
The complete default project build subsequently passed with unchanged
sources. Its exact result is retained in the accompanying verification record.

The conditional reflection and coordinate lemmas retain their auxiliary
status. Only the two original principal-series conclusions are cited as
witnesses for the complete numbered Lemma 14.8.

The installed module and all its dependencies also passed the canonical
module build on 22 November 2026, with unchanged source digest
`f9be4188d91857b55b66117f84219cef71fd63305058836d3623adff2db94eaa`.
The complete default project build is recorded separately in the accompanying
verification record.
