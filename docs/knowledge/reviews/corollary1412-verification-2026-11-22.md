# Theorem 14.2 and Corollary 14.12 from the corrected Lemma 14.8

The corrected deductions passed their focused verifications on 22 November
2026, after the corrected original Lemma 14.8. The long-form symmetry and
rank-one comparison in that lemma are consequences of the agreed Section 13
results. The theta deduction below uses Lemma 14.8 and does not require the
unfinished original orthogonal bound of Lemma 14.6. The earlier report of
21 November is superseded by this report and its accompanying verification
record.

## Signed normalization

For a finite tuple $`\alpha\in\mathbb C^l`$, a signed permutation is a
permutation of its positions followed by multiplication of each coordinate
by $`1`$ or $`-1`$. Partition its positions into those with zero imaginary
part and the remaining positions. On the former set, choose signs to
make the coordinates nonnegative and order them weakly decreasing.
This gives a signed-permutation equivalent tuple $`(x\mid z)`$, where
$`x_1\geq\cdots\geq x_r\geq0`$ are real and every coordinate of $`z`$
is nonreal. Repeated coordinates and zero coordinates are retained.

**Lemma.** Suppose that the original distinguished metaplectic family is
invariant under signed permutation and satisfies the ordered-block bound
of Lemma 14.8. If its rank-$`l`$ constituent at $`\alpha`$ is unitarizable,
then each real coordinate of $`\alpha`$ has absolute value at most $`l-1/2`$.

**Proof.** If there is no real coordinate, the assertion is vacuous.
Otherwise signed normalization gives the tuple $`(x\mid z)`$ above with
$`r\geq1`$. Its distinguished constituent is the same isomorphism class.
Lemma 14.8 gives $`x_1\leq r-1/2\leq l-1/2`$. Every absolute value of a
real coordinate of $`\alpha`$ occurs among the $`x_i`$. This proves the
assertion. $`\square`$

This is `real_coordinate_bound_of_signed_ordered_blocks`. The ordered-block
premise is the previously proved original Lemma 14.8 for the supplied
original distinguished family; it is not an additional admitted result.

## The auxiliary rank

For a nonnegative integer $`s`$, put
$`\rho_s=(1/2,3/2,\ldots,s-1/2)`$, with $`\rho_0`$ empty. For a finite
complex tuple $`\alpha`$, let $`Q(\alpha)`$ be the multiset of squared
coordinates, retaining multiplicities.

**Lemma.** Let $`n,m,l`$ be nonnegative integers, with $`m\geq n+2`$ and
$`2l\leq n+m`$. Suppose that $`\nu\in\mathbb C^n`$ and
$`\lambda\in\mathbb C^l`$ satisfy

$$
Q(\lambda)+Q(\rho_{n+m-l})=Q(\nu)+Q(\rho_m).
$$

Suppose every real coordinate of $`\nu`$ has absolute value at most
$`m-1/2`$, and every real coordinate of $`\lambda`$ has absolute value at
most $`l-1/2`$. Then $`l=n`$, and $`\lambda`$ and $`\nu`$ differ by a signed
permutation.

**Proof.** If $`l<n`$, put $`s=n+m-l>m`$. The square of $`s-1/2`$ belongs to
$`Q(\rho_s)`$ and not to $`Q(\rho_m)`$. Some coordinate of $`\nu`$ has that
square and hence equals $`s-1/2`$ or its negative. Its absolute value
exceeds $`m-1/2`$, a contradiction.

If $`n<l`$, then $`l<m`$ and $`n+m-l<m`$. The square of $`m-1/2`$ belongs to
$`Q(\rho_m)`$ and not to $`Q(\rho_{n+m-l})`$. Some coordinate of $`\lambda`$
is therefore $`m-1/2`$ or its negative, contrary to the bound $`l-1/2`$.
Thus $`l=n`$. Cancellation gives $`Q(\lambda)=Q(\nu)`$. Matching squared
coordinates with multiplicities, and using $`a^2=b^2\Rightarrow a=\pm b`$
in $`\mathbb C`$, proves the signed-permutation assertion. $`\square`$

For each fixed $`\nu`$, an integer $`m\geq n+2`$ with
$`|\mathrm{Re}\nu_i|\leq m-1/2`$ for every $`i`$ exists by the
Archimedean property and finiteness of the tuple. This choice requires no
unitarity hypothesis. These two assertions are
`theta_auxiliary_rank_eq_of_real_bound` and
`exists_auxiliary_rank_real_bound`.

## Theta unitarity

The supplied families $`J_O`$ and $`J_M`$ consist of the original distinguished
orthogonal and metaplectic representation isomorphism classes. The
unitarity condition is the existing existence of an invariant positive
definite Hermitian form. The relation denoting a nonzero theta lift and
the low-rank predicate retain their agreed external theorems.

**Theorem.** Under Facts 1–2, Adams–Barbasch induction, Li's stable-range
and low-rank results, joint harmonics, and Przebinda's infinitesimal-character
comparison, the proved Lemma 14.8 implies

$$
J_O(\nu)\text{ is unitarizable}\quad\Longleftrightarrow\quad
J_M(\nu)\text{ is unitarizable}
$$

for every complex parameter $`\nu`$. With the same-rank identification and
injectivity of Lemma 14.1, theta gives a bijection on these unitary
distinguished classes.

**Proof.** If $`J_O(\nu)`$ is unitary, choose $`m`$ as above. Facts 1–2 make
$`J_O(\nu\mid\rho_m)`$ unitary and low-rank. Li's theorem with joint
harmonics supplies a unitary metaplectic distinguished constituent of rank
$`l`$, with $`2l\leq n+m`$, whose lift is this orthogonal constituent.
Przebinda supplies the squared-coordinate identity of the preceding lemma.
The first lemma supplies the bound on its real metaplectic coordinates.
Thus $`l=n`$. Cancellation and the original signed-permutation parametrization
identify the supplied unitary constituent with $`J_M(\nu)`$.

Conversely, choose $`m=n+2`$. Induction identifies the larger orthogonal lift
of $`J_M(\nu)`$ with $`J_O(\nu\mid\rho_m)`$. Stable-range preservation of
unitarity and Fact 1 give unitarity of $`J_O(\nu)`$. Finally Lemma 14.1
identifies the same-rank partners and supplies injectivity; the pointwise
equivalence gives surjectivity on unitary distinguished classes. $`\square`$

The principal declarations are `theorem142_unitarizable_of_lemma148` and
`theorem142_of_lemma148`. The earlier declarations with two coordinate-bound
premises remain auxiliary deductions. They no longer witness the current
numbered theorem. Theorems 1.4 and 1.5 retain their separate outstanding
assertions.

## Detection of metaplectic unitarity

Let $`\Sigma_M`$ be the metaplectic petite compact family of Theorem 13.24,
and let $`\Sigma_O`$ be the full spherical petite family of Theorem 13.23.
Let $`B_M,B_O`$ be the prescribed original normalized Hermitian forms. Use
exactly the normalized-form identifications, ordinary-operator comparisons,
coroot parameter comparison and equality of irreducible Weyl supports of
the proved Proposition 13.21. The domain is the common domain of those
comparisons.

**Corollary (14.12).** In this domain, $`J_M(\nu)`$ is unitarizable if and
only if $`B_M`$ is nonnegative on every original compact isotypic subspace
belonging to $`\Sigma_M`$.

**Proof.** Unitarity implies this nonnegativity by Theorem 13.10. Conversely,
Proposition 13.21 transfers the assumed nonnegativity to $`B_O`$ on the full
family $`\Sigma_O`$. Admitted Theorem 13.23 gives unitarity of $`J_O(\nu)`$.
The preceding theorem gives unitarity of $`J_M(\nu)`$. $`\square`$

The declaration is `corollary1412`. The normalized forms and compact isotypic
subspaces are the original ones. No detection assertion for the metaplectic
family is assumed. Zero eigenvalues are allowed. No ordinary-operator
comparison is extended beyond its supplied parameter domain.

## Verification

The source digests, commands and unchanged-source receipts are retained in
[the accompanying record](corollary1412-verification-2026-11-22.json).
Every listed focused check succeeded without `sorryAx`; its theorem reports
contain only `propext`, `Classical.choice`, and `Quot.sound`. These reports
verify the deductions with their displayed hypotheses. The agreed external
admissions remain hypotheses, as stated above. The complete default project
check and publication checks are recorded separately in that record.

The complete default `lake build` subsequently passed with unchanged
sources. The complete Python suite passed 111 tests. Knowledge validation
reported zero errors, and reverse-reference validation reported zero
cross-mismatches. The generated blueprint and offline progress page were
refreshed. Design lint retains the same 50 pre-existing findings and no
new finding in the reviewed files. These checks do not assert completion
of the separately unfinished original orthogonal argument or Theorems
1.4 and 1.5.
