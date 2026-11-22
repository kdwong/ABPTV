---
id: unitary_shimura.theta_parameter_comparison
title: The Auxiliary Rank and Signed-Coordinate Cancellation in Theorem 14.2
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses: []
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ThetaParameterComparison
  declarations:
  - Langlands.RealCoveringGroups.rhoCoordinates
  - Langlands.RealCoveringGroups.SignedCoordinateEquivalent
  - Langlands.RealCoveringGroups.coordinateSquares
  - Langlands.RealCoveringGroups.coordinateSquares_eq_iff
  - Langlands.RealCoveringGroups.signedCoordinateEquivalent_of_append
  - Langlands.RealCoveringGroups.theta_auxiliary_rank_eq
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Theorem 14.2, the argument following (14.5), p. 744
generality:
  reviewed: true
  prompt: "Are signed permutations, multiplicities, nonreal coordinates, and auxiliary rank zero retained?"
  verdict: "Yes. Signed-coordinate equivalence is defined by a permutation and independent signs. Finite multisets retain multiplicities. The bounds concern only coordinates with zero imaginary part. The auxiliary rank may be zero."
tags:
- unitary-shimura
- abptv
---

# The Auxiliary Rank and Signed-Coordinate Cancellation in Theorem 14.2

**Definitions.** For every integer $s\geq0$, let
$$\rho_s=(1/2,3/2,\ldots,s-1/2),$$
with $\rho_0$ empty. If $\alpha\in\mathbb C^r$, let
$Q(\alpha)=[\alpha_i^2]_{1\leq i\leq r}$ be the finite multiset of its
coordinate squares, retaining multiplicities. Two tuples
$\alpha,\beta\in\mathbb C^r$ are **signed-coordinate equivalent** if
there is a permutation $p$ of $\{1,\ldots,r\}$ such that, for every $i$,
$\alpha_i=\beta_{p(i)}$ or $\alpha_i=-\beta_{p(i)}$.
In the usual type $B$ and $C$ coordinates this is Weyl equivalence.

**Lemma.** For any $\alpha,\beta\in\mathbb C^r$,
$$Q(\alpha)=Q(\beta)
\quad\Longleftrightarrow\quad
\alpha\text{ and }\beta\text{ are signed-coordinate equivalent}.$$
For any common tuple $\gamma$, equality
$Q(\alpha\mid\gamma)=Q(\beta\mid\gamma)$ therefore implies signed-coordinate
equivalence of $\alpha$ and $\beta$.

**Proof.** Signed permutations preserve squares and their multiplicities.
Conversely, equality of the multisets supplies a bijection of positions
matching squares. Since $\mathbb C$ is a field, $z^2=w^2$ implies
$z=w$ or $z=-w$. Finally,
$Q(\alpha\mid\gamma)=Q(\alpha)+Q(\gamma)$, and finite multisets admit
cancellation. $\square$

**Lemma (auxiliary rank).** Let $n,m,\ell$ be nonnegative integers such
that $m\geq n+2$ and $2\ell\leq n+m$. Let $\nu\in\mathbb C^n$ and
$\lambda\in\mathbb C^\ell$ satisfy
$$Q(\lambda)+Q(\rho_{n+m-\ell})=Q(\nu)+Q(\rho_m).$$
Suppose every real coordinate of $\nu$ has absolute value at most
$n-1/2$, and every real coordinate of $\lambda$ has absolute value at
most $\ell-1/2$. Then $\ell=n$. Consequently $\lambda$ and $\nu$ are
signed-coordinate equivalent.

**Proof.** Suppose $\ell<n$, and put $s=n+m-\ell$. Then $s>m$.
The square of $s-1/2$ occurs in $Q(\rho_s)$ and cannot occur in
$Q(\rho_m)$. Some coordinate of $\nu$ therefore equals $s-1/2$ or
its negative. This coordinate is real and has absolute value exceeding
$n-1/2$, a contradiction. Thus $n\leq\ell$.

Suppose $n<\ell$. From $2\ell\leq n+m$ it follows that $\ell<m$,
and also $n+m-\ell<m$. The square of $m-1/2$ occurs in $Q(\rho_m)$
and cannot occur in $Q(\rho_{n+m-\ell})$. Some coordinate of $\lambda$
therefore equals $m-1/2$ or its negative. Its absolute value exceeds
$\ell-1/2$, again a contradiction. Hence $\ell\leq n$, so $\ell=n$.
Cancel $Q(\rho_m)$ and apply the preceding lemma. $\square$

**Remark (a larger auxiliary rank).** The same argument also proves the
rank equality under the weaker hypothesis that every real coordinate of
$\nu$ has absolute value at most $m-1/2$. Indeed, if $\ell<n$, then
$s>m$, so the forced real coordinate $\pm(s-1/2)$ contradicts this weaker
bound. The case $n<\ell$ is unchanged. This strengthened assertion is
`theta_auxiliary_rank_eq_of_real_bound`, an auxiliary lemma in the same
module. For each fixed finite $\nu$, an integer $m\geq n+2$ satisfying
the weaker bound exists by the Archimedean property; this is
`exists_auxiliary_rank_real_bound`. Thus the strengthened form used in the
current theta proof requires no orthogonal coordinate theorem.

The first lemma is `coordinateSquares_eq_iff` and
`signedCoordinateEquivalent_of_append`. The original auxiliary-rank lemma
is `theta_auxiliary_rank_eq`. The strengthened auxiliary declarations
just described retain their helper role without separate principal markers.
Cancellation after substitution $\ell=n$ is performed in
`theorem142_unitarizable_of_lemma148`.
These finite-coordinate arguments have no representation-theoretic admissions.
