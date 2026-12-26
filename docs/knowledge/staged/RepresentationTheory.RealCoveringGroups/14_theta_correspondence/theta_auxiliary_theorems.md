---
id: unitary_shimura.theta_auxiliary_theorems
title: Auxiliary Theorems for the Symplectic Unitarity Equivalence
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.theta_correspondence
- unitary_shimura.petite_positivity_transfer
- unitary_shimura.distinguished_unitarity_criterion
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Facts 0(a)-0(b), 1, and 2, pp. 743-744; equations (14.3)-(14.5), pp.
      744-745; Lemmas 14.6 and 14.8 and their proofs, pp. 745-750
generality:
  reviewed: true
  prompt: "Are the rank bounds, the meaning of real coordinates, and the external classification inputs retained exactly?"
  verdict: "Yes. Stability requires m at least n, low rank requires m at least n+2, and the coordinate bound concerns coordinates which are real. The two requirements on m are not interchanged."
tags:
- unitary-shimura
- abptv
---

# Auxiliary Theorems for the Symplectic Unitarity Equivalence

**Admitted prerequisites.** Facts 1 and 2 remain admitted in the
deduction of [Theorem 14.2](https://doi.org/10.1090/S0894-0347-06-00530-3), as the named hypotheses `h1` and `h2`.
Their proofs are not formalized here.
The corrected deduction uses the proved
[[node:unitary_shimura.metaplectic_coordinate_bound|bound of Lemma 14.8]],
under the agreed Section 8/13 hypotheses. Signed normalization proves the
absolute bound at each real metaplectic coordinate. The auxiliary rank is
chosen above the fixed orthogonal parameter; hence the original orthogonal
bound is not required. The bounds in Fact 0 are not independently admitted.
The [[node:unitary_shimura.orthogonal_spherical_bound|proof of Lemma 14.6]]
applies the general spherical bound to the real factor supplied by (8.3).

The owner also explicitly authorized admission of the external theta
theorems listed below: Adams–Barbasch's induction principle with its
joint-harmonics consequence (14.3), Li's stable-range preservation of
unitarity, Li's low-rank unitary classification, the joint-harmonics
comparison following (14.4), and Przebinda's infinitesimal-character
correspondence (14.5). These theorems are assumed, rather than proved,
in the formal deduction. The named hypotheses are `hinduction`,
`hstable`, `hLi_harmonics`, and `hPrzebinda`; `hLi_harmonics` combines
Li's conclusion with the stated joint-harmonics consequence.
The predicate denoting low rank and the relation denoting a nonzero
theta lift are supplied with these admitted statements; this deduction
does not construct wavefront sets or oscillator representations.

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Facts 0(a)-0(b), 1, and 2, pp. 743-744; equations (14.3)-(14.5), pp. 744-745; Lemmas 14.6 and 14.8 and their proofs, pp. 745-750. This entry collects the auxiliary bounds, low-rank assertions, and positivity results used in Section 14. The paper gives distinct justifications for these assertions; their conjunction is not a single numbered ABPTV theorem.

Fix the [[node:unitary_shimura.theta_correspondence|theta-correspondence choices]]
and a positive integer \(n\). For every nonnegative integer \(m\), put
\[
\rho_m=(1/2,3/2,\ldots,m-1/2),\qquad
P_{n,m}(\nu)=J_{O(n+m+1,n+m)}(\nu\mid\rho_m),
\]
where \((\nu\mid\rho_m)\) denotes concatenation of coordinate lists.
Parameters are regarded up to signed permutation, the Weyl group action.

**Theorem (ABPTV, Facts 0-2).** For every \(\nu\in\mathbb C^n\), the
following assertions hold.

1. If \(J_{O(n+1,n)}(\nu)\) is unitarizable, or if
   \(J_{\operatorname{Mp}(2n,\mathbb R)}(\widetilde\delta,\nu)\)
   is unitarizable, then every coordinate of \(\nu\) which belongs to
   \(\mathbb R\) has absolute value at most \(n-1/2\).
2. For every \(m\geq n\), the representation \(P_{n,m}(\nu)\) is
   unitarizable if and only if \(J_{O(n+1,n)}(\nu)\) is unitarizable.
3. For every \(m\geq n+2\), the representation \(P_{n,m}(\nu)\)
   has low rank in the sense of Howe and Li.

The first assertion bounds real coordinates themselves; it is not a
statement about the real parts of all complex coordinates.

For precision, let \(\operatorname{WF}(\pi)\) denote the wavefront set
of an admissible classical-group representation in the sense of Howe,
*Wave front sets of representations of Lie groups*, the reference [H0]
of ABPTV. Identify the coadjoint and adjoint spaces by the invariant trace
form when taking matrix ranks. For
\(O(N+1,N)\), the wavefront characterization used by ABPTV calls
\(\pi\) **low rank** if
\[
\max\{\operatorname{rank}(X):X\in\operatorname{WF}(\pi)\}
<r(N+1,N),\qquad
r(N+1,N)=
\begin{cases}
N-1,&N\text{ odd},\\
N,&N\text{ even}.
\end{cases}
\]
Matrix rank is taken in the defining orthogonal representation.
Equivalence of this wavefront characterization with the rank notion in
Li's classification is an external result, whose sources and
qualifications ABPTV discusses on page 749, citing [Li2], [Li3] and [Li4].

**Proof.** For the first assertion, use a signed permutation to place
the real coordinates first and order them as
\(\nu_1\geq\cdots\geq\nu_r\geq0\). If \(r=0\), the assertion is
vacuous; suppose therefore that \(r\geq1\). ABPTV, Lemmas 14.6 and 14.8,
prove nonunitarity if either \(\nu_r>1/2\) or
\(\nu_j-\nu_{j+1}>1\) for some \(j<r\). If neither inequality holds,
then
\[
\nu_1\leq\nu_r+(r-1)\leq r-1/2\leq n-1/2,
\]
which proves the bound. The proofs of those lemmas use a deformation of
the first several real coordinates. The long Weyl operator has constant
rank along the deformation, hence constant signature. For large positive
deformation the Casimir eigenvalue on a spherical vector is positive,
whereas invariance of a positive semidefinite form on its
\(\mathfrak p\)-type would make that eigenvalue nonpositive. Thus the
reflection-representation multiplicity space has a negative direction.
The same Weyl operator occurs on the metaplectic petite type of highest
weight \((1/2,\ldots,1/2,-3/2)\), proving the metaplectic bound by
[[node:unitary_shimura.petite_positivity_transfer|petite positivity comparison]].
In particular, the argument supplies a negative direction, which cannot
be removed merely by passing to the radical quotient.

For the second assertion, ABPTV, pages 747-749, applies Barbasch's
classification [Ba1]. Its dual nilpotent-orbit partition is enlarged by
the part \(2m\) upon adjoining \(\rho_m\). If \(m\geq n\), the smaller
classical centralizer problem determining unitarity is unchanged, apart
from a factor \(O(1,0)\). There is one exceptional case: \(m=n\) and
the original partition is \((2n)\). The original representation is then
trivial, and the enlarged spherical representation occurs in unitary
induction from the trivial representation of the Siegel
\(\operatorname{GL}(2n,\mathbb R)\) Levi subgroup. This proves the
assertion in that case as well. The classification theorem and the
comparison of its parameters are the external results required here;
this argument is ABPTV's deduction from that classification.

For the third assertion, \(P_{n,m}(\nu)\) is a composition factor of
parabolic induction from a one-dimensional representation of the Levi
subgroup
\(O(m+1,m)\times\operatorname{GL}(1,\mathbb R)^n\).
The standard wavefront-set bound for parabolic induction places its
wavefront set in the closure of the Richardson nilpotent orbit of that
Levi subgroup. This orbit has partition \((2n+1,1^{2m})\). A nilpotent
matrix has rank equal to its dimension minus the number of Jordan blocks,
so this orbit has matrix rank \(2n\). Matrix rank cannot increase on its
closure, since the condition of having rank at most \(2n\) is closed.
With \(N=n+m\), the inequality \(m\geq n+2\) gives
\(2n<N-1\leq r(N+1,N)\). Hence the wavefront rank satisfies the required
strict inequality. The equivalence with the rank notion in Li's
classification is the external comparison already specified.
\(\square\)

For the rank-zero occurrence below, use the convention
\(\operatorname{Mp}(0,\mathbb R)=\{1,-1\}\), with its genuine sign
representation and its empty infinitesimal-character list.

**Theorem (external theta results used by ABPTV).** With the compatible
choices of oscillator and orthogonal character, the following statements
hold.

1. The induction principle gives, for every \(m\geq0\),
   \[
   \overline\theta_n^{(n+m+1,n+m)}
   \left(\overline\theta_{(n+1,n)}^n
   (J_{O(n+1,n)}(\nu))\right)
   \simeq P_{n,m}(\nu).
   \]
2. If \(m\geq n\), a nonzero lift
   \(\overline\theta_n^{(n+m+1,n+m)}(\tau)\) of an irreducible unitary
   metaplectic representation \(\tau\) is unitary.
3. If \(\pi\) is an irreducible low-rank unitary representation of
   \(O(N+1,N)\), then there exist an integer \(l\) with
   \(0\leq l\leq N/2\), an irreducible unitary representation \(\tau\)
   of \(\operatorname{Mp}(2l,\mathbb R)\), and a character \(\chi\)
   of \(O(N+1,N)\) such that
   \[
   \overline\theta_l^{(N+1,N)}(\tau)\simeq\pi\otimes\chi.
   \]
4. If \(\tau\) has infinitesimal character \(\lambda\in\mathbb C^l\)
   and this lift is nonzero in the preceding range, its infinitesimal
   character is the signed-permutation orbit of
   \((\lambda\mid\rho_{N-l})\).
5. In the application of assertion 3 to the spherical representation
   \(P_{n,m}(\nu)\), the joint-harmonics comparison permits the chosen
   correspondence with \(\chi=1\) and with \(\tau\) pseudospherical.

**Proof references.** Assertion 1 is ABPTV, equation (14.3), deduced
from Adams--Barbasch [AB, Theorem 8.4] and joint harmonics. Assertion 2
is stable-range preservation of unitarity, attributed to J.-S. Li [Li1]
on ABPTV page 744. Assertion 3 is the low-rank unitary classification
of J.-S. Li [Li2], in the form used in ABPTV equation (14.4).
Assertion 4 is the infinitesimal-character comparison attributed to
Przebinda [Pr], used in equation (14.5). Assertion 5 is the
joint-harmonics conclusion made after equation (14.4).
These are external representation-theoretic prerequisites; none follows
from equality of the Weyl operators alone.
