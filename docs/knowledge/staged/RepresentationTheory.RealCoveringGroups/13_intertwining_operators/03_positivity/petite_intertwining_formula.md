---
id: unitary_shimura.petite_intertwining_formula
title: Intertwining Operators on Petite Multiplicity Spaces
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.notation
- unitary_shimura.pseudospherical_types
- unitary_shimura.distinguished_factor
- unitary_shimura.multiplicity_weyl_action
- unitary_shimura.rank_one_weyl_operator
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 13.13 and equations (13.14)-(13.17), pp. 739-740; Proposition 13.18
      and Corollary 13.19, pp. 740-741
generality:
  reviewed: true
  prompt: "Are the rational formulas restricted to their actual domain of definition and to petite compact types?"
  verdict: "The identities are stated meromorphically and at ordinary values outside the stated denominator hyperplanes; the level bound is used to restrict the possible rank-one weights."
tags:
- unitary-shimura
- abptv
---

# Intertwining Operators on Petite Multiplicity Spaces

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), [Lemma 13.13](https://doi.org/10.1090/S0894-0347-06-00530-3) and equations (13.14)-(13.17), pp. 739-740; [Proposition 13.18](https://doi.org/10.1090/S0894-0347-06-00530-3) and [Corollary 13.19](https://doi.org/10.1090/S0894-0347-06-00530-3), pp. 740-741. These passages compute the rank-one factors and identify the full intertwining operators on petite compact multiplicity spaces.

Fix an irreducible genuine [[node:unitary_shimura.pseudospherical_types|pseudospherical]]
\(\widetilde M\)-representation \(\widetilde\delta\) and its extension \(\mu_0\).
For \(\nu\in\mathfrak a_\mathbb C^*\), let
\[
T(w,\widetilde\delta,\nu):
I(\widetilde\delta,\nu)\longrightarrow I(w\widetilde\delta,w\nu)
\]
be the standard meromorphic intertwining operator normalized to act as the
identity on \(\mu_0\). The notation \(w\widetilde\delta\) means conjugation
by a representative of \(w\). Its identification with \(\widetilde\delta\)
is made using the extension \(\mu_0\). Under
[[node:unitary_shimura.multiplicity_weyl_action|compact Frobenius reciprocity]],
the induced operator is an endomorphism
\[
T(w,\mu,\widetilde\delta,\nu)\in
\operatorname{End}\bigl(V_\mu[\widetilde\delta]\bigr).
\]
Existence, meromorphic continuation, and factorization of these standard
intertwining operators are analytic prerequisites.

**Theorem ([ABPTV, Proposition 13.18](https://doi.org/10.1090/S0894-0347-06-00530-3)).** Suppose that \(\mu\) is petite. Let
\(\alpha\) be a simple root, set \(x=\langle\nu,\alpha^\vee\rangle\), and let
\(\sigma_\mu\) be the Weyl representation on
\(V_\mu[\widetilde\delta]\). Then, as a meromorphic identity,
\[
T(s_\alpha,\mu,\widetilde\delta,\nu)
=\frac{\operatorname{id}+\tau(\alpha)x\,\sigma_\mu(s_\alpha)}
{1+\tau(\alpha)x}.
\]
Here \(\tau(\alpha)=2\) for a metaplectic root and \(1\) otherwise.
In particular, if \(1+\tau(\alpha)x\neq0\), the operator is the identity
on the \(+1\)-eigenspace of \(\sigma_\mu(s_\alpha)\), and it is the scalar
\[
\frac{1-\tau(\alpha)x}{1+\tau(\alpha)x}
\]
on the \(-1\)-eigenspace.

**Proof.** Decompose \(V_\mu\) into the eigenspaces of \(d\mu(iZ_\alpha)\).
For \(k\geq0\), let \(V_\mu(\pm k)\) be the sum of the \(k\)- and
\(-k\)-eigenspaces, counting the zero eigenspace once.
Conjugation by \(\widetilde M\) sends \(Z_\alpha\) to \(Z_\alpha\) or
\(-Z_\alpha\), so these subspaces are \(\widetilde M\)-stable.
The multiplicity space decomposes as
\[
V_\mu[\widetilde\delta]
=\bigoplus_{k\geq0}
\operatorname{Hom}_{\widetilde M}
\bigl(V_\mu(\pm k),V_{\mu_0}\bigr).
\]
Only half-integral \(k\) occur. If \(\alpha\) is nonmetaplectic, equivariance
under \(\widetilde m_\alpha\) and the pseudospherical condition imply that
only even integral \(k\) contribute. If \(\alpha\) is metaplectic and the
representation is genuine, only \(k\in\mathbb Z+1/2\) contribute.
The petite bound therefore leaves only \(k=0,2\) in the first case and
\(k=1/2,3/2\) in the second.

The normalized rank-one integral calculation of [ABPTV, Lemma 13.13](https://doi.org/10.1090/S0894-0347-06-00530-3) gives
the scalar \(1\) for \(k=0,1/2\), and, for \(k\geq3/2\), the scalar
\[
\prod_{j=0}^{\lfloor(k-1)/2\rfloor}
\frac{k-1-2j-x}{k-1-2j+x}.
\]
The index \(j\) ranges over integers. For \(k=2\) this is
\((1-x)/(1+x)\), and for \(k=3/2\) it is
\((1/2-x)/(1/2+x)=(1-2x)/(1+2x)\).
The rank-one calculation is an analytic input; ABPTV omits its integral
calculation.

The representative \(\exp(\pi Z_\alpha/2)\) in the definition of the Weyl
action acts with eigenvalue \(+1\) on the contributing summands \(k=0,1/2\),
and with eigenvalue \(-1\) on the summands \(k=2,3/2\), respectively; this is
equation (13.17)(b). Comparing the four scalars gives the claimed formula.
The equality holds where all denominators are nonzero and hence as an
identity of meromorphic operators. \(\square\)

**Corollary ([ABPTV, Corollary 13.19](https://doi.org/10.1090/S0894-0347-06-00530-3)).** Choose a reduced expression
\[
w=s_{\alpha_r}\cdots s_{\alpha_1},
\qquad
w^{(i)}=s_{\alpha_i}\cdots s_{\alpha_1},\quad w^{(0)}=1.
\]
Then
\[
T(w,\mu,\widetilde\delta,\nu)=
F_{\alpha_r}(w^{(r-1)}\nu)\circ\cdots\circ F_{\alpha_1}(\nu),
\]
where
\[
F_\alpha(\eta)=
\frac{\operatorname{id}
+\tau(\alpha)\langle\eta,\alpha^\vee\rangle\,\sigma_\mu(s_\alpha)}
{1+\tau(\alpha)\langle\eta,\alpha^\vee\rangle}.
\]
This agrees with the product of the
[[node:unitary_shimura.rank_one_weyl_operator|rank-one Weyl operators]]
in that order.

**Proof.** Standard intertwining operators factor along a reduced expression.
The normalization on \(\mu_0\) makes the scalar in this factorization equal
to \(1\). Apply the theorem to each factor, using the identifications supplied
by \(\mu_0\). \(\square\)

**Remark.** The formula does not assert that a product of positive semidefinite
rank-one operators is positive semidefinite. The positivity argument uses
the Hermitian long operator and its complete restriction to each Weyl
constituent.

**Remark.** This statement uses a chosen reduced expression, so no independence
of expression is required here. Its ordinary-value domain excludes the
hyperplanes
\[
1+\tau(\alpha_i)
\langle w^{(i-1)}\nu,\alpha_i^\vee\rangle=0
\qquad(1\leq i\leq r).
\]
For a real dominant \(\nu\), each denominator is positive. With the displayed
order convention, the roots \((w^{(i-1)})^{-1}\alpha_i\) form the set
\(\{\beta>0:w\beta<0\}\). The inverse in the definition of
\(\Delta^+(w)\) on ABPTV p. 737 must be changed for this equality;
the distinction disappears for the longest element.
