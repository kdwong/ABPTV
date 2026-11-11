---
id: unitary_shimura.hermitian_quotient
title: "Positive semidefinite forms and the quotient by the radical"
kind: lemma
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.notation
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Theorem 13.10, p. 738
generality:
  reviewed: true
  prompt: "Are the mathematical assumptions and the scope of this proposed statement explicit?"
  verdict: "The statement retains the specified assumptions; no Lean proof or independent statement review is asserted."
tags:
  - unitary-shimura
  - abptv
---

# Positive semidefinite forms and the quotient by the radical

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), [Theorem 13.10](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 738. The positive-semidefinite form and its radical quotient are elementary Hermitian linear algebra supporting the paper's criterion. ABPTV does not state the general quotient lemma as a separately numbered result.

Let \(V\) be a complex vector space and \(h\) a positive semidefinite
Hermitian form on \(V\). Define
\[
\operatorname{rad}(h)=\{v\in V:h(v,w)=0\text{ for every }w\in V\}.
\]
Then
\[
\operatorname{rad}(h)=\{v\in V:h(v,v)=0\},
\]
and \(h\) induces a positive definite Hermitian form on
\(V/\operatorname{rad}(h)\). If \(h\) is invariant under a group action
and a compatible Lie algebra action, then its radical is a submodule and
the induced form is invariant.

*Proof.* Suppose \(h(v,v)=0\) and put \(a=h(v,w)\). For every positive real
number \(r\), semidefiniteness applied to \(w-ra v\) gives
\[
0\leq h(w-ra v,w-ra v)=h(w,w)-2r|a|^2.
\]
Hence \(a=0\). The converse follows by setting \(w=v\).
Sesquilinearity proves that the radical is a vector subspace. The expression
\(\overline h(v+\operatorname{rad}(h),w+\operatorname{rad}(h))=h(v,w)\)
is independent of the representatives and is Hermitian. If its value on
the diagonal is zero, the preceding equality places \(v\) in the radical,
so the quotient form is positive definite.
For group invariance,
\(h(gv,w)=h(v,g^{-1}w)=0\) when \(v\) is in the radical.
For Lie algebra invariance,
\(h(Xv,w)=-h(v,Xw)=0\). These identities prove stability and invariance
on the quotient. \(\square\)

## Remarks

In a finite-dimensional Hermitian space with inner product
\(\langle\ ,\ \rangle\), a self-adjoint endomorphism \(T\) defines
\(h_T(v,w)=\langle v,Tw\rangle\). Its radical is \(\ker T\):
\(h_T(v,w)=0\) for all \(w\) is equivalent to \(T^*v=Tv=0\).
Consequently a positive semidefinite long intertwining operator gives a
positive definite form on its quotient by the kernel. Identifying that
quotient with the distinguished irreducible factor requires the separate
[[node:unitary_shimura.distinguished_unitarity_criterion|intertwining theorem]].
