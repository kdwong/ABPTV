---
id: unitary_shimura.notation
title: "Split real groups, central covers, and Hermitian modules"
kind: definition
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  []
source:
  spans:
    - artifact: abptv-unitary-shimura-2007
      locator: "Sections 1 and 4, pp. 701-705 and 709-715"
generality:
  reviewed: true
  prompt: "Are the mathematical assumptions and the scope of this proposed statement explicit?"
  verdict: "The statement retains the specified assumptions; no Lean proof or independent statement review is asserted."
tags:
  - unitary-shimura
  - abptv
---

# Split real groups, central covers, and Hermitian modules

Let \(\mathbf G\) be a connected, simple, simply connected algebraic group over
\(\mathbb R\), split over \(\mathbb R\), and put \(G=\mathbf G(\mathbb R)\).
Fix a Cartan involution \(\theta\), put \(K=G^\theta\), and choose a Borel
subgroup with real points \(B\) and unipotent radical \(N\). Put
\[
A=B\cap\theta(B),\qquad M=A\cap K,\qquad A^0=(A)^0.
\]
Thus \(A\) denotes the entire split Cartan subgroup, whereas \(A^0\) denotes
its identity component. Write \(\mathfrak a=\operatorname{Lie}(A)\),
\(\mathfrak g_0=\operatorname{Lie}(G)\),
\(\mathfrak g=\mathfrak g_0\otimes_{\mathbb R}\mathbb C\), and
\(\mathfrak a^*_{\mathbb C}=\operatorname{Hom}_{\mathbb R}(\mathfrak a,\mathbb C)\).
Let \(\Delta\subset\mathfrak a^*\) be the root system, choose the positive
roots determined by \(B\), and let \(W\) be its Weyl group. The action on
parameters is \((w\nu)(H)=\nu(w^{-1}H)\).

A **central double cover** of \(G\) is a surjective covering homomorphism
\(p:\widetilde G\to G\) whose kernel is the central subgroup
\(\{1,\epsilon\}\), with \(\epsilon\ne1\). Write
\(\widetilde H=p^{-1}(H)\) for a subgroup \(H\subseteq G\).
A representation \(\pi\) of \(\widetilde H\) is **genuine** if
\(\pi(\epsilon)=-\operatorname{id}\).
For the principal theorems, \(\widetilde G\) is the connected nontrivial
double cover of \(G\). A trivial double cover is allowed in statements that
explicitly treat the linear case.

A **Harish-Chandra module** for \((\mathfrak g,\widetilde K)\) is a complex
\(\mathfrak g\)-module \(V\), finitely generated over the universal
enveloping algebra \(U(\mathfrak g)\), with a compatible locally finite
smooth action of \(\widetilde K\), such that every irreducible
\(\widetilde K\)-representation occurs with finite multiplicity. Compatibility
means that the differential of the compact action agrees with the restricted
Lie algebra action and that
\(k(Xv)=(\operatorname{Ad}(k)X)(kv)\).
A **compact type** is an isomorphism class of irreducible finite-dimensional
complex representations of \(\widetilde K\).

A **Hermitian form** is a conjugate-linear-in-the-first-variable,
linear-in-the-second-variable form \(h\) with
\(h(w,v)=\overline{h(v,w)}\). It is **invariant** when
\[
h(kv,kw)=h(v,w),\qquad h(Xv,w)+h(v,Xw)=0
\]
for every \(k\in\widetilde K\) and \(X\in\mathfrak g_0\).
A Harish-Chandra module is **unitarizable** when it admits a positive definite
invariant Hermitian form. The assertion that such a module is infinitesimally
equivalent to a unitary group representation uses the standard unitarization
theorem for Harish-Chandra modules and is retained as a separate prerequisite.

Throughout the statements below, equality of irreducible representations
means isomorphism. Positive semidefiniteness allows zero vectors in the
radical; positive definiteness requires \(h(v,v)>0\) for every \(v\ne0\).

**Source.** J. Adams, D. Barbasch, A. Paul, P. Trapa, and D. A. Vogan, Jr.,
*Unitary Shimura correspondences for split real groups*, J. Amer. Math. Soc.
20 (2007), 701--751, Sections 1 and 4,
[DOI](https://doi.org/10.1090/S0894-0347-06-00530-3).
