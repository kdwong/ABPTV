---
id: unitary_shimura.hermitian_quotient
title: "Positive semidefinite forms and the quotient by the radical"
kind: lemma
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.notation
  - unitary_shimura.invariant_hermitian_forms
  - unitary_shimura.smooth_locally_finite
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.HermitianQuotient
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.InvariantHermitianMultiplicityOne
  declarations:
    - Langlands.RealCoveringGroups.mem_hermitian_radical_iff_self_eq_zero
    - Langlands.RealCoveringGroups.exists_positive_definite_hermitian_radical_quotient
    - Langlands.RealCoveringGroups.ker_inner_compl₂_eq_ker_of_isSymmetric
    - Langlands.RealCoveringGroups.exists_invariant_positive_definite_hermitian_radical_quotient
    - Langlands.RealCoveringGroups.exists_real_smul_invariantHermitianForm_of_multiplicity_one
    - Langlands.RealCoveringGroups.invariantHermitianForm_definite_of_unitarizable_of_multiplicity_one
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Theorem 13.10, p. 738
generality:
  reviewed: true
  prompt: "Are the mathematical assumptions and the scope of this proposed statement explicit?"
  verdict: "The arbitrary-vector-space statement is retained. The actual radical quotient and both descended actions are constructed; no finiteness or analytic premise is added to the main lemma."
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

## Formal scope

The radical is the existing kernel of the conjugate-first sesquilinear form.
The quotient form agrees with the original form on every pair of representatives.
The group representation and real Lie algebra homomorphism descend to that actual
quotient, and both invariance equations are proved. The quotient admits an invariant
positive definite scalar-product core.

The operator-kernel assertion is proved more generally for every symmetric linear
operator on a normed complex inner-product space. This lemma does not identify the
quotient with a distinguished irreducible constituent or establish analytic integration.

## Uniqueness from a compact type of multiplicity one

**Proposition.** Let \(V\) be a complex vector space with a group action
of \(K\) and an action of a real Lie algebra \(\mathfrak g\). Suppose
every vector belongs to a finite-dimensional \(K\)-invariant subspace,
and the only complex subspaces invariant under both actions are \(0\)
and \(V\). Suppose there are a finite-dimensional complex
\(K\)-representation \(U\) and a nonzero \(K\)-intertwiner
\(j\colon U\to V\) such that \(\dim_{\mathbb C}\operatorname{Hom}_K(U,V)=1\).
If \(h_0\) is a positive definite Hermitian form invariant under both
actions, then every invariant Hermitian form \(h\) on \(V\) is a real
multiple of \(h_0\). In particular, every such \(h\) with \(h\ne 0\) is
definite.

**Proof.** Fix \(x\in U\) with \(jx\ne 0\). For \(v\in V\), choose a
finite-dimensional \(K\)-invariant subspace \(S\) containing \(v\) and
\(j(U)\), using the sum of \(j(U)\) and a finite-dimensional invariant
subspace containing \(v\). For each \(y\in U\) let \(Ty\in S\) be the
unique vector satisfying \(h_0(Ty,w)=h(jy,w)\) for all \(w\in S\).
The map \(T\colon U\to S\) is complex-linear, since both forms are
conjugate-linear in their first variable. Invariance of the two forms
and uniqueness of \(Ty\) show that \(T\) intertwines the \(K\)-actions.
By the dimension hypothesis, the composite of \(T\) with the inclusion
of \(S\) into \(V\) is a scalar multiple of \(j\). Hence
\(h(jy,w)=c h_0(jy,w)\) for \(y\in U\) and \(w\in S\), where
\(c=h(jx,jx)/h_0(jx,jx)\) is real and independent of \(S\). Varying
\(v\) shows that \(j(U)\) lies in the radical of \(h-ch_0\). The radical
is invariant under both actions. It contains \(jx\ne 0\), so it equals
\(V\). Thus \(h=ch_0\), and the sign of \(c\) determines the
definiteness when \(h\ne 0\). \(\square\)
