---
id: harish_chandra.tensor_dual
title: Tensor products and the finite contragredient
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.pair_category
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.Tensor
  - LanglandsLean.RepresentationTheory.HarishChandra.Duality.FinitePart
  - LanglandsLean.RepresentationTheory.HarishChandra.Duality.Contragredient
  declarations:
  - Langlands.HarishChandra.tensor
  - Langlands.HarishChandra.contragredient
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Tensor products and the finite contragredient

**Theorem.** Let \(V,W\) be algebraic modules for a Harish-Chandra pair
\((\mathfrak g,K)\). Their algebraic tensor product is a module for the same pair
with actions \(k(v\otimes w)=kv\otimes kw\) and
\(X(v\otimes w)=Xv\otimes w+v\otimes Xw\).
On the algebraic dual \(V^*\) put
\[
 (kf)(v)=f(k^{-1}v),\qquad (Xf)(v)=-f(Xv).
\]
The subspace \(V^\vee\) of functionals whose \(K\)-orbits span finite-dimensional
subspaces is stable under these actions and is an algebraic module for the pair.

**Proof.** The orbit of a pure tensor lies in a tensor product of finite-dimensional
submodules. Its coefficients are finite sums of products of regular functions.
Differentiating these products at the counit gives the stated Lie action. The bracket
relation follows because the operators on different factors commute. Covariance
follows from covariance on each factor.

Let \(T\subset V^*\) be a finite-dimensional \(K\)-submodule. The evaluation map
\(V\to T^*\) is surjective, since a proper image would have a nonzero annihilator
in \(T\). Each coefficient of the action on \(T\) thus has the form
\(k\mapsto f(k^{-1}v)\). It is regular since inversion acts on \(\mathbb C[K]\)
by the antipode. Hence \(V^\vee\) is rational. The negative transpose is a Lie
action by the commutator identity, and direct evaluation gives
\(k(Xf)=(\operatorname{Ad}(k)X)(kf)\). Thus the orbit of \(Xf\), for \(f\in T\),
lies in the image of \(\mathfrak g\otimes T\) in \(V^*\), which is finite dimensional.
Finally, differentiating \((kf)(kv)=f(v)\) at the counit gives
\((d\rho_{V^\vee}(Y)f)(v)=-f(\iota(Y)v)\). This proves the differential identity.
\(\square\)
