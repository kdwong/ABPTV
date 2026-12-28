---
id: harish_chandra.rational_comodules
title: Rational representations and right comodules
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- unitary_shimura.harish_chandra_modules
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.Comodules
  declarations:
  - Langlands.HarishChandra.comoduleEquivalence
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Rational representations and right comodules

**Theorem.** Let \(K\) be a complex affine algebraic group, and write \(A=\mathbb C[K]\)
for its coordinate Hopf algebra. The category of rational complex representations of \(K\)
is equivalent to the category of right \(A\)-comodules. The equivalence preserves the
underlying vector spaces and linear maps. No dimension bound or connectedness assumption
is required.

**Proof.** A coaction \(\delta_V\) gives \(\rho_V(k)=(1\otimes\mathrm{ev}_k)\delta_V\).
Conversely, for rational \(\rho_V\) and \(v\in V\), expand the orbit in a basis of its span,
\(\rho_V(k)v=\sum_j a_j(k)v_j\). The
[[node:unitary_shimura.harish_chandra_modules|coaction criterion for rationality]]
shows that \(\delta_V(v)=\sum_j v_j\otimes a_j\) is well defined and that these
constructions on objects are inverse.

A linear map \(f:V\to W\) is a comodule morphism if and only if
\(\delta_W f=(f\otimes1)\delta_V\). Evaluation at \(k\) gives
\(\rho_W(k)f=f\rho_V(k)\). Conversely these equalities for every \(k\) imply the
comodule identity, since evaluations separate tensors in \(W\otimes A\).
The two assignments preserve identities and composition because they preserve
the underlying linear maps. \(\square\)
