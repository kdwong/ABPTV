---
id: unitary_shimura.composition_factor_multiplicity_one
title: A composition factor of multiplicity one
kind: lemma
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.smooth_locally_finite_intertwiner_lifting
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedConstituent
  declarations:
  - Langlands.RealCoveringGroups.existsUnique_compositionSeries_step
  - Langlands.RealCoveringGroups.exists_factor_of_multiplicity_one
  - Langlands.RealCoveringGroups.existsUnique_compositionSeries_factor_of_compact_multiplicity_one
verification:
  alignment: pending
---

# A composition factor of multiplicity one

**Definition.** A *Jordan–Hölder lattice* is a lattice \(L\) with a relation
\(\prec\) satisfying the following conditions for all \(x,y,z\in L\).
If \(x\prec y\), then \(x<y\). If \(x\prec z\), \(y\prec z\), and \(x\ne y\),
then \(x\vee y=z\). If \(x\prec x\vee y\) and \(y\prec x\vee y\), then
\(x\wedge y\prec x\). A *composition series* in \(L\) is a finite sequence
\(X_0,\ldots,X_r\) with \(X_{j-1}\prec X_j\) for every \(1\leq j\leq r\).

**Lemma.** Let \(X_0<\cdots<X_r\) be a composition series in a
Jordan–Hölder lattice \(L\), and let \(P\) be an increasing property on \(L\). If \(P(X_0)\) fails and \(P(X_r)\) holds, there is a unique \(j\)
such that \(P(X_j)\) holds and \(P(X_{j-1})\) fails.

**Proof.** Take the least index \(j\) at which \(P\) holds. It is positive
by the hypothesis at \(X_0\). Monotonicity implies that \(P\) holds at all
subsequent indices. \(\square\)

**Corollary.** Let \(m\) be an increasing function from the lattice to
\(\mathbb N\), with \(m(X_0)=0\) and \(m(X_r)=1\). For each \(i\geq1\),
let \(q_i\in\mathbb N\) satisfy \(m(X_i)=m(X_{i-1})+q_i\). Then exactly
one \(q_i\) is one and all the other \(q_i\) are zero.

**Proof.** Apply the lemma to \(P(X)\) defined by \(m(X)>0\). All the
values \(m(X_i)\) are either zero or one. The additive identity gives one
at the unique transition and zero at every other step. \(\square\)

**Corollary.** Let \(A\) be a unital complex algebra, let \(K\) be a
compact Lie group, and let \(\kappa:K\to A^\times\) be a group
homomorphism. Let \(V\) be an \(A\)-module whose restriction along
\(\kappa\) is smooth and locally finite. This means that every vector
lies in a finite-dimensional smooth \(K\)-subrepresentation. Suppose
that \(\tau\) is a finite-dimensional smooth representation of \(K\)
and that \(\dim_{\mathbb C}\operatorname{Hom}_K(\tau,V)=1\).
For every composition series \(0=V_0\subsetneq\cdots\subsetneq V_r=V\)
of \(A\)-submodules, there is exactly one index \(i\) for which
\(\dim_{\mathbb C}\operatorname{Hom}_K(\tau,V_i/V_{i-1})=1\).
All other factors have multiplicity zero.

**Proof.** Set \(m(S)=\dim_{\mathbb C}\operatorname{Hom}_K(\tau,S)\)
for each \(A\)-submodule \(S\subseteq V\). Inclusions of submodules
induce injections on intertwining spaces, so \(m\) is increasing
and finite. Its values at \(0\) and \(V\) are zero and one. Each
\(V_i\) is smooth and locally finite under \(K\).
By [[node:unitary_shimura.smooth_locally_finite_intertwiner_lifting|compact multiplicity exactness]],
\[
m(V_i)=m(V_{i-1})+
\dim_{\mathbb C}\operatorname{Hom}_K(\tau,V_i/V_{i-1}).
\]
The preceding corollary applied to these identities gives the conclusion.
\(\square\)
