---
id: unitary_shimura.composition_factor_multiplicity_one
title: A composition factor of multiplicity one
kind: lemma
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses: []
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedConstituent
  declarations:
  - Langlands.RealCoveringGroups.existsUnique_compositionSeries_step
  - Langlands.RealCoveringGroups.exists_factor_of_multiplicity_one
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
