---
id: root_data.positive_cartan_element_of_base
title: A Cartan element for a prescribed simple-root base
kind: proposition
status: staged
primary_topic: AlgebraicGroups.RootData
topics:
  - AlgebraicGroups.RootData
uses: []
lean:
  repository: langlands
  modules:
    - LanglandsLean.AlgebraicGroups.RootData.BaseCartanElement
  declarations:
    - Langlands.RootData.exists_cartan_element_root_eq_height
verification: {}
---

# A Cartan element for a prescribed simple-root base

Let \(\mathfrak h\) be a finite-dimensional complex vector space,
and let \(P\) be a root pairing whose roots are linear functionals
on \(\mathfrak h\). Fix a base \(\Delta\) of \(P\). The height
\(\operatorname{ht}_\Delta(\alpha)\) is the sum of the integer
coefficients of \(\alpha\) in the simple-root expansion. A root is
positive relative to \(\Delta\) when these coefficients are
nonnegative; equivalently its height is positive. The root-pairing
base is the existing usual base, with roots and coroots linearly
independent on its support and every root and coroot a sum of its
simple members with nonnegative integer coefficients, up to sign.

**Proposition.** There exists \(H_0\in\mathfrak h\) such that
every simple root has value one at \(H_0\), and every root satisfies
\[
\alpha(H_0)=\operatorname{ht}_\Delta(\alpha)\in\mathbb Z\setminus\{0\}.
\]
In particular, every root has real nonzero evaluation, and
\[
\alpha\text{ is positive relative to }\Delta
\quad\Longleftrightarrow\quad
\operatorname{Re}\alpha(H_0)>0.
\]
The roots need not span \(\mathfrak h^*\).

**Proof.** Linear independence of the simple roots permits extending
the assignment \(\alpha\mapsto1\) to a complex linear functional
on \(\mathfrak h^*\). Finite-dimensional biduality expresses that
functional as evaluation at an element \(H_0\in\mathfrak h\).
Evaluating each integer simple-root expansion at \(H_0\) gives
exactly its height. Every root is nonzero, and its simple-root
coefficients have one sign; their sum is therefore nonzero. The
assertions about reality and positivity follow. \(\square\)
