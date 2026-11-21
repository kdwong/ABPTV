---
id: unitary_shimura.reductive_fundamental_cartan_conjugacy
title: Fundamental Cartan conjugacy in the original reductive group
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.compact_differential_derived_ideal
  - unitary_shimura.compact_adjoint_conjugacy
verification: {}
---

# Fundamental Cartan conjugacy in the original reductive group

Let \(G\) be a real Lie group with a smooth involution \(\theta\),
compact fixed subgroup \(K\), and a faithful smooth finite-dimensional
linear representation. Suppose that \(\mathfrak g=\operatorname{Lie}G\)
is reductive, that \(d\theta\) negates its center, and that the
restriction of \(d\theta\) to \([\mathfrak g,\mathfrak g]\) is a
Cartan involution. Let \(\mathfrak h_1,\mathfrak h_2\) be Cartan
subalgebras whose fixed parts are maximal abelian in \(\mathfrak k\).

**Theorem.** There exists \(k\in K^0\) such that
\(\operatorname{Ad}(k)\mathfrak h_1=\mathfrak h_2\).

**Proof.** The fixed algebra \(\mathfrak k\) lies in the original
derived ideal. The restriction of the ambient Killing form to that ideal
is its intrinsic Killing form, so minus the ambient Killing form is
positive definite on \(\mathfrak k\). It is invariant under the
original adjoint action. The compact adjoint conjugacy theorem therefore
provides \(k\in K^0\) carrying
\(\mathfrak h_1\cap\mathfrak k\) onto
\(\mathfrak h_2\cap\mathfrak k\).

The centralizer of each of these fixed parts in the derived ideal is
the corresponding derived Cartan. Adding the original center shows
that its centralizer in \(\mathfrak g\) is the original whole Cartan.
Taking centralizers in the preceding adjoint equality gives the result.
All adjoint actions and conjugating elements belong to the original
group. \(\square\)

**Formal proof status.** Draft only; verification is deferred.
