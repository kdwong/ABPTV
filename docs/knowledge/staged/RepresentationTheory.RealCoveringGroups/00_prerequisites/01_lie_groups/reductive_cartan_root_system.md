---
id: unitary_shimura.reductive_cartan_root_system
title: Roots and coroots of the original reductive Cartan
kind: proposition
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.ambient_cartan_root_normalization
verification: {}
---

# Roots and coroots of the original reductive Cartan

Let \(F\) be a field of characteristic zero, let \(\mathfrak l\)
be a finite-dimensional Lie algebra over \(F\) with central radical,
and let \(\mathfrak a\) be a splitting Cartan. Put
\(\mathfrak d=[\mathfrak l,\mathfrak l]\) and
\(\mathfrak a_d=\mathfrak a\cap\mathfrak d\), retaining the actual
ideal inclusion. Let \(V\) be a vector space with a specified linear
isomorphism \(e:V\to\mathfrak a\), and let \(S\subseteq V^*\)
be the original set of root functionals in these coordinates.

**Proposition.** Restriction gives a bijection from the nonzero roots
of \(\mathfrak a\) to those of \(\mathfrak a_d\). Restriction
also gives a linear isomorphism from \(\operatorname{span}_F S\)
to \(\mathfrak a_d^*\). Transport of the canonical root system
of \(\mathfrak d\) gives a reduced crystallographic root system
whose indices are the original roots, whose root vectors are the
original elements of \(S\), and whose coroots act by evaluation
at the original derived coroot vectors.

**Proof.** The original Cartan is the direct sum of the center and
its intersection with the derived ideal. Every nonzero root vanishes
on the center. Restriction is therefore injective on roots and their
span. A derived root extends by zero on the center, proving
surjectivity. The derived Killing form is nondegenerate, so its
canonical root system is defined. Transport along these two
isomorphisms gives the stated root system and coroot evaluation
identity. \(\square\)
