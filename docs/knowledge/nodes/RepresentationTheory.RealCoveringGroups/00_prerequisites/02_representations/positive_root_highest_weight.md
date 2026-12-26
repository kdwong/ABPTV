---
id: unitary_shimura.positive_root_highest_weight
title: Highest-weight vectors for the constructed positive root subalgebra
kind: proposition
status: admitted
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.positive_root_subalgebras
  - unitary_shimura.highest_weight_vector
verification:
  statement: accepted
  proof: accepted
---

# Highest-weight vectors for the constructed positive root subalgebra

Let \(\mathfrak l\) be a complex Lie algebra, let \(V\) be a nonzero
finite-dimensional complex \(\mathfrak l\)-module, and let
\(\mathfrak h\subseteq\mathfrak l\) be nilpotent. For
\(H_0\in\mathfrak h\), use the
[[node:unitary_shimura.positive_root_subalgebras|constructed positive root subalgebra]]
\(\mathfrak n_+(H_0)\), whose root spaces are generalized adjoint
weight spaces.

**Proposition.** There exist \(\lambda\in\mathfrak h^*\) and a
[[node:unitary_shimura.highest_weight_vector|highest-weight vector]]
\(v\) of weight \(\lambda\) relative to
\((\mathfrak h,\mathfrak n_+(H_0))\).

**Proof.** Choose a generalized weight \(\lambda\) maximizing
\(\operatorname{Re}\lambda(H_0)\); the generalized weight set is
finite and nonempty. Engel's theorem for the shifted action supplies
a nonzero ordinary vector \(v\in V_\lambda\).

Let \(X\in\mathfrak l_\alpha\) with
\(\operatorname{Re}\alpha(H_0)>0\), where
\(\mathfrak l_\alpha\) is a generalized root space. The generalized
root-space product gives
\[
Xv\in V^{\mathrm{gen}}_{\lambda+\alpha},
\]
where \(V^{\mathrm{gen}}_\chi\) denotes the simultaneous generalized
weight space. If \(Xv\ne0\), then \(\lambda+\alpha\) is a
generalized weight with strictly larger real evaluation at \(H_0\),
contrary to maximality. Hence \(Xv=0\). Linearity and the definition
of \(\mathfrak n_+(H_0)\) imply
\(\mathfrak n_+(H_0)v=0\). Thus \(v\) has precisely the usual
highest-weight-vector properties. \(\square\)

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PositiveRootHighestWeight.lean#L28) contains the formal proof of this independent result.
