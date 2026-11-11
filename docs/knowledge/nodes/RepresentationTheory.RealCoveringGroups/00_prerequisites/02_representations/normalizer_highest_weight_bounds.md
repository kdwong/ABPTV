---
id: unitary_shimura.normalizer_highest_weight_bounds
title: Highest-weight bounds from the actual normalizer reflections
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.cartan_normalizer_action
  - unitary_shimura.highest_weight_spectral_comparison
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerHighestWeightBounds
  declarations:
    - Langlands.RealCoveringGroups.weight_norm_le_iff_highestWeight_le_of_normalizer_reflections
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Highest-weight bounds from the actual normalizer reflections

Retain the original group, representation, complex Cartan
\(\mathfrak a\), normalizing subgroup \(N\), and finite invariant
set \(D\) of the
[[node:unitary_shimura.cartan_normalizer_action|actual normalizer theorem]].
Suppose also that \(-D=D\). Let \(J\) be an index set and let
\(\alpha_j\in\mathfrak a^*\), for \(j\in J\), be the prescribed
positive-root functionals. Suppose that
\(\lambda\in\mathfrak a^*\) is an ordinary weight and every
ordinary weight \(\xi\) satisfies
\[
\lambda-\xi\in\sum_j\mathbb Z_{\geq0}\alpha_j.
\]
Suppose that every ordinary weight is real-valued on \(D\).
For each \(j\), assume there are \(s_j\in N\) and
\(r_j\in\mathfrak a\) such that
\[
e(s_j)H=H-\operatorname{Re}\alpha_j(H)r_j\qquad(H\in D).
\]
Finally, suppose that a real linear functional \(q\) satisfies
\(q(r_j)>0\) for every \(j\).

**Proposition.** For every real \(k\), the inequalities
\[
|\xi(H)|\leq k\qquad(H\in D,\ \xi\text{ an ordinary weight})
\]
are equivalent to
\[
\operatorname{Re}\lambda(H)\leq k\qquad(H\in D).
\]

**Proof.** The actual normalizer theorem carries each \(H\in D\)
to \(Y\in D\) satisfying
\(\operatorname{Re}\alpha_j(Y)\geq0\) for every \(j\), while
preserving each weight evaluation after replacing its weight by
another ordinary weight. Subtraction from \(\lambda\) therefore
gives \(\operatorname{Re}\xi(H)\leq k\).
Apply the same argument to \(-H\) to obtain the lower bound.
Real-valuedness on \(D\) turns these two bounds into the asserted
absolute-value bound. Conversely, \(\lambda\) is an ordinary weight,
so its real-part inequalities follow from its norm bounds.
\(\square\)

The ordinary weight spaces and all normalizer actions in this statement
come from the original differentiated representation. For the full
compact-type criterion, the positive-root functionals, reflection
representatives, and positive functional must still be supplied by
the prescribed compact-root geometry.
