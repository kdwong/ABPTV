---
id: unitary_shimura.prescribed_compact_positive_base
title: The prescribed compact positive base and highest-weight subtraction
kind: proposition
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.compact_root_system_and_base
  - unitary_shimura.root_triangular_decomposition
  - unitary_shimura.highest_weight_vector_existence
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.PrescribedCompactPositiveBase
  declarations:
    - Langlands.RealCoveringGroups.positive_root_set_eq_of_base_height
    - Langlands.RealCoveringGroups.IsHighestWeightVector.sub_weight_mem_closure_of_base_height
verification: {}
---

# The prescribed compact positive base and highest-weight subtraction

Let \(\mathfrak u\) be a finite-dimensional complex Lie algebra and
\(\mathfrak a\) a Cartan subalgebra. Write \(\Phi\) for the nonzero
roots of \((\mathfrak u,\mathfrak a)\), with their original root
functionals. Suppose that these roots index a root pairing \(P\),
and let \(\Delta\) be a base of \(P\). Write
\(\Phi^+=\{\alpha\in\Phi:\Delta.\operatorname{height}(\alpha)>0\}\).
Suppose that \(H_0\in\mathfrak a\) satisfies
\(\alpha(H_0)=\Delta.\operatorname{height}(\alpha)\) for every
\(\alpha\in\Phi\).

**Proposition.** The root functionals with nonzero root space and positive
real evaluation at \(H_0\) are exactly the members of \(\Phi^+\).
Every nonzero root has nonzero real evaluation at \(H_0\). The positive
root subalgebra defined by this evaluation is therefore the sum of the
prescribed positive root spaces.

Suppose, in addition, that the generalized adjoint root spaces are ordinary
weight spaces and that the negative of every root is a root. Let \(V\)
be an irreducible \(\mathfrak u\)-module and let \(v\in V\) be a
highest-weight vector of weight \(\lambda\) for this prescribed positive
subalgebra. For every ordinary weight \(\xi\) of \(V\), the difference
\(\lambda-\xi\) is a finite sum of members of \(\Phi^+\), with
nonnegative integer coefficients.

**Proof.** A nonzero functional with nonzero generalized root space is one
of the original nonzero roots. Its evaluation at \(H_0\) is its integer
height, which is nonzero; positivity is therefore equivalent to positive
height. Substitution in the sum defining the positive root subalgebra gives
the asserted equality of subalgebras. Opposite-root symmetry identifies the
negative subalgebra with a sum of ordinary negative weight spaces. The
triangular sums and the highest-weight subtraction theorem, applied to the
given vector \(v\), give the final assertion. \(\square\)
