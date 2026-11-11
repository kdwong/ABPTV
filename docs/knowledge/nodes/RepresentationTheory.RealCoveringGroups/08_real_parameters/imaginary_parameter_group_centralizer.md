---
id: unitary_shimura.imaginary_parameter_group_centralizer
title: The Group Centralizer of the Imaginary Parameter
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.imaginary_parameter_centralizer
- unitary_shimura.lie_group_exponential
- unitary_shimura.long_root_compact_adjoint
- affine_group_schemes.real_points_linear_representation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryParameterGroupCentralizer
  declarations:
  - Langlands.RealCoveringGroups.mem_centralizer_exp_line_iff
  - Langlands.RealCoveringGroups.subgroupTangentSet_centralizer_exp_line
  - Langlands.RealCoveringGroups.imaginaryParameterGroupCentralizer
  - Langlands.RealCoveringGroups.subgroupTangentSet_imaginaryParameterGroupCentralizer
  - Langlands.RealCoveringGroups.subgroupTangentSet_imaginaryParameterGroupCentralizer_realPoints
verification:
  statement: accepted
  proof: accepted
  alignment: pending
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Proof of Proposition 8.1, pp. 724–726
---

# The Group Centralizer of the Imaginary Parameter

Let \(G\) be a finite-dimensional real Lie group with Lie algebra
\(\mathfrak g\). For \(Z\in\mathfrak g\), let \(C_Z\) be the centralizer
in \(G\) of \(\{\exp(tZ):t\in\mathbb R\}\). By the ambient tangent set
at the identity of a subgroup we mean the velocities at zero of ambient
curves through the identity whose images lie in the subgroup.

**Proposition.** An element \(g\) belongs to \(C_Z\) if and only if
\(\operatorname{Ad}(g)Z=Z\). If \(G\) admits a faithful smooth
representation into the units of a real Banach algebra, the ambient
tangent set of \(C_Z\) is \(\{X\in\mathfrak g:[Z,X]=0\}\).

**Proof.** Conjugation transports \(\exp(tZ)\) to
\(\exp(t\operatorname{Ad}(g)Z)\). Equality of the two curves implies equality
of their derivatives at zero. Conversely, equality of the generators gives
equality of the curves. Let \(r\) be the faithful representation. If
\(\gamma\) is a curve in \(C_Z\) with velocity \(X\) at the identity,
then \(r(\gamma(t))\) commutes with \(dr(Z)\). Differentiation at zero
gives \([dr(X),dr(Z)]=0\). The differential is injective because the
kernel is trivial. Thus \([Z,X]=0\). Conversely, if the bracket vanishes,
the two generators commute in the faithful representation and hence so do
their exponentials. The curve \(t\mapsto\exp(tX)\) belongs to \(C_Z\).
\(\square\)

**Corollary.** For the original real-point group of a smooth affine real
algebraic group with semisimple Lie algebra, take \(Z=H_\nu\), the
[[node:unitary_shimura.imaginary_parameter_centralizer|Killing-form dual of the imaginary part]]
relative to a splitting Cartan. The ambient tangent set of \(C_{H_\nu}\)
is the Lie centralizer of \(H_\nu\).

**Proof.** The real-point group admits a faithful continuous matrix
representation. A continuous homomorphism between finite-dimensional real
Lie groups is smooth. Apply the proposition. \(\square\)

The identification with the algebraic standard Levi subgroup and its
simple factors is a separate assertion.
