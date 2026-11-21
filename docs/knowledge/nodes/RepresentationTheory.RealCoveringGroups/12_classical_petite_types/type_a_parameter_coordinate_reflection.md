---
id: unitary_shimura.type_a_parameter_coordinate_reflection
title: The rank-one reflection on the type A inducing coordinates
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_casimir_induction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASphericalParameterReflection
  declarations:
  - Langlands.RealCoveringGroups.typeAMatrixParameter_coroot
  - Langlands.RealCoveringGroups.typeAMatrixParameter_coordinateReflection
verification:
  alignment: pending
---

# The rank-one reflection on the type A inducing coordinates

**Proposition.** Let $J$ be finite. A real parameter
$(\lambda_k)_{k\in J}$ determines the linear form
$\nu_\lambda(x)=\sum_k\lambda_k x_k$, viewed as complex valued.
For distinct $i,j$ let $h=e_i-e_j$ and let
$\alpha(x)=x_i-x_j$. Then $\nu_\lambda(h)=\lambda_i-\lambda_j$
and
$$
\nu_\lambda-\nu_\lambda(h)\alpha
=\nu_{\lambda\circ(i\,j)}.
$$

**Proof.** The first assertion is evaluation on the two coordinate
vectors. The coefficient of $x_i$ in the reflected form is
$\lambda_i-(\lambda_i-\lambda_j)=\lambda_j$, and that of $x_j$
is $\lambda_j+(\lambda_i-\lambda_j)=\lambda_i$. For every other
coordinate $\alpha$ has coefficient zero. $\square$
