---
id: unitary_shimura.type_a_real_simple_root_lie_intertwiner
title: Original simple-root Lie intertwining at positive real parameters
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_real_compact_rank_one_kernel
- unitary_shimura.linear_pseudospherical_criteria
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSimpleRootIntegralIntertwiner
  declarations:
  - Langlands.RealCoveringGroups.exists_original_simple_root_real_integral_lie_intertwiner
verification:
  alignment: pending
---

# Original simple-root Lie intertwining at positive real parameters

**Proposition.** Under the normalized simple-root hypotheses of the [[node:unitary_shimura.linear_pseudospherical_criteria|original principal-series comparison]], let $s_\alpha$ denote the reflection in the selected simple root $\alpha$, and suppose the value $s=\nu(H_\alpha)$ of the inducing parameter on its coroot is strictly positive and real. The compact integral with kernel $\sin(t)^{s-1}$ intertwines the full complexified Lie algebra actions on the scalar principal series with parameters $\nu$ and $s_\alpha\nu$. Its multiplier on the spherical vectors normalized by evaluation at the identity is $J(s-1)=\int_0^\pi\sin(t)^{s-1}\,dt>0$.

**Proof.** The reflected Cartan exponent is $1-s$, and the Cartan and upper-root formulas give the corresponding identity evaluations. The other positive-root derivatives vanish pointwise on the rotation orbit. On the kernel of $\alpha$ in the Cartan subalgebra, the rotation fixes the Cartan direction and the two inducing differentials agree. The Cartan and all positive-root evaluations therefore agree under the compact integral. The Borel intertwining criterion and the tangent sum of the inducing and compact subgroups give equivariance for the full complexified Lie algebra. Evaluation on the constant function in the compact realization gives the stated multiplier. $\square$
