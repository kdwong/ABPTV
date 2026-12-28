---
id: unitary_shimura.one_parameter_subgroups
title: Existence and uniqueness of smooth one-parameter subgroups
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses: []
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Integration paragraph following (4.3), p. 710; exponential formula (4.6), p. 711
generality:
  reviewed: true
  prompt: Are all hypotheses and proper constituent restrictions explicit, without assuming the desired normalized
    root family?
  verdict: The statement retains its exact stated scope and is not a witness for the full reductive root-rotation
    theorem.
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.SmoothOneParameterSubgroups
  declarations:
  - Langlands.RealCoveringGroups.smooth_oneParameter_eq_of_mfderiv_eq
  - Langlands.RealCoveringGroups.exists_unique_smooth_oneParameter
  - Langlands.RealCoveringGroups.injective_mfderiv_of_discrete_ker
  - Langlands.RealCoveringGroups.injective_mfderiv_of_finite_ker
---

# Existence and uniqueness of smooth one-parameter subgroups

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Integration paragraph following (4.3), p. 710; exponential formula (4.6), p. 711. This general existence-and-uniqueness theorem is standard Lie-group background used in those passages. ABPTV does not state it as a separately numbered theorem.

Let $`G`$ be a Hausdorff real Lie group without boundary, with complete real normed model space. For $`X\in\mathrm{Lie}(G)`$, use its actual left-invariant vector field.

**Theorem.** There exists a unique smooth curve $`\gamma:\mathbb R\to G`$ such that

$$
\gamma(0)=1,\qquad\gamma(s+t)=\gamma(s)\gamma(t)\quad(s,t\in\mathbb R),\qquad d\gamma_0(1)=X.
$$

Any two smooth one-parameter subgroups with equal actual tangent generators are equal.

**Proof.** Local integral-curve existence supplies a curve at the identity. Left translation supplies curves on a common time interval at every point. The uniform-time integral-curve theorem gives a global curve. Uniqueness of integral curves gives the group law. Smoothness follows by writing the actual integral-curve equation in each chart and applying regularity of ordinary differential equations for every finite order. Every given smooth one-parameter subgroup solves this same left-invariant equation, so uniqueness applies. $`\square`$

No exponential or chosen curve is assumed. This theorem does not construct a rank-one Lie homomorphism or prove its periods.

**Corollary.** Let $`D`$ be a second Hausdorff real Lie group without boundary,
and let $`f:G\to D`$ be a smooth group homomorphism. If the actual kernel of
$`f`$, with its subgroup topology, is discrete, then its actual differential
$`df_1`$ is injective. In particular, this conclusion holds if the kernel is
finite. Completeness is required for the model space of $`G`$; no completeness
assumption on the model space of $`D`$ is needed for this corollary.

**Proof.** Suppose that $`df_1(X)=0`$. Construct the preceding one-parameter
subgroup $`\gamma`$ with tangent generator $`X`$. The subgroup $`f\circ\gamma`$
has tangent generator zero, so uniqueness identifies it with the constant
subgroup at the identity. Thus $`\gamma`$ takes its values in the actual kernel
of $`f`$. Its continuity and the connectedness of $`\mathbb R`$ imply that it is
constant, since that kernel is discrete. Therefore $`X=d\gamma_0(1)=0`$.
The differential, being linear, is consequently injective. A finite subspace
of a Hausdorff space is discrete, which proves the final assertion. $`\square`$
