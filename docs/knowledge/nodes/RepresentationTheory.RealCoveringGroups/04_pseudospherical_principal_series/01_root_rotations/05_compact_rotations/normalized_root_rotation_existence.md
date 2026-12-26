---
id: unitary_shimura.normalized_root_rotation_existence
title: Existence and uniqueness of normalized compact root rotations
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.one_parameter_subgroups
- unitary_shimura.normalized_root_homomorphisms
- unitary_shimura.normalized_root_rotations
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Normalization and integration discussion following (4.3), p. 710; equation
      (4.6), p. 711
generality:
  reviewed: true
  prompt: Is the curve constructed from the actual compact differential rather than supplied as a hypothesis?
  verdict: The general theorem constructs a unique actual curve from a tangent vector in the actual differential image. The existing normalized-root-homomorphism predicate supplies that image condition in its stated finite-dimensional ambient scope. No existence of that homomorphism, endpoint membership, or period is inferred.
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootRotationExistence
  declarations:
  - Langlands.RealCoveringGroups.exists_unique_oneParameter_with_projected_generator
  - Langlands.RealCoveringGroups.exists_unique_normalizedRootRotation_of_mem_range
  - Langlands.RealCoveringGroups.exists_unique_normalizedRootRotation
---

# Existence and uniqueness of normalized compact root rotations

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Normalization and integration discussion following (4.3), p. 710; equation (4.6), p. 711. This is an auxiliary existence-and-uniqueness theorem for a given normalized homomorphism and actual finite-kernel compact map. Its differential-range hypotheses remain explicit. ABPTV does not number this constituent separately.

Let $`C`$ and $`G`$ be Hausdorff real Lie groups without boundary, and let
$`i:C\to G`$ be a smooth group homomorphism with finite kernel. Assume that
the real normed model space of $`C`$ is complete, and let
$`Z\in\mathrm{Lie}(G)`$.

**Theorem.** If $`Z`$ belongs to the image of the actual differential $`di_1`$,
there exists a unique smooth curve $`\gamma:\mathbb R\to C`$ such that

$$
\gamma(0)=1,\qquad \gamma(s+t)=\gamma(s)\gamma(t)\quad(s,t\in\mathbb R),
\qquad d(i\circ\gamma)_0(1)=Z.
$$

No completeness assumption on the model space of $`G`$ is needed for this
general statement.

**Corollary.** Suppose additionally that the model space of $`G`$ is complete,
so that its actual tangent Lie algebra is available, and let
$`\varphi:\mathfrak{sl}_2(\mathbb R)\to\mathrm{Lie}(G)`$ be a Lie
homomorphism. Put

$$
J=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad Z=\varphi(J).
$$

If $`Z`$ belongs to the actual differential image, there exists a unique curve
satisfying the existing normalized-root-rotation predicate for $`i`$ and
$`\varphi`$. In particular, in the finite-dimensional ambient scope of the
existing normalized-root-homomorphism predicate, every such homomorphism
determines a unique normalized root rotation. In this last specialization,
$`C`$ is compact as required by that existing predicate, and its smoothness
and differential-image conditions supply the hypotheses just stated.

**Proof.** Choose $`X\in\mathrm{Lie}(C)`$ with $`di_1(X)=Z`$. The one-parameter subgroup theorem gives a smooth one-parameter subgroup with tangent generator $`X`$. The chain rule proves the required equation. Since the kernel of $`i`$ is finite, its actual differential is injective. Any other such curve has the same tangent generator and hence is equal to the constructed curve by one-parameter subgroup uniqueness. $`\square`$

No curve is supplied as a hypothesis. No existence of the normalized root
homomorphism itself is inferred. This theorem does not assert that
$`\gamma(\pi)`$ lies in the inverse image of $`M`$, and does not assert a period
for $`\gamma`$.
