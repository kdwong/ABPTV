---
id: unitary_shimura.prescribed_compact_highest_weight_bounds
title: Prescribed-base highest-weight bounds in the actual compact group
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.prescribed_compact_positive_base
  - unitary_shimura.actual_compact_cartan_normalizer
  - unitary_shimura.compact_root_reflection
  - unitary_shimura.normalizer_highest_weight_bounds
  - unitary_shimura.compact_cartan_root_reality
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.PrescribedCompactHighestWeightBounds
  declarations:
    - Langlands.RealCoveringGroups.im_root_on_imaginary_cartan_eq_zero
    - Langlands.RealCoveringGroups.weight_norm_le_iff_prescribed_highestWeight_le
verification: {}
---

# Prescribed-base highest-weight bounds in the actual compact group

Let $`K`$ be a connected finite-dimensional real Lie group admitting
a smooth homomorphism with finite kernel into the unit group of a real
Banach algebra. Suppose that the actual Lie algebra of $`K`$ is identified
with the fixed algebra of a Cartan involution in a finite-dimensional real
semisimple Lie algebra. Let $`\mathfrak a`$ be the complexification of
the inverse image of a fundamental Cartan with self-centralizing fixed
part. Fix a base $`\Delta`$ of the root system on the original roots
of $`\mathfrak a`$, and an element $`H_0`$ whose root evaluations are
their integer heights. Denote by $`\mathfrak n^+`$ the sum of the
corresponding positive root spaces.

Let $`\rho`$ be a smooth finite-dimensional irreducible complex
representation of $`K`$. Let $`v`$ be a usual highest-weight vector
of weight $`\lambda`$ relative to
$`(\mathfrak a,\mathfrak n^+)`$. Write $`\Omega`$ for the ordinary
weights of the actual complexified differential.

**Theorem.** Let $`D\subseteq\mathfrak a`$ be finite, closed under
negation, and invariant under the actual normalizer of $`\mathfrak a`$
in $`K`$. Suppose that every element of $`D`$ has zero real part
relative to the original real Lie algebra and that
$`\xi(X)\in\mathbb R`$ for every $`\xi\in\Omega`$ and every
$`X\in D`$. For every $`c\in\mathbb R`$,

$$
\bigl(|\xi(X)|\leq c\text{ for all }X\in D,\space\xi\in\Omega\bigr)
\quad\Longleftrightarrow\quad
\bigl(\lambda(X)\leq c\text{ for all }X\in D\bigr).
$$

**Proof.** The negative invariant ambient Killing form makes every
adjoint root purely imaginary on the real Cartan. Every root is therefore
real on the imaginary directions in $`D`$. For each prescribed positive
root, the compact-root reflection theorem supplies an actual normalizer
representative. The compatible element $`H_0`$ supplies one real linear
functional positive on all its coroots. The prescribed-base subtraction
theorem applies to the given vector $`v`$. The normalizer highest-weight
bound theorem now gives the equivalence. $`\square`$
