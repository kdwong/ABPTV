---
id: root_data.root_form_and_positive_definiteness
title: Root Form and Positive Definiteness
kind: theorem
status: admitted
primary_topic: AlgebraicGroups.RootData
topics:
- AlgebraicGroups.RootData
uses:
- root_data.root_pairing
- root_data.weyl_groups
---

# Root Form and Positive Definiteness

For a finite root pairing, there is a canonical Weyl-invariant bilinear form
on the weight space, the **root form**. Over an ordered field it is positive
definite on the span of the roots.

## The Polarization map

**Definition (Mathlib: `RootPairing.Polarization`).** For a finite root pairing
`RootPairing ι R M N` with a fintype on `ι`, the **polarization map** is the
`R`-linear map $`\Phi: M \to N`$ defined by

$$
  \Phi(x) \thickspace=\thickspace \sum_{i : \iota} \langle x,\thinspace \mathrm{coroot}(i) \rangle \cdot \mathrm{coroot}(i),
$$

where the sum ranges over all indices (equivalently, all roots in the finite case).

The polarization map is the algebraic substitute for the map $`x \mapsto \sum_\alpha (x, \alpha^\vee) \alpha^\vee`$ in classical Euclidean root system
theory. It lands in the span of coroots in $`N`$.

## The Root Form

**Definition (Mathlib: `RootPairing.RootForm`).** The **root form** is the bilinear
form $`B: M \times M \to R`$ defined by

$$
  B(x, y) \thickspace=\thickspace \langle y,\thinspace \Phi(x) \rangle \thickspace=\thickspace \sum_{i : \iota} \langle x,\thinspace \mathrm{coroot}(i) \rangle \cdot \langle y,\thinspace \mathrm{coroot}(i) \rangle.
$$

Equivalently, composing the polarization with the original perfect pairing:
$`B(x,y) = \langle y,\Phi(x)\rangle`$.

For a split semisimple Lie algebra in characteristic zero with Cartan
subalgebra $`\mathfrak h`$, the Killing form satisfies

$$
\kappa(H,H')=\sum_{\alpha}\alpha(H)\alpha(H')\qquad(H,H'\in\mathfrak h).
$$

This is the corresponding coroot-side form, which sums evaluations of roots
on the Cartan. It must be distinguished from $`B`$ on the root space.

## Positive semidefiniteness

**Theorem (Mathlib: `rootForm_self_sum_of_squares`).** Suppose that $`R`$ is
an ordered field. For all $`x \in M`$:

$$
  B(x, x) \thickspace=\thickspace \sum_{i : \iota} \langle x,\thinspace \mathrm{coroot}(i) \rangle^2 \thickspace\ge\thickspace 0.
$$

In particular, $`B`$ is **positive semidefinite** on $`M`$. The proof is
immediate from the sum-of-squares formula.

## Weyl invariance

**Theorem (Mathlib: `rootForm_reflection_reflection_apply`).** The root form is
invariant under the Weyl group action:

$$
  B(w \cdot x,\thinspace w \cdot y) \thickspace=\thickspace B(x, y) \qquad \text{for all } w \in W,\thickspace x, y \in M.
$$

Equivalently, the polarization map $`\Phi: M \to N`$ intertwines the $`W`$-actions
on $`M`$ and $`N`$: $`\Phi(w \cdot x) = w \cdot \Phi(x)`$. This follows because the
Weyl group permutes the set of roots, so the sum defining $`\Phi(w \cdot x)`$ is a
rearrangement of the sum defining $`w \cdot \Phi(x)`$.

## Positive definiteness on the root span

**Theorem (Mathlib: `rootForm_pos_of_ne_zero`, `rootForm_restrict_nondegenerate_of_ordered`).**
For a finite crystallographic root pairing over an ordered field, the root form $`B`$
is **positive definite** on the $`R`$-span of the roots:

$$
  B(x, x) > 0 \qquad \text{for all nonzero } x \in \mathrm{span}_R\lbrace\mathrm{root}(i) : i \in \iota\rbrace.
$$

More precisely, `rootForm_restrict_nondegenerate_of_ordered` asserts that the
restriction of $`B`$ to the root span is nondegenerate; together with positive
semidefiniteness this gives positive definiteness on the root span (over ordered
fields where $`B(x,x) = 0 \Rightarrow x = 0`$ from the sum-of-squares).

## Consequences and applications

Over $`\mathbb R`$, the root form gives the span of roots a Euclidean inner product:

1. **W as a Euclidean reflection group.** Since $`B`$ is a $`W`$-invariant
   positive definite form on the root span, $`W`$ embeds into the orthogonal
   group $`O(\mathrm{span}\thinspace \Phi, B) \cong O(r)`$ where $`r = \mathrm{rank}\thinspace \Phi`$.
   This is the geometric realization of the Weyl group as a finite reflection
   group.

2. **Angles and length ratios.** The angles between roots $`\alpha, \beta`$ are
   $`\cos\theta = B(\alpha, \beta) / \sqrt{B(\alpha,\alpha) B(\beta,\beta)}`$,
   and the length ratios $`\Vert\alpha\Vert^2 / \Vert\beta\Vert^2 = B(\alpha,\alpha) / B(\beta,\beta)`$
   recover the classical geometry of the root system.

3. **Connection to the Killing form.** The Cartan formula above follows
   by taking the trace on the Cartan and the one-dimensional root spaces.
   Over $`\mathbb C`$ it is a bilinear identity; it is not a positivity assertion
   on the entire complex Cartan.

## Mathlib references

- `RootPairing.Polarization` — the map $`\Phi: M \to N`$
- `RootPairing.RootForm` — the bilinear form $`B`$
- `rootForm_self_sum_of_squares` — positive semidefiniteness
- `rootForm_reflection_reflection_apply` — Weyl invariance
- `rootForm_pos_of_ne_zero` — positivity on nonzero root-span elements
- `rootForm_restrict_nondegenerate_of_ordered` — nondegeneracy over ordered fields
- `Mathlib.LinearAlgebra.RootSystem.Finite.CanonicalBilinear`
- `Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate`

## Related nodes

- [[node:root_data.root_pairing|Root Pairings]]
- [[node:root_data.weyl_groups|Weyl Groups]]
- [[node:root_data.crystallographic_and_reduced|Crystallographic and Reduced Root Systems]]
