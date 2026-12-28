---
id: unitary_shimura.finite_representation_highest_weight
title: Highest weights of the actual differentiated finite representation
kind: proposition
status: admitted
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.finite_representation_irreducibility
  - unitary_shimura.differentiated_finite_representation
  - unitary_shimura.highest_weight_vector
  - unitary_shimura.highest_weight_vector_existence
verification:
  statement: accepted
  proof: accepted
---

# Highest weights of the actual differentiated finite representation

Let $`K`$ be a connected finite-dimensional real Lie group, and let
$`\rho`$ be a smooth irreducible finite-dimensional complex
representation on $`V`$. Put
$`\mathfrak l=\mathrm{Lie}(K)_{\mathbb C}`$, acting on the
original space $`V`$ by the actual complexified orbit differential.
For a nilpotent Lie subalgebra $`\mathfrak h`$, use ordinary weight
spaces for both this action and its adjoint action on $`\mathfrak l`$.

**Proposition.** Let $`\mathfrak n_-`$, $`\mathfrak n_+`$, and
$`\mathfrak b`$ be Lie subalgebras satisfying

$$
\mathfrak l=\mathfrak n_-+\mathfrak b,
\qquad \mathfrak b=\mathfrak h+\mathfrak n_+.
$$

Suppose that a family $`(\alpha_j)_{j\in J}\subseteq\mathfrak h^*`$
and an element $`H_0\in\mathfrak h`$ satisfy

$$
\mathfrak n_+\subseteq\sum_j\mathfrak l_{\alpha_j},\qquad
\mathfrak n_-\subseteq\sum_j\mathfrak l_{-\alpha_j},\qquad
\mathrm{Re}\alpha_j(H_0)>0\quad(j\in J).
$$

Then the original representation has a
[[node:unitary_shimura.highest_weight_vector|highest-weight vector]]
$`v`$ of some weight $`\lambda`$, and every ordinary weight $`\xi`$
of its actual differentiated action satisfies

$$
\lambda-\xi\in\mathbb Z_{\ge0}\lbrace\alpha_j:j\in J\rbrace.
$$

**Proof.** The [[node:unitary_shimura.finite_representation_irreducibility|actual differentiated action is irreducible]].
Its vector space is the original nonzero finite-dimensional $`V`$.
The [[node:unitary_shimura.highest_weight_vector_existence|highest-weight-vector existence theorem]]
therefore supplies $`\lambda`$ and $`v`$ with the usual nonzero,
Cartan-weight, and positive-annihilation conditions. The subtraction
corollary of that theorem applies to the displayed triangular sums
and negative weight spaces, proving the assertion for every ordinary
weight. No independently supplied infinitesimal action or weight
subtraction hypothesis is used. $`\square`$

The earlier Lean edition contains the proof in [`FiniteRepresentationHighestWeight.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/FiniteRepresentationHighestWeight.lean#L38).
