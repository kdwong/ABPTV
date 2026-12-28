---
id: unitary_shimura.spherical_unitarity_detection
title: Detection of Spherical Unitarity for Classical Linear Groups
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.pseudospherical_types
- unitary_shimura.distinguished_unitarity_criterion
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Definition 13.11, p. 738, and Theorem 13.23, p. 741
generality:
  reviewed: true
  prompt: "Is the external detection theorem confined to the classical linear spherical setting in which it is invoked?"
  verdict: "Yes. It concerns spherical Hermitian representations at real infinitesimal character. No detection theorem for all nonlinear groups is asserted."
tags:
- unitary-shimura
- abptv
---

# Detection of Spherical Unitarity for Classical Linear Groups

**Admitted theorem.** The owner explicitly requested on 20 November 2026
that [Theorem 13.23](https://doi.org/10.1090/S0894-0347-06-00530-3) be admitted. The deduction of
[[node:unitary_shimura.classical_real_inclusion|Theorem 13.24]] therefore
uses its statement as the named hypothesis `h13_23`, expressed by the
existing `DetectsSphericalUnitarity` predicate. No Lean proof of this
detection theorem is claimed. The assertion remains distinct from the
proved deductions that use it.

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), [Definition 13.11](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 738, and [Theorem 13.23](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 741. The definition specifies what it means for compact types to detect unitarity. The theorem is the detection result for classical linear groups, attributed in ABPTV to [Ba1].

Let $`H`$ be a classical linear split real reductive group, with maximal
compact subgroup $`K_H`$, split Cartan Lie algebra $`\mathfrak a_H`$,
and a positive root system. Let $`J_H(\lambda)`$ denote the irreducible
spherical composition factor of its normalized spherical principal
series. Let $`\Sigma_{K_H}(H,1)`$ be the irreducible
[[node:unitary_shimura.pseudospherical_types|petite compact types]] whose
restriction to the compact part of the split Cartan contains the trivial
character.

**Definition.** A family $`\Sigma`$ of irreducible $`K_H`$-representations
**detects spherical unitarity at real infinitesimal character** if, for
every real dominant parameter $`\lambda`$ such that $`J_H(\lambda)`$
is Hermitian, the form normalized to be positive on its spherical line is
positive definite on the whole representation if and only if it is
positive semidefinite on all isotypic components indexed by $`\Sigma`$.

**Theorem (Barbasch; [ABPTV, Theorem 13.23](https://doi.org/10.1090/S0894-0347-06-00530-3)).** For a classical linear
group $`H`$, the family $`\Sigma_{K_H}(H,1)`$ detects spherical unitarity
at real infinitesimal character. Equivalently, for every real dominant
$`\lambda`$ for which $`J_H(\lambda)`$ is Hermitian,

$$
J_H(\lambda)\text{ is unitarizable}
\quad\Longleftrightarrow\quad
T(w_0,\mu,1,\lambda)\text{ is positive semidefinite for every }
\mu\in\Sigma_{K_H}(H,1).
$$

Here the operators and their relation to the actual irreducible factor
are those of the
[[node:unitary_shimura.distinguished_unitarity_criterion|long-intertwiner criterion]].

**Use in Section 12.** The owner requested on 20 November 2026 that this
be the sole admitted detection theorem for Lemmas 12.1, 12.4, 12.7, and
12.9. Their detection assertions are to be deduced by the
[[node:unitary_shimura.spherical_petite_detection_reduction|common family comparison]],
using the original form identifications, ordinary-operator naturality,
and equality of irreducible Weyl supports. These comparisons remain
explicit proof obligations for each application. The four detection
assertions are not separately admitted, and are not used to prove this
admitted theorem. Inclusion of a displayed family in the full petite
family is insufficient for the required implication.

ABPTV attributes
[ABPTV, Theorem 13.23](https://doi.org/10.1090/S0894-0347-06-00530-3) to Barbasch's *Spherical unitary dual of split classical
groups*, cited as [Ba1] in that paper. The implication from unitarity to
the displayed positivity is immediate from restriction of an invariant
positive form. The converse is the substantive external theorem; it is
not proved by the rank-one operator comparison.

**Remark.** Detection is a statement about every Hermitian spherical
representation in the specified class. Positivity on finitely many
compact types in a single representation does not establish detection.
