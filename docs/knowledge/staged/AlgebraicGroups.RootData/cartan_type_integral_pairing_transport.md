---
id: root_data.cartan_type_integral_pairing_transport
title: Cartan type under integral pairing transport
kind: proposition
status: staged
primary_topic: AlgebraicGroups.RootData
topics:
  - AlgebraicGroups.RootData
uses:
  - root_data.irreducible_root_system_classification
lean:
  repository: langlands
  modules:
    - LanglandsLean.AlgebraicGroups.RootData.CartanTypeIntegralPairingTransport
  declarations:
    - Langlands.RootData.exists_base_hasCartanType_of_pairingIn_eq
verification: {}
---

# Cartan type under integral pairing transport

Let $`P,Q`$ be finite reduced crystallographic root systems over fields
$`R,S`$ of characteristic zero, respectively. Let $`f`$ be a bijection
of their root indices satisfying

$$
\langle\alpha_i,\alpha_j^\vee\rangle_P
=\langle\alpha_{f(i)},\alpha_{f(j)}^\vee\rangle_Q
\quad\text{as integers, for all }i,j.
$$

**Proposition.** Let $`t`$ be a finite Dynkin type, and let $`\Delta`$
be a base of $`P`$ of Cartan type $`t`$. There exists a base of
$`Q`$ whose support is $`f(\Delta)`$ and whose Cartan type is $`t`$.
The two bases have the same integral Cartan matrix under the prescribed
bijection of their supports.

**Proof.** The Cartan matrix of the finite Dynkin type $`t`$ has nonzero
determinant. Since $`\Delta`$ has type $`t`$, the integral Cartan
matrix of $`\Delta`$ also has nonzero determinant. Its rows and columns therefore remain linearly independent
over every characteristic-zero field. Evaluating the transported simple
roots on the transported simple coroots, and conversely, proves independence
of both transported families.

For every root of $`P`$, either the root or its negative is a sum of
simple roots with nonnegative integral coefficients. Pairing with all
coroots gives an identity of integral coordinate vectors. The coordinate
maps from the integers into $`R`$ and $`S`$ are injective, so the same
integral identity holds for the corresponding roots of $`Q`$. The map
which evaluates a target weight on all target coroots is injective,
because the coroots span and the original pairing is perfect. The target
root therefore has the same nonnegative integral expression. The same
argument with roots and coroots interchanged gives the coroot assertion.
These are exactly the defining properties of a base. The Cartan-matrix
and Cartan-type assertions now follow from the given pairing identities.
$`\square`$
