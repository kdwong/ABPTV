---
id: unitary_shimura.cartan_arrangement
title: The chamber family from the real Cartan refinements
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- harish_chandra.relative_levi_exists
- unitary_shimura.centralizer_arrangement
- unitary_shimura.central_split_coordinates
- unitary_shimura.inducing_weights
- unitary_shimura.relative_occurrence
- unitary_shimura.inducing_family
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanArrangement
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.arrangement
---

# The chamber family from the real Cartan refinements

**Theorem.** Let $`P,\bar P`$ be opposite parabolics of degree
$`a`$ with compatible Cartan refinements in opposite coordinates
and the same minimal nilradical spans as the restricted Iwasawa
coordinates. Suppose both Lie algebras of induction are reductive,
the compact stabilizer of the grading is the compact Levi, and
the compact real Levi subgroup is Zariski dense and lies in
the given compact real form. Assume the minimal grading and
Cartan involution hypotheses, a conjugate-linear Lie involution
fixing the real split directions and the chosen real compact
infinitesimal directions, which span the compact Lie algebra
over $`\mathbb C`$. Let $`\xi`$ be the Killing dual of $`a`$.

There are initial and final chambers, and a family of parabolics
on Lie subalgebras of the ambient algebra, each graded by every
point of its chamber. The end parabolics are opposite of degree
$`a`$. Every chamber has an opposite. At each adjacent inclusion
the family admits a wall Levi with its specified parameter form.

**Proof.** The metric identity gives strict positivity of $`\xi`$
off the Levi and identifies its inducing direction with $`a`$.
The weight theorem and occurrence proposition identify the
whole relative arrangement. The inducing directions lie in the
fixed centre of the Levi and their complex span contains its
negative centre. The compact fixed-algebra condition follows
from the minimal grading. For every relative hyperplane, the
centralizer pair theorem now supplies its Levi pair with the full
compact Lie intersection. Normalize the forms at $`\xi`$ and
apply the construction of all chamber splittings and wall
crossings from the centralizers. $`\square`$
