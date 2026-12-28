---
id: unitary_shimura.factorization_by_walls
title: A factorization of the long map by rank-one inductions
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.tempered_standard_system
- unitary_shimura.weyl_gallery
- unitary_shimura.weyl_inductions
- unitary_shimura.regular_long_quotient
- harish_chandra.induced_at_wall
- harish_chandra.harish_chandra_equiv
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.FactorizationByWalls
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.factorization_by_walls
---

# A factorization of the long map by rank-one inductions

**Theorem.** Use the normalized algebraic inductions of the
tempered standard system theorem. At each chamber $`i`$ fix a
compact element $`k_i`$, and let $`U_i`$ be the normalized induction
with the parabolic and the Levi embedding conjugated by $`k_i`$.
In every chamber the family is generically simple on each line
parallel to the grading direction. There is a coherent rational
normalization in the common compact
realization and a minimal gallery $`Q_0,\ldots,Q_n`$ from the
initial to the opposite chamber with the following properties.

* The gallery is the sequence of admissible partial products of
  a length-additive factorization of the relative longest element.
  The inversion set of each factor consists precisely of the
  transported roots at the wall being crossed.
* All the $`U_i`$ are Harish-Chandra modules. The changes of
  realization $`a_i`$ are characterized by evaluation after
  application of $`k_i^{-1}`$. On the original compact realization
  each adjacent normalized operator is the induction of the
  nonzero regular value in the corresponding wall Levi.
* Transported by the $`a_i`$, their ordered composition is the
  long map. Any choice of nonzero regular values for these factors
  has nonzero product, with kernel the radical of $`U_{Q_0}`$ and
  image the irreducible socle of $`U_{Q_n}`$. The product realizes
  the universal simple quotient and spans the space of maps
  between the two extremes.

**Proof.** Construct the rational system by the tempered standard
system theorem. Choose a minimal Weyl gallery to the opposite
chamber and use the formula for each single-wall inversion set.
At each adjacency apply the induction-in-stages assertion of the
same theorem. The conjugation formula gives the isomorphisms $`a_i`$
and transfers the product identity. The inversion set of the final
representative consists of all positive roots outside the Levi.
Apply the theorem on independently normalized regular factors to
the transported product. $`\square`$
