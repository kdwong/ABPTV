---
id: harish_chandra.admissible_commutant
title: Schur's lemma in the presence of an admissible compact action
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.finite_multiplicity
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.AdmissibleCommutant
  declarations:
  - Langlands.HarishChandra.scalar_of_admissible
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Schur's lemma in the presence of an admissible compact action

Let $`V`$ carry a rational admissible action of the reductive group
$`K`$ and a simple complex representation of a monoid $`D`$ whose
operators include the action of $`K`$.

**Lemma.** Every endomorphism commuting with $`D`$ is scalar.

**Proof.** Fix a nonzero finite dimensional compact submodule $`U`$.
Composition with the given endomorphism acts on the nonzero
finite dimensional space $`\mathrm{Hom}_K(U,V)`$. Choose a
nonzero eigenvector there. Its image lies in a nonzero eigenspace
of the endomorphism on $`V`$. This eigenspace is a subrepresentation
for $`D`$ and therefore equals $`V`$. $`\square`$
