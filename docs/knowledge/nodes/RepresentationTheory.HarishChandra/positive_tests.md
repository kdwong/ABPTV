---
id: harish_chandra.positive_tests
title: Ordinary Cartan forms and the positive generators
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- unitary_shimura.positive_root_subalgebras
- harish_chandra.common_eigenform
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.PositiveTests
  declarations:
  - Langlands.HarishChandra.Jacquet.positive_tests
  - Langlands.HarishChandra.Jacquet.cartan_commute
  - Langlands.HarishChandra.Jacquet.cartan_character
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Ordinary Cartan forms and the positive generators

**Lemma.** Let $`\mathfrak t`$ be a Cartan subalgebra of a finite-dimensional complex semisimple algebra $`\mathfrak s`$. A linear map on $`\mathfrak s`$ vanishing on the positive eigenvectors of a grading $`\Delta\in\mathfrak t`$ in $`\mathfrak n^+`$ vanishes on $`\mathfrak n^+`$. In any Lie module the Cartan operators commute. If a nonzero linear form is a simultaneous eigenform for these operators, its eigenvalues form a Lie character of $`\mathfrak t`$.

**Proof.** The positive algebra is the sum of the root spaces on which the real part of the root evaluated at $`\Delta`$ is positive. The Cartan action is semisimple on each such space. The commutation follows from the Cartan algebra being abelian. Evaluating at a vector on which the form takes a nonzero value expresses each eigenvalue as a linear function of the Cartan element. This function is a Lie character by commutativity. $`\square`$
