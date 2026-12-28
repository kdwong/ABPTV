---
id: harish_chandra.lie_centralizer
title: The Lie centralizer of a subset
kind: definition
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses: []
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.LieCentralizer
  declarations:
  - Langlands.HarishChandra.lieCentralizer
---

# The Lie centralizer of a subset

**Definition.** For a subset $`S`$ of a complex Lie algebra
$`\mathfrak g`$ the centralizer $`\mathfrak z_{\mathfrak g}(S)`$
is the Lie subalgebra of all $`Y`$ such that $`[X,Y]=0`$ for all
$`X\in S`$. Closure under the bracket follows from the Jacobi identity.
