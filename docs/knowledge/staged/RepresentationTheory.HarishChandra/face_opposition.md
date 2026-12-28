---
id: harish_chandra.face_opposition
title: Opposition is constant on a face of the relative arrangement
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.relative_centralizers
- harish_chandra.graded_opposition
- harish_chandra.opposite_graph
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.FaceOpposition
  declarations:
  - Langlands.HarishChandra.Parabolic.HasRelativeWeights.face_opposition
---

# Opposition is constant on a face of the relative arrangement

## Statement

Let $`D`$ be a real linear family of elements of $`\mathfrak g`$ with simultaneous eigenvectors spanning $`\mathfrak g`$ and all nonzero weights on the lines of a family of real linear forms $`\gamma_i`$. Suppose that $`D(x)`$ and $`D(y)`$ are images of $`a`$ and $`b`$ in a fixed Levi algebra. Assume that each pair $`\gamma_i(x),\gamma_i(y)`$ consists of two zeros or has strictly positive product. If a pair of splittings is opposite for $`a`$ and $`b`$ is fixed by the compact Levi, it is also opposite for $`b`$.

## Proof

**Proof.** The simultaneous eigenspaces give identical centralizers and identical positive summands for $`D(x)`$ and $`D(y)`$. Applying the same observation to $`-x,-y`$ identifies the two negative summands. Hence $`b`$ is central in the Levi algebra, and both graphs of the Levi projections have the required descriptions for $`b`$ and $`-b`$. Since $`D(y)`$ is diagonalizable with real spectrum, the criterion for opposite graded splittings applies. $`\square`$
