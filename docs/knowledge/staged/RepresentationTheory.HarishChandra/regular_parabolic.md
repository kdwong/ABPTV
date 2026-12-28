---
id: harish_chandra.regular_parabolic
title: Parabolic splittings at regular parameters
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.exist_graded_opposite
- harish_chandra.relative_centralizers
- harish_chandra.opposite_graph
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RegularParabolic
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting.compact_intersection
  - Langlands.HarishChandra.Parabolic.HasRelativeWeights.regular_parabolic
---

# Parabolic splittings at regular parameters

**Proposition.** Let $`e:(\mathfrak m,H)\hookrightarrow (\mathfrak g,K)`$ be an embedding of pairs and let $`J:V\to \mathfrak m`$ take values in the $`H`$-fixed centre. Suppose
the relative weights of $`D=e\circ J`$ lie on the lines of
$`(\gamma_i)`$. Let $`\theta`$ be an involution with fixed algebra
$`\mathfrak k`$ and with $`\theta D=-D`$. Suppose that at a regular
point $`p`$ there are opposite splittings of grading $`J(p)`$.
Then for each regular point $`x`$ there are two opposite splittings
over $`e`$ of gradings $`J(x),-J(x)`$.

**Proof.** The centralizer at $`p`$ is $`e(\mathfrak m)`$ by
opposition, and every regular point has the same vanishing indices.
The existence of a splitting at $`p`$ already implies
$`e(\mathfrak m)\cap\mathfrak k=e(\mathrm{Lie}H)`$ by
applying its intersection property to the section of the Levi.
The real eigenspace decomposition follows from the weight
hypothesis. Apply the construction of opposite graded splittings
at $`x`$. $`\square`$
