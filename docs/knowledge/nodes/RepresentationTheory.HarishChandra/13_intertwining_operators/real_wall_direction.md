---
id: unitary_shimura.real_wall_direction
title: Construction of the direction of a real wall
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.real_wall_kernel
- harish_chandra.cartan_wall_rank
- harish_chandra.opposite_split_square
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.RealWallDirection
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.real_wall_direction
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Construction of the direction of a real wall

**Proposition.** Let $`\lambda`$ be the equation of a real relative wall and choose $`u`$ with $`\lambda(u)=1`$. Assume the hypotheses of the lemma on the complex wall equation. Let $`\theta`$ fix the compact algebra pointwise and act by $`-1`$ on $`nJ(U)`$. Suppose that $`\mathfrak m`$ is the sum of its derived algebra, its compact algebra and the image of $`J_{\mathbb C}`$. Let $`d=nJ(u)`$ belong to the derived algebra of the reductive wall Levi. Suppose $`d`$ grades the inner parabolics with nonzero positive radical and $`jd`$ acts on $`\mathfrak g`$ diagonally with real eigenvalues. Then $`J(u)`$ is a wall direction.

**Proof.** The complex wall equation gives the required centrality and extends the identity for $`\theta`$. Apply the lemma on the derived Levi to obtain the rank and orthogonality assertions. The inner square is positive by the lemma on opposite gradings. The element $`d`$ has a nonzero bracket in the wall Levi. Its image under the inclusion $`j`$ is still nonzero. The sum of squares lemma in $`\mathfrak g`$ proves positivity of the ambient square. $`\square`$
