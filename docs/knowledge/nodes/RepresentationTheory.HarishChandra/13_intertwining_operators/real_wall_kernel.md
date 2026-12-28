---
id: unitary_shimura.real_wall_kernel
title: The complex wall equation from the real kernel
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.complex_walls
- harish_chandra.complex_split_family
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.RealWallKernel
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.real_wall_kernel
  - Langlands.RealCoveringGroups.StandardIntegral.real_cartan_extension
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The complex wall equation from the real kernel

**Lemma.** Let $`J:U\to\mathfrak m`$ and $`\lambda:U\to\mathbb R`$ be real linear. Suppose $`\lambda(u)=1`$ and $`nJ(\ker\lambda)\subseteq\mathfrak z(\mathfrak l)`$. For every $`z\in \mathbb C\otimes_{\mathbb R}U`$ one has

$$
 nJ_{\mathbb C}(z)-\lambda_{\mathbb C}(z)nJ(u)\in\mathfrak z(\mathfrak l).
$$

If $`\theta nJ=-nJ`$, then $`\theta nJ_{\mathbb C}=-nJ_{\mathbb C}`$.

**Proof.** For $`y\in U`$ apply centrality to $`y-\lambda(y)u`$. Both assertions extend by complex linearity. $`\square`$
