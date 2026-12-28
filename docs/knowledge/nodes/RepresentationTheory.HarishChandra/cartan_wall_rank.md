---
id: harish_chandra.cartan_wall_rank
title: The derived Levi at a relative wall
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.wall_direction
- harish_chandra.derived_killing
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanWallRank
  declarations:
  - Langlands.HarishChandra.Parabolic.cartan_wall_rank
  - Langlands.HarishChandra.Parabolic.cartan_wall_compact
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The derived Levi at a relative wall

**Lemma.** Let $`n:\mathfrak m\hookrightarrow\mathfrak l`$ be a Levi embedding with $`\mathfrak l`$ reductive. Let $`\theta`$ be an automorphism of $`\mathfrak l`$ fixing $`\mathfrak k_L`$ pointwise. Suppose that

$$
\mathfrak m=[\mathfrak m,\mathfrak m]+\mathfrak k_M+D(\Omega),\qquad
\theta nD=-nD.
$$

Let $`d=nb\in[\mathfrak l,\mathfrak l]`$ satisfy $`\theta d=-d`$ and suppose that $`nD(z)-\alpha(z)d`$ is central in $`\mathfrak l`$ for every $`z`$. Then

$$
 n^{-1}[\mathfrak l,\mathfrak l]\subseteq
 [\mathfrak m,\mathfrak m]+\mathfrak k_M+\mathbb Cb,\qquad
 \kappa_L(d,\mathfrak k_L)=0.
$$

**Proof.** Write $`X=Y+Z+D(z)`$ according to the stated sum, with $`nX`$ in the derived algebra. Since $`nY`$ belongs to that algebra, so does $`nZ+nD(z)`$. Subtract its transform by $`\theta`$. Thus $`2nD(z)`$ belongs to the derived algebra. The difference $`nD(z)-\alpha(z)d`$ is both central and derived, hence zero by reductivity. The injectivity of $`n`$ proves the inclusion. Invariance of the Killing form under $`\theta`$ proves orthogonality. $`\square`$
