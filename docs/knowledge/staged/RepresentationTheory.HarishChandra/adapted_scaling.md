---
id: harish_chandra.adapted_scaling
title: Common rescaling of compact and noncompact directions
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_form
- harish_chandra.paired_coefficients
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.AdaptedScaling
  declarations:
  - Langlands.HarishChandra.Casimir.adapted_scaling
---

# Common rescaling of compact and noncompact directions

**Lemma.** Let $`Z_i`$ be directions in the compact Lie algebra, with images $`z_i`$ in $`\mathfrak g`$. Let $`X_i\in\mathfrak g`$, let $`d_{ijk},a_{ijk}`$ be their real compact and mixed bracket coefficients, and let $`h`$ be an index. Assume the skew and diagonal identities of Definition 34.1. Suppose that some $`t>0`$ satisfies $`1\le 2t a_{ihi}`$ or $`a_{ihi}=0`$ with $`Z_i=0`$ or $`X_i=0`$ for every $`i`$. Then $`tZ_i,tX_i`$ are adapted with coefficients $`td_{ijk},ta_{ijk}`$. If $`[H,z_i]=-s_iX_i`$ and $`[H,X_i]=-s_i z_i`$ with $`s_i\ge0`$, then $`tX_i-tz_i`$ is annihilated by $`\mathrm{ad}\thinspace H-s_i`$.

**Proof.** Each bracket is multiplied by $`t^2`$, so its coordinates in the rescaled family are multiplied by $`t`$. The given inequalities and vanishing conditions are precisely those for the new coefficients. Subtracting the two bracket identities with $`H`$ and multiplying by $`t`$ proves the last assertion. $`\square`$
