---
id: harish_chandra.jet_equivariance
title: Equivariance of the formal solution
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jet_series
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetEquivariance
  declarations:
  - Langlands.HarishChandra.Jet.IsDualPair.contraction_map
  - Langlands.HarishChandra.Jet.IsDualPair.primitive_map
  - Langlands.HarishChandra.Jet.IsDualPair.coefficient_map
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Equivariance of the formal solution

Use the dual families for $`B`$. Suppose $`\alpha`$ is a surjective
linear isometry for $`B`$ and $`F:U\to U'`$ is a linear map satisfying
$`F S_X=S'_{\alpha X}F`$ and $`F T_X=T'_{\alpha X}F`$.

**Proposition.** If $`Fq=q'`$, then $`Fq_n=q'_n`$ for every $`n`$.

**Proof.** If $`Fv(X)=v'(\alpha X)`$, then $`FG(v)=G'(v')`$.
Indeed the contraction is unchanged on replacing both dual
families by their transforms under $`\alpha`$. To see this, expand
$`\alpha e_i=\sum_j B(z_j,\alpha e_i)e_j`$ and use
$`\sum_i B(z_j,\alpha e_i)\alpha z_i=z_j`$. The latter identity
follows by writing $`z_j=\alpha Z`$ and using the other resolution.
Successive corrections in the primitive preserve equivariance.
Induction on the coefficient index proves the assertion. $`\square`$
