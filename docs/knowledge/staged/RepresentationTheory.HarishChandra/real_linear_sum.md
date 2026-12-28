---
id: harish_chandra.real_linear_sum
title: Taking real parts in a complex linear decomposition
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.real_conjugation_fixed
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RealForms.RealLinearSum
  declarations:
  - Langlands.HarishChandra.real_linear_sum
---

# Taking real parts in a complex linear decomposition

**Lemma.** Let $`S`$ be a conjugate-linear involution of a complex vector space $`W`$, let $`i:V\to W`$ be linear with $`S`$-stable range, and let $`(Z_j)`$ be a finite family of $`S`$-fixed vectors. If $`Y`$ is fixed by $`S`$ and $`Y=i(v)+\sum_j c_j Z_j`$, then $`Y=i(u)+\sum_j\mathrm{Re}(c_j)Z_j`$ for some $`u`$ such that $`S(i(u))=i(u)`$.

**Proof.** Choose $`w`$ with $`i(w)=S(i(v))`$. Apply $`S`$ to the decomposition and take the average of the two identities. One may take $`u=(v+w)/2`$. $`\square`$
