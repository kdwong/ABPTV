---
id: harish_chandra.osborne_stabilization
title: Generation over the smaller enveloping algebra
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.osborne_degree
- harish_chandra.lie_generation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneStabilization
  declarations:
  - Langlands.HarishChandra.Osborne.stabilization
  - Langlands.HarishChandra.Osborne.finite_of_degree
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Generation over the smaller enveloping algebra

**Lemma.** If $`F_N=R_N`$, then $`F_n=R_n`$ for all $`n\ge N`$. If $`\mathfrak g`$ and $`W`$ are finite dimensional and $`W`$ generates $`V`$ over $`U(\mathfrak g)`$, this equality implies that $`F_N`$ generates $`V`$ over $`U(\mathfrak u)`$.

**Proof.** If $`F_n\subseteq R_n`$, then $`\mathfrak g F_n\subseteq R_{n+1}`$, and $`F_n\subseteq R_{n+1}`$ always. This gives the first assertion by induction. Any $`\mathfrak u`$-submodule containing $`F_N`$ therefore contains $`F_n`$ for $`n\ge N`$, since $`R_{n+1}=F_n+\mathfrak uF_n`$. The union of all $`F_n`$ is $`\mathfrak g`$-stable and contains $`W`$, hence is $`V`$. The space $`F_N`$ is finite dimensional. $`\square`$
