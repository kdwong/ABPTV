---
id: harish_chandra.parabolic_characters
title: Half traces on the compact Levi
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.parabolic_splitting
- harish_chandra.iwasawa_splitting
- harish_chandra.parabolic_traces
- harish_chandra.unimodular
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicCharacters
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting.halfTrace_invariant
  - Langlands.HarishChandra.Parabolic.Splitting.halfTrace_compact
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Half traces on the compact Levi

**Proposition.** Let $`\mathfrak p`$ have a
[[node:harish_chandra.parabolic_splitting|splitting]] over the
embedding $`(\mathfrak l,H)\hookrightarrow(\mathfrak g,K)`$.
Write $`\rho_P`$ for half the trace on $`\ker r`$.
If $`\mathfrak l`$ is reductive then $`\rho_P`$ is invariant under $`H`$.
If $`\mathfrak g,\mathfrak l,\mathfrak k,\mathfrak h`$ are reductive
then $`\rho_P`$ vanishes on $`t\kappa_H\mathfrak h`$.

**Proof.** By [[node:harish_chandra.unimodular|unimodularity]] of
$`\mathfrak l`$, $`2\rho_P`$ is the adjoint trace on $`\mathfrak p`$.
Each $`h\in H`$ acts by an automorphism on $`\mathfrak p`$, so preserves
this trace. For $`Y\in\mathfrak h`$ use the
[[node:harish_chandra.iwasawa_splitting|compact projection]]
$`s\kappa_K=1-di\thinspace R`$. The
[[node:harish_chandra.parabolic_traces|compact trace identity]] gives

$$
 -2\rho_P(t\kappa_HY)=
 \mathrm{tr}_{\mathfrak k}((1-di\thinspace R)\mathrm{ad}(di\thinspace Y)).
$$

The first term vanishes by unimodularity of $`\mathfrak k`$. By
cyclicity the trace to be subtracted is
$`\mathrm{tr}_{\mathfrak h}(R\mathrm{ad}(di\thinspace Y)\thinspace di) =\mathrm{tr}_{\mathfrak h}(\mathrm{ad}Y)`$, which also
vanishes. $`\square`$
