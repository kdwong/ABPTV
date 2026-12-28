---
id: harish_chandra.standard_transport
title: Transport of a normalized system at a fixed parameter
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.standard_system
- harish_chandra.intertwiner_transport
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.StandardTransport
  declarations:
  - Langlands.HarishChandra.IsStandardSystem.transfer
---

# Transport of a normalized system at a fixed parameter

**Proposition.** Let $`D_{ji}:I_i\to I_j`$ be a normalized standard
system at a fixed parameter. Write $`C_i`$ for the walls separating
$`i`$ from the initial chamber. Let $`a_i:I_i\to U_i`$ be isomorphisms
of representations. Put

$$
T_{ji}=a_j D_{ji}a_i^{-1}.
$$

For every $`i`$ one has $`T_{ii}=1`$. For $`C_i\subseteq C_j`$ one has
$`T_{ji}\ne0`$. For $`C_i\subseteq C_j\subseteq C_k`$ one has
$`T_{ki}=T_{kj}T_{ji}`$.

**Proof.** The identity formula follows by conjugating the
identity. If $`T_{ji}=0`$, precomposition with $`a_i`$ and
postcomposition with $`a_j^{-1}`$ give $`D_{ji}=0`$. This
contradicts regular nonvanishing. Finally, cancellation of
$`a_j^{-1}a_j`$ gives the product formula. $`\square`$
