---
id: harish_chandra.osborne_compact
title: The traces of covariant matrices commute with the compact action
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.scalar_conjugation
- unitary_shimura.harish_chandra_modules
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneCompact
  declarations:
  - Langlands.HarishChandra.Osborne.compact_trace
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The traces of covariant matrices commute with the compact action

**Lemma.** Let $`(\sigma,\rho)`$ be an algebraic $`(\mathfrak g,K)`$-module on $`V`$. Let $`A=(a_{ij})`$ be a square matrix of elements of $`\mathfrak g`$ and suppose for each $`k\in K`$ there are inverse matrices $`U,V_0`$ over $`\mathbb C`$ with

$$
 \mathrm{Ad}(k)a_{ij}=\sum_{p,q}U_{ip}(V_0)_{qj}a_{pq}.
$$

Then $`\mathrm{tr}((\sigma(a_{ij}))^n)`$ commutes with every $`\rho(k)`$ for every $`n\ge 0`$.

**Proof.** Conjugation by $`\rho(k)`$ is a ring automorphism of the endomorphisms of the representation. Compatibility takes $`\sigma(a_{ij})`$ to $`\sigma(\mathrm{Ad}(k)a_{ij})`$. The stated identity therefore expresses the conjugated matrix as $`U(\sigma(a_{ij}))V_0`$. Apply the trace lemma. $`\square`$
