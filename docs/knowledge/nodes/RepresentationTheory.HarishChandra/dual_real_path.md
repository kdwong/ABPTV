---
id: harish_chandra.dual_real_path
title: Real coefficients and tangents of the compact representation
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_real_form
- harish_chandra.compact_differential
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.DualRealPath
  declarations:
  - Langlands.HarishChandra.Jacquet.CompactRealForm.coefficient_real
  - Langlands.HarishChandra.Jacquet.CompactRealForm.tangent_real
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Real coefficients and tangents of the compact representation

**Lemma.** Let $`K_0\to K`$ be a compact real form with compact directions $`z_i`$, and let $`\rho`$ be a rational representation of $`K`$ on $`V`$. For every real linear functional $`x`$ on $`V`$ and $`v\in V`$, the function $`k\mapsto x(\rho(k)v)`$ on $`K_0`$ is continuous. For each $`i`$ there is a curve $`\gamma`$ through $`1`$ on which every such function has derivative $`x(d\rho(z_i)v)`$ at zero.

**Proof.** A real linear functional is the real part of the complex linear functional $`x_{\mathbb C}(v)=x(v)-\sqrt{-1}\thinspace x(\sqrt{-1}v)`$. Apply regularity of the complex coefficient for continuity, and the tangent identity for the coefficient at the identity for differentiability. Take real parts. $`\square`$
