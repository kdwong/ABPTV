---
id: harish_chandra.inner_fixed_cartan
title: Transport of the real centre of a Cartan centralizer
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.root_centralizers
- harish_chandra.real_cartan_eigenvalue
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.InnerFixedCartan
  declarations:
  - Langlands.HarishChandra.Jacquet.transport_fixed_cartan
---

# Transport of the real centre of a Cartan centralizer

## Statement

Let $`\mathfrak s`$ be a finite dimensional complex semisimple Lie algebra and $`\mathfrak t`$ a Cartan subalgebra. Let $`H,Y\in\mathfrak t`$. Suppose that each root takes a real value on $`Y`$ and that $`\alpha(H)=0`$ implies $`\alpha(Y)=0`$ for every root $`\alpha`$. If $`u`$ is an automorphism of $`\mathfrak s`$ fixing $`H`$, then $`uY`$ belongs to $`\mathfrak t`$, has real root values, and satisfies $`\alpha(uY)=0`$ for all $`\alpha`$ vanishing on $`H`$.

## Proof

**Proof.** The inclusion of centralizers gives $`[\mathfrak z_{\mathfrak s}(H),Y]=0`$. Since $`u`$ preserves $`\mathfrak z_{\mathfrak s}(H)`$, the same equality holds with $`uY`$ in place of $`Y`$. In particular $`uY`$ normalizes $`\mathfrak t`$ and hence belongs to $`\mathfrak t`$. If $`\alpha(H)=0`$, a nonzero vector in $`\mathfrak s_\alpha`$ commutes with $`uY`$, whence $`\alpha(uY)=0`$. The operators $`\mathrm{ad}(Y)`$ and $`\mathrm{ad}(uY)`$ are conjugate. Every eigenvalue of the former is real, so every root takes a real value on $`uY`$. $`\square`$
