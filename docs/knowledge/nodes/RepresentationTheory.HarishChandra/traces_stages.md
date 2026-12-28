---
id: harish_chandra.traces_stages
title: Additivity of the half traces in stages
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.parabolic_traces
- harish_chandra.normalized_induction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.TracesStages
  declarations:
  - Langlands.HarishChandra.Parabolic.halfTrace_stages
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Additivity of the half traces in stages

**Lemma.** Let $`\mathfrak p\xrightarrow{c}\mathfrak q`$ be a homomorphism
of complex Lie algebras and let
$`r\colon\mathfrak q\to\mathfrak l`$,
$`s\colon\mathfrak p\to\mathfrak b`$,
$`z\colon\mathfrak b\to\mathfrak m`$ be Lie algebra homomorphisms.
Write $`W=\ker(zs)`$, $`U=\ker r`$, $`V=\ker z`$. Suppose $`W`$ is finite
dimensional and there is a linear isomorphism
$`e\colon U\oplus V\to W`$ with
$`c(e(u,0))=u`$ and $`s(e(u,v))=v`$, and $`c`$ is injective.
For $`A\in\mathfrak p`$ the half traces satisfy

$$
 \rho_{zs}(A)=\rho_r(cA)+\rho_z(sA).
$$

**Proof.** The subspace $`e(U,0)`$ is the kernel of $`s`$ in $`W`$, hence
invariant under $`\mathrm{ad}(A)`$. Via $`c`$ the action on this
subspace is $`\mathrm{ad}(cA)|_U`$. Via $`s`$ the action on the
quotient is $`\mathrm{ad}(sA)|_V`$. Apply
[[node:harish_chandra.parabolic_traces|trace decomposition]] and
divide by two. $`\square`$
