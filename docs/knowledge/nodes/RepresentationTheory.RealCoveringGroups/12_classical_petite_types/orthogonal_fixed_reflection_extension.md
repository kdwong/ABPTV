---
id: unitary_shimura.orthogonal_fixed_reflection_extension
title: Uniqueness of the extension with a fixed highest vector
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_positive_determinant
- unitary_shimura.orthogonal_paired_compact_equivalence
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalFixedReflectionExtension
  declarations:
  - Langlands.RealCoveringGroups.exists_representationEquiv_of_fixed_reflection
verification:
  alignment: pending
---

# Uniqueness of the extension with a fixed highest vector

**Proposition.** Let $N$ be a normal subgroup of a group $K$ and
suppose $K=N\cup rN$ for some $r\in K$. Let $\rho$ and $\sigma$
be representations of $K$, with $\rho|_N$ irreducible. Suppose that
$f\colon\rho|_N\to\sigma|_N$ is an equivalence and that $v\ne0$
satisfies $\rho(r)v=v$ and $\sigma(r)f(v)=f(v)$. Then $f$ is an
equivalence of $K$-representations.

**Proof.** The map $\sigma(r^{-1})f\rho(r)$ is $N$-equivariant by
normality and agrees with $f$ on $v$. Their difference is therefore
zero by irreducibility. Consequently $f$ intertwines $r$ as well as
$N$. The two cosets exhaust $K$, completing the proof. $\square$
