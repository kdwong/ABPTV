---
id: harish_chandra.weak_system
title: Standard operators and the exact product from weak scalar values
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.weak_levi_value
- harish_chandra.system_coefficients
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Normalization.WeakSystem
  declarations:
  - Langlands.HarishChandra.IsStandardSystem.weak_system
---

# Standard operators and the exact product from weak scalar values

**Theorem.** Suppose that a common admissible compact realization with evaluation $`q`$ admits a standard system between chambers with a least chamber $`s`$ and greatest chamber $`t`$. Suppose that along the chosen direction every chamber is generically simple. For each increasing interval let $`L_{ij}(v,f)`$, $`f\in E^\vee`$, be nonzero as a collection of scalar limits satisfying the hypotheses of the weak Levi value theorem. Then there is a unique regular intertwiner $`B_{ij}`$ on that interval with

$$
 f(q(B_{ij}v))=L_{ij}(v,f).
$$

For any $`v,f`$ with $`L_{st}(v,f)\ne0`$ put

$$
 m_j=L_{jt}(B_{sj}v,f),\qquad
 n_{ij}=L_{jt}(B_{ij}B_{si}v,f).
$$

The numbers are nonzero, and the maps $`(m_j/n_{ij})B_{ij}`$ constitute a standard system. The original maps constitute a standard system if and only if $`m_j=n_{ij}`$ for all $`i\le j`$.

**Proof.** Apply the weak Levi value theorem in each increasing interval. Use the scalar normalization theorem with the functional $`f q`$ on the final compact realization. Its scalar tests equal the displayed numbers by the recovered evaluation formulas. $`\square`$
