---
id: unitary_shimura.hermitian_harish_chandra_modules
title: Hermitian and unitarizable Harish-Chandra modules
kind: definition
status: formalized
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.harish_chandra_modules
- unitary_shimura.invariant_hermitian_forms
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
generality:
  reviewed: true
  prompt: Are the full Harish-Chandra conditions retained and is nondegeneracy distinguished
    from positivity?
  verdict: The predicates combine the full existing Harish-Chandra condition with
    the existing actual real Lie action and invariant sesquilinear form. Nondegeneracy
    and positive definiteness are separate conditions.
tags:
- hermitian-modules
- harish-chandra-modules
- unitarizability
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.HermitianHarishChandraModules
  declarations:
  - Langlands.RealCoveringGroups.nondegenerate_of_re_pos
  - Langlands.RealCoveringGroups.IsHermitianHarishChandraModule
  - Langlands.RealCoveringGroups.IsUnitarizableHarishChandraModule
  - Langlands.RealCoveringGroups.isUnitarizableHarishChandraModule_iff
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Theorem 13.10 and Definition 13.11, p. 738
---

# Hermitian and unitarizable Harish-Chandra modules

Fix a real form $`\mathfrak g_0`$ of the complex Lie algebra $`\mathfrak g`$
and a compact real form $`r:C\to K`$ of the algebraic group. Let $`(V,\rho,\sigma)`$
be an [[node:unitary_shimura.harish_chandra_modules|algebraic Harish-Chandra module]].
Write $`\sigma_0(X)=\sigma(1\otimes X)`$ for $`X\in\mathfrak g_0`$.

**Definition.** A Hermitian structure on $`V`$ is a nondegenerate Hermitian
form $`h`$, conjugate-linear in its first argument, satisfying

$$
 \begin{aligned}
 h(\rho(r(c))v,\rho(r(c))w)&=h(v,w),\\
 h(\sigma_0(X)v,w)+h(v,\sigma_0(X)w)&=0
 \end{aligned}
$$

for all $`c\in C`$, $`X\in\mathfrak g_0`$ and $`v,w\in V`$. Nondegeneracy means
that both radicals vanish. The module is **unitarizable** if it admits a
positive definite [[node:unitary_shimura.invariant_hermitian_forms|invariant Hermitian form]].

**Proposition.** The module is unitarizable if and only if it admits a
Hermitian structure $`h`$ satisfying $`\mathrm{Re}h(v,v)>0`$ for every $`v\ne0`$.

**Proof.** A vector in either radical has zero diagonal value. Strict
positivity on nonzero vectors therefore implies nondegeneracy. Conversely,
an invariant Hermitian structure satisfying the stated inequality is
positive definite since its diagonal values are real. $`\square`$

**Source.** [ABPTV, Theorem 13.10 and Definition 13.11](https://doi.org/10.1090/S0894-0347-06-00530-3),
p. 738. This assertion concerns the module itself and makes no claim about
globalization.
