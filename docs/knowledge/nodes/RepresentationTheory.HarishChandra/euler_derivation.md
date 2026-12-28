---
id: harish_chandra.euler_derivation
title: Invariant ideals and the Euler derivation
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses: []
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Jets.EulerDerivation
  declarations:
  - Langlands.HarishChandra.Orbit.euler_power
  - Langlands.HarishChandra.Orbit.euler_ideal
  - Langlands.HarishChandra.Orbit.euler_contradiction
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Invariant ideals and the Euler derivation

**Lemma.** Let $`A`$ be a Noetherian complex algebra,
$`\mathfrak m`$ a maximal ideal and $`T`$ a derivation inducing
the identity on $`\mathfrak m/\mathfrak m^2`$. If $`I`$ is an
ideal contained in $`\mathfrak m`$ with $`T(I)\subset\mathfrak m I`$, then $`I`$ is
contained in every minimal prime below $`\mathfrak m`$.

**Proof.** On $`\mathfrak m^n/\mathfrak m^{n+1}`$ the derivation
acts as $`n`$ by Leibniz's rule. If $`n>0`$ and $`I\subset\mathfrak m^n`$,
then $`T(I)\subset\mathfrak m I\subset\mathfrak m^{n+1}`$. Thus
division by $`n`$ gives
$`I\subset\mathfrak m^{n+1}`$. By Krull intersection each $`x\in I`$
satisfies $`(1-r)x=0`$ for some $`r\in\mathfrak m`$. For any indicated
prime $`\mathfrak p`$, $`1-r\notin\mathfrak p`$, and therefore
$`x\in\mathfrak p`$. $`\square`$
