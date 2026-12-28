---
id: unitary_shimura.restricted_coroot
title: The simple coroot value of the restricted half sum
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.restricted_half_sum
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedCoroot
  declarations:
  - Langlands.RealCoveringGroups.restrictedHalfSum_coroot
  - Langlands.RealCoveringGroups.restricted_trace
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The simple coroot value of the restricted half sum

**Lemma.** Let $`R`$ be a reduced crystallographic restricted
root system with base $`\Delta`$. Give the roots Weyl-invariant
multiplicities $`m_\alpha`$ and put
$`\rho_m=\frac12\sum_{\alpha>0}m_\alpha\alpha`$. If a double root
also occurs, include twice its multiplicity in $`m_\alpha`$.
For every simple root $`\beta`$,

$$
 \langle\rho_m,\beta^\vee\rangle=m_\beta.
$$

More generally, let $`\alpha_j`$ be a list of roots with weights
$`c_j`$ whose total at $`\alpha`$ is $`m_\alpha`$ for positive $`\alpha`$
and zero otherwise. Then
$`\sum_j c_j\langle\alpha_j,\beta^\vee\rangle=2m_\beta`$.

**Proof.** The reflection $`s_\beta`$ preserves the set of positive
roots other than $`\beta`$ and sends $`\beta`$ to $`-\beta`$. Hence
$`\rho_m-s_\beta\rho_m=m_\beta\beta`$ by
[[node:unitary_shimura.restricted_half_sum]]. The reflection
formula gives the first identity since $`\beta\ne0`$. In the second
sum, collect terms according to $`\alpha_j`$. The resulting sum
equals twice the simple coroot value just computed. $`\square`$
