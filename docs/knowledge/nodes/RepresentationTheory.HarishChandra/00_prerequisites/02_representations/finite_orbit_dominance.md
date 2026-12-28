---
id: unitary_shimura.finite_orbit_dominance
title: Dominant representatives in finite invariant sets
kind: proposition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
  - RepresentationTheory.HarishChandra
  - RepresentationTheory.RealCoveringGroups
uses: []
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.FiniteOrbitDominance
  declarations:
    - Langlands.RealCoveringGroups.exists_smul_nonnegative_of_finite_invariant_set
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Dominant representatives in finite invariant sets

Let $`X`$ be a real vector space and let a group $`\Gamma`$ act on
$`X`$. Let $`D\subseteq X`$ be finite and invariant under
$`\Gamma`$. Fix real linear functionals $`\alpha_j\in X^*`$,
vectors $`r_j\in X`$, and a real linear functional $`q\in X^*`$,
indexed by a set $`J`$. Suppose that, for every $`j\in J`$,

$$
q(r_j)>0,
\qquad
s_jx=x-\alpha_j(x)r_j\quad(x\in D)
$$

for some $`s_j\in\Gamma`$. A vector is called dominant for this
family if $`\alpha_j(x)\geq0`$ for every $`j\in J`$.

**Proposition.** For every $`x\in D`$, there exists $`g\in\Gamma`$
such that $`gx`$ is dominant for the given family.

**Proof.** The orbit $`\Gamma x`$ is a nonempty subset of the finite
set $`D`$. Choose $`y\in\Gamma x`$ maximizing $`q`$.
If $`\alpha_j(y)<0`$, then $`s_jy\in\Gamma x`$ and

$$
q(s_jy)-q(y)=-\alpha_j(y)q(r_j)>0,
$$

contrary to maximality. Thus every $`\alpha_j(y)`$ is nonnegative.
$`\square`$
