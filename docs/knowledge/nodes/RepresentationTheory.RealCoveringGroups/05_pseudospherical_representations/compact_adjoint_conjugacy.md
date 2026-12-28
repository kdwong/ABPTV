---
id: unitary_shimura.compact_adjoint_conjugacy
title: Compact adjoint orbits and a self-centralizing span
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.compact_regular_element
- unitary_shimura.compact_adjoint_variation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactAdjointConjugacy
  declarations:
  - Langlands.RealCoveringGroups.exists_lieAdjoint_mem_selfCentralizing_span
  - Langlands.RealCoveringGroups.exists_lieAdjoint_mem_selfCentralizing_span_of_commute
  - Langlands.RealCoveringGroups.exists_lieAdjoint_lie_eq_zero_of_cartan_involution
verification:
  alignment: pending
---

# Compact adjoint orbits and a self-centralizing span

**Theorem.** Let $`K`$ be a compact finite-dimensional real Lie group.
Suppose its Lie algebra $`\mathfrak k`$ has a positive definite symmetric
adjoint-invariant bilinear form $`B`$, and suppose $`K`$ admits a smooth
homomorphism into the units of a real Banach algebra with injective
identity differential. Let $`Z_1,\ldots,Z_m\in\mathfrak k`$ and suppose
their span $`W`$ equals their common centralizer. Then for every
$`X\in\mathfrak k`$ there is $`k\in K`$ with
$`\mathrm{Ad}(k)X\in W`$.

**Proof.** The span $`W`$ is abelian since all its elements commute
with each generator. Differentiate the adjoint invariance of $`B`$
along $`\exp(tZ)`$ to obtain $`B([Z,X],Y)=-B(X,[Z,Y])`$ for all
$`X,Y,Z\in\mathfrak k`$. The
[[node:unitary_shimura.compact_regular_element|centralizer proposition]]
gives $`H\in W`$ with centralizer $`W`$. Choose $`k`$ maximizing
$`B(H,\mathrm{Ad}(k)X)`$ on $`K`$. Such a maximum exists by
[[node:unitary_shimura.compact_adjoint_variation|continuity of the adjoint orbit map]]
and compactness. Write $`Y=\mathrm{Ad}(k)X`$. Varying $`k`$
along $`\exp(tZ)k`$ gives

$$
0=B(H,[Z,Y])=-B([H,Y],Z)
\qquad (Z\in\mathfrak k).
$$

Taking $`Z=[H,Y]`$ proves $`[H,Y]=0`$ by positivity. Thus $`Y\in W`$.
$`\square`$

**Corollary.** Retain the hypotheses on $`K`$ and $`B`$. Let $`m\in K`$, let
$`\mathfrak k_m=\lbrace X\in\mathfrak k\mid\mathrm{Ad}(m)X=X\rbrace`$, and suppose
$`Z_1,\ldots,Z_s\in\mathfrak k_m`$ span their common centralizer $`W`$ in
$`\mathfrak k_m`$. For every $`X\in\mathfrak k_m`$ there exists $`k\in K`$
such that $`km=mk`$ and $`\mathrm{Ad}(k)X\in W`$.

**Proof.** Apply the same maximization over the closed subgroup
$`\lbrace k\in K\mid km=mk\rbrace`$. This subgroup preserves $`\mathfrak k_m`$ under
the adjoint action. For every $`Z\in\mathfrak k_m`$ and $`t\in\mathbb R`$,
equivariance of the exponential gives
$`m\exp(tZ)m^{-1}=\exp(tZ)`$. Thus all the variations used in the proof
are available for $`Z\in\mathfrak k_m`$. In particular $`[H,Y]`$ belongs
to $`\mathfrak k_m`$, so positivity again gives $`[H,Y]=0`$. $`\square`$

**Proposition.** Let $`G`$ be a finite-dimensional real Lie group
admitting a smooth homomorphism into the units of a real Banach
algebra with injective identity differential. Let $`\vartheta`$ be
an involutive automorphism of its Lie algebra $`\mathfrak g`$, with
eigenspaces $`\mathfrak k`$ and $`\mathfrak p`$ for $`1`$ and $`-1`$.
Let $`C`$ be a compact subgroup of $`G`$ whose adjoint action commutes
with $`\vartheta`$. Suppose that $`\exp(tZ)\in C`$ for every
$`Z\in\mathfrak k`$ and $`t\in\mathbb R`$. Let $`B`$ be a bilinear form
satisfying $`B(H,[Z,Y])=-B([H,Y],Z)`$ for all $`H,Y,Z\in\mathfrak g`$
and $`B(Z,Z)\ne0`$ for every nonzero $`Z\in\mathfrak k`$. For every
$`H,X\in\mathfrak p`$ there exists $`c\in C`$ such that
$`[H,\mathrm{Ad}(c)X]=0`$.

**Proof.** Choose $`c`$ maximizing $`B(H,\mathrm{Ad}(c)X)`$ on
$`C`$, and put $`Y=\mathrm{Ad}(c)X`$. Varying $`c`$ along
$`\exp(tZ)c`$ shows that $`B(H,[Z,Y])=0`$ for every $`Z\in\mathfrak k`$.
Since both $`H`$ and $`Y`$ belong to $`\mathfrak p`$, the bracket $`[H,Y]`$
is fixed by $`\vartheta`$. Thus $`B([H,Y],[H,Y])=0`$, and the
hypothesis on $`B`$ gives $`[H,Y]=0`$. $`\square`$
