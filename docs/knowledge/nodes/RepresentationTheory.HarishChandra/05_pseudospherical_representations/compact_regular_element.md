---
id: unitary_shimura.compact_regular_element
title: An element with the common centralizer of a commuting family
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses: []
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CompactRegularElement
  declarations:
  - Langlands.RealCoveringGroups.exists_element_centralizer_eq_common_centralizer
verification:
  alignment: pending
---

# An element with the common centralizer of a commuting family

**Proposition.** Let $`\mathfrak k`$ be a finite-dimensional real Lie algebra
with a positive definite symmetric bilinear form $`B`$ such that
$`B([Z,X],Y)=-B(X,[Z,Y])`$ for all $`X,Y,Z\in\mathfrak k`$.
Let $`Z_1,\ldots,Z_m`$ be a finite family whose span $`W`$ is abelian.
There exists $`H\in W`$ such that

$$
\lbrace X\in\mathfrak k\mid[H,X]=0\rbrace
=\bigcap_{j=1}^m\lbrace X\in\mathfrak k\mid[Z_j,X]=0\rbrace.
$$

**Proof.** Suppose $`A`$ and $`C`$ are commuting endomorphisms skew with
respect to $`B`$. Both preserve $`\ker A`$ and its orthogonal complement.
The restriction of $`A`$ to the complement is invertible, so the
restriction of $`A+tC`$ to the complement remains invertible for
all sufficiently small $`t`$, by continuity of the determinant.
On $`\ker A`$, the endomorphism $`A+tC`$ agrees with $`tC`$. Consequently
$`\ker(A+tC)=\ker A\cap\ker C`$ for all sufficiently small nonzero $`t`$.

Induct on $`m`$, taking $`H=0`$ for the empty family. If the element $`H_0`$
has the common centralizer of $`Z_1,\ldots,Z_{m-1}`$, apply the preceding
argument to $`A=\mathrm{ad}(H_0)`$ and $`C=\mathrm{ad}(Z_m)`$.
These endomorphisms commute by the Jacobi identity because $`W`$ is
abelian. The element $`H=H_0+tZ_m`$ has the required centralizer. $`\square`$
