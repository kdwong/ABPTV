---
id: harish_chandra.rational_linear_system
title: Rational dependence of solutions of linear equations
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses: []
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.RationalLinearSystem
  declarations:
  - Langlands.HarishChandra.rational_linear_system
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Rational dependence of solutions of linear equations

**Theorem.** Let $`\Omega`$ be a set, $`R\subseteq\mathbb C^\Omega`$ a
complex subalgebra, $`U`$ a finite dimensional complex vector space, and
$`z_0\in\Omega`$. Suppose $`l_i(z)`$, indexed by an arbitrary set $`I`$, and
$`h(z)`$ are linear forms on $`U`$ depending on $`z\in\Omega`$, whose values
on constant vectors belong to $`R`$. Suppose
$`\bigcap_i\ker l_i(z_0)=0`$. Let $`S\subseteq\Omega`$. If $`x_z\in U`$,
$`c_z\in\mathbb C`$ satisfy

$$
          l_i(z)x_z=b_i(z)c_z\qquad(i\in I,\space z\in S)
$$

for $`b_i\in R`$, there are $`p,q\in R`$ with $`p(z_0)\ne0`$ and
$`p(z)h(z)x_z=q(z)c_z`$ for all $`z\in S`$.

**Proof.** Induct on $`\dim U`$. The zero dimensional case is immediate.
Choose $`a\in U`$ and $`l=l_j`$ with $`l(z_0)a\ne0`$ and write $`b=b_j`$.
Project $`U`$ onto $`\ker l(z_0)`$ along $`\mathbb C a`$. Put $`d(z)=l(z)a`$.
The forms

$$
     d l_i - l_i(a)l
$$

annihilate $`a`$ and separate the vectors of $`\ker l(z_0)`$ at $`z_0`$.
They take the values $`(d b_i-l_i(a)b)c`$ on the projection of $`x`$.
Apply induction to the form $`d h-h(a)l`$ on this kernel. Since this
last form also annihilates $`a`$, adding $`h(a)bc`$ recovers $`d h(x)`$.
Multiply the denominator from the induction by $`d`$. $`\square`$
