---
id: harish_chandra.jacquet_bounds
title: Propagation of an extremal exponent through the nilradical filtration
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_power
- harish_chandra.jacquet_polynomial
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetBounds
  declarations:
  - Langlands.HarishChandra.Jacquet.grading_stable
  - Langlands.HarishChandra.Jacquet.extremal_polynomials
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Propagation of an extremal exponent through the nilradical filtration

**Proposition.** Let $`A\in\mathrm{End}_{\mathbb C}V`$ and $`\chi\in\mathbb C`$. Suppose that $`q:V\to W`$ is linear and $`qA=\chi q`$. Let $`\mathcal N`$ be a family of endomorphisms of $`V`$ such that each $`Y\in\mathcal N`$ satisfies $`[A,Y]=cY`$ for some $`c`$ in a fixed finite set $`S\subset\mathbb R_{>0}`$. Suppose that a polynomial $`p`$ satisfies

$$
p(\chi-t)\ne0\quad(t\in\mathbb R_{\ge0}),\qquad
p(A)\ker q\subset\mathcal N V.
$$

Then $`A`$ preserves each $`\mathcal N^n V`$. For every $`n\ge0`$ there exists $`p_n\in\mathbb C[X]`$ nonvanishing on the same ray such that $`p_n(A)\ker q\subset\mathcal N^n V`$.

**Proof.** Stability follows from the commutator formula. Take $`p_0=1`$. Given $`p_n`$ put

$$
b(X)=p_n(X)(X-\chi),\qquad R(X)=\prod_{c\in S} b(X-c).
$$

Since $`(A-\chi)V\subset\ker q`$, we have $`b(A)V\subset\mathcal N^n V`$. For $`[A,Y]=cY`$, the corresponding factor of $`R(A)`$ satisfies $`b(A-c)Y=Yb(A)`$, and therefore maps $`YV`$ into $`\mathcal N^{n+1}V`$. The other factors preserve this space. It follows that $`p_{n+1}=Rp`$ has the required mapping property. For $`t\ge0`$, $`b(\chi-t-c)\ne0`$ because $`c>0`$. This proves the nonvanishing assertion. $`\square`$
