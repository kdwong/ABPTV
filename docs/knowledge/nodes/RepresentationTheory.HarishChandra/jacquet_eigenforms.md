---
id: harish_chandra.jacquet_eigenforms
title: Eigenforms on ordinary coinvariants
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_torsion
- harish_chandra.jacquet_tests
- harish_chandra.jacquet_polynomial
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetEigenforms
  declarations:
  - Langlands.HarishChandra.Jacquet.eigenforms
  - Langlands.HarishChandra.Jacquet.mem_eigenforms
  - Langlands.HarishChandra.Jacquet.eigenforms_torsion
  - Langlands.HarishChandra.Jacquet.eigenforms_zero
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Eigenforms on ordinary coinvariants

**Definition.** Let $`\pi`$ be a complex representation of a monoid $`\Gamma`$ on $`V`$, let $`N\subseteq\Gamma`$, let $`a\in\Gamma`$ and let $`\chi\in\mathbb C`$. Write $`D_{\chi,N}(V)`$ for the subspace of $`V^*`$ consisting of the forms $`f`$ satisfying

$$
f(\pi(n)v)=0\quad(n\in N),\qquad f(\pi(a)v)=\chi f(v)
$$

for all $`v\in V`$. Thus each such form belongs to the nilradical torsion subspace for $`\pi(N)`$.

**Proposition.** Suppose a finite filtration beginning at zero exhausts a space containing the nilradical torsion subspace. Suppose that, modulo each preceding term, the next term is spanned by generalized weight vectors of $`-\pi(a)^*`$ with weights $`\mu`$ satisfying $`\mathrm{Re}\mu<-\mathrm{Re}\chi`$. Then $`D_{\chi,N}(V)=0`$.

**Proof.** Every $`f\in D_{\chi,N}(V)`$ annihilates the first power of $`\pi(N)`$ by linearity. By [[node:harish_chandra.jacquet_tests|the filtration estimate]] for $`U=V`$, there exists a polynomial $`b`$ with $`b(\chi)\ne0`$ and $`f\circ b(\pi(a))=0`$. On the other hand, $`f\circ b(\pi(a))=b(\chi)f`$. Thus $`f=0`$. $`\square`$
