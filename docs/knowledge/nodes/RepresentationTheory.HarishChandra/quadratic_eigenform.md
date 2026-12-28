---
id: harish_chandra.quadratic_eigenform
title: Vanishing of quadratic products on eigenforms
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.quadratic_product
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Osborne.QuadraticEigenform
  declarations:
  - Langlands.HarishChandra.Casimir.quadraticProduct_cons
  - Langlands.HarishChandra.Casimir.quadraticProduct_eigenform
  - Langlands.HarishChandra.Casimir.quadraticProduct_map
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Vanishing of quadratic products on eigenforms

**Lemma.** The product corresponding to adjoining $`s`$ at the beginning of $`L`$ sends $`v`$ to $`(T^2+s\thinspace1)Q_L(T)v`$. Suppose $`f(T^2 v)=-r f(v)`$ for every $`v`$ and $`r\in L`$. Then $`f Q_L(T)=0`$. A real-linear map intertwining two endomorphisms, possibly over different fields, intertwines the corresponding products.

**Proof.** The first assertion follows by multiplication. For the second, each factor $`T^2+s\thinspace1`$ acts on the left eigenform $`f`$ by $`s-r`$. One such scalar vanishes. The last assertion follows by induction on the length of the list. $`\square`$
