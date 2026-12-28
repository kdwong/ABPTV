---
id: harish_chandra.jacquet_pairing
title: Restriction of Casselman duality to a grading eigenspace
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_action
- harish_chandra.jacquet_lifting
- harish_chandra.tensor_dual
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPairing
  declarations:
  - Langlands.HarishChandra.Jacquet.IsLeadingPairing
  - Langlands.HarishChandra.Jacquet.IsLeadingPairing.coefficient_eq
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Restriction of Casselman duality to a grading eigenspace

**Definition.** Let $`V`$ be an algebraic pair module, $`D=V^\vee`$, and $`i:H\to K`$ the compact Levi inclusion. Write $`A`$ for the action on $`D`$ of a Lie element and let $`Z=\widehat D_\chi`$ be its eigenspace in the completion along a nilradical. Assume $`A`$ preserves the filtration. We use the following properties of a bilinear pairing $`B:V\times Z\to\mathbb C`$.

* The map $`Z\to V^*`$ is injective.
* If $`\widehat{i(k)^{-1}}z=z'`$ in the contragredient action, $`B(i(k)v,z)=B(v,z')`$. If $`\widehat Y z=z'`$ in the infinitesimal contragredient action, $`B(Yv,z)=-B(v,z')`$.
* For every simultaneous submodule $`U\subset V\oplus V`$, if $`(z,-z')`$ belongs to the closure of $`U^\perp\subset D\oplus D`$ in the product completion, then $`B(v,z)=B(w,z')`$ for every $`(v,w)\in U`$. Membership in the closure means that at every level $`n`$ one can choose representatives $`f,g`$ of $`z_n,z'_n`$ with $`f(v)=g(w)`$ on $`U`$.

These are hypotheses on a restricted pairing. For the role of the full pairing see Yom Din, [*Second adjointness for tempered admissible representations of a real group*, §2, Theorem 2.3 and Remark 2.4](https://arxiv.org/pdf/1903.00582#page=7).

**Lemma.** Suppose $`B`$ has the stated properties and $`P:D\to Z`$ is given at each finite level by a polynomial in $`A`$. If $`f(dv)=g(dw)`$ for every word $`d`$ in the two actions, then $`B(v,Pf)=B(w,Pg)`$.

**Proof.** Take $`U`$ to be the span of $`(dv,dw)`$ for all words $`d`$. All powers of $`A`$ preserve its annihilator because the action on $`D`$ is contragredient. The same holds for polynomials in $`A`$. Applying the same polynomial to $`f`$ and $`g`$ gives the required representatives at each level. The third property applied to $`(v,w)\in U`$ gives the assertion. $`\square`$
