---
id: harish_chandra.leading_head
title: The simple quotient from ordinary eigenforms
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.leading_quotient
- harish_chandra.eigenform_head
- harish_chandra.annihilator_evaluation
- harish_chandra.ray_head
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.LeadingHead
  declarations:
  - Langlands.HarishChandra.Jacquet.IsLeadingQuotient.lower
  - Langlands.HarishChandra.Jacquet.OppositeExponents.vanish_leading
  - Langlands.HarishChandra.Jacquet.head_of_leading
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The simple quotient from ordinary eigenforms

**Lemma.** Let $`X`$ be a $`(\mathfrak g,K)`$-module, $`a\in\mathfrak g`$, and $`M,N\subseteq\mathfrak g`$. Suppose $`q`$ is an equivariant map of the restriction of $`X^\vee`$ to an irreducible module whose translates separate $`X^\vee`$. Assume all $`a`$-eigenforms on $`X^\vee/NX^\vee`$ of weight in $`\chi-\mathbb R_{\ge 0}`$ factor through $`q`$. This holds on each lower subray as well. If opposite comparison holds at a weight in that ray, this weight cannot occur on $`C/MC`$ for $`-a`$ for any proper submodule $`C`$ of $`X`$. If comparison holds throughout the ray and some such weight occurs on $`X/MX`$, then $`X`$ has a greatest proper submodule and is finitely generated.

**Proof.** The inclusion of lower rays is transitivity of the real order. An eigenform on $`C/MC`$ would give a nonzero eigenform on $`X^\vee/NX^\vee`$ annihilating $`C^\perp`$ at a point of the same ray. The form annihilates $`\ker q`$ by hypothesis. Since $`q(C^\perp)`$ is the whole irreducible target, the form vanishes identically. For the last assertion use the common kernel of the translates of a nonzero eigenform on $`X/MX`$. Its containment of every proper submodule implies that a vector outside it generates the joint representation. Its compact translates span a finite-dimensional space, which consequently generates $`X`$ under $`\mathfrak g`$. $`\square`$
