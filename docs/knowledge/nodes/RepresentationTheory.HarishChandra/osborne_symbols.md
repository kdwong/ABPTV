---
id: harish_chandra.osborne_symbols
title: The symbols commute and vanish on the two summands
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.osborne_series
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneSymbols
  declarations:
  - Langlands.HarishChandra.Osborne.symbol_commute
  - Langlands.HarishChandra.Osborne.symbol_nil
  - Langlands.HarishChandra.Osborne.symbol_stable
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The symbols commute and vanish on the two summands

**Lemma.** For all $`X,Y\in\mathfrak g`$ the operators $`s(X)`$ and $`s(Y)`$ on the product of degree quotients commute. For $`Z\in i(\mathfrak u)`$ or $`ZW\subseteq W`$ the symbol $`s(Z)`$ is zero.

**Proof.** In degree $`n+2`$ the difference of the two compositions acts on $`v_n`$ by $`\sigma([X,Y])v_n\in F_{n+1}\subseteq R_{n+2}`$. In degrees zero and one both compositions vanish. For $`Z\in i(\mathfrak u)`$ the definition of $`R_{n+1}`$ gives the result. If $`ZW\subseteq W`$, stability of $`F_n`$ gives $`ZF_n\subseteq F_n\subseteq R_{n+1}`$. $`\square`$
