---
id: harish_chandra.filtration_absorption
title: A finite degree detecting vanishing of the coinvariants
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.good_filtration
- harish_chandra.osborne_stabilization
- harish_chandra.jacquet_power
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Filtrations.FiltrationAbsorption
  declarations:
  - Langlands.HarishChandra.Osborne.bounded_degree
  - Langlands.HarishChandra.Osborne.HasGoodFiltration.absorption
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A finite degree detecting vanishing of the coinvariants

**Lemma.** Suppose $`\mathfrak g`$ is finite dimensional and
$`V`$ admits the good filtration for $`i:\mathfrak u\to\mathfrak g`$.
If $`V=\mathfrak uV`$, then for any $`v\in V`$ there are finite-dimensional
spaces $`L,F`$ with $`v\in F`$, $`L\subseteq F`$, $`\mathfrak g L\subseteq F`$ and
$`F\subseteq\mathfrak u L`$.

**Proof.** Let $`F_N=R_N`$. Since $`\bigcup_n F_n=V`$,
the increasing union of the $`\mathfrak u F_n`$ is $`V`$ by
hypothesis. Choose $`b`$ so large that $`F_N\subseteq\mathfrak u F_b`$.
Such a bound exists since $`F_N`$ is finite dimensional.
For $`n\ge N`$, induction using
$`F_{n+1}=F_n+\mathfrak u F_n`$ gives
$`F_n\subseteq\mathfrak u F_{\max(b,n)}`$.
Choose $`n\ge b,N`$ with $`v\in F_n`$. One may take
$`L=F_n`$ and $`F=F_{n+1}`$. $`\square`$
