---
id: unitary_shimura.chamber_intervals
title: Increasing strings inside a parabolic interval
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.minimal_galleries
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberIntervals
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.chamber_interval
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Increasing strings inside a parabolic interval

**Proposition.** Let $`\alpha_t`$ be distinct real linear forms on a vector space $`A`$, indexed by a finite set, with $`\alpha_t(p)=1`$. Let $`i\mapsto C_i`$ index the chambers bijectively by their sets of negative signs. Declare $`i\to j`$ if $`C_i\subset C_j`$ and $`|C_j\setminus C_i|=1`$. There exists an oriented string from $`i`$ to $`j`$ if and only if $`C_i\subseteq C_j`$.

**Proof.** An oriented string gives the inclusion by transitivity. Conversely, fix $`x`$ in the chamber of $`i`$ and divide each form by its value at $`x`$. The resulting forms are distinct since their values at $`p`$ are the reciprocal divisors. If $`C_i\subseteq C_j`$, their negative signs in the chamber of $`j`$ form exactly $`C_j\setminus C_i`$. If the difference is empty, $`i=j`$. Otherwise apply [[node:unitary_shimura.minimal_galleries|the preceding chamber lemma]] with the new forms. The chamber thereby obtained has original negative signs $`C_j\setminus\lbrace t\rbrace`$ for some $`t\in C_j\setminus C_i`$. Induction on $`|C_j|`$ and one final step give the assertion. $`\square`$
