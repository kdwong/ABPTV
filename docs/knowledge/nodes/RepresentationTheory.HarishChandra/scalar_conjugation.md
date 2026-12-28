---
id: harish_chandra.scalar_conjugation
title: Trace of a matrix with noncommuting entries under scalar conjugation
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.osborne_filtration
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Osborne.ScalarConjugation
  declarations:
  - Langlands.HarishChandra.Osborne.trace_scalar_cycle
  - Langlands.HarishChandra.Osborne.trace_scalar_conjugation
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Trace of a matrix with noncommuting entries under scalar conjugation

**Lemma.** Let $`R`$ be an associative unital complex algebra, $`D`$ a square matrix over $`R`$, and $`U,V`$ complex matrices of the same size with $`UV=VU=1`$. Regard complex entries as central elements of $`R`$. Then $`\mathrm{tr}(UD)=\mathrm{tr}(DU)`$. If a ring endomorphism $`\varphi`$ of $`R`$ satisfies $`\varphi(D)=UDV`$ entry by entry, then $`\varphi(\mathrm{tr}(D^n))=\mathrm{tr}(D^n)`$ for every $`n\ge0`$.

**Proof.** In the double sum for the first trace, interchange the summation indices and commute the scalar entries past the entries of $`D`$. Matrix multiplication is respected by entrywise application of $`\varphi`$. Thus $`\varphi(D^n)=UD^nV`$ by induction on $`n`$, and cycling the scalar matrix $`U`$ gives the second assertion. $`\square`$
