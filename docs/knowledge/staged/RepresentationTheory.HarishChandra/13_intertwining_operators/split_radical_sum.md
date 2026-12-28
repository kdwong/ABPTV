---
id: unitary_shimura.split_radical_sum
title: Exhaustion of the ambient algebra by the minimal radicals and centralizer
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.split_radical_reflection
- unitary_shimura.reversing_split
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.SplitRadicalSum
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.SplitCartan.radical_sum
---

# Exhaustion of the ambient algebra by the minimal radicals and centralizer

**Theorem.** Assume reductivity, let the split embedding $`A`$ take
values in the derived ideal and suppose the two minimal Iwasawa sums
hold for families $`N,M`$ of positive and negative weight vectors. Then

$$
 \mathfrak g=\langle N\rangle+\langle M\rangle+
             \mathfrak z_{\mathfrak g}(\mathrm{im}\thinspace A).
$$

**Proof.** Denote the right hand side by $`W`$. Let $`\theta`$ be the
involution reversing the split action. By reflection, $`\theta`$
maps the positive radical to the negative radical. It fixes the
compact algebra pointwise and negates the split directions.
The first Iwasawa sum therefore gives $`(1-\theta)\mathfrak g\subset W`$.
For each $`Y\in\mathfrak k`$, $`[A(x),Y]`$ has sign $`-1`$ under $`\theta`$,
so it belongs to $`W`$. The positive radical is stable under the split
action, which kills the split Cartan. The first sum now gives
$`[A(x),\mathfrak g]\subset W`$ for all $`x`$. Each simultaneous
weight vector of the given spanning family lies in the centralizer,
or is a nonzero scalar multiple of such a bracket. Thus $`W=\mathfrak g`$.
$`\square`$
