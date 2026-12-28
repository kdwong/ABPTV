---
id: unitary_shimura.type_a_last_plane_reflection_positive_roots
title: Positive paired root matrices under the final-plane reflection
kind: theorem
status: admitted
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_isotropic_plane_reflection
---

# Positive paired root matrices under the final-plane reflection

**Proposition.** Let $`r\geq 0`$. Index the paired coordinates of
$`\mathbb C^{2(r+1)}`$ by $`i^-`$ and $`i^+`$ for $`0\leq i\leq r`$.
Write $`x\mapsto\bar x`$ for the involution interchanging $`i^-`$
and $`i^+`$ for every $`i`$. Put $`h(i^\pm)=\pm(r+1-i)`$ and let
$`\sigma`$ transpose $`r^-`$ and $`r^+`$. For labels $`x,y`$ with
$`h(y)<h(x)`$, either $`h(\sigma y)<h(\sigma x)`$ or the paired
matrix $`Q_{xy}=E_{xy}-E_{\bar y\bar x}`$ vanishes.

**Proof.** The two transposed labels have heights $`-1`$ and $`1`$.
Each fixed label has height at most $`-2`$ or at least $`2`$.
Thus a comparison between a fixed label and a transposed label
has the same strict order after applying $`\sigma`$. Comparisons
between two fixed labels are unchanged. If both labels are
transposed, positivity gives $`x=r^+`$ and $`y=r^-`$. Then
$`\bar y=x`$ and $`\bar x=y`$, so $`Q_{xy}=0`$. $`\square`$

The earlier Lean edition contains the proof in [`TypeAIsotropicPlaneReflection.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeAIsotropicPlaneReflection.lean#L129).
