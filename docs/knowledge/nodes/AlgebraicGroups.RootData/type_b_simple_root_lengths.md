---
id: root_data.type_b_simple_root_lengths
title: Length and parity of the final simple root in type B
kind: theorem
status: proved
primary_topic: AlgebraicGroups.RootData
topics:
- AlgebraicGroups.RootData
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.RootData.TypeBSimpleRootLengths
  declarations:
  - Langlands.RootData.exists_typeB_simpleCoordinates_of_hasCartanType
verification:
  alignment: pending
---

# Length and parity of the final simple root in type B

**Proposition.** Let a reduced crystallographic root system have a base of
type $`B_r`$, with $`r\geq2`$. In the ordering whose Cartan matrix is the
standard matrix of type $`B_r`$, the final simple root $`\alpha_r`$ is the
unique simple root of nonmaximal length. The pairing
$`\langle\beta,\alpha_r^\vee\rangle`$ is even for every root $`\beta`$.

**Proof.** Write $`\ell_i`$ for the squared length of the $`i`$-th simple root.
The Cartan entries satisfy $`a_{ij}\ell_j=a_{ji}\ell_i`$. Along the single
edges this gives $`\ell_1=\cdots=\ell_{r-1}`$, and the oriented double edge
gives $`\ell_{r-1}=2\ell_r`$. Every root is Weyl-conjugate to a simple root,
so the same two lengths exhaust the root system. The final column of
the Cartan matrix is even. If the pairing of a root $`\beta`$ with
$`\alpha_r^\vee`$ is even, reflection in any simple root preserves that
parity, by the reflection formula. Since every root is obtained from a
simple root by simple reflections, the pairing is even on all roots.
$`\square`$
