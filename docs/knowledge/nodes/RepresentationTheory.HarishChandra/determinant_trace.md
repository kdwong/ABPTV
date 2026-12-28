---
id: harish_chandra.determinant_trace
title: The action on the determinant of a quotient
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.pair_tensor_power
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.DeterminantTrace
  declarations:
  - Langlands.HarishChandra.determinant_change
  - Langlands.HarishChandra.determinant_trace
  - Langlands.HarishChandra.PairTensorPower.determinant_weight
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The action on the determinant of a quotient

**Lemma.** Let $p:V\to\mathbb C^n$ be a linear map and
$A\in\operatorname{End} V$ satisfy $pA=Cp$ for an $n\times n$
matrix $C$. On $V^{\otimes n}$ let $l$ be given on pure
tensors by the determinant of the matrix whose rows are $p(v_i)$.
Then $l\circ A_{\mathrm{diag}}=(\operatorname{tr} C)l$, where
$A_{\mathrm{diag}}$ denotes the sum of the actions on the factors.

**Proof.** Write $M$ for the matrix of rows. The transpose of
the matrix of new rows $p(Av_i)$ is $CM^t$. By the cofactor
formula the sum of determinants obtained by replacing one row
at a time is
$$
 \operatorname{tr}(\operatorname{adj}(M^t)CM^t)
  =\operatorname{tr}(CM^t\operatorname{adj}(M^t))
  =\det(M)\operatorname{tr}(C).
$$
This calculation holds also when $M$ is singular.
The tensor power formula gives the assertion on pure tensors,
which determine a linear form. $\square$
