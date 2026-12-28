---
id: harish_chandra.jacquet_roots
title: Positive generators of a parabolic nilradical
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.parabolic_splitting
- harish_chandra.jacquet_power
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetRoots
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting.positiveDirections
  - Langlands.HarishChandra.Parabolic.Splitting.positive_eigen
  - Langlands.HarishChandra.Parabolic.Splitting.positive_compact
  - Langlands.HarishChandra.Parabolic.Splitting.positive_levi
  - Langlands.HarishChandra.Parabolic.Opposite.filtration_eq
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Positive generators of a parabolic nilradical

**Definition.** Given a parabolic splitting with projection $`r`$,
Levi inclusion $`t`$, embedding $`j`$ and grading element $`a`$, set

$$
R=\lbrace jY:rY=0,\space[t(a),Y]=cY\text{ for some real }c>0\rbrace.
$$

**Lemma.** If $`a`$ is central in the Levi and fixed by its compact
subgroup, then $`R`$ is stable under this subgroup and under brackets
with the Levi. Its elements satisfy the same positive weight equation
in the ambient Lie algebra. For opposite parabolics in the given order,
the powers formed with $`R`$ in any representation are exactly those
formed with $`j(\ker r)`$.

**Proof.** Apply $`j`$ to the displayed bracket. Compact equivariance
and injectivity of $`j`$ imply the assertion about the compact subgroup.
The Jacobi identity and $`[a,Z]=0`$ give
$`[t(a),[t(Z),Y]]=c[t(Z),Y]`$. The bracket lies in $`\ker r`$.
By the positive spanning hypothesis, $`\ker r`$ is spanned by the
specified eigenvectors. Taking images under $`j`$ and then under the
representation preserves this equality of spans. The assertion follows
from [[node:harish_chandra.jacquet_power|the span criterion]]. $`\square`$
