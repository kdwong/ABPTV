---
id: harish_chandra.jacquet_form
title: Leading forms from Casselman duality
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_pairing
- harish_chandra.jacquet_positive
- harish_chandra.jacquet_generators
- harish_chandra.jacquet_opposite
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetForm
  declarations:
  - Langlands.HarishChandra.Jacquet.extremal_space
  - Langlands.HarishChandra.Jacquet.leading_form
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Leading forms from Casselman duality

**Proposition.** Let $`V`$ be a $`(\mathfrak g,K)`$-module,
$`D=V^\vee`$, $`i:H\to K`$, and $`A\in\mathfrak g`$ fixed by $`H`$. Let
$`R\subset\mathfrak g`$ be $`H`$-stable and consist of positive
$`\mathrm{ad}\thinspace A`$-eigenvectors. Write $`N`$ for their action on $`D`$.
Let $`q:D\to W`$ be a nonzero linear map killing $`ND`$ and satisfying
$`qA=\chi q`$. Suppose $`p\in\mathbb C[x]`$ satisfies

$$
p(A)\ker q\subset ND,\qquad p(\chi-t)\ne0\quad(t\geq0).
$$

Then the $`\chi`$-eigenspace $`Z`$ in the completion is $`H`$-finite
and is annihilated by every negative eigenspace of $`\mathrm{ad}\thinspace A`$.

Assume also the [[node:harish_chandra.jacquet_pairing|restricted Casselman pairing]]
$`B:V\times Z\to\mathbb C`$. Then there exists a nonzero bilinear form
$`L`$ on $`V\times D`$ vanishing on $`V\times\ker q`$, invariant under
$`H`$ and the elements $`Y`$ centralizing $`A`$ with $`[Y,R]\subset R`$,
and vanishing on $`(YV)\times D`$ for every negative eigenvector $`Y`$.
If two matrix coefficients agree on all products of elements of
$`K`$ and $`\mathfrak g`$, the corresponding values of $`L`$ are equal.

**Proof.** Let $`b:D\to Z`$ be the normalized projection.
It is surjective, commutes with the Levi actions and has kernel
$`\ker q`$. Compact finiteness follows from
[[node:harish_chandra.jacquet_generators|the preceding proposition]].
Negative weight operators have finite filtration degree by
[[node:harish_chandra.jacquet_positive|the grading lemma]] and annihilate
$`Z`$ by [[node:harish_chandra.jacquet_opposite|the lower weight estimate]].
Set $`L(v,f)=B(v,bf)`$. Invariance and annihilation follow from those
of $`B`$. Nonvanishing follows from injectivity of $`B`$ in its second
variable. The formula for each component of $`b`$ is polynomial in $`A`$.
Consequently naturality of $`B`$ on submodules of $`V\oplus V`$ gives the
assertion about matrix coefficients. $`\square`$
