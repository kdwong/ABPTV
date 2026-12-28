---
id: harish_chandra.positive_brackets
title: Positive summands and brackets
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.positive_part
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.PositivePart
  declarations:
  - Langlands.HarishChandra.Parabolic.positivePart_map
  - Langlands.HarishChandra.Parabolic.positivePart_lie
  - Langlands.HarishChandra.Parabolic.positivePart_disjoint
---

# Positive summands and brackets

**Lemma.** For $`A`$ in a complex Lie algebra $`\mathfrak g`$, every
complex Lie homomorphism $`\phi:\mathfrak g\to\mathfrak g'`$ maps $`\mathfrak n(A)`$ into
$`\mathfrak n(\phi A)`$. For $`X\in\mathfrak z_{\mathfrak g}(A)+ \mathfrak n(A)`$ and $`Y\in\mathfrak n(A)`$, one has
$`[X,Y]\in\mathfrak n(A)`$. Moreover

$$
\mathfrak n(A)\cap
(\mathfrak z_{\mathfrak g}(A)+\mathfrak n(-A))=0.
$$

**Proof.** Apply $`\phi`$ to the defining eigenvalue equation.
The Jacobi identity adds the eigenvalues of two eigenvectors under
a bracket. A nonnegative real number plus a positive number is
positive. Bilinearity gives the bracket inclusion. The two subspaces
in the intersection lie in sums of eigenspaces for disjoint sets of
eigenvalues. Independence of eigenspaces proves the assertion. $`\square`$
