---
id: harish_chandra.positive_splitting
title: The compact sum for a real grading
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.graded_compact_sum
- harish_chandra.parabolic_splitting
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.PositiveSplitting
  declarations:
  - Langlands.HarishChandra.Parabolic.positive_splitting
---

# The compact sum for a real grading

**Proposition.** Let $`e:(\mathfrak l,H)\hookrightarrow(\mathfrak g,K)`$
be a closed embedding of pairs. Suppose $`a\in\mathfrak l^H`$ is
central, $`A=e(a)`$, and $`\mathfrak g`$ is spanned by real eigenspaces
of $`\mathrm{ad}A`$. Assume
$`\mathfrak z_{\mathfrak g}(A)=e(\mathfrak l)`$ and
$`e(\mathfrak l)\cap\mathfrak k=e(\mathrm{Lie}H)`$.
Suppose the complex Lie algebra involution $`\theta`$ has fixed
algebra $`\mathfrak k`$ and sends $`A`$ to $`-A`$. Then the Lie
subalgebra $`\mathfrak p=e(\mathfrak l)+\mathfrak n(A)`$ and its
projection form a splitting over $`e`$. In particular

$$
\mathfrak p+\mathfrak k=\mathfrak g,\qquad
\mathfrak p\cap\mathfrak k=e(\mathrm{Lie}H).
$$

The inclusion is the natural inclusion of $`\mathfrak p`$, and
$`r(X)=Y`$ if and only if $`X-e(Y)\in\mathfrak n(A)`$.

**Proof.** Apply the graded compact sum criterion. For a negative eigenvector $`X`$,
$`-\theta X`$ has positive weight and $`X+\theta X`$ is fixed by
$`\theta`$. The zero and positive eigenspaces lie in $`\mathfrak p`$.
This proves the sum. Write $`X=e(Y)+U\in\mathfrak p\cap\mathfrak k`$.
Then $`U=e(\theta_{\mathfrak l}Y-Y)+\theta U`$, where
$`\theta_{\mathfrak l}`$ is induced on the centralizer by $`\theta`$.
Independence of eigenspaces forces $`U=0`$. Apply the assumed compact
intersection in the Levi. $`\square`$
