---
id: harish_chandra.relative_levi_exists
title: Existence of a Levi pair for every relative hyperplane
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.relative_levi
- harish_chandra.reductive_centralizer
- harish_chandra.reductive_centralizer_pair
- harish_chandra.pair_factor
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RelativeLeviExists
  declarations:
  - Langlands.HarishChandra.Parabolic.exists_relative_levi
---

# Existence of a Levi pair for every relative hyperplane

**Theorem.** Let $`e:(\mathfrak m,C)\hookrightarrow(\mathfrak g,K)`$
be a closed embedding of pairs with $`\mathfrak g`$ reductive. Let
$`J:V\to\mathfrak z(\mathfrak m)^C`$ be real linear. Write $`D=eJ`$
and assume that $`\mathfrak g`$ is spanned by joint weight vectors
for $`D`$ with real weights. Suppose that a complex linear involution
$`\theta`$ of $`\mathfrak g`$ has fixed algebra $`\mathfrak k`$ and
reverses $`D`$. Let $`K_0`$ be a compact real form of $`K`$ with
infinitesimal directions $`Z_j`$ spanning $`\mathfrak k`$ over $`\mathbb C`$.
Assume that a conjugate-linear bracket-preserving map fixes
$`D(V)`$ and the $`Z_j`$, and that a Zariski dense subset of $`C`$
maps into $`K_0`$. For every $`f\in V^*`$ there exists a Levi pair
of the wall $`\ker f`$.

**Proof.** Put $`S=D(\ker f)`$ and $`\mathfrak l=\mathfrak z_{\mathfrak g}(S)`$.
Let $`H`$ be the algebraic closure in $`K`$ of the pointwise stabilizer
of $`S`$ in $`K_0`$. By the reductive centralizer pair theorem, $`(\mathfrak l,H)`$
is a pair with compact Lie algebra $`\mathfrak l\cap\mathfrak k`$,
and $`H`$ fixes $`S`$. Both Lie algebras are reductive by the
centralizer theorem for real weights and its assertion for the
fixed algebra of $`\theta`$. Centrality of $`J(V)`$ in $`\mathfrak m`$
gives $`e(\mathfrak m)\subseteq\mathfrak l`$. Since $`C`$ fixes $`J(V)`$,
the given dense subset of $`C`$ maps into the compact stabilizer.
Hence every regular function vanishing on $`H`$ vanishes on $`e(C)`$.
The factorization theorem for closed embeddings of pairs now
gives a closed embedding of $`(\mathfrak m,C)`$ in $`(\mathfrak l,H)`$
whose composite with the inclusion agrees with $`e`$. The fixation of
$`S`$ supplies the last assertion in the definition. $`\square`$
