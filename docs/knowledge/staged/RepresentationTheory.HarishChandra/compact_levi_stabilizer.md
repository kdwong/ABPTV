---
id: harish_chandra.compact_levi_stabilizer
title: The real compact Levi determines its complex stabilizer
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.stabilizer_vanishing
- harish_chandra.closed_point
- harish_chandra.pair_embedding
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.CompactLeviStabilizer
  declarations:
  - Langlands.HarishChandra.Jacquet.CompactRealForm.levi_stabilizer
---

# The real compact Levi determines its complex stabilizer

**Theorem.** Let $`e:(\mathfrak m,C)\hookrightarrow (\mathfrak g,K)`$ be a closed embedding of pairs, let $`U`$ be a
compact real form of $`K`$, and let $`a\in\mathfrak m^C`$.
Suppose a conjugate-linear map fixes the compact adjoint orbit
of $`ea`$. For a homomorphism $`r:L\to C`$ assume

$$
e(r(L))=\lbrace u\in U\mid\mathrm{Ad}(u)ea=ea\rbrace.
$$

Then $`e(r(L))\subseteq U`$, the image of $`r`$ is Zariski dense
in $`C`$, and $`e(C)`$ is the full stabilizer of $`ea`$ in $`K`$.

**Proof.** The first assertion follows from the hypothesis. If
a regular function vanishes on $`e(C)`$, it vanishes on the real
stabilizer, hence on the full stabilizer by the preceding
corollary. The closed point criterion gives the inclusion of
the full stabilizer in $`e(C)`$. The reverse follows from
$`C`$-invariance of $`a`$. For the assertion on density, lift a
regular function vanishing on $`r(L)`$ to a regular function on
$`K`$. Its lift vanishes on the real stabilizer and therefore
on $`e(C)`$. Surjectivity of pullback and separation of functions
by complex points prove the assertion. $`\square`$
