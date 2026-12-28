---
id: harish_chandra.truncation_order
title: The order on submodules is reflected in a single truncation
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.detect_submodules
- harish_chandra.power_morphism
- harish_chandra.bounded_exponents
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.TruncationOrder
  declarations:
  - Langlands.HarishChandra.Jacquet.HasBoundedExponents.truncation_le_iff
  - Langlands.HarishChandra.Jacquet.HasBoundedExponents.truncation_strict
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The order on submodules is reflected in a single truncation

**Theorem.** Let $`V`$ be an admissible algebraic module for
a reductive pair with integral Iwasawa grading and ordinary
exponent bounds $`[b,c]`$. Assume the minimal nilradical is
finite dimensional and nilpotent. If $`c<b+d`$ and
$`\pi:V\to V/\mathfrak u^d V`$ is projection, then

$$
 \pi(U)\subseteq\pi(C)\quad\Longleftrightarrow\quad U\subseteq C
$$

for all pair submodules $`U,C\subseteq V`$. In particular the
map of submodules is strictly increasing.

**Proof.** For the direct implication take the quotient
$`q:V\to V/C`$. It is admissible by compact complete reducibility
and inherits the same bounds by pullback. By functoriality,
$`q(U)\subseteq\mathfrak u^d(V/C)`$. The detection theorem gives
$`q(U)=0`$. The other implication follows from linearity.
$`\square`$
