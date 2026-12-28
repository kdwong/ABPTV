---
id: harish_chandra.compact_symbols
title: The scalar symbols of normalized induction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.symbol_lift
- harish_chandra.affine_induction
- harish_chandra.is_compact_family
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactSymbols
  declarations:
  - Langlands.HarishChandra.Parabolic.orbitCoordinate
  - Langlands.HarishChandra.Parabolic.affineSymbol
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.symbol_lift
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The scalar symbols of normalized induction

Consider a simultaneous compact realization of normalized
inductions with fixed inducing module, parameter $`\nu_0+z\lambda`$
and differential $`\sigma_z`$. Extend $`\lambda`$ to $`\eta`$ on
$`\mathfrak g`$ by zero on the nilradical and on $`\mathfrak k`$.

**Definition.** Put

$$
 F_X(k)=\eta(\mathrm{Ad}(k)X)-\eta(X),\qquad
 L_X=\sigma_1(X)-\sigma_0(X)-\eta(X)\mathrm{id}.
$$

**Lemma.** For every $`X`$, the family $`L_X+t\sigma_0(X)`$ lifts
multiplication by $`F_X`$.

**Proof.** Decompose $`\mathrm{Ad}(k)X`$ into parabolic and
compact summands. The compact differential is independent of $`z`$.
In the parabolic summand, normalized evaluation cancels all terms
except the difference of characters. Thus $`L_X`$ is multiplication
by $`F_X`$. By affine dependence,
$`L_X+t\sigma_0(X)=t\sigma_{1/t}(X)-\eta(X)`$ for $`t\ne0`$, so this
operator preserves every submodule at the reciprocal parameter.
$`\square`$
