---
id: harish_chandra.jet_diagonal
title: The diagonal nilradical action for one Levi direction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jet_multipliers
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetDiagonal
  declarations:
  - Langlands.HarishChandra.Jet.diagonal
  - Langlands.HarishChandra.Jet.extension
  - Langlands.HarishChandra.Jet.extension_apply
  - Langlands.HarishChandra.Jet.extension_add
  - Langlands.HarishChandra.Jet.extension_bracket
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The diagonal nilradical action for one Levi direction

Let $`y`$ be a derivation of $`\mathfrak u`$ and
$`W=U\oplus\mathrm{Hom}(\mathfrak u^*,U)`$. Denote the
componentwise action of $`A`$ by $`A^\Delta`$ and set

$$
 \Sigma_X(u,b)=
 (S_Xu,f\mapsto S_X b(f)+ f(yX)u-b(f\circ\mathrm{ad}X)).
$$

**Lemma.** If $`S`$ is an antirepresentation, so is $`\Sigma`$.
Replacing $`S`$ by $`S+T`$ adds $`T_X^\Delta`$ to $`\Sigma_X`$.

**Proof.** The two terms independent of $`S`$ express the
right adjoint action on the span of the nilradical and one
element $`Y`$ acting by $`y`$. Their bracket has the negative
sign by Jacobi and $`y[X,Z]=[yX,Z]+[X,yZ]`$. They commute
with all componentwise operators, proving the assertions.
$`\square`$
