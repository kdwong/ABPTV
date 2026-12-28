---
id: harish_chandra.wall_square
title: The ratio of the two Killing squares
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.wall_direction
- harish_chandra.wall_functional
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.WallSquare
  declarations:
  - Langlands.HarishChandra.Parabolic.WallDirection.square
  - Langlands.HarishChandra.Parabolic.WallDirection.scaled
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The ratio of the two Killing squares

**Lemma.** In the preceding notation let $`r=p/q`$, where
$`p=\kappa_G(ed,ed)`$ and $`q=\kappa_L(d,d)`$. Then $`r>0`$ and

$$
 \kappa_G(en A(z),ed)=\lambda(z)p
   =\lambda(z)\kappa_L(n(rb),d).
$$

**Proof.** Positivity follows from the two positive squares.
The element $`nA(z)-\lambda(z)d`$ is central in $`\mathfrak l`$.
The pullback of $`\kappa_G`$ is an invariant form on $`\mathfrak l`$,
so every central vector is orthogonal to the derived ideal. Apply
this to $`d`$ and use $`rq=p`$. $`\square`$
