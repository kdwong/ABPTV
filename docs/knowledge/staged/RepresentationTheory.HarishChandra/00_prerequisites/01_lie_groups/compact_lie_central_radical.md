---
id: unitary_shimura.compact_lie_central_radical
title: Central radical from a negative invariant form
kind: proposition
status: staged
primary_topic: RepresentationTheory.HarishChandra
topics:
  - RepresentationTheory.HarishChandra
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.cartan_decomposition
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CompactLieCentralRadical
  declarations:
    - Langlands.RealCoveringGroups.solvableIdeal_le_center_of_negative_invariant_form
    - Langlands.RealCoveringGroups.hasCentralRadical_of_negative_invariant_form
    - Langlands.RealCoveringGroups.hasCentralRadical_of_fixed_image
verification: {}
---

# Central radical from a negative invariant form

Let $`\mathfrak u`$ be a real Lie algebra with an invariant bilinear
form $`B`$ such that $`B(X,X)<0`$ for every nonzero $`X`$.
Invariance means
$`B([X,Y],Z)=-B(Y,[X,Z])`$. The solvable radical is the largest
solvable ideal; having central radical means that this ideal equals
the center.

**Proposition.** Every solvable ideal of $`\mathfrak u`$ is central.
If $`\mathfrak u`$ is finite-dimensional, it has central radical.

**Proof.** Invariance and skew symmetry of the bracket imply

$$
B([X,Y],Z)=B(X,[Y,Z]).
$$

Let $`I`$ be an ideal whose derived ideal $`[I,I]`$ is central.
For $`X,Y\in I`$, the vector $`Z=[X,Y]`$ is central, so
$`B(Z,Z)=B(X,[Y,Z])=0`$. Negative definiteness gives $`Z=0`$.
Thus $`I`$ is abelian. For $`X\in\mathfrak u`$, $`Y\in I`$,
the vector $`W=[X,Y]`$ belongs to $`I`$; hence
$`B(W,W)=B(X,[Y,W])=0`$, proving $`W=0`$. Therefore $`I`$ is
central whenever its derived ideal is central.

For a solvable ideal, descend its finite derived series from the zero
ideal and repeatedly apply this implication. The ideal is central.
In finite dimension the solvable radical is solvable, so it is
contained in the center. The opposite inclusion always holds.
$`\square`$

**Corollary (The original compact algebra).** Let $`\mathfrak g`$
be finite-dimensional real semisimple with Cartan involution
$`\theta`$, and let $`d:\mathfrak u\to\mathfrak g`$ be an
injective Lie homomorphism with fixed image. If $`\mathfrak u`$
is finite-dimensional, it has central radical.

**Proof.** The actual pullback
$`B(X,Y)=B_{\mathfrak g}(dX,dY)`$ is invariant and negative
definite, by injectivity and Cartan-involution negativity on the
fixed algebra. Apply the proposition. $`\square`$
