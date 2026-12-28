---
id: harish_chandra.serre
title: The Serre subcategory of Harish-Chandra modules
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.pair_category
- harish_chandra.isotypic
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.Admissible
  - LanglandsLean.RepresentationTheory.HarishChandra.EnvelopingAlgebras.Noetherian
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.Serre
  declarations:
  - Langlands.HarishChandra.enveloping_noetherian
  - Langlands.HarishChandra.HC
  - Langlands.HarishChandra.joint_isomorphic_iff
  - Langlands.HarishChandra.harishChandra_iff_of_shortExact
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The Serre subcategory of Harish-Chandra modules

**Definition.** A Harish-Chandra module for $`P=(\mathfrak g,K)`$ is an object of
$`\mathcal M(P)`$ that is admissible over $`K`$ and finitely generated over
$`U(\mathfrak g)`$. Write $`\mathcal H(P)`$ for the full subcategory of such objects.
A full subcategory of an abelian category is a Serre subcategory if it contains zero
and is closed under subobjects, quotients and extensions.

**Lemma.** For every finite-dimensional complex Lie algebra $`\mathfrak g`$, the
algebra $`U(\mathfrak g)`$ is left Noetherian.

**Proof.** Use the degree filtration on $`U(\mathfrak g)`$. By the
Poincaré-Birkhoff-Witt theorem, its associated graded algebra is the symmetric
algebra on $`\mathfrak g`$, a polynomial algebra in finitely many variables.
For a left ideal $`I`$, the symbols of its elements in each degree form the
homogeneous components of an ideal $`\mathrm{gr}\thinspace I`$ of this polynomial algebra.
If $`I\subseteq J`$ and $`\mathrm{gr}\thinspace I=\mathrm{gr}\thinspace J`$, then for any
nonzero $`x\in J`$ one can subtract an element of $`I`$ with the same leading symbol.
Induction on the degree gives $`x\in I`$. Thus a strictly increasing chain of left
ideals gives a strictly increasing chain of polynomial ideals. The latter terminates
by the Hilbert basis theorem. $`\square`$

**Theorem.** For a short exact sequence $`0\to V'\to V\to V''\to0`$ in
$`\mathcal M(P)`$, the module $`V`$ belongs to $`\mathcal H(P)`$ if and only if
both $`V'`$ and $`V''`$ do. Thus $`\mathcal H(P)`$ is a Serre subcategory and is
abelian. Two of its objects are isomorphic precisely when there is a complex linear
isomorphism intertwining both actions.

**Proof.** The sequence splits as a sequence of $`K`$-modules by complete
reducibility. Applying $`\mathrm{Hom}_K(\tau,-)`$ for any irreducible rational
type $`\tau`$ gives a short exact sequence of multiplicity spaces. Finite
dimensionality of the middle space is equivalent to finite dimensionality of both
end spaces.

The sequence is also exact over $`U(\mathfrak g)`$. A quotient of a finitely
generated module is finitely generated, and so is a submodule by the lemma.
Conversely, images of generators of $`V'`$ together with lifts of generators of
$`V''`$ generate $`V`$. The zero module satisfies both finiteness conditions.
Kernels and cokernels therefore belong to the full subcategory, as do finite
direct sums. Finally the inverse of a bijective joint intertwiner intertwines
both actions, proving the assertion on isomorphisms. $`\square`$
