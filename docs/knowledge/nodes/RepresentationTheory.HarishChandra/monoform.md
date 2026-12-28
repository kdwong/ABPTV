---
id: harish_chandra.monoform
title: Monoform modules and graphs of morphisms
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_graph_zero
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.Monoform
  declarations:
  - Langlands.HarishChandra.IsMonoform
  - Langlands.HarishChandra.monoform_iff_graph
  - Langlands.HarishChandra.IsMonoform.of_equiv
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Monoform modules and graphs of morphisms

**Definition.** A nonzero module $`D`$ is *monoform* if every nonzero
morphism $`U\to D`$ with $`U\subset D`$ a submodule is injective. This
is equivalent to the definition by common subobjects of $`D`$ and
$`D/L`$ for $`0\ne L\subset D`$. Indeed the image of a nonzero morphism
$`U\to D`$ with kernel $`L\ne0`$ embeds into both $`D`$ and $`D/L`$.
Conversely pull a nonzero common subobject back along $`D\to D/L`$.
See [Kanda, Definition 4.1.1](https://ryokanda.net/theses/RyoKanda_Atom_spectra_of_Grothendieck_categories_with_hyperref_20130204.pdf#page=12).

**Lemma.** For a nonzero module $`D`$, monoformness is equivalent to
the following condition. For every diagonal submodule $`R\subset D^2`$
such that $`(0,y)\in R`$ implies $`y=0`$, if $`(v,0)\in R`$ for some
$`v\ne0`$, then $`R\subset D\oplus0`$. Monoformness is preserved by
isomorphisms.

**Proof.** Such an $`R`$ is the graph of a unique linear map on its
first projection. Stability makes that projection a submodule and
the map a morphism. The condition says the morphism vanishes if it
has nonzero kernel. Conversely apply the condition to the graph
of any morphism from a submodule. Transporting both coordinates by
the same isomorphism preserves the criterion. $`\square`$

The [[node:harish_chandra.jacquet_graph_zero|extremal graph theorem]]
is an application of this criterion.
