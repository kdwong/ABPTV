---
id: reductive_groups.central_isogeny_definition
title: "Central isogenies and algebraic simple connectedness"
kind: definition
status: formalized
primary_topic: AlgebraicGroups.ReductiveGroups
topics:
  - AlgebraicGroups.ReductiveGroups
uses:
  - affine_group_schemes.algebraic_group_definition
lean:
  repository: langlands
  modules:
    - LanglandsLean.AlgebraicGroups.ReductiveGroups.CentralIsogeny
  declarations:
    - Langlands.ReductiveGroups.HasCentralKernel
    - Langlands.ReductiveGroups.IsCentralIsogeny
    - Langlands.ReductiveGroups.IsAlgebraicallySimplyConnected
verification:
  definition: accepted
  proof: not_applicable
  alignment: aligned
generality:
  reviewed: true
  prompt: "Is the central kernel tested as a group scheme, rather than only on real points?"
  verdict: "The kernel is central on the point group for every test scheme. The finite faithfully flat convention is explicit."
tags:
  - central-isogenies
  - abptv
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Definition 1.1, p. 702; Definitions 1.6-1.7, pp. 704-705
---

# Central isogenies of algebraic groups

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), [Definition 1.1](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 702; Definitions 1.6-1.7, pp. 704-705. This is standard algebraic background for algebraic simple connectedness and central algebraic coverings used in these passages. ABPTV does not supply the general definition or proof given here; the original textbook sources below remain the primary references for that general statement.

Let $`S`$ be a scheme and let $`G`$ and $`H`$ be group schemes over $`S`$.
For an $`S`$-scheme $`T`$, write $`G(T)`$ for the group of $`S`$-morphisms
$`T\to G`$. A homomorphism $`f:G\to H`$ has **central kernel** if

$$
\ker\bigl(G(T)\to H(T)\bigr)\subseteq Z(G(T))
$$

for every $`S`$-scheme $`T`$, where $`Z`$ denotes the group center.

**Definition.** A **central isogeny** is a finite faithfully flat
homomorphism with central kernel. Here faithfully flat means flat and
surjective as a morphism of schemes. Surjectivity on real points is not
required by this definition.

**Definition.** A smooth geometrically connected algebraic group $`G`$
over a field $`k`$ satisfies the **central-isogeny simple-connectedness
condition** if every central isogeny $`H\to G`$ from a smooth geometrically
connected algebraic group over $`k`$ is an isomorphism. For semisimple $`G`$
this is the usual algebraic simple-connectedness condition.

These definitions do not assert existence of a simply connected covering
group, nor do they identify algebraic simple connectedness with topological
simple connectedness of $`G(\mathbb R)`$.
