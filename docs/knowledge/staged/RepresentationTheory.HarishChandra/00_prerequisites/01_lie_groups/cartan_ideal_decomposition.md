---
id: unitary_shimura.cartan_ideal_decomposition
title: The prescribed Cartan in the original simple ideals
kind: proposition
status: staged
primary_topic: RepresentationTheory.HarishChandra
topics:
  - RepresentationTheory.HarishChandra
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.cartan_involution_ideals
  - root_data.derived_cartan
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanIdealDecomposition
  declarations:
    - Langlands.RealCoveringGroups.exists_lieEquiv_prod_of_isCompl_ideals
    - Langlands.RealCoveringGroups.exists_mem_cartan_ideals_add
    - Langlands.RealCoveringGroups.isCartanSubalgebra_comap_of_complementary_ideal
    - Langlands.RealCoveringGroups.exists_mem_fixed_cartan_ideals_add
    - Langlands.RealCoveringGroups.fixedPart_centralizes_iff_mem_complementary_ideal
verification: {}
---

# The prescribed Cartan in the original simple ideals

Let $`F`$ be a characteristic-zero field and let $`\mathfrak g`$ be
a finite-dimensional semisimple Lie algebra over $`F`$,
let $`\mathfrak b`$ be a Cartan subalgebra, and let
$`\mathfrak i,\mathfrak j`$ be complementary ideals. Thus
$`\mathfrak g=\mathfrak i\oplus\mathfrak j`$ as a vector space.
The two ideals commute. Write $`p_{\mathfrak i}`$ and
$`p_{\mathfrak j}`$ for these actual direct-sum projections.

**Proposition.** Both projections are Lie homomorphisms and preserve
$`\mathfrak b`$. The intersections
$`\mathfrak b_{\mathfrak i}=\mathfrak b\cap\mathfrak i`$ and
$`\mathfrak b_{\mathfrak j}=\mathfrak b\cap\mathfrak j`$ are Cartan
subalgebras of the corresponding original ideals, and

$$
\mathfrak b=\mathfrak b_{\mathfrak i}\oplus\mathfrak b_{\mathfrak j}.
$$

Suppose now that $`F=\mathbb R`$, that $`\theta`$ is a Cartan involution,
and that the fixed part
of $`\mathfrak b`$ is self-centralizing in $`\mathfrak g^\theta`$.
The actual fixed part decomposes under the same projections, and the fixed
part of $`\mathfrak b_{\mathfrak i}`$ is self-centralizing in
$`\mathfrak i^\theta`$; the same holds for $`\mathfrak j`$.

**Proof.** Disjoint ideals commute, so addition identifies their direct
product with $`\mathfrak g`$ as a Lie algebra. The projections are
therefore Lie homomorphisms. For $`H,Y\in\mathfrak b`$,

$$
[p_{\mathfrak i}H,Y]
=[p_{\mathfrak i}H,p_{\mathfrak i}Y]
=p_{\mathfrak i}[H,Y]=0.
$$

Hence $`p_{\mathfrak i}H`$ normalizes $`\mathfrak b`$, and belongs
to $`\mathfrak b`$ by self-normalization. The other projection is
treated identically. Each intersection is nilpotent. An element of
$`\mathfrak i`$ normalizing $`\mathfrak b_{\mathfrak i}`$ normalizes
$`\mathfrak b`$, since it commutes with $`\mathfrak j`$, and must
therefore belong to $`\mathfrak b_{\mathfrak i}`$. Thus each
intersection is Cartan.

The Cartan involution preserves both ideals by the preceding proposition.
Uniqueness of the direct-sum decomposition shows that the projections
commute with $`\theta`$. Consequently the decomposition restricts to
the fixed part. If a fixed element of $`\mathfrak i`$ centralizes the
fixed part of $`\mathfrak b_{\mathfrak i}`$, it also commutes with
$`\mathfrak j`$, and hence centralizes the whole fixed part of
$`\mathfrak b`$. The original centralizer condition places that element
in $`\mathfrak b\cap\mathfrak i`$. The converse follows from
commutativity of $`\mathfrak b`$. $`\square`$
