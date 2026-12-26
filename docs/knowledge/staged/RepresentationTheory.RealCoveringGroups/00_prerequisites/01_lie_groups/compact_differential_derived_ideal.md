---
id: unitary_shimura.compact_differential_derived_ideal
title: The actual compact differential in the derived ideal
kind: proposition
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.semisimple_root_normalization
  - unitary_shimura.ambient_cartan_root_normalization
  - root_data.derived_cartan
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactDifferentialDerivedIdeal
  declarations:
    - Langlands.RealCoveringGroups.neg_on_center_of_neg_on_cartan
    - Langlands.RealCoveringGroups.fixedLieSubalgebra_le_derivedSeries_of_neg_on_center
    - Langlands.RealCoveringGroups.exists_compact_differential_derived
    - Langlands.RealCoveringGroups.fixedPart_centralizes_iff_mem_derivedCartan
    - Langlands.RealCoveringGroups.killingForm_neg_on_fixed_of_reductive
    - Langlands.RealCoveringGroups.centralizes_fixedPart_iff_mem_of_reductive_selfCentralizing_fixedPart
verification: {}
---

# The actual compact differential in the derived ideal

Let $`\mathfrak g`$ be a finite-dimensional real Lie algebra whose
radical is central. Put
$`\mathfrak d=[\mathfrak g,\mathfrak g]`$. Let $`\theta`$ be a Lie
automorphism such that $`\theta Z=-Z`$ for every central element $`Z`$.
Let $`\theta_{\mathfrak d}`$ denote the restriction to the actual
ideal $`\mathfrak d`$.

**Proposition.** The fixed algebra of $`\theta`$ lies in
$`\mathfrak d`$. Suppose that
$`d:\mathfrak u\to\mathfrak g`$ is an injective real Lie
homomorphism onto that fixed algebra. There is a unique Lie homomorphism
$`d':\mathfrak u\to\mathfrak d`$ such that
$`\iota d'=d`$, where $`\iota`$ is the actual derived inclusion.
It is injective and has image the fixed algebra of
$`\theta_{\mathfrak d}`$. For every Lie subalgebra $`\mathfrak b`$
of $`\mathfrak g`$,

$$
d^{-1}\mathfrak b=(d')^{-1}(\mathfrak b\cap\mathfrak d).
$$

If the fixed part of $`\mathfrak b`$ is self-centralizing in the fixed
algebra of $`\theta`$, the same assertion holds for
$`\mathfrak b\cap\mathfrak d`$ and
$`\theta_{\mathfrak d}`$. Complexification retains
$`\iota_{\mathbb C}d'_{\mathbb C}=d_{\mathbb C}`$.

**Proof.** Write a fixed element as $`X=Z+Y`$, with $`Z`$ central
and $`Y\in\mathfrak d`$. Then
$`2X=X+\theta X=Y+\theta Y\in\mathfrak d`$, so
$`X\in\mathfrak d`$. Restrict the codomain of $`d`$ accordingly.
The stated image, injectivity, uniqueness, and inverse-image identity follow
from the injectivity of the actual inclusion. Every fixed element of the
ambient algebra has this same unique lift to the derived ideal. Applying
this observation to the vectors in each centralizer condition identifies
the two conditions. The complexified equality follows on pure tensors
and hence everywhere by linearity. $`\square`$

**Corollary.** The hypothesis on the center follows if $`\theta`$ acts
by minus one on a Cartan subalgebra of $`\mathfrak g`$.

**Proof.** The center is contained in every Cartan subalgebra. $`\square`$

**Proposition.** Suppose, in addition, that
$`\theta_{\mathfrak d}`$ is a Cartan involution of the original
derived ideal. For every nonzero $`X\in\mathfrak g^\theta`$, the
original ambient Killing form satisfies $`B_{\mathfrak g}(X,X)<0`$.
If the fixed part of a Cartan subalgebra $`\mathfrak b`$ is
self-centralizing in $`\mathfrak g^\theta`$, then

$$
Z_{\mathfrak g}(\mathfrak b\cap\mathfrak g^\theta)=\mathfrak b.
$$

**Proof.** The fixed algebra lies in $`\mathfrak d`$, by the preceding
proposition. The restriction of $`B_{\mathfrak g}`$ to the derived
ideal is its intrinsic Killing form. Negativity on the fixed algebra
therefore follows from the Cartan involution on $`\mathfrak d`$.

The centralizer assertion holds intrinsically in $`\mathfrak d`$,
using the transferred self-centralizing condition and the Cartan
$`\mathfrak b\cap\mathfrak d`$. Write an arbitrary element of
$`\mathfrak g`$ as a sum of its central and derived components. Its
central component commutes with the whole algebra, so centralizing
$`\mathfrak b\cap\mathfrak g^\theta`$ is equivalent to the derived
component lying in $`\mathfrak b\cap\mathfrak d`$. Every Cartan
contains the center. The centralizer in the whole original algebra is
therefore exactly $`\mathfrak b`$. $`\square`$
