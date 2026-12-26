---
id: unitary_shimura.compact_root_system_and_base
title: The original compact root system and its prescribed base
kind: proposition
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.complexified_reductive_lie_algebra
  - unitary_shimura.reductive_cartan_root_system
  - unitary_shimura.compact_fixed_cartan
  - root_data.embedded_base_cartan_element
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRootSystemAndBase
  declarations:
    - Langlands.RealCoveringGroups.exists_compact_rootSystem_with_base_element
verification: {}
---

# The original compact root system and its prescribed base

Let $`\mathfrak g`$ be a finite-dimensional real semisimple Lie
algebra with Cartan involution $`\theta`$. Let
$`d:\mathfrak u\to\mathfrak g`$ be an injective Lie homomorphism
onto the fixed algebra, and let $`\mathfrak b`$ be a fundamental
Cartan whose fixed part is self-centralizing. Put
$`\mathfrak t=d^{-1}\mathfrak b`$,
$`\mathfrak a=\mathfrak t_{\mathbb C}`$, and
$`\mathfrak u'= [\mathfrak u_{\mathbb C},\mathfrak u_{\mathbb C}]`$.

**Proposition.** The original nonzero roots of
$`(\mathfrak u_{\mathbb C},\mathfrak a)`$ index a reduced
crystallographic root system on their span in $`\mathfrak a^*`$,
paired with $`\mathfrak a\cap\mathfrak u'`$. Its roots are the
original root functionals, and its coroots are the canonical coroots
in the actual derived Cartan. For every prescribed base $`\Delta`$
there exists $`H_0\in\mathfrak a`$ such that each original root
evaluates to its integer height relative to $`\Delta`$. These
evaluations are real and nonzero, and are positive exactly on the
prescribed positive roots.

**Proof.** The fixed-Cartan theorem makes $`\mathfrak a`$ a
Cartan. The actual negative ambient Killing pullback shows that
$`\mathfrak u`$, and hence its complexification, has central
radical. Apply the root system construction for the original
reductive Cartan, using its actual derived inclusion and the original
root-span inclusion in $`\mathfrak a^*`$. Apply the embedded-base
Cartan-element theorem to this latter inclusion. $`\square`$
