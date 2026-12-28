---
id: unitary_shimura.split_normalizer
title: A single Weyl element for the normalizer
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.split_orbit
- harish_chandra.fixed_complex_span
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.SplitNormalizer
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.split_normalizer
---

# A single Weyl element for the normalizer

**Theorem.** Put $`A(x)=-H(x)`$ and let $`\mathfrak a_{\mathbb C}`$ be
the complex span of its values on real directions. Suppose that
$`\mathrm{Ad}(k)`$ preserves $`\mathfrak a_{\mathbb C}`$, and that
both $`A(x)`$ and $`\mathrm{Ad}(k^{-1})A(x)`$ are real for a fixed
conjugation and every $`x`$. Then a single restricted Weyl element $`w`$
satisfies

$$
\mathrm{Ad}(k^{-1})A(x)=A(x\circ w)
$$

for all $`x`$.

**Proof.** The restriction of $`\mathrm{Ad}(k)`$ to the complex
span is bijective by finite dimensionality. Apply the lemma on real
directions to $`\mathrm{Ad}(k^{-1})A(x)`$. The orbit theorem
gives a Weyl element for each $`x`$. For fixed $`w`$, the directions
satisfying the displayed identity form a real linear subspace.
These finitely many subspaces cover the entire space, so one of them
is the entire space. $`\square`$
