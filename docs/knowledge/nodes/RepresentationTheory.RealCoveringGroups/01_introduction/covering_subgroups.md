---
id: unitary_shimura.covering_subgroups
title: "Central double covers and inverse images of subgroups"
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses: []
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroups
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanFiniteness
  declarations:
    - Langlands.RealCoveringGroups.preimage_proj_surjective
    - Langlands.RealCoveringGroups.preimage_proj_kernel_iff
    - Langlands.RealCoveringGroups.preimage_proj_isCoveringMap
    - Langlands.RealCoveringGroups.proj_ker_finite
    - Langlands.RealCoveringGroups.preimage_proj_comp_ker_finite
    - Langlands.RealCoveringGroups.proj_isProperMap
    - Langlands.RealCoveringGroups.preimage_compactSpace
    - Langlands.RealCoveringGroups.finite_preimage_of_finite
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Inverse-image convention immediately after Definition 1.1, p. 702; Definition
      4.1, pp. 709-710
generality:
  reviewed: true
  prompt: "Does the restriction require Lie-group hypotheses or closedness of the subgroup?"
  verdict: "The restriction statement applies to every subgroup of every topological group and needs only the stated covering-map hypothesis. Smooth and algebraic-group assertions are separate."
tags:
  - unitary-shimura
  - abptv
---

# Central double covers and inverse images of subgroups

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Inverse-image convention immediately after [Definition 1.1](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 702; [Definition 4.1](https://doi.org/10.1090/S0894-0347-06-00530-3), pp. 709-710. The paper writes the inverse image of a subgroup under the covering projection with a tilde. This entry proves the restricted-cover and subgroup identities implicit in that notation.

Let $`G`$ and $`E`$ be groups endowed with topologies. Let $`p:E\to G`$ be a surjective
homomorphism with central kernel $`\lbrace1,\epsilon\rbrace`$, where $`\epsilon\ne1`$
and $`\epsilon^2=1`$. Suppose that $`p`$ is a covering map: every point of $`G`$
has an open neighbourhood whose inverse image is a disjoint union of open
sets mapped homeomorphically onto that neighbourhood.

For every subgroup $`H\subseteq G`$, equip $`H`$ and $`\widetilde H=p^{-1}(H)`$
with their subspace topologies. The restricted homomorphism
$`p_H:\widetilde H\to H`$ is surjective and is a covering map. Its kernel
consists exactly of the two elements represented by $`1`$ and $`\epsilon`$.
In particular, both $`\ker p`$ and the kernel of the composite
$`\widetilde H\hookrightarrow E\xrightarrow{p}G`$ are finite, without a
finiteness assumption on either ambient group.

**Proof.** Surjectivity follows by choosing a preimage under $`p`$ of an
element of $`H`$; that preimage belongs to $`p^{-1}(H)`$. Intersect an evenly
covered open neighbourhood in $`G`$ with $`H`$, and intersect each of its
sheets with $`p^{-1}(H)`$. The restricted homeomorphisms give an evenly
covered neighbourhood in the subspace topology of $`H`$. The kernel assertion
is the original kernel assertion restricted to $`p^{-1}(H)`$. The original
kernel is contained in the finite set $`\lbrace1,\epsilon\rbrace`$, and the kernel of
the composite injects into that original kernel. This proves both finiteness
assertions. $`\square`$

**Proposition.** Suppose in addition that $`E`$ is a topological group.
The projection $`p`$ is proper. In particular, if $`H`$ is compact, then
the original subgroup $`\widetilde H`$ is compact.

**Proof.** A surjective covering map is continuous and open, hence is
a quotient map. For every subset $`F\subseteq E`$,

$$
p^{-1}(p(F))=F\cup\epsilon F.
$$

Indeed, $`p(x)=p(y)`$ if and only if $`xy^{-1}`$ belongs to
$`\lbrace1,\epsilon\rbrace`$. If $`F`$ is closed, then its translate $`\epsilon F`$
is closed, and the quotient property shows that $`p(F)`$ is closed.
Every fiber is a translate of the finite kernel and therefore compact.
The criterion for properness by closedness and compactness of the fibers
now gives the assertion. Apply properness to the compact subset $`H`$ of
$`G`$. This completes the proof. $`\square`$

For Lie-group applications the smooth structures and smoothness of $`p`$
are additional hypotheses. This proposition neither constructs those
structures nor identifies real points of an algebraic group with a Lie group.

**Corollary.** If $`H`$ is finite, then $`\widetilde H`$ is finite.

**Proof.** The fibers of $`p_H`$ are translates of its kernel of order
two. The domain is the union of these fibers over the finite set $`H`$.
This completes the proof. $`\square`$
