---
id: unitary_shimura.fundamental_cartan_normalizer
title: Fundamental Cartan normalizers and imaginary root signs
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.highest_weight_spectral_comparison
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.FundamentalCartanNormalizer
  declarations:
    - Langlands.RealCoveringGroups.exists_rootEquiv_preserving_involution_signs
    - Langlands.RealCoveringGroups.exists_rootEquiv_preserving_signs_of_normalizes
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Fundamental Cartan normalizers and imaginary root signs

Let $`\mathfrak g`$ be a finite-dimensional real semisimple Lie
algebra with Cartan involution $`\theta`$. Let
$`\mathfrak b\subseteq\mathfrak g`$ be a Cartan, and suppose that
$`\mathfrak t=\mathfrak b\cap\mathfrak g^\theta`$ is
self-centralizing in $`\mathfrak g^\theta`$.

**Proposition.** If a real Lie automorphism $`c`$ satisfies
$`c\mathfrak t=\mathfrak t`$, then $`c\mathfrak b=\mathfrak b`$.

**Proof.** The established centralizer theorem gives
$`Z_{\mathfrak g}(\mathfrak t)=\mathfrak b`$. For
$`X\in\mathfrak b`$ and $`Y\in\mathfrak t`$, write
$`Y=cZ`$ with $`Z\in\mathfrak t`$. Then
$`[cX,Y]=c[X,Z]=0`$, so $`cX\in\mathfrak b`$.
Applying the same argument to the inverse proves equality.
$`\square`$

**Proposition (Root signs under Cartan transport).** Let
$`\mathfrak l`$ be a finite-dimensional complex Lie algebra with
nondegenerate Killing form, let $`\mathfrak a`$ be a Cartan, and
let $`c,\vartheta`$ be complex Lie automorphisms which commute.
Put $`\mathfrak a'=c\mathfrak a`$. There is a bijection $`F`$
between their roots which transports coroots by $`c`$, preserves
canonical squared root lengths, and satisfies, for every root
$`\alpha`$ and every $`\varepsilon\in\mathbb C`$,

$$
\left.\vartheta\right|_{\mathfrak l_\alpha}
  =\varepsilon\mathrm{id}
\quad\Longleftrightarrow\quad
\left.\vartheta\right|_{\mathfrak l_{F\alpha}}
  =\varepsilon\mathrm{id}.
$$

In particular, the signs defining compact and noncompact imaginary
roots are preserved by the same root transport.

**Proof.** Use the established root equivalence under complex Cartan
transport, for which
$`c(\mathfrak l_\alpha)=\mathfrak l_{F\alpha}`$.
If $`Z=cX`$ belongs to the latter root space, then
$`\vartheta Z=c\vartheta X`$. This proves the forward implication.
Injectivity of $`c`$ proves the reverse implication. The coroot and
length assertions are those of the same root equivalence.
$`\square`$

For a root $`\alpha`$, write $`\ell(\alpha)`$ for its canonical
squared length. Put

$$
\begin{aligned}
S_1&=\lbrace\alpha:\vartheta X=-X\text{ for all }X\in\mathfrak l_\alpha\rbrace,\\
S_2&=\lbrace\alpha\in S_1:\ell(\gamma)\leq\ell(\alpha)
       \text{ for every root }\gamma\rbrace\\
&\quad\cup\lbrace\alpha:\vartheta X=X\text{ for all }X\in\mathfrak l_\alpha,
       \space\ell(\alpha)<\ell(\gamma)\text{ for some root }\gamma\rbrace.
\end{aligned}
$$

For $`j=1,2`$, define $`D_j=\lbrace\alpha^\vee:\alpha\in S_j\rbrace`$.

**Corollary (The two tested coroot sets).** If additionally
$`c\mathfrak a=\mathfrak a`$, then $`cD_j=D_j`$ for
$`j=1,2`$. When $`\vartheta`$ is the complexification of a Cartan
involution preserving $`\mathfrak a`$, on each irreducible component
these are the two coroot sets occurring in the highest-weight
criterion: all noncompact imaginary coroots, and the union of
noncompact long imaginary coroots with compact strictly short
imaginary coroots.

**Proof.** The root equivalence is now a permutation of the original
root set. It preserves the two displayed root-space signs and each
canonical squared length. It consequently preserves both $`S_j`$.
Since $`c(\alpha^\vee)=(F\alpha)^\vee`$, it preserves both
coroot sets. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/04_pseudospherical_principal_series/02_compact_types/fundamental_cartan_normalizer.md) includes supplementary proofs for this entry.
