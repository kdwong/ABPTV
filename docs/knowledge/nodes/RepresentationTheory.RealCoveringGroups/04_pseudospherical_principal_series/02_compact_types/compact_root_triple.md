---
id: unitary_shimura.compact_root_triple
title: Normalized triples for roots of the compact Lie algebra
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.compact_cartan_root_reality
  - unitary_shimura.compact_cartan_root_spaces
  - unitary_shimura.compact_fixed_cartan
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRootTriple
  declarations:
    - Langlands.RealCoveringGroups.exists_normalized_compact_root_triple
    - Langlands.RealCoveringGroups.exists_normalized_compact_root_triple_of_fixed_range
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Normalized triples for roots of the compact Lie algebra

Let $`\mathfrak u`$ be a finite-dimensional real Lie algebra with a
symmetric negative definite invariant bilinear form $`B`$. Let
$`\mathfrak t\subseteq\mathfrak u`$ be a real Lie subalgebra such
that $`\mathfrak a=\mathfrak t_{\mathbb C}`$ is a Cartan of
$`\mathfrak u_{\mathbb C}`$. Suppose that its generalized adjoint
root spaces equal their ordinary weight spaces. Write
$`B_{\mathbb C}`$ for the complex bilinear extension of $`B`$.

**Proposition.** For every nonzero root $`\alpha`$ of
$`(\mathfrak u_{\mathbb C},\mathfrak a)`$, there exist
$`u,v,Z\in\mathfrak u`$, $`H_\alpha\in\mathfrak a`$, and
$`s\in\mathbb R_{>0}`$ such that

$$
H_\alpha=iZ,\qquad E=u+iv\in\mathfrak u_{\mathbb C,\alpha},
\qquad F=-u+iv\in\mathfrak u_{\mathbb C,-\alpha},
$$

$$
[H_\alpha,E]=2E,\quad [H_\alpha,F]=-2F,\quad
[E,F]=H_\alpha\ne0,\quad \alpha(H_\alpha)=2,
$$

and

$$
B_{\mathbb C}(X,H_\alpha)=s\alpha(X)
\qquad(X\in\mathfrak a).
$$

**Proof.** Choose a nonzero root vector $`e=u_0+iv_0`$ and put
$`f=-\overline e=-u_0+iv_0`$. The root reality and conjugation theorem
puts $`f`$ in the opposite ordinary root space. Symmetry gives

$$
B_{\mathbb C}(e,f)=-B(u_0,u_0)-B(v_0,v_0)=S>0.
$$

The bracket $`D=[e,f]`$ belongs to the zero root space
$`\mathfrak a`$ and equals $`iZ_0`$ for a real $`Z_0`$.
Invariance gives $`B_{\mathbb C}(D,X)=S\alpha(X)`$.
Since $`\alpha\ne0`$, this excludes $`D=0`$. Negative definiteness
therefore gives

$$
B_{\mathbb C}(D,D)=-B(Z_0,Z_0)>0.
$$

Consequently $`\alpha(D)=q`$ is positive real. Set
$`r=\sqrt{2/q}`$, $`E=re`$, $`F=rf`$, and
$`H_\alpha=r^2D`$. The root identities give all normalized brackets
and $`\alpha(H_\alpha)=2`$. Taking
$`u=ru_0`$, $`v=rv_0`$, $`Z=r^2Z_0`$, and $`s=r^2S`$ gives
the displayed real coordinates and the positive pairing identity.
$`\square`$

**Corollary.** Let $`\mathfrak g`$ be real semisimple with Cartan
involution $`\theta`$, and let
$`d:\mathfrak u\to\mathfrak g`$ be an injective Lie homomorphism
onto $`\mathfrak g^\theta`$. Let $`\mathfrak b\subseteq\mathfrak g`$
be a real Cartan whose fixed part is self-centralizing in
$`\mathfrak g^\theta`$. Then the proposition applies to the actual
inverse-image Cartan $`\mathfrak t=d^{-1}\mathfrak b`$ and the actual
form $`B(X,Y)=B_{\mathfrak g}(dX,dY)`$.

**Proof.** The fixed-Cartan theorem gives the required Cartan property.
The actual pullback is symmetric, negative definite, and invariant.
The ordinary root-space theorem applies to this same original
complexified map and inverse-image Cartan. The proposition now gives
the assertions. $`\square`$
