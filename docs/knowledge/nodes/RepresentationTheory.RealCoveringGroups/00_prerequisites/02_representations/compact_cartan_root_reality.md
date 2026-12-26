---
id: unitary_shimura.compact_cartan_root_reality
title: Reality and conjugation of compact Cartan roots
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.compact_cartan_root_spaces
  - unitary_shimura.cartan_decomposition
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanRootReality
  declarations:
    - Langlands.RealCoveringGroups.re_eq_zero_of_negative_invariant_ad_eigenvector
    - Langlands.RealCoveringGroups.re_weight_on_real_cartan_eq_zero
    - Langlands.RealCoveringGroups.conjugate_parts_mem_opposite_weightSpace
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Reality and conjugation of compact Cartan roots

Let \(\mathfrak u\) be a real Lie algebra with a symmetric bilinear
form \(B\) satisfying
\[
B(X,X)<0\quad(X\ne0),\qquad
B([X,Y],Z)=-B(Y,[X,Z]).
\]
Write \(\mathfrak u_{\mathbb C}=\mathbb C\otimes_{\mathbb R}\mathfrak u\).

**Lemma.** If \(X\in\mathfrak u\), \(E\ne0\) belongs to
\(\mathfrak u_{\mathbb C}\), and \([X,E]=zE\) for \(z\in\mathbb C\),
then \(\operatorname{Re}z=0\).

**Proof.** Write \(E=u+iv\) and \(z=a+ib\), with real components.
The eigenvector equation gives
\[
[X,u]=au-bv,\qquad [X,v]=bu+av.
\]
Invariance and symmetry imply
\(B([X,u],u)=B([X,v],v)=0\). Adding the resulting equations gives
\(a(B(u,u)+B(v,v))=0\). Since \(E\ne0\), negative definiteness
makes the parenthesized factor strictly negative. Hence \(a=0\).
\(\square\)

Let \(\mathfrak t\subseteq\mathfrak u\) be a real Lie subalgebra and
put \(\mathfrak a=\mathfrak t_{\mathbb C}\). For
\(\alpha\in\mathfrak a^*\), its ordinary adjoint weight space consists
of those \(E\) satisfying \([H,E]=\alpha(H)E\) for every
\(H\in\mathfrak a\). Real conjugation is given by
\(\overline{u+iv}=u-iv\).

**Proposition.** If an ordinary weight \(\alpha\) takes purely
imaginary values on \(\mathfrak t\), real conjugation carries its
ordinary weight space into the ordinary weight space of \(-\alpha\).
Every nonzero ordinary weight space under the preceding negative-form
hypotheses has this property.

**Proof.** On real \(H\in\mathfrak t\), conjugating
\([H,E]=\alpha(H)E\) gives
\([H,\overline E]=-\alpha(H)\overline E\).
Complex linearity extends this identity to
\(\mathfrak t_{\mathbb C}\). The lemma supplies the required purely
imaginary values whenever the ordinary weight space is nonzero.
\(\square\)

**Corollary.** Suppose that \(\mathfrak g\) is real semisimple with
Cartan involution \(\theta\), and
\(d:\mathfrak u\to\mathfrak g\) is an injective Lie homomorphism
with \(\theta(dX)=dX\) for every \(X\in\mathfrak u\). The preceding
assertions apply to the actual pullback
\(B(X,Y)=B_{\mathfrak g}(dX,dY)\), without requiring a nondegenerate
intrinsic Killing form on \(\mathfrak u\).

**Proof.** The ambient Killing form is symmetric and invariant and is
negative definite on the fixed algebra. Injectivity of \(d\) gives
negative definiteness of its actual pullback. \(\square\)

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/CompactCartanRootReality.lean#L167) includes supplementary proofs for this entry.
