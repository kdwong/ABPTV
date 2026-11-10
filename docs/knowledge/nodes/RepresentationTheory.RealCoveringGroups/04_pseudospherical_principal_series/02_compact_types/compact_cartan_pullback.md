---
id: unitary_shimura.compact_cartan_pullback
title: Pullback of ambient Cartan comparisons to the represented subgroup
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.highest_weight_spectral_comparison
  - unitary_shimura.one_parameter_subgroups
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanPullback
  declarations:
    - Langlands.RealCoveringGroups.injective_complexification_of_injective
    - Langlands.RealCoveringGroups.mem_complexified_comap_iff
    - Langlands.RealCoveringGroups.isNilpotent_complexified_comap_of_injective
    - Langlands.RealCoveringGroups.adjoint_comparisons_on_complexified_comap
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Pullback of ambient Cartan comparisons to the represented subgroup

Let \(f:K\to G\) be a smooth homomorphism of finite-dimensional real
Lie groups with finite kernel. Write \(d=df_1\), and let
\(c=d_{\mathbb C}\) be its complex-linear extension. Let
\(\mathfrak b\subseteq\operatorname{Lie}(G)\) be a nilpotent Lie
subalgebra, and put
\[
\mathfrak a=d^{-1}(\mathfrak b).
\]
Complexification of a real Lie subalgebra means its image in the
complexification of the ambient Lie algebra. Thus
\(\mathfrak a_{\mathbb C}\) and \(\mathfrak b_{\mathbb C}\) are
the subalgebras supplied by
[[node:unitary_shimura.highest_weight_spectral_comparison|the scalar-extension construction]].

**Lemma.** The map \(c\) is injective,
\[
c^{-1}(\mathfrak b_{\mathbb C})=\mathfrak a_{\mathbb C},
\]
and \(\mathfrak a_{\mathbb C}\) is nilpotent.

**Proof.** A smooth homomorphism with finite kernel has injective
[[node:unitary_shimura.one_parameter_subgroups|differential]].
Every vector in a complexification is the sum of its real part and
\(i\) times its imaginary part. Both part maps commute with the
complexification of a real-linear map. Hence injectivity of \(d\)
implies injectivity of \(c\). The same identities show that \(cX\)
belongs to \(\mathfrak b_{\mathbb C}\) if and only if the real and
imaginary parts of \(X\) belong to \(d^{-1}(\mathfrak b)\). This proves
the inverse-image identity. The restriction of \(d\) embeds
\(\mathfrak a\) in the nilpotent Lie algebra \(\mathfrak b\), so
\(\mathfrak a\) is nilpotent. Nilpotence is preserved by scalar
extension and by passage to a homomorphic image. Therefore
\(\mathfrak a_{\mathbb C}\) is nilpotent. \(\square\)

Let \((Z_j)_{j\in J}\) be a family in \(\operatorname{Lie}(K)\).
Let \(D\subseteq\mathfrak b_{\mathbb C}\), and define
\[
D_K=\{X\in\mathfrak a_{\mathbb C}:cX\in D\}.
\]

**Proposition.** Suppose that both of the following assertions hold:
for every \(j\in J\) there are \(H\in D\) and \(k\in K\) with
\(H=\pm\operatorname{Ad}_G(f(k))(i\,dZ_j)\); and for every \(H\in D\)
there are \(j\in J\) and \(k\in K\) with the same equality.
Then \(c\) induces a bijection from \(D_K\) onto \(D\). Moreover, for
every \(j\in J\) there are \(X\in D_K\) and \(k\in K\) with
\[
X=\pm\operatorname{Ad}_K(k)(iZ_j),
\]
and every \(X\in D_K\) has this form.

**Proof.** Naturality of the differential of conjugation gives
\[
c\bigl(\operatorname{Ad}_K(k)z\bigr)
=\operatorname{Ad}_G(f(k))\,c(z)
\]
for every \(z\in\mathbb C\otimes_{\mathbb R}\operatorname{Lie}(K)\).
If \(H=\pm\operatorname{Ad}_G(f(k))(i\,dZ_j)\) belongs to \(D\),
put \(z=\pm\operatorname{Ad}_K(k)(iZ_j)\), with the same sign.
Then \(cz=H\). By the lemma, \(z\in\mathfrak a_{\mathbb C}\);
therefore \(z\in D_K\). The two ambient comparisons give surjectivity
and the forward comparison in \(K\).

Conversely, let \(X\in D_K\). Apply the ambient converse to \(cX\).
Naturality identifies its expression with
\(c(\pm\operatorname{Ad}_K(k)(iZ_j))\). Injectivity of \(c\) gives
the required expression for \(X\). The same injectivity, together
with surjectivity, proves the asserted bijection. \(\square\)
