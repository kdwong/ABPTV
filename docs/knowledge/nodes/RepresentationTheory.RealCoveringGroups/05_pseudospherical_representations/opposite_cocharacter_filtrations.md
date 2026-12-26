---
id: unitary_shimura.opposite_cocharacter_filtrations
title: The intersection of opposite cocharacter filtrations
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.algebraic_cartan_lie_comparison
- unitary_shimura.algebraic_imaginary_centralizer
- unitary_shimura.cocharacter_conjugation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OppositeCocharacterFiltrations
  declarations:
  - Langlands.RealCoveringGroups.cartanInvolution_inverts_stable_splitTorus
  - Langlands.RealCoveringGroups.cocharacterFiltrationAlgebraPoints_map_eq_of_involution
  - Langlands.RealCoveringGroups.inf_cocharacterFiltrationAlgebraPoints_neg_eq_centralizer
  - Langlands.RealCoveringGroups.borelThetaIntersection_cocharacterFiltration_eq_centralizer
verification:
  alignment: pending
---

# The intersection of opposite cocharacter filtrations

Let \(G\) be an affine algebraic group over \(\mathbb R\). For a
cocharacter \(\lambda\colon\mathbb G_m\to G\) and a commutative
\(\mathbb R\)-algebra \(D\), let \(P_\lambda(D)\) denote the
[[node:unitary_shimura.cocharacter_conjugation|weight-filtration subgroup]]
of \(G(D)\). Equivalently, \(x\in P_\lambda(D)\) if the map
\(z\mapsto\lambda(z)x\lambda(z)^{-1}\) extends from
\(\mathbb G_{m,D}\) to \(\mathbb A^1_D\). Write \(-\lambda\) for the
cocharacter \(z\mapsto\lambda(z^{-1})\) and \(Z_G(s)\) for the
scheme-theoretic centralizer of a real point \(s\in G(\mathbb R)\).

**Lemma.** For every algebraic involution \(\vartheta\) of \(G\) and
every commutative \(\mathbb R\)-algebra \(D\),
\[
\vartheta(P_\lambda(D))=P_{\vartheta\circ\lambda}(D).
\]
If a faithful algebraic representation of \(G\) diagonalizes
\(\lambda\), then, for every real \(u>1\),
\[
P_\lambda(D)\cap P_{-\lambda}(D)=Z_G(\lambda(u))(D).
\]

**Proof.** Postcomposition with \(\vartheta\) carries an extension of
the conjugation morphism for \(x\) and \(\lambda\) to an extension of
the conjugation morphism for \(\vartheta(x)\) and
\(\vartheta\circ\lambda\). Applying the same argument to \(\vartheta\)
a second time gives equality.

Let \(m_i\) be the integer weights of \(\lambda\) in a diagonal basis.
The filtrations for \(\lambda\) and \(-\lambda\) impose, respectively,
vanishing of the entries with \(m_i<m_j\) and with \(m_i>m_j\).
In the faithful representation \(\lambda(u)\) has diagonal entries
\(u^{m_i}\). Since \(u>1\), the difference \(u^{m_i}-u^{m_j}\)
is a nonzero real scalar whenever \(m_i\ne m_j\), and its image in
\(D\) is a unit. Commutation with \(\lambda(u)\) is therefore
equivalent to vanishing at all pairs with \(m_i\ne m_j\). \(\square\)

**Proposition.** Let \(T\) be a closed split torus in \(G\), let
\(\vartheta\) be an algebraic involution of \(G\) whose action
\(\theta\) on real points preserves \(T(\mathbb R)\), and suppose that
\(G(\mathbb R)^\theta\) is compact. Then \(\vartheta|_T\) is inversion.
If \(\lambda\) factors through \(T\) and is diagonal in a faithful
algebraic representation, then, for every \(u>1\),
\[
P_\lambda(\mathbb R)\cap\theta(P_\lambda(\mathbb R))
  = Z_G(\lambda(u))(\mathbb R).
\]
If \(G\) is smooth, then for each \(H\) in the image of
\(\operatorname{Lie}(T(\mathbb R))\) in \(\operatorname{Lie}(G(\mathbb R))\),
there exists such a cocharacter \(\lambda\) with
\[
P_\lambda(\mathbb R)\cap\theta(P_\lambda(\mathbb R))
  = Z_G(\exp H)(\mathbb R).
\]

**Proof.** Apply the
[[node:unitary_shimura.algebraic_cartan_lie_comparison|split-torus inversion theorem]]
with the real subgroup \(T(\mathbb R)\). Its intersection with its
\(\theta\)-image is \(T(\mathbb R)\) by stability. Thus
\(\vartheta\circ\lambda=-\lambda\), and the lemma gives the first
intersection formula. For the second, choose the
[[node:unitary_shimura.algebraic_imaginary_centralizer|cocharacter realizing the exponential centralizer]].
It factors through \(T\), is diagonal in a faithful algebraic
representation, and satisfies \(Z_G(\lambda(u))=Z_G(\exp H)\) for
every real \(u>1\). \(\square\)

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OppositeCocharacterFiltrations.lean#L206) includes supplementary proofs for this entry.
