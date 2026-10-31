---
id: unitary_shimura.pseudospherical_types
title: Pseudospherical and Petite Compact Types
kind: definition
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.notation
- unitary_shimura.finite_central_character
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: "Definitions 4.4 and 4.9, Lemmas 4.5, 4.11, 4.19-4.20 and 5.1, Proposition 5.2; pp. 710-718"
    format: section
    note: "Rank-one normalization, pseudospherical types, and the unique compact extension."
generality:
  reviewed: true
  prompt: "Are the general split-group definitions distinguished from the theorem for the specified nontrivial double covers?"
  verdict: "The definitions allow the trivial double cover of a split linear group; the extension proposition is stated under the simply connected simple hypothesis used in Section 5."
tags:
- unitary-shimura
- abptv
---

# Pseudospherical and Petite Compact Types

Use the [[node:unitary_shimura.notation|group, root, and compact-subgroup conventions]]. In this definition, the group \(G\) may be any split real form of a connected reductive algebraic group, and \(\widetilde G\) may be its trivial double cover. A genuine representation of the trivial cover \(G\times\{\pm1\}\) is identified with a representation of \(G\).

Put \(\mathfrak k=\operatorname{Lie}(K)\), regarded as a real Lie algebra.

**Definition.** For each root \(\alpha\), choose a nonzero homomorphism
\[
\varphi_\alpha:\mathfrak{sl}_2(\mathbb R)\longrightarrow\mathfrak g_0
\]
that sends \(\operatorname{diag}(1,-1)\) to \(\alpha^\vee\), the upper root space into the real root space \(\mathfrak g_\alpha\cap\mathfrak g_0\), and \(\mathfrak{so}(2)\) into \(\mathfrak k\). Require \(\varphi_\alpha\) to intertwine the negative-transpose involution with the Cartan involution. Put
\[
Z_\alpha=\varphi_\alpha
\begin{pmatrix}0&1\\-1&0\end{pmatrix},
\qquad
\widetilde m_\alpha=\exp_{\widetilde G}(\pi Z_\alpha).
\]
The element \(Z_\alpha\) is determined up to sign. The root \(\alpha\) is **metaplectic** if the corresponding homomorphism from the connected double cover of \(\operatorname{SL}(2,\mathbb R)\) into \(\widetilde G\) does not factor through \(\operatorname{SL}(2,\mathbb R)\).

If \(\alpha\) is metaplectic, then \(\widetilde m_\alpha^2=\epsilon\), where \(\epsilon\) is the nontrivial element of the covering kernel. Otherwise \(\widetilde m_\alpha^2=1\), and \(\widetilde m_\alpha\) is independent of the sign of \(Z_\alpha\).

**Definition.** An irreducible complex representation \(\widetilde\delta\) of \(\widetilde M\) is **pseudospherical** if \(-1\) is not an eigenvalue of \(\widetilde\delta(\widetilde m_\alpha)\) for any root \(\alpha\).

An irreducible complex representation \(\mu\) of \(\widetilde K\) has **level at most \(c\)**, for \(c\geq0\), if every eigenvalue \(\gamma\) of \(d\mu(iZ_\alpha)\), for every root \(\alpha\), satisfies \(|\gamma|\leq c\). Here \(d\mu\) is extended complex linearly to \(\mathfrak k_\mathbb C\). The representation \(\mu\) is called **pseudospherical**, **fine**, or **petite** when its level is at most \(1/2\), \(1\), or \(2\), respectively. A representation of \(\widetilde G\) is pseudospherical if it contains a pseudospherical \(\widetilde K\)-type.

**Lemma.** Suppose that \(G\) is the split real form of a simple simply connected algebraic group and that \(\widetilde G\) is its nontrivial connected double cover.

1. If the root system is not of type \(G_2\), a root is metaplectic if and only if it is long. In type \(G_2\), every root is metaplectic.
2. For every nonmetaplectic root \(\beta\), the element \(\widetilde m_\beta\) is central in \(\widetilde M\).
3. An irreducible genuine representation \(\widetilde\delta\) is pseudospherical if and only if \(\widetilde\delta(\widetilde m_\beta)=\operatorname{id}\) for every nonmetaplectic root \(\beta\).
4. The Weyl group fixes the isomorphism class of every irreducible genuine pseudospherical representation of \(\widetilde M\).

**Proof.** The first assertion is the covering-group theorem cited in [ABPTV, Lemma 4.5]. For \(m\in\widetilde M\), conjugation sends \(Z_\beta\) to \(Z_\beta\) or \(-Z_\beta\). Since \(\widetilde m_\beta^{-1}=\widetilde m_\beta\) for a nonmetaplectic root, exponentiation proves the second assertion. The operator \(\widetilde\delta(\widetilde m_\beta)\) then has eigenvalues in \(\{\pm1\}\), so excluding \(-1\) is equivalent to its being the identity. For a metaplectic root, genuineness gives
\(\widetilde\delta(\widetilde m_\alpha)^2=-\operatorname{id}\); its eigenvalues are therefore \(\pm i\), and the pseudospherical condition is automatic.

For the last assertion, irreducible genuine representations of \(\widetilde M\) are determined by their central characters, by the [[node:unitary_shimura.finite_central_character|finite central-character theorem]] ([ABPTV, Proposition 2.2]). Conjugation by a representative \(\exp(\pi Z_\alpha/2)\) fixes that character: for a nonmetaplectic root the possible additional factor is \(\widetilde m_\alpha\), on which the character is trivial; for a metaplectic root the centrality of the element being conjugated forces the relevant root character to equal \(1\). This is the calculation of equations (4.12)-(4.16). Thus every simple reflection fixes the central character, and hence the isomorphism class. \(\square\)

**Proposition ([ABPTV, Proposition 5.2]).** Under the hypotheses of the preceding lemma, every irreducible pseudospherical representation \(\widetilde\delta\) of \(\widetilde M\) extends to a unique irreducible pseudospherical representation \(\mu_0=\mu(\widetilde\delta)\) of \(\widetilde K\). Restriction and extension give mutually inverse bijections on isomorphism classes.

**Proof.** On an eigenspace of \(\widetilde\delta(\widetilde m_\alpha)\) with eigenvalue \(1\), \(i\), or \(-i\), the operator \(d\mu_0(Z_\alpha)\) is forced to have eigenvalue \(0\), \(i/2\), or \(-i/2\), respectively. Indeed, exponentiation gives the specified eigenvalue of \(\widetilde m_\alpha\), and the level bound excludes every other logarithm. The elements \(Z_\alpha\), with one root chosen from each pair \(\{\alpha,-\alpha\}\), span \(\mathfrak k\). This proves uniqueness.

Existence requires that these operators respect the Lie brackets and have the required periods. ABPTV verifies the bracket relations by restriction to the root subgroups of types \(A_1\times A_1\), \(A_2\), \(B_2\), and \(G_2\), using the explicit compact representations in Tables 1 and 2. The proof on pp. 717-718 then constructs a maximal torus from strongly orthogonal roots. On its covering product of circles, the prescribed half-integral weights exponentiate; the representation of \(\widetilde M\) shows that the kernel of this product map acts trivially. The representation therefore descends to the maximal torus and integrates to \(\widetilde K\). These rank-two and period calculations are the existence argument, rather than consequences of the eigenvalue prescription alone. \(\square\)

**Remark.** In the two families \(G\simeq\operatorname{Spin}(2n+1,2n)\) and \(G\simeq\operatorname{Sp}(4n,\mathbb R)\), there are two genuine pseudospherical \(\widetilde M\)-representations having the same character on \(Z(\widetilde G)\). A character of \(Z(\widetilde G)\) therefore does not specify \(\widetilde\delta\) in these families. The negation in the hypothesis of [ABPTV, Lemma 5.1](1), p. 715, is essential.

**Proposition (linear groups; ABPTV, Lemmas 4.19-4.20).** Let \(H\) be the group of real points of a connected reductive algebraic group split over \(\mathbb R\); the real Lie group \(H\) need not be connected. Fix a split Cartan subgroup \(A_H\), a compatible maximal compact subgroup \(K_H\), and put \(M_H=A_H\cap K_H\). A character \(\delta:M_H\to\mathbb C^\times\) is pseudospherical if and only if
\[
\delta|_{M_H\cap H^0}=1.
\]
Equivalently, \(\delta\) is the restriction of a character of the finite component group \(H/H^0\). An irreducible representation of \(K_H\) is pseudospherical if and only if it is trivial on \(K_H\cap H^0=K_H^0\).

For normalized principal series and their distinguished constituents, one has
\[
I_H(\delta,\nu)|_{H^0}\simeq I_{H^0}(1,\nu),
\qquad
J_H(\delta,\nu)|_{H^0}\simeq J_{H^0}(1,\nu).
\]
In particular, unitarizability of \(J_H(\delta,\nu)\) is independent of the pseudospherical character \(\delta\). These assertions apply to the possibly disconnected associated linear group \(G^\sharp\).

**Proof.** In a linear group, the operators corresponding to \(iZ_\alpha\) have integral eigenvalues, and the elements \(m_\alpha=\alpha^\vee(-1)\) generate \(M_H\cap H^0\). The pseudospherical condition on a character is therefore equivalent to being trivial on that subgroup. The natural map \(M_H\to H/H^0\) is surjective and has kernel \(M_H\cap H^0\), which gives the character formulation. For a compact representation, the level bound \(1/2\) forces all these integral eigenvalues to vanish. The \(Z_\alpha\) span the semisimple compact Lie algebra; a split central torus contributes no nonzero compact Lie algebra. Thus the representation is trivial on \(K_H^0\), and the converse is immediate.

The identity \(H=H^0A_H\) identifies the restriction of the normalized principal series with the spherical principal series of \(H^0\). For the distinguished constituent, the restriction theorem is [ABPTV, Lemma 4.20](2); its irreducibility uses the multiplicity-one spherical compact type. Alternatively, the independence of unitarizability follows by tensoring with the relevant character of \(H/H^0\). That group is finite, so the character has absolute value one and the tensor operation preserves positive definite invariant forms. \(\square\)

**Source.** J. Adams, D. Barbasch, A. Paul, P. Trapa, and D. A. Vogan, Jr., *Unitary Shimura correspondences for split real groups*, J. Amer. Math. Soc. **20** (2007), 701-751, Definitions 4.4 and 4.9, Lemmas 4.5, 4.11, 4.19-4.20 and 5.1, and [ABPTV, Proposition 5.2]. [DOI](https://doi.org/10.1090/S0894-0347-06-00530-3).
