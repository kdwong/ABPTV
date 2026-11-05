---
id: unitary_shimura.pseudospherical_weyl_invariance
title: Metaplectic roots, centrality, and Weyl invariance of pseudospherical types
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.root_endpoint_and_weyl_comparisons
- unitary_shimura.algebraic_root_homomorphisms
- unitary_shimura.compact_root_rotation_construction
- unitary_shimura.integrated_root_rotation_periods
- unitary_shimura.pseudospherical_types
- unitary_shimura.finite_central_character
- unitary_shimura.metaplectic_roots
- unitary_shimura.algebraic_cartan_lie_comparison
- unitary_shimura.compact_cover_connectedness
- unitary_shimura.covering_cartan_endpoint_generation
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 4.5, p. 710; Lemma 4.8, p. 711; and Lemma 4.11, pp. 712-713
  - artifact: adams-nonlinear-covers-2004
    locator: Theorem 1.6; proof in Section 5
  - artifact: milne-algebraic-groups-2022
    locator: Theorem 21.51 and Note 21.56
generality:
  reviewed: true
  prompt: Are all source restrictions retained, without claiming these geometric or analytic assertions follow from
    the spectral definitions?
  verdict: Lemmas 4.5 and 4.8 retain their simple simply connected nontrivial-cover hypotheses. Lemma 4.11 is stated separately in the general reductive setting of Definition 4.1, including its character action. Free and pairwise transitive action does not assert nonemptiness. The original root-length criterion, commutator, centrality, Weyl invariance, and character action have Lean witnesses.
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalMetaplecticRootCriterion
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPseudosphericalRootFamily
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPseudosphericalWeylInvariance
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPseudosphericalClassAction
  declarations:
    - Langlands.RealCoveringGroups.exists_original_metaplectic_root_criterion
    - Langlands.RealCoveringGroups.exists_original_prescribedRootElements_commutator
    - Langlands.RealCoveringGroups.exists_original_pseudospherical_centrality_and_weyl
    - Langlands.RealCoveringGroups.exists_original_pseudospherical_class_action
verification:
  statement: accepted
  proof: accepted
  alignment: pending
---

# Metaplectic roots, centrality, and Weyl invariance of pseudospherical types

Let $\mathbf G$ be a connected split reductive real algebraic group, let $G=\mathbf G(\mathbb R)$, and let $p:\widetilde G\to G$ be a central double cover with kernel $\{1,\epsilon\}$. Choose a compatible Cartan involution $\theta$ and a $\theta$-stable split maximal torus $A$. Put
$$
K=G^\theta,\qquad M=A\cap K=A[2],\qquad \widetilde M=p^{-1}(M).
$$
The equality $M=A[2]$ follows from the [[node:unitary_shimura.algebraic_cartan_lie_comparison|split-Cartan comparison]], so $\widetilde M$ is finite. Use the normalized root rotations $\gamma_\alpha$ of [[node:unitary_shimura.compact_root_rotation_construction|Theorem II]], and write
$$
\widetilde m_\alpha=\gamma_\alpha(\pi),\qquad
\widetilde s_\alpha=\gamma_\alpha(\pi/2).
$$
A root is [[node:unitary_shimura.metaplectic_roots|metaplectic]] when the pullback of $p$ along its normalized homomorphism $\operatorname{SL}_2(\mathbb R)\to G$ is a nontrivial double cover.

An irreducible complex representation $\delta$ of $\widetilde M$ is **genuine** if $\delta(\epsilon)=-\operatorname{id}$. It is **pseudospherical** if $\delta(\widetilde m_\alpha)$ has no eigenvalue $-1$ for every root $\alpha$. Its central character $\chi_\delta:Z(\widetilde M)\to\mathbb C^\times$ is determined by $\delta(z)=\chi_\delta(z)\operatorname{id}$. The [[node:unitary_shimura.root_endpoint_and_weyl_comparisons|normalizer comparison]] identifies $W=N_K(A)/M$ with the algebraic Weyl group. Conjugation by lifts of normalizer elements defines its action on representation isomorphism classes.

**Lemma (ABPTV 4.5).** Suppose that $\mathbf G$ is simple and simply connected and that $\widetilde G$ is connected. Outside type $G_2$, a root is metaplectic if and only if it is long. In type $G_2$, every root is metaplectic.

**Proof.** Geometric almost-simplicity implies simplicity of $\operatorname{Lie}(G)$. Let $r$ be the rank of its root system. The [[node:unitary_shimura.covering_cartan_endpoint_generation|endpoint generation theorem]] and the [[node:unitary_shimura.compact_cover_connectedness|connectedness of the compact inverse image]] show that the $r$ simple endpoints generate $\widetilde M$. The split-torus rank comparison gives $|M|\geq 2^r$, hence $|\widetilde M|\geq 2^{r+1}$.

If every simple endpoint had square one, signed conjugation would make these endpoints commute, giving $|\widetilde M|\leq 2^r$. Thus some simple endpoint has square $\epsilon$. The [[node:unitary_shimura.root_endpoint_and_weyl_comparisons|Cartan-parity and root-length comparisons]] then give square $\epsilon$ precisely for long roots outside type $G_2$, and for every root in type $G_2$. By [[node:unitary_shimura.integrated_root_rotation_periods|Theorem III]], square $\epsilon$ is equivalent to metaplecticity. $\square$

**Proposition (ABPTV 4.11).** In the general reductive setting above, the following assertions hold.

1. If $\beta$ is nonmetaplectic, then $\widetilde m_\beta^2=1$ and $\widetilde m_\beta\in Z(\widetilde M)$.
2. An irreducible genuine representation $\delta$ is pseudospherical if and only if $\delta(\widetilde m_\beta)=\operatorname{id}$ for every nonmetaplectic $\beta$. Equivalently, $\chi_\delta(\widetilde m_\beta)=1$ for every such $\beta$.
3. Every element of $W$ fixes every genuine pseudospherical isomorphism class.
4. Let $H_0$ be the subgroup generated by $p(\widetilde m_\beta)$ for nonmetaplectic $\beta$, and put $Z_0=p(Z(\widetilde M))$. Then $H_0\subseteq Z_0$. The character group of $Z_0/H_0$ acts on genuine pseudospherical classes, and a unique character carries any given class to any other. If the set of classes is nonempty, this action makes it a torsor.

**Proof.** For $x\in\widetilde M$, put $e_\alpha(x)=\alpha(p(x))\in\{\pm1\}$. The root-space action multiplies the normalized compact root generator by $e_\alpha(x)$. Uniqueness of one-parameter subgroups and their covering lifts gives
$$
x\gamma_\alpha(t)x^{-1}=\gamma_\alpha(e_\alpha(x)t)
\qquad(t\in\mathbb R).
$$
If $\alpha$ is nonmetaplectic, Theorem III gives $\widetilde m_\alpha^2=1$. Evaluating at $t=\pi$ proves centrality.

For a genuine $\delta$, a metaplectic endpoint acts with square $-\operatorname{id}$ and therefore has no eigenvalue $-1$. A nonmetaplectic endpoint acts as an involution. Such an operator has no eigenvalue $-1$ precisely when it is the identity, since $(T+\operatorname{id})(T-\operatorname{id})=0$. This proves assertion 2.

For $z\in Z(\widetilde M)$, the conjugation formula at $t=\pi/2$ and the identity $\widetilde s_\alpha^2=\widetilde m_\alpha$ give
$$
\widetilde s_\alpha^{-1}z\widetilde s_\alpha=
\begin{cases}
z,&e_\alpha(z)=1,\\
\widetilde m_\alpha^{-1}z,&e_\alpha(z)=-1.
\end{cases}
$$
For a metaplectic $\alpha$, the second case is impossible, since centrality of $z$ would force $\widetilde m_\alpha=\widetilde m_\alpha^{-1}$. For a nonmetaplectic $\alpha$, assertion 2 gives $\chi_\delta(\widetilde m_\alpha)=1$. Thus every simple reflection preserves $\chi_\delta$. The [[node:unitary_shimura.finite_central_character|finite central-character theorem]] and generation of $W$ by simple reflections prove assertion 3.

Finally, assertion 1 gives $H_0\subseteq Z_0$. Write $q:Z(\widetilde M)\to Z_0/H_0$ for the projection. The central-character theorem identifies genuine pseudospherical classes with characters $\chi$ satisfying $\chi(\epsilon)=-1$ and $\chi(\widetilde m_\beta)=1$ for every nonmetaplectic $\beta$. Define the action of $\eta:Z_0/H_0\to\mathbb C^\times$ by
$$
\chi\longmapsto\chi\,(\eta\circ q).
$$
The ratio of any two such characters is trivial on $\epsilon$ and on all nonmetaplectic endpoints. It therefore factors uniquely through $q$. This proves assertion 4. $\square$

**Corollary (ABPTV 4.8).** Under the hypotheses of Lemma 4.5, use the commutator convention $\{x,y\}=xyx^{-1}y^{-1}$. For all roots $\alpha,\beta$,
$$
\{\widetilde m_\alpha,\widetilde m_\beta\}=
\begin{cases}
\epsilon^{\langle\alpha,\beta^\vee\rangle},
  &\alpha,\beta\text{ are metaplectic},\\
1,&\text{otherwise},
\end{cases}
$$
where $\langle\alpha,\beta^\vee\rangle\in\mathbb Z$ is characterized by
$\alpha(\beta^\vee(t))=t^{\langle\alpha,\beta^\vee\rangle}$ for all $t\in\mathbb R^\times$.

**Proof.** If either root is nonmetaplectic, its endpoint is central. Otherwise put $n=\langle\alpha,\beta^\vee\rangle$. The [[node:unitary_shimura.algebraic_root_homomorphisms|coroot endpoint identity]] gives $p(\widetilde m_\beta)=\beta^\vee(-1)$. Hence
$$
\widetilde m_\beta\widetilde m_\alpha\widetilde m_\beta^{-1}
=\widetilde m_\alpha^{(-1)^n}.
$$
Since $\widetilde m_\alpha^2=\epsilon$ and $\epsilon^{-1}=\epsilon$, the required commutator is $\epsilon^n$. $\square$

**Remark.** Genuine pseudospherical classes may be absent in the general reductive setting. For $G=\operatorname{PGL}_2(\mathbb R)$, consider the double cover
$$
\widetilde G=\{g\in\operatorname{GL}_2(\mathbb R):\det g\in\{\pm1\}\}.
$$
Its root is nonmetaplectic, but $\widetilde m_\alpha=-I=\epsilon$. Genuineness and assertion 2 therefore impose incompatible endpoint actions.

These are Lemmas 4.5, 4.8, and 4.11 of [ABPTV, pp. 710–713](https://doi.org/10.1090/S0894-0347-06-00530-3).
