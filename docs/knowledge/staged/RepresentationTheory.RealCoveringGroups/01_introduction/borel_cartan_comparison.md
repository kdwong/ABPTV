---
id: unitary_shimura.borel_cartan_comparison
title: Borel subgroups, Cartan subgroups, and positive Lie roots
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.notation
- unitary_shimura.real_points_lie_structure
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.BorelLieComparison
  declarations:
  - Langlands.RealCoveringGroups.monoidHom_range_le_of_homLieDifferential_range_le
  - Langlands.RealCoveringGroups.monoidHom_eq_one_of_homLieDifferential_range_le_solvable
  - Langlands.RealCoveringGroups.not_rankOne_generators_mem_solvable_differential_range
  - Langlands.RealCoveringGroups.sum_pairingIn_pos_of_closedRootSet
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Section 1, p. 701; Definition 4.1, pp. 709-710; equation (4.3), p. 710
generality:
  reviewed: true
  prompt: Is this an explicit existence or comparison assertion, rather than a consequence supplied by a conditional definition?
  verdict: The full stated scope remains a theorem goal without a Lean witness.
verification: {}
---

# Borel subgroups, Cartan subgroups, and positive Lie roots

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Section 1, p. 701; [Definition 4.1](https://doi.org/10.1090/S0894-0347-06-00530-3), pp. 709-710; equation (4.3), p. 710. The paper uses the intersections of the Borel subgroup and its Cartan transform and the resulting split-root decomposition. This entry states the structural comparisons implicit in that setup; it is not a separately numbered theorem of ABPTV.

Use the algebraic group, actual real points, Cartan involution $\theta$, and real Borel subgroup $\mathbf B$ of [[node:unitary_shimura.notation|the notation definition]]. Put $K=G^\theta$, $A=B\cap\theta(B)$, and $M=A\cap K$, where $B$ is the actual point-image subgroup of $\mathbf B$.

**Theorem goal.** The subgroups $K$, $A$, and $B$ admit the compatible embedded Lie-subgroup structures required by that definition. The group $K$ is maximal compact. The subgroup $A$ is the full real-point group of a split geometrically maximal torus. The image $\mathfrak h$ of the actual differential of $A\hookrightarrow G$ is a Cartan subalgebra of $\mathfrak g_0=\operatorname{Lie}(G)$, and its adjoint action is triangularizable over $\mathbb R$. If $\mathfrak b$ is the corresponding differential image for $B$, then
$$
\Delta^+=\{\alpha\in\Delta:\mathfrak g_\alpha\subseteq\mathfrak b\}
$$
is a positive system in the canonical Lie root system $\Delta$.

The unipotent radical of $\mathbf B$ exists, and its real-point image is the subgroup $N$ used in the notation definition. Comparison of Lie roots with algebraic torus characters must use these actual inclusions.

This statement has no completed Lean proof. Conditional definitions of these objects do not prove the assertions of this theorem.

For a smooth central double cover, its inverse image of $K$ has the
compatible compact Lie-group structure used by the module definitions.

**Lemma.** Let $f\colon S\to G$ and $j\colon H\to G$ be smooth
homomorphisms of finite-dimensional real Lie groups, with $S$ connected.
If the image of $df_1$ lies in that of $dj_1$, then
$f(S)\subseteq j(H)$. A group is perfect if it equals its commutator
subgroup. If $S$ is perfect and $H$ is solvable, then $f$ is trivial.

**Proof.** Naturality of the exponential and the differential inclusion
give $f(\exp X)\in j(H)$ for every $X\in\operatorname{Lie}(S)$. The
local exponential identifies a neighbourhood of zero with a neighbourhood
of the identity, so $f^{-1}(j(H))$ is an open subgroup of $S$. Each of its
cosets is open, and hence the subgroup is closed. Connectedness gives
$f^{-1}(j(H))=S$. A homomorphic image of a perfect group is perfect,
and a subgroup of a solvable group is solvable. The only perfect solvable
group is trivial. $\square$

**Corollary.** Let $f\colon\operatorname{SL}_2(\mathbb R)\to G$ be a
nontrivial smooth homomorphism and $j\colon H\to G$ a smooth
homomorphism from a solvable real Lie group. The image of $dj_1$ cannot
contain all three images under $df_1$ of the standard traceless matrices
\[
\begin{pmatrix}1&0\\0&-1\end{pmatrix},\qquad
\begin{pmatrix}0&1\\0&0\end{pmatrix},\qquad
\begin{pmatrix}0&0\\1&0\end{pmatrix}.
\]

**Proof.** These matrices span $\mathfrak{sl}_2(\mathbb R)$. The group
$\operatorname{SL}_2(\mathbb R)$ is connected by its Iwasawa decomposition.
The elementary transvections generate this group. Conjugation by
$\operatorname{diag}(2,1/2)$ multiplies their parameters by $4$ in the
upper triangular subgroup and by $1/4$ in the lower triangular subgroup.
The commutators with this diagonal element therefore give every
transvection, which proves perfectness. The lemma applies.
$\square$

**Lemma.** Let $R$ be a subset of a finite reduced crystallographic
root system $\Phi$. Suppose that $R$ contains no pair $\alpha,-\alpha$
and that $\beta+\gamma\in R$ whenever $\beta,\gamma\in R$ and
$\beta+\gamma\in\Phi$. For every $\alpha\in R$,
\[
\left\langle\sum_{\beta\in R}\beta,\alpha^\vee\right\rangle>0.
\]

**Proof.** Fix $\alpha\in R$. If $\beta\in R$ has negative pairing
with $\alpha^\vee$, put $k=-\langle\beta,\alpha^\vee\rangle$.
The roots $\beta$ and $\alpha$ are linearly independent, since
$\Phi$ is reduced and $-\alpha\notin R$. The root string contains
$\beta+j\alpha$ for all integers $0\leq j\leq k$. Closure under
addition implies that $s_\alpha\beta=\beta+k\alpha$ belongs to $R$.
Its pairing with $\alpha^\vee$ is the negative of that of $\beta$.
Reflection is injective, so these pairs cancel in the sum. Every
unpaired term has nonnegative pairing. The root $\alpha$ is unpaired,
since its reflection is $-\alpha$, and contributes two. $\square$
