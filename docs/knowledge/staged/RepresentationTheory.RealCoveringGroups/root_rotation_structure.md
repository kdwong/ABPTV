---
id: unitary_shimura.root_rotation_structure
title: Existence, sign uniqueness, and periods of normalized root rotations
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.one_parameter_subgroups
- unitary_shimura.normalized_root_rotation_existence
- unitary_shimura.periodic_compact_spectrum
- unitary_shimura.semisimple_root_normalization
- unitary_shimura.rank_one_cover_factorization
- unitary_shimura.rank_one_cover_endpoint
- unitary_shimura.pseudospherical_types
- unitary_shimura.normalized_root_homomorphisms
- unitary_shimura.normalized_root_rotations
- unitary_shimura.metaplectic_roots
- unitary_shimura.normalized_root_rotation_sign
- unitary_shimura.lie_group_exponential
- unitary_shimura.rank_one_rotation_lift
- unitary_shimura.connected_rank_one_rotation_period
- unitary_shimura.integrated_root_rotation_periods
- unitary_shimura.sl2_lie_group
- unitary_shimura.sl2_tangent_matrix
- tori.cocharacter_real_points
- tori.cocharacter_differential
- unitary_shimura.cartan_fixed_differential
- unitary_shimura.rank_one_lie_integration
- unitary_shimura.sl2_compact_generator_period
- unitary_shimura.sl2_half_rotation_diagonal
- unitary_shimura.linear_rank_one_integration
- unitary_shimura.affine_rank_one_integration
- unitary_shimura.ambient_cartan_root_normalization
- unitary_shimura.root_rotation_fixed_subgroup
- affine_group_schemes.real_points_linear_representation
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Equation (4.3) and the following discussion, p. 710; equations (4.6)-(4.7)
      and subsequent rotation discussion, p. 711; paragraph preceding Remark 4.10,
      p. 712
generality:
  reviewed: true
  prompt: Are the original integration, sign, membership, and period assertions retained as theorem obligations?
  verdict: The original real algebraic group has a constructed faithful continuous matrix representation and the unique smooth rank-one integration. The derived Cartan and its nonzero root are now constructed from the original ambient splitting Cartan; normalization, sign uniqueness and the group integration no longer require a separately supplied derived Cartan or root. The central-radical and ambient Cartan comparisons from the original algebraic group remain explicit. For every root of the stated original ambient Lie Cartan, the Lie map, smooth base integration, actual covering lift and normalized smooth curve in the original fixed-subgroup preimage are now constructed together, with their periods, sign uniqueness and representation spectra. The subgroup-valued assertion retains the prescribed compatible subgroup Lie structure and smooth projection. Identifying the algebraic coroot at every nonzero real parameter and proving membership in the original M remain unproved; the full statement has no Lean witness.
verification: {}
---

# Existence, sign uniqueness, and periods of normalized root rotations

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Equation (4.3) and the following discussion, p. 710; equations (4.6)-(4.7) and subsequent rotation discussion, p. 711; paragraph preceding [Remark 4.10](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 712. This is a composite theorem goal collecting the normalization, integration, sign, endpoint, period, and spectral assertions in these passages. ABPTV does not give this composite statement a separate theorem number. The normalization is referred there to [V4, Section 4.3.6].

| Assertion | Location in ABPTV |
|---|---|
| Normalized root homomorphism, its generator and sign ambiguity | Equation (4.3) and the following paragraph, p. 710 |
| Integrated rank-one maps | Integration paragraph immediately before [ABPTV, Definition 4.4](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 710 |
| Prescribed endpoint, membership in the inverse image of $M$, and inversion under a sign change | Equation (4.6) and its following discussion, p. 711 |
| Comparison with the algebraic coroot | Display immediately before (4.7), and (4.7), p. 711 |
| Squares and orders of the prescribed elements, and the source rotation elements | Discussion following (4.7) and preceding [ABPTV, Lemma 4.8](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 711 |
| Integral or half-integral eigenvalues | Paragraph immediately preceding [ABPTV, Remark 4.10](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 712 |

The one-parameter existence and exponential comparison theorems supply Lie-theoretic foundations used in these passages. Their separate blueprint entries do not claim to be separately numbered ABPTV results. ABPTV's reference [V4] is D. A. Vogan, Jr., *Representations of Real Reductive Lie Groups*, Progress in Mathematics 15, Birkhäuser, 1981; the normalization reference is Section 4.3.6, as cited by ABPTV.

Use the split reductive real group and actual central cover of
[[node:unitary_shimura.pseudospherical_types|the pseudospherical-type definition]].

**Theorem goal.** For every root, the normalized rank-one homomorphism
exists and integrates to the actual rank-one maps. The compatible compact
root rotation exists, its tangent generator is the actual lift of
$Z_\alpha=\varphi_\alpha(J)$, and its value at $\pi$ belongs to
$\widetilde M$. This value is the prescribed element
$\widetilde m_\alpha=\exp_{\widetilde G}(\pi Z_\alpha)$.
The diagonal image is the standard coroot. Changing the normalized root
homomorphism changes $Z_\alpha$ only by sign and changes
$\widetilde m_\alpha$ to its inverse. One has
$$
\widetilde m_\alpha^2=\epsilon\quad\text{if $\alpha$ is metaplectic},
\qquad
\widetilde m_\alpha^2=1\quad\text{otherwise}.
$$
For every smooth finite-dimensional complex representation $\mu$ of the
actual group $\widetilde K$, the eigenvalues of $d\mu(iZ_\alpha)$ are half-integral for metaplectic
roots and integral for nonmetaplectic roots. These statements use the
actual one-parameter subgroup periods and actual rank-one covering maps.

This theorem goal retains the full geometric existence, integration,
uniqueness, compact-subgroup membership, and period comparisons. None of
these assertions is inferred from defining the spectral predicates or
from the general operator-square lemmas.

The starting hypotheses are the split reductive real algebraic group,
its specified compatible Lie structure, Cartan involution, Borel subgroup,
and actual smooth central double cover. In particular, the theorem does
not assume a normalized root family, a chosen compact root rotation, or
membership of its endpoint in $\widetilde M$. Those are conclusions to
be constructed. Semisimple constituent results are not a proof of the
full reductive statement.

## Organization of the proof

The following order follows the mathematical argument of ABPTV. A proved conditional implication supplies a later step only after its hypotheses have been established.

| Step | Assertions and existing results | Present scope |
|---|---|---|
| 1. Normalize the root homomorphism | [[node:unitary_shimura.semisimple_root_normalization|Cartan-compatible root homomorphisms]] construct the homomorphism and prove the sign ambiguity. [[node:unitary_shimura.ambient_cartan_root_normalization|Normalization for the original ambient Cartan]] constructs the derived Cartan and the restricted nonzero root. | The Cartan intersection is proved to be a splitting Cartan in the actual derived ideal. Every original nonzero Lie root restricts to a nonzero root there; its normalized homomorphism satisfies the original ambient root equations and sign uniqueness. Central radical, the splitting ambient Cartan, and the Cartan-involution hypotheses remain explicit. Their deduction and identification from the original algebraic group remain unproved. |
| 2. Construct the compact rotation | [[node:unitary_shimura.root_rotation_fixed_subgroup|Constructed rotations in the original fixed subgroup]] now combines ambient-Cartan normalization, the smooth integration, the covering lift, and [[node:unitary_shimura.cartan_fixed_differential|the proved differential range]]. | The normalized Lie map, base integration, covering lift and smooth curve in the original inverse-image subgroup are constructed for every original ambient Lie root. The subgroup Lie structure and smooth projection remain explicit. The curve equals the image of the actual source lift, has the proved periods, and is unique up to parameter reversal. Its endpoint changes by inversion. Central radical and the algebraic origin of the ambient Cartan remain separate obligations. |
| 3. Integrate the rank-one homomorphism and compare the coroot | [[node:unitary_shimura.affine_rank_one_integration|Integration on the original algebraic real-point group]] constructs the unique smooth map on real SL2 for every prescribed Lie homomorphism. It constructs the faithful representation from the original scheme and proves its smoothness. | The smooth integration and its full differential are proved on the original group without a representation hypothesis. Its lift through the actual smooth double cover, rotation and periods are also constructed in one theorem. Constructing the normalized Lie homomorphism from the original algebraic root, the algebraic coroot identity for all nonzero real parameters, and endpoint membership in the original M remain unproved. The existing algebraic cocharacter comparison applies once its algebraic maps and differential identities have been established. |
| 4. Construct and lift through the source cover | [[node:unitary_shimura.sl2_iwasawa_coordinates|Iwasawa coordinates]], [[node:unitary_shimura.sl2_lie_group|the original special-linear Lie group]], and [[node:unitary_shimura.sl2_tangent_matrix|its tangent Lie algebra]] provide the rank-one foundations. Construct the connected double cover, then lift the integrated root map through the target cover. | The connected source double cover, its group law, smooth structure, and locally diffeomorphic projection are constructed. Every given smooth base homomorphism now has a unique smooth lift through the original smooth target double cover. The target projection is proved locally diffeomorphic for its prescribed atlases; no extra inverse-smoothness hypothesis remains. |
| 5. Identify endpoints and derive periods | [[node:unitary_shimura.rank_one_rotation_lift|The lifted source rotation]], [[node:unitary_shimura.connected_rank_one_rotation_period|its nontrivial two-pi value]], [[node:unitary_shimura.rank_one_cover_endpoint|endpoint comparison]], and [[node:unitary_shimura.rank_one_cover_factorization|factorization]] yield [[node:unitary_shimura.integrated_root_rotation_periods|the square dichotomy and target periods]]. | For a given smooth base homomorphism, the smooth lifted rotation is now constructed and its periods and square alternatives are derived. Comparison with a normalized compact rotation uses the full differential identity. Exact order four follows in the metaplectic case. Identifying the projected endpoint with the algebraic coroot and proving membership in the original M still require Step 3. |
| 6. Apply the representation differential | [[node:unitary_shimura.periodic_compact_spectrum|Periodic spectra]] gives integral or half-integral eigenvalues from the periods in Step 5. | The new constructed original-subgroup theorem includes the actual smooth finite-dimensional representations: every eigenvalue of the imaginary differential at the constructed generator is half-integral, and it is integral when the constructed map is nonmetaplectic. Neither the curve, an integrating map, nor a period is assumed. The Cartan and subgroup-Lie hypotheses of Step 2 remain explicit. |

In Step 3, the algebraic-group integration theorem now proves $F_\alpha(r(2\pi))=1$ and constructs the smooth map on $\mathrm{SL}_2(\mathbb R)$. The separate algebraic coroot comparison is still required. The identity
$$
\Phi_\alpha(\operatorname{diag}(t,t^{-1}))=\alpha^\vee(t)
\qquad(t\in\mathbb R^\times)
$$
already includes $t=-1$. It must not be replaced by an equality known only for $t>0$.

The linear representation-theoretic ingredient is now proved in
[[node:unitary_shimura.sl2_compact_generator_period|the two-pi endomorphism theorem]]:
for every finite-dimensional complex representation $\rho$ of the original
real matrix Lie algebra,
$$
\exp(2\pi\rho(J))=\operatorname{id}.
$$
Its proof supplies both the rotated rank-one triple and the integer
eigenspace decomposition; neither a period nor diagonalizability is an
assumption. Its application to the actual universal integration is now proved in
[[node:unitary_shimura.linear_rank_one_integration|linear rank-one integration]]:
a given faithful smooth finite-dimensional representation forces the
two-pi rotation to vanish in the target group and gives the unique
smooth integration on the original real SL2, with its full differential.
The normalized-root corollaries construct both maps under the stated
Cartan hypotheses. The newer corollary starts with the original ambient
Cartan and constructs the derived Cartan and the restricted nonzero root.
The faithful representation is constructed from the original algebraic
group by the affine integration theorem. The algebraic coroot comparison
and the deduction of central radical and the ambient Cartan hypotheses
from the original algebraic group remain separate obligations.

The algebraic continuation required here is now proved in [[node:tori.cocharacter_real_points|cocharacters determined by positive real values]]. The stronger [[node:tori.cocharacter_differential|differential determination theorem]] proves that two actual algebraic cocharacters with smooth real-point maps are equal if their actual differentials at the identity agree; equality on the tangent vector $1$ suffices. Thus they agree at $-1$. This uses the original group-scheme homomorphisms, the derived one-parameter subgroup law, and regular functions on the multiplicative group scheme. It neither infers algebraicity from smoothness nor constructs the algebraic root homomorphism.

For Step 4, the classical covering argument uses the Iwasawa identification $\pi_1(\mathrm{SL}_2(\mathbb R))\simeq\mathbb Z$. The connected double cover corresponds to $2\mathbb Z$. The composite with a root homomorphism lifts through a double cover because its monodromy, valued in a group of order two, vanishes on $2\mathbb Z$. Uniqueness of the identity-based lift gives the homomorphism law. The checked construction realizes this argument directly: lift to the explicitly constructed simply connected covering group, observe that a two-element target kernel kills its four-pi subgroup, and descend to the quotient. No general fundamental-group computation is assumed in this Lean proof.

The connected smooth source double cover is now constructed, including its two-element central kernel and nontrivial two-pi rotation. The derived Cartan and its nonzero root are constructed from the original ambient Lie Cartan. The remaining algebraic assertions are the construction of the algebraic root homomorphisms and coroots, their smooth real-point comparison with the normalized Lie homomorphisms, and identification of the ambient Cartan and roots with those of the original algebraic group. The cocharacter theorem proves the diagonal identity from equality of the actual differentials once the algebraic maps and their smoothness have been established. Evaluation at $-1$ then supplies the endpoint comparison needed for membership in $\widetilde M$.

The compact differential-range condition is also now proved in [[node:unitary_shimura.cartan_fixed_differential|the fixed-subgroup and covering-preimage theorem]]. Combining it with normalization in the actual derived ideal constructs both the Lie homomorphism and the smooth rotation in the original covering subgroup. This combined theorem allows a nonzero ambient center and assumes neither a normalized homomorphism, a rotation, nor the required range equality. The new [[node:root_data.derived_cartan|Cartan-intersection theorem]] constructs the derived Cartan from an ambient splitting Cartan, and the new root comparison constructs the restricted nonzero root. Deducing central radical and identifying the ambient Cartan and its roots from the original algebraic group remain separate assertions.

The target smooth-cover comparison is now proved in [[node:unitary_shimura.rank_one_cover_factorization|the covering differential theorem]]. A smooth finite-kernel covering homomorphism between the prescribed finite-dimensional Hausdorff real Lie groups without boundary is a local diffeomorphism. Its inverse is proved smooth for the original atlases; no replacement smooth structure or equality of dimensions is assumed. Thus the additional local-inverse hypothesis in the earlier smooth lifting theorem follows from the original smooth-cover hypotheses. The algebraic root-homomorphism and reductive comparison obligations remain unchanged.

## Mathematical proof with explicit foundational theorems

The following argument proves the mathematical statement using the algebraic rank-one and covering-group theorems stated below. The covering constructions and smooth local-inverse comparison are now checked in Lean. The algebraic rank-one existence theorem and the comparisons with the original reductive algebraic group remain unproved; this written proof does not change the staged Lean status.

### Definitions and hypotheses

Let $\mathbf G$ be a connected split reductive algebraic group over $\mathbb R$, and let $G=\mathbf G(\mathbb R)$ with its usual real Lie-group structure. The Lie group $G$ need not be connected. Let $\theta$ be a Cartan involution, let $B$ be the real point group of a Borel subgroup, and put
$$
K=G^\theta,\qquad A=B\cap\theta(B),\qquad M=A\cap K.
$$
Thus $A$ is the real point group of a split maximal torus $\mathbf A$. Write $\mathfrak g=\operatorname{Lie}(G)$, $\mathfrak a=\operatorname{Lie}(A)$, and $\mathfrak k=\operatorname{Lie}(K)$. The differential $d\theta_1$ acts as $-1$ on $\mathfrak a$.

Let
$$
1\longrightarrow\{1,\epsilon\}\longrightarrow\widetilde G
\xrightarrow{p}G\longrightarrow1
$$
be a central two-fold covering of Lie groups, with $\epsilon\ne1$. The trivial cover $G\times\{\pm1\}$ is allowed. For each subgroup $H\subseteq G$, write $\widetilde H=p^{-1}(H)$. The differential $dp_1$ is an isomorphism, and will be used to identify the Lie algebras of $\widetilde G$ and $G$.

Fix a root $\alpha$ of $\mathbf A$ in $\mathbf G$, also denoting its differential on $\mathfrak a$ by $\alpha$. Let $\alpha^\vee:\mathbf G_m\to\mathbf A$ be the algebraic coroot, and write
$$
H_\alpha=d\alpha^\vee_1(1)\in\mathfrak a.
$$
Put
$$
H=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\quad
E=\begin{pmatrix}0&1\\0&0\end{pmatrix},\quad
F=\begin{pmatrix}0&0\\1&0\end{pmatrix},\quad J=E-F.
$$
A normalized root homomorphism is a nonzero real Lie algebra homomorphism $\varphi_\alpha:\mathfrak{sl}_2(\mathbb R)\to\mathfrak g$ carrying $H$ into $\mathfrak a$, carrying $E$ into $\mathfrak g_\alpha$, and intertwining negative transpose with $d\theta_1$. In particular, $Z_\alpha=\varphi_\alpha(J)$ belongs to $\mathfrak k$.

These are the hypotheses of ABPTV [Definition 4.1](https://doi.org/10.1090/S0894-0347-06-00530-3), pp. 709--710, and the normalization accompanying (4.3), p. 710. The reductive scope is deliberate: [Definition 4.1](https://doi.org/10.1090/S0894-0347-06-00530-3) permits a nontrivial central torus and a trivial double cover. Neither the almost-simple hypotheses of [Definition 1.1](https://doi.org/10.1090/S0894-0347-06-00530-3) nor the hypotheses of [Lemma 4.5](https://doi.org/10.1090/S0894-0347-06-00530-3) may be substituted for them.

### Foundational theorems used in the proof

The proof uses the following standard results, in addition to basic finite-dimensional Lie theory.

**Algebraic rank-one theorem.** The root spaces of a split reductive group are one dimensional. For every root $\alpha$ and every nonzero $e\in\mathfrak g_\alpha$, there is a unique $f\in\mathfrak g_{-\alpha}$ such that $(H_\alpha,e,f)$ is an $\mathfrak{sl}_2$-triple. This triple is the differential of an algebraic homomorphism $\boldsymbol\Phi_\alpha:\mathbf{SL}_2\to\mathbf G$, and
$$
\boldsymbol\Phi_\alpha\!\begin{pmatrix}t&0\\0&t^{-1}\end{pmatrix}
=\alpha^\vee(t).
$$
This theorem includes the identification of the Lie algebra coroot with the differential of the algebraic cocharacter. It is the algebraic foundation of the integration paragraph following (4.3) and the coroot identity preceding (4.7). It is stronger than an equality of differentials on the positive real diagonal subgroup.

**Covering-group theorem.** The universal covering space of a connected Lie group has a unique Lie-group structure for which the covering projection is a homomorphism. Its kernel is discrete and central. Connected covering groups correspond to subgroups of the fundamental group. A continuous map from a connected, locally path-connected space lifts to a given covering with a prescribed initial point if its induced fundamental-group image is contained in the subgroup corresponding to that covering. Such a lift is unique. Lifts through a smooth covering of smooth maps are smooth.

**Uniqueness theorem for Lie-group homomorphisms.** Two smooth homomorphisms from a connected Lie group with the same differential at the identity are equal. In particular, smooth one-parameter subgroups are determined by their tangent vectors at the identity.

The real-point comparison, reductive root-space facts, and covering-group existence assertions in this section are not being claimed as newly checked Lean results.

### Normalization and the algebraic coroot

**Lemma.** A normalized root homomorphism exists. It sends $H$ to $H_\alpha$. Any two normalized root homomorphisms for $\alpha$ have compact generators equal up to sign. Each normalized homomorphism is the differential of a smooth homomorphism $\Phi_\alpha:\mathrm{SL}_2(\mathbb R)\to G$ satisfying the algebraic coroot identity for every $t\in\mathbb R^\times$.

**Proof.** The root spaces belong to the semisimple derived Lie algebra $[\mathfrak g,\mathfrak g]$. On this derived Lie algebra, let $B_{\mathrm{der}}$ be its Killing form. The Cartan condition states that
$$
(X,Y)\longmapsto-B_{\mathrm{der}}(X,d\theta_1Y)
$$
is positive definite. No nondegeneracy of the Killing form on the whole reductive Lie algebra is required.

Choose $0\ne e\in\mathfrak g_\alpha$. Since $d\theta_1$ negates $\mathfrak a$, it carries $\mathfrak g_\alpha$ into $\mathfrak g_{-\alpha}$. The root-space bracket relation gives
$$
[e,-d\theta_1e]=cH_\alpha
$$
for a real scalar $c$. Invariance of the Killing form and $[H_\alpha,-d\theta_1e]=-2(-d\theta_1e)$ give
$$
cB_{\mathrm{der}}(H_\alpha,H_\alpha)
=2B_{\mathrm{der}}(e,-d\theta_1e)>0.
$$
Moreover, $B_{\mathrm{der}}(H_\alpha,H_\alpha)>0$, since $d\theta_1H_\alpha=-H_\alpha$. Hence $c>0$. Replacing $e$ by $c^{-1/2}e$ and setting $f=-d\theta_1e$ gives $[e,f]=H_\alpha$. Together with $[H_\alpha,e]=2e$ and $[H_\alpha,f]=-2f$, this defines the desired homomorphism. Its values on $H,E,F$ intertwine negative transpose with $d\theta_1$.

Conversely, let $\varphi$ be normalized. Its values on $E$ and $F$ are nonzero, and its Cartan compatibility gives $\varphi(F)=-d\theta_1\varphi(E)$. Consequently, $\varphi(H)$ is a multiple of $H_\alpha$. Applying $[\varphi(H),\varphi(E)]=2\varphi(E)$ shows that this multiple is one. If $\psi$ is another normalized homomorphism, one-dimensionality gives $\psi(E)=u\varphi(E)$ with $u\in\mathbb R^\times$. Cartan compatibility gives $\psi(F)=u\varphi(F)$, and the bracket relation then gives $H_\alpha=u^2H_\alpha$. Thus $u=1$ or $u=-1$, and $\psi(J)=\varphi(J)$ or $\psi(J)=-\varphi(J)$.

Apply the algebraic rank-one theorem to the normalized triple. Taking real points yields $\Phi_\alpha$ and the stated identity for all nonzero real $t$. This completes the proof. $\square$

### The rank-one double cover and the lifted homomorphism

Write $S=\mathrm{SL}_2(\mathbb R)$ and
$$
R(t)=\begin{pmatrix}\cos t&\sin t\\-\sin t&\cos t\end{pmatrix}.
$$

**Lemma.** There is a connected two-fold covering homomorphism $q:\widetilde S\to S$ and a smooth one-parameter subgroup $\eta:\mathbb R\to\widetilde S$ such that
$$
q(\eta(t))=R(t),\qquad \eta(2\pi)=\zeta\ne1,\qquad
\eta(4\pi)=1,
$$
where $\ker q=\{1,\zeta\}$. The homomorphism $\Phi_\alpha\circ q$ admits a unique smooth homomorphic lift $\widetilde\Phi_\alpha:\widetilde S\to\widetilde G$ with $\widetilde\Phi_\alpha(1)=1$.

**Proof.** The Iwasawa decomposition of $S$ identifies its underlying manifold with $\mathrm{SO}(2)\times\mathbb R_{>0}\times\mathbb R$. Thus $\pi_1(S,1)\simeq\mathbb Z$, with the loop $t\mapsto R(2\pi t)$ representing a generator. Let $\widehat S\to S$ be the universal covering group. Quotient the universal covering group by its central subgroup $2\mathbb Z$ to obtain $\widetilde S=\widehat S/(2\mathbb Z)$. The quotient projection $q$ is a connected two-fold covering, and its fundamental-group image is $2\mathbb Z\subseteq\pi_1(S,1)$.

The identity-based lift of $R$ is a smooth one-parameter subgroup. Indeed, the maps $(s,t)\mapsto\eta(s+t)$ and $(s,t)\mapsto\eta(s)\eta(t)$ are lifts of the same map on the connected space $\mathbb R^2$ and agree at $(0,0)$. The generator of $\pi_1(S)$ interchanges the two sheets of $q$, so $\eta(2\pi)=\zeta$, and a second traversal gives $\eta(4\pi)=1$.

Restrict the cover $p$ to the identity component of $G$. Its monodromy on the two-point fiber defines a homomorphism from $\pi_1(G,1)$ to the permutation group on two elements. The composite of this homomorphism with $(\Phi_\alpha)_*$ kills $2\mathbb Z$. Therefore $(\Phi_\alpha\circ q)_*\pi_1(\widetilde S,1)$ lies in the subgroup corresponding to the component of $1$ in the covering space. The covering-space lifting theorem gives a unique continuous lift taking $1$ to $1$.

The two maps $(x,y)\mapsto\widetilde\Phi_\alpha(xy)$ and $(x,y)\mapsto\widetilde\Phi_\alpha(x)\widetilde\Phi_\alpha(y)$ lift the same map on the connected space $\widetilde S\times\widetilde S$ and agree at $(1,1)$. They are therefore equal. Finally, smooth local inverses of $p$ prove that the lift is smooth. This completes the proof. $\square$

The lift is constructed here using the algebraic homomorphism and covering theory. A general integration theorem for arbitrary Lie algebra homomorphisms is not required. In particular, no integrated root map is introduced as an assumption.

### The root-rotation theorem

Call $\alpha$ metaplectic when $\widetilde\Phi_\alpha$ does not factor through $q$. Define
$$
\gamma_\alpha(t)=\widetilde\Phi_\alpha(\eta(t)),\qquad
\widetilde Z_\alpha=(dp_1)^{-1}(Z_\alpha),\qquad
\widetilde m_\alpha=\gamma_\alpha(\pi).
$$

**Theorem.** The curve $\gamma_\alpha$ is a smooth one-parameter subgroup of $\widetilde K$ with tangent vector $\widetilde Z_\alpha$. It satisfies
$$
\gamma_\alpha(t)=\exp_{\widetilde G}(t\widetilde Z_\alpha),\qquad
p(\widetilde m_\alpha)=\alpha^\vee(-1),\qquad
\widetilde m_\alpha\in\widetilde M.
$$
Changing the normalized root homomorphism changes $\gamma_\alpha(t)$ either to itself or to $\gamma_\alpha(-t)$, and changes $\widetilde m_\alpha$ either to itself or to its inverse. Moreover,
$$
\widetilde m_\alpha^2=
\begin{cases}
\epsilon,&\alpha\text{ metaplectic},\\
1,&\alpha\text{ nonmetaplectic}.
\end{cases}
$$
The curve has period $4\pi$ in all cases and period $2\pi$ when $\alpha$ is nonmetaplectic. For every smooth finite-dimensional complex representation $\mu$ of $\widetilde K$, every eigenvalue of $i\,d\mu(\widetilde Z_\alpha)$ belongs to $\tfrac12\mathbb Z$; in the nonmetaplectic case every such eigenvalue belongs to $\mathbb Z$.

**Proof.** Put $\tau(s)=(s^{\mathsf T})^{-1}$ on $S$. The homomorphisms $\theta\circ\Phi_\alpha$ and $\Phi_\alpha\circ\tau$ have equal differentials by normalization. Since $S$ is connected, they are equal. Since $\tau(R(t))=R(t)$, the image $\Phi_\alpha(R(t))$ belongs to $K$. Hence $\gamma_\alpha(t)$ belongs to $\widetilde K$.

Differentiating the commuting covering diagram gives $dp_1(\gamma_\alpha'(0))=\varphi_\alpha(J)=Z_\alpha$. Thus $\gamma_\alpha'(0)=\widetilde Z_\alpha$. Uniqueness of one-parameter subgroups gives the exponential identity. The algebraic diagonal identity and $R(\pi)=-I$ give
$$
p(\widetilde m_\alpha)=\Phi_\alpha(-I)=\alpha^\vee(-1)\in A.
$$
This element also belongs to $K$, as already proved. It therefore belongs to $M=A\cap K$, proving $\widetilde m_\alpha\in\widetilde M$.

For another normalized choice the first lemma gives tangent generator $\widetilde Z_\alpha$ or $-\widetilde Z_\alpha$. Uniqueness of one-parameter subgroups gives equality or reversal of the entire curve. Evaluation at $\pi$ gives equality or inversion of the endpoint.

The source identities give
$$
\widetilde m_\alpha^2=\widetilde\Phi_\alpha(\zeta),\qquad
\gamma_\alpha(4\pi)=1.
$$
The image of $\zeta$ lies in $\ker p=\{1,\epsilon\}$. A homomorphism from $\widetilde S$ factors through $q$ if and only if it kills $\zeta$; the descended homomorphism is smooth because $q$ has smooth local sections. Consequently its image is $\epsilon$ in the metaplectic case and $1$ otherwise. This proves the square dichotomy and the asserted periods.

Let $D=d\mu(\widetilde Z_\alpha)$, and suppose $iDv=\lambda v$ with $v\ne0$. The representation of the one-parameter subgroup satisfies $\mu(\gamma_\alpha(t))=\exp(tD)$, and therefore
$$
\mu(\gamma_\alpha(t))v=e^{-it\lambda}v.
$$
At any positive period $T$, this gives $e^{-iT\lambda}=1$, whence $\lambda\in(2\pi/T)\mathbb Z$. Taking $T=4\pi$, or $T=2\pi$ in the nonmetaplectic case, proves the spectral assertions. This completes the proof. $\square$

**Remark.** The nonmetaplectic conclusion is the identity $\widetilde m_\alpha^2=1$, rather than an assertion of exact order two in the full generality of [Definition 4.1](https://doi.org/10.1090/S0894-0347-06-00530-3). For example, for $G=\mathrm{PGL}_2(\mathbb R)$ and the trivial double cover, the rank-one homomorphism kills $-I$, so $\widetilde m_\alpha=1$. In the metaplectic case the order is exactly four, since its square is $\epsilon\ne1$.


The faithful representation required by the linear integration theorem is
now constructed from the original algebraic group in
[[node:affine_group_schemes.real_points_linear_representation|the real-point representation theorem]].
The original determinant-localization general linear group is retained,
and automatic smoothness applies to the original regular-function
topology and given compatible Lie structure. Thus the construction of
$\Phi_\alpha$ from a prescribed $\varphi_\alpha$ is complete. The
[[node:unitary_shimura.affine_rank_one_integration|combined covering corollary]]
also constructs $\widetilde\Phi_\alpha$ and the total-group rotation
with its period and square alternatives. Neither result assumes the
base group map, its lift, a curve, or a period.


The reductive derived-algebra step now follows from central solvable
radical alone: the center and the actual derived ideal are complementary,
and the derived ideal has nondegenerate intrinsic Killing form. The
normalization, universal integration, linear integration and covered
fixed-subgroup rotation theorems consequently no longer assume ideal
complements or complete reducibility of the adjoint representation.
The derived Cartan and the nonzero restricted root are now constructed
from the original ambient Lie Cartan, and the normalization and sign
theorems use its original root. The deduction of central radical and the
ambient Cartan comparison from the original algebraic group remain to be proved.


The construction in [[node:unitary_shimura.root_rotation_fixed_subgroup|the original fixed-subgroup theorem]] now proves the membership in \(K\) and its covering preimage directly from Cartan intertwining and exponential naturality. Under the prescribed original subgroup Lie structure and smooth projection, it constructs the actual subgroup-valued normalized curve and identifies it with the image of the constructed source rotation. The proof includes its generator, exponential, periods, square alternatives, sign uniqueness and the integral or half-integral spectra of its actual finite-dimensional representations. This does not identify the original ambient Lie roots with algebraic torus roots, prove the algebraic coroot identity, construct a subgroup Lie atlas, or prove endpoint membership in \(\widetilde M\). Those parts of the full theorem remain staged.


The negative-component representation identity is now proved in [[node:unitary_shimura.sl2_half_rotation_diagonal|the half-rotation and diagonal exponential theorem]]. For every finite-dimensional complex representation of the original real matrix Lie algebra,
\[
\exp(\pi\rho(J))=\exp(i\pi\rho(H)).
\]
For the actual smooth integrated root map and every actual smooth finite-dimensional representation \(R\) of the original group, it follows that
\[
R(\Phi_\alpha(-I))=\exp\bigl(i\pi\,dR_1(\varphi_\alpha(H))\bigr).
\]
The proof assumes neither parity nor algebraicity of the integrated root map. This identifies the represented half-rotation, rather than inferring its negative-parameter value from the positive one-parameter subgroup. To complete the coroot comparison, the original algebraic cocharacter and its actual differential must still be identified, and its represented value at minus one must be compared with this exponential. The full theorem and endpoint membership in \(\widetilde M\) remain staged.
