# Root rotations in the setting of ABPTV Definition 4.1

This is a mathematical proof with its foundational invocations stated explicitly. It is not a claim that the full theorem has been proved in Lean. The final section distinguishes the checked constituents from the unproved foundational comparisons.

## Definitions and hypotheses

Let $`\mathbf G`$ be a connected split reductive algebraic group over $`\mathbb R`$, and let $`G=\mathbf G(\mathbb R)`$ with its usual real Lie-group structure. The Lie group $`G`$ need not be connected. Let $`\theta`$ be a Cartan involution, let $`B`$ be the real point group of a Borel subgroup, and put

$$
K=G^\theta,\qquad A=B\cap\theta(B),\qquad M=A\cap K.
$$

Thus $`A`$ is the real point group of a split maximal torus $`\mathbf A`$. Write $`\mathfrak g=\mathrm{Lie}(G)`$, $`\mathfrak a=\mathrm{Lie}(A)`$, and $`\mathfrak k=\mathrm{Lie}(K)`$. The differential $`d\theta_1`$ acts as $`-1`$ on $`\mathfrak a`$.

Let

$$
1\longrightarrow\lbrace1,\epsilon\rbrace\longrightarrow\widetilde G
\mathrel{\mathop{\longrightarrow}^{p}}G\longrightarrow1
$$

be a central two-fold covering of Lie groups, with $`\epsilon\ne1`$. The trivial cover $`G\times\lbrace\pm1\rbrace`$ is allowed. For each subgroup $`H\subseteq G`$, write $`\widetilde H=p^{-1}(H)`$. The differential $`dp_1`$ is an isomorphism, and will be used to identify the Lie algebras of $`\widetilde G`$ and $`G`$.

Fix a root $`\alpha`$ of $`\mathbf A`$ in $`\mathbf G`$, also denoting its differential on $`\mathfrak a`$ by $`\alpha`$. Let $`\alpha^\vee:\mathbf G_m\to\mathbf A`$ be the algebraic coroot, and write

$$
H_\alpha=d\alpha^\vee_1(1)\in\mathfrak a.
$$

Put

$$
H=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\quad
E=\begin{pmatrix}0&1\\0&0\end{pmatrix},\quad
F=\begin{pmatrix}0&0\\1&0\end{pmatrix},\quad J=E-F.
$$

A normalized root homomorphism is a nonzero real Lie algebra homomorphism $`\varphi_\alpha:\mathfrak{sl}_2(\mathbb R)\to\mathfrak g`$ carrying $`H`$ into $`\mathfrak a`$, carrying $`E`$ into $`\mathfrak g_\alpha`$, and intertwining negative transpose with $`d\theta_1`$. In particular, $`Z_\alpha=\varphi_\alpha(J)`$ belongs to $`\mathfrak k`$.

These are the hypotheses of ABPTV Definition 4.1, pp. 709--710, and the normalization accompanying (4.3), p. 710. The reductive scope is deliberate: Definition 4.1 permits a nontrivial central torus and a trivial double cover. Neither the almost-simple hypotheses of Definition 1.1 nor the hypotheses of Lemma 4.5 may be substituted for them.

## Foundational theorems used in the proof

The proof uses the following standard results, in addition to basic finite-dimensional Lie theory.

**Algebraic rank-one theorem.** The root spaces of a split reductive group are one dimensional. For every root $`\alpha`$ and every nonzero $`e\in\mathfrak g_\alpha`$, there is a unique $`f\in\mathfrak g_{-\alpha}`$ such that $`(H_\alpha,e,f)`$ is an $`\mathfrak{sl}_2`$-triple. This triple is the differential of an algebraic homomorphism $`\boldsymbol\Phi_\alpha:\mathbf{SL}_2\to\mathbf G`$, and

$$
\boldsymbol\Phi_\alpha\negthinspace\begin{pmatrix}t&0\\0&t^{-1}\end{pmatrix}
=\alpha^\vee(t).
$$

This theorem includes the identification of the Lie algebra coroot with the differential of the algebraic cocharacter. It is the algebraic foundation of the integration paragraph following (4.3) and the coroot identity preceding (4.7). It is stronger than an equality of differentials on the positive real diagonal subgroup.

**Covering-group theorem.** The universal covering space of a connected Lie group has a unique Lie-group structure for which the covering projection is a homomorphism. Its kernel is discrete and central. Connected covering groups correspond to subgroups of the fundamental group. A continuous map from a connected, locally path-connected space lifts to a given covering with a prescribed initial point if its induced fundamental-group image is contained in the subgroup corresponding to that covering. Such a lift is unique. Lifts through a smooth covering of smooth maps are smooth.

**Uniqueness theorem for Lie-group homomorphisms.** Two smooth homomorphisms from a connected Lie group with the same differential at the identity are equal. In particular, smooth one-parameter subgroups are determined by their tangent vectors at the identity.

The real-point comparison, reductive root-space facts, and covering-group existence assertions in this section are not being claimed as newly checked Lean results.

## Normalization and the algebraic coroot

**Lemma.** A normalized root homomorphism exists. It sends $`H`$ to $`H_\alpha`$. Any two normalized root homomorphisms for $`\alpha`$ have compact generators equal up to sign. Each normalized homomorphism is the differential of a smooth homomorphism $`\Phi_\alpha:\mathrm{SL}_2(\mathbb R)\to G`$ satisfying the algebraic coroot identity for every $`t\in\mathbb R^\times`$.

**Proof.** The root spaces belong to the semisimple derived Lie algebra $`[\mathfrak g,\mathfrak g]`$. On this derived Lie algebra, let $`B_{\mathrm{der}}`$ be its Killing form. The Cartan condition states that

$$
(X,Y)\longmapsto-B_{\mathrm{der}}(X,d\theta_1Y)
$$

is positive definite. No nondegeneracy of the Killing form on the whole reductive Lie algebra is required.

Choose $`0\ne e\in\mathfrak g_\alpha`$. Since $`d\theta_1`$ negates $`\mathfrak a`$, it carries $`\mathfrak g_\alpha`$ into $`\mathfrak g_{-\alpha}`$. The root-space bracket relation gives

$$
[e,-d\theta_1e]=cH_\alpha
$$

for a real scalar $`c`$. Invariance of the Killing form and $`[H_\alpha,-d\theta_1e]=-2(-d\theta_1e)`$ give

$$
cB_{\mathrm{der}}(H_\alpha,H_\alpha)
=2B_{\mathrm{der}}(e,-d\theta_1e)>0.
$$

Moreover, $`B_{\mathrm{der}}(H_\alpha,H_\alpha)>0`$, since $`d\theta_1H_\alpha=-H_\alpha`$. Hence $`c>0`$. Replacing $`e`$ by $`c^{-1/2}e`$ and setting $`f=-d\theta_1e`$ gives $`[e,f]=H_\alpha`$. Together with $`[H_\alpha,e]=2e`$ and $`[H_\alpha,f]=-2f`$, this defines the desired homomorphism. Its values on $`H,E,F`$ intertwine negative transpose with $`d\theta_1`$.

Conversely, let $`\varphi`$ be normalized. Its values on $`E`$ and $`F`$ are nonzero, and its Cartan compatibility gives $`\varphi(F)=-d\theta_1\varphi(E)`$. Consequently, $`\varphi(H)`$ is a multiple of $`H_\alpha`$. Applying $`[\varphi(H),\varphi(E)]=2\varphi(E)`$ shows that this multiple is one. If $`\psi`$ is another normalized homomorphism, one-dimensionality gives $`\psi(E)=u\varphi(E)`$ with $`u\in\mathbb R^\times`$. Cartan compatibility gives $`\psi(F)=u\varphi(F)`$, and the bracket relation then gives $`H_\alpha=u^2H_\alpha`$. Thus $`u=1`$ or $`u=-1`$, and $`\psi(J)=\varphi(J)`$ or $`\psi(J)=-\varphi(J)`$.

Apply the algebraic rank-one theorem to the normalized triple. Taking real points yields $`\Phi_\alpha`$ and the stated identity for all nonzero real $`t`$. This completes the proof. $`\square`$

## The rank-one double cover and the lifted homomorphism

Write $`S=\mathrm{SL}_2(\mathbb R)`$ and

$$
R(t)=\begin{pmatrix}\cos t&\sin t\\-\sin t&\cos t\end{pmatrix}.
$$

**Lemma.** There is a connected two-fold covering homomorphism $`q:\widetilde S\to S`$ and a smooth one-parameter subgroup $`\eta:\mathbb R\to\widetilde S`$ such that

$$
q(\eta(t))=R(t),\qquad \eta(2\pi)=\zeta\ne1,\qquad
\eta(4\pi)=1,
$$

where $`\ker q=\lbrace1,\zeta\rbrace`$. The homomorphism $`\Phi_\alpha\circ q`$ admits a unique smooth homomorphic lift $`\widetilde\Phi_\alpha:\widetilde S\to\widetilde G`$ with $`\widetilde\Phi_\alpha(1)=1`$.

**Proof.** The Iwasawa decomposition of $`S`$ identifies its underlying manifold with $`\mathrm{SO}(2)\times\mathbb R_{>0}\times\mathbb R`$. Thus $`\pi_1(S,1)\simeq\mathbb Z`$, with the loop $`t\mapsto R(2\pi t)`$ representing a generator. Let $`\widehat S\to S`$ be the universal covering group. Quotient the universal covering group by its central subgroup $`2\mathbb Z`$ to obtain $`\widetilde S=\widehat S/(2\mathbb Z)`$. The quotient projection $`q`$ is a connected two-fold covering, and its fundamental-group image is $`2\mathbb Z\subseteq\pi_1(S,1)`$.

The identity-based lift of $`R`$ is a smooth one-parameter subgroup. Indeed, the maps $`(s,t)\mapsto\eta(s+t)`$ and $`(s,t)\mapsto\eta(s)\eta(t)`$ are lifts of the same map on the connected space $`\mathbb R^2`$ and agree at $`(0,0)`$. The generator of $`\pi_1(S)`$ interchanges the two sheets of $`q`$, so $`\eta(2\pi)=\zeta`$, and a second traversal gives $`\eta(4\pi)=1`$.

Restrict the cover $`p`$ to the identity component of $`G`$. Its monodromy on the two-point fiber defines a homomorphism from $`\pi_1(G,1)`$ to the permutation group on two elements. The composite of this homomorphism with $`(\Phi_\alpha)_*`$ kills $`2\mathbb Z`$. Therefore $`(\Phi_\alpha\circ q)_*\pi_1(\widetilde S,1)`$ lies in the subgroup corresponding to the component of $`1`$ in the covering space. The covering-space lifting theorem gives a unique continuous lift taking $`1`$ to $`1`$.

The two maps $`(x,y)\mapsto\widetilde\Phi_\alpha(xy)`$ and $`(x,y)\mapsto\widetilde\Phi_\alpha(x)\widetilde\Phi_\alpha(y)`$ lift the same map on the connected space $`\widetilde S\times\widetilde S`$ and agree at $`(1,1)`$. They are therefore equal. Finally, smooth local inverses of $`p`$ prove that the lift is smooth. This completes the proof. $`\square`$

The lift is constructed here using the algebraic homomorphism and covering theory. A general integration theorem for arbitrary Lie algebra homomorphisms is not required. In particular, no integrated root map is introduced as an assumption.

## The root-rotation theorem

Call $`\alpha`$ metaplectic when $`\widetilde\Phi_\alpha`$ does not factor through $`q`$. Define

$$
\gamma_\alpha(t)=\widetilde\Phi_\alpha(\eta(t)),\qquad
\widetilde Z_\alpha=(dp_1)^{-1}(Z_\alpha),\qquad
\widetilde m_\alpha=\gamma_\alpha(\pi).
$$

**Theorem.** The curve $`\gamma_\alpha`$ is a smooth one-parameter subgroup of $`\widetilde K`$ with tangent vector $`\widetilde Z_\alpha`$. It satisfies

$$
\gamma_\alpha(t)=\exp_{\widetilde G}(t\widetilde Z_\alpha),\qquad
p(\widetilde m_\alpha)=\alpha^\vee(-1),\qquad
\widetilde m_\alpha\in\widetilde M.
$$

Changing the normalized root homomorphism changes $`\gamma_\alpha(t)`$ either to itself or to $`\gamma_\alpha(-t)`$, and changes $`\widetilde m_\alpha`$ either to itself or to its inverse. Moreover,

$$
\widetilde m_\alpha^2=
\begin{cases}
\epsilon,&\alpha\text{ metaplectic},\\
1,&\alpha\text{ nonmetaplectic}.
\end{cases}
$$

The curve has period $`4\pi`$ in all cases and period $`2\pi`$ when $`\alpha`$ is nonmetaplectic. For every smooth finite-dimensional complex representation $`\mu`$ of $`\widetilde K`$, every eigenvalue of $`i\thinspace d\mu(\widetilde Z_\alpha)`$ belongs to $`\tfrac12\mathbb Z`$; in the nonmetaplectic case every such eigenvalue belongs to $`\mathbb Z`$.

**Proof.** Put $`\tau(s)=(s^{\mathsf T})^{-1}`$ on $`S`$. The homomorphisms $`\theta\circ\Phi_\alpha`$ and $`\Phi_\alpha\circ\tau`$ have equal differentials by normalization. Since $`S`$ is connected, they are equal. Since $`\tau(R(t))=R(t)`$, the image $`\Phi_\alpha(R(t))`$ belongs to $`K`$. Hence $`\gamma_\alpha(t)`$ belongs to $`\widetilde K`$.

Differentiating the commuting covering diagram gives $`dp_1(\gamma_\alpha'(0))=\varphi_\alpha(J)=Z_\alpha`$. Thus $`\gamma_\alpha'(0)=\widetilde Z_\alpha`$. Uniqueness of one-parameter subgroups gives the exponential identity. The algebraic diagonal identity and $`R(\pi)=-I`$ give

$$
p(\widetilde m_\alpha)=\Phi_\alpha(-I)=\alpha^\vee(-1)\in A.
$$

This element also belongs to $`K`$, as already proved. It therefore belongs to $`M=A\cap K`$, proving $`\widetilde m_\alpha\in\widetilde M`$.

For another normalized choice the first lemma gives tangent generator $`\widetilde Z_\alpha`$ or $`-\widetilde Z_\alpha`$. Uniqueness of one-parameter subgroups gives equality or reversal of the entire curve. Evaluation at $`\pi`$ gives equality or inversion of the endpoint.

The source identities give

$$
\widetilde m_\alpha^2=\widetilde\Phi_\alpha(\zeta),\qquad
\gamma_\alpha(4\pi)=1.
$$

The image of $`\zeta`$ lies in $`\ker p=\lbrace1,\epsilon\rbrace`$. A homomorphism from $`\widetilde S`$ factors through $`q`$ if and only if it kills $`\zeta`$; the descended homomorphism is smooth because $`q`$ has smooth local sections. Consequently its image is $`\epsilon`$ in the metaplectic case and $`1`$ otherwise. This proves the square dichotomy and the asserted periods.

Let $`D=d\mu(\widetilde Z_\alpha)`$, and suppose $`iDv=\lambda v`$ with $`v\ne0`$. The representation of the one-parameter subgroup satisfies $`\mu(\gamma_\alpha(t))=\exp(tD)`$, and therefore

$$
\mu(\gamma_\alpha(t))v=e^{-it\lambda}v.
$$

At any positive period $`T`$, this gives $`e^{-iT\lambda}=1`$, whence $`\lambda\in(2\pi/T)\mathbb Z`$. Taking $`T=4\pi`$, or $`T=2\pi`$ in the nonmetaplectic case, proves the spectral assertions. This completes the proof. $`\square`$

**Remark.** The nonmetaplectic conclusion is the identity $`\widetilde m_\alpha^2=1`$, rather than an assertion of exact order two in the full generality of Definition 4.1. For example, for $`G=\mathrm{PGL}_2(\mathbb R)`$ and the trivial double cover, the rank-one homomorphism kills $`-I`$, so $`\widetilde m_\alpha=1`$. In the metaplectic case the order is exactly four, since its square is $`\epsilon\ne1`$.

## Relation to the checked Lean statements

The source passages are (4.3) and its normalization and integration discussion on p. 710; (4.6), the coroot identity, (4.7), and the source rotation discussion on p. 711; and the spectral paragraph preceding Remark 4.10 on p. 712. The proof above organizes these assertions in their mathematical order. It is not a separately numbered theorem of ABPTV.

The existing checked results prove semisimple normalization under explicit Cartan hypotheses, actual compact rotation existence, sign uniqueness, the exponential characterization, the special-linear smooth structure and tangent Lie algebra, the connected smooth source double cover and its periods, the unique continuous lift of a given base rank-one homomorphism, and the square and spectral consequences for compatible rank-one maps. Smoothness of the lift is proved under an explicit target local-diffeomorphism hypothesis. `SemisimpleRootRotations.lean` assembles normalization, existence, uniqueness, sign, and exponential statements without assuming the desired normalized homomorphism or compact curve.

The following invocations above still require formal proofs before the full blueprint theorem may be marked proved:

1. The reductive algebraic-to-analytic comparisons, including root-space and Cartan statements on the derived Lie algebra and the compact-subgroup tangent comparison.
2. The algebraic rank-one theorem with its diagonal cocharacter identity. This supplies both integration into $`G`$ and the endpoint comparison at $`-1`$.
3. The target-cover smoothness comparisons needed for the lifted homomorphism with the prescribed target atlas. The connected smooth source double cover is now constructed in `RankOneCoverConstruction.lean` and `CoveringLieGroup.lean`; its existence is no longer an outstanding assumption.

An equality of Lie algebra coroots, by itself, does not prove the identity at $`-1`$: the positive and negative components of the real diagonal torus must not be conflated. Likewise, an existence theorem assuming a connected rank-one cover does not construct that cover. These are substantive remaining assertions, not consequences of changing a definition or a proof-status label.
