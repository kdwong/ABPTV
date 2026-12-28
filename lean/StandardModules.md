# Standard intertwining operators for real reductive groups

## 1. Normalized induction and the range of the assertion

Let $`G`$ be a real reductive group, $`K_0`$ a maximal compact subgroup,
$`K`$ its complexification, and $`\mathfrak g`$ the complexified Lie algebra
of $`G`$. For the classical theorems below one may take the real points
of a connected reductive algebraic group, with the usual choices of
compatible parabolic and maximal compact subgroups. Results for wider
classes of Lie groups require the corresponding analytic theorems for
those groups. In particular, the abstract algebraic arguments impose
no choice of a compact type and no condition on the action of a finite
central kernel.

Write $`P=MAN`$, $`\bar P=MA\bar N`$, $`L=MA`$, $`H=(K_0\cap L)_{\mathbb C}`$
and $`\mathfrak l=\mathrm{Lie}(L)_{\mathbb C}`$. Use the Langlands
decomposition with $`A`$ the split component, and put

$$
  \rho_P(X)=\tfrac12\mathrm{tr}(\mathrm{ad}(X)|_{\mathfrak n})
  \quad(X\in\mathfrak p).
$$

The symbols $`\mathfrak p`$, $`\mathfrak n`$ and $`\bar{\mathfrak n}`$ denote
the complexified Lie algebras of $`P`$, $`N`$ and $`\bar N`$. Write $`V^\vee`$
for the $`K`$-finite part of the complex linear dual of a
$`(\mathfrak g,K)`$-module $`V`$ with the contragredient actions.
Use the analogous convention with $`H`$ in place of $`K`$.

**Definition 1.1.** For an irreducible tempered representation $`E`$ of
$`M`$ and $`\nu\in\mathfrak a_{\mathbb C}^*`$, where
$`\mathfrak a=\mathrm{Lie}(A)`$, put

$$
 I_P(E,\nu)=
 \left\lbrace v:G\longrightarrow E^\infty\space\middle|\
 \begin{array}{l}
 v\text{ is smooth and right }K_0\text{-finite},\\
 v(m\exp X\thinspace n\thinspace g)=e^{(\nu+\rho_P)(X)}E(m)v(g)
 \end{array}\right\rbrace.
$$

Here $`E^\infty`$ is the smooth globalization and the action is by right
translation. In algebraic statements the same letter $`E`$ denotes the
Harish-Chandra module, extended trivially across $`A`$. A unitary
character of $`A`$ may be absorbed in the imaginary part of $`\nu`$.
A **standard module** has

$$
 \langle\mathrm{Re}\nu,\alpha^\vee\rangle>0
 \qquad(\mathfrak g_\alpha\subset\mathfrak n)
$$

for the positive restricted roots outside the Levi, using a compatible
minimal parabolic. The character is extended by zero on the coroots of
the Levi. Thus regularity of the full infinitesimal character is not a
hypothesis. The case $`P=G`$ has empty inequalities and the long map is the
identity with unit mass on the trivial group. Principal series from a minimal parabolic are a special case.

**Definition 1.2.** The algebraic normalized induction is the right
adjoint to restriction to $`(\mathfrak p,H)`$, applied to the module with
action

$$
 X\longmapsto dE(rX)+\big(\nu(rX)+\rho_P(X)\big)\mathrm{id},
$$

where $`r:\mathfrak p\to\mathfrak l`$ is the Levi projection. Explicitly,
a morphism $`V\to I_P(E,\nu)`$ is uniquely specified by its evaluation
at $`1`$, a $`(\mathfrak p,H)`$-morphism into this module. The right adjoint
here is formed in the category of algebraic pair modules. The project
constructs this object, proves the adjunction, and identifies its
compact restriction with regular $`H`$-equivariant sections on $`K`$.

The following comparisons must be distinguished. Algebraic restriction
to $`K`$ and extension from $`K`$ use
$`\mathfrak g=\mathfrak p+\mathfrak k`$, the prescribed intersection
$`\mathfrak p\cap\mathfrak k`$, and regularity of the group actions.
For real induction, restriction to $`K_0`$ uses $`G=PK_0`$. The finite
translates of a $`K_0`$-finite section lie in a finite-dimensional
space. Its evaluations are contained in a finite-dimensional
$`K_0\cap L`$-module, and extension of finite-dimensional compact
representations to the complexification identifies the compact
sections with the regular ones. Differentiation of the displayed
equivariance determines the same infinitesimal action, by the
infinitesimal Iwasawa sum. This comparison uses the real group and its
compact real form. For the general comparison of Harish-Chandra modules
and smooth admissible Fréchet representations of moderate growth in the
linear case see [Bernstein–Krötz, §§1 and 10.3](https://www.math.tau.ac.il/~bernstei/Publication_list/publication_texts/Bern-Kroetz-2014.pdf#page=2).

**Theorem 1.3 (Langlands quotient).** For every standard module as in
Definition 1.1 the standard operator

$$
 J_{\bar P\mid P}(E,\nu):I_P(E,\nu)\longrightarrow I_{\bar P}(E,\nu)
$$

is nonzero. Its kernel contains every proper submodule of the source.
Its image is the unique irreducible quotient, occurs with multiplicity
one, and is the unique irreducible submodule of the target. Moreover,

$$
 \mathrm{Hom}_{\mathfrak g,K}\big(I_P(E,\nu),I_{\bar P}(E,\nu)\big)
       =\mathbb C J_{\bar P\mid P}(E,\nu).
$$

For a fixed Haar measure $`d\bar n`$ the convention for the operator is

$$
 (J_{\bar P\mid P}v)(g)=\int_{\bar N}v(\bar n g)\thinspace d\bar n.
$$

At the identity the integral can be interpreted weakly against the
finite contragredient of the inducing module.

**References.** The image assertion is given explicitly in
[Sakellaridis, Theorem 10.5.2](https://math.jhu.edu/~sakellar/automorphic-files/book.pdf#page=140).
For proofs see
[Langlands, Lemmas 3.12 and 3.13](https://publications.ias.edu/sites/default/files/irred-ps.pdf#page=57)
and Wallach, *Real Reductive Groups I* (1988), §§5.3.1–5.3.4 and
5.4.1–5.4.2. Sections 2 and 3 below give the argument and the further
conclusions about multiplicity and the space of morphisms.

**Remark 1.4 (walls).** If the parameter is on a wall for a smaller
parabolic, first enlarge the Levi by the roots on which the real
part vanishes, and apply induction by stages. At the unitary parameter
in this Levi there can be several irreducible tempered summands. Apply
the theorem to each summand, retaining its multiplicity. A simple
image on the entire original induction does not follow. For instance,
the odd normalized principal series of $`\mathrm{SL}_2(\mathbb R)`$ at
zero [splits into the two limits of discrete series](https://math.berkeley.edu/~reb/courses/261/38.pdf#page=1). In the usual
weight basis $`v_j`$ with $`j`$ odd, the raising and lowering coefficients
are proportional to $`1+j`$ and $`1-j`$, respectively. The two half-lines
of positive and negative odd weights are invariant and each is
irreducible. Thus the source already has two nonisomorphic simple
quotients. See also [Barbasch, §2](https://www.math.utah.edu/~ptrapa/math-library/barbasch/dan_upq_reduction.pdf#page=8)
for the distinction between induction from a reducible tempered
representation and induction from one of its constituents.

## 2. A criterion in the algebraic category

Let $`V`$ be a rational $`(\mathfrak g,K)`$-module. Let $`\mathcal A`$
be the algebra of operators generated by $`K`$ and $`\mathfrak g`$ on $`V`$.
A matrix coefficient of $`(v,f)\in V\times V^\vee`$ is the linear form
$`u\mapsto f(uv)`$ on $`\mathcal A`$. A product of group elements and
Lie algebra elements will be called a word. Comparing coefficients on
words suffices by linearity. All submodules in this section are stable
under the Lie algebra and the full compact group.

**Lemma 2.1.** The finite contragredient separates a submodule from
every vector outside it. The annihilator of a submodule in the finite
contragredient is a submodule.

**Proof.** For a proper submodule $`C\subset V`$ and $`v\notin C`$, the
class of $`v`$ in $`V/C`$ belongs to a finite-dimensional rational
$`K`$-submodule. Complete reducibility gives a $`K`$-equivariant projection
onto that submodule. Compose projection and quotient with a linear
form nonzero on the indicated class. The resulting form belongs to
$`V^\vee`$, vanishes on $`C`$, and does not vanish on $`v`$. Invariance of
the annihilator follows from the inverse action of $`K`$ and the negative
transpose action of $`\mathfrak g`$. $`\square`$

**Proposition 2.2.** Suppose $`E`$ is irreducible and admissible for the
Levi pair. Put $`Y=I_{\bar P}(E,\nu)`$ and denote its evaluation by $`p`$.
Let $`e:V^\vee\to E^*`$ be linear. Suppose that $`e`$ and $`p`$ have separating
translates, meaning that a submodule contained in either kernel is zero.
Suppose there is a nonzero $`(\bar{\mathfrak p},H)`$-map
$`\beta:V\to E\otimes\mathbb C_{\nu-\rho_P}`$ such that

$$
 L(v,f)=(ef)(\beta v)
$$

depends only on the matrix coefficient of $`(v,f)`$. Let $`T:V\to Y`$ be
the Frobenius lift of $`\beta`$. Then $`\ker T`$ is the greatest proper
submodule of $`V`$, and $`J=T(V)`$ is simple. For every proper submodule
$`C\subset V`$ one has $`\mathrm{Hom}_{\mathfrak g,K}(C,J)=0`$.

**Proof.** Let $`C`$ be proper. By Lemma 2.1, its annihilator contains
a nonzero element. It therefore contains some $`f`$ with $`ef\ne0`$, by
separation. For $`v\in C`$, the matrix coefficient of $`(v,f)`$ is zero.
Consequently $`(ef)(\beta v)=0`$. The subspace $`\beta C`$ is stable
under the Levi pair, and cannot equal $`E`$, since $`ef\ne0`$. Thus
$`\beta C=0`$. As $`pT=\beta`$ and the translates of $`p`$ separate $`Y`$,
we obtain $`TC=0`$. Also $`T\ne0`$, because $`\beta\ne0`$. This proves the
assertion about the kernel. Passage to the quotient proves simplicity.

Put $`D=\ker T`$, and write $`q:V\to J`$ for the surjection determined by
$`T`$. Choose $`f\in D^\perp\cap V^\vee`$ with $`ef\ne0`$, and then $`v`$ with
$`L(v,f)\ne0`$. The latter choice is possible because the image of
$`\beta`$ is a nonzero Levi submodule of $`E`$. Write $`f=f_Jq`$. If
$`b:C\to J`$ is a nonzero morphism, it is surjective. Choose $`w\in C`$
with $`bw=qv`$. Extend $`f_Jb`$ to a $`K`$-finite functional $`g`$ on $`V`$ by
a compact equivariant retraction onto $`C`$. For each $`u\in\mathcal A`$,

$$
 g(uw)=f_J(b(uw))=f_J(q(uv))=f(uv).
$$

Thus $`0=L(w,g)=L(v,f)`$, a contradiction. $`\square`$

**Corollary 2.3.** The image is canonically isomorphic over $`V`$ to
every simple quotient of $`V`$. In finite length, it occurs exactly once
as a composition factor. If $`V`$ is admissible, both $`V`$ and $`J`$ are
Harish-Chandra modules.

**Proof.** Any maximal submodule equals the greatest proper submodule.
This gives the unique isomorphism commuting with the two quotient maps.
A second occurrence would be a quotient of a submodule of $`D`$,
contrary to Proposition 2.2. Choose $`x\notin D`$. Its finite compact
span generates $`V`$ over $`U(\mathfrak g)`$, since this span generates
a pair submodule containing $`x`$. The same is true of its image in $`J`$.
Admissibility passes to the quotient by complete reducibility on $`K`$.
$`\square`$

**Corollary 2.4.** Assume in addition that $`Y`$ is admissible and
$`Y^\vee`$ has a greatest proper submodule. Then every nonzero
submodule of $`Y`$ contains $`J`$ and every morphism $`V\to Y`$ is a unique
scalar multiple of $`T`$.

**Proof.** Let $`D'`$ be the greatest proper submodule of $`Y^\vee`$.
The annihilator $`(D')^\perp\cap Y`$ is nonzero, by Lemma 2.1 applied to
$`Y^\vee`$ and the finite bidual isomorphism for admissible modules.
It lies in every nonzero submodule of $`Y`$, because the annihilator
of each such submodule is proper in $`Y^\vee`$. Its inclusion in $`J`$
therefore identifies it with $`J`$. Let $`S:V\to Y`$ be nonzero. Since
$`J\subset S(V)`$, the restriction of $`S`$ to $`S^{-1}(J)`$ maps onto $`J`$.
Proposition 2.2 forces $`S^{-1}(J)=V`$. It follows that $`\ker S=D`$.
Since $`J`$ is irreducible and admissible, its endomorphism algebra is
$`\mathbb C`$ by Schur's lemma. This proves the assertion. $`\square`$

## 3. Identification with the convergent integral

**Proof of Theorem 1.3.** Use the dual realization
$`V^\vee=I_P(E^\vee,-\nu)`$ of $`V=I_P(E,\nu)`$, with $`e(f)=f(1)`$.
This realization follows from the compact pairing and the equality of
opposite half traces. The algebraic proof in
[CanonicalDual](LanglandsLean/RepresentationTheory/HarishChandra/Duality/CanonicalDual.lean)
uses the invariant projection to the trivial representation on regular
functions. Both evaluations have separating translates by Frobenius
reciprocity.

Choose $`a\in\mathfrak a`$ strictly positive on $`\mathfrak n`$, put
$`a_t=\exp(ta)`$ and $`c_t(n)=a_t n a_t^{-1}`$ for $`n\in\bar N`$.
Normalize the open-cell measure by the compact pairing. In the formulas
below the order of the two variables in the pairing is evaluation of
the functional on the vector. Put

$$
 m_{v,f}(t)=\int_{K_0} f(k)\big(v(k a_t)\big)\thinspace dk .
$$

The open cell and the change of variables $`n\mapsto c_t(n)`$ give

$$
 e^{(\rho_P-\nu)(a)t}m_{v,f}(t)
   =\int_{\bar N}f(c_t(n))\big(v(n)\big)\thinspace dn.
$$

Indeed the two normalization factors in the compact pairing combine
to the modular character, and the change of variables contributes
$`e^{-2\rho_P(a)t}`$. Since $`c_t(n)\to1`$, the right hand side tends to

$$
 L(v,f)=\int_{\bar N}f(1)\big(v(n)\big)\thinspace dn.
$$

The analytic inputs at this point are absolute convergence,
dominated convergence for the paired integrands, and real analyticity
of the finite matrix coefficients. The first two follow from the
tempered coefficient estimate on the Levi, Iwasawa estimates, and
convergence of the corresponding scalar integrals in the open
chamber, as in Wallach, §§5.3.1–5.3.4. The form of the estimate
needed here is

$$
 |\xi(E(m)x)|\le C_{x,\xi}(1+\ell(m))^{d_{x,\xi}}\Xi_M(m)
$$

for finite vectors $`x,\xi`$. Here $`\ell`$ is a nonnegative logarithmic
height on the Levi and $`\Xi_M`$ is its elementary spherical function
of parameter zero. The constants may depend on the two vectors.
The compact translates of each fixed pair of finite sections involve
only finitely many such estimates. No operator norm bound uniform in
all compact types is needed.

The limiting form is nonzero. For clarity, choose sections with
$`f(1)(v(1))\ne0`$, possible by surjectivity of evaluation. The integrand
is continuous and nonzero at $`1`$. Multiply $`v`$ by scalar regular
functions on the compact flag space. Their restrictions are uniformly
dense in the continuous functions by the complex Stone–Weierstrass
theorem, since they contain constants, are closed under conjugation
and separate points. A continuous function supported inside the open
cell can localize the integral to a neighborhood where its rotated real
part is positive. Absolute convergence passes this nonvanishing to
some regular multiplier. This argument uses no specified compact type.

By admissibility, $`L(v,\cdot)`$ is represented by a vector $`\beta v`$
of $`E`$. Indeed it vanishes on $`\ker e`$ and so gives a functional on
$`E^\vee`$ by surjectivity. Commutation of the compact Levi with $`a_t`$
shows that this functional is $`H`$-finite. The finite bidual is $`E`$.
The same reasoning for the infinitesimal Levi action gives
equivariance for the twist $`\nu-\rho_P`$. For a negative root vector
$`Y`$ with $`[a,Y]=cY`$, $`c<0`$, moving $`Y`$ across $`a_t`$ multiplies the
paired integrand after transposition by $`e^{ct}`$. The rescaled matrix
coefficient with the transposed test has a finite limit. Thus
$`\beta(Yv)=0`$. This proves opposite parabolic covariance.

The Taylor coefficients at zero of $`m_{v,f}`$ are
$`f(d\pi(a)^j v)/j!`$, where $`d\pi`$ is the differential of the action on
$`V`$ and $`f`$ on the right is viewed as an element of $`V^\vee`$. Equality
of matrix coefficients on words implies equality of all these Taylor
coefficients. Real analyticity on the connected real line then gives
equality for every $`t`$ and consequently equality of the leading values.
Proposition 2.2 and Corollary 2.3 now apply. The Frobenius lift agrees
with the standard operator, since the standard operator has exactly
this evaluation. Scaling the Haar measure scales the map without
changing its kernel or image.

Finally $`I_{\bar P}(E,\nu)^\vee=I_{\bar P}(E^\vee,-\nu)`$ is standard
for $`\bar P`$. The preceding argument applies to it with the roles of
the parabolics reversed. Corollary 2.4 proves the assertions about the
target and the space of morphisms. $`\square`$

## 4. An alternative deduction in the category of Harish-Chandra modules

The following argument gives a morphism with the required image
without mentioning a real group integral. It isolates two inputs from
Jacquet theory. It determines the morphism up to a scalar once the
opposite argument is applied.

Let $`D=V^\vee`$, $`V=I_P(E,\nu)`$. Write $`A`$ for the action of $`a`$ on
$`D`$, $`N^kD=\mathfrak n^kD`$ for the span of products of $`k`$ nilradical
operators, and $`N^0D=D`$. These powers refer to operators and do not
denote a lower central series. Let

$$
 \widehat D=\varprojlim_k D/N^kD,\qquad Z_\chi=\ker(A-\chi\mid\widehat D).
$$

By algebraic contragredience,
$`D\simeq I_P(E^\vee,-\nu)`$. Denote by $`q:D\to E^\vee`$ evaluation at
the identity. Then $`q`$ is onto, $`q(ND)=0`$, $`qA=\chi q`$, where

$$
 \chi=\rho_P(a)-\nu(a)-\omega_E(a).
$$

Here $`\omega_E(a)`$ is the scalar by which the Levi grading element acts
on $`E`$. It is zero in the convention of Definition 1.1. Allowing any
scalar makes the algebraic assertion independent of the choice of
splitting of the central character.

**Hypothesis 4.1 (ordinary exponent).** There exists $`b\in\mathbb C[x]`$
such that

$$
 b(A)\ker q\subset ND,\qquad b(\chi-t)\ne0\quad (t\in\mathbb R_{\ge0}).
$$

This is a condition on ordinary coinvariants, well before taking any
completion. An estimate by real parts suffices. The condition stated
here only excludes the indicated ray.

**Lemma 4.2.** Under Hypothesis 4.1, evaluation of the first component
induces an isomorphism $`Z_\chi\simeq E^\vee`$. Its inverse composed with
$`q`$ is a projection $`b_\infty:D\to Z_\chi`$ given at every finite level
by a polynomial in $`A`$. The space $`Z_\chi`$ consists of $`H`$-finite
vectors and is annihilated by $`\bar{\mathfrak n}`$.

**Proof.** Choose positive homogeneous generators for $`\mathfrak n`$
and let $`\mathcal C`$ be the finite set of their nonzero weights.
On $`D/ND`$ the polynomial $`u(x)=b(x)(x-\chi)`$ annihilates $`A`$.
If $`Y`$ is a product of $`k`$ generators of total weight $`c`$, then
$`u(A-c)Y=Yu(A)`$. The product of $`u(x-c)`$ over the possible total
weights $`c`$ therefore annihilates $`N^kD/N^{k+1}D`$. For $`k>0`$
all these weights are positive. Starting with $`b`$ at level one,
multiply successively by these polynomials and divide each resulting
polynomial by its value at $`\chi`$. This yields $`b_k`$ with

$$
 b_k(\chi)=1,\qquad b_k(A)\ker q\subset N^kD,\qquad
 b_k(\chi-t)\ne0\quad(t\ge0).
$$

Use $`b_0=1`$. For $`j\ge k`$, $`b_j(A)f-b_k(A)f\in N^kD`$.
Indeed the two expressions agree modulo $`N^kD`$ with
$`b_k(A)b_j(A)f`$, since $`q b_j(A)=q b_k(A)=q`$.
These classes define $`b_\infty f`$. They have weight $`\chi`$ because
$`(A-\chi)f\in\ker q`$. The first component recovers $`qf`$. Conversely
if $`z\in Z_\chi`$ and its first component has value $`qf`$, choose a
representative $`w`$ of $`z_k`$ at any level $`k\ge1`$. Then $`q(w-f)=0`$
and $`w\equiv b_k(A)w\equiv b_k(A)f\bmod N^kD`$. This proves uniqueness.

The projection commutes with $`H`$ and the Levi algebra because $`a`$ is
fixed by $`H`$ and central in the Levi. Its surjectivity gives
$`H`$-finiteness. For a homogeneous $`Y\in\bar{\mathfrak n}`$ of weight
$`-c<0`$, there is $`d`$ such that $`Y N^{k+d}D\subset N^kD`$ for all $`k`$.
Indeed, in commuting $`Y`$ through the generators, each iterated bracket
increases its weight by at least $`\min\mathcal C`$, and the adjoint
spectrum is finite. A uniform bound on the number of brackets follows.
If $`\mathfrak n=0`$, the assertion about the opposite nilradical is
empty. This gives a continuous action on the completion and sends
weight $`\chi`$ to $`\chi-c`$. But $`(x-\chi)b_k(x)`$ annihilates
$`D/N^kD`$ and is nonzero at $`\chi-c`$. Hence $`Y Z_\chi=0`$. $`\square`$

**Hypothesis 4.3 (restricted Casselman pairing).** There is an
$`H`$-invariant bilinear pairing $`B:V\times Z_\chi\to\mathbb C`$,
nondegenerate in the second variable and infinitesimally invariant
for $`Y`$ whenever both $`z`$ and $`Yz`$ belong to $`Z_\chi`$. Its required
naturality is the following assertion. For any submodule $`C\subset V\oplus V`$, a pair $`(z,-z')`$ in the closure of
$`C^\perp\cap(D\oplus D)`$ in $`\widehat D\oplus\widehat D`$, with
$`z,z'\in Z_\chi`$, satisfies

$$
 B(v,z)=B(w,z')\qquad ((v,w)\in C).
$$

For the relation with the classical theorem, put

$$
 J_+(V)=\left(\varprojlim V/\bar{\mathfrak n}^k V\right)^
 {H\text{-finite},\thinspace\mathfrak n\text{-torsion}},
 \qquad
 J_-(D)=\widehat D^{H\text{-finite},\thinspace\bar{\mathfrak n}\text{-torsion}} .
$$

Torsion means annihilation by all products of sufficiently many
operators from the indicated nilradical. By Lemma 4.2, $`Z_\chi`$
lies in $`J_-(D)`$. Casselman duality pairs $`J_+(V)`$ and $`J_-(D)`$
nondegenerately. Vectors in $`Z_\chi`$ annihilate
$`\bar{\mathfrak n}J_+(V)`$. The standard projection
$`J_+(V)/\bar{\mathfrak n}J_+(V)\simeq V/\bar{\mathfrak n}V`$
therefore gives the indicated pairing with $`V`$. For a submodule $`C`$,
the map of completions induced by $`D\oplus D\to C^\vee`$ kills the
closure of its kernel on $`D\oplus D`$. Functoriality of the pairing
then gives the stated naturality. These comparison and duality
facts are external to Lemma 4.2. See
[Yom Din, §§2–3, Theorem 2.3 and Remark 2.4](https://arxiv.org/pdf/1903.00582#page=7).
The author explicitly describes the analytic construction of the
pairing. The argument uses the pairing for general admissible modules,
without applying second adjointness for tempered modules to a
nontempered standard module.

**Proposition 4.4.** Hypotheses 4.1 and 4.3 imply the existence of a
morphism $`V\to I_{\bar P}(E,\nu)`$ with the kernel, image and
multiplicity properties of Proposition 2.2.

**Proof.** Set $`L(v,f)=B(v,b_\infty f)`$. By Lemma 4.2 and the
nondegeneracy assumption it is nonzero and vanishes on
$`V\times\ker q`$. Invariance and the finite bidual of $`E`$ give
$`L(v,f)=(qf)(\beta v)`$ with $`\beta`$ Levi equivariant for the opposite
normalized twist. Infinitesimal invariance and
$`\bar{\mathfrak n}Z_\chi=0`$ give $`\beta(\bar{\mathfrak n}V)=0`$.

Suppose $`f(uv)=g(uw)`$ for all $`u\in\mathcal A`$. Let $`C`$ be the
submodule generated by $`(v,w)`$ in $`V\oplus V`$. Then $`(f,-g)\in C^\perp`$.
Each $`(b_k(A)f,-b_k(A)g)`$ lies in the same annihilator. Consequently
$`(b_\infty f,-b_\infty g)`$ lies in its closure. Hypothesis 4.3 gives
$`L(v,f)=L(w,g)`$. Proposition 2.2 applies. $`\square`$

**Remark 4.5.** The construction is independent of the annihilating
polynomials by uniqueness of the lift. It proves no particular scalar
normalization for an integral. Applied also to the contragredient of
the opposite induction, it identifies the image of *every* nonzero
map between the indicated inductions by Corollary 2.4.

## 5. An exponent calculation for a general parabolic

This section explains how a minimal Jacquet module can supply
Hypothesis 4.1. The calculation uses the classical Bruhat filtration,
the tempered exponent criterion, and the theorems on ordinary
coinvariants specified below. The scope of the cited filtration
theorem is connected semisimple linear groups. The elementary
deductions hold whenever these inputs hold.

Fix $`P_0\subset P`$ minimal, with nilradical
$`\mathfrak n_0=\mathfrak n\oplus\mathfrak n_M`$ and maximal split
Lie algebra $`\mathfrak a_0\supset\mathfrak a`$. Write $`\Sigma^+`$ for
its positive restricted roots, $`\Delta`$ for the simple roots, $`J`$
for the Levi simple roots, $`W`$ for the restricted Weyl group, and
$`W_M`$ for the Levi Weyl group. Let $`\rho_0`$ and $`\rho_{M,0}`$ be half
sums of the positive roots, counted with multiplicity, for $`G`$ and
$`M`$. Thus $`\rho_0=\rho_P+\rho_{M,0}`$. Use the reduced system of
indivisible roots for Weyl words if the restricted system is
nonreduced. Put $`\xi=\mathrm{Re}\nu`$, extended to be zero on
the Levi coroots. Choose $`a`$ in the open face determined by $`J`$.
In this section $`E`$ is trivial across $`A`$ and
$`\chi=(\rho_P-\nu)(a)`$.

**Lemma 5.1.** Suppose $`w`$ is the minimal representative of its
coset in $`W/W_M`$, so $`w\Sigma_M^+\subset\Sigma^+`$. If $`w\ne1`$ then
$`(w\xi)(a)<\xi(a)`$.

**Proof.** Read a reduced expression for $`w`$ from right to left. In
passing from a suffix $`v`$ to $`s_i v`$ the decrease in the evaluation
at $`a`$ is

$$
 \alpha_i(a)\langle\xi,v^{-1}\alpha_i^\vee\rangle.
$$

The root $`v^{-1}\alpha_i`$ is positive and belongs to the inversion
set $`\lbrace\gamma>0:w\gamma<0\rbrace`$, hence lies outside the Levi. Each
decrease is nonnegative. For the rightmost letter $`v=1`$, the simple
root $`\alpha_i`$ itself lies outside the Levi. That decrease is strictly
positive. $`\square`$

**Definition 5.2.** For this calculation use

$$
 J^*_{\mathfrak n_0}(D)=
 \lbrace f\in D^*: f(\mathfrak n_0^kD)=0\text{ for some }k\ge0\rbrace.
$$

This is the nilradical torsion part of the full algebraic dual, with
infinitesimal action by negative transposes. It is important here to
distinguish this convention from the completion in Section 4.

**Proposition 5.3.** Suppose the ordinary Levi module
$`D/\mathfrak n D`$ is Harish-Chandra and separated for the
$`\mathfrak n_M`$-adic filtration. Suppose $`J^*_{\mathfrak n_0}(D)`$
has a finite filtration whose initial space annihilates $`\ker q`$ and
whose successive quotients are spanned by generalized $`-A^t`$-weight
vectors of weights $`\mu`$ with $`\mathrm{Re}\mu< -\mathrm{Re}\chi`$. Then Hypothesis 4.1 holds.

**Proof.** The action of $`a`$ on the ordinary Levi module satisfies a
nonzero polynomial. Indeed, morphisms of a finitely generated pair
module into an admissible one are determined by finitely many values,
each in a finite sum of finite-dimensional isotypic spaces. Apply
this to powers of the central action.

The functionals in $`J^*_{\mathfrak n_0}(D)`$ which kill $`\mathfrak nD`$
separate $`D/\mathfrak nD`$. To see this, if $`v\notin\mathfrak nD`$,
choose $`k`$ with $`v\notin\mathfrak nD+\mathfrak n_M^kD`$ and a linear
form killing this sum but nonzero at $`v`$. The inclusion
$`\mathfrak n_0^kD\subset\mathfrak nD+\mathfrak n_M^kD`$ follows from
$`[\mathfrak n_M,\mathfrak n]\subset\mathfrak n`$.

Each $`f`$ in the filtration admits a polynomial $`p_f`$ nonzero on
$`\chi-\mathbb R_{\ge0}`$ with $`f(p_f(A)\ker q)=0`$. At the initial
stage take $`1`$. For a lift of a generalized weight vector multiply
the preceding annihilator by $`(x+\mu)^m`$, where $`m`$ is a sufficient
exponent. Products of the annihilators work for sums because $`\ker q`$
is $`A`$-stable. Consequently no nonzero vector in $`\ker q/\mathfrak nD`$
has eigenvalue $`z`$ on the ray. Indeed on such a vector the equation
implies $`p_f(z)f(v)=0`$ for every separating form.

Take a nonzero annihilator of least degree for the action on
$`\ker q/\mathfrak nD`$. A root $`z`$ on the ray could be cancelled,
since $`A-z`$ is injective there. This contradicts minimality. $`\square`$

**Application of the Bruhat filtration.** For the classical inputs on
the full dual see [Abe, Theorem 6.1 and Lemma 6.3](https://ems.press/content/serial-article-files/41170#page=30)
with the trivial nilradical character, together with the
[automatic continuity comparison preceding Theorem 7.5](https://ems.press/content/serial-article-files/41170#page=34).
The use of the support filtration in this comparison is an analytic
input. The underlying space of the ordinary Jacquet module is also
described algebraically. We spell out the weight calculation because
using the geometric lemma for non-Archimedean groups in its place
would omit transverse derivatives.

The tempered exponent criterion for $`E^\vee`$ gives
$`-\rho_{M,0}-\theta`$ for the real parts of the weights on the
minimal Jacquet module in its full dual, where $`\theta`$ is a
nonnegative linear combination of roots in $`J`$. In the ordinary
coinvariant convention this follows by negating the normalized
exponents and subtracting $`\rho_{M,0}`$. Passage from first
coinvariants to higher powers subtracts further positive Levi roots
on the dual. See [Yom Din, §3.2](https://arxiv.org/pdf/1903.00582#page=9)
for the tempered criterion and the choice of opposite parabolic.

The piece of the filtration indexed by $`w\in W/W_M`$, represented
as above, has real parts of weights of the form

$$
 w(\xi-\rho_0-\theta)
   -\sum_{\alpha>0,\thickspace w^{-1}\alpha<0} m_\alpha\alpha-\beta
 = -\rho_0+w(\xi-\theta)-\beta,
$$

where $`m_\alpha=\dim\mathfrak g_\alpha`$ and $`\beta`$ is a nonnegative
integral combination of positive roots. Indeed the inducing dual
contributes $`w(\xi-\rho_P-\rho_{M,0}-\theta)`$. The inverse root
operators of the twisted induced module contribute at least one
negative copy of each inverted root, for each basis vector of its
root space. The additional inverse powers and the remaining negative
root operators account for $`-\beta`$. The displayed identity uses
$`\rho_0-w\rho_0=\sum_{\alpha>0,\thickspace w^{-1}\alpha<0}m_\alpha\alpha`$,
obtained by splitting the positive roots according to the sign of
their inverse images. This calculation is on the entire generalized
weight space and does not require semisimplicity of the split action.

On the closed cell $`w=1`$, the order-zero distributions are precisely
evaluation at $`1`$ followed by a Levi Jacquet functional. Their
restrictions annihilate $`\ker q`$. A positive transverse order
contributes at least one negative root from $`\bar{\mathfrak n}`$,
so $`\beta(a)>0`$ for those terms. For $`w\ne1`$, Lemma 5.1 gives a
strict decrease and $`(w\theta)(a)\ge0`$, since all positive Levi
roots have positive images. Thus after the order-zero space every
real part evaluated at $`a`$ is strictly less than $`-\mathrm{Re}\chi`$.
Applying Proposition 5.3 gives the desired estimate.

The remaining classical inputs here are the [Harish-Chandra property of ordinary parabolic restriction, Yom Din, Lemma 3.4](https://arxiv.org/pdf/1903.00582#page=9)
and [Casselman’s injection into the completion](https://www.math.utah.edu/~ptrapa/math-library/casselman/cassICM.pdf#page=3)
applied on the Levi. These hypotheses are distinct from
the estimate on the Bruhat pieces. They concern the Levi quotient
itself, not an asserted irreducible image.

**Remark 5.4 (comparison with smooth coinvariants).** In
[Xiao–Yu, Theorem 1.1](https://arxiv.org/pdf/2611.25367#page=2)
the authors prove the following comparison for a standard
parabolic $`Q=LU`$ in a real linear reductive group and a
Casselman–Wallach representation $`\pi`$. With $`\mathfrak u`$
the complexified Lie algebra of $`U`$, the inclusion of the
$`K_0`$-finite vectors induces natural isomorphisms

$$
 H_i(\mathfrak u,\pi_{K_0})^\infty
 \simeq H_i(\mathfrak u,\pi)
 \qquad (i\ge0).
$$

Here the superscript denotes smooth globalization for the Levi.
In degree zero the statement identifies the globalization of
algebraic coinvariants with smooth coinvariants for the same
nilradical. The opposite pairing used in Section 4 compares
two different nilradicals and involves a contragredient. Its
existence requires a separate argument. The comparison above
is stated for linear groups.

## 6. The ordinary exponent bound and a dualizing automorphism

In this section we prove the quotient assertion without using the
Casselman pairing. We give a second identification with the opposite
induction under the dualizing property stated below. All the deductions
from the hypotheses take place in the algebraic category.

**Definition 6.1.** A nonzero module $`D`$ is *monoform* if every
nonzero morphism $`U\to D`$ from a submodule $`U\subset D`$ is injective.
Equivalently, for every $`0\ne L\subset D`$ the modules $`D`$ and $`D/L`$
have no common nonzero submodule up to isomorphism. Indeed the image
of a noninjective, nonzero map from $`U`$ is such a submodule for
$`L`$ equal to its kernel. Conversely a common submodule pulls back to
a submodule of $`D`$ with a nonzero morphism to $`D`$ killing $`L`$.
See [Kanda, Definition 4.1.1](https://ryokanda.net/theses/RyoKanda_Atom_spectra_of_Grothendieck_categories_with_hyperref_20130204.pdf#page=12).

**Lemma 6.2 (Artin–Rees).** Suppose $`\mathfrak u`$ is a finite-dimensional
nilpotent complex Lie algebra and $`D`$ is finitely generated over
$`U(\mathfrak u)`$. Let $`W_0\supset W_1\supset\cdots`$ be subspaces
of $`D`$ with $`\mathfrak u W_s\subset W_{s+1}`$. Then there exists
$`c\ge0`$ such that for every $`s\ge0`$ one has

$$
 W_0\cap\mathfrak u^{s+c}D\subset W_s.
$$

**Proof.** On the space of sequences with coefficients in $`D`$, put
$`(S_j(X)v)_k=Xv_{k-j}`$ for $`X\in\mathfrak u`$ and $`j\ge0`$, taking
negative coefficients to be zero. The bracket is
$`[S_i(X),S_j(Y)]=S_{i+j}([X,Y])`$. The Lie algebra generated by the
$`S_0(X),S_1(X)`$ is finite dimensional. In fact a bracket of length
$`r`$ has degree at most $`r`$ and its coefficient belongs to the $`r`$th
term of the lower central series, indexed from $`\mathfrak u`$ at
$`r=1`$. Sufficiently long brackets vanish.

The module generated in degree zero by a finite set of
$`\mathfrak u`$-generators of $`D`$ is Noetherian by the enveloping
algebra theorem. Its degree-$`k`$ part contains $`\mathfrak u^kD`$ by
successive application of $`S_1(X)`$. For $`c\ge0`$ the sequences with
$`v_j\in W_{\max(j-c,0)}`$ form a stable subspace. These subspaces are
increasing in $`c`$, so their intersections with the indicated
Noetherian module stabilize. Fix $`c`$ at which stabilization holds.
A single vector of $`W_0\cap\mathfrak u^{s+c}D`$ placed in degree
$`s+c`$ belongs to the intersection at $`s+c`$, hence to that at $`c`$.
This proves the inclusion. $`\square`$

**Proposition 6.3.** Retain $`V,D,A,q,\chi`$ from Section 4 and assume
Hypothesis 4.1. Suppose $`\mathfrak u\subset\mathfrak p`$ is nilpotent,
$`\mathfrak n\subset\mathfrak u`$, $`D`$ is finitely generated over
$`U(\mathfrak u)`$ and $`Z=q(\mathfrak u D)\ne E^\vee`$. Then $`D`$ is
monoform.

**Proof.** Let $`b:U\to D`$ be a morphism on a submodule and suppose
$`\ker b\ne0`$. Each nonzero submodule of $`D`$ evaluates onto $`E^\vee`$
by separation and irreducibility. Hence $`q(\ker b)=E^\vee`$.

Put $`W_0=U`$ and $`W_j=\lbrace x\in U:q(bx)\in Z\rbrace`$ for $`j\ge1`$. Then
$`\mathfrak u W_j\subset W_{j+1}`$ since $`b`$ is equivariant. By
Lemma 6.2 there exists $`k`$ with $`U\cap\mathfrak u^kD\subset W_1`$.
For any $`x\in U`$, subtract a vector of $`\ker b`$ with the same
evaluation to obtain $`x'`$ with $`qx'=0`$, $`bx'=bx`$. The polynomial
$`b_k`$ of Lemma 4.2 gives

$$
 b_k(A)x'\in U\cap\mathfrak n^kD\subset W_1,\qquad
 q\big(b\thinspace b_k(A)x'\big)=b_k(\chi)q(bx')=q(bx).
$$

Thus $`q(bU)\subset Z`$. As $`Z`$ is proper, $`bU=0`$. $`\square`$

For $`\mathfrak u=\mathfrak n_0`$ the required finite generation of
a Harish-Chandra module is the consequence of Osborne's lemma used
in [Emerton–Nadler–Vilonen, §2](https://www.math.uchicago.edu/~emerton/pdffiles/geom_jacquet.pdf#page=3).
Here $`Z=\mathfrak n_M E^\vee`$ by evaluation. Its properness follows
from separation on the Levi. Indeed equality would imply
$`\mathfrak n_M^j E^\vee=E^\vee`$ for every $`j`$. The Harish-Chandra
property of the induced modules and these general nilradical facts
are distinct inputs.

**Corollary 6.4.** Under the hypotheses of Proposition 6.3, if $`V`$
is finitely generated over $`U(\mathfrak g)`$, it has a greatest proper
submodule $`C`$. The quotient $`J=V/C`$ is irreducible and occurs with
multiplicity one.

**Proof.** If a proper submodule $`B\subsetneq V`$ and $`V`$ had a common
nonzero quotient $`W`$, the transpose of $`B\to W`$ would embed $`W^\vee`$
in $`B^\vee`$, and that of $`V\to W`$ would embed $`W^\vee`$ in $`D`$. The
restriction $`D\to B^\vee`$ is onto with nonzero kernel, by complete
reducibility on $`K`$ and Lemma 2.1. Since $`W^\vee\ne0`$, this
contradicts Definition 6.1. Finite generation and the Noetherian
property of $`U(\mathfrak g)`$ give a maximal proper submodule $`C`$.
For every proper submodule $`B`$ the projection $`V\to J`$ kills $`B`$,
since otherwise $`B\to J`$ is surjective. Thus $`C`$ is the greatest
proper submodule. No submodule of $`C`$ can map onto $`J`$, which proves
the multiplicity assertion in finite length. $`\square`$

**Proposition 6.5.** Suppose the assumptions of Corollary 6.4 hold
and $`V`$ is admissible. Let $`c`$ be an automorphism of the pair
preserving the Levi, sending $`\bar P`$ to $`P`$, and satisfying
$`\nu\circ c=-\nu`$ on the Levi. Denote restriction by $`c`$ by a
superscript $`c`$. Assume

$$
 (E^\vee)^c\simeq E,\qquad (S^\vee)^c\simeq S
 \quad\text{for every irreducible admissible ambient module } S.
$$

Then $`\mathrm{Hom}_{\mathfrak g,K}(V,I_{\bar P}(E,\nu))`$ is
one dimensional and each of its nonzero elements has image equal to
the unique simple submodule of the target and isomorphic to $`J`$.

**Proof.** The Lie isomorphism between the two parabolics conjugates
the adjoint actions on their nilradicals. Hence it transports the
half traces. Evaluation and Frobenius reciprocity therefore give

$$
 D^c\simeq I_P(E^\vee,-\nu)^c\simeq I_{\bar P}(E,\nu).
$$

In particular the target is monoform. Write $`p:V\to J`$ for the
quotient. Define $`T`$ by the composite

$$
 V\xrightarrow{p}J\xrightarrow{\sim}(J^\vee)^c
 \xrightarrow{(p^\vee)^c}D^c\xrightarrow{\sim} I_{\bar P}(E,\nu).
$$

Since $`p^\vee`$ is injective, $`T`$ has kernel $`C`$. A simple submodule
of a monoform module is contained in every nonzero submodule.
Otherwise projection onto that simple submodule from a direct sum
would contradict Definition 6.1. Now use the last paragraph of the
argument of Corollary 2.4, with Corollary 6.4 supplying the absence
of any second copy of $`J`$. $`\square`$

**Remark 6.6 (scope of the dualizing hypothesis).** For the full group
of real points of a connected reductive algebraic group, a compatible
choice is obtained from [Adams, Theorem 1.2 and Corollary 1.4](https://math.umd.edu/~jda/preprints/realchevalley.pdf#page=2).
Here are the details concerning compatibility. Fix a Cartan involution
$`\vartheta`$ defining $`K_0`$ and a $`\vartheta`$-stable fundamental Cartan
subgroup $`T`$ of $`L`$, that is, a Cartan subgroup of minimum split rank
in $`L`$. It contains $`A`$ and is a Cartan subgroup of $`G`$. Start with
a fundamental Chevalley involution $`c_0`$ of $`G`$ commuting with
$`\vartheta`$, as in Adams's construction. By the
[proof of Lemma 3.7](https://math.umd.edu/~jda/preprints/realchevalley.pdf#page=9)
there is $`g\in G`$ such that $`\mathrm{Int}(g)c_0`$ acts by
inversion on $`T`$.

One may take $`g\in K_0`$. Indeed $`\vartheta(g)`$ has the same property,
so $`g^{-1}\vartheta(g)`$ centralizes $`c_0(T)`$. Write
$`g=k\exp X`$ with $`k\in K_0`$ and $`\vartheta X=-X`$. Then
$`\exp(-2X)`$ centralizes $`c_0(T)`$, and so does $`\exp X`$. To see the
last assertion in a faithful Cartan-compatible linear representation,
$`X`$ is self-adjoint and the positive matrix $`\exp X`$ is a function
of $`\exp(-2X)`$ by the spectral theorem. Replacing $`g`$ by $`k`$ gives
an automorphism $`c=\mathrm{Int}(k)c_0`$ preserving $`K_0`$.
It inverts $`A`$, normalizes its centralizer $`L`$, and exchanges the
two parabolics. Its restriction to $`L`$ is inversion on a fundamental
Cartan of $`L`$. In particular this restriction is an involution,
since over the complex numbers an automorphism acting by inversion
on a Cartan differs from a Chevalley involution for that Cartan by
an inner automorphism from the Cartan. The two factors cancel on
squaring. Apply Adams's corollary to $`L`$ and to $`G`$, using the fact
that an inner change by $`k`$ preserves equivalence. This proves the
two dualizing properties in Proposition 6.5.

The use of a real dualizing automorphism is external to the algebraic
argument. For a different real form of the group of points, a subgroup
of finite index, or a central covering group, Proposition 6.5 requires
its stated hypotheses. The proofs using a convergent integral or
Casselman duality have no such requirement.

## 7. Factorization for a general Levi subgroup

In this section $`L=MA`$ is the Levi of Definition 1.1. Let
$`\mathcal P(L)`$ denote the parabolic subgroups of $`G`$ with this
specified Levi subgroup. Fix $`P\in\mathcal P(L)`$. Write $`N_Q`$ for
the unipotent radical of $`Q`$ and $`\bar Q`$ for its opposite with the
same Levi. Put

$$
 U_{Q\mid P}=N_Q\cap N_{\bar P}.
$$

The real split space $`\mathfrak a`$ is divided into chambers by the
kernels of the nonzero weights on $`\mathfrak g`$. The chamber of $`Q`$
is the one on which the weights on $`\mathfrak n_Q`$ are positive.
For $`Q,R\in\mathcal P(L)`$ denote the set of hyperplanes separating
their chambers by $`\mathcal H(Q,R)`$. Each hyperplane is counted
once, including when distinct positive multiples of a weight occur.
A string $`P=P_0,P_1,\ldots,P_m=Q`$ is *minimal* if consecutive
chambers are adjacent and $`m=|\mathcal H(P,Q)|`$.

**Lemma 7.1.** A minimal string crosses each separating hyperplane
once and no other hyperplane. Such strings exist. For three
parabolics $`P,Q,R`$ the condition

$$
 \mathcal H(P,Q)\subseteq\mathcal H(P,R)
 \tag{7.1}
$$

is equivalent to the existence of a minimal string from $`P`$ to $`R`$
through $`Q`$.

**Proof.** A segment between interior points of the respective
chambers crosses each separating hyperplane once and each other
hyperplane zero times. The endpoints can be chosen to avoid
simultaneous crossings. Indeed, for one endpoint fixed, the union
of the spans of that endpoint and the intersections of distinct
hyperplanes is contained in a finite union of proper subspaces.
Every string of adjacent chambers has to cross each separating
hyperplane at least once. This proves the first two assertions.
Under (7.1) the sets $`\mathcal H(P,Q)`$ and $`\mathcal H(Q,R)`$
partition $`\mathcal H(P,R)`$, by inspection of the three signs.
Concatenate minimal strings for the two intervals. The converse
follows from the first assertion. $`\square`$

**Lemma 7.2 (measures).** Under (7.1) multiplication gives a
diffeomorphism

$$
 U_{Q\mid P}\times U_{R\mid Q}\longrightarrow U_{R\mid P},
 \qquad (n_1,n_2)\longmapsto n_1n_2.
$$

One can choose Haar measures for which this map carries the
product measure to the measure on $`U_{R\mid P}`$ for every such
triple.

**Proof.** By the partition of hyperplanes and the signs of the
weights, the target Lie algebra is the direct sum as a vector space
of the two source Lie algebras. All three are sums of root spaces
in $`\mathfrak n_R`$. Fix Lebesgue measures on the real root spaces,
taking orthogonal measures for a fixed compatible inner product if
invariance under compact Weyl representatives is required. Use the
corresponding product measures in exponential coordinates. The
exponential map is a diffeomorphism on these real unipotent groups.

Order the root spaces by increasing value on an interior point of
the chamber of $`R`$. In the finite Baker–Campbell–Hausdorff formula,
the coordinate of weight $`\alpha`$ is the sum of the two coordinates
of weight $`\alpha`$ plus a polynomial in coordinates of strictly
lower value. Indeed each nonzero bracket adds the weights of its
arguments. Since each root space in the target occurs in exactly
one source, successive solution of these equations gives a
polynomial inverse in exponential coordinates. The absolute
Jacobian is one. The same calculation for translation by a fixed
element proves that the exponential coordinate measures are Haar
measures. $`\square`$

**Theorem 7.3 (factorization).** For an irreducible tempered
inducing representation $`E`$ define the unnormalized standard
operator between the normalized inductions, in its domain of
absolute convergence, by

$$
 (J_{Q\mid P}(E,\nu)v)(g)=\int_{U_{Q\mid P}}v(ng)\thinspace dn .
$$

With the measures of Lemma 7.2 and unit mass on the trivial group,
$`J_{P\mid P}=1`$. Under (7.1) one has

$$
 J_{R\mid P}(E,\nu)=J_{R\mid Q}(E,\nu)J_{Q\mid P}(E,\nu).
 \tag{7.2}
$$

In particular, for every minimal string from $`P`$ to $`Q`$,

$$
 J_{Q\mid P}(E,\nu)=
 J_{P_m\mid P_{m-1}}(E,\nu)\cdots J_{P_1\mid P_0}(E,\nu).
 \tag{7.3}
$$

These are identities in the common domain of convergence, in
particular at the positive parameters of Definition 1.1 with
initial parabolic $`P`$, and subsequently identities of meromorphic
families wherever the standard continuation theorem applies.

**Proof.** The domain needed for an individual integral with
tempered data is given by strict positivity on the roots crossed
by that integral. Every factor of an increasing string crosses
only roots positive for its initial parabolic and for $`P`$.
The convergence and continuation assertions here use the real
standard intertwining theorem. For the precise product identities
see [Knapp–Stein, II, Theorem 7.6(i)–(iii) and Corollary 7.7](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf#page=37),
and [Arthur, §1, properties (J1)–(J5)](https://www.claymath.org/library/cw/arthur/pdf/28.pdf#page=8).

For a separating smooth dual functional $`\ell`$ on the inducing
space and a fixed $`g`$, the scalar integral for the right hand
side of (7.2) is

$$
 \int_{U_{R\mid Q}}\int_{U_{Q\mid P}}
         \ell\big(v(n_1 n_2 g)\big)\thinspace dn_1\thinspace dn_2.
$$

Absolute integrability for this application of Fubini follows from
absolute integrability of the single scalar integral for $`R\mid P`$
by Lemma 7.2. Fubini and that lemma identify the displayed integral
with the scalar coefficient on the left. The coefficients separate
the sections. Iteration using Lemma 7.1 gives (7.3). The same proof
at $`g=1`$ suffices to identify a product of already constructed
intertwiners because evaluation determines a morphism by Frobenius
reciprocity. Analytic continuation of each compact coefficient
preserves the identity. $`\square`$

**Corollary 7.4 (rank one).** For a wall $`\ker\beta`$ between
adjacent parabolics let $`L_\beta`$ be the centralizer of the
connected subtorus with Lie algebra $`\ker\beta`$. There is a
common larger parabolic $`D`$ with Levi $`L_\beta`$ containing the
two adjacent parabolics. The corresponding factor in (7.3) is
the induction from $`D`$ of the opposite operator for $`L_\beta`$,
of relative split rank one.

**Proof.** A point in the relative interior of the common face
defines $`D`$ by the nonnegative weights at that point. Its zero
weights define $`L_\beta`$. The two parabolics have common radical
factor $`N_D`$ and induce opposite parabolics in $`L_\beta`$. The
nilradical of either is the direct sum of $`\mathfrak n_D`$ and its
nilradical in $`\mathfrak l_\beta`$. Consequently the half traces
add. The integration subgroup is contained in $`L_\beta`$ and is
the opposite radical there. In the realization by stages,
evaluation on a section at an element $`k\in K_0`$ gives the
inner section $`l\mapsto e^{-\rho_D(\log a_D(l))}v(lk)`$,
where $`a_D(l)`$ is the split component of $`l`$ and the full
parameter has been assigned to the inner induction. The factor
from $`\rho_D`$ is one on the unipotent integration subgroup.
Thus applying the inner operator to these sections gives the
adjacent integral at every $`k`$. Compact restriction is injective.
$`\square`$

**Definition 7.5 (Weyl notation).** Choose a minimal parabolic
$`P_{\min}\subset P`$ with split component $`A_0\supset A`$. Use the
reduced system of indivisible restricted roots on $`\mathfrak a_0`$,
the Lie algebra of $`A_0`$, with positive roots $`\Phi^+`$ given by
$`P_{\min}`$. Write $`W`$ for the full restricted Weyl group, $`\Phi_L`$
for the Levi subsystem, $`\Phi_L^+=\Phi_L\cap\Phi^+`$, and

$$
 \mathrm{Inv}(w)=\lbrace\alpha\in\Phi^+:w\alpha<0\rbrace,
 \qquad \ell(w)=|\mathrm{Inv}(w)|.
$$

Here a negative root is one belonging to $`-\Phi^+`$. Multiples
removed from the reduced system are retained in all Lie algebra
traces and measures.

Suppose $`w`$ carries the Levi to a standard Levi $`L_w`$, with
$`w\Phi_L^+=\Phi_{L_w}^+`$. Write $`P'_w`$ for the standard parabolic
with this Levi. For a representative $`\dot w\in N_{K_0}(A_0)`$ put

$$
 Q_w=\dot w^{-1}P'_w\dot w,\qquad
 (\mathcal T_{\dot w}v)(g)=v(\dot w^{-1}g).
$$

The first parabolic has the original Levi $`L`$. The second formula
is an isomorphism from $`I_{Q_w}(E,\nu)`$ to
$`I_{P'_w}({}^{\dot w}E,w\nu)`$, where
$`\thinspace{}^{\dot w}E(m)=E(\dot w^{-1}m\dot w)`$ and
$`(w\nu)(X)=\nu(\mathrm{Ad}(\dot w^{-1})X)`$ on the transported
split space. Indeed conjugation transports the equivariance law,
including the half trace, and left translation commutes with right
translation. Define

$$
 A(\dot w;E,\nu)=\mathcal T_{\dot w} J_{Q_w\mid P}(E,\nu).
$$

**Theorem 7.6 (length-additive factorization).** Suppose
$`u_0=1,\space u_{j+1}=v_{j+1}u_j`$ for $`0\le j<m`$ and

$$
 \ell(u_m)=\sum_{j=1}^{m}\ell(v_j).
$$

Assume each $`u_j`$ transports the Levi and its positive roots as in
Definition 7.5. Identify the representatives by
$`\dot u_0=1,\space\dot u_{j+1}=\dot v_{j+1}\dot u_j`$ and choose
measures compatibly with conjugation. At a standard parameter,

$$
 A(\dot u_m;E,\nu)
   = A(\dot v_m;{}^{\dot u_{m-1}}E,u_{m-1}\nu)
      \cdots A(\dot v_1;E,\nu).
 \tag{7.4}
$$

Each factor starts at the standard parabolic for the transported
Levi. In particular $`A(\dot v;{}^{\dot u}E,u\nu)A(\dot u;E,\nu) =A(\dot v\dot u;E,\nu)`$ if $`\ell(vu)=\ell(v)+\ell(u)`$ under the same
Levi hypotheses.

**Proof.** A sign inspection gives

$$
 \ell(vu)=\ell(v)+\ell(u)-
      2|\mathrm{Inv}(v)\cap\mathrm{Inv}(u^{-1})|.
$$

Indeed among the roots sent from positive to negative by $`u`$, an
inversion of $`v`$ on the negative of the image cancels a sign change.
All other inversions of $`v`$ add sign changes. Equality of the total
lengths forces equality at each step by subadditivity, so
$`\mathrm{Inv}(u_j)\subseteq\mathrm{Inv}(u_{j+1})`$.

For each wall in $`\mathfrak a`$ choose one root
$`\alpha\in\Phi^+\setminus\Phi_L^+`$ defining it. Since $`u_j\alpha`$
is outside the transported Levi, the wall separates $`P`$ from
$`Q_{u_j}`$ precisely when $`u_j\alpha<0`$. This condition is independent
of the root chosen, since all positive roots defining the same wall
restrict to positive multiples of one another. Thus the sequence
of separating sets increases, and Theorem 7.3 applies successively.

Conjugation by $`\dot u_j`$ carries the integration subgroup for
$`Q_{u_{j+1}}\mid Q_{u_j}`$ to the subgroup for the next Weyl factor.
Changing variables by this conjugation shows that its operator is

$$
 \mathcal T_{\dot u_{j+1}} J_{Q_{u_{j+1}}\mid Q_{u_j}}
                   \mathcal T_{\dot u_j}^{-1}.
$$

The intermediate identifications cancel. This proves (7.4).
For other choices of representatives the formula uses the
corresponding Levi isomorphisms. In particular a discrepancy
between two lifts need not act on the inducing space by a scalar.
$`\square`$

**Corollary 7.7.** Let $`w_G`$ and $`w_L`$ be the longest elements of
the full and Levi Weyl groups for the chosen positive systems.
Then $`w^L=w_Gw_L`$ has $`Q_{w^L}=\bar P`$ and

$$
 \mathrm{Inv}(w^L)=\Phi^+\setminus\Phi_L^+.
$$

Each length-additive product as in Theorem 7.6 for $`w^L`$ has
image isomorphic to the irreducible Langlands quotient. The
same conclusion holds for every minimal string from $`P`$ to
$`\bar P`$.

**Proof.** The element $`w_L`$ reverses the positive roots of $`L`$
and permutes the positive roots outside $`L`$. The latter assertion
follows because a simple reflection of $`L`$ preserves all simple
root coefficients outside the Levi. The longest element $`w_G`$
reverses the signs of all roots and takes negatives of simple
roots to simple roots. Thus $`w^L`$ transports the Levi positive
system to a standard one and has exactly the asserted inversions.
The separating walls are all the walls, so $`Q_{w^L}=\bar P`$.
Apply Theorems 1.3, 7.3 and 7.6. $`\square`$

**Remark 7.8.** For a minimal parabolic every partial product is
admissible in Definition 7.5. In particular every reduced word
for the longest element gives a product of simple factors. For
a general Levi the factorization is intrinsic on
$`\mathcal P(L)`$. One may use blocks in the full Weyl group with
admissible endpoints, even when some partial products inside a
block do not transport the Levi to a standard one. A relative
wall may account for several sign changes in the full restricted
root system. Thus one must specify the intervening inductions
when writing a product of simple reflections for a nonminimal parabolic.

## 8. Nonvanishing of products in the algebraic category

The integral identity of Section 7 proves nonvanishing of a product
by comparison with the direct integral. We give an independent
criterion in terms of ordinary eigenforms. The Bruhat filtration
used to verify this criterion is the one specified in Section 5.
In particular its application to real groups has the scope and
the external inputs specified there.

Throughout this section fix a minimal parabolic inside $`\bar P`$.
Use $`\Phi^+`$, $`\Delta_0`$, $`\rho_0`$, $`\mathfrak u_0`$ and $`W`$ for its
positive restricted roots, simple roots, half sum with multiplicities,
complexified nilradical, and Weyl group. Thus the reference positive
system in this section is adapted to the **target**. Put
$`J=\Delta_0\cap\Phi_L`$ and choose $`x`$ in the positive face with
vanishing simple roots exactly $`J`$. Write

$$
 \xi=-\mathrm{Re}\nu,\qquad
 \chi=(\rho_{\bar P}+\nu)(x),\qquad
 b_0=-\mathrm{Re}\chi=\xi(x)-\rho_0(x).
 \tag{8.1}
$$

We use the unshifted convention for ordinary coinvariants and extend
$`E`$ trivially across the split component. Both $`\xi`$ and $`x`$ are
positive off $`J`$ and vanish on $`J`$ in the respective pairings.

**Definition 8.1.** For a module $`V`$ let

$$
 \mathcal D(V)=
 \lbrace f\in V^*: f(\mathfrak u_0 V)=0,\space f(xv)=\chi f(v)
                    \text{ for all }v\in V\rbrace.
$$

These forms have weight $`-\chi`$ under the contragredient action
of $`x`$. A morphism $`T:V\to V'`$ induces
$`T^*:\mathcal D(V')\to\mathcal D(V)`$ by composition.

**Lemma 8.2.** Suppose $`E/(\mathfrak u_0\cap\mathfrak l)E\ne0`$.
Then $`\mathcal D(I_{\bar P}(E,\nu))\ne0`$. Suppose a sequence of
morphisms ending at this induction has the property that each
transpose is injective on the indicated forms. Its composite and
each of its contiguous subproducts are nonzero.

**Proof.** Compose a nonzero form on the stated quotient with
evaluation in the opposite induction. Evaluation is onto, the
radical acts by zero there, and the action of $`x`$ is $`\chi`$.
Thus the resulting form is nonzero and satisfies both equations.
Pulling it back successively gives nonzero forms at all intermediate
modules. The transpose of each subproduct takes its terminal form
to its initial form, so the subproduct is nonzero. $`\square`$

**Lemma 8.3.** Suppose $`Q,Q'`$ are adjacent and
$`\mathcal H(P,Q)\subset\mathcal H(P,Q')`$. Use $`D`$ for the common
larger parabolic of Corollary 7.4, $`L'`$ for its Levi and $`R`$ for
$`\Phi_{L'}\cap\Phi^+`$. Write $`W'`$ for the Weyl group of $`L'`$.
For the inner parabolics set

$$
 X=I_{Q\cap L'}^{L'}(E,\nu),\qquad
 Y=I_{Q'\cap L'}^{L'}(E,\nu).
$$

The full parameter is assigned to the inner induction. Let
$`u:X\to Y`$ be any nonzero morphism and $`Z=Y/uX`$. Assume the
Bruhat weight description of Section 5 for $`Y`$, including its
initial evaluation term, and for $`I_D^G(Z,0)`$. Then

$$
 \mathcal D(I_D^G(Z,0))=0.
$$

**Proof.** The roots of $`L'`$ outside $`L`$ change signs at this
step. Their target signs are precisely those of $`\bar P`$.
Consequently $`Q'\cap L'`$ is standard for $`R`$, and the inducing
weight in the full dual convention is $`\xi`$ after removing the
half-density contribution.

For each $`w\in W`$ with $`w R\subset\Phi^+`$ put

$$
 x_w=w^{-1}x,\qquad
 \Delta(w)=-\rho_0(x)+\rho_{L',0}(x_w),
 \qquad b_w=b_0-\Delta(w),
$$

where $`\rho_{L',0}`$ is the half sum for $`R`$ with multiplicities.
Here $`x_w`$ belongs to the maximal split algebra of $`L'`$.
It need not belong to the split centre of $`L'`$.

First consider the full algebraic dual of $`Y`$ with
$`(\mathfrak u_0\cap\mathfrak l')`$-torsion as in Definition 5.2.
Apart from the initial evaluation term, the real parts of its
weights at $`x_w`$ have the form

$$
 b_w+(wv\xi)(x)-\xi(x)
  -\sum_{\alpha\in J}c_\alpha(wv\alpha)(x)
  -\sum_{\gamma\in R}d_\gamma(w\gamma)(x),
 \tag{8.2}
$$

with $`c_\alpha,d_\gamma\ge0`$. The representative $`v\in W'/W_L`$
is chosen so that $`v\Phi_L^+\subset R`$. The tempered criterion
accounts for the first sum. In the closed cell $`v=1`$, terms
beyond order zero have a transverse derivative, so there is a
$`\gamma\in R`$ with $`d_\gamma>0`$ and $`\gamma(x)>0`$.
This is the weight formula in Section 5, since
$`b_w=\xi(x)-\rho_{L',0}(x_w)`$.

Both sums are nonnegative. Also $`wv`$ is a minimal representative
modulo $`W_L`$ since $`wv\Phi_L^+\subset\Phi^+`$. If $`wv\ne1`$,
Lemma 5.1 gives a strict decrease in (8.2). If $`wv=1`$, then
$`v^{-1}=w`$ carries $`R`$ to positive roots, forcing $`v=1`$ since
$`v\in W'`$. Thus $`w=1`$ as well, and the transverse derivative
gives strict decrease. Hence all the indicated real parts are
strictly less than $`b_w`$.

We claim that every exponent of $`Z`$ in the torsion dual convention
has real part at $`x_w`$ strictly less than $`b_w`$. Here an exponent
of a single operator means an eigenvalue on that torsion dual.
Consider an eigenform of $`Z`$ with real part at least $`b_w`$
and pull it back to $`Y`$. Modulo the initial space of the filtration
its image is zero. Indeed, a generalized weight vector at each
successive stage is killed by a power of a linear factor with root
of real part $`<b_w`$. A finite sum is killed by the product, which
is invertible on the alleged eigenline. Descending the filtration
gives the assertion. The pulled back form therefore vanishes on
the kernel of the evaluation $`q_Y:Y\to E`$.

On the other hand it vanishes on $`uX`$. The space $`q_Y(uX)`$ is an
$`L`$-submodule in the algebraic pair sense, up to the normalized
twist. It is nonzero, since the compact translates of evaluation
separate and $`u\ne0`$. Irreducibility of $`E`$ gives $`q_Y(uX)=E`$.
Hence $`\ker q_Y+uX=Y`$, proving the claim. This proof uses the
filtration on $`Y`$ and does not prescribe any filtration of $`Z`$.

By the outer Bruhat formula the real parts of weights at $`x`$ on
the full torsion dual of $`I_D^G(Z,0)`$ are of the form

$$
 \mathrm{Re}\mu+\Delta(w)-r,\qquad r\ge0,
$$

where $`\mu`$ is an exponent of $`Z`$ at $`x_w`$ for the positive
system $`R`$. To see the shift, the inducing contribution from
normalization is $`-\rho_D`$, and the inverted roots contribute
the same correction as in Section 5. The Levi half sum is
already included in the unshifted exponent of $`Z`$. If $`D`$ is
not standard for $`\Phi^+`$, choose a Weyl element $`k`$ taking the
positive system of $`D`$ completed by $`R`$ to $`\Phi^+`$. The
usual outer representative $`w'`$ then gives $`w=w'k`$ with
$`wR\subset\Phi^+`$. The additional negative root terms evaluate
to $`-r`$. Joint generalized weights give eigenvalues at $`x_w`$
because a nonzero generalized eigenspace of one operator
contains a nonzero eigenvector.

The preceding claim makes every outer real part strictly less
than $`b_0`$. Thus there is no eigenvector of weight $`-\chi`$
in the full torsion dual. The space in the conclusion is
contained in that eigenspace. $`\square`$

**Theorem 8.4 (nonvanishing along increasing strings).** Assume
the hypotheses of Lemma 8.2 and the Bruhat weight descriptions
of Lemma 8.3 at each increasing adjacent step between $`P`$ and
$`\bar P`$. For each such step induce any nonzero inner morphism
$`u:X\to Y`$ as in Lemma 8.3. Every product along an increasing
string of adjacent steps is nonzero. In particular each product
from $`P`$ to $`\bar P`$ has irreducible image isomorphic to the
Langlands quotient if the comparison of Corollary 2.4 or
Proposition 6.5 holds for the endpoints.

**Proof.** Compact induction is exact, since the compact Levi is
linearly reductive. More explicitly the map on the compact
realizations of the quotient is surjective by choosing a compact
Levi equivariant linear section. A section with values in the
kernel lifts in the same way through $`X\to uX`$. Hence the cokernel
of the induced morphism is $`I_D^G(Z,0)`$. An ordinary eigenform
killed by the transpose descends to this cokernel with both
defining equations unchanged. Lemma 8.3 rules out a nonzero such
form. Thus every transpose is injective on the indicated spaces.
Complete an increasing string to one ending at $`\bar P`$ using
Lemma 7.1, and apply Lemma 8.2. The last assertion follows since
every nonzero morphism between the endpoints has the asserted
image under either comparison. $`\square`$

**Remark 8.5.** The nonvanishing assertion is logically separate
from proportionality of different products. The latter requires
control of the space of morphisms or of the families being
specialized. In particular no inference from nonvanishing of the
individual factors alone is used.

## 9. Regular functions on the compact quotient

We next give an algebraic construction of operators, up to scalar,
on a line through an arbitrary parameter. The finite generation
required for specialization will be stated separately. No
hypothesis of positivity or temperedness enters Sections 9–12.

**Definition 9.1.** Let $`K`$ be a complex affine algebraic group
acting rationally by automorphisms of a finite-dimensional reductive
complex Lie algebra $`\mathfrak g`$. Assume the Lie algebra of $`K`$
is embedded as $`\mathfrak k\subset\mathfrak g`$, the embedding is
equivariant, and the differential of the action is the Lie bracket.
Suppose

$$
 \mathfrak g=\mathfrak k+\mathfrak s,\qquad
 [\mathfrak s,\mathfrak s]\subset\mathfrak k.
$$

Write $`\kappa`$ for the Killing form of $`\mathfrak g`$. Fix $`a`$ with
$`\mathrm{ad}a`$ semisimple and $`\kappa(a,\mathfrak k)=0`$.
Define

$$
 \eta=\kappa(a,-),\qquad
 R_X(k)=\eta(\mathrm{Ad}(k)X),\qquad
 \mathcal R=\mathbb C[R_X:X\in\mathfrak g]\subset\mathcal O(K).
$$

A complex point of a complex algebra means a unital complex algebra
homomorphism to $`\mathbb C`$. Write $`H`$ for the stabilizer of $`\eta`$
in $`K`$, including all components. We shall prove

$$
 \mathcal R=\mathcal O(K)^H
 \tag{9.1}
$$

for the action of $`H`$ by left translations. The assertion that
$`\mathcal R`$ contains the invariant functions only requires the
stabilizer to be contained in $`H`$.

**Lemma 9.2 (descent over a field).** Let $`F`$ be a field of
characteristic zero, $`B`$ a reduced commutative $`F`$-algebra, and
$`x\in B`$. If $`x\otimes 1-1\otimes x`$ is nilpotent in
$`B\otimes_F B`$, then $`x\in F\cdot 1`$.

**Proof.** We may assume $`B\ne0`$. The tensor square of $`F[x]`$
injects into that of $`B`$, since the tensor product is over a field.
Let $`\Omega`$ be an algebraic closure of $`F`$. For any two maps
$`\alpha,\beta:F[x]\to\Omega`$ of $`F`$-algebras the induced map on
the tensor square sends the difference to $`\alpha(x)-\beta(x)`$.
It must vanish. If $`x`$ were transcendental we could take
$`\alpha(x)=0`$ and $`\beta(x)=1`$. Thus the kernel of
$`F[t]\to B`$ given by $`t\mapsto x`$ is generated by a monic polynomial
$`p`$ of positive degree. Every root of $`p`$ defines such a map,
so $`p=(t-c)^n`$ in $`\Omega[t]`$ for a single $`c`$. Its coefficient
of degree $`n-1`$ is $`-nc\in F`$, and therefore $`c\in F`$.
Reducedness now gives $`x=c`$. $`\square`$

**Lemma 9.3 (a denominator on each component).** Let
$`A\subset B`$ be finitely generated reduced complex algebras.
Suppose $`f\in B`$ satisfies

$$
 \alpha|_A=\beta|_A\quad\Longrightarrow\quad\alpha(f)=\beta(f)
$$

for all complex points $`\alpha,\beta`$ of $`B`$. For each minimal
prime $`\mathfrak p`$ of $`A`$ there exists $`d\in A\setminus\mathfrak p`$
such that $`df\in A`$.

**Proof.** Every complex point of $`B\otimes_A B`$ gives two complex
points as in the hypothesis. Thus $`f\otimes 1-1\otimes f`$ belongs
to every maximal ideal of this tensor product, hence is nilpotent
by the Nullstellensatz. The localization $`F=A_{\mathfrak p}`$ is
a field because it is reduced with only one prime ideal. The
localization of $`B`$ by $`A\setminus\mathfrak p`$ is again reduced.
Apply Lemma 9.2 to this algebra over $`F`$. The image of $`f`$ equals
$`c/s`$ for $`c\in A`$, $`s\notin\mathfrak p`$. Thus $`v(sf-c)=0`$
for some $`v\in A\setminus\mathfrak p`$. Take $`d=vs`$. $`\square`$

**Proposition 9.4 (removal of denominators).** Let $`\mathcal R`$
be any finitely generated subalgebra of $`\mathcal O(K)`$ stable by
right translations. Denote the resulting derivations by $`D_Z`$,
$`Z\in\mathfrak k`$. Suppose at every complex point
$`u:\mathcal R\to\mathbb C`$, with $`\mathfrak m=\ker u`$, that

$$
 h\in\mathfrak m,\quad u(D_Zh)=0\text{ for all }Z\in\mathfrak k
 \quad\Longrightarrow\quad h\in\mathfrak m^2 .
 \tag{9.2}
$$

Every regular function on $`K`$ constant on the fibres of
$`K\to\mathrm{Spec}\mathcal R`$ belongs to $`\mathcal R`$.

**Proof.** Right translation by $`k`$ will be denoted by $`r_k`$.
For a function $`f`$ as in the statement, each $`r_k f`$ is constant
on those fibres, since $`r_k\mathcal R=\mathcal R`$. Consider the
ideal

$$
 I=\lbrace d\in\mathcal R:d\thinspace r_k f\in\mathcal R\text{ for every }k\in K\rbrace.
$$

The right translates of $`f`$ span a finite-dimensional subspace.
Indeed the function $`(x,y)\mapsto f(xy)`$ is a finite sum of
products of regular functions in the separate variables by the
comultiplication in the coordinate ring. Choose finitely many
translates spanning this space. For each minimal prime of
$`\mathcal R`$ apply Lemma 9.3 to the chosen translates with
$`B=\mathcal O(K)`$. The product of their denominators lies in $`I`$
and avoids that prime.

The ideal $`I`$ is stable by right translations since
$`(r_l d)r_k f=r_l(d\thinspace r_{l^{-1}k}f)`$. It is stable under all
$`D_Z`$. Indeed a linear form vanishing on $`I`$ annihilates every
translate of any $`d\in I`$, hence also its derivative. Linear
forms on the quotient separate points.

Suppose $`I`$ is proper. Choose a maximal ideal $`\mathfrak m`$
containing $`I`$, its corresponding point $`u`$, and a minimal prime
$`\mathfrak p\subset\mathfrak m`$. Choose a basis $`Z_i`$ of $`\mathfrak k`$,
and write $`D_i=D_{Z_i}`$. The linear map

$$
 \mathfrak m\longrightarrow\mathbb C^{\dim\mathfrak k},
 \qquad h\longmapsto (u(D_i h))_i
$$

has kernel $`\mathfrak m^2`$ by Leibniz's rule and (9.2).
Take a right inverse on the image and extend it linearly to the
whole target. Write $`b_i\in\mathfrak m`$ for the images of the
coordinate vectors. Then $`T=\sum_i b_iD_i`$ satisfies
$`Th-h\in\mathfrak m^2`$ for $`h\in\mathfrak m`$. In fact replacing
$`u(D_i h)`$ by $`D_i h`$ in the linear combination changes it
by an element of $`\mathfrak m^2`$.

By the product rule $`T`$ acts on
$`\mathfrak m^n/\mathfrak m^{n+1}`$ by multiplication by $`n`$
for $`n\ge1`$. Since $`T(I)\subset\mathfrak m I`$, the inclusion
$`I\subset\mathfrak m^n`$ implies $`I\subset\mathfrak m^{n+1}`$.
Consequently $`I`$ is contained in every positive power of
$`\mathfrak m`$. By Krull's intersection theorem, for each $`d\in I`$
there is $`r\in\mathfrak m`$ with $`(1-r)d=0`$. Equivalently, one may
localize at $`\mathfrak m`$ and apply the local form of that theorem.
Since $`1-r\notin\mathfrak p`$, it follows that $`d\in\mathfrak p`$.
This contradicts the first paragraph. Thus $`1\in I`$ and
$`f\in\mathcal R`$. $`\square`$

**Lemma 9.5 (variation of a separable relation).** Let $`B`$ be
a finite-dimensional associative complex algebra with identity,
$`\mathcal R`$ a commutative complex algebra, $`u`$ a complex point
with kernel $`\mathfrak m`$, and $`T\in B\otimes\mathcal R`$.
Put $`b=(1\otimes u)T`$. Suppose $`p(T)=0`$ for a separable polynomial
$`p\in\mathbb C[t]`$. If a linear form $`\ell`$ on $`B`$ satisfies
$`\ell(xb)=\ell(bx)`$ for all $`x\in B`$, then

$$
 (\ell\otimes 1)(T-b)\in\mathfrak m^2.
$$

Here $`b`$ in the tensor product denotes $`b\otimes1`$.

**Proof.** Set $`W=T-b\in B\otimes\mathfrak m`$. Modulo
$`B\otimes\mathfrak m^2`$ the difference $`(b+W)^n-b^n`$ is the sum
of $`b^i W b^{n-1-i}`$ for $`0\le i<n`$. Thus for any linear form
$`L`$ satisfying the same cyclic identity as $`\ell`$,

$$
 (L\otimes1)(p(T)-p(b))
 \equiv (L\otimes1)(p'(b)W)\pmod{\mathfrak m^2}.
$$

As $`p(b)=0`$, separability gives a polynomial $`q`$ such that
$`q(b)p'(b)=1`$. Take $`L(x)=\ell(q(b)x)`$, which satisfies the
cyclic identity because $`q(b)`$ commutes with $`b`$. This proves
the conclusion. $`\square`$

**Theorem 9.6.** Equality (9.1) holds under the assumptions of
Definition 9.1.

**Proof.** The coordinates for a basis of $`\mathfrak g`$ generate
$`\mathcal R`$, and they are regular. Right translation sends $`R_X`$
to $`R_{\mathrm{Ad}(k)X}`$, hence $`D_ZR_X=R_{[Z,X]}`$.
Fix an arbitrary complex point $`u`$ of $`\mathcal R`$ and let
$`\mathfrak m=\ker u`$. Put $`F_X=R_X-u(R_X)`$. Each element of
$`\mathfrak m`$ is congruent to a single $`F_X`$ modulo $`\mathfrak m^2`$.
Indeed the classes of centered coordinates span by the product
rule modulo $`\mathfrak m^2`$, and $`X\mapsto F_X`$ is linear.

The functional $`X\mapsto u(R_X)`$ vanishes on the radical of the
Killing form by invariance. Thus there exists $`b\in\mathfrak g`$
with $`u(R_X)=\kappa(b,X)`$ for every $`X`$. Define

$$
 T(k)=\mathrm{ad}(\mathrm{Ad}(k^{-1})a).
$$

All coordinates of $`T`$ lie in $`\mathcal R`$. Indeed any linear form
on $`\mathrm{End}\mathfrak g`$, restricted to
$`\mathrm{ad}\mathfrak g`$, is of the form
$`\mathrm{ad}Y\mapsto\kappa(Y,X)`$ for some $`X`$, since the
radical of $`\kappa`$ is the centre of $`\mathfrak g`$. Its value on
$`T(k)`$ is $`R_X(k)`$. Thus $`T`$ is an element of
$`\mathrm{End}(\mathfrak g)\otimes\mathcal R`$ with value
$`\mathrm{ad}b`$ at $`u`$. Every $`T(k)`$ is conjugate to
$`\mathrm{ad}a`$, so $`T`$ satisfies the separable minimal
polynomial of $`\mathrm{ad}a`$. The identity holds in
$`\mathcal R`$ because this is an algebra of functions.

Suppose now $`u(D_ZR_X)=0`$ for every $`Z\in\mathfrak k`$. As $`R_Y=0`$
for $`Y\in\mathfrak k`$, one may replace $`X`$ by its $`\mathfrak s`$
component. For $`Y\in\mathfrak k`$ the hypothesis gives
$`u(R_{[Y,X]})=0`$, and for $`Y\in\mathfrak s`$ this follows from
$`[\mathfrak s,\mathfrak s]\subset\mathfrak k`$. Hence

$$
 \kappa(b,[Y,X])=0\qquad(Y\in\mathfrak g).
$$

It follows that $`[b,X]`$ is central. In particular $`\mathrm{ad}X`$
commutes with $`\mathrm{ad}b`$. Take
$`\ell(C)=\mathrm{tr}((\mathrm{ad}X)C)`$ in Lemma 9.5.
The conclusion is $`F_X\in\mathfrak m^2`$. Since $`uD_Z`$ kills
constants and $`\mathfrak m^2`$, the reduction to centered coordinates
proves (9.2).

Finally, if $`R_X(k)=R_X(l)`$ for every $`X`$, replacing $`X`$ by
$`\mathrm{Ad}(l^{-1})X`$ gives $`kl^{-1}\in H`$. Thus left
$`H`$-invariant regular functions are constant on the required
fibres. Proposition 9.4 gives one inclusion in (9.1). The
reverse follows from the definition of $`H`$. $`\square`$

**Remark 9.7.** For the usual Cartan decomposition one takes
$`\mathfrak s`$ to be the complexified $`-1`$ eigenspace of the Cartan
involution and $`a`$ a real split grading in the derived algebra.
Then the stabilizers of $`a`$ and $`\eta`$ coincide, because the
Killing form is nondegenerate on the derived algebra. The full
stabilizer condition includes the component group. For example, suppose the compact real stabilizer
is $`K_0\cap L`$ and $`K`$ has the polar decomposition
$`K=K_0\exp(i\mathfrak k_0)`$. If $`k_0\exp(iY)`$ fixes $`a`$, complex
conjugation gives the same assertion for $`k_0\exp(-iY)`$. Hence
$`\exp(2iY)`$ fixes $`a`$. For a $`K_0`$-invariant positive inner
product, $`i\mathrm{ad}Y`$ is self-adjoint. The spectral
theorem now gives $`[Y,a]=0`$ and $`k_0a=a`$ in the adjoint action.
This identifies the full stabilizer with the complexification of
$`K_0\cap L`$ under these real group hypotheses.

## 10. Generic irreducibility on a line

We retain the algebraic hypotheses of Section 9 and assume $`K,H`$
linearly reductive. Let $`\mathfrak l`$ be the common Levi of a pair
of opposite parabolics. Choose $`a`$ in its centre fixed by $`H`$ so
that the two nilradicals are respectively sums of the positive
and negative real eigenspaces of $`\mathrm{ad}a`$, with
$`\mathfrak g`$ spanned by the two parabolics. Then
$`\mathrm{ad}a`$ is semisimple and
$`\mathfrak z_{\mathfrak g}(a)=\mathfrak l`$, by the direct sum
decomposition into eigenspaces. Suppose $`H`$ is the stabilizer
in Definition 9.1.

**Definition 10.1.** Consider the affine family

$$
 \nu_z=\nu_0+z\eta|_{\mathfrak l},\qquad z\in\mathbb C.
 \tag{10.1}
$$

Here $`\nu_0`$ is an $`H`$-invariant character of $`\mathfrak l`$ zero
on $`\mathrm{Lie}H`$. The slope is a character by invariance
of the Killing form and centrality of $`a`$ in $`\mathfrak l`$.
Let $`Q`$ be any of the parabolics with the given Levi and compact
intersection $`H`$. Assume $`\mathfrak g=\mathfrak q+\mathfrak k`$
and $`\mathfrak q\cap\mathfrak k=\mathrm{Lie}H`$. Suppose the
radical of $`\mathfrak q`$ is positively graded by some central
element $`c\in\mathfrak l`$. Then $`\eta`$ is zero on this radical,
since $`\kappa(a,[c,X])=\kappa([a,c],X)=0`$. In particular the
same direction works for all these parabolics.

Write $`V`$ for the space of regular maps $`v:K\to E`$ satisfying
$`v(hk)=\tau(h)v(k)`$, where $`(d,\tau)`$ is the representation of
$`(\mathfrak l,H)`$ on the inducing module $`E`$. Regularity for a
map to an arbitrary vector space means a finite sum of regular
scalar functions times constant vectors. Let $`\rho`$ be the
right action of $`K`$ and $`q:V\to E`$ evaluation at one. Write
$`\sigma_z`$ for the infinitesimal action of $`I_Q(E,\nu_z)`$ on $`V`$.
The compact description in Section 1 gives

$$
 q\sigma_z(Y)=
 \big(d(rY)+\nu_z(rY)+\rho_Q(Y)\big)q\qquad(Y\in\mathfrak q).
$$

Scalar terms in operator expressions multiply the identity.

**Lemma 10.2.** For $`X\in\mathfrak g`$ put
$`D_X=\sigma_0(X)`$, $`M_X=\sigma_1(X)-\sigma_0(X)`$,
$`L_X=M_X-\eta(X)`$ and $`F_X=R_X-\eta(X)`$. Then

$$
 \sigma_z(X)=D_X+z M_X,\quad
 (M_Xv)(k)=R_X(k)v(k),\quad L_Xv=F_Xv .
 \tag{10.2}
$$

Moreover, if $`X=Y+Z`$, $`Y\in\mathfrak q`$, $`Z\in\mathfrak k`$, then

$$
 qD_X L_U=\eta([Z,U])q\qquad(U\in\mathfrak g).
 \tag{10.3}
$$

**Proof.** The difference of the actions at $`z`$ and $`0`$ on the
compact Lie algebra is zero. Evaluation on $`\mathfrak q`$ gives
$`z\eta(Y)q`$. Conjugating by $`\rho(k)`$ and then evaluating gives
$`zR_X(k)v(k)`$ for arbitrary $`X`$, proving (10.2). Now $`qL_U=0`$,
so the $`\mathfrak q`$ part of (10.3) is zero. Subtracting the
two Lie bracket identities at $`1`$ and $`0`$ gives
$`[D_Z,M_U]=M_{[Z,U]}`$ since $`M_Z=0`$. Evaluation proves (10.3).
$`\square`$

**Lemma 10.3.** If $`W\subset V`$ is a $`K`$-submodule stable under
multiplication by $`\mathcal O(K)^H`$ and $`qW=E`$, then $`W=V`$.

**Proof.** Choose an $`H`$-equivariant linear section $`s:E\to W`$
of evaluation using complete reducibility. For $`v\in V`$ define

$$
 G_v(k)=\rho(k^{-1})s(q\rho(k)v).
$$

This is a regular $`W`$-valued function. Indeed the $`K`$-translates
of $`v`$ span a finite-dimensional space. The image of this space
under $`sq`$ is contained in a finite-dimensional $`K`$-submodule,
on which the matrix coefficients of $`\rho(k^{-1})`$ are regular.
The section property and equivariance give
$`G_v(hk)=G_v(k)`$ and $`q\rho(k)G_v(k)=v(k)`$. Expand $`G_v`$ in
a basis of its finite-dimensional span, say $`G_v=\sum_j f_j w_j`$.
Then $`f_j\in\mathcal O(K)^H`$ and $`v=\sum_j f_j w_j`$ as sections.
The claim follows. $`\square`$

**Definition 10.4.** Call a vector function of $`t\in\mathbb C`$
weakly polynomial if every linear form on its values gives a
polynomial in $`t`$. Let $`\mathcal B`$ be the algebra of families
$`A(t)`$ of endomorphisms of $`V`$ preserving such functions and
satisfying the following condition. For $`t\ne0`$, every
$`(\mathfrak g,K)`$-submodule at parameter $`1/t`$ is stable under
$`A(t)`$. Write $`\mathcal B(0)`$ for its algebra of values at zero.
A lift of a scalar function $`f`$ is an element of $`\mathcal B`$
of the form

$$
 m_f+tB(t)
$$

where $`m_f`$ is multiplication by $`f`$ and $`B(t)`$ preserves weakly
polynomial functions. The family $`B(t)`$ need not preserve the
submodules in the definition of $`\mathcal B`$.

**Proposition 10.5.** If $`E`$ is irreducible, the algebra
$`\mathcal B(0)`$ acts irreducibly on $`V`$.

**Proof.** The constant operators $`\rho(k)`$ belong to $`\mathcal B`$.
So do

$$
 L_X+tD_X=t\sigma_{1/t}(X)-\eta(X)\quad(t\ne0),
$$

where the left hand side defines the value also at $`0`$.
They lift $`F_X`$. Sums and products of lifts are lifts of the
corresponding scalar sums and products. By Theorem 9.6 every
left $`H`$-invariant regular scalar function has a lift.

Let $`\mathfrak m`$ be the ideal of $`\mathcal R`$ vanishing at $`1`$.
The $`F_X`$ generate $`\mathfrak m`$, because they generate
$`\mathcal R`$ as an algebra and vanish at $`1`$. If $`f\in\mathfrak m^2`$,
one can choose a lift with $`q B(0)`$ a scalar multiple of $`q`$.
Indeed write $`f`$ as a sum of $`F_X F_U h`$, with $`h\in\mathcal R`$.
Multiply the displayed lifts in that order followed by any lift
of $`h`$. In the coefficient of $`t`$, terms beginning with $`L_X`$ are
killed by $`q`$. The remaining term is
$`qD_X L_U m_h=\eta([Z,U])h(1)q`$ by (10.3).

For $`Y\in\mathfrak l`$ we have $`[a,Y]=0`$, so
$`F_Y\in\mathfrak m^2`$ by Lemma 9.5 applied at the identity with
the trace form in Theorem 9.6. Subtract the lift just obtained
from $`L_Y+tD_Y`$. Both constant terms are $`m_{F_Y}`$. Dividing
the difference by $`t`$ gives $`D_Y-B(t)`$, an element of $`\mathcal B`$
since stability is tested only at nonzero $`t`$. Its value at zero
induces $`d(Y)`$ plus a scalar on evaluation.

Consequently, for any nonzero $`\mathcal B(0)`$-stable subspace $`W`$,
the space $`qW`$ is stable under $`\mathfrak l`$ and $`H`$. It is
nonzero because $`W`$ is $`K`$-stable and the translates of $`q`$
separate $`V`$. Irreducibility of $`E`$ gives $`qW=E`$. Lemma 10.3
now proves $`W=V`$. The space $`V`$ is nonzero since evaluation is
surjective for the closed compact Levi inclusion. $`\square`$

**Lemma 10.6 (passage from the limiting action).** Suppose a
complex vector space $`V`$ has a countable spanning set and an
admissible rational action $`\rho`$ of a linearly reductive group
$`K`$. Let $`\mathcal B`$ be an algebra of families of endomorphisms
whose scalar matrix coefficients are polynomials. Assume
$`\mathcal B(0)`$ acts irreducibly and contains $`\rho(K)`$. Outside
a countable subset of $`\mathbb C`$, the only $`K`$-submodules
stable by $`\mathcal B(t)`$ are $`0`$ and $`V`$.

**Proof.** Write $`v_i`$ for the spanning vectors. For each pair
$`i,j`$ choose a finite sum $`U_{ij}`$ of full isotypic spaces
containing $`v_i`$ and $`v_j`$. Admissibility makes $`U_{ij}`$ finite
dimensional. Write $`p_{ij}`$ for projection onto this sum along
the remaining isotypic spaces. This projection commutes with all
$`K`$-endomorphisms. In particular it preserves every $`K`$-submodule,
since such a submodule admits a $`K`$-equivariant retraction.

The commutant of $`\mathcal B(0)`$ is $`\mathbb C`$. Indeed every
element of the commutant preserves a fixed nonzero finite-dimensional
isotypic space, and its eigenspace for any eigenvalue there is
a nonzero invariant subspace of $`V`$. The Jacobson density theorem
applied to a basis of $`U_{ij}`$ therefore gives

$$
 p_{ij}\mathcal B(0)|_{U_{ij}}=\mathrm{End}_{\mathbb C}(U_{ij}).
$$

Choose finitely many families giving a basis on the right at zero.
The determinant of their compressed coordinates is a polynomial
nonzero at zero. Away from its finite set of roots the corresponding
equality holds at $`t`$. A countable union of these exceptional sets
suffices for all $`i,j`$.

Fix such a $`t`$ and a nonzero stable $`K`$-submodule $`W`$. Let $`r`$
be a $`K`$-equivariant projection onto $`W`$. Take $`i`$ with $`r v_i\ne0`$.
For every $`j`$ the vector $`r v_i`$ belongs to $`W\cap U_{ij}`$, since
$`p_{ij}`$ commutes with $`r`$. This intersection is invariant under all
compressed endomorphisms, hence equals $`U_{ij}`$. It contains every
$`v_j`$, which proves $`W=V`$. $`\square`$

**Theorem 10.7 (generic simplicity).** Let $`E`$ be irreducible and
admissible for $`(\mathfrak l,H)`$. Under the hypotheses of
Definition 10.1 one has

$$
 \lbrace z\in\mathbb C:I_Q(E,\nu_z)\space\text{is reducible}\rbrace
 \quad\text{is countable}.
$$

**Proof.** An irreducible Levi module $`E`$ is generated over
$`U(\mathfrak l)`$ by the finite-dimensional $`H`$-span of any
nonzero vector. Hence $`E`$ is countably spanned, using words
in a finite basis of $`\mathfrak l`$. The coordinate ring of
$`K`$ is a finitely generated complex algebra and is likewise
countably spanned. By compact evaluation, $`V`$ embeds in
$`\mathcal O(K)\otimes E`$, since the translates of each vector
span a finite-dimensional space. Thus $`V`$ is countably
spanned. It is admissible. Indeed,
evaluation embeds each space of $`K`$-morphisms from a finite
dimensional irreducible representation into the corresponding
space of $`H`$-morphisms into $`E`$. The latter is finite dimensional
by complete reducibility and admissibility. Apply Lemma 10.6 to
the algebra of Definition 10.4, using Proposition 10.5. Each scalar
coefficient is polynomial by applying the definition to a constant
vector function. At every $`t\ne0`$, a pair submodule at parameter
$`1/t`$ is stable under $`\mathcal B(t)`$. Taking reciprocals off zero
and adding zero to the exceptional set proves the claim. $`\square`$

**Remark 10.8.** The same assertion holds simultaneously for all
parabolics in any finite collection as above, by taking the union
of the exceptional sets. For comparison with the classical generic
irreducibility theorem see [Renard, Theorem 1.1](https://hrcak.srce.hr/en/file/470069).
Here the direction and the one-dimensional parameter space have
been specified, and the argument used no reducibility criterion.

## 11. Formal intertwiners at infinity

Let $`P`$ and $`\bar P`$ be opposite as in Section 10.
Write $`\mathfrak u=\bar{\mathfrak n}`$ and give both inductions
the common compact realization $`V`$. Use $`\sigma_z`$ for the
source action, $`\delta_z`$ for the target and $`q`$ for evaluation
on either side. For this section the following weaker hypothesis
on the slope suffices.

**Definition 11.1.** A regular direction for the pair is a form
$`\eta\in\mathfrak g^*`$ zero on $`\mathfrak k`$ whose restrictions to
both parabolics are the pullbacks of the slope of the character
line, and such that

$$
 \lbrace Y:\eta([Y,\mathfrak g])=0\rbrace\subset\mathfrak l.
$$

In (10.1) the slope is regular. Indeed its restrictions are as
asserted by the grading. The stabilizer equation puts $`[a,Y]`$
in the centre since $`\mathfrak g`$ is reductive. Thus
$`(\mathrm{ad}a)^2Y=0`$ and semisimplicity gives $`Y\in\mathfrak l`$.

**Lemma 11.2.** Decompose $`Y\in\mathfrak u`$ as $`Y=Y_P+Y_K`$
with $`Y_P\in\mathfrak p`$, $`Y_K\in\mathfrak k`$. Then

$$
 B(Y,X)=\eta([Y_K,X])\qquad(X\in\mathfrak u)
$$

defines a nondegenerate bilinear form independent of the decomposition.

**Proof.** The form $`\eta`$ kills brackets within each parabolic,
since it is a pullback of a character. Two choices of $`Y_K`$ differ
by an element of $`\mathfrak p\cap\mathfrak k\subset\mathfrak l`$.
This proves independence and hence bilinearity by taking a linear
splitting. If $`B(Y,-)=0`$, then $`\eta([Y_P,\mathfrak u])=0`$, since
$`Y\in\mathfrak u`$. Also $`\eta([Y_P,\mathfrak p])=0`$. The sum
$`\mathfrak g=\mathfrak p+\mathfrak u`$ and regularity give
$`Y_P\in\mathfrak l`$. Now $`Y_K\in\bar{\mathfrak p}\cap\mathfrak k \subset\mathfrak l`$. Thus $`Y=0`$ by
$`\mathfrak u\cap\mathfrak l=0`$. Finite dimensionality proves
nondegeneracy. $`\square`$

**Definition 11.3.** On $`U=\mathrm{Hom}_{\mathbb C}(V,E)`$
use the operators

$$
 S_X v=vD_X,\qquad T_Xv=vM_X\qquad(X\in\mathfrak u),
$$

with $`D,M`$ for the source as in (10.2). Let $`J_0=0`$ and let
$`J_{m+1}`$ be spanned by $`q`$ and the vectors $`S_Xv`$ with $`v\in J_m`$.
These increasing spaces are the jets of order at most $`m`$ at
the identity generated by $`\mathfrak u`$. The proof below uses
only this description of the spaces.

**Lemma 11.4.** The operators $`S`$ and $`S+T`$ are Lie algebra
antirepresentations, meaning $`[S_X,S_Y]=-S_{[X,Y]}`$ and the
same equation holds for $`S+T`$. The $`T_X`$ commute, and

$$
 T_XJ_{m+1}\subset J_m,\qquad
 ([T_X,S_Y]-B(Y,X))J_{m+1}\subset J_m .
 \tag{11.1}
$$

**Proof.** The antirepresentation identities follow by
precomposition, and commutativity follows from (10.2). Let
$`\mathcal M`$ be the span of the $`M_X`$ for $`X\in\mathfrak g`$
and of their iterated commutators with the $`D_Y`$ for
$`Y\in\mathfrak g`$. Then $`qA`$ is a scalar multiple of $`q`$ for
every $`A\in\mathcal M`$. To see this, filter by the number of
commutators. The initial span is stable under commutators with
$`D_Z`$ for $`Z\in\mathfrak k`$, by $`[D_Z,M_X]=M_{[Z,X]}`$.
Each subsequent space has the same stability by Jacobi and
$`[D_Z,D_Y]=D_{[Z,Y]}`$. In taking the next commutator, it
therefore suffices to consider $`Y\in\mathfrak p`$. If $`qA=cq`$,
evaluation of $`[D_Y,A]`$ is zero since $`qD_Y`$ is the given
parabolic action followed by evaluation in the sense of
Section 10. The assertion follows by induction.

For $`A\in\mathcal M`$ with $`qA=cq`$, right composition by
$`A-c`$ sends $`J_{m+1}`$ into $`J_m`$. Indeed this holds on $`q`$.
Commuting $`A-c`$ past one $`D_Y`$ reduces the assertion to the
previous order and a commutator in $`\mathcal M`$ acting without
increasing order. Formally, induction first gives the assertion
at order $`m-1`$ for all $`A`$, hence also preservation of $`J_m`$
by $`\mathcal M`$, which suffices for this step. Now $`qM_X=0`$
on $`\mathfrak u`$, while $`[T_X,S_Y]`$ is precomposition by
$`[D_Y,M_X]`$ with scalar $`B(Y,X)`$ by (10.3). This proves
(11.1). $`\square`$

**Proposition 11.5 (simultaneous primitives).** Suppose the
relations of Lemma 11.4 hold for linear operators on a vector
space $`U`$ with initial vector $`q`$ and the indicated filtration.
If $`v:\mathfrak u\to J_m`$ is linear and
$`T_Xv(Y)=T_Yv(X)`$ for all $`X,Y`$, there is a canonically specified
$`P_m(v)\in J_{m+1}`$ with $`T_XP_m(v)=v(X)`$.

**Proof.** Choose bases $`e_i,z_i`$ with $`B(z_i,e_j)=\delta_{ij}`$.
Put

$$
 C(v)=\sum_i S_{z_i}v(e_i),\qquad Nw=\sum_i S_{z_i}T_{e_i}w .
$$

Both contractions are independent of the chosen dual bases,
because $`\sum_i z_i\otimes e_i`$ is the tensor of the inverse
pairing. On $`J_{m+1}/J_m`$, $`N`$ acts by $`m`$. For $`m=0`$ this
follows from $`T_X q=0`$. In the induction step commute $`T_{e_i}`$
through $`S_Y`$ on $`w\in J_{m+1}`$. The scalar terms give
$`\sum_i B(Y,e_i)S_{z_i}w=S_Yw`$. Commuting $`S_{z_i}`$ through
$`S_Y`$ on $`T_{e_i}w\in J_m`$ changes the result by an element of
$`J_{m+1}`$. Thus $`N S_Y w\equiv S_Y(N+1)w\bmod J_{m+1}`$,
as required. The generator $`q`$ already lies in $`J_{m+1}`$.

Suppose now $`v`$ has values in $`J_{m+1}`$. Using (11.1) and the
symmetry condition on $`v`$ gives

$$
 T_X C(v)\equiv v(X)+N v(X)\equiv(m+1)v(X)\pmod{J_m}.
$$

As the $`T_X`$ commute, the function
$`w(X)=(m+1)v(X)-T_X C(v)`$ also satisfies the symmetry condition.
Define $`P_0=0`$ and

$$
 P_{m+1}(v)=\frac{C(v)+P_m(w)}{m+1}.
$$

This vector is in $`J_{m+2}`$ and applying $`T_X`$ gives $`v(X)`$.
The formula is natural under maps intertwining $`S,T`$ and
carrying the initial vector to the initial vector. It is
equivariant also under a change of variable in $`\mathfrak u`$
preserving $`B`$, by the independence of the contraction.
$`\square`$

**Corollary 11.6.** Put $`q_0=q`$ and

$$
 q_{n+1}=P_{2n+2}(X\mapsto-S_Xq_n).
$$

Then $`q_n\in J_{2n+1}`$ and

$$
 T_Xq_{n+1}=-S_Xq_n\qquad(X\in\mathfrak u).
 \tag{11.2}
$$

All $`q_n`$ are $`H`$-equivariant.

**Proof.** Put $`q_{-1}=0`$. Subtract the two antirepresentation
identities and use $`[T_X,T_Y]=0`$ to obtain

$$
 T_XS_Y-T_YS_X=S_YT_X-S_XT_Y-T_{[X,Y]}.
$$

Applied to $`q_n`$, the right side is zero by (11.2) at the previous
index and the bracket equation for $`S`$. At $`n=0`$ use $`T_Xq=0`$.
Proposition 11.5 applies inductively. Conjugation by $`h\in H`$
on $`U`$ is $`v\mapsto\tau(h)v\rho(h^{-1})`$. It fixes $`q`$ and
transforms $`S,T`$ by $`\mathrm{Ad}(h)`$ on $`\mathfrak u`$.
This action preserves $`B`$ because $`H`$ preserves the parabolic,
the compact algebra and $`\eta`$. The latter invariance follows
also from invariance of the slope on the Levi and
$`\mathfrak g=\mathfrak p+\mathfrak k`$. Apply the equivariance
in Proposition 11.5. $`\square`$

**Lemma 11.7 (change of the half trace).** Assume $`\mathfrak g`$
and $`\mathfrak l`$ are reductive. For $`Y\in\mathfrak l`$ put

$$
 y=\mathrm{ad}(Y)|_{\mathfrak u},\qquad
 C_j=d(Y)+\nu_j(Y)+\rho_P(Y),\qquad
 R^j v=v\sigma_j(Y)-C_j v\quad(j=0,1).
$$

Then

$$
 R^0 q_n+(R^1-R^0)q_{n+1}=\mathrm{tr}(y)q_n.
 \tag{11.3}
$$

**Proof.** Put $`S^j=S+jT`$, so $`R^j q=0`$ and
$`R^j S^j_X=S^j_X R^j-S^j_{yX}`$ by the Lie bracket. Use

$$
 \widetilde U=U\oplus\mathrm{Hom}_{\mathbb C}(\mathfrak u^*,U),
 \qquad \widetilde q=(q,0)
$$

and the following operators, with $`\lambda\in\mathfrak u^*`$.

$$
 \begin{split}
 \Sigma^j_X(v,b)&=\big(S^j_X v,\thinspace
  \lambda\mapsto S^j_X b(\lambda)+\lambda(yX)v
                       -b(\lambda\circ\mathrm{ad}X)\big),\\
 \mathcal T_X&=\Sigma^1_X-\Sigma^0_X.
 \end{split}
$$

We verify the hypotheses of Proposition 11.5. On identifying
the second summand with $`U\otimes\mathfrak u`$, the additional
terms in $`\Sigma^j_X`$ act in the factor
$`\mathbb C\oplus\mathfrak u`$ by
$`(c,Z)\mapsto(0,c\thinspace yX-[X,Z])`$. Their commutator for $`X,X'`$
is the negative of the additional operator for $`[X,X']`$ by
Jacobi and $`y[X,X']=[yX,X']+[X,yX']`$. They commute with
operators acting on $`U`$ alone. Thus $`\Sigma^j`$ are
antirepresentations, and $`\mathcal T_X`$ acts by $`T_X`$ on the
$`U`$ factor. The precomposition operators of $`\mathcal M`$ from
Lemma 11.4, acting on this same factor, are closed under
commutators with $`\Sigma^0_X`$ and have the same scalars on
$`\widetilde q`$ as on $`q`$. The filtration argument of that lemma
gives (11.1) with the same $`B`$ for the new operators.

Write $`\widetilde q_n=(q_n,b_n)`$ for the resulting coefficients.
The first component has the indicated value by naturality.
For a basis $`e_i`$ of $`\mathfrak u`$ with linear dual basis $`e^i`$ put

$$
 m_j(v,b)=R^j v+\sum_i S^j_{e_i} b(e^i).
$$

Then $`m_j\Sigma^j_X=S^j_X m_j`$. Indeed the contribution
$`-S^j_{yX}v`$ cancels $`\sum_i e^i(yX)S^j_{e_i}v`$. The other
commutator terms cancel by

$$
 \sum_i S^j_{[X,e_i]} b(e^i)
      =\sum_i S^j_{e_i} b(e^i\circ\mathrm{ad}X),
$$

which follows by expanding $`[X,e_i]`$ in the basis. Since
$`m_j\widetilde q=0`$, both $`m_j`$ vanish on all $`\widetilde q_n`$.
For $`j=1`$ use that a word of length at most $`m`$ in $`\Sigma^0`$
applied to $`\widetilde q`$ lies in the corresponding filtered span
for $`\Sigma^1`$. This follows by induction on $`m`$ using
$`\Sigma^0=\Sigma^1-\mathcal T`$ and the lowering property of
$`\mathcal T`$ on the original filtration.

Now apply $`m_1-m_0`$ to $`\widetilde q_{n+1}`$, substituting
$`\mathcal T_X\widetilde q_{n+1}=-\Sigma^0_X\widetilde q_n`$.
The result is

$$
 0=(R^1-R^0)q_{n+1}-\sum_i S_{e_i}b_n(e^i)
   -\mathrm{tr}(y)q_n
   +b_n\left(\sum_i e^i\circ\mathrm{ad}e_i\right).
$$

The last covector evaluates on $`Z\in\mathfrak u`$ as
$`-\mathrm{tr}(\mathrm{ad}Z|_{\mathfrak u})=0`$,
since $`\mathfrak u`$ is nilpotent. The remaining sum is
$`-R^0q_n`$ by $`m_0\widetilde q_n=0`$. This gives (11.3). $`\square`$

**Theorem 11.8 (formal opposite operator).** For any nonzero
inducing pair module as above and any regular direction of
Definition 11.1, there exists a series

$$
 F(t)=\sum_{n\ge0} F_n t^n,\qquad
 F_n\in\mathrm{End}_K(V),\qquad F_0=1
$$

such that

$$
 F(t)\thinspace t\sigma_{1/t}(X)=t\delta_{1/t}(X)\thinspace F(t)
 \qquad(X\in\mathfrak g)
 \tag{11.4}
$$

as a formal identity.

**Proof.** Let $`Q(t)=\sum_n q_n t^n`$. We claim that $`Q(t)`$
satisfies at evaluation the intertwining equation for
$`\bar{\mathfrak p}`$. On $`\mathfrak u`$ this is (11.2) together
with $`T_Xq_0=0`$. On $`\mathfrak l`$ the constant term is the
identity $`q_0 M_Y=\eta(Y)q_0`$. At degree $`n+1`$ it is (11.3),
since

$$
 \rho_P(Y)+\mathrm{tr}(y)=\rho_{\bar P}(Y).
$$

In fact the traces on $`\mathfrak g`$ and $`\mathfrak l`$ are zero by
reductivity, so the traces on $`\mathfrak n`$ and $`\mathfrak u`$ are
opposites. This proves the claim with precisely the normalized
twist of the opposite parabolic.

Define $`(F_n v)(k)=q_n(\rho(k)v)`$. This is a regular function
since $`v`$ lies in a finite-dimensional rational $`K`$-submodule.
By Corollary 11.6 it is left $`H`$-equivariant. Thus $`F_n`$ maps to
the actual compact space, commutes with right translation and has
evaluation $`q_n`$. In particular $`F_0=1`$. Equation (11.4) holds
after evaluation for $`\bar{\mathfrak p}`$ by the claim, and for
$`\mathfrak k`$ by compact equivariance. The sum of these algebras
is $`\mathfrak g`$. Conjugating the equation by $`\rho(k)`$ and
using separation by translates of evaluation proves (11.4).
$`\square`$

The parameter $`t`$ is formal. Neither the definition of $`F(t)`$
nor the proof of Theorem 11.8 requires convergence.

## 12. Algebraic construction at a prescribed parameter

Keep the notation of Theorem 11.8. Suppose the compact
realization is admissible and countably spanned over
$`\mathbb C`$. Both properties hold for induction from an
irreducible admissible Levi module by the proof of
Theorem 10.7.

**Lemma 12.1.** Let $`L`$ be the shift on scalar sequences, defined
by $`(Lc)_0=0`$ and $`(Lc)_{n+1}=c_n`$. Let $`U`$ be a subspace of
$`\mathbb C^{\mathbb N}`$ of at most countable dimension. If
$`d_0\ne0`$, then, off a countable set of $`z\in\mathbb C`$, there
is a linear functional $`\varphi`$ on the space of all sequences
such that

$$
 \varphi(d)=1,\qquad \varphi((1-zL)U)=0.
$$

**Proof.** For each exceptional value satisfying $`d\in(1-zL)U`$
choose $`c_z\in U`$ with $`(1-zL)c_z=d`$. We claim that these
vectors are linearly independent. For a finite relation
$`\sum a_z c_z=0`$ the zeroth coordinate gives $`\sum a_z=0`$.
Using $`(c_z)_{n+1}=d_{n+1}+z(c_z)_n`$ now gives the relation
$`\sum z a_z c_z=0`$. If the original relation is nontrivial and
has minimal support, subtraction of $`z_0`$ times the original
relation for a point $`z_0`$ of its support gives a contradiction,
since the support has at least two elements. This proves the
claim. Thus the exceptional set is countable. Elsewhere take a
linear functional on the quotient by $`(1-zL)U`$ with the
prescribed value on the nonzero class of $`d`$. $`\square`$

**Proposition 12.2.** There is a nonzero simultaneous
intertwiner $`\sigma_z\to\delta_z`$ off a countable set.

**Proof.** Let $`U`$ be spanned by the sequences
$`c(v,f)=(f(F_n v))_{n\ge0}`$ for $`v\in V`$ and $`f\in V^*`$.
For fixed $`v`$ all $`F_n v`$ belong to one finite sum of isotypic
components, of finite dimension by admissibility. Consequently
$`c(v,f)`$ for fixed $`v`$ and all $`f`$ span a finite-dimensional
space. A countable spanning set of $`V`$ gives the required
countability for $`U`$. Choose $`v_0,f_0`$ with $`f_0(v_0)\ne0`$ and
apply Lemma 12.1 to $`d=c(v_0,f_0)`$. This is possible since
$`F_0=1`$. Define $`T`$ by

$$
 f(Tv)=\varphi(c(v,f)).
$$

The right hand side factors through the dual of the same
finite-dimensional space for $`v`$. Hence $`Tv`$ exists in $`V`$.
Separation by the dual gives linearity and $`K`$-equivariance,
and $`f_0(Tv_0)=1`$.

Write $`M_X`$ and $`M'_X`$ for the slopes of the two actions.
The coefficient of degree zero of (11.4) is
$`F_0M_X=M'_XF_0`$. The coefficient of degree $`n+1`$ gives

$$
 F_{n+1}M_X-M'_XF_{n+1}=-F_n\sigma_0(X)+\delta_0(X)F_n.
$$

It follows that the sequence
$`(f((F_n\sigma_z(X)-\delta_z(X)F_n)v))_n`$ is
$`(1-zL)(c(\sigma_0(X)v,f)-c(v,f\circ\delta_0(X)))`$.
Applying $`\varphi`$ proves the assertion. $`\square`$

**Definition 12.3.** For two families of pair modules on
constant compact spaces, a *regular specialization along the line*
at $`x`$ is a simultaneous intertwiner $`T`$ at $`x`$ for which there
exist intertwiners $`A_z`$ off a countable set, with the following
property. For each $`v`$ and each algebraic linear functional $`f`$
on the target there are polynomials $`p,q`$ with $`q(x)\ne0`$ such
that

$$
 q(z) f(A_zv)=p(z),\qquad q(x) f(Tv)=p(x).
$$

The first equation holds on the indicated complement.
Changing finitely many values away from $`x`$ has no effect on
this condition, since both polynomials may be multiplied by
the same factors $`z-y`$ at the changed points $`y`$.

**Lemma 12.4.** Suppose that both families are generically
simple off countable sets and the source is admissible. If
$`T`$ and $`U`$ are regular specializations at $`x`$ and $`U\ne0`$,
then $`T=cU`$ for a unique $`c\in\mathbb C`$.

**Proof.** On the common complement, restricted to simple
parameters, each pair of intertwiners is proportional in the
sense that all two by two minors of their matrix coefficients
vanish. Indeed any nonzero map there is invertible, and Schur's
lemma applies. One can see the scalar assertion by taking an
eigenvalue on a nonzero finite-dimensional isotypic component
of the source and using simplicity. Clearing denominators in
each minor gives a polynomial vanishing on an infinite set, so
all the minors vanish at $`x`$. Divide by one nonzero coefficient
of $`U`$. $`\square`$

**Proposition 12.5 (normalization by finitely many generators).**
Suppose that the two families have the same admissible compact
space $`V`$ and affine infinitesimal actions. Suppose that on
the complement $`S`$ of a countable set the source is simple and
there exists a nonzero map $`A_z`$ to the target. If the source
is finitely generated at $`x`$, there is a nonzero regular
specialization at $`x`$.

**Proof.** Remove $`x`$ from $`S`$. Each $`A_z`$ is injective by
simplicity and bijective by admissibility, since it preserves
the finite-dimensional isotypic components. Fix $`z_0\in S`$,
$`u\in V`$, and $`f\in V^*`$ with $`c(z_0)\ne0`$, where
$`c(z)=f(A_zu)`$. We first prove that for every $`v\in V`$ and
$`b\in V^*`$ there are polynomials $`r,s`$ such that

$$
 r(z_0)\ne0,\qquad r(z)b(A_zv)=s(z)c(z)\quad (z\in S).
 \tag{12.1}
$$

Use $`A_{z_0}`$ to identify the target with the source, so that
the actions coincide at $`z_0`$. Choose a finite sum $`U`$ of
isotypic components containing $`u,v`$ and let $`p`$ be the
isotypic projection. The restriction $`D`$ of the identified
$`A_z`$ to $`U`$ satisfies for every word $`w`$ in the group and
Lie algebra actions

$$
 Dp\sigma_z(w)|_U=p\delta_z(w)|_U D.
$$

These are polynomial linear equations in the entries of $`D`$.
At $`z_0`$ their joint solution space consists of scalars. In
fact for every $`0\ne y\in U`$ the vectors $`p\sigma_{z_0}(w)y`$
span $`U`$, so an eigenspace of $`D`$ for any eigenvalue is all
of $`U`$. A finite subsystem has the same solution space at
$`z_0`$. Adjoin the linear equation prescribing the coefficient
$`c(z)`$ in the identified space. There is now a square subsystem
of full rank at $`z_0`$. The adjugate matrix gives (12.1) for
all $`z\in S`$, even at zeros of its determinant. Applying (12.1)
to the finitely many coordinates of $`A_zu`$, and using
$`A_zu\ne0`$, shows that $`c`$ has only finitely many zeros in $`S`$.
Discard them.

Let $`u_1,\ldots,u_h`$ generate the source at $`x`$. Each
$`A_zu_i/c(z)`$ has finitely many coordinates in a fixed compact
submodule, and these are rational by (12.1). Take a common
polynomial denominator nonvanishing at $`z_0`$. Divide the
resulting polynomial tuple by the greatest common power of
$`z-x`$ of its entries. The tuple is not identically zero, since
at least one $`u_i`$ is nonzero. This gives a rescaling $`B_z`$ of
$`A_z`$ for which $`B_z u_i`$ is regular at $`x`$ for every $`i`$,
with at least one nonzero value there.

To justify regularity on an arbitrary vector $`v`$, take the
finite sum $`U`$ of isotypic components containing $`v`$. Project
the vectors $`\sigma_z(w)u_i`$ to $`U`$ and choose finitely many
whose values give a basis of $`U`$ at $`x`$. The matrix of these
vectors has determinant nonzero at $`x`$. Their images under
$`B_z`$ are $`p\delta_z(w) B_z u_i`$, regular there. Inversion of
the matrix proves regularity on $`v`$. For each $`v`$, the values
lie in an actual finite-dimensional subspace. Thus evaluation
at $`x`$ gives a linear map on $`V`$. The equations for both
actions specialize because each action on a fixed vector
is polynomial with values in a finite-dimensional subspace.
The resulting map is nonzero by the choice of the common
power. $`\square`$

**Theorem 12.6 (opposite parabolics).** Let $`E`$ be any irreducible
admissible inducing module for the Levi pair. Take a line as in
(10.1) with the symmetric decomposition and stabilizer condition
of Section 9. Suppose the source induction is finitely generated
at $`x`$. The space of regular specializations from this source
to the opposite induction along the line has dimension one.

**Proof.** Theorem 10.7 applies to both families. The complement
of the union of the exceptional sets there and in Proposition
12.2 is still co-countable. Apply Proposition 12.5 to obtain a
nonzero specialization, and Lemma 12.4 for uniqueness up to
scalar. Constant scalar multiples are again specializations.
$`\square`$

**Remark 12.7.** No sign condition on the value of the
parameter at $`x`$ occurs in Theorem 12.6. At such generality
the assertion concerns a fixed direction of specialization.
It neither asserts independence of the line nor identifies the
whole space of morphisms at a reducibility point. If the whole
space is one-dimensional, every nonzero specialization spans
it. This is the situation at the two ends of a Langlands
standard module under the hypotheses of Corollary 2.4.

## 13. Coherent operators for all increasing parabolic intervals

Fix a standard module $`I_P(E,\nu)`$ as in Section 1. Keep the
common Levi $`L`$ and let $`\mathcal P(L)`$ denote the parabolics
with this Levi subgroup. For $`Q\in\mathcal P(L)`$ write $`C_Q`$
for the set of walls separating $`P`$ and $`Q`$ in the split centre,
and write $`Q\preceq R`$ if $`C_Q\subseteq C_R`$. This order is
relative to $`P`$. A wall is counted once, irrespective of root
multiplicities. Thus $`P`$ is least and $`\bar P`$ greatest. For
this section and the next, $`x\in\mathbb C`$ is the point of
specialization. Use $`a`$ for a grading positive for $`P`$, and
$`-a`$ for the grading called $`x`$ in Section 8.

**Lemma 13.1 (choice of the inner direction).** Let
$`Q\preceq R`$ be adjacent. Complete their common outer roots
to the common larger parabolic with Levi $`L'`$ as in Lemma 8.3.
Write $`\kappa_{\mathfrak g}`$ and $`\kappa_{\mathfrak l'}`$ for
the Killing forms. On the line

$$
 \nu_z=\nu+(z-x)\kappa_{\mathfrak g}(a,-)|_{\mathfrak l}
$$

one may express both inductions through $`L'`$ with a common
outer character zero at $`x`$ and an inner line parallel to the
Killing functional of a grading for the inner parabolic of $`Q`$.

**Proof.** Use the direct sum of the centre of $`\mathfrak l'`$
and its derived algebra. Split $`a=a_c+a_d`$ accordingly. On
the real split centre of $`\mathfrak l`$ in the derived algebra
of $`\mathfrak l'`$ there is only one dimension, since the
two chambers are adjacent. The vector $`a_d`$ is nonzero and
has the required sign. Indeed the roots of the wall vanish
on $`a_c`$, and the sign on the side of $`Q`$ agrees with the
sign at $`P`$. On this line both Killing forms are positive
definite, as follows by summing the squares of the real
root values with multiplicity. Their ratio is positive.
Choose the positive multiple $`c`$ of $`a_d`$ with

$$
 \kappa_{\mathfrak l'}(c,a_d)=\kappa_{\mathfrak g}(a,a_d).
$$

Both functionals vanish on $`[\mathfrak l,\mathfrak l]`$ by
invariance and on the compact central part by the Cartan
decomposition. The restriction of $`\kappa_{\mathfrak g}(a,-)`$
to the centre of $`\mathfrak l'`$, extended by zero on its derived
algebra, is a character $`\theta`$ of $`\mathfrak l'`$. Invariance
makes the centre orthogonal to the derived algebra for both
forms. Thus the outer and inner characters are respectively
$`(z-x)\theta`$ and
$`\nu+(z-x)\kappa_{\mathfrak l'}(c,-)|_{\mathfrak l}`$.
Their pullbacks add to $`\nu_z`$. The half traces add by the
exact sequence of nilradicals, giving normalized induction in
stages. The stabilizer in the complexified compact group of
$`L'`$ is the compact Levi of the inner parabolic, since it
centralizes the regular split direction modulo the centre.
$`\square`$

In the algebraic statements below the splitting, the two
compact evaluations in stages, the grading conditions including
the full compact stabilizer, finite generation of each inner
source at $`x`$ and the weight filtrations of Section 8 are explicit hypotheses.
The directions and splittings in Lemma 13.1 explain how the
one-parameter hypotheses occur for a real group. The finite
generation required here is the usual finiteness theorem for
Harish-Chandra modules obtained by parabolic induction.

**Lemma 13.2.** For every increasing adjacent pair $`Q,R`$
there is a line specialization $`T_{RQ}`$ whose transpose is
injective from $`\mathcal D(I_R)`$ to $`\mathcal D(I_Q)`$.
Here $`\mathcal D`$ is the space of Definition 8.1 and
$`I_Q=I_Q(E,\nu)`$.

**Proof.** Apply Theorem 12.6 in $`L'`$ to the two inner inductions.
Take a nonzero representative $`u`$ and a family specializing to
it. The outer compact induction sends the family to a regular
specialization with value the induction of $`u`$. Indeed, on
regular compact sections the outer map acts by the inner
operator at each point. A fixed section has values in a
finite-dimensional subspace and its translates span a
finite-dimensional space. Equivalently, the induced maps
are characterized by evaluation. By admissibility their
values on each vector belong to a finite-dimensional space,
on which the translates of evaluation paired with linear forms
span the dual. Thus regularity can be tested after evaluation.
The two compact evaluations in stages are independent of the
parameter. The injectivity assertion now follows from Lemma
8.3 and the cokernel argument in Theorem 8.4. $`\square`$

**Theorem 13.3 (simultaneous factorization).** Under the
preceding hypotheses assume also that the ordinary coinvariants
of the inducing module in Lemma 8.2 are nonzero. For every
$`Q\preceq R`$ there is a nonzero line specialization
$`T_{RQ}:I_Q\to I_R`$ such that

1. Every line specialization on this interval is a unique
   scalar multiple of $`T_{RQ}`$.
2. $`T_{QQ}=1`$ for every $`Q`$, and
   $`T_{UQ}=T_{UR}T_{RQ}`$ for every $`Q\preceq R\preceq U`$.
3. Under the ordinary exponent and leading pairing hypotheses
   of Section 4 for $`I_P`$ and $`I_{\bar P}^\vee`$, the image of
   $`T_{\bar P P}`$ is irreducible and canonically isomorphic over
   $`I_P`$ to its Langlands quotient. Moreover $`T_{\bar P P}`$
   spans the full space of morphisms between the endpoints.

**Proof.** For an increasing interval take an increasing chain
of adjacent chambers, which exists by Lemma 7.1. Form the product
of the specializations from Lemma 13.2. It is a specialization
because the action of each compact intertwiner on any fixed
vector is confined to a finite sum of isotypic components.
In that finite-dimensional space the entries of a composite
are sums of products of entries. The same argument applies
to distinct exceptional sets by taking their union.
The transpose is injective on the indicated spaces by
composition. These spaces are nonzero, since each chamber
can be joined to the last by an increasing chain and the
last space is nonzero by Lemma 8.2. In particular each
product is nonzero.

Theorem 10.7 applies in every chamber with the same original
direction. Its proof requires the slope to have stabilizer
the Levi and uses the opposite of each chamber separately.
It does not require the slope to be positive in every chamber.
Lemma 12.4 now shows that all products on each interval are
proportional.

For each $`Q`$ fix one product $`F_Q:I_P\to I_Q`$, with $`F_P=1`$.
If $`B:I_Q\to I_R`$ is a product for an increasing interval,
then $`BF_Q`$ is nonzero and proportional to $`F_R`$. Scale $`B`$
uniquely so that $`T_{RQ}F_Q=F_R`$. The identity has the
required property when $`Q=R`$. For a triple the composite
$`T_{UR}T_{RQ}`$ has the same prescribed composite with $`F_Q`$
as $`T_{UQ}`$. The two operators are proportional, and $`F_U`$
is nonzero. This proves the second assertion. The first
follows from Lemma 12.4. For the third apply Proposition 4.4
to the two ends as in Corollary 2.4 and use nonvanishing.
The universal isomorphism sends the class of $`v`$ to
$`T_{\bar P P}v`$. $`\square`$

**Corollary 13.4.** The product along any increasing string,
including any admissible length-additive Weyl factorization
of Section 7, equals the chosen operator between its endpoints.
For $`w_Gw_L`$ every such product has the image in Theorem 13.3.

**Proof.** The inversion inclusions proved in Theorem 7.6
give precisely the required chain of inclusions of sets of
separating walls. Apply Theorem 13.3 repeatedly. The endpoint
for the relative longest element is given by Corollary 7.7.
The same cancellation of the intermediate changes of
realization as in (7.4) applies. $`\square`$

**Proposition 13.5 (comparison of normalizations).** In the
setting of the real group of Section 1 the operator constructed
in Theorem 13.3 on an increasing interval is a nonzero scalar
multiple of the standard integral on that interval. With
compatible measures there are nonzero scalars $`d_Q`$, $`d_P=1`$,
such that

$$
 T_{RQ}=d_R d_Q^{-1} J_{R\mid Q}\qquad(Q\preceq R).
$$

**Proof.** For an adjacent interval the increasing condition
gives strict positivity for the inner parabolic of the source,
since its positive roots outside the Levi have their original
sign at $`P`$. Apply Theorem 1.3 in the larger Levi. The algebraic
inner map from Theorem 12.6 is nonzero, and therefore spans
the same line as the inner integral. Induce this equality of
lines as in Corollary 7.4. For an arbitrary increasing interval
take an increasing adjacent chain. Theorems 7.3 and 13.3 give
the equality up to a nonzero scalar. Define $`d_Q`$ by
$`T_{QP}=d_Q J_{Q\mid P}`$. Composition with $`T_{QP}`$ and
nonvanishing of $`J_{R\mid P}`$ give the formula. $`\square`$

## 14. Rational identities and their specialization

**Definition 14.1.** In the compact realizations along the
line of Section 13 a *rational cocycle* is a choice of
intertwining operators $`A_{RQ}(z):I_Q(z)\to I_R(z)`$ for every
ordered pair and every $`z`$ on a common co-countable subset
$`S\subset\mathbb C`$, such that

$$
 A_{QQ}(z)=1,\qquad A_{UQ}(z)=A_{UR}(z)A_{RQ}(z).
 \tag{14.1}
$$

We require every scalar matrix coefficient to be rational on
$`S`$ in the sense of an equality after clearing a nonzero
polynomial denominator. The denominator can depend on the
coefficient. A *regular operator value* at $`x`$ of a specified
family is a compact intertwiner whose coefficients satisfy
the regular value equations of Definition 12.3 for this family.
By polynomial uniqueness such a value, if it exists, is unique.

**Lemma 14.2.** Suppose $`F_z:V\to W`$ and $`G_z:V\to Z`$ are
families of compact intertwiners on an infinite subset $`S`$
of the line, with regular operator values $`F,G`$ at $`x\notin S`$.
Assume all compact representations rational and admissible
and each $`F_z`$ invertible on $`S`$. Then the coefficients of
$`G_zF_z^{-1}`$ are rational. If $`F`$ is invertible, this
transition has regular operator value $`GF^{-1}`$.

**Proof.** Fix $`w\in W`$. The vectors $`F_z^{-1}w`$ belong to
a common finite-dimensional subspace $`U\subseteq V`$, by
admissibility. Include $`F^{-1}w`$ if $`F`$ is invertible. The
vectors $`F_zU`$ and $`G_zU`$ belong to fixed finite-dimensional
subspaces, again by admissibility. Take coordinates in these
spaces and on $`U`$. For the finitely many relevant coefficients
of $`F_z,G_z`$ discard the zeros of their polynomial denominators.
At a remaining point $`y\in S`$ the system $`F_z v=w`$, $`v\in U`$,
has full column rank. Choose a maximal minor nonzero at $`y`$.
Cramer's rule now expresses $`f(G_zv)`$ as a rational function
on $`S`$ after clearing denominators. The identity obtained by
the adjugate matrix holds wherever the matrix is defined.
Additional factors vanishing at the discarded points restore
the cleared identity on all of $`S`$. If $`F`$ is invertible,
one can take the minor at $`x`$ after adjoining the prescribed
values there. Its determinant and all coefficient denominators
at $`x`$ are nonzero. The resulting value is $`f(GF^{-1}w)`$.
$`\square`$

**Lemma 14.3.** Suppose $`F_z,G_z`$ are as in Lemma 14.2, with
$`G\ne0`$. Assume the modules at the three vertices simple on $`S`$.
Suppose that some family $`B_z:W\to Z`$ of simultaneous
intertwiners has regular value $`B`$ with $`BF=G`$.
Then $`A_z=G_zF_z^{-1}`$ has regular operator value $`B`$,
even if $`F`$ is singular.

**Proof.** Take $`v,f`$ with $`f(Gv)\ne0`$. By Schur's lemma all
two by two minors of the coefficients of $`B_z,A_z`$ vanish.
In particular

$$
 f(B_z F_zv)\thinspace l(A_z w)=f(G_z v)\thinspace l(B_z w).
$$

The first factor on the left has value $`f(Gv)`$ since regular
operator values commute with composition. The product on the
right has value $`f(Gv)l(Bw)`$. Cancel the first factor by cross
multiplication to obtain the required regular equations for
$`l(A_z w)`$. $`\square`$

**Theorem 14.4.** In Theorem 13.3 the operators $`T_{RQ}`$
for all increasing pairs can be realized simultaneously as the
regular values of a single rational cocycle on **all** ordered
pairs.

**Proof.** For each increasing pair choose a family realizing
its prescribed value. Intersect their domains with the set of
simple parameters of all the compact families and remove $`x`$.
By Theorem 10.7 this discards at most countably many parameters.
For each prescribed map one coefficient is nonzero at $`x`$.
Its numerator has only finitely many zeros, so a further
finite deletion leaves all these maps invertible by simplicity.
Let $`F_Q(z)`$ be the chosen representatives for $`T_{QP}`$.
Set $`A_{RQ}(z)=F_R(z)F_Q(z)^{-1}`$. The identities (14.1)
are immediate, and Lemma 14.2 gives rationality. For
$`Q\preceq R`$, apply Lemma 14.3 to the chosen family for
$`T_{RQ}`$, using $`T_{RQ}T_{QP}=T_{RP}\ne0`$.
$`\square`$

**Corollary 14.5.** Every string, including a string with
repeated crossings, gives the identity of rational families

$$
 A_{Q_m Q_0}(z)=A_{Q_m Q_{m-1}}(z)\cdots A_{Q_1 Q_0}(z).
$$

If every factor has a regular operator value at $`x`$, the
operator between the endpoints has the corresponding value.
For a regular step with value $`T`$ the reverse step has a
regular operator value if and only if $`T`$ is invertible.

**Proof.** For the string use induction and (14.1). For
regular values use finite multiplicities as in Theorem 13.3.
If both directions are regular, specialize the two product
identities for the return strings. The two values are inverses.
Conversely, apply Lemma 14.2 with identity numerator.
$`\square`$

In particular if the long map has nonzero kernel, in this
normalization its reverse cannot be evaluated as a regular
operator at the same point. A rational identity can still be
specialized after cancellation of the singular factors.

**Remark 14.6 (normalizing factors).** For unnormalized
standard integrals, the length condition in Theorem 7.6 is
essential to the stated product argument. For example, on
returning across the same wall one gets a scalar operator
at a generic parameter. Its scalar depends on both measures
and need not be one. The usual rank one normalizing factors
are chosen to remove this scalar and to respect products
along minimal strings.

More precisely, write the normalized operator as
$`R_{Q\mid P}=r_{Q\mid P}^{-1}J_{Q\mid P}`$, where $`r`$ is
a meromorphic scalar. In the setting of real points treated
in [Arthur, Theorem 2.1, (R2), (R3), (R6) and (R7)](https://www.claymath.org/library/cw/arthur/pdf/28.pdf#page=10)
these normalized families satisfy the composition law for
arbitrary triples, are compatible with induction in stages,
and have rational matrix coefficients on fixed compact
types. The normalizing scalar for tempered inducing data has
neither a zero nor a pole in the open positive chamber of
the source. See also [Arthur, §3](https://www.claymath.org/library/cw/arthur/pdf/28.pdf#page=15)
for the real case. Consequently the normalized long image
is unchanged there. These conditions on the scalar include
information beyond the construction of Theorem 14.4.
In particular the latter theorem makes no assertion of
unitarity, of a functional equation for a particular choice of
Gamma factors, or of a normalization independent of a base
parameter.

**Proposition 14.7 (continuation of products).** Suppose
three meromorphic families on a connected open subset of a
complex line act on fixed rational compact modules. Assume
finite compact multiplicities on the intermediate space.
If the equality of one operator with the composition of the
other two holds on a nonempty open set, it holds as an equality
of meromorphic germs on the entire domain. At a point where
the three families are regular it holds for their values.

**Proof.** For a fixed vector, all images under the first
factor lie in one finite-dimensional space, since they lie in
a fixed finite sum of isotypic components. After taking any
linear form on the last space, the coefficient of the composite
is a finite sum of products of meromorphic coefficients.
The identity theorem for meromorphic functions gives equality
of germs. Evaluation at a regular point proves the last
assertion. $`\square`$

## 15. Regularity in the full space of inducing parameters

Let $`\Omega`$ be a finite-dimensional complex vector space,
$`R=\mathbb C[\Omega]`$ its algebra of polynomial functions,
$`x\in\Omega`$ a point of specialization and $`u\in\Omega`$.

**Definition 15.1.** A subset $`S\subseteq\Omega`$ is *generic
along $`u`$* if, for each $`y\in\Omega`$, the set of $`t\in\mathbb C`$
for which $`y+tu\notin S`$ is at most countable. The definition
of regular specialization on $`S`$ is that of Definition 12.3
with $`p,q\in R`$ and the first equation imposed on $`S`$.
A regular specialization along $`u`$ is such a specialization
on some set generic along $`u`$. The polynomials in this
definition involve all the variables, even when $`u`$ is fixed.

**Lemma 15.2.** The intersection of countably many sets generic
along $`u`$ is generic along $`u`$. If $`S`$ is generic along $`u`$
and $`d\in R`$ is nonzero at $`x`$, then both $`S`$ and
$`S\cap\lbrace d\ne0\rbrace`$ are Zariski dense in $`\Omega`$.

**Proof.** For the intersection, take the countable union
of the exceptional sets on each line. If $`f\in R`$ vanishes
on $`S`$, then $`f(y+tu)`$ vanishes for all but countably many
$`t`$ and hence vanishes at $`t=0`$, for every $`y`$. If $`f`$
vanishes on $`S\cap\lbrace d\ne0\rbrace`$, the polynomial $`df`$ vanishes
on $`S`$ and hence on $`\Omega`$. Since $`R`$ is an integral domain
and $`d\ne0`$, we have $`f=0`$. $`\square`$

**Lemma 15.3 (finite systems at the point of specialization).**
Let $`V`$ and $`W`$ be two $`(\mathfrak g,K)`$-modules. Write
$`\pi(d),\delta(d)`$ for the actions of a word $`d`$ in the
operators from $`K`$ and $`\mathfrak g`$, including the empty word.
Let $`j:U\to V`$, $`p:V\to U`$, $`k:F\to W`$, $`q:W\to F`$ be linear
maps, where $`U,F`$ are finite-dimensional. Suppose $`jU`$
generates $`V`$ and $`\bigcap_d\ker(q\delta(d))=0`$. If
$`X:U\to F`$ satisfies

$$
 Xp\pi(d)j=q\delta(d)kX\quad\text{for every }d,
 \tag{15.1}
$$

there is a unique morphism $`T:V\to W`$ with $`Tj=kX`$.

**Proof.** Consider the set of pairs $`(v,w)`$ such that
$`Xp\pi(d)v=q\delta(d)w`$ for all $`d`$. This is a submodule of
$`V\oplus W`$, since one can append any generator on the right
of $`d`$. Its projection on $`V`$ contains $`jU`$ by (15.1), hence
is surjective. The kernel of this projection is zero by the
hypothesis on $`q`$. Thus the submodule is the graph of a
morphism $`T`$. It contains every pair $`(jv,kXv)`$ with $`v\in U`$.
Uniqueness follows from generation. $`\square`$

**Proposition 15.4 (regularity at a reducible module).** Let
$`\pi_z,\delta_z`$ be two families of $`(\mathfrak g,K)`$-modules
on one fixed rational admissible $`K`$-module $`V`$. Suppose that
all scalar coefficients of their word actions are polynomial
in $`z\in\Omega`$. Let $`L:\pi_x\to\delta_x`$ be a nonzero
morphism. Assume

1. $`\ker L`$ contains every proper submodule of $`\pi_x`$.
2. $`\mathrm{im}L`$ is contained in every nonzero submodule
   of $`\delta_x`$.
3. $`\mathrm{Hom}_{\mathfrak g,K}(\pi_x,\delta_x)=\mathbb C L`$.

Suppose for each $`z\in S\setminus\lbrace x\rbrace`$ there exists an injective
morphism $`\pi_z\to\delta_z`$. Then $`L`$ is a regular specialization
on $`S`$ at $`x`$.

**Proof.** Choose such morphisms $`A_z`$, adjoin $`x`$ to $`S`$ and
take $`A_x=L`$. Fix $`v_0\in V`$ and $`f_0\in V^*`$ with
$`c(x)\ne0`$, where $`c(z)=f_0(A_zv_0)`$. Thus $`A_zv_0\ne0`$ for
every $`z\in S`$. We first prove that, for each $`v\in V`$ and
$`f\in V^*`$, there exist $`p,q\in R`$ with $`q(x)\ne0`$ and

$$
 q(z) f(A_zv)=p(z)c(z)\quad(z\in S).
 \tag{15.2}
$$

Take for $`U`$ a finite sum of whole $`K`$-isotypic components
containing $`v_0`$ and $`v`$. Admissibility implies that $`U`$
is finite-dimensional. Write $`j`$ for its inclusion and $`p_U`$
for its isotypic projection. Every $`A_z`$ preserves $`U`$
and commutes with $`jp_U`$. Consequently $`X_z=A_z|_U`$ satisfies
(15.1) with both inclusions equal to $`j`$ and both projections
equal to $`p_U`$, for $`\pi_z,\delta_z`$.

At $`x`$ the span of the translates of $`U`$ under $`\pi_x`$ is
$`V`$, since it contains $`v_0\notin\ker L`$. Also
$`\bigcap_d\ker(p_U\delta_x(d))`$ is a submodule of $`\delta_x`$
which does not contain $`Lv_0`$, and is therefore zero.
By Lemma 15.3 and hypothesis 3 the solution space of (15.1)
at $`x`$ is the line spanned by $`X_x`$. Adjoin the row
$`X\mapsto f_0(jXv_0)`$. The resulting system on
$`\mathrm{End}(U)`$ has zero kernel at $`x`$, so finitely
many of its scalar rows give a square matrix with determinant
$`q`$ nonzero at $`x`$. The entries are polynomial by the
hypothesis on the word actions. On $`X_z`$ all rows vanish
except the last, whose value is $`c(z)`$. Multiplication by
the adjugate matrix and evaluation by $`X\mapsto f(jXv)`$
give (15.2), even at parameters where that determinant
vanishes.

The vectors $`A_zv_0`$ lie in a fixed finite-dimensional
isotypic sum. Choose finitely many linear forms on $`V`$
separating this sum and multiply the denominators in (15.2)
for $`v=v_0`$ and these forms. Write $`d`$ for their product.
Then $`d(x)\ne0`$. If $`c(z)=0`$ and $`d(z)\ne0`$, all those
forms vanish on $`A_zv_0`$, a contradiction. Define

$$
 B_z=
 \begin{cases}
 c(x)c(z)^{-1}A_z&\text{if }c(z)\ne0,\\
 0&\text{if }c(z)=0.
 \end{cases}
$$

Now $`(dq)(z) f(B_zv)=d(z)p(z)c(x)`$ for all $`z\in S`$,
including the zeros of $`c`$. Since $`(dq)(x)\ne0`$ and
$`B_x=L`$, this proves regularity. $`\square`$

**Corollary 15.5 (opposite parabolics).** Suppose that the
inducing character $`\nu_z`$ is affine in $`z`$ and that
$`\nu_{tu}-\nu_0=t\kappa_{\mathfrak g}(a,-)|_{\mathfrak l}`$
for a grading $`a`$ as in Sections 9 and 10. Take opposite
inductions with the same compact space as in Theorem 12.6.
Assume the ordinary exponent bounds and leading pairings
of Section 4 at $`x`$ for the standard module and the dual of
its opposite. Then every nonzero morphism from the standard
module to its opposite is a regular specialization along $`u`$.
Its image is the simple socle of the opposite module and its
kernel is the greatest proper submodule of the standard module.

**Proof.** The comparison theorem gives all three conditions
of Proposition 15.4. In particular a vector outside the
kernel generates the source as a pair module. The finite
span of its $`K`$-orbit generates over $`U(\mathfrak g)`$, so
the common compact module is countably spanned.

On every line $`y+tu`$ the slope is the same. The proof of
The countability argument in Theorem 10.7 depends only on
the compact group and the irreducible inducing module. The same countability
suffices for Proposition 12.2. Therefore the set where the
source is simple and a nonzero morphism exists is generic
along $`u`$. Such a morphism is injective. All coefficients
of the word actions are polynomial, by the compact
evaluation formula for the affine character and iteration.
Proposition 15.4 proves the result. $`\square`$

**Lemma 15.6 (adjacent parabolics).** In the setting of
Lemma 13.1, let the character vary affinely over $`\Omega`$
with the slope of Corollary 15.5 along $`u`$. There is a
linear form $`\ell\in\Omega^*`$ with $`\ell(u)=1`$ such that the
inner character depends only on $`\ell(z)`$, while the outer
twist is common to both parabolics. Under the hypotheses of
Lemma 13.2 the adjacent operator is a regular specialization
along $`u`$ with the same injectivity on ordinary eigenforms.

**Proof.** Write $`\mathfrak l'`$ for the enlarged Levi as
in Lemma 13.1, and $`\mathfrak b`$ for the one-dimensional
split part of the centre of $`\mathfrak l`$ inside
$`[\mathfrak l',\mathfrak l']`$, complexified. The restriction of
$`\kappa_{\mathfrak g}(a,-)`$ to $`\mathfrak b`$ is nonzero.
Define $`\ell`$ by

$$
 (\nu_z-\nu_0)|_{\mathfrak b}
  =\ell(z)\kappa_{\mathfrak g}(a,-)|_{\mathfrak b}.
$$

Then $`\ell(u)=1`$. The inner character is
$`\nu_x+(\ell(z)-\ell(x))\kappa_{\mathfrak l'}(c,-)|_{\mathfrak l}`$
with $`c`$ chosen in Lemma 13.1. The difference from $`\nu_z`$
is zero on $`\mathfrak b`$, the compact central part and
$`[\mathfrak l,\mathfrak l]`$. It extends to a character of
$`\mathfrak l'`$ by zero on $`[\mathfrak l',\mathfrak l']`$,
giving the outer twist.

Apply Theorem 12.6 at $`\ell(x)`$. Pull the inner family back
by $`\ell`$. Its coefficient denominators remain nonzero at
$`x`$, and the inverse image of a co-countable set is generic
along $`u`$ since $`\ell(y+tu)=\ell(y)+t`$. Induction in stages
preserves these identities by the compact evaluation argument
of Lemma 13.2. The argument on ordinary eigenforms at $`x`$
is unchanged. $`\square`$

**Theorem 15.7 (simultaneous rational factorization).** Take
the algebraic hypotheses of Theorem 13.3, with the character
varying over $`\Omega`$ as above and with the compact realizations
in stages of Lemma 15.6 at every increasing adjacent pair.
There exists a common Zariski dense subset of $`\Omega`$ on
which a rational cocycle $`A_{RQ}(z)`$ is defined for every
ordered pair of parabolics with the given Levi. Its regular
values $`T_{RQ}`$ at $`x`$ for $`Q\preceq R`$ are nonzero and satisfy

$$
 T_{QQ}=1,\qquad T_{UQ}=T_{UR}T_{RQ}
 \qquad(Q\preceq R\preceq U).
$$

Each such $`T_{RQ}`$ spans the space of regular specializations
along $`u`$ on its interval. In particular every admissible
length-additive Weyl factorization gives the same operator.
Under the additional endpoint comparison hypotheses of
Corollary 15.5 the common long image is the irreducible
Langlands quotient.

**Proof.** By Lemmas 15.2 and 15.6 the adjacent representatives
are defined simultaneously on a set generic along $`u`$. Intersect
it with the sets of simplicity in every chamber, which are
generic along $`u`$ by the argument of Corollary 15.5.
The proof of Lemma 12.4 applies on any such set by Zariski
density. Injectivity of the transpose on ordinary eigenforms
proves nonvanishing of increasing products as in Theorem 13.3.
The choice of scalar made there gives the asserted identities
at $`x`$, and Corollary 13.4 gives the Weyl factorization.

To obtain a single cocycle, choose representatives of these
regular values. For each choose a coefficient nonzero at $`x`$
and multiply the corresponding numerators. Their product
$`d`$ is nonzero at $`x`$. Removing its zero set leaves a Zariski
dense subset by Lemma 15.2, on which every chosen representative
is an isomorphism by simplicity. Let $`F_Q`$ denote the one out
of the initial chamber and put $`A_{RQ}=F_RF_Q^{-1}`$.
For a fixed coefficient the proof of Lemma 14.2 requires
only finitely many denominators nonzero at $`x`$. Their product
is nonzero at some point of the dense set, so the same minor
argument proves rationality. Lemma 14.3 uses only the
coefficient identities and a nonzero specialized composite.
It applies in $`R`$ and gives the prescribed regular values on
every increasing interval. Finally the comparison at the two
ends applies to any nonzero morphism there. $`\square`$

**Corollary 15.8.** The rational identity along an arbitrary
string holds on the common domain. At a point where every
factor is regular the product specializes to the operator
between the ends. If the operator in one direction is regular,
the reverse operator is regular at that point if and only if
the forward value is bijective.

**Proof.** The product assertion follows by induction, using
finite compact multiplicities to specialize compositions.
If both values exist, the two products specialize to the two
identities. Conversely the finite system for the inverse in
Lemma 14.2 has full column rank at the specified point when
the forward value is bijective. Its nonvanishing minor gives
the regular inverse on each compact type. $`\square`$

## 16. The relative chambers and admissible Weyl products

**Definition 16.1.** Let $`\Phi\subset X`$ be a finite reduced
crystallographic root system spanning a real vector space $`X`$.
Write $`\Delta`$ for its simple system, $`\Phi^+`$ for its positive
roots, and $`W`$ for its Weyl group. For $`J\subseteq\Delta`$ set

$$
 X_J=\lbrace y\in X:\langle y,\alpha^\vee\rangle=0\space\space(\alpha\in J)\rbrace,
 \qquad
 \Phi_J=\Phi\cap\mathrm{span}_{\mathbb R}J.
$$

Let $`\xi\in X_J`$ pair strictly positively with the simple coroots
outside $`J`$. For each $`\alpha\in\Phi^+\setminus\Phi_J`$ let

$$
 h_\alpha(y)=
 \frac{\langle y,\alpha^\vee\rangle}{\langle\xi,\alpha^\vee\rangle}
 \quad(y\in X_J).
$$

The denominator is positive by the simple coroot expansion. Let
$`\mathcal H`$ be the set of distinct such forms. Thus proportional
restrictions give a single wall. For $`y`$ outside all their kernels
write $`Q(y)=\lbrace h\in\mathcal H:h(y)<0\rbrace`$. A relative chamber will
mean a set of the form $`Q(y)`$. We order the chambers by inclusion.
The least and greatest chambers are $`Q(\xi)=\varnothing`$ and
$`Q(-\xi)=\mathcal H`$. If the restricted system is nonreduced,
one uses its reduced system of indivisible roots for this
arrangement and retains all root multiplicities in the half traces.

Call $`w\in W`$ admissible if $`wJ\subseteq\Delta`$. Write
$`\mathrm{Inv}(w)=\lbrace\alpha\in\Phi^+:w\alpha\in-\Phi^+\rbrace`$
and $`\ell(w)=|\mathrm{Inv}(w)|`$.

**Theorem 16.2.** There is a bijection $`w\mapsto Q_w`$ from the
admissible elements onto the relative chambers characterized by

$$
 h_\alpha\in Q_w\quad\Longleftrightarrow\quad
 \alpha\in\mathrm{Inv}(w)
 \qquad(\alpha\in\Phi^+\setminus\Phi_J).
$$

It sends $`1`$ to the least chamber and $`w_Gw_J`$ to the greatest,
where $`w_G,w_J`$ are the longest elements of $`W`$ and $`W_J`$
respectively and $`W_J`$ is generated by the reflections in $`J`$.

**Proof.** Given an admissible $`w`$, choose $`\delta`$ with simple
coroot coordinates $`|\langle w\xi,\alpha^\vee\rangle|`$.
The vectors $`\delta\pm w\xi`$ are dominant and $`w^{-1}\delta\in X_J`$,
since $`wJ`$ is simple. For $`\alpha\in\Phi^+\setminus\Phi_J`$
the coordinate of $`w\xi`$ at $`w\alpha`$ is strictly positive.
If $`w\alpha>0`$, use dominance of $`\delta-w\xi`$ at $`w\alpha`$.
If $`w\alpha<0`$, use dominance of $`\delta+w\xi`$ at $`-w\alpha`$.
These inequalities give respectively
$`\langle w^{-1}\delta,\alpha^\vee\rangle>0`$ and
$`\langle w^{-1}\delta,\alpha^\vee\rangle<0`$. Thus
$`Q_w=Q(w^{-1}\delta)`$ has the asserted signs.

Conversely choose a regular $`y\in X_J`$ and a shortest element
$`w`$ such that $`wy`$ is dominant. Then

$$
 \mathrm{Inv}(w)=
 \lbrace\alpha\in\Phi^+:\langle y,\alpha^\vee\rangle<0\rbrace.
$$

Indeed strict inequalities force the indicated signs. If
$`\alpha>0`$ pairs to zero and $`w\alpha<0`$, then $`ws_\alpha`$
has smaller length by the reflection criterion for length and
also sends $`y`$ to $`wy`$, a contradiction. In particular, $`w`$
takes positive roots orthogonal to $`y`$ to positive roots.
It also takes these roots onto the positive roots orthogonal to
$`wy`$, by applying the sign assertion to preimages. For
$`\alpha\in J`$ expand $`(w\alpha)^\vee`$ as a sum of simple coroots.
Only coroots orthogonal to $`wy`$ can occur. Pulling back gives
a sum of positive coroots equal to the simple coroot $`\alpha^\vee`$.
There is exactly one summand. This proves admissibility.

An admissible element preserves positivity on $`\Phi_J^+`$ by the
simple root expansion. Hence all its inversions are determined
by the chamber. Two elements with the same inversion set are
equal, since their quotient preserves the positive system.
Finally $`w_J`$ preserves the positivity of the roots outside
$`\Phi_J`$, since their coefficients outside $`J`$ are unchanged.
It reverses the positive Levi roots. Thus $`w_Gw_J`$ inverts
exactly the positive roots outside the Levi and carries $`J`$
into $`\Delta`$. This proves both endpoint assertions. $`\square`$

**Corollary 16.3 (factorization).** Suppose the families of
Theorem 15.7 are indexed by these relative chambers. Let
$`u_0=1`$, $`u_{i+1}=v_i u_i`$ for $`0\le i<m`$, with every $`u_i`$
admissible and $`\ell(u_m)=\sum_{i=0}^{m-1}\ell(v_i)`$.
Writing $`D(R,Q)`$ for the chosen value from $`Q`$ to $`R`$, one has

$$
 D(Q_{u_m},Q_1)
  =D(Q_{u_m},Q_{u_{m-1}})\cdots D(Q_{u_1},Q_1).
$$

When $`u_m=w_Gw_J`$ the left side is the long map. If $`J`$ is
empty, all Weyl elements are admissible.

**Proof.** Subadditivity forces equality at every partial
product. A cancellation of an inversion at any step would make
that step strictly subadditive, by counting the positive roots
that change sign twice. Hence the inversion sets increase, and
so do their corresponding chambers by Theorem 16.2. The formula
follows by successively applying the composition identity in
Theorem 15.7. Changing intermediate realizations conjugates each
factor by the isomorphisms at its two ends, which cancel between
successive factors. If the factors are also multiplied by scalars
the total scalar is their product. Thus an exact identity for
a prescribed normalization requires compatible scalars. $`\square`$

## 17. Ordinary exponents and the long image

We now weaken the comparison needed in Section 4. The construction
of a nonzero intertwiner and the identification of its image can
be separated. The former can be made by the algebraic deformation
of Sections 9–15. For the latter it suffices to compare sets of
ordinary exponents.

**Definition 17.1.** Let $`A`$ be an endomorphism of a complex vector
space $`U`$ and let $`N`$ be a set of endomorphisms such that each
$`Y\in N`$ satisfies $`[A,Y]=c_Y Y`$ with $`c_Y`$ in a finite set
$`S\subset\mathbb R_{>0}`$. Write $`U_0=U`$ and
$`U_{j+1}=\sum_{Y\in N}YU_j`$. Each $`U_j`$ is $`A`$-stable by the
commutator relation. An ordinary exponent is a $`\chi\in\mathbb C`$
for which there is a nonzero linear form $`f:U\to\mathbb C`$ with
$`f(U_1)=0`$ and $`fA=\chi f`$. Write

$$
 \widehat U=\varprojlim U/U_j,\qquad
 J_A(U)=\lbrace z\in\widehat U:\dim\mathbb C[A]z<\infty\rbrace,
 \qquad R_\chi=\chi-\mathbb R_{\ge0}.
$$

Here $`A`$ on $`\widehat U`$ acts componentwise. A vector is in
$`J_A(U)`$ precisely when it is killed by a nonzero polynomial in
$`A`$, since a linear dependence among its successive powers gives
such an annihilator, and conversely such an annihilator expresses
all powers in terms of finitely many.

**Theorem 17.2.** If $`A`$ on $`U/U_1`$ satisfies a nonzero polynomial,
then $`R_\chi`$ contains an ordinary exponent if and only if
$`J_A(U)`$ contains a nonzero eigenvector with eigenvalue in $`R_\chi`$.

**Proof.** Let $`p`$ be the minimal polynomial on $`U/U_1`$, with
$`p=1`$ on the zero space. Its roots are exactly the ordinary
exponents. Indeed $`fA=\eta f`$ implies $`p(\eta)f=0`$. Conversely,
for a root $`\eta`$, the operator $`q(A)`$ on $`U/U_1`$ with
$`q=p/(X-\eta)`$ is nonzero by minimality. A form nonzero on its
image composed with $`q(A)`$ is an eigenform of weight $`\eta`$.
Every nonzero vector in this image is an eigenvector.

If the ray meets the roots of $`p`$, choose the lowest one $`\eta`$,
meaning that $`p(\eta-t)\ne0`$ for every $`t>0`$. Choose $`v\notin U_1`$
with $`(A-\eta)v\in U_1`$. We construct polynomials $`b_j`$ with
$`b_j(\eta)=1`$, having no zeros on $`R_\eta`$, and satisfying
$`b_j(A)U_1\subseteq U_j`$. Take $`b_0=1`$. Given $`b_j`$, form

$$
 r(X)=\prod_{c\in S}(b_jp)(X-c),\qquad b_{j+1}=r/r(\eta).
$$

All shifts are positive, so $`r`$ has no zero on $`R_\eta`$.
For $`Y\in N`$ the factor corresponding to $`c_Y`$ sends $`YU`$ to
$`Y b_j(A)p(A)U\subseteq U_{j+1}`$. The remaining factors preserve
$`U_{j+1}`$. This proves the asserted containment.

Set $`z_j=b_j(A)v\bmod U_j`$. Since $`b_j(A)v-v\in U_1`$, for
$`k\ge j`$ the vector $`b_k(A)b_j(A)v`$ is congruent modulo $`U_j`$
to both $`b_j(A)v`$ and $`b_k(A)v`$. Thus the $`z_j`$ are compatible.
Also $`(A-\eta)b_j(A)v\in U_j`$ and $`z_1=v\bmod U_1\ne0`$.
Hence the inverse limit contains a nonzero eigenvector of
eigenvalue $`\eta`$.

Conversely suppose $`p`$ has no root on $`R_\chi`$. The same induction
with $`\chi`$ in place of $`\eta`$ gives $`b_j`$ without zeros on
$`R_\chi`$. Now $`b_j p`$ annihilates $`U/U_j`$ and is nonzero on
$`R_\chi`$. Thus every component of an eigenvector on this ray
vanishes. This proves the converse. $`\square`$

**Corollary 17.3.** For two systems $`(U,A,N)`$ and $`(W,B,M)`$ as
in Theorem 17.2 suppose that there is a bilinear pairing

$$
 L:J_A(U)\times J_B(W)\longrightarrow\mathbb C
$$

nondegenerate in the first variable, satisfying
$`L(Ax,y)=L(x,By)`$. Each lower ray containing an ordinary exponent
of $`U`$ contains an ordinary exponent of $`W`$.

**Proof.** Choose a nonzero eigenvector $`x`$ of the first completion
of weight $`\eta`$ on that ray. The functional $`L(x,-)`$ on $`J_B(W)`$
is a nonzero eigenform at $`\eta`$. Choose $`y`$ on which it is
nonzero. The finite-dimensional space $`\mathbb C[B]y`$ has a
nonzero eigenform at $`\eta`$ and thus also an eigenvector at
$`\eta`$, by the first paragraph of the proof of Theorem 17.2.
Apply Theorem 17.2 on the second side. $`\square`$


**Definition 17.4.** For $`V=I_P(E,\nu)`$, a positive grading
$`a`$ for $`P`$, and $`\chi\in\mathbb C`$, say that the opposite
ordinary exponents compare at $`\chi`$ if the following implication
holds for every $`(\mathfrak g,K)`$-submodule $`C`$ of $`V`$.
If $`-a`$ on $`C/\bar{\mathfrak n}C`$ has an eigenform at $`\chi`$,
then $`a`$ on $`C^\vee/\mathfrak n C^\vee`$ has an eigenform at some
point of $`R_\chi`$. The conventions are those of Definition 17.1,
with no additional half trace.

**Proposition 17.5.** Suppose that for every $`C`$ both ordinary
parabolic restrictions in Definition 17.4 are Harish-Chandra
modules for the Levi pair, and the two locally finite completions
of $`C,C^\vee`$ admit a pairing as in Corollary 17.3, for the
gradings $`-a`$ and $`a`$. Then opposite ordinary exponents compare
at every $`\chi`$.

**Proof.** The grading element is central in the Levi algebra and
fixed by the compact Levi. The grading acts by an endomorphism of
each ordinary Levi module. Such an endomorphism satisfies a
polynomial by finite dimensionality of the endomorphism space,
as in Proposition 5.3. The positive weights of the nilradical
generators on each side range over a finite set by finite
dimensionality of the adjoint representation. Apply Corollary 17.3.
Restriction of functionals identifies $`C^\vee`$ with
$`V^\vee/(C^\perp\cap V^\vee)`$. Indeed a $`K`$-equivariant retraction
onto $`C`$ extends each finite functional and the evaluation formula
gives the kernel. $`\square`$

**Remark 17.6.** We explain how the hypotheses of Proposition 17.5
relate to Casselman's pairing. On each side the grading is in the
positive chamber for the corresponding filtration. Local finiteness
for this one grading gives the same vectors as local finiteness for
the split centre in the usual description of the Jacquet module,
under the parabolic restriction hypotheses. Here is the argument.
Every finite quotient $`U/U_j`$ is locally finite for the split
centre. Indeed $`U_{i}/U_{i+1}`$ is a quotient of
$`\mathfrak n^{\otimes i}\otimes(U/U_1)`$ by the action of products,
and the first quotient is Harish-Chandra for the Levi. More
precisely each central generator satisfies a polynomial on each
of these quotients by the finite weights on $`\mathfrak n`$ and the
polynomial on $`U/U_1`$. Products of the annihilators work on
extensions. For a nonzero polynomial $`d(X)`$
annihilating a vector of the completion, the subspace killed by
$`d(A)`$ embeds in $`U/U_j`$ for sufficiently large $`j`$. Indeed
every root of an annihilator of $`A`$ on $`U_i/U_{i+1}`$ obtained from
the tensor description has real part at least
$`r+i\min S`$, where $`r`$ is the least real part on the first
quotient. Thus for $`i\ge j`$ its roots are disjoint from those of
$`d`$. A vector in the kernel of projection successively has zero
component in every higher degree by coprimality. The zero
nilradical and the zero first quotient give the assertion directly.
The embedding respects the centre, which proves local finiteness
there. The reverse implication follows because $`A`$ is in the
centre. Hence [Yom Din, Lemma 2.1 and Theorem 2.3](https://arxiv.org/pdf/1903.00582#page=7)
supply the indicated pairing for the real groups in their scope.
The existence theorem uses analysis, as specified in Remark 2.4
of that reference. Corollary 17.3 requires neither functoriality
nor nondegeneracy in the second argument.

**Theorem 17.7 (image of an arbitrary nonzero long map).**
Write $`O=I_{\bar P}(E,\nu)`$, $`V=I_P(E,\nu)`$ and
$`D=V^\vee=I_P(E^\vee,-\nu)`$. Let $`E`$ be irreducible and
admissible. Write $`\omega`$ for the scalar of $`a`$ on $`E`$ and put
$`\chi=\rho_P(a)-\nu(a)-\omega`$. Suppose the ordinary bound
of Hypothesis 4.1 and the comparison of Definition 17.4 hold for
$`V`$ at $`\chi`$. Then

$$
 \mathrm{Hom}_{\mathfrak g,K}(C,O)=0
 \quad\text{for every proper submodule }C\subset V.
$$

Consequently every nonzero $`T:V\to O`$ has the greatest proper
kernel and simple image. Suppose also that the two hypotheses
hold for $`O^\vee`$ with the roles of $`P,\bar P`$ reversed, the
dual inducing module, character $`-\nu`$ and grading $`-a`$.
Then $`T(V)`$ is the least nonzero submodule of $`O`$ and
$`\mathrm{Hom}_{\mathfrak g,K}(V,O)=\mathbb C T`$.

**Proof.** Write $`q:D\to E^\vee`$ for evaluation. Given a proper
$`C`$, let $`D_0=C^\perp\cap D`$. By Lemma 2.1 this is a nonzero
submodule. Separating translates give $`q(D_0)\ne0`$.
Its Levi stability and the simplicity of $`E^\vee`$ imply
$`q(D_0)=E^\vee`$. Thus every element of $`C^\vee=D/D_0`$ lifts to
$`\ker q`$. Hypothesis 4.1 now gives a polynomial $`p`$ nonvanishing
on $`R_\chi`$ and annihilating $`C^\vee/\mathfrak n C^\vee`$.
Indeed write $`f=f_0+u`$ with $`f_0\in D_0`$ and $`u\in\ker q`$.
Then $`p(a)f_0\in D_0`$ and $`p(a)u\in\mathfrak nD`$.
No ordinary eigenform on this quotient can have exponent on
$`R_\chi`$. Therefore $`-a`$ on $`C/\bar{\mathfrak n}C`$ has no
eigenform at $`\chi`$.

If $`C\to O`$ were nonzero, composition with evaluation would be
nonzero by separating translates. This composite kills
$`\bar{\mathfrak n}C`$ and intertwines $`-a`$ with the scalar
$`\nu(-a)+\rho_{\bar P}(-a)-\omega=\chi`$. Composing with a
linear form nonzero on its image is a contradiction. This proves
the vanishing. Apply it to the restriction of $`T`$ to each proper
submodule. The kernel assertion and simplicity follow.

The finite transpose $`T^\vee:O^\vee\to D`$ is nonzero by separation.
Applying the kernel assertion to $`T^\vee`$ and taking annihilators
gives the least image assertion by admissibility. Since a map
from a proper submodule to $`T(V)`$ would compose to one into $`O`$,
the final argument of Corollary 2.4 gives scalar uniqueness.
$`\square`$

**Corollary 17.8.** Under the ordinary hypotheses of Theorem 17.7,
the construction of Theorem 15.7 with the relative chambers of
Section 16 gives a long operator realizing the Langlands quotient
and a factorization of this same operator for every admissible
length-additive decomposition of $`w_Gw_J`$.

**Proof.** The construction of nonzero regular increasing products
in Theorem 15.7 uses the stage hypotheses and the nonzero
eigenform on the terminal module. It is independent of the
leading pairings used there to identify the image. Apply
Theorem 17.7 to the resulting long value and Corollary 16.3
to each factorization. $`\square`$

**Proposition 17.9 (generation).** In the notation of Theorem 17.7
assume the ordinary bound on $`D`$, the comparison of Definition 17.4
for $`V`$ at every exponent, and the Harish-Chandra property of
$`V/\bar{\mathfrak n}V`$ for the Levi. Suppose that there exists a
pairing as in Corollary 17.3 from the completion of $`D`$ to that of
$`V`$, nondegenerate on the $`D`$ side. Then $`V`$ has a greatest proper
submodule and is finitely generated over $`U(\mathfrak g)`$.

**Proof.** Evaluation on $`D`$ is surjective and has weight $`\chi`$.
Composing with a nonzero form on $`E^\vee`$ gives an ordinary
eigenform. If $`b`$ is as in Hypothesis 4.1, then
$`(X-\chi)b`$ annihilates $`D/\mathfrak n D`$, since
$`(a-\chi)D\subset\ker q`$. The ordinary quotient on the other side
has a polynomial annihilator by the argument in Proposition 17.5.
By Corollary 17.3 there is a nonzero ordinary eigenform $`f`$ on $`V`$
of weight $`\eta\in R_\chi`$ for $`-a`$.

Let $`C`$ be any proper submodule of $`V`$. As in Theorem 17.7,
$`b`$ annihilates $`C^\vee/\mathfrak n C^\vee`$. Since
$`R_\eta\subset R_\chi`$, comparison at $`\eta`$ precludes a nonzero
restriction of $`f`$ to $`C`$. Therefore

$$
 B=\lbrace v\in V:f(uv)=0\text{ for every }u\in\mathcal A\rbrace
$$

contains every proper submodule, where $`\mathcal A`$ is the
algebra of Section 2. This is a submodule, and is proper since
$`f\ne0`$ and $`1\in\mathcal A`$. The finite compact span of any
vector outside $`B`$ generates $`V`$, as in Corollary 2.3. $`\square`$

**Theorem 17.10 (existence on algebraic inductions).** Let
$`P,\bar P`$ be opposite parabolics of a symmetric pair as in
Section 9. Let $`a`$ be a positive grading with
$`\kappa(a,\mathfrak k)=0`$ and full stabilizer $`H`$ of the
functional $`\kappa(a,-)`$ in $`K`$. Let $`E`$ be irreducible and
admissible and let $`\nu`$ be an $`H`$-invariant Levi character
vanishing on $`\mathfrak h`$. If $`V=I_P(E,\nu)`$ is finitely
generated, there exists a nonzero morphism $`V\to I_{\bar P}(E,\nu)`$.

Under the hypotheses of Proposition 17.9 and the two hypotheses
on $`O^\vee`$ in Theorem 17.7, the finite generation assumption can
be omitted. In that case the space of morphisms is a line. Every
nonzero morphism has the greatest proper kernel and the least
nonzero image. Its image is a simple Harish-Chandra module,
canonically isomorphic over $`V`$ to every simple quotient of $`V`$.

**Proof.** Define $`\nu_z(Y)=\nu(Y)+z\kappa(a,Y)`$ for
$`Y\in\mathfrak l`$. Centrality gives
$`\kappa(a,[Y,Z])=\kappa([a,Y],Z)=0`$ on the Levi. Invariance
of the Killing form under automorphisms and the fact that $`H`$
fixes $`a`$ give $`H`$-invariance. The compact vanishing holds by
hypothesis. Realize the two inductions on the same compact
sections. An equivalence preserves finite generation by
transporting a finite generating set. Theorem 12.6 gives a
nonzero morphism at $`z=0`$. Transporting it back gives the
first assertion.

For the second assertion apply Proposition 17.9 followed by
the first assertion and Theorem 17.7. The source is admissible
by compact restriction. Admissibility passes to its simple
quotient by complete reducibility on $`K`$. Any surjection onto
a simple module has maximal kernel, which must be the greatest
proper submodule. The quotient isomorphism is unique since
the surjection is onto. $`\square`$

**Remark 17.11.** The occurrence of the pairing in Proposition
17.9 is a hypothesis on the given completions. If its existence
is deduced from a theorem for Harish-Chandra modules, one must
already know finite generation to apply that theorem to the
induced modules. In the classical setting one can use the
finiteness theorem for parabolic induction and the first part
of Theorem 17.10 directly. The comparison at the distinguished
exponent in Theorem 17.7 then suffices for the image assertion.

## 18. Factorization from the two extreme parabolics

Let $`\Omega`$ be a finite-dimensional complex vector space,
$`R=\mathbb C[\Omega]`$, $`x,u\in\Omega`$, and let $`\mathcal H`$
be a finite set of distinct linear forms $`\ell`$ on $`\Omega`$
such that $`\ell(u)=1`$. We use the notion of genericity along
$`u`$ of Definition 15.1. Let $`V`$ be a nonzero, countably
spanned, admissible rational representation of the complex
reductive group $`K`$. Each vector lies in a finite sum of
isotypic components. Each such sum is finite-dimensional and
is preserved by every $`K`$-endomorphism. In particular each
coefficient of a finite composition of $`K`$-endomorphisms is
a finite sum of products of coefficients of the factors.

**Definition 18.1.** For each $`\ell\in\mathcal H`$ put
$`t_\ell=\ell(x)`$. A one-variable factor at this wall is a
family $`F_\ell(t)`$ of $`K`$-endomorphisms of $`V`$ satisfying the
following conditions.

1. There is a subset $`D_\ell\subseteq\mathbb C`$ with countable
   complement such that $`F_\ell(t)`$ is bijective for every
   $`t\in D_\ell`$.
2. Each coefficient $`c(t)`$ of $`F_\ell(t)`$ satisfies
   $`d(t)c(t)=b(t)`$ on $`D_\ell\cup\lbrace t_\ell\rbrace`$, where $`b,d`$
   are polynomials in one variable with $`d(t_\ell)\ne0`$.
   The polynomials may depend on the coefficient.
3. The endomorphism $`F_\ell(t_\ell)`$ is nonzero.

A product over distinct walls is a composition

$$
 A(z)=F_{\ell_m}(\ell_m(z))\cdots F_{\ell_1}(\ell_1(z)),
 \qquad \ell_i\ne\ell_j\quad(i\ne j).
 \tag{18.1}
$$

The empty product is the identity. In the following two lemmas
we use only the walls occurring in (18.1).

**Lemma 18.2.** Suppose $`p\in R`$ and that for every coefficient
$`c(z)`$ of $`A(z)`$ there are $`a,b\in R`$ with $`a(x)\ne0`$ and

$$
 a(z)c(z)=p(z)b(z)
 \tag{18.2}
$$

on a common set $`S`$ generic along $`u`$. For every wall $`\ell`$
occurring in (18.1), the restriction of $`p`$ to the affine
hyperplane $`H_\ell=\lbrace z:\ell(z)=t_\ell\rbrace`$ is nonzero.

**Proof.** The set

$$
 U=\bigcap_{i=1}^m\ell_i^{-1}
       (D_{\ell_i}\cup\lbrace t_{\ell_i}\rbrace)
$$

is generic along $`u`$. For every $`y\in\Omega`$, all but countably
many points $`x+ty`$ belong to $`U`$. Indeed a constant coordinate
has its prescribed value, and a nonconstant coordinate is
bijective in $`t`$. By Definition 18.1 every coefficient of $`A`$
satisfies $`d c=r`$ on $`U`$ for some $`d,r\in R`$ with $`d(x)\ne0`$.
Clearing the two denominators on $`S\cap U`$ gives the polynomial
identity $`ar=pbd`$ on $`\Omega`$, by Lemma 15.2.

Suppose $`p|_{H_\ell}=0`$. Choose $`y\in\ker\ell`$ such that
$`\ell_i(y)\ne0`$ for every $`\ell_i\ne\ell`$ occurring in the
product. This is possible since the forms have the same value
one on $`u`$, so that none of the other forms is proportional
to $`\ell`$. A vector space over an infinite field is not the
union of finitely many proper linear subspaces. When there
is only one factor one can take $`y=0`$.

On $`x+ty`$ the identity $`ar=pbd`$ gives $`ar=0`$, where $`a`$ is
nonzero at $`t=0`$. Hence $`r`$ vanishes on the line and $`c(x+ty)`$
vanishes off a countable set of $`t`$. Take a countable spanning
set for $`V`$ and, for each vector in this set, finitely many
linear forms separating the elements of a finite isotypic sum
containing that vector. The countable union of their exceptional
sets is countable. It follows that $`A(x+ty)=0`$ off a countable
set. Yet $`F_\ell(t_\ell)\ne0`$ and all other factors are bijective
off a countable set on this line. This contradiction proves the
lemma. $`\square`$

**Lemma 18.3.** In Lemma 18.2 one has $`p(x)\ne0`$.

**Proof.** Work in the local ring $`R_x`$ of polynomial functions
localized at the functions nonzero at $`x`$. Put
$`d_\ell=\ell-t_\ell`$. By Lemma 18.2, multiplication by $`d_\ell`$
on $`R_x/(p)`$ is injective. Indeed, after clearing denominators
it suffices to consider $`d_\ell f=pg`$ in $`R`$. Restriction to
$`H_\ell`$ gives $`g|_{H_\ell}=0`$, since $`p`$ has nonzero
restriction and the coordinate ring of the hyperplane is a
domain. Then $`d_\ell`$ divides $`g`$. To see this directly,
$`z\mapsto z-d_\ell(z)u`$ takes values in $`H_\ell`$ and

$$
 g(z)-g(z-d_\ell(z)u)
$$

is divisible by $`d_\ell(z)`$, first for constants and linear
forms and hence for all polynomials by addition and multiplication.
Cancelling $`d_\ell`$ in $`R`$ gives $`f\in(p)`$. Any nonzero
one-variable polynomial in $`\ell`$ is the product of a power of
$`d_\ell`$ and a unit of $`R_x`$. Thus multiplication by any product
of such polynomials is injective on $`R_x/(p)`$.

On each finite sum of isotypic components the inverse of each
factor has rational coefficients in the corresponding variable.
Indeed clear the finitely many denominators of its matrix and
use the adjugate. The determinant is not identically zero by
generic bijectivity. Thus a coefficient of the inverse product
can be cleared using a product of nonzero one-variable
polynomials in the respective $`\ell_i`$. Fix $`v,f`$ with
$`f(v)=1`$. Expand

$$
 f(A(z)^{-1}A(z)v)=1
$$

on a finite isotypic sum containing $`v`$. On the intersection of
$`S`$ with the sets of generic bijectivity this is an equality
of rational functions, since that intersection is Zariski
dense. By (18.2) clearing the inverse denominators gives
$`D\in pR_x`$ for a product $`D`$ of the preceding polynomials.
Multiplication by $`D`$ on $`R_x/(p)`$ is injective, so $`1\in pR_x`$.
This is equivalent to $`p(x)\ne0`$. $`\square`$

**Proposition 18.4 (nonvanishing of a reduced product).**
Let $`\pi_z,\delta_z`$ be two families of infinitesimal actions
on $`V`$ compatible with the compact action, with polynomial
coefficients for all words in the compact and infinitesimal
actions. Suppose that $`A(z)`$ of (18.1) intertwines these
actions on a set generic along $`u`$. Suppose that there exists
a nonzero morphism $`L:\pi_x\to\delta_x`$ with the following
properties.

$$
 \begin{gathered}
 \ker L\text{ is the greatest proper submodule of }\pi_x,\\
 \mathrm{im}L\text{ is the least nonzero submodule of }\delta_x,\\
 \mathrm{Hom}_{\mathfrak g,K}(\pi_x,\delta_x)=\mathbb C L.
 \end{gathered}
$$

Then $`A(x)\ne0`$.

**Proof.** Suppose $`A(x)=0`$. Take $`v_0,f_0`$ with
$`f_0(Lv_0)\ne0`$. The coefficient $`c_0(z)=f_0(A(z)v_0)`$
satisfies $`d(z)c_0(z)=p(z)`$ on the set $`U`$ in Lemma 18.2,
where $`d,p\in R`$, $`d(x)\ne0`$ and $`p(x)=0`$.
Intersect $`U`$ with the set of intertwining. Apply the
finite system in the proof of Proposition 15.4 with $`L`$ at
$`x`$ and $`A(z)`$ elsewhere. The derivation of (15.2) uses only
the intertwining identities and the three properties at $`x`$.
Injectivity away from $`x`$ is unnecessary for that identity.
It follows for every coefficient $`c`$ of $`A`$ that
$`q c=r c_0`$ for polynomials $`q,r`$ with $`q(x)\ne0`$. At $`x`$
this equality holds for the original family because both
sides are zero. Thus $`dq c=rp`$, contradicting Lemma 18.3.
$`\square`$

**Lemma 18.5 (induction through a wall).** Let $`Q,Q'`$ be
adjacent increasing chambers. Let $`L'`$ be the larger Levi
and $`B,B'`$ its opposite inner parabolics with Levi $`L`$.
Suppose the following conditions hold.

1. Both parabolics are inverse images of the respective inner
   parabolics under the same outer Levi projection. The Levi
   projections and the compact embeddings compose.
2. The character in the direct induction is the sum of the
   common outer character restricted to the inner parabolic
   and the inner character pulled back from $`L`$. The latter
   depends only on $`\ell(z)`$ as in Lemma 15.6. All characters
   define normalized induction for the corresponding pairs.
3. The inducing module is irreducible and admissible. The
   inner pair and line satisfy the grading, symmetric pair
   and stabilizer hypotheses of Theorem 12.6, and the inner
   source is finitely generated at $`\ell(x)`$.

Then there is a factor $`F_\ell`$ of Definition 18.1 for which
$`F_\ell(\ell(z))`$ intertwines the two inductions on a set
generic along $`u`$, and its specialization intertwines at $`x`$.

**Proof.** Write $`r_A:\mathfrak a'\to\mathfrak l'`$ for the
outer projection, where $`\mathfrak a'`$ denotes the Lie
algebra of the outer parabolic, and write $`t_A`$ for its
Levi section. For $`X`$ in the inverse image of
$`\mathfrak b=\mathrm{Lie}(B)_{\mathbb C}`$, put
$`Y=r_A X\in\mathfrak b`$. Decompose

$$
 X=(X-t_A Y)+t_A Y.
$$

This identifies the kernel of the composite projection
with $`\ker r_A\oplus\ker r_B`$ as a vector space. The first
summand is invariant and the quotient has the adjoint action
through $`\mathfrak b`$. Additivity of trace gives precisely
the two modular half traces in normalized induction. The
same argument applies to $`B'`$. Transitivity of compact
induction and the evaluation law now realize both direct
inductions in stages, with evaluations independent of $`z`$.

By Theorem 12.6 choose a regular inner family $`T(t)`$ with
nonzero value at $`t_\ell`$. Off a countable set it is injective
by generic simplicity and the nonzero numerator of one
coefficient. On compact sections induce $`T(t)`$ by applying
it to the value at every compact point. If $`r,s`$ denote the
outer evaluations, the resulting operator is uniquely
characterized by $`sF_\ell(t)=T(t)r`$ and compact equivariance.
In particular it depends on $`t`$ alone. The common outer
character cancels from the intertwining identity.
Surjectivity of $`r`$ shows $`F_\ell(t_\ell)\ne0`$ and separation
by the translates of $`r`$ gives injectivity whenever $`T(t)`$
is injective. Admissibility then gives bijectivity on each
finite isotypic sum, and hence on $`V`$. Finally on each such
sum translates of $`s`$ followed by linear forms span the dual.
The evaluation identity therefore gives the required
coefficient regularity. $`\square`$

**Theorem 18.6 (standard operators).** Let the relative
chambers be as in Section 16, with initial chamber $`P`$ and
terminal chamber $`\bar P`$. Suppose each chamber is provided
with a parabolic splitting for the common Levi pair, and
that each admits an opposite, with $`P,\bar P`$ opposite to
one another. Let $`E`$ be an irreducible admissible Levi
module and $`\nu_z`$ an affine family of compatible characters.
Suppose that the following conditions hold.

1. The initial parabolic admits the grading line of
   Corollary 15.5 along $`u`$, with the symmetric pair and
   stabilizer conditions of Sections 9 and 10.
   There is a map $`j:X_J\to\Omega`$ with $`j(\xi)=u`$ and
   a complex-linear wall form $`\ell_h`$ for each $`h`$ of
   Definition 16.1 satisfying $`\ell_h(j(y))=h(y)`$.
2. For every increasing adjacent pair the hypotheses of
   Lemma 18.5 hold with its separating wall form.
3. The initial induction at $`x`$ is finitely generated, and
   the ordinary exponent hypotheses of Theorem 17.7 hold
   for this induction and the contragredient of its opposite.

Then the normalized inductions on regular compact sections
admit operators

$$
 D(R,Q):I_Q(E,\nu_x)\longrightarrow I_R(E,\nu_x)
 \qquad (Q\preceq R)
$$

with the following properties.

* Each $`D(R,Q)`$ is nonzero and spans the line of all regular
  specializations along $`u`$ on its interval.
* $`D(Q,Q)=1`$ and $`D(U,Q)=D(U,R)D(R,Q)`$ whenever
  $`Q\preceq R\preceq U`$. All these values are simultaneous
  regular specializations of a single rational cocycle.
* The formula of Corollary 16.3 holds for every admissible
  length-additive Weyl product.
* $`D(\bar P,P)`$ spans the whole space of morphisms between
  the extreme modules. Its kernel contains every proper
  submodule of the source. Its image is irreducible and is
  contained in every nonzero submodule of the target. Both
  the source and this image are Harish-Chandra modules. For
  each simple quotient $`q:I_P(E,\nu_x)\twoheadrightarrow S`$
  there is a unique isomorphism
  $`\varphi:S\to\mathrm{im}D(\bar P,P)`$ with
  $`\varphi q=D(\bar P,P)`$, with codomain restricted to the
  image.

**Proof.** Restriction to $`j(X_J)`$ proves that the complex
wall forms are distinct, with common value one on $`u`$.
For example on $`\Omega=\mathbb C\otimes_{\mathbb R}X_J`$
one can take $`j(y)=1\otimes y`$ and
$`\ell_h(c\otimes y)=ch(y)`$.

The compact realization theorem gives all the actions on
the same space of regular sections. Admissibility follows
from compact restriction. The space is countably spanned
because $`E`$ is countably spanned and the coordinate ring
of $`K`$ is a finitely generated algebra. The actions have
polynomial word coefficients, and generic simplicity holds
in every chamber on every translate of the grading line,
as in Corollary 15.5. The first assertion of Theorem 17.10
provides a nonzero map between the two ends. By Theorem 17.7
it satisfies all three hypotheses of Proposition 18.4.

Every increasing interval admits a gallery crossing its
separating walls once each. Compose the factors of Lemma
18.5 along such a gallery. The result is a regular
specialization, since the intersection of finitely many
sets generic along $`u`$ remains generic along $`u`$ and
composition involves finite sums on each compact type.
For a complete gallery Proposition 18.4 proves nonvanishing.
Extend any shorter gallery at both ends to a complete one.
The sets of walls in its three successive segments are
disjoint. A zero value on the middle segment would make
the complete product zero.

Choose nonzero gallery values $`F_Q`$ from $`P`$ to every $`Q`$.
On $`Q\preceq R`$ choose any gallery value $`B`$.
The nonzero product $`BF_Q`$ is proportional to $`F_R`$
by uniqueness of the regular line, as in Lemma 12.4.
There is therefore a unique multiple $`D(R,Q)`$ of $`B`$
satisfying $`D(R,Q)F_Q=F_R`$. This equality gives the
identity and the composition law by the same uniqueness.
The construction of the common rational cocycle in the
proof of Theorem 15.7 applies verbatim. Corollary 16.3 gives
the Weyl formula. Finally apply Theorem 17.7 to the nonzero
long value. The equality of kernels of any two simple
quotients gives the asserted unique isomorphism. $`\square`$

**Remark 18.7.** For a standard module in the sense of
Definition 1.1 in the strict positive chamber, the image
in Theorem 18.6 is the Langlands quotient. The factorization
argument uses no hypothesis on the ordinary exponents of
an intermediate induced module. The ordinary exponent
hypotheses at the two extreme modules are substantive.
The existence of the relevant splittings for the given
group, the finite generation of the specified inductions
and the verification of those exponent hypotheses must be
justified when applying the theorem. The family produced
here has rational coefficients on compact types. Its scalar
relative to an integral normalized by fixed Haar measures
is a separate question.

## 19. The ordinary tempered criterion on the inducing representations

We give a sufficient condition for the two exponent estimates in
Theorem 18.6. The only temperedness tests concern the inducing
representations. We specify separately the assertion about the
Bruhat filtration that enters the argument.

Let $`\Phi`$ be the reduced system of indivisible positive and
negative restricted roots, with positive system $`\Phi^+`$,
simple system $`\Delta`$, and Weyl group $`W`$. Write $`X`$ for the
real root space, $`X^*`$ for its dual, $`J\subset\Delta`$ for the
Levi simple roots, and $`\Phi_M^+=\Phi^+\cap\mathbb R J`$.
The multiplicities $`m_\alpha`$ are $`W`$-invariant. In the
nonreduced case the multiplicity used in a sum of roots is
$`\dim\mathfrak g_\alpha+2\dim\mathfrak g_{2\alpha}`$.
Set

$$
 \rho_m=\tfrac12\sum_{\alpha\in\Phi^+}m_\alpha\alpha,\qquad
 \rho_M=\tfrac12\sum_{\alpha\in\Phi_M^+}m_\alpha\alpha,\qquad
 d_w=\sum_{\alpha>0,\space w^{-1}\alpha<0}m_\alpha\alpha .
$$

Take $`\xi\in X`$ and $`\ell\in X^*`$ dominant, with
$`\langle\xi,\alpha^\vee\rangle=\ell(\alpha)=0`$ for
$`\alpha\in J`$ and both evaluations strictly positive for
$`\alpha\in\Delta\setminus J`$. The split central direction of
the ambient group is irrelevant to these root evaluations.

**Lemma 19.1.** For every $`w\in W`$ one has $`\rho_m-w\rho_m=d_w`$.
Suppose that $`w\Phi_M^+\subset\Phi^+`$ and
$`\beta=\sum_{\alpha>0}b_\alpha\alpha`$ with $`b_\alpha\in\mathbb N`$.
If $`w=1`$, require $`b_\alpha>0`$ for at least one
$`\alpha\notin\Phi_M^+`$. Then for every $`\mu\in\mathbb C`$ with
$`\mathrm{Re}\mu\le-\ell(w\rho_M)`$ one has

$$
 \mathrm{Re}\mu+\ell\bigl(w(\xi-\rho_m+\rho_M)\bigr)
       -\ell(d_w)-\ell(\beta)<\ell(\xi-\rho_m).
$$

**Proof.** In $`w\rho_m`$, the coefficient contributed by a
positive root $`\alpha`$ is $`m_\alpha/2`$ or $`-m_\alpha/2`$
according to the sign of $`w^{-1}\alpha`$. This proves the
identity. The left side of the inequality is consequently at
most $`\ell(w\xi)-\ell(\rho_m)-\ell(\beta)`$. By Lemma 5.1,
$`\ell(w\xi)<\ell(\xi)`$ for $`w\ne1`$. For $`w=1`$, a positive root
outside the Levi contains a simple root outside $`J`$ with
positive coefficient. Hence $`\ell(\beta)>0`$ in that case.
This proves the assertion. $`\square`$

**Definition 19.2.** Let $`F`$ be a complex vector space with a
commuting family of operators $`H_y`$, $`y\in X^*`$. Let $`N`$ be a
set of operators of finite-dimensional span such that for each
$`Y\in N`$ there are $`\gamma_Y\in\Phi_M^+`$ and $`r_Y>0`$ with

$$
 [H_y,Y]=r_Y y(\gamma_Y)Y \qquad(y\in X^*).
$$

Write $`N^kF`$ for the span of the images of products of $`k`$
of these operators, with $`N^0F=F`$. Assume $`F/NF`$ is finite
dimensional. Write

$$
 \mathcal T_N(F)=\bigcup_{k\ge0}(N^kF)^\perp\subset F^*
$$

for the union of annihilators in the full algebraic dual.
The **ordinary tempered exponent criterion** for $`F`$ is the
following condition. For every nonzero $`f\in(NF)^\perp`$
and every function $`\eta:X^*\to\mathbb C`$ satisfying
$`fH_y=\eta(y)f`$ for all $`y`$, there are real numbers
$`c_\alpha\ge0`$ for $`\alpha\in J`$ such that

$$
 \mathrm{Re}\eta(y)=y(\rho_M)+
             \sum_{\alpha\in J}c_\alpha y(\alpha)
             \qquad(y\in X^*).
$$

Here the split action is the one before the inducing twist.
The half sum is included because the coinvariants are
unnormalized. The factors $`r_Y`$ allow doubled restricted
roots.

**Lemma 19.3.** For each $`y\in X^*`$ the space
$`\mathcal T_N(F)`$ is spanned by generalized eigenvectors
of $`-H_y^t`$. Suppose $`F`$ satisfies Definition 19.2 and
$`w\Phi_M^+\subset\Phi^+`$. Put $`y=\ell\circ w`$. Then every
generalized eigenvalue $`\mu`$ of $`-H_y^t`$ on
$`\mathcal T_N(F)`$ satisfies
$`\mathrm{Re}\mu\le-\ell(w\rho_M)`$.

**Proof.** Each $`H_y`$ preserves every $`N^kF`$ by the commutator
identity. The annihilators $`V_k=(N^kF)^\perp`$ are finite
dimensional. Indeed $`V_1=(F/NF)^*`$ is finite dimensional,
and the map

$$
 V_{k+1}\longrightarrow
 \mathrm{Hom}_{\mathbb C}(\mathrm{span}N,V_k),
 \qquad f\longmapsto (Y\longmapsto fY)
$$

has kernel $`V_1`$. Induction on $`k`$ proves the claim. Applying
the generalized eigenspace decomposition in each $`V_k`$ proves
the spanning assertion.

Let $`f\in V_k`$ be a nonzero generalized eigenvector of
$`C=-H_y^t`$ of weight $`\mu`$. If $`f`$ does not annihilate $`NF`$,
choose $`Y\in N`$ with $`fY\ne0`$. Then $`fY\in V_{k-1}`$ and

$$
 (C-\mu-r_Y y(\gamma_Y))(fY)=((C-\mu)f)Y.
$$

Thus $`fY`$ has generalized weight $`\mu+r_Y y(\gamma_Y)`$.
The increment is nonnegative since $`w\gamma_Y`$ is positive.
Repeating this operation gives a nonzero generalized
eigenvector in $`V_1`$ of weight $`\mu'\in\mu+\mathbb R_{\ge0}`$.
Applying the last nonzero power of $`C-\mu'`$ gives an
eigenvector there.

The $`\mu'`$-eigenspace of $`C`$ in $`V_1`$ is stable under every
$`H_z^t`$. A nonzero invariant subspace of least dimension in
that eigenspace consists of common eigenvectors, since each
operator has an eigenvalue on it and its corresponding
eigenspace is invariant under all the others. For a common
eigenvector we have $`\eta(y)=-\mu'`$. The criterion gives

$$
 \mathrm{Re}\mu\le\mathrm{Re}\mu'
 =-y(\rho_M)-\sum_{\alpha\in J}c_\alpha y(\alpha)
 \le-\ell(w\rho_M),
$$

as required. $`\square`$

**Definition 19.4 (the required Bruhat expansion).** Let
$`D`$ be a normalized induction from $`F`$ with grading operator
$`A`$, $`q:D\to F`$ evaluation at the identity, and
$`B=-A^t`$ on $`D^*`$. Use the minimal nilradical
$`\mathfrak n_0`$ of Section 5 and let $`N`$ consist of the
actions of positive minimal Levi root vectors on $`F`$.
We require a finite increasing sequence of $`B`$-stable
subspaces $`L_0,\ldots,L_s`$ of $`D^*`$ satisfying

$$
 J^*_{\mathfrak n_0}(D)\subset L_s,\qquad
 L_0\subset(\ker q)^\perp.
$$

For every $`i<s`$, the image of $`L_{i+1}`$ in $`D^*/L_i`$ is
to be contained in the sum of the images of linear maps
$`j:\mathcal T_N(F)\to D^*/L_i`$ with the following property.
For some $`w,\beta`$ as in Lemma 19.1 and some $`\delta\in\mathbb C`$,

$$
 Bj-j(-H_{\ell\circ w}^t)=\delta j,\qquad
 \mathrm{Re}\delta=\ell\bigl(w(\xi-\rho_m+\rho_M)\bigr)
                         -\ell(d_w)-\ell(\beta).
$$

Here $`B`$ also denotes the induced operator on the quotient.
Equivalently one may choose a linear lift of $`j`$ to $`D^*`$
and extend it linearly to $`F^*`$, imposing the displayed
identity modulo $`L_i`$ only on $`\mathcal T_N(F)`$.

**Proposition 19.5.** Assume the ordinary tempered criterion
of Definition 19.2 and the expansion of Definition 19.4.
Suppose $`D/\mathfrak nD`$ is a Harish-Chandra module for the
Levi and is separated for the minimal Levi nilradical. For
each $`\chi`$ with $`\mathrm{Re}\chi=\ell(\rho_m-\xi)`$
there is a polynomial $`p`$ with

$$
 p(\chi-t)\ne0\quad(t\ge0),\qquad
 p(A)\ker q\subset\mathfrak nD.
$$

**Proof.** For a map $`j`$ appearing in Definition 19.4 put
$`C=-H_{\ell\circ w}^t`$. For every $`k\ge0`$ and every $`\mu`$
the relation there gives

$$
 (B-\delta-\mu)^k j f=j(C-\mu)^k f.
$$

By Lemma 19.3 the image of $`j`$ is spanned by generalized
eigenvectors, with weights $`\delta+\mu`$ satisfying the strict
bound $`\mathrm{Re}(\delta+\mu)<-\mathrm{Re}\chi`$
by Lemma 19.1. A sum of generalized weight spaces with these
weights has the same property on any invariant subspace.
Indeed every vector is a finite sum of generalized weight
vectors. For the finitely many distinct weights in that sum,
the Chinese remainder theorem applied to powers of the
corresponding linear factors recovers each summand by a
polynomial in $`B`$. Thus the assertion applies also to
$`L_{i+1}/L_i`$.

Evaluation intertwines the Levi actions, so $`\ker q`$ is
$`A`$-stable. The proof of Proposition 5.3 applies to
$`L_0,\ldots,L_s`$, since it needs the last term only to contain
the separating forms. This gives $`p`$ as asserted. $`\square`$

**Theorem 19.6.** In Theorem 18.6 retain the hypotheses on
the parabolics, characters, compact induction, wall Levi
subgroups, and finite generation. Replace the ordinary
exponent hypotheses at the two ends as follows.

1. At the parameter $`x`$, put $`\nu=\nu_x`$. The grading $`a`$
   acts on $`E`$ by $`\omega`$ with $`\mathrm{Re}\omega=0`$,
   $`\mathrm{Re}\nu(a)=\ell(\xi)`$, and
   $`\mathrm{Re}\rho_P(a)=\ell(\rho_m)`$.
2. Apply the hypotheses of Proposition 19.5 to the two pairs

   $$
   (F,D)=
   (E^\vee,I_P(E^\vee,-\nu)),\qquad
   (E,I_{\bar P}(E,\nu)).
   $$

   In the second pair use the opposite grading $`-a`$ and the
   opposite minimal positive system. Identify its roots
   with the original abstract system by negation. Under
   this identification the same $`\xi,\ell`$ occur in the
   two applications.
3. Assume the hypotheses of Proposition 17.5 for the
   submodules of $`I_P(E,\nu)`$ and of $`I_{\bar P}(E^\vee,-\nu)`$,
   with the roles of the parabolics interchanged in the
   second application.

Then all the conclusions of Theorem 18.6 hold. In particular
one and the same nonzero long intertwining operator has the
Langlands quotient as its image and satisfies every admissible
reduced Weyl factorization.

**Proof.** The distinguished grading eigenvalues are

$$
 \rho_P(a)-\nu(a)-\omega,\qquad
 \rho_{\bar P}(-a)-(-\nu)(-a)-\omega .
$$

They agree because $`\rho_{\bar P}=-\rho_P`$ on the Levi.
Their real part is $`\ell(\rho_m-\xi)`$. Proposition 19.5
gives both polynomial bounds. In the second bound the
inducing module of the twice dualized induction is
$`E^{\vee\vee}`$. Evaluation $`v\mapsto(f\mapsto f(v))`$
is an isomorphism $`E\to E^{\vee\vee}`$, by finite multiplicity
on every compact type. The two negative signs in the
infinitesimal dual actions cancel. Applying induction to
this isomorphism identifies the evaluation kernels and
preserves the grading and the nilradical action. Hence the
second bound also holds on the required bidual induction.
Proposition 17.5 gives both ordinary comparisons. Theorem
18.6 proves the result. $`\square`$

**Remark 19.7.** Definition 19.4 asserts a generation
property of the filtration. It does not follow merely from
a bound on a list of infinitesimal characters. The formation
of that filtration for real groups and the existence of the
pairings in Proposition 17.5 are separate mathematical inputs.
Section 5 describes the relevant literature and its scope.

## 20. Comparison with a prescribed normalization

Fix the compact realizations of Section 18. As in Section 15
let $`x\in\Omega`$ be the parameter and $`u`$ the direction of
generic simplicity. Write $`V_Q`$ for the space of compact
sections in chamber $`Q`$, and $`\pi_Q(z)`$ for the action at
$`z\in\Omega`$. We may identify all $`V_Q`$ as $`K`$-modules.

**Lemma 20.1.** Let $`Q\preceq R`$, and let $`T:V_Q\to V_R`$
be a nonzero regular specialization along $`u`$ at $`x`$.
Suppose $`B(t):V_Q\to V_R`$ is $`K`$-equivariant and intertwines
$`\pi_Q(x+tu)`$ and $`\pi_R(x+tu)`$ for all $`t`$ in a neighborhood
of zero. Let $`U`$ be a morphism at $`x`$ with

$$
 \lim_{t\to0} f(B(t)v)=f(Uv)
 \qquad(v\in V_Q,\space f\in V_R^*).
$$

Then there is a unique $`c\in\mathbb C`$ with $`U=cT`$.

**Proof.** Let $`A(z)`$ represent the regular specialization
on a set $`S`$ generic along $`u`$. Intersect $`S`$ with the two
sets of simplicity. The resulting set is still generic
along $`u`$, so zero is a limit point of its inverse image
under $`t\mapsto x+tu`$. On this inverse image each coefficient
of $`A(x+tu)`$ converges to the corresponding coefficient of
$`T`$. Indeed its numerator and denominator restrict to
polynomials in $`t`$ with denominator nonzero at zero.

By simplicity and the scalar endomorphism theorem, all
two-by-two minors formed from the coefficients of $`B(t)`$
and $`A(x+tu)`$ vanish there for small $`t`$. Passing to the
limit yields

$$
 f(Uv)h(Tw)=f(Tv)h(Uw)
 \qquad(v,w\in V_Q,\space f,h\in V_R^*).
$$

Choose $`w,h`$ with $`h(Tw)\ne0`$. The equality for every
$`v,f`$ gives $`U=h(Uw)T/h(Tw)`$. Since $`T\ne0`$, the scalar is
unique. $`\square`$

**Theorem 20.2.** Let $`D(R,Q)`$ be the system of Theorem 18.6.
Suppose a morphism $`B(R,Q)`$ on every increasing interval
is a limit as in Lemma 20.1, and suppose

$$
 B(\bar P,P)\ne0,\qquad
 B(R,P)=B(R,Q)B(Q,P) \qquad (P\preceq Q\preceq R).
$$

There are uniquely determined nonzero constants $`c_Q`$,
with $`c_P=1`$, such that

$$
 B(R,Q)=\frac{c_R}{c_Q}D(R,Q).
$$

In particular the $`B(R,Q)`$ satisfy all the product
identities of Theorem 18.6, are simultaneous regular
specializations of a rational cocycle, and give the same
Langlands quotient as a submodule of the opposite induction.

**Proof.** Taking $`R=\bar P`$ shows $`B(Q,P)\ne0`$ for every $`Q`$.
By Lemma 20.1 define $`c_Q`$ by $`B(Q,P)=c_QD(Q,P)`$, and
write $`B(R,Q)=dD(R,Q)`$. The two product identities give

$$
 c_RD(R,P)=dc_QD(R,P).
$$

As $`D(R,P)\ne0`$, we obtain $`d=c_R/c_Q`$ and in particular
$`c_P=1`$. The formula gives all the remaining products by
cancellation. Multiplying each member $`A(R,Q;z)`$ of the
rational cocycle of Theorem 18.6 by the constant $`c_R/c_Q`$
gives the required cocycle. The nonzero multiple at the
two ends preserves both kernel and image. $`\square`$

**Remark 20.3.** In applying this comparison to a convergent
integral, continuity on each compact type suffices. The
$`K`$-span of $`v`$ is finite dimensional and all its images
lie in a fixed finite sum of finite-dimensional isotypic
spaces. Thus only finitely many matrix coefficients enter
the assertion for $`v`$. The theorem compares values at $`x`$.
It does not assert that the unnormalized integral as a
function of the inducing parameter is rational, nor does
it determine a Haar measure or a meromorphic scalar factor.

## 21. Reduction of the image theorem to minimal Jacquet modules

The following argument removes both the Harish-Chandra hypothesis
on ordinary restriction to a larger Levi and the separation
hypothesis on that restriction in Theorem 19.6. The perturbation
below is a perturbation of a grading element. The inducing
parameter is fixed throughout.

**Lemma 21.1 (comparison on a face).** Let $`A,B`$ be commuting
endomorphisms of a finite-dimensional complex vector space $`F`$,
and $`C,D`$ commuting endomorphisms of a finite-dimensional
complex vector space $`G`$. For every real $`t>0`$, suppose that
for each eigenvalue $`\lambda`$ of $`A+tB`$ there is an eigenvalue
of $`C+tD`$ in $`\lambda-\mathbb R_{\ge0}`$. Then this assertion
also holds for $`t=0`$.

**Proof.** Let $`\chi`$ be an eigenvalue of $`A`$. A simultaneous
eigenform of $`A,B`$ exists with respective weights $`\chi,\delta`$
for some $`\delta`$. Indeed $`B^t`$ preserves the nonzero
$`\chi`$-eigenspace of $`A^t`$. Thus $`\chi+t\delta`$ occurs for
every $`t`$. If $`\lambda`$ is an eigenvalue of $`C+tD`$, its
transpose eigenspace is stable under $`C^t,D^t`$. Choosing
a common eigenform there gives a simultaneous weight
$`(\mu,\eta)`$ with $`\mu+t\eta=\lambda`$.

The set of simultaneous weights is finite. For each pair, the
condition

$$
 \mu+t\eta\in\chi+t\delta-\mathbb R_{\ge0}
$$

defines a closed subset of $`\mathbb R`$. Indeed the imaginary
part of the difference vanishes and the real part is
nonnegative when the difference is taken in the order
$`\chi+t\delta-(\mu+t\eta)`$. The finite union of these closed
sets contains $`(0,\infty)`$, hence also zero. This gives the
required eigenvalue. $`\square`$

**Definition 21.2.** Let $`\mathfrak u`$ and $`\bar{\mathfrak u}`$
be opposite minimal nilradicals, with
$`\mathfrak u=\mathfrak n+\mathfrak n_M`$ and
$`\bar{\mathfrak u}=\bar{\mathfrak n}+\bar{\mathfrak n}_M`$.
Here $`\mathfrak n_M,\bar{\mathfrak n}_M`$ are the corresponding
minimal nilradicals in the Levi. Let $`a`$ be the grading for
$`P`$. A **positive perturbation** is an element $`b`$ commuting
with $`a`$, such that $`\mathfrak u`$ has a spanning set of
simultaneous root vectors with nonnegative $`a`$-weights and
positive $`b`$-weights, and $`\bar{\mathfrak u}`$ has the analogous
property for $`-a,-b`$. All these weights are real. Put
$`a_t=a+tb`$.

We say that $`V`$ admits the **minimal pairings** in this
direction if for some positive perturbation and each
$`(\mathfrak g,K)`$-submodule $`C\subset V`$ the ordinary spaces

$$
 C/\bar{\mathfrak u}C,\qquad C^\vee/\mathfrak uC^\vee
$$

are finite dimensional, and for each $`t>0`$ there is a pairing
as in Corollary 17.3 on the two locally finite completions for
$`-a_t,a_t`$, respectively.

**Proposition 21.3.** Suppose $`V`$ admits the minimal pairings.
If $`-a`$ on $`C/\bar{\mathfrak u}C`$ has an eigenform at $`\chi`$,
then $`a`$ on $`C^\vee/\mathfrak uC^\vee`$ has an eigenform at
some point of $`\chi-\mathbb R_{\ge0}`$.

**Proof.** The two operators on each quotient commute since
$`[a,b]=0`$. The filtrations defined by products of root operators
are unchanged upon replacing any set of generators by another
with the same linear span. For $`t>0`$, the two sets of weights
are strictly positive on their respective generators, and
Cayley–Hamilton gives the polynomials on both first quotients.
Apply Corollary 17.3 to obtain the assertion for each $`t>0`$.
Apply Lemma 21.1 to the resulting comparisons. The pullback to
$`V^\vee`$ of the nonzero eigenform on the second side is nonzero,
since restriction to $`C`$ is onto. It annihilates both
$`\mathfrak uV^\vee`$ and $`C^\perp\cap V^\vee`$. $`\square`$

**Lemma 21.4.** Let $`D,q,A,\chi`$ be as in Proposition 19.5,
assuming only the ordinary tempered criterion and the Bruhat
expansion of Definitions 19.2 and 19.4. Each eigenform for $`A`$
on $`D/\mathfrak uD`$ with weight in $`\chi-\mathbb R_{\ge0}`$
factors through evaluation $`q:D\to F`$.

**Proof.** View the eigenform $`f`$ as an element of $`D^*`$.
It belongs to $`J^*_{\mathfrak u}(D)`$ since it annihilates
$`\mathfrak uD`$. By Lemmas 19.1 and 19.3 the successive
Bruhat quotients have the strict bound in Proposition 19.5.
The individual polynomial argument in Proposition 5.3 gives
a polynomial $`p_f`$ nonzero on the lower ray with
$`f(p_f(A)v)=0`$ for all $`v\in\ker q`$. If $`fA=(\chi-r)f`$,
$`r\ge0`$, this says $`p_f(\chi-r)f(v)=0`$. Thus $`f`$ annihilates
$`\ker q`$. No passage to a common annihilator is needed.
$`\square`$

**Theorem 21.5 (standard operators from minimal Jacquet modules).**
Retain the hypotheses on the induction, relative chambers,
grading line, finite generation, and induction in stages of
Theorem 18.6, together with the grading equalities of
Theorem 19.6(1). In place of its restrictions and pairings
for the larger parabolics assume the following.

* The modules $`E^\vee,E`$ have nonzero finite-dimensional
  quotients by $`\mathfrak n_M,\bar{\mathfrak n}_M`$,
  respectively, and satisfy the ordinary tempered criterion
  of Definition 19.2 in those positive systems.
* The two inductions $`D=I_P(E^\vee,-\nu)`$ and
  $`O=I_{\bar P}(E,\nu)`$ admit the minimal Bruhat expansions
  of Definition 19.4, with the two choices of positive system
  in Theorem 19.6(2).
* The modules $`V=I_P(E,\nu)`$ and $`I_{\bar P}(E^\vee,-\nu)`$
  admit the minimal pairings of Definition 21.2, interchanging
  the two nilradicals and negating $`a`$ in the second case.

Then all the conclusions of Theorem 18.6 hold. In particular
the long operator is nonzero, its image is the irreducible
Langlands quotient, and its factorizations along all admissible
length-additive Weyl products agree in a simultaneous
normalization.

**Proof.** We first prove

$$
 \mathrm{Hom}_{\mathfrak g,K}(C,O)=0
 \qquad(C\subsetneq V).
$$

A nonzero map would evaluate onto $`E`$, since evaluation has
separating translates and $`E`$ is irreducible. Both the
inducing character and the half trace vanish on the Levi
root spaces. Indeed a root vector $`Y`$ of weight $`\alpha\ne0`$
equals $`[Z,Y]/\alpha(Z)`$ for any $`Z`$ with $`\alpha(Z)\ne0`$.
It follows that composing evaluation with a nonzero form on
$`E/\bar{\mathfrak n}_M E`$ gives a nonzero eigenform for $`-a`$
on $`C/\bar{\mathfrak u}C`$ of weight

$$
 \nu(-a)+\rho_{\bar P}(-a)-\omega
       =\rho_P(a)-\nu(a)-\omega=\chi.
$$

Proposition 21.3 gives an ordinary eigenform on
$`V^\vee/\mathfrak u V^\vee`$ at a point of
$`\chi-\mathbb R_{\ge0}`$ annihilating $`C^\perp\cap V^\vee`$.
Transport this form to $`D`$ by the contragredient isomorphism.
Lemma 21.4 shows that it kills the kernel of evaluation.
The transported annihilator is a nonzero submodule and
hence evaluates onto $`E^\vee`$. The form therefore vanishes on
all of $`D`$, a contradiction.

Interchange the parabolics and apply the same argument to
$`O^\vee`$. The grading $`-a`$ on $`E^\vee`$ acts by $`\omega`$.
Passing from $`O`$ to induction from $`E^{\vee\vee}`$ preserves
the factorization of eigenforms through evaluation, by
naturality of the bidual isomorphism as in Theorem 19.6.
We obtain

$$
 \mathrm{Hom}_{\mathfrak g,K}(C',V^\vee)=0
 \qquad(C'\subsetneq O^\vee).
$$

The first part of Theorem 17.10 gives a nonzero morphism
$`T:V\to O`$. The two vanishings, applied to $`T`$ and $`T^\vee`$,
give the greatest proper kernel, least nonzero image, and
scalar uniqueness as in Theorem 17.7. The proof of Theorem
18.6 now applies, since it uses the exponent conditions
only to obtain these three facts. $`\square`$

**Remark 21.6.** The finite dimensionality and nonvanishing
conditions on minimal coinvariants have classical algebraic
sources. For a Harish-Chandra module finite generation over
the enveloping algebra of a minimal nilradical follows from
Osborne's lemma. Finite generation gives finite dimensionality
of the first quotient. For the separation argument one uses
also a compatible filtration good for the nilradical and a
strictly positive rational grading. See
[Gourevitch–Sahi, §2.6, Corollary 2.6.4](https://sites.math.rutgers.edu/~sahi/Reprints/14GenGrWhit.pdf#page=8)
for the filtration statement in their setting and
[Ginzburg, Theorem 1.2.14 and Remark 1.2.15](https://math.berkeley.edu/~nadler/ginzburg.dmodules.pdf#page=11)
for Gabber's separation theorem. If the first quotient of a
nonzero module were zero, every positive power of the
nilradical would have full image, contrary to separation.
This use of separation concerns the inducing representations.
The proof of Theorem 21.5 does not require separation of the
ordinary restriction of the induced modules.

## 22. Independence of the regular grading and the simple quotient

**Lemma 22.1.** Let $`V`$ be a complex vector space, $`N`$ a set
of endomorphisms spanning a finite-dimensional space, and
$`A\in\mathrm{End}(V)`$. Suppose $`V/NV`$ is finite
dimensional and there is a finite set $`S\subset\mathbb R_{>0}`$
such that for each $`Y\in N`$ one has $`[A,Y]=cY`$ for some
$`c\in S`$. On the completion

$$
 \widehat V_N=\varprojlim_j V/N^j V
$$

every nonzero polynomial $`d`$ has finite-dimensional kernel
$`\ker d(\widehat A)`$.

**Proof.** The commutation relation implies that $`A`$ preserves
$`N^j V`$ for every $`j`$. Let $`p_0`$ be a nonzero annihilating
polynomial on $`V/NV`$. Choose $`b\in\mathbb R`$ below the real
parts of its roots and $`\epsilon>0`$ with $`c\ge\epsilon`$
for every $`c\in S`$. Set

$$
 p_{j+1}(X)=\prod_{c\in S}p_j(X-c).
$$

Then $`p_j(A)N^j V\subseteq N^{j+1} V`$. Indeed, for a
generator $`Y`$ of weight $`c`$,
$`p_j(A-c)Y=Yp_j(A)`$. This proves the induction step because
the other polynomial factors preserve $`N^{j+2} V`$. The
roots of $`p_j`$ have real part at least $`b+j\epsilon`$.
Consequently one may choose $`m`$ with $`(d,p_j)=1`$ for $`j\ge m`$.

Consider $`v\in\ker d(\widehat A)`$ with zero component modulo
$`N^m V`$. If its component modulo $`N^j V`$ vanishes for $`j\ge m`$,
then the component modulo $`N^{j+1} V`$ lies in $`N^j V/N^{j+1} V`$.
It is killed by both $`p_j`$ and $`d`$, hence vanishes by Bézout's
identity. Compatibility takes care of the components of order
less than $`m`$. Thus the kernel injects into $`V/N^m V`$. This
quotient is finite dimensional since every layer $`N^j V/N^{j+1} V`$
is a quotient of $`(\mathrm{span}N)^{\otimes j}\otimes(V/NV)`$.
$`\square`$

**Proposition 22.2.** Let $`V`$ be a module for the finite-dimensional
complex Lie algebra $`\mathfrak g`$ and let $`L\subset\mathfrak g`$
satisfy $`\dim V/LV<\infty`$. Suppose $`b,c\in\mathfrak g`$
commute and every $`Y\in L`$ is a simultaneous eigenvector of
$`\mathrm{ad}b,\mathrm{ad}c`$ with strictly positive
real eigenvalues. Then the locally $`b`$-finite and locally
$`c`$-finite parts of $`\widehat V_L`$ coincide.

**Proof.** The two endomorphisms act on the completion and
commute there. In the Lie algebra each has only finitely
many eigenvalues. By Lemma 22.1 every kernel of a nonzero
polynomial in $`\widehat b`$ is finite dimensional. It is
$`\widehat c`$-stable. Hence it consists of locally $`c`$-finite
vectors. Taking the union and interchanging $`b,c`$ proves the
assertion. $`\square`$

**Corollary 22.3.** In Definition 21.2 it suffices to have
a single bilinear pairing on the locally $`-b`$-finite and
$`b`$-finite parts of the two completions, nondegenerate in
the first argument and satisfying

$$
 L(-a u,v)=L(u,a v),\qquad L(-b u,v)=L(u,b v).
$$

**Proof.** Commutation implies that $`a`$ preserves every
polynomial kernel for $`b`$. Thus both equalities make sense.
By Proposition 22.2 the two spaces remain fixed on replacing
$`b`$ by $`a+tb`$ for any real $`t>0`$. Adding $`t`$ times the second
equality to the first gives precisely the required identity
for $`a+tb`$. $`\square`$

**Theorem 22.4 (finite generation at the initial chamber).**
Keep the initial induction $`V`$, its restricted dual
$`D=I_P(E^\vee,-\nu)`$, and the minimal nilradicals of
Theorem 21.5. Assume only the following conditions in addition
to the parabolic and character compatibilities and the
irreducibility and admissibility of $`E`$.

1. The quotient $`E^\vee/\mathfrak n_M E^\vee`$ is nonzero.
2. The conclusion of Lemma 21.4 holds for $`D`$ at
   $`\chi=\rho_P(a)-\nu(a)-\omega`$.
3. The minimal pairings exist for the submodules of $`V`$.
   On $`V`$ itself there is also a pairing as in Corollary 22.3
   with the two arguments interchanged, nondegenerate in the
   $`V^\vee`$ argument.

Then $`V`$ has a greatest proper submodule and is finitely
generated over $`U(\mathfrak g)`$.

**Proof.** Evaluation $`q:D\to E^\vee`$ is onto. Composing with
a nonzero form on the quotient in (1) gives an $`a`$-eigenform
of weight $`\chi`$ on $`V^\vee/\mathfrak uV^\vee`$. The ordinary
comparison in the reverse direction yields a nonzero
$`-a`$-eigenform $`f`$ on $`V/\bar{\mathfrak u}V`$ of weight
$`\chi-r`$ for some $`r\ge 0`$.

If a proper submodule $`C`$ admits such an eigenform, the
forward comparison of Proposition 21.3 gives a nonzero
$`a`$-eigenform at $`\chi-r-s`$, $`s\ge 0`$, on
$`V^\vee/\mathfrak u V^\vee`$ annihilating $`C^\perp\cap V^\vee`$.
By (2) it kills $`\ker q`$. This is impossible since the
annihilator of $`C`$ in the restricted dual evaluates onto
$`E^\vee`$. In particular $`f`$ vanishes on every proper submodule.

The intersection of the kernels of all translates of $`f`$
under the joint action of $`K`$ and $`\mathfrak g`$ is therefore
the greatest proper submodule. For a vector outside it the
span of the compact translates is finite dimensional and
generates $`V`$ over $`U(\mathfrak g)`$, since the generated
subspace is $`K`$-stable by compatibility. $`\square`$

**Corollary 22.5.** In Theorem 21.5 a reverse pairing on the
initial module suffices in place of finite generation of that
module.

**Proof.** Lemma 21.4 supplies (2), and Theorem 22.4 supplies
the required finite generation. The finite generation condition
on the inductions inside the wall Levi subgroups remains a
separate condition. $`\square`$

## 23. The quotient without a pairing of Jacquet modules

We next use the same minimal Bruhat estimate in the
Artin–Rees argument. The result requires only the induction
from the contragredient data on the negative side. Retain
$`V=I_P(E,\nu)`$, $`D=I_P(E^\vee,-\nu)`$, $`q:D\to E^\vee`$,
$`A=dD(a)`$ and $`\chi=\rho_P(a)-\nu(a)-\omega`$.

**Lemma 23.1.** Let $`U\subset D`$ be $`A`$-stable. Suppose
$`D`$ is finitely generated over $`U(\mathfrak u)`$ for a
finite-dimensional Lie algebra $`\mathfrak u`$. Suppose also that
for every $`f\in J_{\mathfrak u}^*(D)`$ there is a polynomial
$`p_f`$ nonvanishing on $`\chi-\mathbb R_{\ge0}`$ with
$`f(p_f(A)U)=0`$. Then for every $`j\ge 0`$ there is a polynomial
$`b_j`$ satisfying

$$
 b_j(\chi)=1,\qquad b_j(A)U\subseteq\mathfrak u^jD .
$$

**Proof.** The images of finitely many generators span
$`D/\mathfrak uD`$, since the preimage of their span is a
$`\mathfrak u`$-submodule containing the generators. As in the
proof of Lemma 22.1, each $`D/\mathfrak u^jD`$ is finite
dimensional. Choose a basis $`f_1,\ldots,f_s`$ of its dual, viewed
as a subspace of $`D^*`$. Let $`p=\prod_i p_{f_i}`$. For each $`i`$
the product of the factors other than $`p_{f_i}(A)`$ preserves
$`U`$, so $`f_i(p(A)U)=0`$. The common kernel of these forms is
$`\mathfrak u^jD`$. Divide $`p`$ by $`p(\chi)`$. $`\square`$

**Proposition 23.2.** Assume that the minimal nilradical
$`\mathfrak u=\mathfrak n+\mathfrak n_M`$ acts on $`D`$ with
finite generation over $`U(\mathfrak u)`$ and that
$`E^\vee/\mathfrak n_ME^\vee\ne0`$. Suppose that $`E`$ is
irreducible admissible. Impose the assumptions of Lemma 21.4
on the inducing data and Bruhat filtration for $`D`$.
Then $`D`$ is monoform.

**Proof.** As in the proof of Lemma 21.4, for each
$`f\in J_{\mathfrak u}^*(D)`$ the polynomial test of Lemma 23.1
holds on $`U=\ker q`$. The identity $`qA=\chi q`$ gives stability
of $`U`$. Let $`Z=q(\mathfrak uD)`$. Since $`q`$ kills $`\mathfrak nD`$
and is untwisted on the nonzero root directions in the Levi,
$`Z\subseteq\mathfrak n_ME^\vee\ne E^\vee`$.

Suppose $`T:C\to D`$ is a morphism with $`C\subseteq D`$ and
$`\ker T\ne 0`$. Put $`W_0=C`$ and
$`W_j=\lbrace v\in C:qTv\in Z\rbrace`$ for $`j\ge 1`$. Then
$`\mathfrak uW_j\subseteq W_{j+1}`$. Lemma 6.2 gives an
integer $`m\ge1`$ such that
$`C\cap\mathfrak u^mD\subseteq W_1`$. For $`v\in C`$, choose
$`w\in\ker T`$ with $`qw=qv`$. This is possible because each
nonzero submodule evaluates onto $`E^\vee`$. Lemma 23.1 gives
$`b_m(A)(v-w)\in C\cap\mathfrak u^m D`$. Hence

$$
 qTv=b_m(\chi)qTv=qT b_m(A)(v-w)\in Z .
$$

A nonzero $`T`$ would have $`qT(C)=E^\vee`$, a contradiction.
This proves monoformness. $`\square`$

**Corollary 23.3.** Under the assumptions of Proposition 23.2,
suppose also that $`V`$ is finitely generated over
$`U(\mathfrak g)`$. Then $`V`$ has a greatest proper submodule
$`C`$ and no proper submodule of $`V`$ maps onto $`V/C`$. In
particular $`V/C`$ is simple and occurs with multiplicity one
in $`V`$. Under the dualizing hypotheses of Proposition 6.5
the long morphism exists, spans the space of morphisms to
$`I_{\bar P}(E,\nu)`$ and has image isomorphic to $`V/C`$.

**Proof.** Restricted contragredience for normalized induction
identifies $`D`$ with $`V^\vee`$. Corollary 6.4 applies, since
its argument after Proposition 6.3 uses only monoformness and
finite generation. Here $`D`$ is also finitely generated over
$`U(\mathfrak g)`$ because the same generators suffice. The
two chain conditions established in Lemma 24.1 below thus
give finite length. Proposition 6.5 gives the last assertion.
$`\square`$

## 24. Finite generation in all chambers

**Lemma 24.1.** Let $`X`$ be an algebraic $`(\mathfrak g,K)`$-module.
If $`X`$ and $`X^\vee`$ are finitely generated over $`U(\mathfrak g)`$,
then $`X`$ has finite length.

**Proof.** The enveloping algebra is left Noetherian by the
Poincaré–Birkhoff–Witt theorem and the Hilbert basis theorem
applied to its associated graded algebra. Thus the joint
submodules of $`X`$ satisfy the ascending chain condition.
The map $`C\mapsto C^\perp\cap X^\vee`$ reverses inclusions strictly.
Indeed, if $`v\notin C`$, choose a $`K`$-equivariant retraction
$`X\to C`$ by semisimplicity. The difference between $`v`$ and
its projection lies in a finite-dimensional compact submodule.
Project onto this submodule, apply a form nonzero on the
difference, and compose with the complementary projection
to $`C`$. This gives a $`K`$-finite form killing $`C`$ and nonzero
on $`v`$. The annihilator is stable under both actions. Hence
the ascending chain condition on $`X^\vee`$ gives the descending
chain condition on $`X`$. The two conditions give finite length.
$`\square`$

**Definition 24.2.** Let $`\pi`$ be a representation of a monoid
$`M`$ on a vector space $`V`$. In the following lemma $`I`$ is a
linear subspace of $`\mathrm{End}(V)`$ with

$$
 I I\subseteq I,\qquad
 \pi(m)I\subseteq I,\qquad I\pi(m)\subseteq I\quad(m\in M).
$$

We also require $`I B\subseteq B`$ for every subrepresentation
$`B`$ of $`\pi`$. A **local unit** on $`U\subseteq V`$ is an
element of $`I`$ acting as the identity on $`U`$.

**Lemma 24.3.** Suppose $`\pi`$ has finite length. There is
a finite set $`F\subset V`$, depending only on $`\pi`$, such
that if each $`v\in F`$ is fixed by some element of $`I`$, then
there is a local unit on every finite-dimensional subspace
of $`V`$.

**Proof.** Choose one representative of a nonzero element of
each quotient of a composition series. We prove by induction
on that series that for every $`v`$ there exists $`T\in I`$
with $`Tv=v`$. Let $`B\subset C`$ be consecutive terms, $`w\in C`$
the chosen representative, and assume the assertion for $`B`$.
Then

$$
 D=\lbrace v\in C:Iv\subseteq B\rbrace
$$

is invariant and contains $`B`$. Since $`w\notin D`$, simplicity
of $`C/B`$ gives $`D=B`$. For $`v\in C\setminus B`$, the subspace
$`Iv\subseteq C`$ is invariant and is not contained in $`B`$.
Thus $`C=B+Iv`$. Write $`v-Tv\in B`$ for some $`T\in I`$ and
choose $`S\in I`$ with $`S(v-Tv)=v-Tv`$. Then $`T+S-ST`$ fixes $`v`$.

Finally, if $`T`$ fixes a given list of vectors, $`T+S-ST`$ still
fixes them. Choosing $`S`$ to fix $`v-Tv`$ adjoins $`v`$ to the list.
Induction on a finite basis proves the assertion. $`\square`$

**Proposition 24.4 (comparison at a special parameter).**
Let $`\pi_z,\tau_z`$ be two families of joint representations on
the same rational admissible compact module $`V`$. Let
$`R\subseteq\mathbb C^\Omega`$ be a unital complex algebra of
functions of $`z\in\Omega`$. Suppose each representing operator
in both families takes sections with coefficients in $`R`$
to sections of the same kind. Here a section is a function
$`v:\Omega\to V`$ for which every $`f\circ v`$, $`f\in V^*`$,
belongs to $`R`$.

Let $`x\in\Omega`$ and suppose $`\pi_z\simeq\tau_z`$ for $`z\in S`$,
where $`S`$ determines evaluation at $`x`$ on $`R`$. This means
that any function in $`R`$ vanishing on $`S`$ vanishes at $`x`$.
If $`\pi_x`$ has finite length and $`\tau_x`$ is a
$`(\mathfrak g,K)`$-module, then $`\tau_x`$ is finitely generated
over $`U(\mathfrak g)`$.

**Proof.** Choose $`F`$ as in Lemma 24.3 for $`\pi_x`$.
For $`v\in F`$ let $`P_v`$ be projection onto a finite sum of
isotypic components containing $`v`$. These projections have
finite rank by admissibility. They commute with all compact
endomorphisms and preserve each compact submodule. In fact
there is a compact equivariant projection onto the submodule,
and its commutation with $`P_v`$ gives the assertion.

Let $`W`$ be a $`\tau_x`$-submodule containing the images of
all $`P_v`$, $`v\in F`$. Choose isomorphisms $`e_z`$ on $`S`$.
Consider all operators $`A(x)`$ preserving each $`\pi_x`$-submodule
which come from pairs $`A,B`$ of families preserving sections
with coefficients in $`R`$ and satisfying

$$
 e_z A(z)=B(z)e_z\quad(z\in S),\qquad B(x)V\subseteq W.
$$

This space satisfies Definition 24.2. Indeed, sums, scalar
multiples and products can be performed on both sides. Under
left multiplication the condition at $`x`$ follows from stability
of $`W`$, and right multiplication preserves the condition as
well. Each constant pair $`P_v,P_v`$ gives an element.

Take any $`u\in V`$ and a finite sum of isotypic components
$`U`$ containing $`u`$. Denote the inclusion by $`j`$ and the
projection by $`p`$. By Lemma 24.3 choose a pair $`A,B`$ with
$`A(x)j=j`$. On $`S`$, the isomorphism $`e_z`$ commutes with $`jp`$.
Thus $`p e_z j`$ is injective, hence invertible on $`U`$, and

$$
 (p e_z j)(p A(z)j)=(p B(z)j)(p e_z j).
$$

The two determinants of the compressed families agree on $`S`$.
Both determinants belong to $`R`$ by the finite determinant
formula. They agree at $`x`$, where the first is one.
Consequently $`p B(x)j`$ is onto $`U`$. Since $`jp`$ preserves $`W`$,
$`u\in W`$. Hence the images of the finitely many $`P_v`$ generate
under the joint action. Their sum is a finite-dimensional
compact submodule. Its enveloping algebra span is compact
stable by compatibility, so it generates over $`U(\mathfrak g)`$.
$`\square`$

**Lemma 24.5.** Let $`V`$ be a normalized induction in the
compact realization, and write $`q:V\to E`$ for evaluation at the
identity. If $`V`$ is finitely generated over $`U(\mathfrak g)`$,
then $`E`$ is finitely generated over $`U(\mathfrak l)`$.

**Proof.** Choose a finite-dimensional $`K`$-submodule $`B`$
containing a generating set. Let $`U`$ be any $`\mathfrak l`$-submodule
of $`E`$ containing $`qB`$. Put

$$
 D=\lbrace v\in V:q(kv)\in U\text{ for all }k\in K\rbrace.
$$

Then $`D`$ is $`K`$-stable and contains $`B`$. For $`v\in D`$ and
$`Y\in\mathfrak k`$, differentiation of $`k\mapsto q(kv)\bmod U`$
at the identity gives $`q(Yv)\in U`$. This is an algebraic
differentiation of matrix coefficients, since each scalar
functional on $`E/U`$ gives the zero regular function.
For $`X\in\mathfrak p`$, the evaluation identity gives
$`q(Xv)\in U`$ by $`\mathfrak l`$-stability. For each
$`Z\in\mathfrak g`$ and $`k\in K`$, write
$`\mathrm{Ad}(k)Z=X+Y`$ with $`X\in\mathfrak p`$ and
$`Y\in\mathfrak k`$. Applying the two inclusions to $`kv`$
proves $`q(kZv)\in U`$. Consequently $`D`$ is a
$`\mathfrak g`$-submodule and equals $`V`$.
Surjectivity of evaluation gives $`U=E`$. Thus $`qB`$
generates over $`U(\mathfrak l)`$. $`\square`$

**Lemma 24.6.** Suppose adjacent parabolics arise by inverse
image from opposite parabolics of a common wall Levi, as in
§18. Suppose the inner characters form a grading line in the
wall coordinate $`\alpha`$ and the outer character is the
same for both parabolics. Let $`E`$ be irreducible admissible.
Then the two direct inductions are isomorphic outside a
countable subset of each affine line $`z+\mathbb C w`$ with
$`\alpha(w)=1`$.

**Proof.** On the inner compact space the translates of
evaluation separate points. The countability argument of
§10 and the generic existence theorem of §12 supply a nonzero
inner morphism outside a countable set. By generic simplicity
of its source this morphism is injective after excluding
another countable set. Induce the morphism using the common
outer parabolic. Injectivity follows by applying evaluation
to all compact translates. The direct source and target
have the same admissible compact representation. On each
isotypic component the injective map is therefore bijective.
The inverse image of the exceptional set under
$`t\mapsto\alpha(z)+t`$ is countable. $`\square`$

**Theorem 24.7.** In the chamber setting of §18 suppose
the geometric conditions of Lemma 24.6 hold at every wall.
Write $`V=I_P(E,\nu)`$ and $`D=I_P(E^\vee,-\nu)`$ at the initial
chamber and at a fixed parameter. If $`V`$ and $`D`$ are finitely
generated over $`U(\mathfrak g)`$, then at this parameter
every chamber induction and every inner source in the wall
factorizations are finitely generated over the corresponding
enveloping algebras.

**Proof.** The contragredience theorem identifies $`D`$ with
$`V^\vee`$, so Lemma 24.1 gives finite length of $`V`$. For any
chamber choose a finite gallery to it from the initial
chamber. Lemma 24.6 applied at each wall gives an isomorphism
between the two endpoint inductions outside a countable set
on every parallel line. Such a set of isomorphism parameters
determines polynomial values at the prescribed point by
restriction to a line through that point. The compact action
is admissible by compact reciprocity. The Lie operators are
affine in the parameters in the compact picture, so the
joint action preserves polynomial sections. Proposition
24.4 now gives finite generation in each chamber. The
induction in stages identity realizes the chamber module as
the outer induction of the inner source. Apply Lemma 24.5.
$`\square`$

**Theorem 24.8 (one minimal Bruhat expansion).** Take the
parabolics, relative chambers, affine family of twists,
grading line and wall stages of Theorems 18.6 and 24.7.
Suppose the parameter is strictly positive off the Levi
and the real grading equalities of Theorem 19.6 hold.
Assume the following conditions.

1. The inducing module $`E`$ is irreducible admissible.
   Its restricted dual has nonzero minimal
   coinvariants satisfying the ordinary tempered criterion
   of Definition 19.2.
2. The induction $`D=I_P(E^\vee,-\nu)`$ admits the minimal
   Bruhat expansion of Definition 19.4. The module $`D`$ is
   finitely generated over $`U(\mathfrak u)`$ for the minimal
   nilradical $`\mathfrak u`$ and $`V=I_P(E,\nu)`$ is finitely
   generated over $`U(\mathfrak g)`$.
3. The dualizing hypotheses of Proposition 6.5 hold for the
   pair and the inducing data.

Then the compact realizations have a common rational
normalization regular and nonzero on increasing intervals
at the given parameter. For every length-additive product
$`w_n=v_{n-1}\cdots v_0`$ with all $`w_i=v_{i-1}\cdots v_0`$
admissible, write $`C_i`$ for the chamber of $`w_i`$, where
$`w_0=1`$. The resulting operators satisfy

$$
 T_{C_n\mid C_0}
   =T_{C_n\mid C_{n-1}}\cdots T_{C_1\mid C_0}.
$$

For the two opposite endpoints $`P,\bar P`$,
$`T_{\bar P\mid P}`$ spans
$`\mathrm{Hom}_{\mathfrak g,K}(V,I_{\bar P}(E,\nu))`$.
Its kernel is the greatest proper submodule of $`V`$, and
its image is the least nonzero submodule of $`I_{\bar P}(E,\nu)`$.
If $`\pi:V\twoheadrightarrow Z`$ is any simple quotient, there
is a unique isomorphism $`\varphi:Z\to\mathrm{im}T_{\bar P\mid P}`$
with $`\varphi\pi=T_{\bar P\mid P}`$, the codomain on the right
being restricted to the image.

**Proof.** Evaluation induces a surjection from the minimal
coinvariants of $`D`$ onto the minimal Levi coinvariants of
$`E^\vee`$. Hence the latter are finite dimensional by finite
generation of $`D`$ over $`U(\mathfrak u)`$.
Proposition 23.2 and Corollary 23.3 give a nonzero
map with the two extremal submodule properties and the assertion
about the space of morphisms. The given generators for $`D`$
over $`U(\mathfrak u)`$ also generate over $`U(\mathfrak g)`$.
By Theorem 24.7 all finiteness hypotheses for the inner
wall inductions follow. The proof of Theorem 18.6 uses only
these hypotheses, the geometric data and the preceding
properties of the endpoint map. It gives the regular
specializations, each having nonzero long value. Corollary
16.3 supplies the product identity. Finally the kernel
of a simple quotient is maximal and so equals the greatest
proper submodule. The first isomorphism theorem gives
$`\varphi`$, and surjectivity of $`\pi`$ gives uniqueness.
$`\square`$

**Remark 24.9.** Theorem 24.8 requires no pairing on any
Jacquet module. It requires the dualizing property for the
category in question. Theorem 21.5 uses pairings and does
not impose this dualizing property. Both arguments use
the same compact induction and the same construction of the
rational operators.

## 25. The contribution of the localized root operators

We give the algebraic deduction of Definition 19.4 from a
spanning statement on the tensor factors. No choice of a
basis of eigenvectors for the Levi Jacquet module is needed.

**Definition 25.1.** Retain the notation of §19, put
$`U_0=\ker q`$, $`B=-A^t`$, $`C_w=-H_{\ell\circ w}^t`$, and write
$`\mathcal T=\mathcal T_N(F)`$. Fix a representative
$`w\in W`$ satisfying $`w\Phi_M^+\subset\Phi^+`$.
For a finite set $`S`$ choose positive roots $`\alpha_j`$,
positive integers $`r_j`$ and units $`e_j`$ of associative complex
algebras $`R_j`$, indexed by $`j\in S`$. Suppose that
$`w^{-1}\alpha_j<0`$ and

$$
 \sum_{j:\alpha_j=\alpha}r_j=
 \begin{cases}
 m_\alpha&(\alpha>0,\thickspace w^{-1}\alpha<0),\\
 0&\text{otherwise}.
 \end{cases}
$$

Choose $`h_j\in R_j`$ with $`[h_j,e_j]=r_j\ell(\alpha_j)e_j`$.
In the enveloping algebra description $`e_j`$ is a root
vector of root $`r_j\alpha_j`$ and $`R_j`$ is the localization
in which $`e_j`$ is inverted. In particular, root vectors
for $`\alpha`$ and $`2\alpha`$ contribute separately.

Let $`\mathcal U`$ be a unital associative complex algebra
with an element $`h`$. A **transverse word** is a product
$`u=Y_1\cdots Y_b`$ of elements satisfying

$$
 [h,Y_t]=-s_t\ell(\gamma_t)Y_t,\qquad
 s_t\in\mathbb Z_{>0},\quad \gamma_t>0,\quad
 w^{-1}\gamma_t>0,\quad w^{-1}\gamma_t\notin\Phi_M^+.
$$

The empty product is $`1`$. In the enveloping algebra these
operators come from the negative root spaces in the
translate of the opposite radical which are still negative.

Let $`L\subset D^*`$ be a preceding filtration space. A
multilinear map

$$
 J:\prod_{j\in S}R_j\times\mathcal U\times F^*\longrightarrow D^*
$$

is required to satisfy, for $`f\in\mathcal T`$, the tensor
product identity

$$
\begin{aligned}
 B J(z,u,f)-J(z,u,C_w f)-cJ(z,u,f)
 &\equiv J(z,[h,u],f) \\
 &\quad+\sum_{j\in S}
 J(z[j\mapsto[h_j,z_j]],u,f)\pmod L,
\end{aligned}
$$

where $`\mathrm{Re}c=\ell(w(\xi-\rho_m+\rho_M))`$.
The replacement affects only the indicated coordinate.
A **cell term** is the map

$$
 j(f)=J((e_t^{-1-k_t})_{t\in S},u,f),
 \qquad k_t\in\mathbb Z_{\ge0},
$$

with $`u`$ a transverse word. On the identity cell require
$`J(z,1,f)\in L+U_0^\perp`$ for the order-zero term and
$`f\in\mathcal T`$. Here the inversion set is empty.

The tensor identity follows for maps to the quotient from
the diagonal action on the tensor product, including the
scalar twist on the inducing factor. Indeed, moving $`h`$
across a factor $`z`$ uses $`hz=zh+[h,z]`$. Applying this at
each factor gives the displayed formula. One may lift the
resulting linear map on the tensor product to $`D^*`$ and
extend it from $`\mathcal T`$ to $`F^*`$ by linear splittings.
It is sufficient that the formula hold modulo $`L`$. In
particular it is unnecessary for an inverse root vector
to act on a quotient by the unlocalized enveloping algebra.

**Lemma 25.2.** Let $`e`$ be a unit in an associative complex
algebra with $`[h,e]=a e`$. Then

$$
 [h,e^{-n}]=-na e^{-n}\qquad (n\ge0).
$$

For a cell term set $`\gamma=\sum_t s_t\gamma_t`$ and
$`\eta=\sum_j k_j r_j\alpha_j`$. Then

$$
 B j(f)-j(C_w f)\equiv
 (c-\ell(d_w)-\ell(\eta)-\ell(\gamma)) j(f)\pmod L
 \qquad (f\in\mathcal T).
$$

**Proof.** Apply the derivation $`[h,-]`$ to $`ee^{-1}=1`$
and multiply on the left by $`e^{-1}`$. Induction using
the derivation rule gives the formula for every inverse
power. The same rule gives $`[h,u]=-\ell(\gamma)u`$.
By multilinearity the sum of the contributions of all
inverted factors is

$$
 -\sum_j(1+k_j)r_j\ell(\alpha_j)=-\ell(d_w)-\ell(\eta),
$$

where the first copies have been grouped by indivisible
root. Apply the tensor identity. $`\square`$

**Theorem 25.3.** Assume $`A U_0\subseteq U_0`$. Suppose
there is a finite increasing sequence of $`B`$-stable
subspaces

$$
 0=L_0\subseteq L_1\subseteq\cdots\subseteq L_s\subseteq D^*
$$

with $`J^*_{\mathfrak n_0}(D)\subseteq L_s`$. Suppose that
modulo $`L_i`$ the subspace $`L_{i+1}`$ is contained in the
sum of the images of $`\mathcal T`$ under cell terms relative
to $`L_i`$. Then the Bruhat expansion of Definition 19.4 holds.

**Proof.** Put $`F_i=L_i+U_0^\perp`$. Each $`F_i`$ is $`B`$-stable
and $`F_0=U_0^\perp`$. For $`w=1`$ with the empty transverse
word the image belongs to $`F_i`$. In every other case use
Lemma 25.2 with $`\beta=\eta+\gamma`$. Its coefficients are
nonnegative integers supported on positive roots. When
$`w=1`$, the transverse word is nonempty and each of its
factors contributes to a root outside the Levi. Thus the
required strictness condition on $`\beta`$ holds. The
congruence modulo $`L_i`$ remains true modulo $`F_i`$, which
proves the assertion. $`\square`$

**Remark 25.4.** For the classical source of the localized
tensor factors and their spanning property see
[Abe, Theorem 6.1 and Lemma 6.3](https://ems.press/content/serial-article-files/41170#page=30)
with trivial nilradical character. Theorem 25.3 computes
their contribution. The assertion that these terms exhaust
the algebraic torsion dual requires a proof for the group
under consideration. In Abe's setting the comparison with
distributions is used at this point, as discussed in §5.

## 26. Finite generation over a minimal nilradical

We prove the required form of Osborne's lemma with an
explicit matrix of adjoint coordinates. In this section
$`\mathfrak g`$ is finite dimensional and complex,
$`V`$ is a Harish-Chandra module and the actions are denoted by
$`\sigma`$ and $`\rho`$. We identify the compact Lie algebra
$`\mathfrak k`$ with its image in $`\mathfrak g`$. Write
$`i:\mathfrak u\to\mathfrak g`$ for a Lie homomorphism. For
any subspace $`D`$ of $`V`$, $`\mathfrak u D`$ means the sum of
the images $`\sigma(iY)D`$ for $`Y\in\mathfrak u`$.

**Lemma 26.1.** Let $`R`$ be a commutative complex algebra,
$`a_1,\ldots,a_s\in R`$ and $`I`$ an ideal containing
$`\sum_j a_j^d`$ for every integer $`d>0`$. Then
$`(a_1,\ldots,a_s)^N\subseteq I`$ for some $`N`$.

**Proof.** First let $`R`$ be a domain and $`I=0`$. For any
subset $`S\subseteq\lbrace1,\ldots,s\rbrace`$ and $`d>0`$ one has

$$
 \sum_j a_j^d\prod_{k\in S}(a_j-a_k)=0.
$$

This follows by induction on $`|S|`$, since expanding the
last factor replaces the expression by the difference
of the preceding expressions at degrees $`d+1`$ and $`d`$,
the latter multiplied by the last $`a_k`$.
Fix $`i`$, take $`S=\lbrace k:a_k\ne a_i\rbrace`$ and set $`d=1`$.
The equality becomes

$$
 |\lbrace j:a_j=a_i\rbrace|\thinspace a_i\prod_{k\in S}(a_i-a_k)=0 .
$$

The first factor is a positive integer and the domain
has characteristic zero. Each factor of the product is
nonzero, so $`a_i=0`$.

For a general ideal pass to $`R/\mathfrak p`$ for every
prime ideal $`\mathfrak p`$ containing $`I`$. The preceding
argument shows $`a_i\in\sqrt I`$. If $`a_i^{n_i}\in I`$ with
$`n_i\ge1`$, every monomial of degree $`1+\sum_i(n_i-1)`$
has a factor of this form. $`\square`$

**Corollary 26.2.** Let $`\mathcal A`$ be a commuting family
of linear endomorphisms of a complex vector space $`Q`$.
Suppose $`a_1,\ldots,a_s`$ belong to this family and span
the family. If $`\sum_j a_j^d`$ vanishes on $`S\subseteq Q`$
for every $`d>0`$, then all sufficiently long products
of members of $`\mathcal A`$ vanish on $`S`$.

**Proof.** In the unital complex algebra generated by
$`\mathcal A`$ the set of operators killing $`S`$ is an ideal.
Apply Lemma 26.1. $`\square`$

**Definition 26.3.** Choose a finite-dimensional generating
space $`W`$ of $`V`$ which is $`K`$-stable and preserved by every
$`K`$-endomorphism. Such a space exists. For each of finitely
many generators take the sum of all isotypic components
meeting its compact span in a nonzero subspace. This sum
is finite dimensional by admissibility and preserved by
all $`K`$-endomorphisms. Take the sum of these spaces. It
is also $`\mathfrak k`$-stable by differentiation of the
matrix coefficients modulo $`W`$.

Define

$$
 \begin{aligned}
 F_0&=W,& F_{n+1}&=F_n+\mathfrak g F_n,\\
 R_0&=0,& R_{n+1}&=F_n+\mathfrak u F_n .
 \end{aligned}
$$

Each $`F_n`$ is finite dimensional by induction, since a
finite basis of $`\mathfrak g`$ suffices in this sum.
Let

$$
 Q=\left(\prod_{n\ge0} F_n\right)\bigg/
          \left(\prod_{n\ge0}R_n\right)
$$

and denote by $`\iota_n(v)`$ the class of the sequence
supported at $`n`$ with value $`v\in F_n`$.

**Lemma 26.4.** The formula

$$
 s(X)(v_0,v_1,\ldots)=(0,\sigma(X)v_0,\sigma(X)v_1,\ldots)
$$

induces commuting endomorphisms on $`Q`$, linear in $`X`$.
The map $`s`$ vanishes on
$`L=i(\mathfrak u)+\mathfrak k+\mathfrak g^K`$.
If for some $`N`$ every product $`s(X_1)\cdots s(X_N)`$
kills $`\iota_0(W)`$, then $`V`$ is finitely generated over
$`U(\mathfrak u)`$.

**Proof.** The inclusion $`\mathfrak g R_n\subseteq R_{n+1}`$
follows from
$`X iY=iY X+[X,iY]`$ applied to $`F_{n-1}`$ for $`n>0`$.
Thus the map on the quotient is well defined. The
commutator of the two shifts carries $`F_n`$ to $`F_{n+1}`$
in position $`n+2`$, where it is zero modulo $`R_{n+2}`$.
The definition gives $`s(iY)=0`$. If $`\sigma(Z)`$ preserves
$`W`$, the identity $`ZX=XZ+[Z,X]`$ proves by induction
that it preserves each $`F_n`$, so $`s(Z)=0`$. This applies
to $`Z\in\mathfrak k`$ and also to $`Z\in\mathfrak g^K`$,
since in the latter case $`\sigma(Z)`$ is a $`K`$-endomorphism.

The class of $`X_1\cdots X_N v`$ for $`v\in W`$ in position
$`N`$ equals $`s(X_1)\cdots s(X_N)\iota_0(v)`$.
Since shorter words belong to $`R_N`$, vanishing gives
$`F_N=R_N`$. The inclusion $`\mathfrak g R_n\subseteq R_{n+1}`$
now implies $`F_n=R_n`$ for every $`n\ge N`$. Hence
$`F_{n+1}=F_n+\mathfrak u F_n`$ for $`n\ge N`$.
The union of the $`F_n`$ is $`V`$, so $`F_N`$ generates over
$`U(\mathfrak u)`$. $`\square`$

**Proposition 26.5.** Let $`T=(T_{ij})`$ be a finite square matrix
of elements of $`\mathfrak g`$. Suppose the following conditions
are satisfied.

1. For each $`k\in K`$ there is an invertible complex matrix
   $`U_k`$ such that
   $`\mathrm{Ad}(k)T=U_k T U_k^{-1}`$ entrywise.
2. If $`i\ne j`$ then $`T_{ij}\in L`$, and the diagonal entries
   span $`\mathfrak g/L`$ modulo $`L`$.

Then $`V`$ is finitely generated over $`U(\mathfrak u)`$.

**Proof.** Let $`D=(\sigma(T_{ij}))`$ and $`M=(s(T_{ij}))`$.
Conjugation of each entry of $`D`$ by $`\rho(k)`$ carries $`D`$
to $`U_k D U_k^{-1}`$. Although its entries need not commute,
$`\mathrm{tr}(D^n)`$ is invariant under this conjugation.
Indeed, for any matrix $`C`$ over $`\mathrm{End}(V)`$ and
any complex matrix $`U`$, one has
$`\mathrm{tr}(UC)=\mathrm{tr}(CU)`$ by commuting
scalar entries with endomorphisms in the double sum.
Applying this to $`U_k D^n U_k^{-1}`$ proves the assertion.
Consequently $`\mathrm{tr}(D^n)W\subseteq W`$.

For $`v\in W`$ each entry of $`D^n`$ carries $`v`$ into $`F_n`$,
and

$$
 \iota_n((D^n)_{ij}v)=(M^n)_{ij}\iota_0(v).
$$

For $`n=0`$ this is the identity matrix formula. For $`n+1`$
expand $`DD^n`$, use the identity for $`n`$, and apply the
definition of $`s`$ to each summand. Summing the diagonal
entries for $`n>0`$ gives

$$
 \mathrm{tr}(M^n)\iota_0(v)
 =\iota_n(\mathrm{tr}(D^n)v)=0 ,
$$

since $`W\subseteq F_{n-1}\subseteq R_n`$. Lemma 26.4 shows
that $`M`$ is diagonal, and the diagonal spans the image of
$`s`$ by condition 2. Corollary 26.2 and Lemma 26.4 give
the result. $`\square`$

**Lemma 26.6.** Suppose that $`\mathfrak g`$ is reductive.
Write $`B`$ for its Killing form. Suppose $`L`$ contains
$`\ker B`$ and a single basis of $`\mathfrak g`$ diagonalizes
$`\mathrm{ad}X`$ whenever $`B(X,L)=0`$. Then a matrix as
in Proposition 26.5 exists.

**Proof.** The radical of $`B`$ equals the centre. Indeed
the radical is contained in the solvable radical by the
Cartan criterion, and the centre acts trivially in the
adjoint representation. Since $`K`$ preserves the bracket,
it preserves $`B`$. Choose a $`K`$-stable complement to the
radical using complete reducibility. There is a unique
matrix $`T`$ with entries in this complement satisfying

$$
 B(X,T_{ij})=(\mathrm{ad}X)_{ij}
$$

in the given basis. Existence follows because each of
these functionals kills the radical and the induced form
on the quotient is nondegenerate. Pairing with $`X`$ shows
that $`\mathrm{Ad}(k)T`$ represents the coefficients
of $`\mathrm{ad}(\mathrm{Ad}(k^{-1})X)`$. Thus
condition 1 holds with $`U_k`$ the matrix of
$`\mathrm{Ad}(k^{-1})`$.

Each functional killing $`L`$ is of the form $`B(X,-)`$ with
$`B(X,L)=0`$, since $`\ker B\subseteq L`$. Thus it vanishes on
the off-diagonal entries of $`T`$. If it vanishes on the
diagonal entries as well, then $`\mathrm{ad}X=0`$,
hence $`B(X,-)=0`$. Separation of vectors in the quotient
by linear functionals gives condition 2. $`\square`$

**Theorem 26.7 (Osborne's lemma).** Suppose $`\mathfrak g`$
is reductive. Suppose there is a vector space sum

$$
 \mathfrak g=i(\mathfrak u)+\mathfrak k+\mathfrak a
$$

with $`\mathfrak a`$ abelian, consisting of adjoint-semisimple
elements and Killing orthogonal to
$`i(\mathfrak u)+\mathfrak k`$. Suppose also that
$`\mathfrak z(\mathfrak g)\subseteq i(\mathfrak u)+\mathfrak k+\mathfrak g^K`$.
Then each Harish-Chandra module $`V`$ is finitely generated
over $`U(\mathfrak u)`$.

**Proof.** The commuting semisimple endomorphisms
$`\mathrm{ad}\mathfrak a`$ admit a common eigenbasis.
Indeed their simultaneous generalized eigenspaces span,
and each generalized eigenspace is an eigenspace by
semisimplicity. Choose a basis among these joint eigenvectors.

Take $`X`$ with $`B(X,L)=0`$ and write $`X=Y+A`$ with
$`Y\in i(\mathfrak u)+\mathfrak k`$ and $`A\in\mathfrak a`$.
Then $`Y`$ is orthogonal to $`i(\mathfrak u)+\mathfrak k`$
by subtraction. By symmetry it is also orthogonal to
$`\mathfrak a`$. Thus $`Y`$ belongs to the radical of $`B`$,
so $`\mathrm{ad}X=\mathrm{ad}A`$ is diagonal in
the chosen basis. Apply Lemma 26.6 and Proposition 26.5.
$`\square`$

**Proposition 26.8.** Let $`D=I_P(F,\eta)`$ be normalized
induction, $`q:D\to F`$ evaluation at the identity and
$`\mathfrak u=\mathfrak n+\mathfrak n_M`$ the minimal
nilradical. Suppose $`\mathfrak n_M`$ is spanned by root
vectors of nonzero weight in the Levi. Under the compact
induction hypotheses of §10, there is a surjection

$$
 D/\mathfrak u D\longrightarrow F/\mathfrak n_M F .
$$

In particular, if $`D`$ is finitely generated over
$`U(\mathfrak u)`$, then the latter space is finite dimensional.

**Proof.** Evaluation kills $`\mathfrak n D`$. On a nonzero
root vector $`Y`$ of the Levi the normalizing character and
the inducing character vanish, since both vanish on brackets
and $`Y`$ is a scalar multiple of a bracket. Thus
$`q(Yv)=Yq(v)`$. These identities give the indicated map.
Evaluation is onto by the compact induction construction.
If $`D`$ is finitely generated over $`U(\mathfrak u)`$, its
generators span the first quotient. $`\square`$

**Corollary 26.9.** In Theorem 24.8 assume that $`D`$ is
finitely generated over $`U(\mathfrak g)`$, the hypotheses
of Theorem 26.7 hold, and the localized cell terms satisfy
the spanning hypothesis of Theorem 25.3. Then the
conclusion of Theorem 24.8 holds with these assumptions
in place of finite generation over $`U(\mathfrak u)`$
and the Bruhat expansion. The finiteness of the ordinary
Levi coinvariants follows from the hypotheses.

**Proof.** Compact Frobenius reciprocity gives admissibility
of $`D`$ from that of $`E^\vee`$, so Theorem 26.7 applies.
Proposition 26.8 gives the finiteness assertion. Since
evaluation intertwines the Levi actions with the prescribed
twist, its kernel is Levi stable. Theorem 25.3 thus gives
the Bruhat expansion. Apply Theorem 24.8. $`\square`$

## 27. Nonvanishing of the ordinary minimal coinvariants

Retain the notation of §26. Suppose that $`i(\mathfrak u)`$
is spanned by a set $`\mathcal B`$ of elements $`X`$ for which
there exist $`Y\in\mathfrak g`$ and $`d\in\mathbb Z_{>0}`$
such that

$$
 X+Y\in\mathfrak k,\qquad
 [H,X]=dX,\qquad [H,Y]=-dY.
 \tag{27.1}
$$

Here $`H\in\mathfrak g`$ is fixed. In the usual real Iwasawa
decomposition take $`H`$ in the split Cartan subspace with
$`\alpha(H)=1`$ for every simple restricted root $`\alpha`$.
For each positive restricted root vector $`X`$ one can take
$`Y=\theta X`$, where $`\theta`$ is the Cartan involution.
Then $`d`$ is the height of its restricted root. The argument
includes nonreduced restricted root systems.

**Definition 27.1.** For an endomorphism $`A`$ of a complex
vector space $`V`$, $`f\in V^*`$ and $`v\in V`$, let
$`m_A(f,v)\in\mathbb C[X]^*`$ be the functional

$$
 m_A(f,v)(p)=f(p(A)v).
$$

Here $`X`$ denotes the polynomial indeterminate. Write $`T`$
for the endomorphism of this dual defined by
$`(Tg)(p)=g(p(X+1))`$.

**Lemma 27.2.** Let $`S`$ be a finite-dimensional subspace of
$`\mathbb C[X]^*`$. If

$$
 S\subseteq\sum_{j\ge1} T^j S,
$$

then $`S=0`$.

**Proof.** If $`Tg=cg`$ and $`g\ne0`$, take the least $`d`$ with
$`g(X^d)\ne0`$. Evaluation on $`X^d`$ gives $`c=1`$. Evaluation
on $`X^{d+1}`$ now gives $`(d+1)g(X^d)=0`$ by the binomial
formula, a contradiction.

Since $`S`$ is finite dimensional, an integer $`b\ge0`$ exists
such that the sum over $`1\le j\le b+1`$ contains $`S`$. Put
$`U=\sum_{j=0}^b T^jS`$. Then $`U\subseteq TU`$. The two
spaces are equal since $`\dim TU\le\dim U`$. If $`S\ne0`$,
the endomorphism of the nonzero finite-dimensional complex
space $`U`$ induced by $`T`$ has an eigenvector. This contradicts
the preceding paragraph. $`\square`$

**Proposition 27.3.** Let $`L\subseteq F\subseteq V`$ and
$`R\subseteq V^*`$ be finite-dimensional subspaces, with

$$
 \mathfrak gL\subseteq F,\qquad F\subseteq\mathfrak uL,
 \qquad R\sigma(\mathfrak k)\subseteq R .
$$

Under (27.1) every element of $`R`$ vanishes on $`F`$.

**Proof.** Put $`A=\sigma(H)`$, $`B=\sigma(X)`$ and
$`C=\sigma(Y)`$ for a pair in (27.1). For every polynomial
$`p`$ one has

$$
 p(A)B=Bp(A+d),\qquad Cp(A)=p(A+d)C.
$$

Indeed the identities for the indeterminate follow from
(27.1), and the rest follows by multiplication and addition.
Abbreviate $`m=m_A`$. Thus for $`f\in R`$ and $`v\in L`$,

$$
 \begin{aligned}
 m(f,Bv)
 &=T^d m(fB,v)\\
 &=T^d m(f(B+C),v)-T^{2d}m(f,Cv).
 \end{aligned}
$$

Let $`S`$ be the span of $`m(f,w)`$ for $`f\in R`$, $`w\in F`$.
This space is finite dimensional by bilinearity.
Both $`m(f(B+C),v)`$ and $`m(f,Cv)`$ belong to $`S`$.
The elements $`Bv`$ span $`\mathfrak uL`$, which contains $`F`$,
so Lemma 27.2 gives $`S=0`$. Evaluation at $`1`$ gives the
result. $`\square`$

**Lemma 27.4.** Suppose that a finite-dimensional generating
space $`W`$ satisfies $`F_N=R_N`$ for some $`N`$ in Definition 26.3.
If $`V=\mathfrak uV`$, then for every $`v\in V`$ there are
finite-dimensional $`L\subseteq F`$ such that

$$
 v\in F,\qquad \mathfrak gL\subseteq F\subseteq\mathfrak uL.
$$

**Proof.** Since $`\bigcup_n F_n=V`$, we have
$`\bigcup_n\mathfrak u F_n=V`$ by hypothesis. Choose $`b`$
with $`F_N\subseteq\mathfrak u F_b`$ by finite dimensionality.
For $`n\ge N`$ the identity $`F_{n+1}=F_n+\mathfrak u F_n`$
gives $`F_n\subseteq\mathfrak uF_{\max(n,b)}`$ by induction.
Take $`n\ge N,b`$ with $`v\in F_n`$, and put $`L=F_n`$ and
$`F=F_{n+1}`$. $`\square`$

**Theorem 27.5.** Let $`V\ne0`$ be an algebraic
$`(\mathfrak g,K)`$-module with reductive $`K`$. Suppose
(27.1) and the filtration hypothesis of Lemma 27.4 hold.
Then $`V/\mathfrak uV\ne0`$. In particular the conclusion holds
for every nonzero Harish-Chandra module in Theorem 26.7
satisfying (27.1).

**Proof.** Suppose $`\mathfrak uV=V`$ and choose $`0\ne v\in V`$.
The restricted contragredient separates $`v`$ from zero.
Take $`f\in V^\vee`$ with $`f(v)\ne0`$ and let $`R`$ be its
finite-dimensional compact span. This span is stable under
the differentiated compact action. Indeed the matrix
coefficients of its elements with values in the quotient
by $`R`$ vanish on $`K`$ and hence have zero differential.
Thus $`R\sigma(\mathfrak k)\subseteq R`$ by the formula for
the contragredient. Lemma 27.4 and Proposition 27.3 give
$`f(v)=0`$, a contradiction. For the last assertion note that
the proof of Theorem 26.7 supplies $`W,N`$ as required.
$`\square`$

**Corollary 27.6.** In Corollary 26.9 the nonvanishing of
$`E^\vee/\mathfrak n_M E^\vee`$ follows from (27.1) for the
ambient minimal nilradical.

**Proof.** Evaluation of $`D`$ is onto $`E^\vee\ne0`$.
Thus Theorem 27.5 gives $`D/\mathfrak uD\ne0`$. If
$`\mathfrak n_M E^\vee=E^\vee`$, then
$`\mathfrak n_M^j E^\vee=E^\vee`$ for all $`j`$, and the
minimal torsion dual of $`E^\vee`$ is zero. Starting with
$`L_0=0`$ in Theorem 25.3, the spanning condition implies
$`L_i=0`$ at every step. Hence the minimal torsion dual of
$`D`$ is zero. This is impossible since it contains the dual
of $`D/\mathfrak uD`$. $`\square`$

**Remark 27.7.** Theorem 27.5 proves the nonvanishing
needed here by polynomial identities. The proof uses
the compact summands in (27.1). Its hypotheses differ
from those of Gabber's theorem for solvable Lie algebras
cited in Remark 21.6.

## 28. Detection of all submodules in a single finite quotient

**Definition 28.1.** Let $`V`$ be an admissible algebraic
$`(\mathfrak g,K)`$-module. Throughout this section fix the
infinitesimal Iwasawa decomposition of Theorem 26.7 with a
finite-dimensional nilpotent $`\mathfrak u`$, and a grading
element $`H`$ with a finite spanning set as in (27.1). In
particular the weights of the chosen generators of
$`\mathfrak u`$ are positive integers. We write $`A`$ for
the action of $`H`$ on $`V`$. An *ordinary exponent* of a
submodule $`C`$ is a scalar $`\eta\in\mathbf C`$ for which there
is a nonzero functional $`f`$ on $`C`$ satisfying

$$
 f(\mathfrak u C)=0,\qquad f(Av)=\eta f(v)\quad(v\in C).
$$

We say that $`V`$ has *uniform ordinary exponent bounds*
$`b,c\in\mathbf R`$ if $`b\leq\mathrm{Re}\eta\leq c`$
for every such $`C,f,\eta`$. The submodules here and below
are submodules for the pair. Finite generation of $`V`$ is
not required.

**Lemma 28.2.** The bounds pass to submodules and quotients.
If $`V`$ is finitely generated over $`U(\mathfrak g)`$, there
is a nonzero polynomial $`p`$ all of whose roots have real
parts in $`[b,c]`$, with $`p(A)V\subseteq\mathfrak uV`$.

**Proof.** A functional on a submodule of a quotient pulls
back to a functional on the inverse image with the same
exponent. The assertion for submodules follows by inclusion.
For the last assertion, Theorem 26.7 gives finite generation
over $`U(\mathfrak u)`$, so $`V/\mathfrak u V`$ is finite
dimensional. As $`[H,\mathfrak u]\subseteq\mathfrak u`$,
the action of $`A`$ descends. Take its minimal polynomial.
Every root is an eigenvalue of the transpose on the dual
of the quotient, hence an ordinary exponent. $`\square`$

**Lemma 28.3 (uniform depth).** Suppose that the weights of
a finite set of generators spanning the acting space are
real and at least $`\epsilon>0`$. Let $`p`$ be an annihilator
on the first quotient whose roots have real parts at least
$`b`$. Let $`L\subseteq U\subseteq V`$ be $`A`$-stable subspaces
and suppose $`q(A)U\subseteq L`$, where every root of $`q`$
has real part at most $`c`$. Assume that for some $`m`$ one has
$`U\cap\mathfrak u^m V\subseteq L`$. Then

$$
 U\cap\mathfrak u^d V\subseteq L
 \quad\text{whenever}\quad c<b+d\epsilon .
 \tag{28.1}
$$

**Proof.** Let $`S`$ be the finite set of weights. Put $`p_0=p`$
and

$$
 p_{j+1}(t)=\prod_{s\in S}p_j(t-s).
$$

For a root operator $`Y`$ of weight $`s`$,
$`p_j(A-s)Y=Yp_j(A)`$. Consequently $`p_j(A)`$ carries
$`\mathfrak u^j V`$ into $`\mathfrak u^{j+1}V`$, by induction.
Each root of $`p_j`$ has real part at least $`b+j\epsilon`$.
For $`j\geq d`$ choose $`r,s`$ with $`rq+sp_j=1`$, using
coprimality over $`\mathbf C`$. If
$`U\cap\mathfrak u^{j+1}V\subseteq L`$ and
$`v\in U\cap\mathfrak u^j V`$, then $`q(A)v\in L`$
and $`p_j(A)v\in U\cap\mathfrak u^{j+1}V\subseteq L`$.
The polynomial identity gives $`v\in L`$.
Descending from $`\max(m,d)`$ proves (28.1). $`\square`$

**Corollary 28.4.** If $`V`$ is finitely generated over
$`U(\mathfrak u)`$ and $`U`$ is stable under $`A`$ and $`\mathfrak u`$,
then an ordinary eigenform $`f`$ on $`U`$ of weight $`\eta`$ vanishes
on $`U\cap\mathfrak u^d V`$ whenever
$`\mathrm{Re}\eta<b+d\epsilon`$, with $`p,b,\epsilon`$
as in Lemma 28.3.

**Proof.** Set $`L=\ker(f|_U)`$ and $`q(t)=t-\eta`$.
The Artin–Rees lemma, applied to $`U`$ with decreasing
filtration $`U,L,L,\ldots`$, gives
$`U\cap\mathfrak u^m V\subseteq L`$ for some $`m`$.
Indeed $`\mathfrak u U\subseteq L`$, so this filtration
satisfies the required compatibility. Apply Lemma 28.3.
$`\square`$

**Theorem 28.5.** Assume the hypotheses of Definition 28.1
and let $`d`$ be any nonnegative integer with $`c<b+d`$.
For the vector space projection
$`\pi_d\colon V\to V/\mathfrak u^dV`$ and all submodules
$`U,C`$ one has

$$
 \pi_d(U)\subseteq\pi_d(C)\quad\Longleftrightarrow\quad U\subseteq C .
 \tag{28.2}
$$

**Proof.** First we prove that $`C\subseteq\mathfrak u^d V`$
implies $`C=0`$. Suppose to the contrary that $`C\ne0`$.
Choose a nonzero vector in $`C`$ and take the submodule $`U'`$
generated by its finite-dimensional compact span. This is
a Harish-Chandra module, since multiplicities in a submodule
are bounded by those in $`V`$. Theorems 26.7 and 27.5 give

$$
 0<\dim(U'/\mathfrak uU')<\infty .
$$

Choose an ordinary eigenform $`f`$ on $`U'`$ with exponent
$`\eta`$ and a vector $`v\in U'`$ with $`f(v)\ne0`$.

As $`v\in\mathfrak u^d V`$, a finite expression of $`v`$ as
a sum of products of $`d`$ operators on vectors of $`V`$
involves only finitely many such vectors. The submodule $`X`$
generated by their compact spans is Harish-Chandra, and
$`v\in\mathfrak u^d X`$. Lemma 28.2 applied to $`X`$ gives
the required polynomial with lower bound $`b`$. Apply
Corollary 28.4 to $`U'\cap X\subseteq X`$ with
$`\epsilon=1`$. Since $`\mathrm{Re}\eta\leq c<b+d`$,
we get $`f(v)=0`$, a contradiction.

Now assume the inclusion on the left of (28.2).
The image of $`U`$ in $`V/C`$ lies in
$`\mathfrak u^d(V/C)`$. This quotient is admissible by
complete reducibility of the compact action, and has the
same bounds by Lemma 28.2. The first part gives $`U\subseteq C`$.
The converse follows by applying $`\pi_d`$. $`\square`$

**Corollary 28.6.** If $`V/\mathfrak uV`$ is finite dimensional,
then every strict chain of submodules has at most
$`\dim(V/\mathfrak u^d V)`$ strict inclusions. In particular
$`V`$ has finite length. If $`V\simeq I^\vee`$ for an admissible
algebraic module $`I`$, then both $`V`$ and $`I`$ are finitely
generated over $`U(\mathfrak g)`$.

**Proof.** Multiplication gives surjections

$$
 \mathfrak u^{\otimes j}\otimes(V/\mathfrak u V)
 \longrightarrow\mathfrak u^j V/\mathfrak u^{j+1} V .
$$

Thus the quotient of order $`d`$ is finite dimensional.
By (28.2) the integer $`\dim\pi_d(C)`$ increases strictly
with strict inclusion. Both chain conditions follow. A
strictly increasing chain in $`I`$ gives a strictly decreasing
chain of annihilators in $`I^\vee`$, since compact-finite
forms separate a vector from any compact submodule.
Thus $`I`$ too satisfies the ascending chain condition.
A finite set generates each module for the pair, by
maximality among submodules generated by finite sets.
Taking compact spans then gives finite generation over
$`U(\mathfrak g)`$. $`\square`$

## 29. Finite generation from countably many cell terms

**Definition 29.1.** A *countable localized filtration* is
a filtration as in Theorem 25.3 with the following additional
property. For each $`i<s`$ there is a countable set $`T_i`$
of cell terms relative to $`L_i`$ such that

$$
 L_{i+1}\subseteq L_i+\sum_{t\in T_i}t(\mathcal T).
$$

Only the indexing sets of terms are required to be countable.
The number of filtration steps is finite.

**Lemma 29.2.** Let $`U`$ be a subspace of a complex vector
space $`V`$. If $`U^\perp\subseteq V^*`$ is contained in a
countably spanned subspace, then $`V/U`$ is finite dimensional.

**Proof.** If $`V/U`$ were infinite dimensional, choose a
countable sequence of distinct members of a basis and lift
them to $`v_0,v_1,\ldots`$ in $`V`$. Evaluation on this sequence
maps $`U^\perp`$ onto $`\mathbf C^{\mathbf N}`$, since arbitrary
values on the chosen basis vectors extend linearly to $`V/U`$.
The vectors $`(1,z,z^2,\ldots)`$ for $`z\in\mathbf C`$ are
linearly independent as a family by the Vandermonde
determinant. This contradicts countable dimension. $`\square`$

**Proposition 29.3.** Assume a countable localized filtration
of the full minimal torsion dual of $`D=I_P(E^\vee,-\nu)`$.
If $`E^\vee/\mathfrak n_M E^\vee`$ is finite dimensional for
the inducing minimal nilradical $`\mathfrak n_M`$, then
$`D/\mathfrak uD`$ is finite dimensional for the ambient
minimal nilradical $`\mathfrak u`$.

**Proof.** By the tensor product surjections in Corollary 28.6,
$`E^\vee/\mathfrak n_M^j E^\vee`$ is finite dimensional for
all $`j`$. Consequently

$$
 \mathcal T=\bigcup_{j\geq 0}
    (\mathfrak n_M^j E^\vee)^\perp
$$

has a countable spanning set. Starting with $`L_0=0`$,
Definition 29.1 gives the same conclusion for each $`L_i`$.
Since $`(\mathfrak uD)^\perp`$ is contained in the full
minimal torsion dual of $`D`$, it lies in $`L_s`$. Apply
Lemma 29.2. $`\square`$

**Theorem 29.4.** Assume infinitesimal Iwasawa decompositions
with integral gradings for the pair and for its Levi pair.
Let $`E`$ be irreducible admissible, and let $`\nu`$ be an
invariant character trivial on the compact Lie algebra.
Suppose that $`D=I_P(E^\vee,-\nu)`$ has uniform ordinary
exponent bounds and that the full minimal torsion dual of
$`D`$ admits a countable localized filtration. Then both
$`D`$ and $`I=I_P(E,\nu)`$ are finitely generated over
$`U(\mathfrak g)`$.

**Proof.** The finite contragredient $`E^\vee`$ is irreducible
by admissibility and biduality. The compact span of any
nonzero vector generates it over the Levi enveloping algebra.
Theorem 26.7 for the Levi pair gives finite generation over
$`U(\mathfrak n_M)`$ and hence finite-dimensional first
coinvariants. Proposition 29.3 yields
$`\dim D/\mathfrak uD<\infty`$. The two compact inductions
are admissible by compact reciprocity. The invariant
pairing of normalized inductions gives $`D\simeq I^\vee`$.
Now apply Corollary 28.6. $`\square`$

**Corollary 29.5.** Under the hypotheses of Theorem 29.4,
assume the chamber and dualizing hypotheses, the strict
positivity and grading equalities, and the ordinary tempered
criterion on $`E^\vee`$ of Theorem 24.8. Then all the
conclusions of Theorem 24.8 hold.

**Proof.** Theorem 29.4 gives both generation statements
for the ambient Lie algebra. Theorem 26.7 for $`D`$ gives
finite generation over $`U(\mathfrak u)`$. Theorem 25.3
gives the required Bruhat expansion. Nonvanishing of the
first inducing quotient follows from Corollary 27.6.
Thus Theorem 24.8 applies. $`\square`$

**Remark 29.6.** The exhaustion assertion in Definition 29.1
concerns the torsion in the full algebraic dual. A filtration
on a smaller space of distributions would require a
comparison proving that every algebraic torsion functional
is accounted for. The countability argument uses the full
annihilator of $`\mathfrak uD`$.

## 30. A finite set of ordinary exponents

We prove that the bounds of Definition 28.1 follow from a
condition on central operators on the whole module. The
ordinary quotients of its arbitrary submodules need not
be known to be finite dimensional.

**Definition 30.1.** Fix $`i:\mathfrak u\to\mathfrak g`$ and $`H`$
as in Definition 28.1. A *refinement* consists of
$`\Delta\in\mathfrak g`$, a set $`S\subseteq\mathfrak g`$ and a Lie
homomorphism $`j:\mathfrak n^-\to\mathfrak g`$ satisfying the
following conditions.

1. $`[H,\Delta]=0`$ and $`\Delta`$ normalizes $`i(\mathfrak u)`$.
2. For every $`X\in S`$, $`X`$ normalizes $`i(\mathfrak u)`$,
   $`[H,X]\in i(\mathfrak u)`$, and $`[\Delta,X]=cX`$ for some
   $`c`$ with $`\mathrm{Re}c>0`$.
3. $`j(\mathfrak n^-)`$ is contained in the sum of the
   eigenspaces of $`\mathrm{ad}\Delta`$ for eigenvalues
   with negative real part.

Write $`L=j(\mathfrak n^-)+\mathrm{span}S`$. Call the
refinement *regular* if $`[\Delta,\mathfrak g]\subseteq L`$
and the centralizer $`\mathfrak t`$ of $`\Delta`$ is abelian
with all its elements acting semisimply in the adjoint
representation. In a usual root decomposition one takes
the positive root spaces for a positive system refining
the split ordering and the sum of the negative root spaces
for $`j(\mathfrak n^-)`$.

**Lemma 30.2.** Suppose that $`V/\mathfrak uV`$ is finite
dimensional. Let $`\eta`$ be an ordinary exponent of $`H`$ on
$`V`$. There is a nonzero form $`f`$ on $`V`$, vanishing on
$`\mathfrak uV+SV`$, and a scalar $`\chi`$ such that

$$
 fH=\eta f,\qquad f\Delta=\chi f.
$$

**Proof.** On the dual of the ordinary quotient consider the
nonzero subspace of forms of weight $`\eta`$ for the transpose
of $`H`$. By Definition 30.1 this space is stable under the
transposes of $`\Delta`$ and of the $`X\in S`$. Choose an
eigenvector $`f`$ for the transpose of $`\Delta`$ of eigenvalue
$`\chi`$ of least real part on this space. If $`[\Delta,X]=cX`$,
then $`fX\Delta=(\chi-c)fX`$. The minimality of
$`\mathrm{Re}\chi`$ gives $`fX=0`$. $`\square`$

**Proposition 30.3.** Let $`A`$ be a square matrix with entries
in the finite-dimensional complex Lie algebra $`\mathfrak g`$.
Assume that all off-diagonal entries belong to $`L`$, and
the diagonal entries commute with $`\Delta`$ and span
$`\mathfrak g`$ modulo $`L`$. Suppose that $`\sigma`$ is a
representation of $`\mathfrak g`$ on a vector space $`V`$,
$`v\in V`$, and $`D`$ is an endomorphism of $`V`$ satisfying

$$
 Dv=0,\qquad [D,\sigma(X)]=\sigma([\Delta,X])
 \quad(X\in\mathfrak g).
$$

If $`\sigma(S)v=0`$ and
$`\mathrm{tr}(\sigma(A)^d)v\in\mathbf Cv`$ for every
$`d>0`$, then $`p(\sigma(H))v=0`$ for some nonzero polynomial
$`p\in\mathbf C[t]`$.

**Proof.** Set $`W=\mathbf Cv`$, $`F_m=U_{\le m}(\mathfrak g)W`$,
$`R_0=0`$ and $`R_{m+1}=F_m+j(\mathfrak n^-)F_m`$.
The symbols of $`L`$ vanish on the graded quotient of §26.
Indeed, the symbols of $`j(\mathfrak n^-)`$ vanish by definition
of $`R_{m+1}`$, and $`\sigma(X)F_m\subseteq F_m`$ for $`X\in S`$
by commuting $`\sigma(X)`$ through a word of length at most $`m`$.
The trace calculation in the proof of Proposition 26.5 applies
to $`W`$ by the present hypothesis on the traces. Thus for some
$`N`$ one has $`F_N=R_N`$, and $`F_{m+1}=F_m+j(\mathfrak n^-)F_m`$
for every $`m\geq N`$.

Let $`U`$ be the sum of the eigenspaces of $`D`$ with eigenvalues
of nonpositive real part, and let $`Z`$ be the sum of all
eigenspaces of nonzero eigenvalue. A vector of $`\Delta`$-weight
$`c`$ acts by shifting $`D`$-weights by $`c`$. The diagonal entries
of $`A`$ preserve $`U`$, while $`j(\mathfrak n^-)`$ carries $`U`$
into $`U\cap Z`$. Since $`S`$ preserves each $`F_m`$ and
$`W\subseteq\ker D`$, induction on $`m`$ gives $`F_m\subseteq U`$.
The equality for $`m\geq N`$ now yields $`F_m\subseteq F_N+Z`$
for all $`m`$.

The map $`p\mapsto p(\sigma(H))v\bmod Z`$ has image in the
image of $`F_N`$, which is finite dimensional. Take a nonzero
element of its kernel. Since $`[D,\sigma(H)]=0`$, the vector
$`p(\sigma(H))v`$ belongs to $`\ker D\cap Z=0`$. $`\square`$

**Theorem 30.4.** Keep the refinement and matrix of
Proposition 30.3. Let $`(V_r,\sigma_r)`$, $`r\in R`$, be a
family of Lie modules with finite-dimensional first
coinvariants for $`i`$. Suppose that for every $`d>0`$
the trace of $`\sigma_r(A)^d`$ acts by a scalar $`a_d`$
independent of $`r`$. Then the union of the sets of
ordinary exponents of $`H`$ on the modules $`V_r`$ is finite.

**Proof.** Index the ordinary exponents by the pairs
$`(r,\eta)`$ for which $`\eta`$ occurs on $`V_r`$. For each pair
choose $`f_{r,\eta}`$ and $`\chi_{r,\eta}`$ as in Lemma 30.2.
On each full dual take the action $`\tau_r`$ by negative
transpose. For each $`d>0`$,

$$
 \mathrm{tr}(\tau_r(-A^t)^d)
   =\mathrm{tr}(\sigma_r(A)^d)^t .
$$

Indeed the signs cancel and transposition reverses the
order of the factors as well as the indices of each path
in the matrix product. Take the unrestricted product of
these duals, with the coordinatewise Lie action $`\tau`$.
Put $`v=(f_{r,\eta})`$ and let $`D`$ act on the corresponding
coordinate by $`\tau_r(\Delta)+\chi_{r,\eta}`$. Then $`Dv=0`$,
$`\tau(S)v=0`$ and $`[D,\tau(X)]=\tau([\Delta,X])`$. The trace
of each positive power for $`-A^t`$ acts by the given scalar.
This matrix satisfies the same spanning and commutation
conditions as $`A`$. Apply Proposition 30.3. In each coordinate
we obtain $`p(-\eta)f_{r,\eta}=0`$. The forms are nonzero and
$`p`$ has only finitely many roots. $`\square`$

**Corollary 30.5.** Suppose that $`V`$ is an admissible
algebraic $`(\mathfrak g,K)`$-module with the Iwasawa
hypotheses of Definition 28.1. If the traces of the
positive powers for a matrix as in Proposition 30.3
are scalar on $`V`$, the set of ordinary exponents for
all submodules of $`V`$ is finite.

**Proof.** For any eigenform on a submodule choose a vector
on which the form is nonzero. The pair submodule generated by
this vector is Harish-Chandra, and the restricted form has
the same exponent. The first quotient of this smaller module
is finite dimensional by Theorem 26.7. Its trace operators
are the restrictions of the given ones since matrix products
commute with intertwining inclusions. Apply Theorem 30.4 to
all the chosen modules. $`\square`$

## 31. Uniform bounds for normalized induction

**Definition 31.1.** Let $`\mathfrak g`$ be a finite-dimensional
complex reductive Lie algebra. A finite square matrix $`A`$ with
entries in $`\mathfrak g`$ is *covariant* for the pair
$`(\mathfrak g,K)`$ if

$$
 \mathrm{Ad}(k)A=U_k A U_k^{-1},\qquad
 [X,A]=A B_X-B_X A
$$

for some invertible complex matrix $`U_k`$ for each $`k\in K`$
and some complex matrix $`B_X`$ for each $`X\in\mathfrak g`$.
The actions on the left are entrywise.

**Lemma 31.2.** For a covariant matrix $`A`$ and any pair module
with Lie action $`\sigma`$, the trace of each power of
$`\sigma(A)`$ commutes with both actions.

**Proof.** Compact invariance was proved in Proposition 26.5.
The matrix $`\sigma(X)I+B_X`$ commutes with $`\sigma(A)`$ and
hence with each of its powers. Take traces of these identities.
The terms involving $`B_X`$ cancel because its entries are
scalars. The remaining identity gives commutation with
$`\sigma(X)`$. $`\square`$

**Proposition 31.3.** Let $`E`$ be irreducible admissible and
let $`\nu`$ be an invariant Levi character trivial on the
compact Lie algebra. Suppose the opposite parabolic and the
Killing functional of the grading element satisfy the
symmetric decomposition, orthogonality and stabilizer
hypotheses of the generic irreducibility theorem of §10.
For every covariant $`A`$ and every $`d>0`$ the operator
$`\mathrm{tr}(\sigma(A)^d)`$ acts by a scalar on
$`I_P(E,\nu)`$.

**Proof.** Take the affine line of characters through $`\nu`$
with the prescribed slope. In the compact realization each
matrix coefficient of a word in the Lie actions is polynomial
in the line parameter $`z`$, so this holds for the operator
$`T_z`$ given by the trace. By §10 and Lemma 31.2 the operator
is scalar off a countable set, by Schur's lemma for admissible
modules. If the space is nonzero, take a vector $`v`$ and a
form $`f`$ with $`f(v)=1`$. For any $`w`$ and $`h`$ the polynomial

$$
 h(T_z w)-f(T_z v)h(w)
$$

vanishes on an infinite set. It vanishes identically, which
gives the assertion at $`z=0`$. The zero space requires no
argument. $`\square`$

**Lemma 31.4.** Let $`K`$ be a complex affine algebraic group,
possibly disconnected, and let $`\rho`$ be a finite-dimensional
rational representation. If $`v`$ is annihilated by the
differential, then the orbit $`Kv`$ is finite.

**Proof.** Write $`B=\mathbf C[K]`$, let $`\epsilon`$ denote
evaluation at the identity, and put $`\mathfrak m=\ker\epsilon`$.
Choose a basis $`D_i`$ of the left-invariant derivations. Their
values at the identity separate $`\mathfrak m/\mathfrak m^2`$.
Indeed each functional on this quotient is the restriction
of a derivation $`B\to\mathbf C`$ at $`\epsilon`$, by subtracting
the value at the identity before applying the functional.
Comultiplication extends each such derivation to a
left-invariant derivation.

Choose $`b_i\in\mathfrak m`$ such that the derivation
$`T=\sum_i b_iD_i`$ induces the identity on
$`\mathfrak m/\mathfrak m^2`$. This is possible by taking a
linear left inverse to the list of values of the $`D_i`$.
The product rule implies that $`T`$ acts by $`r`$ on
$`\mathfrak m^r/\mathfrak m^{r+1}`$ for every $`r>0`$.
If $`a\in\mathfrak m`$ is killed by each $`D_i`$, induction
therefore gives $`a\in\bigcap_{r\geq1}\mathfrak m^r`$.
By the Krull intersection theorem there exists $`t\in B`$
with $`\epsilon(t)=1`$ and $`ta=0`$.

For a form $`f`$, the function $`a(k)=f(\rho(k)v-v)`$ has zero
derivative under all the $`D_i`$ by left invariance and the
hypothesis on $`v`$. Apply the preceding assertion for a
basis of forms and multiply the corresponding functions
$`t`$. This yields a single $`t`$ with $`t(1)=1`$ such that
$`t(k)\ne0`$ implies $`kv=v`$. For each $`x\in Kv`$ choose $`k_x`$
with $`k_xv=x`$. The functions $`k\mapsto t(kk_x)`$ belong
to one finite-dimensional translation space. Evaluation at
$`k_y^{-1}`$ gives $`\delta_{xy}`$, so they are linearly
independent. This proves finiteness. $`\square`$

**Proposition 31.5.** For a regular refinement there exists
a covariant matrix satisfying the hypotheses of
Proposition 30.3.

**Proof.** Write $`\mathfrak z`$ for the centre,
$`\mathfrak g'`$ for the derived ideal and $`\kappa`$ for
the Killing form. The sum $`L`$ of Definition 30.1 lies in
$`\mathfrak g'`$ since a nonzero weight vector for
$`\mathrm{ad}\Delta`$ is a bracket. Its orthogonal
$`L^\perp`$ lies in $`\mathfrak t`$. Indeed, $`X\in L^\perp`$
implies $`\kappa(Y,[X,\Delta])=0`$ for all $`Y`$ by invariance
and $`[\Delta,\mathfrak g]\subseteq L`$. Thus $`[X,\Delta]`$
belongs to $`\mathfrak z\cap\mathfrak g'=0`$.

Choose a simultaneous eigenbasis for the adjoint action
of $`\mathfrak t`$. Define $`A_{ij}\in\mathfrak g'`$ by

$$
 \kappa(Y,A_{ij})=\mathrm{ad}(Y)_{ij}
 \quad (Y\in\mathfrak g).
$$

Existence and uniqueness follow because $`\mathfrak g= \mathfrak z\oplus\mathfrak g'`$, the functional kills
$`\mathfrak z`$ and the restriction of the Killing form to
$`\mathfrak g'`$ is nondegenerate. Invariance and uniqueness
give compact covariance with $`U_k`$ the inverse matrix of
$`\mathrm{Ad}(k)`$. Moreover

$$
 \kappa(Y,[X,A_{ij}])
   =\mathrm{ad}([Y,X])_{ij}
   =[\mathrm{ad}Y,\mathrm{ad}X]_{ij}.
$$

Hence $`B_X=\mathrm{ad}X`$ works in Definition 31.1.
Taking $`X=\Delta`$ shows that each diagonal entry centralizes
$`\Delta`$. For $`Y\in L^\perp`$ the matrix of $`\mathrm{ad}Y`$
is diagonal, so the off-diagonal entries of $`A`$ lie in
$`(L^\perp)^\perp\cap\mathfrak g'=L`$. If $`Y\in L^\perp`$
also pairs to zero with all the diagonal entries then
$`\mathrm{ad}Y=0`$. Taking orthogonals shows that the
diagonal entries span $`\mathfrak g`$ modulo $`L+\mathfrak z`$.

The compact Lie algebra acts trivially on $`\mathfrak z`$.
The union of the $`K`$-orbits of a basis of $`\mathfrak z`$
is finite by Lemma 31.4. The diagonal matrix indexed by this
set with the corresponding central entries is covariant,
using permutation matrices and $`B_X=0`$. Adjoin it as a
diagonal block to $`A`$. Direct sums preserve covariance
and give the desired spanning property. $`\square`$

**Theorem 31.6.** Under the hypotheses of Proposition 31.3
assume an integral Iwasawa grading with a regular refinement.
There exist $`b,c\in\mathbf R`$ bounding the real parts of
the ordinary exponents of every submodule of $`I_P(E,\nu)`$.

**Proof.** Compact reciprocity gives admissibility.
Apply Proposition 31.3 to the matrix of Proposition 31.5.
Corollary 30.5 gives finiteness of the set of exponents,
hence the two bounds. $`\square`$

**Corollary 31.7.** Assume the hypotheses of Corollary 29.5,
replacing the uniform ordinary exponent bounds on $`D`$ by
a regular refinement of its integral Iwasawa grading. Then
$`I_P(E,\nu)`$ is Harish-Chandra, the long intertwiner has
greatest proper kernel and least nonzero image, and its
image is the irreducible Langlands quotient. The standard
operators can be chosen coherently so that every admissible
length-additive Weyl factorization gives the same operator.

**Proof.** The hypotheses of Proposition 31.3 hold for
$`E^\vee`$ and $`-\nu`$ by admissible duality and the grading
line hypotheses. Theorem 31.6 supplies the bounds on $`D`$.
Apply Corollary 29.5. $`\square`$

**Remark 31.8.** The countable localized filtration in
Corollary 31.7 and the dualizing property in Theorem 24.8
remain hypotheses. Theorem 31.6 uses neither assumption.
It applies without positivity, temperedness or regularity
of the infinitesimal character.

## 32. A bound for the least compact Casimir eigenvalue

We give a second approach to finite generation. The argument
of this section concerns only finite-dimensional representations
of the compact Lie algebra. No invariant positive form for
the noncompact operators is required.

**Definition 32.1.** If $`Z_1,\ldots,Z_n`$ are endomorphisms
of a real vector space $`V`$, put $`C_Z=-\sum_i Z_i^2`$. When
the operators come from an orthonormal basis of the compact
real Lie algebra for a positive invariant inner product,
$`C_Z`$ is the positive compact Casimir operator. Zero entries
may be added to the family. Write $`Z_i^t`$ for transposition
on the real dual $`V^*`$. Throughout this section $`n`$ is finite.

**Lemma 32.2.** Suppose that the transposes $`Z_i^t`$ are skew
symmetric for an inner product on $`V^*`$ and $`\dim V<\infty`$.
For each $`q\in V^*`$ there exists an expansion

$$
 q=\sum_{r\in S}q_r,\qquad q_r C_Z=rq_r
$$

where $`S`$ is a finite set of nonnegative real eigenvalues
of $`C_Z`$. If $`C_Z=c I`$ and $`t^2c=1`$, the operators
$`D_i=tZ_i^t`$ satisfy

$$
 \sum_i\Vert D_iq\Vert^2=\Vert q\Vert^2 .
$$

**Proof.** We have $`C_Z^t=-\sum_i(Z_i^t)^2`$ and

$$
 \langle p,C_Z^t q\rangle=\sum_i\langle Z_i^t p,Z_i^t q\rangle.
$$

Thus $`C_Z^t`$ is symmetric and positive semidefinite. Apply
the finite-dimensional spectral theorem. For each eigenvalue
$`r`$ of the transpose, a nonzero eigenform annihilates the
range of $`C_Z-r I`$. Since $`V`$ is finite dimensional,
$`C_Z-r I`$ has nonzero kernel. Taking $`p=q`$ and multiplying
by $`t^2`$ gives the final formula. $`\square`$

**Lemma 32.3.** Let $`W,V`$ be finite-dimensional real vector
spaces, with operators $`Y_i`$ on $`W`$ and $`Z_i`$ on $`V`$ as in
Lemma 32.2. Let $`P_j:W\to V`$ be linear maps satisfying

$$
 Z_iP_j=P_jY_i+\sum_k a_{ijk}P_k,\qquad a_{ijk}=-a_{ikj}.
$$

Define

$$
 A_{ijk}=-2a_{ijk},\qquad R_{jl}=-\sum_{i,k}a_{ijk}a_{ikl}.
$$

Suppose $`C_Y=c I`$, $`t>0`$, and every eigenvalue of $`C_Z`$ is
at least $`c`$. Write $`D_i=tY_i^t`$. On $`(W^*)^n`$ with the sum
of the scalar products define

$$
 (BF)_j=\sum_{i,k} A_{ijk}D_i F_k+t\sum_k R_{jk}F_k.
$$

Then $`B`$ is symmetric. For any $`q\in V^*`$ the list
$`F=(t qP_j)_j`$ belongs to the sum of the eigenspaces
of $`B`$ with nonnegative eigenvalues.

**Proof.** For the mixed terms in the scalar product,
interchange $`j,k`$ and move $`D_i`$ across the scalar product.
The sign from skew symmetry of $`D_i`$ cancels that from
$`A_{ijk}=-A_{ikj}`$. The remaining term is symmetric because
$`R_{jl}=R_{lj}`$. Applying $`Z_i`$ once more to the given
commutation formula and summing gives

$$
 C_Z P_j-P_j C_Y=\sum_{i,k} A_{ijk} P_k Y_i+\sum_l R_{jl}P_l .
$$

For each summand $`q_r`$ of Lemma 32.2, apply $`q_r`$ on the
left and multiply by $`t^2`$. This shows that the corresponding
list is killed by $`B-t(r-c)I`$. The numbers $`t(r-c)`$ are
distinct and nonnegative. $`\square`$

**Lemma 32.4.** Let $`D_i`$ be skew symmetric contractions of
a real inner product space, $`u`$ a unit vector, and put
$`v_i=D_i u`$. Suppose $`\Vert D_i v_k-D_k v_i\Vert\le e`$ for all
$`i,k`$. For $`\Vert F_i-v_i\Vert\le e`$ and $`\Vert F_i\Vert\le b`$ one has

$$
 |\langle F_j,D_i F_k\rangle|\le (b+3)e.
$$

**Proof.** The sum of any two of

$$
 \langle v_j,D_i v_k\rangle,\quad
 \langle v_i,D_k v_j\rangle,\quad
 \langle v_k,D_j v_i\rangle
$$

has absolute value at most $`e`$. For the first two terms
the sum equals $`\langle v_j,D_i v_k-D_k v_i\rangle`$.
The other identities follow by cyclic permutation.
Adding the first two pair sums containing the first term
and subtracting the remaining pair sum gives a bound
$`3e/2`$ on the absolute value of the first term.
The difference between the desired product and that
term has absolute value at most $`eb+e`$ by the triangle
inequality. $`\square`$

**Proposition 32.5.** In Lemma 32.3 assume $`c\ge1`$. Suppose
that $`[Y_i,Y_j]=\sum_k d_{ijk}Y_k`$ and that for one index $`h`$,

$$
 a_{ihk}=0\quad(i\ne k),\qquad
 2a_{ihi}\ge1\quad\text{or}\quad
 \big(a_{ihi}=0\space\text{and}\space(Y_i=0\space\text{or}\space P_i=0)\big)
 \quad(1\le i\le n).
$$

Let $`J:W\to V`$ be linear and $`q_m`$, $`m\in T`$, a finite
family of forms on $`V`$ with some $`q_m J\ne0`$. Suppose

$$
 q_m P_i-q_m JY_i=\sum_{l\in T}e_{iml}q_l J .
$$

Choose $`b\ge1`$, $`L\ge0`$ so that for all indices

$$
 \sum_k |d_{ijk}|\le b,\qquad
 \sum_l |e_{iml}|\le b-1,\qquad
 \sum_{i,k}|A_{ijk}|+\sum_k |R_{jk}|\le L .
$$

Then

$$
 c\space\le\
 \left[8\left((nb^2+Lb)^4+nL(b+3)b\left(n(Lb)(L^2b)+1\right)\right)\right]^2.
$$

In particular the bound is independent of the two dimensions.

**Proof.** Set $`t=c^{-1/2}`$, so $`0<t\le1`$. Rescale all the
forms by the reciprocal of the largest norm of their
restrictions along $`J`$, and choose a rescaled form $`q`$ with
$`u=qJ`$ of norm one. Use the notation of Lemma 32.3. Lemma 32.2
gives $`\sum_i\Vert D_i u\Vert^2=1`$ and each $`D_i`$ is a contraction.
By the equation on the forms and the bound on the $`e_{iml}`$,

$$
 \Vert F_i-D_i u\Vert\le t(b-1),\qquad \Vert F_i\Vert\le b .
$$

Transposition reverses the bracket. Consequently

$$
 D_i D_j u-D_j D_i u=-t\sum_k d_{ijk}D_k u ,
$$

of norm at most $`tb`$. Write $`G=BF`$. The row bound and
Lemma 32.4 give

$$
 \Vert G_j\Vert\le Lb,\qquad
 \Vert(BG)_j\Vert\le L^2 b,\qquad
 \langle F,G\rangle\le n L(b+3)b t .
$$

For the last inequality each term before multiplication
by $`A_{ijk}`$ has absolute value at most $`(b+3)tb`$. The
terms before multiplication by $`R_{jk}`$ have absolute
value at most $`tb^2`$.

By the triangle inequality in row $`h`$,

$$
 \left\Vert G_h-\sum_i A_{ihi}D_i^2 u\right\Vert\le Ltb .
$$

The scalar product of the sum with $`u`$ is
$`\sum_i 2a_{ihi}\Vert D_i u\Vert^2`$. If $`a_{ihi}=0`$, then
$`D_i=0`$ or $`F_i=0`$, so $`\Vert D_i u\Vert\le tb`$. Thus the
omitted squares have sum at most $`nt^2 b^2`$. It follows
that

$$
 1\le (n b^2+Lb)t+\Vert G_h\Vert.                                    \tag{32.1}
$$

By Lemma 32.3 the form of $`B`$ is nonnegative on the span
of the eigenspaces occurring in $`F`$. Hence for all real
$`x,y`$,

$$
 0\le\langle xF+yG,B(xF+yG)\rangle
 =\langle F,G\rangle x^2+2\Vert G\Vert^2xy+\langle G,BG\rangle y^2 .
$$

Write $`N=n(Lb)(L^2b)`$. Since $`\langle G,BG\rangle\le N`$,
replace that coefficient by $`N+1`$ and set
$`x=N+1`$, $`y=-\Vert G\Vert^2`$. Dividing by $`N+1`$ gives
$`\Vert G\Vert^4\le (N+1)\langle F,G\rangle`$.
Raise (32.1) to the fourth power using
$`(p+q)^4\le8(p^4+q^4)`$, $`\Vert G_h\Vert\le\Vert G\Vert`$ and $`t^4\le t`$.
We obtain

$$
 1\le 8\big((n b^2+Lb)^4+n L(b+3)b(N+1)\big)t .
$$

Squaring and multiplying by $`c`$ proves the proposition. $`\square`$

## 33. Integral directions and compact spectral subspaces

Let $`(\mathfrak g,K)`$ be an algebraic pair as in §4, and put
$`\mathfrak k=\mathrm{Lie}K`$. We use $`\iota`$ for the
inclusion of $`\mathfrak k`$ in $`\mathfrak g`$. In this section
$`V`$ is a $`(\mathfrak g,K)`$-module with actions $`\sigma,\rho`$.
We use the differential $`d\rho(Y)=\sigma(\iota Y)`$. The
compact action is rational. No finite generation assumption
on $`V`$ is made.

**Definition 33.1.** A finite family $`z_i\in\mathfrak k`$
satisfies the *compact form conditions* if the following
properties hold.

1. For every $`k\in K`$, there exists a complex orthogonal
   matrix $`U`$ such that
   $`\mathrm{Ad}(k)\iota z_i=\sum_j U_{ij}\iota z_j`$.
2. On the real dual of each finite-dimensional rational
   $`K`$-module there is a positive definite real inner product
   making the transposes of all $`d\rho(z_i)`$ skew symmetric.

Zero entries may be adjoined to the family. A direction
$`Y\in\mathfrak k`$ is *integral* if

$$
  Ya=\sqrt{-1}\thinspace s a,\quad 0\ne a\in\mathcal O(K),
  \quad s\in\mathbb R
  \quad\Longrightarrow\quad s\in\mathbb Z,
$$

where $`Y`$ acts by the left-invariant derivation. We say
that the family has *integral span* if finitely many integral
directions in its real span span $`\mathfrak k`$ over $`\mathbb C`$.
Write $`Z_i=d\rho(z_i)`$ and put

$$
 C=-\sum_i Z_i^2,\qquad
 V_{\le b}=\sum_{\substack{c\in\mathbb R\\c\le b}}\ker(C-c).
$$

The orthogonal transformation law implies $`C\rho(k)=\rho(k)C`$,
since the coefficient of $`Z_j Z_l`$ in the conjugated sum of
squares is $`\sum_i U_{ij}U_{il}=\delta_{jl}`$.

**Remark 33.2.** For a complexification of a compact Lie group
with a compact real form meeting every component, one can
take an orthonormal basis of the real Lie algebra for a
positive invariant scalar product. The orthogonal
transformation law extends to the complexification by
Zariski density. Averaging over the compact real form supplies
the positive scalar products in Definition 33.1. An element
$`Y`$ of the compact Lie algebra satisfying $`\exp(2\pi Y)=1`$
is integral. Indeed, for $`a(k)\ne0`$ the equation for $`a`$
gives $`a(k\exp(tY))=e^{\sqrt{-1}st}a(k)`$. The period implies
$`s\in\mathbb Z`$. The real Lie algebra of a compact torus
is spanned by its period lattice. The compact conjugacy theorem
for maximal tori applied to the identity component gives the
integral span condition. The algebraic argument below takes
the two conditions in Definition 33.1 and integral span
as hypotheses on the compact group.

**Lemma 33.3.** Suppose $`Y=\sum_i t_i z_i`$ is integral,
$`t_i\in\mathbb R`$, and $`b\in\mathbb R`$. Write $`T=d\rho(Y)`$
and $`M=(\sum_i |t_i|)\sqrt{\max(b,0)}`$. If $`N`$ is a positive
integer greater than $`M`$, then

$$
 \prod_{j=0}^{N-1}(T^2+j^2\thinspace1)\space V_{\le b}=0.
$$

**Proof.** Each vector in $`\ker(C-c)`$ lies in a finite-dimensional
compact submodule of this eigenspace, by rationality and
commutation with $`K`$. On the underlying real space of that
submodule the Casimir is $`c\thinspace1`$, and the compact generators
are the restrictions of the given generators. Indeed,
for $`a(k)=f(\rho(k)v)`$ one has

$$
 (Ya)(k)=f(\rho(k)Tv)
$$

by differentiating $`a(kh)`$ at $`h=1`$. Applying this formula to
the inclusion of a submodule identifies the restricted action.

For $`c\le b`$, on the real dual of the finite submodule,
Lemma 32.2 gives

$$
 \sum_i\Vert Z_i^t q\Vert^2=c\Vert q\Vert^2,\qquad \Vert T^t q\Vert\le M\Vert q\Vert.
$$

The latter inequality follows by the triangle inequality.
Expand an arbitrary real form in eigenforms of $`-(T^t)^2`$.
For every nonzero term of eigenvalue $`r`$ we have $`r\ge0`$
and $`r\le M^2`$ by applying the bound twice. Lemma 32.2
for the single operator $`T`$ provides a nonzero $`v`$ with
$`T^2v=-rv`$. Choose a complex linear form $`f`$ with $`f(v)\ne0`$.
The nonzero coefficient $`a(k)=f(\rho(k)v)`$ satisfies
$`Y^2a=-ra`$. Put $`s=\sqrt r`$. If $`Ya+\sqrt{-1}s a`$ is
nonzero it is an eigenfunction with eigenvalue $`\sqrt{-1}s`$.
Otherwise $`a`$ has eigenvalue $`-\sqrt{-1}s`$. Integrality
gives $`s\in\lbrace0,\ldots,N-1\rbrace`$. The factor $`T^2+s^2\thinspace1`$
kills the corresponding eigenform by precomposition.
Every real form therefore vanishes on the image of the
displayed product. This proves annihilation on each finite
submodule and hence on the sum of the eigenspaces. $`\square`$

**Lemma 33.4.** Let $`M`$ be a subspace of a module $`V`$ for a
finite-dimensional complex Lie algebra $`\mathfrak l`$. Suppose
that $`Y_j`$ form a finite spanning family for $`\mathfrak l`$
and that for each $`j`$ there is a monic product $`Q_j`$ of
factors $`X^2+r`$, $`r\in\mathbb R`$, such that $`Q_j(Y_j)M=0`$.
Then the inclusion $`M\hookrightarrow V`$ lies in a
finite-dimensional subspace
$`U\subseteq\mathrm{Hom}_{\mathbb C}(M,V)`$ stable
under postcomposition by $`\mathfrak l`$.

**Proof.** Postcomposition is a Lie action. Let $`W`$ be the
span of the inclusion. Then $`Q_j(Y_j)W=0`$ for all $`j`$.
Filter $`U(\mathfrak l)W`$ by degree, taking the lower Lie
map of §26 to be zero. Denote the symbols by $`s(Y)`$.
Each factor of $`Q_j`$ acts in the highest degree by $`s(Y_j)^2`$,
since its constant term belongs to the preceding degree.
Consequently $`s(Y_j)^{\deg Q_j}`$ kills the degree-zero part.
The symbols commute. In the commutative algebra generated by
them, the ideal generated by the $`s(Y_j)`$ is finitely
generated and lies in the radical of the annihilator of
the degree-zero part. A power of the ideal therefore kills
that part. Since every symbol is in the ideal, all products
of some fixed length kill the degree-zero part. The associated
graded space vanishes in that degree. If the degree is zero
then $`W=0`$. Otherwise the preceding filtration space is
stable under $`\mathfrak l`$. It contains $`W`$ and is finite
dimensional, as required. $`\square`$

**Lemma 33.5.** Let $`A`$ be a Noetherian complex algebra with
character $`u:A\to\mathbb C`$, and let $`D_i`$ be finitely many
derivations whose values at $`u`$ span the tangent space. Put
$`\mathfrak m=\ker u`$. There is an element $`t`$ with $`u(t)=1`$
such that $`ta=0`$ for every $`a`$ belonging to any subset
$`S\subseteq\mathfrak m`$ with $`D_i S\subseteq S`$ for all $`i`$.

**Proof.** The cotangent argument of §31 gives elements
$`b_i\in\mathfrak m`$ such that $`T=\sum_i b_i D_i`$ induces
the identity on $`\mathfrak m/\mathfrak m^2`$. By the Leibniz
rule, $`T`$ acts by $`n`$ on $`\mathfrak m^n/\mathfrak m^{n+1}`$.
If $`S\subseteq\mathfrak m^n`$ for $`n\ge1`$, then
$`T(S)\subseteq\mathfrak m^{n+1}`$ by the stability of $`S`$.
Thus $`nS\subseteq\mathfrak m^{n+1}`$ and
$`S\subseteq\mathfrak m^{n+1}`$. It follows by induction that
$`S\subseteq N=\bigcap_{n\ge1}\mathfrak m^n`$. Artin–Rees for
$`N\subseteq A`$ gives $`N=\mathfrak m N`$. Since $`N`$ is
finitely generated, the determinant form of Nakayama's lemma
gives $`t\equiv1`$ modulo $`\mathfrak m`$ with $`tN=0`$. The same
$`t`$ works for all $`S`$. $`\square`$

**Lemma 33.6.** Let $`V`$ be rational for $`K`$ with
$`\mathfrak k`$ finite dimensional. There is a finite subset
$`F\subseteq K`$ with the following property. If a subset
$`S\subseteq V`$ is stable under all $`d\rho(Y)`$ and a complex
linear map $`q:V\to E`$ satisfies $`q(\rho(g)S)=0`$ for $`g\in F`$,
then $`q(\rho(k)S)=0`$ for all $`k\in K`$.

**Proof.** Apply Lemma 33.5 to $`A=\mathcal O(K)`$ at $`1`$ with
the invariant derivations of a basis of $`\mathfrak k`$. The
values of these derivations span the tangent space, and $`A`$
is Noetherian by finite type. Take the common element $`t`$.
The right translates $`x\mapsto t(xk)`$ lie in a common
finite-dimensional space. Choose a finite subset $`F`$ so that
evaluations at $`g^{-1}`$, $`g\in F`$, span all evaluations on
that space. For each $`k`$ the translate $`t(\cdot\thinspace k)`$ takes
value one at $`k^{-1}`$. Thus $`t(g^{-1}k)\ne0`$ for some $`g\in F`$.

Fix $`g\in F`$ and $`\ell\in E^*`$. For $`v\in S`$ consider the
regular functions $`a_v(x)=\ell(q(\rho(gx)v))`$. They vanish
at $`1`$, and $`Ya_v=a_{d\rho(Y)v}`$. The entire family is
therefore killed by $`t`$. Given $`k`$, choose $`g`$ as above and
evaluate at $`g^{-1}k`$. We obtain $`\ell(q(\rho(k)v))=0`$.
Varying $`\ell`$ gives the assertion. $`\square`$

**Theorem 33.7.** Assume the compact form conditions and integral
span. Suppose there is a finite-dimensional complex space $`E`$
and a linear map $`q:V\to E`$ whose compact translates separate
the vectors of $`V`$. Then $`V_{\le b}`$ is finite dimensional
for every $`b\in\mathbb R`$.

**Proof.** Fix $`b`$ and put $`M=V_{\le b}`$. For each member of
a finite spanning family of integral directions, Lemma 33.3
gives a polynomial relation on $`M`$. Apply Lemma 33.4. Let $`U`$
be the resulting finite-dimensional subspace of maps from $`M`$
to $`V`$ and $`F`$ the set in Lemma 33.6. We claim that the map

$$
 M\longrightarrow\prod_{g\in F}\mathrm{Hom}(U,E),\qquad
 v\longmapsto \big(T\longmapsto q(\rho(g)Tv)\big)_{g\in F}
$$

is injective. If $`v`$ belongs to its kernel, the subset
$`S=\lbrace Tv:T\in U\rbrace`$ satisfies the hypotheses of Lemma 33.6.
It contains $`v`$ since the inclusion belongs to $`U`$. Thus
$`q(\rho(k)v)=0`$ for all $`k`$, whence $`v=0`$ by separation.
This proves the claim and the theorem. $`\square`$

## 34. Finite generation of normalized induction

**Definition 34.1.** Set $`Z_i=\iota z_i`$. A family of directions
$`X_j\in\mathfrak g`$ is *adapted* to the compact family and a
distinguished index $`h`$ if there are real constants $`d_{ijk}`$,
$`a_{ijk}`$ satisfying

$$
 [Z_i,Z_j]=\sum_k d_{ijk}Z_k,\qquad
 [Z_i,X_j]=\sum_k a_{ijk}X_k,\qquad
 a_{ijk}=-a_{ikj},
$$

and, for every $`i`$,

$$
 a_{ihk}=0\space(k\ne i),\qquad
 2a_{ihi}\ge1
 \quad\text{or}\quad
 \big(a_{ihi}=0\space\text{and}\space(z_i=0\space\text{or}\space X_i=0)\big).
$$

In formulas for operators we use the same notation for
a direction and its action.

**Remark 34.2.** For a noncompact real reductive Lie algebra
with Cartan involution $`\theta`$, choose a maximal split
subspace and a positive system of restricted roots. For each
positive restricted root $`\alpha`$, take an orthogonal basis
of the real root space, including all multiplicities. Each
basis vector $`Y`$ contributes

$$
 Z_i=Y+\theta Y,\qquad X_i=\theta Y-Y.
$$

Use a Cartan-invariant form $`B`$ for which $`-B(\cdot,\theta\cdot)`$
is positive definite and scale the basis so that these two
vectors have norm one. Complete the compact basis by a basis
of the compact centralizer of the split subspace, with $`X_i=0`$
at those indices. Complete the noncompact basis by an
orthonormal basis of the split subspace with $`Z_i=0`$ at those
indices. Choose one member $`X_h`$ in the open positive chamber.
The skew symmetry in Definition 34.1 follows from invariance of
the form, and

$$
 [Z_i,X_h]=\alpha(X_h)X_i,\qquad X_i-Z_i=-2Y
$$

for the root pairs. Rescaling $`B`$ by a positive constant and
renormalizing the bases permits $`2\alpha(X_h)\ge1`$ for
every positive root. The remaining compact directions commute
with $`X_h`$. The differences $`X_i-Z_i`$ lie in the minimal
parabolic. If the Lie algebra is compact, normalized induction
from a real parabolic is the identity, so the generation
claim in that case is immediate.

**Theorem 34.3.** Let $`D`$ be an algebraic pair module for
which the compact form conditions, integral span and the
adapted brackets hold. Let $`q:D\to F`$ be a linear map to a
finite-dimensional complex vector space. Suppose

$$
 \bigcap_{k\in K}\ker(q\rho(k))=0,\qquad
 (X_i-Z_i)\ker q\subseteq\ker q\quad\text{for every }i.
$$

Then some finite-dimensional compact spectral subspace meets
every nonzero pair submodule of $`D`$ nontrivially. If, in
addition, $`D\simeq V^\vee`$ for an algebraic pair module $`V`$,
then $`V`$ is finitely generated over $`U(\mathfrak g)`$.

**Proof.** Work on the underlying real spaces. Choose a basis
$`q_m`$ of the annihilator of $`\ker q`$. The annihilator is
finite dimensional. Its joint kernel is $`\ker q`$, and
precomposition with $`X_i-Z_i`$ preserves it. Thus there are
real constants $`e_{iml}`$ with

$$
 q_m X_i-q_m Z_i=\sum_l e_{iml}q_l.
$$

Choose common bounds for these constants and the structure
constants as in Proposition 32.5.

Let $`D'\ne0`$ be a pair submodule. Each nonzero finite-dimensional
compact submodule of $`D'`$ contains an eigenvector of $`C`$ with
real eigenvalue by Lemma 32.2. Such compact submodules exist
by local finiteness. Theorem 33.7 gives finite dimension of
each $`D_{\le b}`$. Among eigenvalues at most any one occurring
eigenvalue there are therefore only finitely many, since
eigenvectors of distinct eigenvalues are linearly independent.
Let $`c`$ be the least real eigenvalue on $`D'`$. Choose a nonzero
finite-dimensional compact submodule $`W`$ of its eigenspace.
Enlarge $`W+\sum_i X_iW`$ to a finite-dimensional compact
submodule $`U`$ of $`D'`$. This is possible by taking the compact
spans of a basis. Write $`J:W\hookrightarrow U`$ for inclusion.
Some $`q_m J`$ is nonzero by compact stability and separation.

On $`W`$ and $`U`$ the restrictions of the compact directions
are precisely the differentiated actions, as in Lemma 33.3.
The adapted brackets give the relations of Proposition 32.5
with $`P_i=X_i|_W`$. Every real eigenvalue on $`U`$ is at least
$`c`$. For $`c\ge1`$, Proposition 32.5 gives a bound independent
of $`D'`$. Taking its maximum with one proves the first assertion.

Identify the resulting finite-dimensional space with a space
$`S`$ of forms on $`V`$. Choose a finite-dimensional subspace of
$`V`$ separating $`S`$ by taking preimages of a basis of the image
of $`V\to S^*`$. Enlarge this subspace to a finite-dimensional
compact submodule $`L`$. If the pair submodule generated by $`L`$
were proper, its annihilator in $`V^\vee`$ would be nonzero by
restricted dual separation. That annihilator is a pair
submodule, hence meets $`S`$ nontrivially, contrary to the choice
of $`L`$. Since $`L`$ is compact stable, $`U(\mathfrak g)L`$ is
already a pair submodule. This proves finite generation.
$`\square`$

**Lemma 34.4.** Let $`(\mathfrak l,H)`$ be a reductive Levi
pair with a minimal nilradical $`\mathfrak u_M`$ and an
Iwasawa grading as in §28. Suppose its split subspace
normalizes $`\mathfrak u_M`$. If $`E`$ is irreducible admissible,
then $`E/\mathfrak u_ME`$ is finite dimensional and nonzero,
and the $`H`$-translates of the quotient map separate points.

**Proof.** The finite-dimensional $`H`$-span of any nonzero
vector generates $`E`$ over the enveloping algebra. Apply §26
for finiteness and §27 for nonvanishing. The Lie normalizer
$`\mathfrak p_M`$ of $`\mathfrak u_M`$ preserves $`\mathfrak u_M E`$
by the identity $`Z(Yv)=[Z,Y]v+Y(Zv)`$. Moreover
$`\mathfrak l=\mathfrak p_M+\mathrm{Lie}H`$ by hypothesis.
The common kernel of all pair translates of the quotient
map is a proper pair submodule of $`E`$, hence zero. The
compact separation lemma for this sum decomposition implies
the assertion. Indeed, the intersection of the $`H`$-translates
of the kernel is $`H`$-stable and stable under
$`\mathrm{Lie}H`$. For $`Z\in\mathfrak l`$, conjugate $`Z`$
by each $`h\in H`$ and use the sum decomposition at $`hv`$. The
$`\mathfrak p_M`$ term preserves the kernel, and the compact
term preserves the common kernel. Thus the common kernel
is a pair submodule. $`\square`$

**Theorem 34.5.** Let $`P`$ be a parabolic with the algebraic
splitting of §4, and let $`E`$ be an irreducible admissible
Levi module satisfying the hypotheses of Lemma 34.4. Assume
the compact form conditions, integral span and the adapted
brackets of Definition 34.1 for the ambient pair. Suppose
that each $`X_i-Z_i`$ lies in the parabolic and projects into
the Lie normalizer of $`\mathfrak u_M`$. For every invariant
Lie character $`\nu`$ of the Levi trivial on the compact Lie
algebra, both

$$
 V=I_P(E,\nu),\qquad D=I_P(E^\vee,-\nu)
$$

are Harish–Chandra modules.

**Proof.** Compact induction gives admissibility, and the
compact pairing gives $`D\simeq V^\vee`$. Since $`E^\vee`$
is irreducible admissible, Lemma 34.4 applies to $`E^\vee`$.
Compose evaluation at the identity of $`D`$ with the map
to $`E^\vee/\mathfrak u_M E^\vee`$, and call the result $`q`$.
If $`q(\rho(k)v)=0`$ for every $`k`$, use first $`hk`$ with $`h\in H`$.
Equivariance of evaluation and Lemma 34.4 show that the
evaluation of $`\rho(k)v`$ is zero for every $`k`$. Compact
separation for induction now gives $`v=0`$. The parabolic
action on evaluation is the Levi action plus the character
and half-trace terms. The normalizer preserves
$`\mathfrak u_M E^\vee`$, and scalar operators do as well.
Consequently every $`X_i-Z_i`$ preserves $`\ker q`$. Theorem 34.3
gives finite generation of $`V`$. Applying this conclusion to
$`E^\vee`$ and $`-\nu`$ gives finite generation of $`D`$. $`\square`$

**Corollary 34.6.** In Theorem 24.8 assume the two Iwasawa
gradings for the ambient pair and the Levi pair, with the
minimal nilradicals occurring in the Bruhat expansion.
Assume the geometric conditions of Theorem 34.5. Then the
finite generation hypotheses in Theorem 24.8 and the
nonvanishing hypothesis on the minimal Levi quotient may be
omitted. In particular, the image of the long operator is
the unique irreducible Langlands quotient and the standard
operators admit a coherent choice for which every admissible
length-additive Weyl factorization holds exactly.

**Proof.** Theorem 34.5 gives both Harish–Chandra modules.
The ambient Iwasawa grading and §26 give finite generation
of $`D`$ over the enveloping algebra of the minimal nilradical.
Apply Lemma 34.4 to $`E^\vee`$, and then Theorem 24.8.
$`\square`$

**Remark 34.7.** The generation argument is independent of
the chamber containing $`\nu`$. The conclusion about the
long operator in Corollary 34.6 uses the strict chamber,
tempered exponent, minimal Bruhat expansion, dualizing
and parabolic geometry assumptions of Theorem 24.8.
No regular refinement of the grading, countability of a
localized filtration or choice of a distinguished compact
type is required in Corollary 34.6.

## 35. Specialization of powers of a nilradical

**Definition 35.1.** Let $`\mathfrak u`$ be a finite-dimensional
nilpotent complex Lie algebra. Write $`\mathfrak u^jW`$ for the
span of products of $`j`$ elements of $`\mathfrak u`$ applied to
a module $`W`$, with $`\mathfrak u^0W=W`$. A grading operator $`A`$
with weights in $`S\subset\mathbb R`$ is an endomorphism such
that $`\mathfrak u`$ is spanned by elements $`Y`$ for which
$`[A,\sigma(Y)]=s_Y\sigma(Y)`$ with $`s_Y\in S`$. Here $`\sigma`$ is
the action. A grading preserves every $`\mathfrak u^jW`$.

For a fixed space $`V`$, a family $`C_z`$ of endomorphisms is
affine if $`C_z=C_0+z(C_1-C_0)`$ for every $`z\in\mathbb C`$. A
family $`\sigma_z`$ of Lie actions is affine if this holds for
each $`\sigma_z(Y)`$. A grading of the family will always use a
common spanning set with weights independent of $`z`$. We use
$`\mathfrak u_z^j V`$ for the powers defined by $`\sigma_z`$.

**Lemma 35.2.** Suppose $`W`$ is countably spanned over
$`\mathbb C`$, $`T\in\mathrm{End}\thinspace W`$ and $`L`$ is a
$`T`$-stable subspace. Suppose $`f\in L+(T-z)W`$ for uncountably
many $`z`$. Then there exist $`m\geq0`$ and $`y\in W`$ such that

$$
 T^my\in L,\qquad y-f\in TW .
$$

**Proof.** Write bars for images in $`W/L`$. If no nonzero
polynomial annihilates $`\bar f`$, choose $`w_z`$ satisfying
$`(T-z)\bar w_z=\bar f`$ for the indicated parameters. In any
finite relation $`\sum_i c_i\bar w_{z_i}=0`$ with distinct
$`z_i`$, application of $`\prod_i(T-z_i)`$ shows that
$`\sum_i c_i\prod_{k\ne i}(X-z_k)`$ annihilates $`\bar f`$.
This polynomial must vanish identically. Its value at $`z_i`$
gives $`c_i=0`$, contradicting countable dimension. Write a
nonzero annihilator as $`X^m q(X)`$ with $`q(0)\ne0`$ and put
$`y=q(0)^{-1}q(T)f`$. $`\square`$

**Lemma 35.3.** Suppose $`T`$ is an injective endomorphism
of a $`\mathfrak u`$-module $`W`$, commuting with the action and
with a grading $`A`$ having weights in a finite set contained
in $`[\epsilon,\infty)`$ for some $`\epsilon>0`$. Suppose
$`V=W/TW`$ is finitely generated over $`U(\mathfrak u)`$.
For each $`j\geq0`$ there exists $`d\geq0`$ such that, for every
$`m\geq0`$ and $`y\in W`$,

$$
 T^my\in\mathfrak u^dW
 \quad\Longrightarrow\quad
 y\bmod TW\in\mathfrak u^j V .
 \tag{35.1}
$$

**Proof.** The quotients $`V/\mathfrak u V`$ and
$`V/\mathfrak u^j V`$ are finite dimensional. Choose nonzero
polynomials $`p,q`$ respectively annihilating the induced
grading on these two spaces. Choose $`b,c\in\mathbb R`$ such
that the real parts of the roots of $`p`$ are at least $`b`$
and those of the roots of $`q`$ are at most $`c`$. Fix $`d`$ with
$`b+d\epsilon>c`$.

Let $`W_m=W/T^{m+1}W`$. The images of $`T^r F`$ for
$`0\leq r\leq m`$ generate $`W_m`$, where $`F`$ lifts any finite
set of generators of $`V`$. Indeed, the successive quotients
of the $`T`$-filtration are generated by the respective
images. Moreover,

$$
 p(A)W\subseteq\mathfrak u W+TW,\qquad
 p(A)^{m+1}W\subseteq\mathfrak u W+T^{m+1}W .
$$

The second inclusion follows by induction using the stability
of $`\mathfrak u W`$ and commutation with $`T`$. Thus $`p^{m+1}`$
annihilates the grading on the first ordinary quotient of $`W_m`$.

Multiplication by $`T^m`$ induces an injection
$`i_m:V\to W_m`$ because $`T`$ is injective. Set $`U=i_m V`$,
$`L=i_m(\mathfrak u^j V)`$. The Artin–Rees theorem of §6 gives
$`U\cap\mathfrak u^r W_m\subseteq L`$ for sufficiently large $`r`$.
We claim this holds for $`r=d`$. For $`r\geq d`$, §23 gives an
annihilator $`p_r`$ on
$`\mathfrak u^r W_m/\mathfrak u^{r+1}W_m`$ with roots of real
parts at least $`b+r\epsilon>c`$. Write $`u q+v p_r=1`$.
For $`w\in U\cap\mathfrak u^r W_m`$ we have
$`u(A)q(A)w\in L`$ and $`v(A)p_r(A)w\in U\cap\mathfrak u^{r+1}W_m`$.
Descending induction proves the claim. Apply the claim to
$`i_m(y\bmod TW)`$ and use injectivity. $`\square`$

**Theorem 35.4.** Let $`\sigma_z`$ be an affine family on $`V`$
with an affine grading $`A_z`$ as in Lemma 35.3. Suppose $`V`$
at zero is finitely generated over $`U(\mathfrak u)`$. For each
$`j\geq0`$ there exists $`d\geq0`$ such that every vector polynomial
$`f\in V[z]`$ satisfies

$$
 f(z)\in\mathfrak u_z^d V\space\text{for uncountably many }z
 \quad\Longrightarrow\quad f(0)\in\mathfrak u_0^j V.
 \tag{35.2}
$$

**Proof.** Give $`W=V[z]`$ the action and grading defined by the
affine families, and let $`T`$ be multiplication by the variable.
All identities hold by evaluating at every complex number.
The quotient $`W/TW`$ is the module at zero. Choose $`d`$ by
Lemma 35.3. The module at zero is countably spanned by finite
products of generators applied to finitely many vectors. Hence
$`W`$ is countably spanned. Evaluation at $`z`$ has kernel $`(T-z)W`$
and carries $`\mathfrak u^d W`$ onto $`\mathfrak u_z^d V`$.
Lemma 35.2 with $`L=\mathfrak u^d W`$ gives $`T^m y\in L`$ and
$`y(0)=f(0)`$. Equation (35.1) proves (35.2). $`\square`$

## 36. Relative ordinary exponents and the simple quotient

**Definition 36.1.** In the setting of Theorem 35.4 let $`B_z`$
be a second affine grading, with weights in a finite subset
$`S`$ of $`\mathbb R_{\geq0}`$. Write $`L_\chi=\chi-\mathbb R_{\geq0}`$.
Let $`U\subseteq V`$ be invariant under $`\sigma_z,A_z,B_z`$ for
all $`z`$. A relative ordinary exponent at $`z`$ is an eigenvalue
of the transpose of $`B_z`$ on $`(U/\mathfrak u_z U)^*`$.
Equivalently, it is a number $`\mu`$ for which a linear form
$`f`$ on $`V`$ is nonzero on $`U`$ and satisfies

$$
 f(\sigma_z(Y)v)=0,\qquad f(B_zv)=\mu f(v)
 \quad(Y\in\mathfrak u,\space v\in U).
 \tag{36.1}
$$

The equivalence follows by extending a linear form from $`U`$.
The extension need satisfy neither equation outside $`U`$.

**Theorem 36.2.** Suppose $`V`$ is finitely generated over
$`U(\mathfrak u)`$ at zero and at every $`z`$ in an uncountable
set $`D\subseteq\mathbb C`$. Let $`(r_i,s_i)_{i\in I}`$ be a
countable family in $`\mathbb C^2`$ with $`r_i\notin L_\chi`$
for every $`i`$. Suppose each relative ordinary exponent at
each $`z\in D`$ belongs to $`\lbrace r_i+zs_i:i\in I\rbrace`$. For every
$`j\geq0`$ there exists a polynomial $`p`$ without zeros on
$`L_\chi`$ such that

$$
 p(B_0)U\subseteq\mathfrak u_0^j U .
 \tag{36.2}
$$

Consequently for every $`\mathfrak u_0`$-torsion functional
$`f`$ on $`V`$ there is such a polynomial with $`f(p(B_0)U)=0`$.

**Proof.** The enveloping algebra of $`\mathfrak u`$ is
Noetherian, so the restrictions to $`U`$ are finitely generated
at the indicated points. Apply Theorem 35.4 to $`U`$ and $`j`$
to obtain $`d`$. At $`z\in D`$, all eigenvalues of the induced
operator on $`U/\mathfrak u_z^d U`$ belong to

$$
 \Big\lbrace r_i+zs_i+t_1+\cdots+t_m:
       i\in I,\space0\leq m<d,\space t_k\in S\Big\rbrace.
$$

Indeed each graded layer is a quotient of copies of the
first ordinary quotient with the grading shifted by the
weights of products of homogeneous generators. To see this,
send $`v\bmod\mathfrak u_z U`$ to the class of such a product
applied to $`v`$ in the appropriate layer. The commutator
identity gives the shift, and the images span. A finite
number of copies suffices by finite dimensionality.

By the characteristic polynomial identity we may choose a
finite list of these affine functions, allowing repetitions,
such that the corresponding product of linear factors
annihilates the quotient. There are countably many lists.
Thus one list works at an uncountable subset of $`D`$. Denote
its product by $`p_z(X)`$. Apply Theorem 35.4 to each vector
polynomial $`p_z(B_z)v`$, $`v\in U`$. The resulting inclusion is
(36.2) with $`p=p_0`$. A sum of nonnegative shifts cannot
move a constant term onto $`L_\chi`$. For the last assertion,
choose $`j`$ with $`f(\mathfrak u_0^j V)=0`$ and use the inclusion
$`\mathfrak u_0^j U\subseteq\mathfrak u_0^j V`$. $`\square`$

**Theorem 36.3.** Let $`D_z=I_P(F,\lambda_z)`$ be an affine family
of normalized inductions on a common compact realization, with
$`F`$ irreducible and admissible. Suppose the minimal nilradical
$`\mathfrak u`$ is spanned by positive directions for a central
Levi element $`a`$ in the parabolic radical and by a Levi
nilradical $`\mathfrak u_M`$ spanned by nonzero root directions.
Assume $`F/\mathfrak u_M F\ne0`$. Let $`H`$ be the height of an
Iwasawa decomposition for $`\mathfrak u`$, with $`H\in\mathfrak p`$.
Assume $`D_z`$ is finitely generated over $`U(\mathfrak u)`$ for
all $`z`$. Write $`q`$ for evaluation at one and let $`a`$ act on
$`F`$ by $`\omega_F`$. Put

$$
 U=\ker q,\qquad
 \chi=\lambda_0(a)+\rho_P(a)+\omega_F .
$$

Assume the hypothesis on relative ordinary exponents in
Theorem 36.2 for $`B_z=\sigma_z(a)`$. Then $`D_0`$ is monoform.

**Proof.** The infinitesimal action $`\sigma_z`$ is affine by
the compact evaluation formula of §10. The subspace $`U`$ is
parabolic invariant. The height $`H`$ grades the minimal
nilradical with positive integral weights. The element $`a`$
has nonnegative real weights on the second spanning family
by centrality in the Levi. If a homomorphism presents the
minimal nilradical by its image, lift the two homogeneous
spanning families separately and adjoin the kernel. Elements
of the kernel act by zero, so their assigned weights are
arbitrary. In each case one may retain a finite spanning
subset. Apply Theorem 36.2 with $`A_z=\sigma_z(H)`$.
The equivalence with canonical induction respects evaluation
and all nilradical powers. Thus the torsion tests pass to
the canonical induction by precomposition. The argument of
Proposition 23.2 proves monoformness. $`\square`$

**Corollary 36.4.** For $`F=E^\vee`$ and $`\lambda_0=-\nu`$,
the hypotheses of Theorem 36.3 imply the simple quotient
and multiplicity assertions of Corollary 23.3 whenever
$`I_P(E,\nu)`$ is finitely generated. Under the parabolic
geometry and dualizing hypotheses of Theorem 24.8 they
also imply its long-image and Weyl product assertions.
Under the compact and Iwasawa hypotheses of Corollary 34.6
the finite generation and ordinary nonvanishing conditions
follow for the whole family.

**Proof.** Apply Theorem 36.3 in place of Proposition 23.2
in the proofs of Corollary 23.3 and Theorem 24.8. The
last assertion follows by applying §34 at each parameter.
$`\square`$

## 37. Finite linear systems at the reciprocal parameter

Let $`M`$ be a complex vector space, $`T`$ a linear endomorphism
and $`F\subseteq M`$ a subspace.

**Definition 37.1.** Write $`\mathcal R_T(F)`$ for the union
of all finite-dimensional subspaces $`W`$ of $`M`$ satisfying

$$
 W\subseteq F+TW.
 \tag{37.1}
$$

Write $`R=\mathcal R_T(F)`$ when $`F,T`$ have been specified.

**Lemma 37.2.** The set $`R`$ is a $`T`$-stable subspace containing
$`F`$. For a linear map $`L:M\to M'`$ and a subspace $`B\subseteq M'`$,
each finite-dimensional subspace $`A\subseteq L(R)+B`$ lies in
$`L(W)+B`$ for some $`W`$ as in (37.1). Moreover,

1. if $`A\subseteq M`$ is finite dimensional and $`A\subseteq R+TA`$,
   then $`A\subseteq R`$,
2. if $`F`$ is finite dimensional and $`F\subseteq TR`$, every
   element of $`R`$ belongs to a finite-dimensional $`T`$-stable
   subspace.

**Proof.** The spaces satisfying (37.1) are closed under
finite sums. Each line in $`F`$ satisfies (37.1). If $`W`$ satisfies
(37.1), so does $`W+TW`$. These observations give the first
assertion. For each vector of a basis of $`A\subseteq L(R)+B`$,
choose an expression $`L(x)+b`$ with $`x\in R`$ and $`b\in B`$.
The sum of finitely many spaces as in (37.1) contains all
the chosen $`x`$.

In assertion 1 we may thus choose $`W`$ with $`A\subseteq W+TA`$.
Then $`A+W\subseteq F+T(A+W)`$. In assertion 2 choose $`W`$ with
$`F\subseteq TW`$. Now $`W\subseteq TW`$, whence $`W=TW`$ by
finite dimensionality. If $`x\in R`$, choose a finite-dimensional
$`A`$ containing $`x`$ with $`A\subseteq F+TA`$. Then
$`A+W\subseteq T(A+W)`$ and the same dimension argument applies.
$`\square`$

**Lemma 37.3.** Let $`V`$ be a complex vector space. Suppose
$`\Phi:V[t]\to M`$ is linear and $`\Phi(tx)=T\Phi(x)`$, where
$`V[t]`$ denotes the space of polynomials with coefficients in
$`V`$. Put $`\phi(v)=\Phi(v)`$ for constant polynomials. Suppose
$`U\subseteq V`$ is finite dimensional and for each $`u\in U`$
there is a polynomial $`x\in U[t]`$ with $`x(0)=u`$ and
$`\Phi(x)\in R`$. Then $`\phi(U)\subseteq R`$.

**Proof.** Put $`A=\phi(U)`$. For a polynomial $`y\in U[t]`$
we have $`\Phi(y)\in\mathcal R_T(A)`$ by $`T`$-stability. Write
$`x=u+ty`$ to obtain $`A\subseteq R+T\mathcal R_T(A)`$. By
Lemma 37.2 there is a finite-dimensional $`W\subseteq A+TW`$
with $`A\subseteq R+TW`$. Consequently $`W\subseteq R+TW`$,
so $`W\subseteq R`$. The conclusion follows. $`\square`$

**Proposition 37.4.** Suppose $`V`$ is an admissible rational
representation of a linearly reductive group $`K`$, with action
$`\rho`$. Put

$$
 \mathcal W=\lbrace x\in V[t]:\Phi(\rho(k)x)\in R
                     \text{ for every } k\in K\rbrace,\qquad
 \mathcal W(0)=\lbrace x(0):x\in\mathcal W\rbrace.
$$

Then $`\mathcal W`$ and $`\mathcal W(0)`$ are $`K`$-stable,
$`t\mathcal W\subseteq\mathcal W`$, and
$`\mathcal W(0)=V`$ implies $`\phi(V)\subseteq R`$.

**Proof.** The stability assertions follow immediately from
the definition and $`TR\subseteq R`$. Each vector is contained
in a finite sum $`U`$ of full isotypic subspaces. The sum is
finite dimensional by admissibility. Write $`p`$ for the
projection onto $`U`$ along the other isotypic subspaces.
It commutes with every compact endomorphism. By the Jacobson
density theorem applied to the semisimple group algebra
module $`V`$, on any prescribed finite-dimensional subspace
$`p`$ agrees with a finite linear combination of operators
$`\rho(k)`$. Indeed one applies the theorem to a basis of
that subspace and the endomorphism $`p`$ of $`V`$ over the
commutant.

Suppose $`\mathcal W(0)=V`$. Given $`u\in U`$ choose
$`x\in\mathcal W`$ with $`x(0)=u`$. Applying the preceding
observation to the span of its coefficients gives
$`px\in\mathcal W`$. Now $`px\in U[t]`$ and $`(px)(0)=u`$.
Apply Lemma 37.3. $`\square`$

**Lemma 37.5.** Let $`D\subseteq\mathbb C^\times`$ and
$`M=\mathbb C^D`$. Define $`(Tf)(z)=z^{-1}f(z)`$. Every member
of a finite-dimensional $`T`$-stable subspace of $`M`$ is
supported on a finite subset of $`D`$. Suppose further that
$`V`$ is countably spanned and $`f_z\in V^*`$ is nonzero for
each $`z\in D`$. If $`\phi(v)(z)=f_z(v)`$ satisfies
$`\phi(V)\subseteq R`$, where $`F`$ is finite dimensional and
$`F\subseteq TR`$, then $`D`$ is countable.

**Proof.** If $`p`$ is the characteristic polynomial of $`T`$
on the given subspace, Cayley–Hamilton gives
$`p(z^{-1})f(z)=0`$. There are only finitely many possible
$`z`$ with $`p(z^{-1})=0`$. For the second assertion apply
Lemma 37.2 to $`\phi(v)`$ for each vector of a countable
spanning family. The supports so obtained cover $`D`$ by
nonvanishing of the $`f_z`$. $`\square`$

## 38. Polynomial sections and evaluation at the identity

Use the compact realization and hypotheses of §10. Write
$`\mathfrak k,\mathfrak l,\mathfrak p`$ as subalgebras of
$`\mathfrak g`$. We allow any slope $`\eta`$ satisfying the
following identities from §10. It vanishes on $`\mathfrak k`$
and on the parabolic radical. Its restriction to the Levi
is the slope of $`\nu_z`$. The centred orbit functions

$$
 F_X(k)=\eta(\mathrm{Ad}(k)X)-\eta(X)
 \quad (X\in\mathfrak g)
$$

generate the algebra $`\mathcal A=\mathbb C[K]^H`$ of regular
functions invariant under left translation by the compact
Levi subgroup $`H`$. For $`Y\in\mathfrak l`$ we have
$`F_Y\in\mathfrak m^2`$, where $`\mathfrak m`$ is the ideal
of $`\mathcal A`$ of functions vanishing at the identity.
Use the operators $`D_X,L_X`$ of Lemma 10.2. Thus $`L_X`$ acts
by multiplication by $`F_X`$ and $`qD_XL_Y`$ is a scalar
multiple of $`q`$.

**Lemma 38.1.** Put $`U=\ker q`$. Then

$$
 U=\sum_{X\in\mathfrak g} L_X V,\qquad
 L_Y V\subseteq\sum_{X\in\mathfrak g} L_X U
 \quad(Y\in\mathfrak l).
 \tag{38.1}
$$

**Proof.** For a scalar $`a\in\mathcal A`$ write $`m_a`$ for
multiplication by $`a`$. Since $`F_X(1)=0`$ and the $`F_X`$
generate $`\mathcal A`$, the ideal $`\mathfrak m`$ is generated
by the $`F_X`$. The first sum is therefore $`\mathfrak m V`$,
which is contained in $`U`$. Choose an $`H`$-equivariant linear
section $`s`$ of $`q`$, using complete reducibility. For $`v\in U`$
the function

$$
 k\longmapsto \rho(k^{-1})s(q\rho(k)v)
$$

is regular, left $`H`$-invariant and takes values in a fixed
finite-dimensional subspace. Indeed the translates of $`v`$
span a finite-dimensional space, as do the translates of
the image of this space under $`s q`$. Expand in a basis of
the latter space as $`\sum_i a_i(k)v_i`$. All $`a_i`$ vanish at
one. Applying $`q\rho(k)`$ gives $`v=\sum_i m_{a_i}v_i`$ by
separation. This proves the first identity. The second
follows from $`F_Y\in\mathfrak m^2`$. $`\square`$

**Definition 38.2.** Use $`M,T,R,\Phi,\phi,\mathcal W`$ as in
§37 and suppose $`T`$ is injective. For $`x\in\mathcal W`$ a
polynomial section $`y`$ has symbol $`b:K\to\mathbb C`$ relative
to $`x`$ if for each $`k\in K`$,

$$
 \begin{aligned}
 q\rho(k)y(0)&=b(k)q\rho(k)x(0),\\
 \Phi(\rho(k)y)&\equiv b(k)\Phi(\rho(k)x)\pmod{TR}.
 \end{aligned}
 \tag{38.2}
$$

Such a $`y`$ belongs to $`\mathcal W`$ since $`TR\subseteq R`$.

**Lemma 38.3.** Suppose $`\mathfrak g=\mathfrak b+\mathfrak k`$
as sets, with $`\mathfrak b\subseteq\mathfrak p`$, and for
each $`Y\in\mathfrak b`$ there is $`c_Y\in\mathbb C`$ such that

$$
 \phi L_Yv+T\phi(D_Y-c_Y)v\in TR\qquad(v\in V).
 \tag{38.3}
$$

Then $`(L_X+tD_X)x`$ has symbol $`F_X`$ relative to every
$`x\in\mathcal W`$. Two sections with the same symbol relative
to $`x`$ differ by $`t z`$ with $`z\in\mathcal W`$.

**Proof.** Let $`w=\rho(k)x`$ and write
$`\mathrm{Ad}(k)X=Y+Z`$ with $`Y\in\mathfrak b`$,
$`Z\in\mathfrak k`$. The translate of $`(L_X+tD_X)x`$ equals

$$
 F_X(k)w+L_Y w+t(D_Y-c_Y)w+t(c_Yw+D_Zw).
$$

The middle two terms have sum in $`\Phi^{-1}(TR)`$ by
(38.3), linearity and stability under powers of $`T`$.
The compact differential $`D_Z`$ commutes with every compact
endomorphism by differentiation. On the finite-dimensional
span of the coefficients of $`w`$ it therefore agrees with a
linear combination of translations as in Proposition 37.4.
Hence $`\Phi(D_Zw)\in R`$, proving the second relation in
(38.2). The first follows from the multiplication formula
for $`L_X`$. Two sections with equal symbols have the same
constant term by separation. Their difference is $`tz`$ for
a polynomial $`z`$. Now $`T\Phi(\rho(k)z)\in TR`$ for every
$`k`$, whence $`z\in\mathcal W`$ by injectivity. $`\square`$

**Proposition 38.4.** Suppose (38.3) holds, $`E`$ is irreducible
and admissible, and $`\mathcal W(0)\ne0`$. Then
$`\mathcal W(0)=V`$ and $`\phi(V)\subseteq R`$.

**Proof.** Both equations of (38.2) are compatible with
addition and scalar multiplication. Successive applications
give the product of the symbols. Hence every $`b\in\mathcal A`$
occurs relative to each $`x\in\mathcal W`$, so $`\mathcal W(0)`$
is stable under $`\mathcal A`$.

Fix $`v=x(0)`$ and $`Y\in\mathfrak l`$. Express $`F_Y`$ as a sum of
$`F_i F_j b`$ with $`i,j\in\mathfrak g`$ and $`b\in\mathcal A`$.
For a summand choose $`w`$ with symbol $`b`$ relative to $`x`$.
Write $`A_i(t)=L_i+tD_i`$. Then

$$
 q A_i(t) A_j(t)w(t)=t\thinspace qD_i A_j(t)w(t),
 \qquad qD_i L_j w(0)=c_{ij}b(1)qv
$$

where $`qD_i L_j=c_{ij}q`$. Summing yields a section $`y`$ with
symbol $`F_Y`$ and $`q y(t)=tu(t)`$, with $`u(0)=c qv`$ for some
$`c`$. By Lemma 38.3, $`A_Y(t)x(t)-y(t)=tz(t)`$ with
$`z\in\mathcal W`$. Apply $`q`$, cancel $`t`$ and evaluate at zero.
It follows that $`q(z(0)+cv)=qD_Yv`$.

Thus $`q\mathcal W(0)`$ is stable under $`\mathfrak l`$, since
the normalized evaluation law differs from the Levi action
by a scalar. It is $`H`$-stable and nonzero by $`K`$-stability
and separation. Irreducibility implies $`q\mathcal W(0)=E`$.
By Lemma 10.3, $`\mathcal W(0)=V`$. The compact realization is
admissible by reciprocity. Proposition 37.4 proves the last
assertion. $`\square`$

## 39. The inducing slope and ordinary forms

Keep the compact family of §38. Write $`\sigma_z(X)`$ for the
infinitesimal action, so that

$$
 \sigma_z(X)=D_X+z(\eta(X)\mathrm{id}+L_X).
$$

Write $`\mathfrak n`$ for the nilradical of $`\mathfrak p`$,
$`\mathfrak u_M`$ for a minimal nilradical in $`\mathfrak l`$,
and $`\mathfrak u=\mathfrak n+\mathfrak u_M`$. Fix a spanning
family $`J`$ of root vectors in $`\mathfrak u_M`$. We require
that each $`Y\in J`$ satisfy $`[Z,Y]=cY`$ for some $`Z\in\mathfrak l`$
and some $`c\ne0`$. The Levi action on $`E`$ before twisting is
denoted by $`d`$. Let $`E_j=\mathfrak u_M^j E`$ and $`B_j=q^{-1}E_j`$
for $`j\ge0`$. Throughout this section $`E`$ is irreducible and
admissible and $`V`$ is countably spanned, as follows from §10.
The subspace $`U=\ker q`$ is stable under $`\mathfrak p`$ at
every parameter by the parabolic transformation law.

**Lemma 39.1.** For all $`z\in\mathbb C`$ and $`j\ge0`$ one has

$$
 q(\mathfrak u^j V_z)=E_j,\qquad
 B_j=U+\mathfrak u^j V_z,\qquad
 B_{j+1}=U+\sum_{Y\in J}D_Y B_j .
$$

**Proof.** Evaluation is onto and kills $`\mathfrak n V_z`$.
For $`Y\in J`$ both $`\nu_z`$ and the half trace vanish on $`Y`$,
since they are Lie characters. Hence $`q\sigma_z(Y)=d(Y)q`$.
Apply these formulas successively to products of $`j`$ operators.
Taking the inverse image under $`q`$ gives the second identity.
The third follows from $`E_{j+1}=\sum_{Y\in J}d(Y)E_j`$ by
using the parameter zero. $`\square`$

**Lemma 39.2.** Fix a subset $`\mathfrak b\subseteq\mathfrak p`$
whose sum with $`\mathfrak k`$ is $`\mathfrak g`$, and constants
$`c_Y`$ for $`Y\in\mathfrak b`$. Fix $`j\ge0`$ and a finite-dimensional
complement $`S`$ to $`B_{j+1}`$. Let $`D\subseteq\mathbb C^\times`$.
Suppose that for every $`z\in D`$ a nonzero form $`f_z`$ on $`V`$
satisfies

$$
 \begin{aligned}
 f_z(S)&=0,& f_z(\mathfrak n V_z)&=0,\\
 f_z(\sigma_z(Y)v)&=(c_Y+z\eta(Y))f_z(v)
    &&(Y\in\mathfrak b,\space v\in B_{j+1}),\\
 f_z(\sigma_z(Y)v)&=0 &&(Y\in J,\space v\in B_j).
 \end{aligned}
 \tag{39.1}
$$

Then $`D`$ is countable.

**Proof.** Set $`M=\mathbb C^D`$, $`(Tg)(z)=z^{-1}g(z)`$ and
$`\phi(v)(z)=f_z(v)`$. The middle equation of (39.1) gives

$$
 \phi L_Yv+T\phi(D_Y-c_Y)v=0
 \qquad(Y\in\mathfrak b,\space v\in B_{j+1}).
 \tag{39.2}
$$

For each $`X\in\mathfrak g`$ there is $`Y\in\mathfrak b`$
with $`L_X=L_Y`$ because $`L_{\mathfrak k}=0`$. In particular
$`\phi L_X U\subseteq T\phi V`$. Lemma 38.1 gives
$`\phi L_{\mathfrak l}V\subseteq T\phi V`$. For $`X\in\mathfrak n`$
the radical equation gives $`\phi L_X=-T\phi D_X`$.
Since $`\mathfrak b\subseteq\mathfrak l+\mathfrak n`$, we have

$$
 \phi L_{\mathfrak g}V\subseteq T\phi V.
 \tag{39.3}
$$

Choose a nonzero $`v_0\in V`$ and take the sum $`F`$ of the spans
of $`\phi\rho(K)v_0`$, $`\phi D_{\mathfrak g}S`$, and
$`T^{-1}(\phi L_{\mathfrak g}S)\cap\phi V`$. Here each product
of subspaces denotes its linear span and $`T^{-1}`$ denotes
inverse image. This is a finite-dimensional subspace of
$`\phi V`$ by local finiteness, finite dimensionality of
$`\mathfrak g,S`$, and injectivity of $`T`$. Decomposing $`v`$
in $`B_{j+1}+S`$ and using (39.2), (39.3) and $`\phi S=0`$ gives

$$
 \phi L_Y v+T\phi(D_Y-c_Y)v\in TF
 \qquad(Y\in\mathfrak b,\space v\in V).
$$

Put $`R=\mathcal R_T(F)`$. The constant section $`v_0`$ belongs to
$`\mathcal W`$ of §37. Proposition 38.4 gives $`\phi V\subseteq R`$.

We claim that $`\phi V\subseteq TR`$. First, (39.3) and
Lemma 38.1 give $`\phi U\subseteq TR`$. For $`v\in U`$,
$`D_Yv\in U`$ for every $`Y\in\mathfrak b`$. Equation (39.2)
therefore gives $`\phi L_{\mathfrak g}U\subseteq T^2R`$,
whence $`\phi L_{\mathfrak l}V\subseteq T^2R`$ by Lemma 38.1.
For $`Y\in J`$ the last identity of (39.1) gives
$`T\phi D_Yv=-\phi L_Yv`$ on $`B_j`$ because $`\eta(Y)=0`$.
Injectivity gives $`\phi D_Y B_j\subseteq TR`$. Lemma 39.1
and $`\phi S=0`$ prove the claim. Now $`F\subseteq TR`$.
Lemma 37.5 gives countability of $`D`$. $`\square`$

**Proposition 39.3.** Suppose additionally that $`\mathfrak b`$
normalizes $`\mathfrak u`$ and $`V_z`$ is finitely generated
over $`U(\mathfrak u)`$ for $`z\in D`$. Suppose that for each
$`z\in D`$ a form $`f_z`$ is nonzero on $`U`$, annihilates
$`\mathfrak uU`$ and $`\mathfrak n V_z`$, and satisfies

$$
 f_z(\sigma_z(Y)v)=(c_Y+z\eta(Y))f_z(v)
 \quad(Y\in\mathfrak b,\space v\in U).
$$

Then $`D`$ is countable.

**Proof.** If $`D`$ is uncountable, Artin–Rees as in Lemma 6.2
and countability of the positive integers give an uncountable
subset and a common $`j\ge0`$ for which
$`U\cap\mathfrak u^{j+1}V_z\subseteq\mathfrak uU`$.
The quotient by $`\mathfrak u^{j+1}V_z`$ is finite dimensional
by finite generation and the Poincaré–Birkhoff–Witt theorem.
Hence $`B_{j+1}`$ has a fixed finite-dimensional complement $`S`$.
Extend $`f_z|_U`$ by zero on $`\mathfrak u^{j+1}V_z+S`$.
The intersection condition makes the extension well defined.
The eigenform equations hold on $`B_{j+1}`$ because each
$`\sigma_z(Y)`$ for $`Y\in\mathfrak b`$ preserves the indicated
power. Moreover $`\mathfrak n V_z\subseteq U`$ and
$`\sigma_z(J)B_j\subseteq\mathfrak u U+\mathfrak u^{j+1}V_z`$.
All the conditions of (39.1) hold, contrary to Lemma 39.2.
$`\square`$

**Definition 39.4.** Let $`H_y`$ be a family of commuting split
elements of $`\mathfrak l`$ normalizing $`\mathfrak u`$ such that
each element of $`\mathfrak g`$ is a sum of some $`H_y`$, an
element of $`\mathfrak u`$ and an element of $`\mathfrak k`$.
For a stable subspace $`W\subseteq V_z`$, an **ordinary weight**
$`\mu`$ of $`W/\mathfrak u W`$ is a simultaneous weight of the
transposed operators. Thus $`0\ne f\in W^*`$ satisfies
$`f(\mathfrak u W)=0`$ and $`f\sigma_z(H_y)=\mu(y)f`$ for all $`y`$.
An affine weight **occurs uncountably often** if the set of
parameters at which it is an ordinary weight is uncountable.

**Theorem 39.5.** Let $`H_x=a`$ be the grading element and let
$`d(a)=\omega\mathrm{id}`$. Set
$`\chi=\nu_0(a)+\rho_P(a)+\omega`$. Assume finite generation
over $`U(\mathfrak u)`$ at every parameter.
For the slope $`b(y)=\eta(H_y)`$ the following assertions hold.

1. If $`c(x)=\chi`$, then $`c+zb`$ is an ordinary weight of
   $`U/\mathfrak u U`$ at most countably often.
2. If $`c+zb`$ occurs uncountably often on $`V_z/\mathfrak u V_z`$,
   then $`y\mapsto c(y)-\nu_0(H_y)-\rho_P(H_y)`$ is an ordinary
   weight of $`E/\mathfrak u_M E`$.

**Proof.** For the first assertion take a witnessing form
on $`U`$ and extend it linearly to $`V`$. Write $`A=\sigma_z(a)`$
and $`\chi_z=\chi+z\eta(a)`$. We have
$`(A-\chi_z)V\subseteq U`$. If $`X\in\mathfrak n`$ satisfies
$`[a,X]=tX`$ with $`t>0`$, then $`\sigma_z(X)V\subseteq U`$ and

$$
 t f(\sigma_z(X)v)
 = f(A\sigma_z(X)v)-f(\sigma_z(X)Av)=0.
$$

Indeed the first term is $`\chi_z f(\sigma_z(X)v)`$ and
the same holds for the second since $`f(\mathfrak u U)=0`$.
Such $`X`$ span $`\mathfrak n`$. Apply Proposition 39.3 with
$`\mathfrak b=\lbrace H_y+X:X\in\mathfrak u\rbrace`$, dropping $`z=0`$.
Use a fixed decomposition for each member to specify its
constant term. The slope is well defined since
$`\eta(\mathfrak u)=0`$.

For the second assertion the radical equations already
hold on $`V`$. By Proposition 39.3, for all but countably
many parameters in the given set every witnessing form
vanishes on $`U`$. Choose one and factor it as $`f=Fq`$.
By Lemma 39.1, $`F(\mathfrak u_M E)=0`$, and $`F\ne0`$.
The evaluation identity

$$
 q\sigma_z(H_y)=(d(H_y)+\nu_z(H_y)+\rho_P(H_y))q
$$

gives the asserted exponent after cancellation of the
two slope terms. $`\square`$

## 40. A finite list of ordinary weights

Let $`\mathfrak s`$ be a complex semisimple Lie algebra with a
homomorphism $`j:\mathfrak s\to\mathfrak g`$. In the application
it is the inclusion of the derived algebra. Assume that for
each $`X\in\mathfrak g`$ there is $`Y\in\mathfrak s`$ with
$`[X-jY,j\mathfrak s]=0`$. Assume also that the action of each
$`k\in K`$ on $`j\mathfrak s`$ lifts to a Lie endomorphism of
$`\mathfrak s`$ fixing the centre of $`U(\mathfrak s)`$ pointwise.
Fix a Cartan subalgebra $`\mathfrak t\subseteq\mathfrak s`$
and an element $`\Delta\in\mathfrak t`$ on which every root has
nonzero real part. Write $`\mathfrak n^+`$ for the sum of the
root spaces with $`\mathrm{Re}\alpha(\Delta)>0`$,
$`\rho_{\mathbb C}`$ for their half sum, and $`W_{\mathbb C}`$
for the Weyl group.

**Definition 40.1.** A **Cartan refinement** of the minimal
nilradical and split directions of Definition 39.4 consists
of these data and $`Z_y\in\mathfrak t`$ with $`jZ_y=H_y`$, such
that

$$
 \mathfrak u\subseteq j\mathfrak n^+,\qquad
 [j(\mathfrak t+\mathfrak n^+),\mathfrak u]\subseteq\mathfrak u,
 \qquad [H_y,j\mathfrak n^+]\subseteq\mathfrak u.
$$

For induction from $`\mathfrak p`$ we require
$`j(\mathfrak t+\mathfrak n^+)\subseteq\mathfrak p`$.

**Lemma 40.2.** Suppose $`V`$ is finitely generated over
$`U(\mathfrak u)`$ and $`L\subseteq V`$ is invariant under
$`j(\mathfrak t+\mathfrak n^+)`$. A nonzero form annihilating
$`L+\mathfrak uV`$ and satisfying prescribed eigenform equations
for some of the $`H_y`$ can be replaced by a nonzero Cartan
eigenform satisfying the same equations and annihilating
$`L+(j\mathfrak n^+)V`$.

**Proof.** The forms satisfying the initial equations constitute
a finite-dimensional space, since $`V/\mathfrak uV`$ is finite
dimensional. The normalization and bracket conditions of
Definition 40.1 imply stability under precomposition with
$`\mathfrak t`$ and $`\mathfrak n^+`$. Choose an eigenform for
$`\Delta`$ with eigenvalue of least real part. Precomposition
with a root vector of weight $`\alpha`$ subtracts
$`\alpha(\Delta)`$ from that eigenvalue. Hence every positive
root vector annihilates this form under precomposition. The
subspace of all forms satisfying this extra vanishing is
nonzero and stable under the commuting Cartan transposes.
Take a simultaneous eigenvector. $`\square`$

**Lemma 40.3.** Suppose $`V`$ is irreducible and admissible.
Two nonzero Cartan eigenforms of weights $`\lambda,\mu`$
annihilating $`(j\mathfrak n^+)V`$ satisfy

$$
 \lambda-\rho_{\mathbb C}=w(\mu-\rho_{\mathbb C})
 \quad\text{for some }w\in W_{\mathbb C}.
$$

**Proof.** Every element of the centre of $`U(\mathfrak s)`$
commutes on $`V`$ with $`K`$ by the lifting assumption and with
$`\mathfrak g`$ by the assumption on brackets. It acts by a
scalar by Schur's lemma. In the Harish-Chandra projection
with the positive root factors on the left, a central element
$`z`$ differs from its projection by an element of
$`\mathfrak n^+U(\mathfrak s)`$. The two forms therefore recover
the same scalar by evaluation of the projection at $`\lambda`$
and $`\mu`$. For this choice of positive factors the
Harish-Chandra isomorphism gives all Weyl-invariant polynomials
in the argument shifted by $`-\rho_{\mathbb C}`$. They separate
Weyl orbits. This proves the assertion. $`\square`$

**Theorem 40.4.** Take a grading line (10.1), an irreducible
admissible inducing module $`E`$ with
$`E/\mathfrak u_M E\ne0`$, and the Cartan refinement above.
Assume finite generation of $`V_z`$ over $`U(\mathfrak u)`$ at
every $`z`$. Put $`\eta_{\mathfrak t}=\eta\circ j|_{\mathfrak t}`$.
Outside a countable set all ordinary weights of $`V_z/\mathfrak u V_z`$
belong to a single finite list of affine functions

$$
 c_w(y)+zb_w(y),\qquad b_w(y)=(w\eta_{\mathfrak t})(Z_y).
 \tag{40.1}
$$

Each retained function occurs uncountably often. For each
retained $`w`$, the functional $`w\eta_{\mathfrak t}`$ vanishes
on all $`X\in\mathfrak t`$ with $`jX\in\mathfrak k`$.

**Proof.** At zero, pull back a nonzero form on
$`E/\mathfrak u_M E`$ along $`q`$. By Lemma 39.1 it annihilates
$`U+\mathfrak u V_0`$. Apply Lemma 40.2 with $`L=U`$ and no
prescribed eigenvalues. The new form factors through $`q`$.
Write $`\psi`$ for its Cartan weight. Modulo $`U`$, the action
on the parabolic changes by the scalar $`z\eta`$.
The functional $`\eta`$ kills $`j\mathfrak n^+`$ since these
positive root vectors are brackets in the parabolic.
Thus the same form has Cartan weight
$`\psi+z\eta_{\mathfrak t}`$ and still kills
$`(j\mathfrak n^+)V_z`$ for every $`z`$.

By Theorem 10.7 the induced module is irreducible outside a
countable set. Compact reciprocity gives admissibility. At
each remaining parameter, apply Lemma 40.2 with $`L=0`$ to any
ordinary split weight, preserving all the split equations.
Lemma 40.3 gives a Cartan weight

$$
 \rho_{\mathbb C}+w(\psi-\rho_{\mathbb C})+
 z w\eta_{\mathfrak t}.
$$

Restricting to the $`Z_y`$ gives (40.1). Delete the parameters
belonging to any of the finitely many Cartan entries occurring
at most countably often.

Finally, fix $`X\in\mathfrak t`$ with $`jX\in\mathfrak k`$.
The action of $`jX`$ is independent of $`z`$. Every vector of a
countable spanning set is contained in a finite-dimensional
compact submodule. On this submodule only finitely many
eigenvalues of the transposed action are possible. A
nonconstant affine eigenvalue can thus occur on a form
nonzero on the given vector for only finitely many parameters.
Taking the union over the spanning set proves that each
retained slope vanishes at $`X`$. $`\square`$

## 41. Ordinary exponents of a submodule for the minimal radical

**Lemma 41.1.** Let $`A_y`$ be a commuting family of endomorphisms
of $`V`$ preserving subspaces $`U,L`$, with $`L`$ of finite
codimension. If there is a nonzero common eigenform on $`U`$
of weight $`\lambda`$ annihilating $`U\cap L`$, there is a
nonzero common eigenform on $`V`$ of the same weight annihilating
$`L`$.

**Proof.** We first prove a finite-dimensional assertion.
Let $`W`$ be a finite-dimensional space with commuting operators
$`T_y`$ and a nonzero form $`\ell`$ such that $`\ell T_y=\lambda(y)\ell`$.
Choose an invariant subspace $`W'`$ of least dimension on which
$`\ell`$ is nonzero. Take a simultaneous eigenvector $`v\ne0`$
in $`W'`$ of weight $`\mu`$. If $`\mu(y)\ne\lambda(y)`$, then
$`(T_y-\mu(y))W'`$ is invariant, is proper since $`v`$ lies in the
kernel, and has nonzero restriction of $`\ell`$. This is
impossible. Therefore $`\lambda`$ occurs on a simultaneous
eigenvector.

In $`L^\perp\subseteq V^*`$ take the space of forms satisfying
the eigenvalue equations on $`U`$. It is invariant under the
transposes by commutation. Extending the given form by zero
on $`L`$ and then linearly to $`V`$ shows that evaluation at
some $`u\in U`$ is nonzero on this space. Such evaluation is
a simultaneous eigenform there of weight $`\lambda`$. The
finite-dimensional assertion gives the desired form. $`\square`$

**Proposition 41.2.** Suppose $`V`$ is finitely generated over
$`U(\mathfrak u)`$ and $`U`$ is $`\mathfrak u`$-stable. Assume
that commuting operators $`A_y`$ preserve $`U`$ and that
$`\mathfrak u`$ acts by the span of a family of operators $`T_i`$
satisfying $`[A_y,T_i]=\alpha_i(y)T_i`$.
Every simultaneous weight on $`(U/\mathfrak u U)^*`$ has the
form

$$
 \mu+\alpha_{i_1}+\cdots+\alpha_{i_m}
 \tag{41.1}
$$

where $`m\ge0`$ and $`\mu`$ occurs on $`(V/\mathfrak u V)^*`$.
Every eigenvalue for a single $`A_x`$ on $`(U/\mathfrak u U)^*`$
is the $`x`$-coordinate of a simultaneous weight there.

**Proof.** The enveloping algebra is Noetherian, so
$`U/\mathfrak u U`$ is finite dimensional. The commuting
transposes preserve each eigenspace of one member of the
family. This proves the last assertion. For the first,
Artin–Rees gives $`d\ge1`$ so that the given form annihilates
$`U\cap\mathfrak u^d V`$. The subspace $`\mathfrak u^dV`$ is
invariant under the $`A_y`$ and has finite codimension.
Apply Lemma 41.1 to obtain a nonzero form on $`V`$ of the
same weight annihilating $`\mathfrak u^d V`$. If it does not
annihilate $`\mathfrak uV`$, precompose with some $`T_i`$
so that the result is nonzero. The new form annihilates
$`\mathfrak u^{d-1}V`$ and the commutator formula subtracts
$`\alpha_i`$ from its weight. Induction proves (41.1).
$`\square`$

**Corollary 41.3.** Assume the hypotheses of Theorems 39.5
and 40.4. Suppose $`\mathfrak u`$ is spanned by simultaneous
split root vectors with a countable set of labels and weights
$`\alpha_i`$ satisfying $`\alpha_i(x)\in\mathbb R_{\ge0}`$.
Assume that every recurring entry $`c+zb`$ of (40.1) satisfies

$$
 \mathrm{Re}\thinspace c(x)>\mathrm{Re}\chi
 \quad\text{or}\quad
 c(x)=\chi\space\text{ and }\space b(y)=\eta(H_y)\space\text{ for all }y.
 \tag{41.2}
$$

Then the relative ordinary exponents of §36 on the evaluation
kernel belong on an uncountable set of parameters to a
countable list $`r_j+zs_j`$ with
$`\mathrm{Re}\thinspace r_j>\mathrm{Re}\chi`$ for every $`j`$.

**Proof.** Apply Proposition 41.2 with $`U=\ker q`$ to each
ordinary exponent at $`x`$. There are only countably many
finite sequences of root labels. Since the shifts at $`x`$
are nonnegative real numbers, failure of strictness requires
the second alternative of (41.2) and a total shift zero at $`x`$.
For each such sequence, the corresponding affine weight on
all split directions can occur on the kernel only countably
often by Theorem 39.5. Delete the union of these countable
sets and use the strict entries of the remaining list.
$`\square`$

## 42. Reflection of recurring ordinary weights

Write $`\mathfrak u`$ for the nilradical of a fixed minimal
parabolic, $`\mathfrak a_0`$ for its complex split summand
and $`C`$ for its compact Levi subgroup. We denote elements of
$`\mathfrak a_0`$ by $`H_y`$ and put $`r(y)=\rho_0(H_y)`$, where
$`\rho_0`$ is half the trace on $`\mathfrak u`$. In this section
an ordinary weight of $`V`$ means a simultaneous eigenvalue on
the algebraic dual of $`V/\mathfrak u V`$ under precomposition
with the $`H_y`$.

**Lemma 42.1.** Let $`D\subset\mathbb C`$ be uncountable, let $`V`$
be a countably spanned rational $`C`$-module and let $`U_z\subsetneq V`$
be a $`C`$-submodule for every $`z\in D`$. There is an irreducible
finite-dimensional rational $`C`$-module $`T`$ such that
$`\mathrm{Hom}_C(V/U_z,T)\ne0`$ for uncountably many $`z\in D`$.

**Proof.** The vectors belonging to $`U_z`$ for all but countably
many $`z\in D`$ form a submodule $`W`$. If $`W=V`$, remove from $`D`$
the union of the exceptional sets for a countable spanning set.
At every remaining parameter we would have $`U_z=V`$. By complete
reducibility, some simple submodule $`T`$ of $`V`$ is not contained
in $`W`$. For uncountably many $`z`$ the injection $`T\to V/U_z`$
therefore admits a $`C`$-equivariant retraction. $`\square`$

**Definition 42.2.** For a simple restricted reflection $`s`$, take
a representative $`k_s`$ in $`K`$ and a pair of adjacent minimal
parabolics $`P_0,P_s`$ with the same Levi, related by conjugation
by $`k_s`$. In particular,

$$
 \mathrm{Ad}(k_s)H_y=H_{sy},\qquad
 \rho_s(H_{sy})=r(y).
$$

The minimal Levi Lie algebra is the direct sum of
$`\mathrm{Lie}(C)`$ and the central split summand. The
geometric data for this wall consist of these identifications,
the parabolic splittings and induction in stages of §18, and
a family of inducing characters containing each affine line
$`c+zb-r`$ with $`b\circ s\ne b`$ as a line transverse to the wall.
Here $`c,b`$ are restrictions of linear forms on $`\mathfrak g`$.
These are the conditions of `MinimalWall`. The half traces
vanish on the respective nilradicals.

**Proposition 42.3.** Let $`(\rho,\sigma_z)`$ be a family of
$`(\mathfrak g,K)`$-modules with common countably spanned compact
representation. Suppose $`c+zb`$ occurs as an ordinary weight
for uncountably many $`z`$ and $`b\circ s\ne b`$. Under the hypotheses
of Definition 42.2, the weight

$$
 y\longmapsto c(sy)-r(sy)+r(y)+zb(sy)                          \tag{42.1}
$$

also occurs for uncountably many $`z`$.

**Proof.** Choose a nonzero ordinary form $`f_z`$ at each of the
given parameters. By evaluating the eigenvalue equation on a
vector with $`f_z(v)=1`$, one sees that $`c+zb`$ is the restriction
of a linear form on $`\mathfrak g`$. Using two distinct parameters
gives the same conclusion for $`c`$ and $`b`$ separately.

Apply Lemma 42.1 to the intersections
$`U_z=\bigcap_{k\in C}\ker(f_z\rho(k))`$. Since $`C`$ normalizes
$`\mathfrak u`$ and fixes $`H_y`$, these intersections contain
$`\mathfrak uV`$ and $`(\sigma_z(H_y)-c(y)-zb(y))V`$ for every $`y`$.
Extend the resulting $`T`$ to the minimal Levi by differentiating
on the compact summand and taking zero on the split summand.
The maps to $`T`$ now give by parabolic reciprocity nonzero maps

$$
 V_z\longrightarrow I_{P_0}(T,c+zb-r).
$$

Off a countable exceptional set the wall equivalence of §18
identifies the latter module with $`I_{P_s}(T,c+zb-r)`$.
Evaluation on the image of the composite is nonzero, since
its compact translates separate sections. Precompose with
$`\rho(k_s)`$ and choose a scalar component which is nonzero.
The two conjugation identities of Definition 42.2 give (42.1).
$`\square`$

## 43. Weyl descent and the strict bound

Let $`X`$ be the real span of the reduced restricted roots, $`W`$
its Weyl group, $`J`$ the simple Levi roots and $`x\in X^*`$ zero
on $`J`$ and strictly positive on the other simple roots. Fix
$`\xi,\zeta\in X`$ which vanish on the simple Levi coroots and
are strictly positive on the remaining simple coroots. For
$`y=(y_1,y_2)\in X^*\times X^*`$ set

$$
 \langle y,\gamma\rangle=y_1(\gamma)+\mathrm i y_2(\gamma),
 \qquad yw=(y_1\circ w,y_2\circ w).
$$

We identify a real $`y`$ with $`(y,0)`$. Assume the minimal wall
data of §42 for each simple root.

**Lemma 43.1.** Suppose the ordinary weight
$`c(y)+z\langle y,v\zeta\rangle`$ occurs for uncountably many
parameters, with $`v\in W`$. There is a $`w\in W`$ for which
$`w\zeta=v\zeta`$, no positive Levi root is inverted by $`w`$,
and the function $`C`$ determined by $`C(yw)=c(y)-r(y)`$
has the following property. The ordinary weight
$`C(y)+r(y)+z\langle y,\zeta\rangle                           \tag{43.1}`$
occurs for uncountably many parameters.

**Proof.** Minimize the length among the representatives
carrying $`\zeta`$ to $`v\zeta`$. If $`w`$ inverts a positive Levi
root $`\gamma`$, then $`ws_\gamma`$ has smaller length and the
same value on $`\zeta`$, a contradiction. Write $`w=su`$ with
$`s`$ simple and $`\ell(w)=1+\ell(u)`$. The root $`u^{-1}\alpha_s`$
is positive and is inverted by $`w`$. Hence it is outside the
Levi and its coroot pairs strictly positively with $`\zeta`$.
Consequently $`s`$ changes $`w\zeta`$. Proposition 42.3 carries
the slope to $`u\zeta`$ and precomposes the constant term after
subtraction of $`r`$ by $`s`$. The element $`u`$ is again shortest
for its value on $`\zeta`$, since a shorter choice would shorten
$`w`$. Induction proves (43.1). $`\square`$

**Proposition 43.2.** Consider the family
$`I_P(F,\nu_0+z\kappa(a,-))`$ of §39, where $`\kappa`$ is the
Killing form of $`\mathfrak g`$, $`H_x=a`$ and
$`\kappa(a,H_y)=\langle y,\zeta\rangle`$. Suppose that $`a`$ acts
on $`F`$ by the scalar $`\omega`$ and put
$`\chi=\omega+\nu_0(a)+\rho_P(a)`$. Assume for every real $`y`$ that

$$
 \mathrm{Re}(\nu_0(H_y)+\rho_P(H_y)-r(y))
             =-y(\xi)-y(\rho_M),
$$

where $`\rho_M`$ is the minimal Levi half sum. Assume the ordinary
tempered criterion of §19 on $`F`$. Under the hypotheses for
descent to the inducing representation in §39, every recurring
weight as in Lemma 43.1 satisfies

$$
 \mathrm{Re}c(x)>\mathrm{Re}\chi
 \quad\text{or}\quad c(x)=\chi\space\text{ and }\space v\zeta=\zeta .
$$

**Proof.** The weight in (43.1) has the inducing slope. By
Theorem 39.5, $`C+r-\nu_0-\rho_P`$ occurs on the ordinary minimal
coinvariants of $`F`$. Thus $`C(x)+r(x)=\chi`$, and there are real
$`a_i\ge0`$ with

$$
 \mathrm{Re}C(y)=-y(\xi)+\sum_{i\in J}a_i y(\alpha_i).
$$

For $`w=1`$ the asserted equality follows. Otherwise each
$`w\alpha_i`$ with $`i\in J`$ is positive, and the strict Weyl
inequality of §19 gives

$$
 \mathrm{Re}C(xw)\ge-x(w\xi)>-x(\xi)=\mathrm{Re}C(x).
$$

Add $`\mathrm{Re}r(x)`$ and use (43.1). $`\square`$

**Corollary 43.3.** Assume the Cartan refinement and compact
invariance of the enveloping centre of §40. Assume the compatible
coroot projections of Definition 61.1.
Assume the root spanning and finite generation hypotheses of
§§39–41, and suppose the minimal coinvariants of $`F`$ are nonzero.
Then the strict relative exponent conclusion of Corollary 41.3
holds. If $`F`$ is irreducible admissible and the Iwasawa and
generation hypotheses of §36 hold for all twists, then the
negative induction $`I_P(F,\nu_0)`$ is monoform.

**Proof.** Theorem 61.4 identifies each recurring slope as a
restricted Weyl translate of the inducing slope. Proposition
43.2 gives (41.2). Corollary 41.3 therefore applies. The strict inequality
excludes every constant term on the ray
$`\chi-\mathbb R_{\ge0}`$. The affine specialization theorem of
§36 gives monoformness. $`\square`$

## 44. The simple quotient and the long operator

Let $`E`$ be an arbitrary irreducible admissible Levi module.
Put $`V=I_P(E,\nu)`$, $`D=I_P(E^\vee,-\nu)`$ and
$`O=I_{\bar P}(E,\nu)`$, using normalized induction and the
compact finite dual. Impose the hypotheses of Corollary 43.3
with $`F=E^\vee`$ and $`\nu_0=-\nu`$, except that we shall deduce
finite generation and nonvanishing of the minimal coinvariants.
Assume the compact form, adapted Casimir, integral span and
Iwasawa hypotheses for algebraic generation in §§24–34.
The minimal radical is the sum of the radical of $`P`$ and
the chosen minimal radical in its Levi.

**Theorem 44.1 (simple quotient).** Both $`V`$ and $`D`$ are
Harish-Chandra modules. There is a greatest proper submodule
$`C`$ of $`V`$. The quotient $`J=V/C`$ is irreducible and

$$
 \mathrm{Hom}_{(\mathfrak g,K)}(B,J)=0
                   \qquad\text{for every } B\subsetneq V.
$$

In particular $`J`$ occurs with multiplicity one.

**Proof.** The algebraic generation theorem applies also to
each invariant character twist trivial on the compact Levi.
The Iwasawa theorem therefore gives finite generation over
the enveloping algebra of the minimal radical. The admissible
dual $`E^\vee`$ is irreducible. Its minimal coinvariants are
nonzero by the separation theorem for the Levi, and $`a`$ acts
on it by a scalar. Corollary 43.3 now implies that $`D`$ is
monoform. The algebraic pairing for normalized induction
identifies $`D`$ with $`V^\vee`$.

For completeness, any two nonzero submodules of $`D`$ intersect
nontrivially. Otherwise projection of their sum to either
summand would violate monoformness. Finite generation of $`V`$
gives a maximal proper submodule $`C`$. Its annihilator in $`D`$
is simple and thus lies in every nonzero submodule of $`D`$.
By separation $`C`$ contains every proper submodule of $`V`$.
If $`B\subsetneq V`$ mapped onto $`J`$, dualizing would give an
injection $`C^\perp\hookrightarrow D/B^\perp`$. Its inverse
on the image, composed with the quotient map on the inverse
image in $`D`$, gives a nonzero morphism to $`D`$ with nonzero
kernel $`B^\perp`$. This contradicts monoformness. $`\square`$

**Theorem 44.2 (long image under duality).** In addition assume
the dualizing equivalence of §6 for the pair and for the inducing
module, with the prescribed interchange of parabolics and
reversal of the inducing character. Assume the wall and chamber
hypotheses of §§16–18. There is a system $`D_{Q|P}`$ of
intertwiners regular on the prescribed increasing intervals.
For $`T=D_{\bar P|P}`$,

$$
 \ker T=C,\qquad \mathrm{im}T\simeq J,\qquad
 \mathrm{Hom}_{(\mathfrak g,K)}(V,O)=\mathbb C T.
$$

The image is contained in every nonzero submodule of $`O`$.
The system satisfies the exact product formula for every
length-additive factorization with admissible intermediate
chambers as in §16.

**Proof.** Apply the dualizing equivalence to the monoform
module $`D`$ in the preceding proof and use the comparison
of the simple quotient with the simple submodule of $`O`$ in
§6. The existence and simultaneous normalization of the
operators follow from the induction in stages and specialization
argument of §18. The chamber identification of §16 turns
the product on increasing intervals into the asserted Weyl
product. $`\square`$

**Remark 44.3.** The additional duality in Theorem 44.2 is a
hypothesis about the entire pair. It is absent from Theorem 44.1
and from the chamber product theorem. Neither result assumes
a prescribed compact type, a filtration indexed by Bruhat
cells, or a formula for the relative exponents of the induced
module. The equality $`\mathfrak g=\mathfrak k+\mathfrak a_0+ \mathfrak u`$ used here takes $`\mathfrak a_0`$ in the derived
algebra. Thus a split central summand requires separate
treatment in this formulation.

## 45. Separation of a relative ordinary exponent

In this section $`V`$ is a complex vector space, $`p`$ a seminorm and
$`A`$ an endomorphism. Call $`A`$ **accretive** for $`p`$ if
$`p(v)\le p(v+tAv)`$ for all $`v\in V`$ and $`t\ge0`$. We use the
following common radius condition for some $`R>0`$,

$$
 \lim_{n\to\infty}(R/n)^n p(A^nv)=0\qquad (v\in V).             \tag{45.1}
$$

**Lemma 45.1.** Assume accretivity and (45.1). For each $`t>0`$,
if a $`p`$-bounded linear form is bounded in modulus by
$`\varepsilon p`$ on $`(1+tA)V`$, then it satisfies the same bound
on $`V`$.

**Proof.** For $`h\ge0`$ define the polynomials $`P_{m,k}`$ in $`A`$
by $`P_{0,k}=P_{m,0}=1`$ and

$$
 P_{m+1,k+1}=P_{m+1,k}-hP_{m,k+1}A.
$$

They commute with $`A`$. Induction on $`m`$, followed by induction
on $`k`$, gives

$$
 p((P_{m+1,k}-P_{m,k})v)\le 2^k(2h)^{m+1}p(A^{m+1}v).
$$

Indeed, for $`m=0`$ the difference is $`-khA`$. For $`m>0`$ the
step from $`k`$ to $`k+1`$ adds $`-h`$ times the preceding degree
difference at $`k+1`$ applied to $`Av`$, and the two terms are
each bounded by half the new majorant. For $`m>0`$,

$$
 (1+hA)P_{m,k+1}=P_{m,k}+h(P_{m,k+1}-P_{m-1,k+1})A.
$$

By accretivity, the preceding bound and induction on $`k`$,

$$
 p(P_{m,k}v)\le p(v)+2^k(2h)^{m+1}p(A^{m+1}v).
$$

Let $`\ell A=-r\ell`$ with $`r>0`$ and $`|\ell|\le Cp`$.
For $`m\ge1`$ the recurrence gives
$`\ell P_{m,k}=a_{m,k}\ell`$ with $`a_{m,k}\ge1+khr`$, since
each increment is $`hr\thinspace a_{m-1,k+1}`$ and $`a_{0,j}=1`$.
For $`n\ge2`$ take $`m=n-1`$, $`k=n`$ and $`h=R/(4n)`$. Then

$$
 (1+Rr/4)|\ell(v)|\le C\bigl(p(v)+(R/n)^n p(A^nv)\bigr).
$$

By (45.1) this improves the bound by a fixed factor strictly
less than one. Iteration gives $`\ell=0`$. The Hahn–Banach
extension of the given restriction with bound $`\varepsilon p`$
therefore equals the original form, since the difference is
a $`p`$-bounded eigenform for $`-1/t`$. $`\square`$

**Proposition 45.2.** Suppose $`A`$ is accretive for $`p`$ and
$`B_iA=AB_i+\alpha_i B_i`$ for a finite family $`(B_i)`$ with
$`\alpha_i\ge0`$. Put

$$
 P(v)=p(v)+\sum_i p(B_iv).
$$

Suppose (45.1) holds with $`P`$ in place of $`p`$. Let $`q\ne0`$ be a
$`P`$-bounded linear form with $`qA=0`$. Let $`j:Y\to V^*`$ be linear
and $`U\subset Y`$ a subspace. Assume each element of $`j(U)`$ is
$`p`$-bounded and that, for every $`\varepsilon>0`$,

$$
 \exists y\in U\quad\forall v\in V,\qquad
     |q(v)-j(y)(v)|\le\varepsilon P(v).                       \tag{45.2}
$$

Let $`C,T_s`$ be endomorphisms of $`Y`$ satisfying on $`U`$

$$
 j((C-\chi)y)=j(y)A,\qquad j(T_s y)=-j(y)B_{i(s)}
               \quad\text{with}\quad \alpha_{i(s)}>0 .
$$

Then there exists $`f\in Y^*`$ nonzero on $`U`$ with
$`fC=\chi f`$ on $`U`$ and $`f(T_sU)=0`$ for all $`s`$.

**Proof.** Factoring $`B_i(1+tA)`$ gives

$$
 (1+t\alpha_i)p(B_iv)\le p(B_i(v+tAv)).
$$

In particular $`A`$ is accretive for $`P`$. Consider the subspace
$`L\subset V^*`$ of forms satisfying
$`t|\ell(v)|\le D P(v+tAv)`$ for all $`t>0,v\in V`$, with some
$`D\ge0`$. For $`|g|\le c p`$ we have $`gA\in L`$ by writing
$`tAv=(v+tAv)-v`$. Also $`gB_i\in L`$ for $`\alpha_i>0`$, by the
preceding estimate. Hence $`j^{-1}L`$ contains $`(C-\chi)U`$
and all $`T_sU`$.

Suppose $`j(U)\subset L`$. For $`y`$ as in (45.2) choose $`t>0`$
with $`D/t\le\varepsilon`$ for $`\ell=j(y)`$. Then

$$
 |q(v+tAv)|=|q(v)|\le\varepsilon P(v)+D P(v+tAv)/t
                  \le2\varepsilon P(v+tAv).
$$

Lemma 45.1 applied to $`P`$ gives the bound $`2\varepsilon P`$
on $`V`$, contradicting $`q\ne0`$. A linear form separating a
vector of $`U`$ from $`j^{-1}L`$ has the required properties. $`\square`$

**Corollary 45.3.** Suppose further that $`Y`$ is finitely generated
over a finite-dimensional nilpotent Lie algebra $`\mathfrak n`$,
that the $`T_s`$ span its image, that $`U`$ is stable under $`C`$
and the $`T_s`$, and that $`[C,T_s]=\beta_s T_s`$ with
$`\beta_s\in\mathbb R_{\ge0}`$. Then $`Y/\mathfrak nY`$ admits a
nonzero ordinary form of weight $`\chi-r`$ for some $`r\ge0`$.

**Proof.** Apply Proposition 41.2 to the single grading $`C`$ and
the form of Proposition 45.2. Each subtracted weight is a
nonnegative real number. $`\square`$

## 46. The common radius on the coordinate algebra

**Definition 46.1.** For a finite set $`S`$ generating a
commutative complex algebra $`\mathcal A`$, an element $`f`$ has
bounds $`(m,B)`$ if every seminorm bounded by $`t\ge0`$ on
monomials in $`S`$ of degree at most $`m`$ takes value at most
$`Bt`$ on $`f`$. The empty product is included. A first-order
operator on $`\mathcal A`$ means here a complex linear map $`T`$
satisfying

$$
 T(fg)=(Tf-fT1)g+fTg.
$$

Thus $`f\mapsto Tf-fT1`$ is a derivation.

**Theorem 46.2.** Let $`\mathcal A`$ be of finite type and let
$`p`$ be a submultiplicative seminorm on $`\mathcal A`$ with
$`p(1)\le1`$. For any finite family of first-order operators
$`T_i`$ there is an $`R>0`$ for which (45.1) holds for every $`T_i`$
and every element of $`\mathcal A`$.

**Proof.** Replace each of finitely many algebra generators $`x`$
by $`x/(1+p(x))`$, obtaining a set $`S`$ on whose monomials $`p`$ is
at most one. Each element has bounds in the sense of
Definition 46.1 by expressing it as a finite sum of monomials.
For all the $`T_i1`$ and $`T_i x-xT_i1`$ with $`x\in S`$, take
common bounds $`(d,C)`$ with $`C\ge1`$.

Fix $`T=T_i`$. If a seminorm $`q`$ is bounded by $`t`$ in degrees at
most $`m+d`$, then for monomials $`u,w`$ of total degree at most
$`m`$,

$$
 q(uTw)\le(\deg w+1)Ct .
$$

For $`w=1`$ use the bound for $`T1`$ with seminorm $`g\mapsto q(ug)`$.
For $`w=xw'`$ the term $`u(Tx-xT1)w'`$ is bounded by $`Ct`$ in the
same way. Apply induction to $`uxTw'`$. Taking $`u=1`$ and then
inducting on $`n`$ with $`q(g)=p(T^ng)`$ gives

$$
 p(T^nw)\le ((m+nd+1)C)^n\qquad (\deg w\le m).
$$

Consequently $`p(T^nf)\le B((m+nd+1)C)^n`$ for every $`f`$ with
bounds $`(m,B)`$. For $`n>m`$, taking $`R=1/(2(d+1)C)`$ gives the
upper bound $`B2^{-n}`$ in (45.1). $`\square`$

**Corollary 46.3.** Let $`F:V\to\mathcal A`$ be linear, $`FA=TF`$
for a first-order operator $`T`$, and $`B_iA=(A+\alpha_i)B_i`$ for
a finite family of operators. Then (45.1) holds for
$`P(v)=p(Fv)+\sum_i p(FB_iv)`$.

**Proof.** Since $`FB_i A^n=(T+\alpha_i)^n FB_i`$, apply
Theorem 46.2 to $`T`$ and the finitely many $`T+\alpha_i`$ and add
the resulting estimates. $`\square`$

## 47. Compact finite averages

Let $`K`$ denote the complex algebraic group of the pair and
$`\mathcal A=\mathbb C[K]`$. Choose an injective homomorphism
$`\iota:L\to K`$ from a compact Hausdorff group, with Zariski
dense image. Assume that the restrictions of regular functions
to $`L`$ are continuous and closed under complex conjugation.
Write $`r(f)=f\circ\iota`$,
$`p_0(f)=\Vert r(f)\Vert_\infty`$ and $`m(f)=\int_L r(f)\thinspace dk`$, where
$`dk`$ denotes Haar probability measure.

**Proposition 47.1.** Suppose $`F:V\to\mathcal A`$ is linear
and $`P`$ a seminorm on $`V`$ satisfying $`p_0(F_v)\le P(v)`$.
Put $`q(v)=F_v(1)`$. Suppose for every $`\delta>0`$ there exists
a neighborhood $`U`$ of $`1`$ in $`L`$ such that

$$
 |q(v)-r(F_v)(k)|\le \delta P(v)
                      \qquad(k\in U,\space v\in V).
$$

Then the linear forms $`\ell_h(v)=m(hF_v)`$, $`h\in\mathcal A`$,
satisfy the approximation property (45.2).

**Proof.** Take $`\delta=\varepsilon/2`$. By Urysohn's lemma
and positivity of Haar measure on nonempty open sets, take
a nonnegative continuous $`u`$ vanishing off $`U`$ with integral
one. The restricted coordinates separate points of $`L`$.
By the complex Stone–Weierstrass theorem choose $`h`$ with
$`\Vert u-r(h)\Vert_\infty\le\delta`$. Then

$$
 |u(k)q(v)-r(h)(k)r(F_v)(k)|\le (u(k)+1)\delta P(v).
$$

Integrating gives (45.2). $`\square`$

**Lemma 47.2.** The form $`m`$ is invariant under left
translation by every element of $`K`$ and annihilates
$`D\mathcal A`$ for every left-invariant derivation $`D`$.

**Proof.** For $`f\in\mathcal A`$ the functions
$`x\mapsto m(f(x\thinspace\cdot))`$ and $`x\mapsto m(f(\cdot\thinspace x))`$
are regular by the finite tensor expression for the
comultiplication of $`f`$. Both are constant on $`\iota(L)`$
by invariance of Haar measure, hence on $`K`$. Differentiating
the second at the identity gives $`m(Df)=0`$. This uses the
tangent on the second tensor factor alone. $`\square`$

**Proposition 47.3.** Let $`\rho`$ be a rational representation of
$`K`$ on $`V`$, $`q\in V^*`$ any linear form, $`d\in\mathcal A`$, and

$$
 F_v(k)=d(k)q(\rho(k^{-1})v).
$$

Then $`\ell_h\in V^\vee`$ for all $`h`$. If $`D_j`$ are finitely many
left-invariant derivations and $`B\in\mathrm{End}(V)`$
satisfies $`F_{Bv}=b F_v+\sum_j c_j D_j F_v`$, then

$$
 \ell_h B=\ell_{bh-\sum_jD_j(c_j h)}.                         \tag{47.1}
$$

**Proof.** Absorb $`d`$ into $`h`$ for the first assertion.
Lemma 47.2 gives $`\rho^\vee(x)\ell_h=\ell_{h(x^{-1}\cdot)}`$
for the unweighted coefficients, where the left side is
initially taken in the full dual. The translates of $`h`$
span a finite-dimensional subspace by comultiplication,
so the same holds for $`\ell_h`$. For (47.1) expand the identities
$`m(D_j(c_j h F_v))=0`$ and sum. $`\square`$

## 48. The ordinary quotient of the contragredient

Take a finite real basis $`Z_j`$ of the compact Lie algebra with
left-invariant derivations $`D_j`$. The precise condition used
below is that at each $`k\in L`$ the directions are tangent to real
curves and, for each $`\delta>0`$ and neighborhood $`U`$ of $`1`$,
every point sufficiently near $`1`$ can be joined to $`1`$ in $`U`$
by a differentiable path with velocity $`\sum_j w_j(t)D_j`$
satisfying $`\sum_j |w_j(t)|\le\delta`$ on $`[0,1]`$, as tested
on regular functions. For a compact real Lie group these paths
are $`t\mapsto\exp(tX)`$ with $`X`$ sufficiently small in a
neighborhood of zero on which the exponential is a coordinate
chart. Continuity of $`(t,X)\mapsto\exp(tX)`$ and compactness of
$`[0,1]`$ allow one neighborhood for all $`t`$.

**Definition 48.1.** Let $`F:V\to\mathcal A`$ be linear. The
conditions of a regular frame for $`A,B_i`$ are

$$
 F_{Av}=bF_v+\sum_j c_jD_j F_v,\qquad
 F_{B_i v}=b_i F_v+\sum_j C_{ij}D_j F_v
$$

with coefficients in $`\mathcal A`$, $`\mathrm{Re}r(b)\ge0`$,
$`r(c_j)`$ real, and $`C`$ square with $`\det C(1)\ne0`$.

**Lemma 48.2.** Under these conditions $`A`$ is accretive for
$`p(v)=p_0(F_v)`$ and the hypothesis of Proposition 47.1 holds
for $`P(v)=p(v)+\sum_i p(B_iv)`$. If $`B_i A=(A+\alpha_i)B_i`$,
then (45.1) holds for $`P`$.

**Proof.** At a point where $`|r(F_v)|`$ is maximal, differentiate
the squared modulus along each compact tangent curve. The
real inner product of $`r(F_v)`$ with each $`r(D_jF_v)`$ vanishes.
Its real inner product with $`r(F_{Av})`$ is therefore
$`\mathrm{Re}r(b)\thinspace|r(F_v)|^2\ge0`$ at this point.
Expanding the squared modulus there gives accretivity.

For the second assertion multiply by the adjugate matrix,
obtaining

$$
 (\det C)D_jF_v=\sum_i\mathrm{adj}(C)_{ji}
                            (F_{B_i v}-b_iF_v).
$$

All coefficients are bounded on $`L`$ and the determinant is
bounded away from zero near $`1`$. On a common neighborhood
we therefore have $`|r(D_j F_v)|\le M P(v)`$ with $`M>0`$
independent of $`v`$ and $`j`$. The mean value inequality along
the indicated paths with sum of absolute velocity coefficients
at most $`\delta/M`$ proves the oscillation hypothesis.
Corollary 46.3 gives the last assertion. $`\square`$

**Theorem 48.3.** Let $`(\rho,\sigma)`$ be an algebraic
$`(\mathfrak g,K)`$-module on $`V`$ and let $`q\in V^*`$ be nonzero
with $`q\sigma(a)=\chi q`$. Take $`X_i`$ with
$`[a,X_i]=-\alpha_i X_i`$, $`\alpha_i\in\mathbb R_{\ge0}`$.
Suppose the $`X_i`$ with $`\alpha_i>0`$ span the image of a
finite-dimensional nilpotent Lie algebra $`\mathfrak n`$
over which $`V^\vee`$ is finitely generated. Suppose a regular
$`d`$ with $`d(1)=1`$ gives the regular frame conditions for

$$
 F_v(k)=d(k)q(\rho(k^{-1})v),\quad
 A=\sigma(a)-\chi,\quad B_i=\sigma(X_i).
$$

Then the ordinary quotient $`V^\vee/\mathfrak nV^\vee`$ has
a nonzero eigenform for $`-a`$ with weight $`\chi-t`$ for some
$`t\in\mathbb R_{\ge0}`$.

**Proof.** Use Lemma 48.2 and Proposition 47.1. In Proposition
45.2 take $`Y=V^\vee`$, $`j`$ the inclusion, $`U`$ the image of
$`h\mapsto\ell_h`$, $`C=\sigma^\vee(-a)`$ and
$`T_i=\sigma^\vee(X_i)`$ for $`\alpha_i>0`$. Proposition 47.3
ensures compact finiteness and stability of $`U`$ under $`C,T_i`$.
We have $`|\ell_h(v)|\le p_0(h)p(v)`$, $`|q(v)|\le p(v)`$
and $`qA=0`$. The transpose equations hold by the definition
of the contragredient, with $`B_iA=(A+\alpha_i)B_i`$ and
$`[C,T_i]=\alpha_i T_i`$. Apply Corollary 45.3. $`\square`$

## 49. Opposite ordinary exponents

Let $`\mathfrak u_-`$ and $`\mathfrak u_+`$ be finite-dimensional
nilpotent subalgebras of $`\mathfrak g`$. Choose a regular grading
$`h`$ giving strictly positive degrees on $`\mathfrak u_-`$ and
strictly negative degrees on $`\mathfrak u_+`$. The signs refer
to the convention $`h=-a`$ below.

**Definition 49.1.** Use the compact real form and tangent
directions $`Z_j`$ of §48. Suppose $`H_i`$ commute with one another
and with $`h`$, and normalize $`\mathfrak u_-`$. Choose $`X_j`$
with $`[h,X_j]=-\alpha_j X_j`$ for $`\alpha_j\ge0`$, the $`X_j`$ of
strictly negative degree spanning $`\mathfrak u_+`$. Write

$$
 \begin{aligned}
 \mathrm{Ad}(k^{-1})h
  &\equiv h+\sum_i b_i(k)H_i-\sum_j c_j(k)Z_j,\\
 \mathrm{Ad}(k^{-1})X_r
  &\equiv\sum_i B_{ri}(k)H_i-\sum_j C_{rj}(k)Z_j
                             \pmod{\mathfrak u_-}.
 \end{aligned}
$$

Here both congruences are modulo $`\mathfrak u_-`$, the coefficients
are regular, the $`b_i`$ are real and nonnegative on $`L`$, the $`c_j`$
are real on $`L`$ and $`\det C(1)\ne0`$. We identify the compact
Lie algebra with its image in $`\mathfrak g`$.

Suppose also that there is a finite-dimensional algebraic
$`(\mathfrak g,K)`$-module $`W`$, a vector $`w`$ and a linear
functional $`\ell`$ with $`\ell(w)=1`$ such that

$$
 \ell\mathfrak u_-=0,\qquad
 \ell H_i=\eta_i\ell,\qquad \mathrm{Re}\eta_i>0,\qquad
 \ell h=\lambda\ell,\quad hw=\lambda w,\quad X_j w=\gamma_j w.
$$

We call the preceding choices an opposite frame. In the usual
root space decomposition, the intended $`H_i`$ are the negatives
of the simple coroots for $`\mathfrak u_-`$. The determinant
line of $`\mathfrak u_+`$ in the exterior power of the adjoint
representation supplies the indicated vector when the $`X_j`$
normalize $`\mathfrak u_+`$ and the determinant weight has the
displayed strict inequalities.

**Proposition 49.2.** Let $`V`$ be an algebraic $`(\mathfrak g,K)`$-module
with $`V/\mathfrak u_-V`$ finite-dimensional and $`V^\vee`$ finitely
generated over $`U(\mathfrak u_+)`$. In the presence of an opposite
frame, if $`\chi`$ occurs for $`h`$ on $`V/\mathfrak u_-V`$, there exists
$`t\ge0`$ such that $`\chi-t`$ occurs for $`-h`$ on
$`V^\vee/\mathfrak u_+V^\vee`$.

**Proof.** The commuting $`H_i`$ preserve the $`\chi`$-eigenspace
in the transpose of the first quotient. Choose there a nonzero
joint eigenform $`q`$ of weights $`\mu_i`$. Write
$`F_v^0(k)=q(k^{-1}v)`$,
$`d_0(k)=\ell(k^{-1}w)`$,
$`b_\mu=\sum_i b_i\mu_i`$ and
$`D_c=\sum_j c_jD_j`$, using the analogous notation for each
row of $`B,C`$. Covariance of the actions and differentiation
of $`k^{-1}`$ give

$$
 F^0_{(h-\chi)v}=(b_\mu+D_c)F^0_v,\qquad
 F^0_{X_rv}=(B_{r,\mu}+D_{C_r})F^0_v.
$$

Indeed $`D_j F^0_v(k)=-q(Z_j k^{-1}v)`$, and the terms in
$`\mathfrak u_-`$ vanish. Applying these identities to $`w,\ell`$
gives

$$
 D_c d_0=-b_\eta d_0,\qquad
 D_{C_r}d_0=(\gamma_r-B_{r,\eta})d_0.
$$

Choose $`n\ge0`$ integral with
$`\mathrm{Re}(\mu_i+n\eta_i)\ge0`$ for all $`i`$.
The Leibniz rule gives the regular frame of §48 for
$`F_v=d_0^n F^0_v`$, with scalar terms
$`b_{\mu+n\eta}`$ and $`B_{r,\mu+n\eta}-n\gamma_r`$,
respectively. These identities hold also at every zero of $`d_0`$.
Since $`\mathrm{Re}\thinspace b_{\mu+n\eta}\ge0`$ on $`L`$ and
$`d_0(1)=1`$, Theorem 48.3 proves the assertion. $`\square`$

**Theorem 49.3.** Suppose $`a,b`$ commute, with simultaneous
eigenvectors spanning $`\mathfrak u_+`$ of degrees $`(r,s)`$,
$`r\ge0`$, $`s>0`$, and similarly for $`-a,-b`$ on $`\mathfrak u_-`$.
Suppose there is an opposite frame for $`h=-a-\delta b`$ for
every real $`\delta>0`$. Assume $`V`$ is finitely generated over
$`U(\mathfrak u_-)`$ and $`V^\vee`$ over $`U(\mathfrak u_+)`$.
For every $`(\mathfrak g,K)`$-submodule $`C\subset V`$ and every
eigenvalue $`\chi`$ of $`-a`$ on $`C/\mathfrak u_-C`$, there exists
a nonzero linear form on $`V^\vee`$ vanishing on

$$
 C^\perp+\mathfrak u_+ V^\vee
$$

which is an eigenform of $`a`$ with eigenvalue $`\chi-t`$ for some
real $`t\ge0`$. Here $`C^\perp`$ is the annihilator of $`C`$ in $`V^\vee`$.

**Proof.** Noetherianity gives finite generation of $`C`$ over
$`U(\mathfrak u_-)`$. Restriction induces an epimorphism
$`V^\vee\to C^\vee`$ by complete reducibility over $`K`$. Thus
both ordinary quotients for $`C`$ are finite-dimensional.
Choose an eigenform of $`-a`$ with eigenvalue $`\chi`$ which is also
an eigenform of $`-b`$, say of eigenvalue $`\beta`$. Proposition
49.2 applied to $`C`$ gives a joint weight $`(\lambda_\delta, \mu_\delta)`$ of $`a,b`$ on the second quotient satisfying

$$
 \chi+\delta\beta-\lambda_\delta-\delta\mu_\delta
                         \in\mathbb R_{\ge0}.
$$

The list of joint weights is finite. Pass to a sequence
$`\delta\downarrow0`$ along which the pair is constant. The
closedness of the nonnegative real ray gives the conclusion
after pullback by restriction. $`\square`$

**Remark 49.4.** Theorem 49.3 asserts a comparison on a real
ray. It does not identify the two ordinary quotients or require
a pairing between them. The representations throughout are
algebraic. The proof uses analysis on the compact real form
and the Hahn–Banach theorem. It uses neither a globalization of
$`V`$ nor the asymptotic expansion of its matrix coefficients.

## 50. The long image without a dualizing automorphism

Fix a common Levi $`M`$ of two opposite parabolics $`P,\bar P`$,
a grading $`a`$ for $`P`$, an irreducible admissible Levi module
$`E`$ and a compatible inducing character $`\nu`$. Put

$$
 V=I_P(E,\nu),\qquad D=I_P(E^\vee,-\nu),\qquad
 O=I_{\bar P}(E,\nu),\qquad \chi=\rho_P(a)-\nu(a)-\omega ,
$$

where $`a`$ acts on $`E`$ by $`\omega`$. We use the algebraic compact
pairing to identify $`V^\vee`$ with $`D`$. Choose opposite minimal
nilradicals

$$
 \mathfrak u_+=\mathfrak n_P+\mathfrak n_{M,+},\qquad
 \mathfrak u_-=\mathfrak n_{\bar P}+\mathfrak n_{M,-}.
$$

**Definition 50.1.** A Cartan chamber consists of the geometric
choices in §§24–44 for one orientation. More precisely we use
the Iwasawa decompositions for the group and the Levi, the
compact directions of a compact real form as in §§46–47, the
orthogonality and adapted bracket conditions of §§33–34,
the minimal wall geometry of §58, the refined Cartan of §40 and
the compatible coroot projections of §61. The split grading and
the split restriction of its Killing form are positive off the
Levi. The compact action fixes the centre of the enveloping algebra
of the specified semisimple summand. We require the given
simultaneous weight vectors to span the minimal nilradical.
We use the notation of Proposition 43.2, with subscripts $`+,-`$
for the two orientations. These choices involve no representation
of the inducing Levi.

Take such chambers for $`P,a`$ and $`\bar P,-a`$ with the same
abstract restricted root system and Levi subset. For the real
split directions denote the two embeddings by $`H_{+,y}`$ and
$`H_{-,y}`$ and the minimal half traces by $`r_+(y),r_-(y)`$.
Assume the grading line of §18, the perturbation and opposite
frames of Theorem 49.3, and the ordinary tempered criterion of
§19 for $`E^\vee`$ in the first chamber and for $`E`$ in the second.
For every real $`y`$ assume

$$
 \begin{aligned}
 \mathrm{Re}\bigl(-\nu(H_{+,y})+\rho_P(H_{+,y})-r_+(y)\bigr)
    &=-y(\xi)-y(\rho_M),\\
 \mathrm{Re}\bigl(\nu(H_{-,y})+\rho_{\bar P}(H_{-,y})-r_-(y)\bigr)
    &=-y(\xi)-y(\rho_M),
 \end{aligned}
$$

where $`\xi`$ is zero on the simple Levi coroots and strictly
positive on the remaining simple coroots. With the convention
$`H_{-,y}=-H_{+,y}`$, the two equalities agree for opposite
minimal refinements.

**Lemma 50.2.** The modules $`V,D,O`$ are Harish-Chandra modules.
Every $`a`$-eigenform on $`D/\mathfrak u_+D`$ with eigenvalue
$`\chi-t`$, $`t\in\mathbb R_{\ge0}`$, factors through evaluation
$`q:D\to E^\vee`$. The module $`O`$ is monoform.

**Proof.** The compact Casimir argument of §34 with the finite
spectral interval theorem of §57 gives finite generation and
admissibility for every compatible twist.
Separation for the Iwasawa decomposition in the Levi gives
nonzero ordinary Levi coinvariants. The Iwasawa filtration
for the ambient group gives finite generation over the two
minimal nilradicals in the respective orientations. The
hypotheses of Corollary 43.3 are therefore satisfied for both
negative inductions $`D`$ and $`O`$. This proves the assertion
about $`O`$. For $`D`$, the proof of Theorem 36.3 associates to each
torsion functional $`f`$ a polynomial $`p`$ nonvanishing on
$`\chi-\mathbb R_{\ge0}`$ and satisfying $`f(p(a)v)=0`$ on $`\ker q`$.
An ordinary eigenform is a torsion functional of order at most
one. Thus $`p(\chi-t)f(v)=0`$ on $`\ker q`$. $`\square`$

**Proposition 50.3.** For every proper submodule $`C`$ of $`V`$,

$$
 \mathrm{Hom}_{(\mathfrak g,K)}(C,O)=0.
$$

**Proof.** Suppose $`U:C\to O`$ is nonzero. Evaluation on its
image is nonzero since the compact translates of evaluation
separate vectors. The image under evaluation is stable under
the Levi pair, hence is all of $`E`$. Composing with a nonzero
linear form on $`E/\mathfrak n_{M,-} E`$ gives a nonzero
$`-a`$-eigenform on $`C/\mathfrak u_-C`$ of weight
$`\rho_{\bar P}(-a)-\nu(a)-\omega=\chi`$. By Theorem 49.3
there is a nonzero $`a`$-eigenform on $`D/\mathfrak u_+D`$ of
weight $`\chi-t`$, $`t\ge0`$, annihilating $`C^\perp`$.
By Lemma 50.2 it factors through $`q`$. But $`C^\perp\ne0`$
by complete reducibility over $`K`$, and $`q(C^\perp)=E^\vee`$
by separation and irreducibility. This is a contradiction.
$`\square`$

**Theorem 50.4 (Langlands quotient).** There is a nonzero
intertwining operator $`T:V\to O`$. For every such $`T`$,
$`\ker T`$ is the greatest proper submodule of $`V`$ and
$`\mathrm{im}T`$ is the least nonzero submodule of $`O`$.
In particular

$$
 J(P,E,\nu):=V/\ker T\simeq\mathrm{im}T
 \quad\text{is irreducible},\qquad
 \mathrm{Hom}_{(\mathfrak g,K)}(V,O)=\mathbb C T.
$$

For every surjection $`f:V\to Y`$ with $`Y`$ irreducible there
is exactly one isomorphism $`u:Y\to\mathrm{im}T`$ with
$`uf=T`$, where $`T`$ has codomain restricted to its image.

**Proof.** Apply the one-parameter existence theorem of §12
to the grading line, using finite generation of $`V`$.
Proposition 50.3 implies $`C\subseteq\ker T`$ for each proper
submodule $`C`$. Hence $`V/\ker T`$ is simple. By monoformness
the image lies in every nonzero submodule $`B`$ of $`O`$. Indeed
if the intersection were zero the projection
$`B\oplus\mathrm{im}T\to\mathrm{im}T\subset O`$
would contradict injectivity of every nonzero map from a
submodule into $`O`$. Every nonzero intertwiner therefore has the
same kernel and image. Schur's lemma for simple Harish-Chandra
modules gives proportionality. Finally $`\ker f`$ is maximal
proper and hence equals $`\ker T`$, which proves existence and
uniqueness of $`u`$. $`\square`$

**Corollary 50.5 (Weyl products).** Suppose in addition that
the compatible chamber splittings, wall inductions in stages,
affine parameters and wall equations of §§16–18 are given.
There is a common rational normalization with nonzero regular
values on increasing chamber intervals. For every sequence
$`u_0=1`$, $`u_{i+1}=v_i u_i`$ of admissible partial products
satisfying $`\ell(u_m)=\sum_{i<m}\ell(v_i)`$,

$$
 D_{Q_{u_m}|P}
  =D_{Q_{u_m}|Q_{u_{m-1}}}\cdots D_{Q_{u_1}|P}.
$$

For $`Q_{u_m}=\bar P`$ the image of this product is $`J(P,E,\nu)`$.

**Proof.** The wall generation theorem of §34 applies by finite
generation of $`V`$ and $`D`$. Theorem 50.4 supplies the endpoint
line in the normalization argument of §18. Apply Corollary
16.3 and then Theorem 50.4 to the nonzero long value.
$`\square`$

## 51. Split central factors

We give a reduction which does not require a nondegenerate
Killing form on the split centre. Suppose $`r:\mathfrak g_1 \to\mathfrak g`$ and $`s:\mathfrak l_1\to\mathfrak l`$ are
surjective Lie homomorphisms, equivariant for the unchanged
algebraic compact groups $`K,H`$ and preserving the embeddings
of their Lie algebras. In the application $`\mathfrak g_1= \mathfrak g\oplus\mathfrak z`$ and $`\mathfrak l_1=\mathfrak l \oplus\mathfrak z`$, with $`\mathfrak z`$ split central. In this
case $`r,s`$ denote the projections.

**Lemma 51.1.** Let $`\lambda`$ be a $`K`$-invariant character
of $`\mathfrak g_1`$ zero on $`\mathfrak k`$. The action

$$
 \sigma_1(X)=\sigma(rX)+\lambda(X)I
$$

with unchanged compact action defines an algebraic
$`(\mathfrak g_1,K)`$-module from any algebraic
$`(\mathfrak g,K)`$-module. Its submodules are precisely those
of the original action. For a common $`\lambda`$ the
intertwining spaces are identical.

**Proof.** The scalar term annihilates brackets and commutes with
the entire action. Covariance follows from the hypotheses and
the differential does not change on compact directions. For
$`Y\in\mathfrak g`$ take $`X`$ with $`rX=Y`$. The identity
$`\sigma(Y)=\sigma_1(X)-\lambda(X)I`$ proves the converse
statements for stable subspaces and maps. $`\square`$

**Lemma 51.2.** Let $`\mathfrak p_1,\mathfrak p`$ be corresponding
parabolics with Levi projections $`q_1,q`$. Suppose $`r`$ maps
$`\mathfrak p_1`$ into $`\mathfrak p`$, satisfies $`qr=sq_1`$ there,
and identifies the two nilradicals. Let $`d_1=d\circ s+\gamma I`$
be the enlarged Levi action with a compatible character
$`\gamma`$. Suppose

$$
 \lambda_z(X)=\gamma(q_1X)+\nu_{1,z}(q_1X)-\nu_z(sq_1X)
 \qquad(X\in\mathfrak p_1).
$$

If $`\nu_z,\gamma,\lambda_z`$ are invariant under their compact
groups and zero on their compact Lie algebras, so is $`\nu_{1,z}`$.
On the same compact sections the enlarged normalized induction
has action $`\sigma_z\circ r+\lambda_z I`$.

**Proof.** Apply the displayed identity to a lift of a Levi
element and to its compact translate, and then to a compact
direction. This proves the assertion about $`\nu_{1,z}`$.
The restriction of $`r`$ to the nilradical conjugates
$`\mathrm{ad}X`$ to $`\mathrm{ad}(rX)`$ on the two
radicals. Their half traces agree. It follows that evaluation
of the proposed action on $`\mathfrak p_1`$ is the prescribed
normalized inducing action. The compact translates of evaluation
still separate vectors and give all regular compact sections.
The characterization of normalized induction in the compact
realization proves the claim. $`\square`$

**Theorem 51.3.** Assume the hypotheses of Theorem 50.4 and
Corollary 50.5 for the smaller pair, and the hypotheses of
Lemma 51.2 for all chambers, with the same $`\lambda_z`$ at
each chamber for each fixed $`z`$. Then Theorem 50.4 and
Corollary 50.5 hold also for the enlarged inductions.

**Proof.** The inducing module remains irreducible and admissible
by Lemma 51.1. Lemma 51.2 gives a common compact realization.
By Lemma 51.1 the coefficients of the normalized operators
still intertwine the actions on their common generic set.
Both directions of the intertwining equation are preserved,
so exactly the same regular representatives define the same
specialized lines. Thus the rational cocycle and all products
are preserved. At the distinguished parameter the kernel,
image and all submodules are the same vector subspaces as
before. Their extremal properties give the asserted simple
image and universal quotient. Finite generation follows
also directly since words in $`\sigma(Y)`$ are linear
combinations of words in the extended actions. $`\square`$

**Remark 51.4.** For a direct split central summand every
irreducible admissible Levi action has a scalar character on
$`\mathfrak z`$ by Schur's lemma. Restriction to the first summand
is irreducible since its submodules are stable under the
scalars. With $`\nu_z`$ the restriction of $`\nu_{1,z}`$, take
$`\lambda_z`$ to be the sum of the central character and
$`\nu_{1,z}|_{\mathfrak z}`$, extended by zero on $`\mathfrak g`$.
The scalar in Lemma 51.2 is then independent of the chamber.

## 52. The determinant in the adjoint representation

**Definition 52.1.** Let $`V`$ be a finite-dimensional algebraic
$`(\mathfrak g,K)`$-module. Its $`n`$th tensor power $`T_n(V)`$ carries
the diagonal action of $`K`$ and the sum of the infinitesimal actions
on its $`n`$ factors. Write $`F(v_1,\ldots,v_n)=v_1\otimes\cdots \otimes v_n`$. We use the universal property in the equivalent
form that restriction along $`F`$ identifies $`T_n(V)^*`$ with the
space of scalar multilinear forms on $`V^n`$. In finite dimension
this determines vector-valued extensions as well, by taking
components in a basis of the finite-dimensional span of the
values of a multilinear map.

**Lemma 52.2.** These tensor powers exist in the category of
finite-dimensional algebraic pair modules. Suppose that
$`p:V\to\mathbb C^n`$ is linear and $`p(f_j)=e_j`$ for $`1\leq j\leq n`$.
Set

$$
 w=\frac1{n!}\sum_{\pi\in S_n}\mathrm{sgn}(\pi)
          F(f_{\pi(1)},\ldots,f_{\pi(n)}),\qquad
 \ell(F(v_1,\ldots,v_n))=\det[p(v_1)\space\cdots\space p(v_n)].
$$

Then $`\ell(w)=1`$. For $`Y\in\mathfrak g`$ put
$`t(Y)=\sum_j p(Yf_j)_j`$.
If $`Y`$ preserves $`\mathrm{span}\lbrace f_j\rbrace`$, then $`Yw=t(Y)w`$.
If $`Y`$ preserves $`\ker p`$, then $`\ell(Yv)=t(Y)\ell(v)`$ on
$`T_n(V)`$.

**Proof.** Begin with the trivial module $`T_0(V)=\mathbb C`$.
Given $`T_n(V)`$ take the binary tensor product $`V\otimes T_n(V)`$.
Compatibility of the actions follows from the tensor product
rule for pair modules. Evaluation in the first variable
identifies a scalar $`(n+1)`$-linear form with a linear map from
$`V`$ to the scalar $`n`$-linear forms. The induction hypothesis
and the universal property of the binary tensor product give
the required identification. The diagonal action formulas
follow by separating the first slot.

The determinant evaluated on each permuted tuple is the sign
of the permutation, giving $`\ell(w)=1`$. The sum of the slot
actions commutes with the alternating sum, by reindexing the
slots. If $`Y`$ preserves the indicated span, write
$`Yf_j=\sum_i p(Yf_j)_i f_i`$. Alternation annihilates every
term with $`i\ne j`$, giving the first trace formula. If $`Y`$
preserves $`\ker p`$, then $`pY=Cp`$, where $`C_{ij}=p(Yf_j)_i`$.
Let $`M`$ have columns $`p(v_j)`$. The sum of determinants in which
one column of $`M`$ is replaced by the corresponding column of
$`CM`$ equals

$$
 \mathrm{tr}(\mathrm{adj}(M)CM)
 =\mathrm{tr}(M\mathrm{adj}(M)C)
 =\det(M)\mathrm{tr}(C).
$$

Here the first expression follows by cofactor expansion in the
replaced column. The identity holds for singular matrices too.
Pure tensors determine linear forms, which proves the assertion.
$`\square`$

**Proposition 52.3.** Let $`N`$ be positive restricted root vectors
for a regular split element $`a`$. Write $`\bar{\mathfrak n}`$ for
the opposite minimal nilradical, $`f_j`$ for a root basis of
$`\bar{\mathfrak n}`$ and $`p`$ for projection onto this basis along
the minimal parabolic. Take $`H_i`$ equal to the negatives of
the simple coroots for the indivisible restricted roots.
Suppose $`X_j`$ normalizes $`\bar{\mathfrak n}`$ for each $`j`$.
Then Lemma 52.2 applied to $`V=\mathfrak g`$ with its adjoint
action and $`n=\dim\bar{\mathfrak n}`$ gives the vector and form
of §49. More precisely,

$$
 \ell\circ U=0\quad(U\in N),\quad
 \ell\circ H_i=2m_i\ell,\quad \ell\circ a=t(a)\ell,\qquad
 aw=t(a)w,\quad X_jw=t(X_j)w,
$$

where $`m_i=\dim\mathfrak g_{\alpha_i}+2\dim\mathfrak g_{2\alpha_i}>0`$.

**Proof.** The minimal parabolic is stable under $`a,H_i`$ and
$`N`$. On the quotient the matrix of $`a`$ is diagonal in the
images of $`f_j`$. If $`[a,U]=cU`$ with $`c\ne0`$, comparison of
diagonal entries gives $`p([U,f_j])_j=0`$ for every $`j`$.
The subspace $`\bar{\mathfrak n}`$ is stable under $`a`$ and
the $`X_j`$. It remains to compute $`t(H_i)`$.
For each indivisible root $`\alpha`$ put
$`m_\alpha=\dim\mathfrak g_\alpha+2\dim\mathfrak g_{2\alpha}`$
and put $`2\rho_m=\sum_{\alpha>0}m_\alpha\alpha`$, summing over
the indivisible roots. The multiplicities are Weyl invariant.
Since $`s_i`$ permutes the positive indivisible roots other than
$`\alpha_i`$, one has

$$
 \langle\rho_m,\alpha_i^\vee\rangle\alpha_i
   =\rho_m-s_i\rho_m=m_i\alpha_i.
$$

The trace on the quotient is
$`\langle2\rho_m,\alpha_i^\vee\rangle=2m_i`$ by grouping the
basis vectors belonging to $`-\alpha`$ and $`-2\alpha`$.
Lemma 52.2 now gives each identity. $`\square`$

## 53. A compact maximum and the restricted chamber

**Definition 53.1.** Let $`\kappa`$ be the Killing form of a
finite-dimensional complex reductive Lie algebra $`\mathfrak g`$.
Let $`L`$ be the compact real form of the algebraic compact group
as in §47, with real tangent vectors $`Z_j`$ spanning $`\mathfrak k`$
over $`\mathbb C`$. Assume

$$
 \mathfrak g=\mathfrak k+\mathfrak p,\qquad
 \kappa(\mathfrak k,\mathfrak p)=0,\qquad
 [\mathfrak p,\mathfrak p]\subseteq\mathfrak k,
 \qquad \mathrm{Ad}(L)\mathfrak p=\mathfrak p.
$$

Let $`U`$ be the real space of the reduced system of indivisible
restricted roots with base $`\Delta`$. Let $`A:U^*\to\mathfrak p`$
be real linear with image in an abelian complex subspace
$`\mathfrak a\subseteq\mathfrak p`$. Suppose that the $`A(x)`$ have
a common spanning family of eigenvectors under the adjoint action
and that, whenever $`x(\alpha)>0`$ for all $`\alpha\in\Delta`$,
the centralizer of $`A(x)`$ in $`\mathfrak p`$ equals $`\mathfrak a`$.
Take $`D_i=A(d_i)`$ such that $`\kappa(D_i,A(x))=x(\omega_i)`$ with
$`\omega_i`$ dominant. In the Iwasawa decomposition below the
$`\omega_i`$ are the fundamental weights. Suppose that
$`\kappa(A(y),\mathrm{Ad}(k^{-1})A(x))`$ is real for
all $`x,y`$ and $`k\in L`$. If $`\mathrm{Ad}(k)`$ preserves
$`\mathfrak a`$, require the existence of a restricted Weyl
element $`w`$ with

$$
 \kappa(D_i,\mathrm{Ad}(k^{-1})A(x))=x(w\omega_i)
 \qquad\text{for every } i,x .
$$

These are the split Cartan coordinates used in this section.

**Lemma 53.2.** Write $`a=A(x)`$ and $`Y(k)=\mathrm{Ad}(k^{-1})a`$.
For $`H=A(y)`$ the function $`\kappa(H,Y(k))`$ attains its maximum
at a point satisfying $`[Y(k),H]=0`$.

**Proof.** The function is a real continuous restriction of a
regular coefficient. At a maximum the derivative along each of
the tangent curves is zero. This derivative is
$`-\kappa(H,[Z_j,Y(k)])`$. By invariance $`[Y(k),H]`$ is orthogonal
to every $`Z_j`$, hence to $`\mathfrak k`$. Since the bracket belongs
to $`\mathfrak k`$, it is also orthogonal to $`\mathfrak p`$. The
restriction of $`\kappa`$ to $`[\mathfrak g,\mathfrak g]`$ is
nondegenerate, and the bracket belongs to this derived algebra.
It must vanish. $`\square`$

**Lemma 53.3.** To bound $`\kappa(H,Y(k))`$ above by
$`\kappa(H,a)`$ it suffices to prove that inequality for the $`k`$
satisfying $`[Y(k),a]=0`$.

**Proof.** Choose a finite spanning family $`F_r`$ of simultaneous
eigenvectors with eigenvalues $`\lambda_r,\mu_r`$ for $`a,H`$,
respectively. For all sufficiently small $`t>0`$ one has
$`\mu_r+t\lambda_r\ne0`$ whenever $`\lambda_r\ne0`$. If
$`[Y,H+ta]=0`$, invariance gives
$`(\mu_r+t\lambda_r)\kappa(Y,F_r)=0`$. Consequently
$`\kappa([Y,a],F_r)=\lambda_r\kappa(Y,F_r)=0`$ for every $`r`$,
and $`[Y,a]=0`$ as in Lemma 53.2.

Let $`k_t`$ maximize $`\kappa(H+ta,Y(k))`$. By Lemma 53.2 we may
take $`[Y(k_t),H+ta]=0`$, so the assumed bound applies to
$`Y(k_t)`$. Thus for any $`k`$,

$$
 \kappa(H+ta,Y(k))
 \leq \kappa(H,a)+t\max_{l\in L}\kappa(a,Y(l)).
$$

Letting $`t`$ tend to zero gives the assertion. $`\square`$

**Proposition 53.4.** If $`x(\alpha)>0`$ for all $`\alpha\in\Delta`$,
then for every $`k\in L`$ and every $`i`$,

$$
 \kappa(D_i,\mathrm{Ad}(k^{-1})A(x))\leq x(\omega_i).
$$

**Proof.** By Lemma 53.3 take $`[Y(k),a]=0`$. The centralizer
condition gives $`Y(k)\in\mathfrak a`$. Every $`z\in\mathfrak a`$
commutes with $`Y(k)`$. Thus $`\mathrm{Ad}(k)z\in\mathfrak p`$
commutes with $`a`$ and belongs to $`\mathfrak a`$. It follows by
dimension that $`k`$ normalizes $`\mathfrak a`$. The left side is
$`x(w\omega_i)`$ for a restricted Weyl element $`w`$.
For every reduced expression $`w=s_jv`$,

$$
 x(w\omega_i)=x(v\omega_i)-
 x(\alpha_j)\langle\omega_i,v^{-1}\alpha_j^\vee\rangle
 \leq x(v\omega_i).
$$

Indeed $`v^{-1}\alpha_j`$ is positive and its coroot is a nonnegative
combination of simple coroots. Induction on length proves the
proposition. $`\square`$

**Definition 53.5.** For the fixed choice of restricted positive
roots, let $`N`$ consist of root vectors spanning $`\mathfrak n`$.
Take $`H_i=-A(\alpha_i^\vee)`$ and real compact directions $`Z_j`$.
Write $`r_j`$ for the compact linear coordinates with the signs
specified by

$$
 Y\equiv \sum_i -\kappa(D_i,Y)H_i-\sum_j r_j(Y)Z_j
 \pmod{\mathfrak n}.
$$

These are the Iwasawa projections in the basis $`H_i,-Z_j`$.
Indeed the $`D_i`$ are orthogonal to $`\mathfrak k`$ and
$`\mathfrak n`$, and $`\kappa(D_i,H_j)=-\delta_{ij}`$. The
orthogonality to $`\mathfrak n`$ follows from invariance by
bracketing each nonzero root vector with a split element of
nonzero root value. The $`r_j`$ take real values on compact
translates of real split elements. Choose vectors $`X_j`$ of
weight $`-\gamma_j`$, with $`\gamma_j`$ zero or a positive multiple
of a positive indivisible root, such that $`r_l(X_j)=\delta_{jl}`$
and the $`X_j`$ with $`\gamma_j\ne0`$ span $`\bar{\mathfrak n}`$.
Denote the set of the latter vectors by $`\bar N`$.
Require the hypotheses on $`p,f_j,X_j`$ and the restricted
multiplicities of Proposition 52.3, with the split weight
identities for every real split element.

For example, given a Cartan involution $`\theta`$, take a real root
basis $`X_j`$ in $`\bar{\mathfrak n}`$ and put
$`Z_j=-(X_j+\theta X_j)`$. Complete these $`Z_j`$ by a basis of the
compact centralizer of the split subspace, setting $`X_j=-Z_j`$
on the additional indices. In fact $`\theta`$ interchanges each
pair of opposite restricted root spaces. Thus a fixed vector
of $`\theta`$ in their direct sum is of the form $`X+\theta X`$,
and the asserted compact basis and projection identities follow.
The additional directions normalize $`\bar{\mathfrak n}`$ because
they centralize the split subspace.

**Theorem 53.6.** Given the preceding restricted Iwasawa data,
let $`i`$ have image $`\bar{\mathfrak n}`$. Then the opposite frame
of §49 exists for every strictly positive $`a=A(x)`$. If $`x`$ is
in the closed chamber and $`y`$ in its interior, then
$`(N,A(x),A(y))`$ and $`(\bar N,-A(x),-A(y))`$ are positive
perturbations, and the frame exists for $`A(x)+tA(y)`$ for all
$`t>0`$.

**Proof.** For $`a`$ strictly positive apply the Iwasawa projections
to $`\mathrm{Ad}(k^{-1})a-a`$. The resulting coefficients
are regular on the algebraic compact group by rationality of
the adjoint representation. The compact coefficients are real
on $`L`$. By Proposition 53.4 the split coefficients there satisfy

$$
 b_i(k)=\kappa(D_i,a)-\kappa(D_i,\mathrm{Ad}(k^{-1})a)
 \in\mathbb R_{\ge0}.
$$

Apply the same projections to $`\mathrm{Ad}(k^{-1})X_j`$.
The compact coefficient matrix at $`1`$ is $`(r_l(X_j))_{jl}`$,
so its determinant is one. The elements $`H_i,a`$ commute and
normalize $`\mathfrak n`$. The nonpositive weights of the $`X_j`$
are $`-x(\gamma_j)`$, strictly negative precisely for the indicated
vectors of $`\bar N`$. Proposition 52.3 gives the remaining
vector and form. This proves existence.

Every positive root is a nonzero nonnegative combination of
simple roots, so its values at $`x,y`$ are nonnegative and
strictly positive respectively. Applying these inequalities
to $`N`$ and reversing signs for $`\bar N`$ gives the two positive
perturbations. Since $`x+ty`$ is strictly positive for $`t>0`$,
linearity gives the last assertion. $`\square`$

## 54. The intrinsic Langlands quotient

**Definition 54.1.** For any algebraic pair module $`V`$ put

$$
 \mathrm{rad}V=\bigcap_{C\space\mathrm{maximal\space proper}} C,\qquad
 \mathrm{hd}V=V/\mathrm{rad}V,\qquad
 \mathrm{soc}V=\sum_{B\space\mathrm{minimal\space nonzero}} B.
$$

Both the sum and the intersection are taken over simultaneous
submodules. The quotient carries the induced pair actions. Denote
the projection of $`V`$ onto its head by $`q_V`$ and the inclusion
of its socle by $`j_V`$. For a standard induction $`V=I_P(E,\nu)`$
write $`J(P,E,\nu)=\mathrm{hd}V`$.

**Lemma 54.2.** Suppose $`O`$ is a monoform Harish-Chandra module,
$`V`$ is an algebraic pair module, and
$`\mathrm{Hom}(C,O)=0`$ for every proper submodule $`C`$ of
$`V`$. Then every nonzero $`T:V\to O`$ induces a unique isomorphism
of irreducible modules

$$
 u_T:\mathrm{hd}V\xrightarrow{\space\sim\space}\mathrm{soc}O,
 \qquad j_Ou_Tq_V=T.
$$

Moreover $`\mathrm{Hom}(V,O)=\mathbb C T`$.

**Proof.** The kernel of $`T`$ contains every proper submodule
and is itself proper, hence is the only maximal proper submodule.
Thus $`\ker T=\mathrm{rad}V`$ and its quotient is simple.
If a nonzero submodule of $`O`$ had zero intersection with
$`\mathrm{im}T`$, projection from their sum onto the latter
would contradict monoformness. Hence the simple image is contained
in every nonzero submodule and is the socle. The quotient
isomorphism is unique because $`q_V`$ is surjective and $`j_O`$
is injective. Submodules and quotients of Harish-Chandra modules
are Harish-Chandra. In particular Schur's lemma applies to
$`\mathrm{soc}O`$ and proves the last assertion. $`\square`$

**Theorem 54.3.** Let $`P,\bar P`$ be opposite parabolics with Levi
$`M`$. Use the two Cartan chambers, grading $`a`$, irreducible
admissible inducing module $`E`$, compatible character $`\nu`$, and
the normalized character and ordinary tempered inequalities of
§50. Suppose the centralizer of $`a`$ in the complex algebraic
compact group equals the compact Levi subgroup. Use the fixed
restricted Iwasawa coordinates of §53 for the negative minimal
refinement, with $`A(x)=-a`$ for the split grading $`x`$ of the
second chamber. Its positive and opposite root vectors span
$`\mathfrak u_-`$ and $`\mathfrak u_+`$ respectively. Put
$`V=I_P(E,\nu)`$, $`O=I_{\bar P}(E,\nu)`$. Then

$$
 \dim_{\mathbb C}\mathrm{Hom}_{(\mathfrak g,K)}(V,O)=1 .
$$

For every nonzero intertwiner $`T`$ in this space one has

$$
 \ker T=\mathrm{rad}V,\qquad
 J(P,E,\nu)\xrightarrow[\space u_T\space]{\space\sim\space}
 \mathrm{im}T=\mathrm{soc}O,
 \qquad j_Ou_Tq_V=T.
$$

The isomorphism is unique subject to the last equation.
The modules $`V,O`$ are Harish-Chandra, and the identified
subquotients are irreducible Harish-Chandra modules.
No proper submodule of $`V`$ has a nonzero map to $`O`$.

**Proof.** The grading lies in the image of the semisimple
summand by the refined Cartan condition. Thus it belongs to
$`[\mathfrak g,\mathfrak g]`$, since a semisimple Lie algebra
is the span of its brackets. The stabilizer of $`\kappa(a,-)`$
is exactly the centralizer of $`a`$. Indeed for a stabilizer
element $`k`$, the difference $`\mathrm{Ad}(k^{-1})a-a`$
lies in the derived ideal and is orthogonal to $`\mathfrak g`$,
so is zero. The converse follows by invariance.
Also $`\kappa(a,\mathfrak k)=0`$ by the split coordinates.
The line $`\nu+z\kappa(a,-)|_{\mathfrak m}`$ is therefore
a grading line. The added form annihilates
$`[\mathfrak m,\mathfrak m]`$ because $`a`$ centralizes
$`\mathfrak m`$, and is invariant under the compact Levi
because it fixes $`a`$.

Choose $`y`$ by assigning value one on the basis of simple roots.
Apply Theorem 53.6 with $`A(y)`$ in the negative refinement and
$`-A(y)`$ in the positive one. Thus Lemma 50.2 and
Proposition 50.3 apply. The algebraic specialization on the
grading line gives a nonzero map $`V\to O`$. Lemma 54.2 yields
all the identifications and the dimension assertion. $`\square`$

**Corollary 54.4.** The Langlands quotient occurs once as a
composition factor whenever $`V`$ has finite length.

**Proof.** Its occurrence as the head is simple. Any further
occurrence gives a submodule of $`\mathrm{rad}V`$ mapping
onto that simple module. Composing with the inclusion in $`O`$
contradicts Theorem 54.3. $`\square`$

## 55. Independence of the normalization of the factors

Use the compact realization of the inductions of Theorem 54.3
and all parabolics with the same Levi. Use the relative chambers
and the normalized relative coroot forms of §16. Assume the
compatible parabolic splittings and wall inductions in stages of
§18. On the complex parameter space $`\Omega`$ take an affine
family $`\nu_z`$ of compatible characters with designated value
$`\nu_o=\nu`$. Take normalized complex wall forms restricting to
the real wall forms. The lift $`w`$ of $`\xi`$ satisfies

$$
 \nu_w-\nu_0=\kappa(a,-)|_{\mathfrak m}.
$$

**Theorem 55.1.** There exists a simultaneous rational normalization
of the standard operators with regular nonzero values on the
increasing chamber intervals at $`o`$. For every admissible
length-additive factorization as in Corollary 50.5 the corresponding
product is exactly the normalized operator. The long operator
identifies the head of the compact realization of the standard
module with the socle of the opposite realization.

**Proof.** The lift of the real parameter gives a grading line
$`z\mapsto\nu_{zw}`$ by affinity, the displayed slope relation and
the stabilizer computation in Theorem 54.3. Theorem 53.6 supplies
the perturbations. Apply Corollary 50.5 to the compact realization.
The kernel and image are respectively the greatest proper submodule
and the least nonzero submodule. The argument of Lemma 54.2 gives
the last assertion. $`\square`$

**Theorem 55.2.** Let $`Q_0,\ldots,Q_n`$ be increasing chambers.
On each step choose a nonzero regular specialization
$`B(Q_{j+1},Q_j)`$ of an intertwining family at $`o`$, in the sense
of §15. Then

$$
 B(Q_n,Q_{n-1})\cdots B(Q_1,Q_0)=cD(Q_n,Q_0)
 \quad\text{for a unique }c\in\mathbb C^\times.
$$

The two sides before scalar multiplication have equal kernels
and equal images. In particular every such product for an
admissible length-additive factorization of $`w_Gw_M`$ has image
the simple Langlands quotient. Here $`w_G`$ and $`w_M`$ are the
longest elements of the full and Levi restricted Weyl groups.

**Proof.** Uniqueness of the regular line gives
$`B(Q_{j+1},Q_j)=c_jD(Q_{j+1},Q_j)`$ with $`c_j\ne0`$. Composing
successively gives the asserted formula with $`c=\prod_j c_j`$.
The normalized product is nonzero, which proves uniqueness.
A nonzero scalar preserves both kernel and image. Finally the
inversion sets increase along an admissible length-additive
factorization, and $`w_Gw_M`$ inverts precisely the positive roots
outside the Levi. The initial chamber is $`P`$ and the final
chamber is $`\bar P`$ by §16. Apply Theorem 55.1. $`\square`$

**Remark 55.3.** Here regularity is a condition on a family
through the specialization. The argument does not imply that
every homomorphism between two intermediate modules at the
special parameter extends regularly. For a prescribed analytic
family the comparison of §20 applies under its continuity and
nonvanishing hypotheses.

## 56. The character family at a relative wall

Let $`M\subset L\subset G`$ be Levi subgroups, with inclusions
$`n:\mathfrak m\to\mathfrak l`$ and $`j:\mathfrak l\to\mathfrak g`$.
Here $`M`$ includes the split component. We write $`K_M,K_L,K`$
for the complexified compact subgroups and $`\kappa_L,\kappa_G`$
for the Killing forms. Write $`e=jn`$. Denote the derived algebra
of $`\mathfrak r`$ by $`\mathfrak r'=[\mathfrak r,\mathfrak r]`$.

**Definition 56.1.** A split family is a complex linear map
$`D:\Omega\to\mathfrak z(\mathfrak m)`$ fixed pointwise by
$`K_M`$ with $`\kappa_G(eD(\Omega),\mathfrak k)=0`$. For a
$`K_M`$-invariant Lie algebra character $`\nu_0`$ vanishing on
$`\mathfrak k_M`$, put

$$
 \nu_z(X)=\nu_0(X)+\kappa_G(eD(z),eX).
$$

If $`J:U\to\mathfrak m`$ is a real linear map with the same
properties, write $`J_{\mathbb C}(c\otimes y)=cJ(y)`$ on
$`\Omega=\mathbb C\otimes_{\mathbb R}U`$.

**Lemma 56.2.** The map $`J_{\mathbb C}`$ is a split family.
For every split family the $`\nu_z`$ are compatible characters,
affine in $`z`$ with value $`\nu_0`$ at zero.

**Proof.** The three properties of $`J`$ extend by complex
linearity. Invariance of $`\kappa_G`$ gives
$`\kappa_G(eD(z),e[X,Y])=\kappa_G(e[D(z),X],eY)=0`$.
The same invariance under $`K_M`$ gives the group identity.
Orthogonality gives the infinitesimal identity. The remaining
claims follow from linearity. $`\square`$

**Definition 56.3.** Fix a linear wall equation
$`\alpha:\Omega\to\mathbb C`$. A direction for this wall is a
grading $`b\in\mathfrak m`$ for a pair of opposite parabolics in
$`L`$ with Levi $`M`$, satisfying the following conditions. For
$`d=nb`$ one has

$$
\begin{gathered}
 d\in\mathfrak l',\qquad
 nD(z)-\alpha(z)d\in\mathfrak z(\mathfrak l)
 \quad(z\in\Omega),\\
 n^{-1}(\mathfrak l')\subseteq
 \mathfrak m'+\mathfrak k_M+\mathbb C b,\qquad
 \kappa_L(d,\mathfrak k_L)=0,\\
 p=\kappa_G(jd,jd)>0,\qquad q=\kappa_L(d,d)>0 .
\end{gathered}
$$

The two inequalities include reality.

**Lemma 56.4.** Suppose that $`\mathfrak l`$ is reductive and
$`\mathfrak m=\mathfrak m'+\mathfrak k_M+J_{\mathbb C}(\Omega)`$.
Let $`\lambda:U\to\mathbb R`$ be a real wall equation, let
$`\lambda(u)=1`$, and suppose that $`nJ(\ker\lambda)`$ is central
in $`\mathfrak l`$. Suppose a Lie algebra automorphism $`\theta`$
of $`\mathfrak l`$ fixes $`\mathfrak k_L`$ pointwise and acts by
$`-1`$ on $`nJ(U)`$. Assume that $`d=nJ(u)\in\mathfrak l'`$ grades
the two inner parabolics with nonzero positive radical, and
that $`\mathrm{ad}_{\mathfrak g}(jd)`$ is diagonalizable
with real eigenvalues. Then $`b=J(u)`$ is a direction for
$`D=J_{\mathbb C}`$ and $`\alpha=\lambda_{\mathbb C}`$.

**Proof.** Apply the centrality hypothesis to
$`y-\lambda(y)u`$ and extend by complex linearity. This proves
the second condition of Definition 56.3. Given $`nX\in\mathfrak l'`$,
write $`X=Y+Z+D(z)`$ according to the stated decomposition.
Then $`nZ+nD(z)\in\mathfrak l'`$ since $`nY\in\mathfrak l'`$.
Subtracting its transform by $`\theta`$ proves
$`2nD(z)\in\mathfrak l'`$. Thus $`nD(z)-\alpha(z)d`$ is both
central and derived. Reductivity makes it zero, so
$`X=Y+Z+\alpha(z)b`$. Invariance of the Killing form under
$`\theta`$ gives $`\kappa_L(d,\mathfrak k_L)=0`$.

The two radicals and the Levi span $`\mathfrak l`$. On the
radicals the grading has real eigenvalues with the prescribed
signs, and on the Levi it vanishes. The nonzero radical gives
a nonzero bracket with $`d`$ and therefore also with $`jd`$.
In either ambient algebra the Killing square is the sum of
the squares of the real adjoint eigenvalues counted with
multiplicity, at least one of which is nonzero. $`\square`$

**Proposition 56.5.** Assume the conditions of Definition 56.3.
Suppose the compact stabilizer of $`d`$ in $`K_L`$ is $`K_M`$,
$`K_L`$ fixes $`nD(z)-\alpha(z)d`$ for every $`z`$, and
$`\mathfrak l=\mathfrak k_L+\mathfrak s`$ with
$`[\mathfrak s,\mathfrak s]\subseteq\mathfrak k_L`$.
Set $`r=p/q`$. The formulas

$$
\begin{aligned}
 \mu_t(X)&=\nu_0(X)+t\kappa_L(rd,nX),\\
 \eta_z(Y)&=\kappa_G(eD(z),jY)-\alpha(z)\kappa_L(rd,Y)
\end{aligned}
$$

give compatible characters of $`\mathfrak m`$ and $`\mathfrak l`$
respectively, with $`\nu_z=\eta_z n+\mu_{\alpha(z)}`$.
The inner family is a grading line for the same opposite pair.

**Proof.** Positive rescaling of $`b`$ preserves the signs of
the radical eigenvalues and its stabilizer. On the derived
ideal the Killing form is nondegenerate. Hence the stabilizer
of the functional of $`rd`$ is the stabilizer of $`d`$. Together
with compact orthogonality this proves the assertion about
the grading line.

For the outer functional, the term
$`\kappa_G(j(nD(z)-\alpha(z)d),j-)`$ kills $`\mathfrak l'`$ by
invariance. In particular
$`\kappa_G(eD(z),jd)=\alpha(z)p=\alpha(z)\kappa_L(rd,d)`$.
Thus $`\eta_z(d)=0`$. The two terms of $`\eta_z`$ vanish on
$`\mathfrak k_L`$ by orthogonality and on $`[n\mathfrak m,\mathfrak l]`$
by invariance. Every element of either inner radical is a
bracket with $`d`$ because each of its grading eigenvalues
is nonzero. Subtracting the two radical components from any
element of $`\mathfrak l'`$ leaves an element of
$`n\mathfrak m\cap\mathfrak l'`$. Definition 56.3 shows that
$`\eta_z`$ vanishes on this intersection. Thus $`\eta_z`$ is a
character. On the centre the second term vanishes, and the
first term agrees with the pairing against $`j(nD(z)-\alpha(z)d)`$
because $`d`$ is derived. This proves $`K_L`$-invariance. The earlier
hypothesis of trivial action on the abelianization suffices for
the fixed direction assertion, since the difference of a central
element and its compact translate is then both central and derived. Adding the two formulas proves the identity.
$`\square`$

**Theorem 56.6.** In Theorem 55.1 take for $`U`$ the real
subspace annihilating the Levi coroots. Let $`J:U\to\mathfrak m`$
satisfy Definition 56.1 and let $`J(\xi)`$ be the grading of
the two extreme parabolics. Impose the normalized real part
conditions of Theorem 54.3 for
$`\nu_0+\kappa_G(eJ(\xi),e-)`$. For every increasing adjacent
pair suppose the two parabolics are inverse images of the
inner opposite pair in a common larger Levi as in Proposition
56.5, with the prescribed Levi inclusions on Lie algebras
and compact groups. Then Theorem 55.1 holds for the characters
of Definition 56.1 at $`o=w=1\otimes\xi`$, with the complex
extensions of the relative wall forms.

**Proof.** For either inner parabolic with inclusion $`i`$ and
projection $`s`$, one has $`\eta_z i=\eta_z n s`$ since $`\eta_z`$
kills the radical. Thus Proposition 56.5 gives the character
identity on the entire parabolic required for induction in
stages. Lemma 56.2 gives affinity and compatibility. The slope
at $`1\otimes\xi`$ is $`\kappa_G(eJ(\xi),e-)`$ and each normalized
wall form takes the value one there. Theorem 55.1 applies.
$`\square`$

## 57. The bounded compact spectrum by averaging

Let $`K_0\to K`$ be a compact real form as in §§46–47, with
directions $`z_i`$ having the short path and tangent properties of
§46. Write $`m`$ for its probability Haar integral. Suppose the
directions transform orthogonally under $`K`$ as in the first
condition of Definition 33.1. Let $`V`$ be an algebraic pair
module with compact representation $`\rho`$, and put

$$
 C=-\sum_i d\rho(z_i)^2,\qquad
 V_{\le b}=\sum_{c\in\mathbb R,\thinspace c\le b}\ker(C-c).
$$

Let $`q:V\to E`$ be linear, where $`E`$ is finite dimensional, and
assume that $`q(\rho(k)v)=0`$ for every $`k\in K`$ implies $`v=0`$.

**Lemma 57.1.** On the real dual of every finite-dimensional
rational $`K`$-module $`W`$ there is an inner product $`B`$ invariant
under the transposes of $`\rho(k)`$ for $`k\in K_0`$, with respect
to which each transpose $`d\rho(z_i)^*`$ is skew symmetric.

**Proof.** Choose a real basis $`(w_j)`$ and put

$$
 B(x,y)=\int_{K_0}\sum_j x(\rho(k)w_j)y(\rho(k)w_j)\thinspace dk.
$$

Every real linear functional $`x`$ is the real part of
$`w\mapsto x(w)-\sqrt{-1}\thinspace x(\sqrt{-1}w)`$, so its coefficients
are continuous. The formula is symmetric and bilinear.
For $`x\ne0`$ the nonnegative integrand for $`B(x,x)`$ is positive
at the identity, hence on a nonempty open set. Left invariance
of Haar measure gives invariance of $`B`$.

Along the given curve tangent to $`z_i`$ at the identity, the
derivative of $`x(\rho(k)w)`$ is $`x(d\rho(z_i)w)`$ by taking real
parts of the tangent equation. Expansion in the real dual
basis shows that the derivative of the transposed action is
$`d\rho(z_i)^*`$. Differentiating the invariance of $`B`$ proves
skew symmetry. $`\square`$

**Lemma 57.2.** Put $`B_b=1+\sqrt{\max(b,0)}`$. There is
$`h\in\mathbb C[K]`$, depending on $`b`$ and the compact geometry
alone, with $`m(hf)\ne0`$ for every $`f\in\mathbb C[K]`$ such that

$$
 f(1)\ne0,\qquad \Vert f\Vert_\infty\le 2|f(1)|,\qquad
 \Vert z_i f\Vert_\infty\le 2 B_b |f(1)| \quad\text{for all } i.
$$

Here $`z_i`$ acts by the left-invariant derivation and the suprema
are over $`K_0`$.

**Proof.** Given $`\delta>0`$, use paths with total speed bounded
by $`\delta/B_b`$. The mean value inequality bounds the oscillation
of every such $`f`$ at the identity by $`2\delta|f(1)|`$ throughout
a common neighborhood. The approximation argument of Proposition
47.1, applied to this family with majorant $`2|f(1)|`$ and error
$`1/4`$, gives $`|m(hf)-f(1)|\le |f(1)|/2`$. $`\square`$

**Lemma 57.3.** Let $`W`$ be a finite-dimensional compact
submodule of $`V`$ on which $`C=c\thinspace1`$, with $`c\le b`$ real.
Suppose $`\ell\in V^*`$ is nonzero on $`W`$. Then there is
$`v\in W`$ such that the coefficient
$`f(k)=\ell(\rho(k^{-1})v)`$ satisfies Lemma 57.2.

**Proof.** Give $`W^*_{\mathbb R}`$ the inner product of Lemma
57.1. Write $`x,y`$ for the real and imaginary parts of
$`\ell|_W`$. Choose $`t`$ among $`x,y`$ having the greater norm,
with either choice permitted in case of equality. Let $`v\in W`$
represent the real functional $`u\mapsto B(u,t)`$ on the real
dual. Then

$$
 0<\Vert t\Vert^2=t(v)\le|\ell(v)|.
$$

Skew symmetry and transposition of the Casimir identity give

$$
 \sum_i\Vert d\rho(z_i)^*u\Vert^2=c\Vert u\Vert^2.
$$

For $`u=x,y`$ and $`k\in K_0`$, the transpose of $`\rho(k^{-1})`$
is an isometry. Cauchy–Schwarz therefore gives

$$
\begin{aligned}
 |u(\rho(k^{-1})v)|&\le\Vert u\Vert\thinspace\Vert t\Vert\le|\ell(v)|,\\
 |u(d\rho(z_i)\rho(k^{-1})v)|
    &\le B_b\Vert u\Vert\thinspace\Vert t\Vert\le B_b|\ell(v)|.
\end{aligned}
$$

Add the estimates for the real and imaginary parts and use
$`z_i f(k)=-\ell(d\rho(z_i)\rho(k^{-1})v)`$. $`\square`$

**Theorem 57.4.** Under the assumptions at the beginning of this
section $`V_{\le b}`$ is finite dimensional for every real $`b`$.

**Proof.** Let $`\ell_j`$ be the coordinates of $`q`$ in a basis
of $`E`$. With the single $`h`$ of Lemma 57.2 put

$$
 F_j(v)=\int_{K_0} h(k)\ell_j(\rho(k^{-1})v)\thinspace dk .
$$

By Proposition 47.3 the $`F_j`$ lie in the compact finite dual.
Enclose them in a finite-dimensional compact submodule
$`T\subseteq V^*`$. Put $`S=T^\perp\subseteq V`$. If a module
$`W`$ as in Lemma 57.3 is contained in $`S`$, then all $`F_j`$
vanish on $`W`$. Lemmas 57.2 and 57.3 show that all $`\ell_j`$
vanish on $`W`$. Compact stability and separation by the
translates of $`q`$ imply $`W=0`$.

By complete reducibility of the rational compact action, choose
a $`K`$-equivariant projection onto $`S`$. It commutes with each
compact differential, hence with $`C`$. For an eigenvector of
$`C`$ of eigenvalue $`c\le b`$, its projection therefore lies in
$`S\cap\ker(C-c)`$. The latter is compact stable by orthogonality
of the directions. Local finiteness places the projected vector
in a finite-dimensional compact submodule of this intersection,
which is zero by the preceding paragraph. Thus the projection
vanishes on $`V_{\le b}`$ and is the identity on $`S`$. Evaluation
on $`T`$ embeds $`V_{\le b}`$ into $`T^*`$. $`\square`$

**Corollary 57.5.** In the finite-generation theorem of §34 one
may replace the compact positivity and integral span assumptions
by a compact real form with the indicated directions and the
orthogonal transformation rule. This applies to every compatible
twist of irreducible admissible Levi data, in particular to all
twists in both Cartan chambers of §50.

**Proof.** Lemma 57.1 supplies compact positivity. The
finite-dimensional evaluation on the induction of the dual
Levi representation is supplied by its minimal ordinary
coinvariants, as in §34. Theorem 57.4 gives the finite spectral
intervals used in the least eigenvalue argument. The proof of
§34 now applies. $`\square`$

**Remark 57.6.** The earlier argument by integral directions is
also available. If $`\gamma`$ is a one-parameter subgroup of
period $`2\pi`$ with tangent $`Y`$, the relation $`Ya=\sqrt{-1}\thinspace s a`$
for a nonzero regular function gives
$`f'(t)=\sqrt{-1}\thinspace s f(t)`$ for $`f(t)=a(k\gamma(t))`$. This follows
by applying the tangent relation at zero to the left translates
of $`a`$. Choose $`k`$ with $`a(k)\ne0`$. The function
$`\exp(-\sqrt{-1}\thinspace st)f(t)`$ is constant, so $`s\in\mathbb Z`$.
A spanning family of these periods in the real span of the
directions therefore suffices for Definition 33.1.

## 58. The minimal wall from the split component

Fix a minimal parabolic $`P_0`$ with Levi $`M_0`$, a simple
restricted reflection $`s`$ and the minimal parabolic $`P_s`$
conjugate under a compact representative $`k_s`$. Denote the
two parabolic Lie algebras by $`\mathfrak p_0,\mathfrak p_s`$
and the two nilradicals by $`\mathfrak u_0,\mathfrak u_s`$.
Write $`e:\mathfrak m_0\to\mathfrak g`$ for the inclusion. We
use the compact Lie algebra $`\mathfrak k_{M_0}`$ and the split
summand $`\mathfrak a_0`$ in

$$
 \mathfrak m_0=\mathfrak k_{M_0}\oplus\mathfrak a_0 .
$$

The elements $`Y_y`$ of the central split summand are fixed by
the compact Levi and exhaust $`\mathfrak a_0`$. Write $`Z_y=eY_y`$
and require $`\mathrm{Ad}(k_s)Z_y=Z_{sy}`$. Assume that
$`e\mathfrak a_0`$ lies in the derived algebra and is orthogonal
to $`\mathfrak k`$ for $`\kappa_G`$. Take an element $`Y_0`$ of
$`\mathfrak a_0`$ such that the radical of $`\mathfrak p_0`$ lies
in $`[Y_0,\mathfrak p_0]`$, as holds for a regular grading.

**Lemma 58.1.** The restriction of $`\kappa_G`$ to $`e\mathfrak a_0`$
is nondegenerate.

**Proof.** Suppose $`T\in e\mathfrak a_0`$ is orthogonal to the
split summand. It is orthogonal to the compact Lie algebra,
hence to the remaining part of the Levi. Invariance and
$`[T,eY_0]=0`$ imply orthogonality to the radical. Thus $`T`$
is orthogonal to $`\mathfrak p_0+\mathfrak k=\mathfrak g`$.
The Killing form of a reductive Lie algebra separates its
derived ideal, so $`T=0`$. $`\square`$

**Lemma 58.2.** Suppose that $`P_0,P_s`$ are the inverse images
at the wall $`\alpha`$ in the sense of Proposition 56.5, with
$`D`$ the inclusion of $`\mathfrak a_0`$. Assume that $`k_s`$
belongs to the compact group of the larger Levi $`L`$. Then
$`k_s`$ fixes $`e(\ker\alpha)`$ pointwise.

**Proof.** For $`w\in\ker\alpha`$ the image $`nw`$ is central in
$`\mathfrak l`$. Its difference from any compact translate is
central. It is also derived by the hypothesis on the action on
$`\mathfrak l/\mathfrak l'`$. This proves the assertion since
$`\mathfrak l`$ is reductive. $`\square`$

**Proposition 58.3.** Write $`r(y)=\rho_{P_0}(Y_y)`$ and
$`\nu_z(X)=\kappa_G(ez,eX)`$ for $`z\in\mathfrak a_0`$. Under
the preceding hypotheses all the inducing characters of
Definition 42.2 exist. In particular, for $`c,b\in\mathfrak g^*`$
such that $`b(Z_{sy})\ne b(Z_y)`$ for at least one $`y`$, there
exist $`x,w\in\mathfrak a_0`$ with $`\alpha(w)\ne0`$ satisfying

$$
 \nu_{x+tw}(Y_y)+r(y)=c(Z_y)+t\thinspace b(Z_y)
 \qquad(t\in\mathbb C,\space\text{all }y).
$$

**Proof.** The source half trace is a Lie algebra character
and therefore annihilates $`[Y_0,\mathfrak p_0]`$. Conjugation
by $`k_s`$ carries the source radical onto the target radical.
It conjugates the two adjoint actions on the radicals, hence
transports their half traces. This proves the target vanishing
and $`\rho_{P_s}(Y_{sy})=r(y)`$. Proposition 56.5 applies to the
split inclusion and the zero base character.

By Lemma 58.1 and finite dimensionality, the restrictions of
$`c\circ e-\rho_{P_0}`$ and $`b\circ e`$ to $`\mathfrak a_0`$ are
represented by $`x,w`$ under the Killing form. Linearity gives
the formula. If $`\alpha(w)=0`$, then Lemma 58.2 and invariance
give

$$
 b(Z_{sy})=\kappa_G(ew,\mathrm{Ad}(k_s)Z_y)
           =\kappa_G(ew,Z_y)=b(Z_y)
$$

for every $`y`$, contrary to the hypothesis. $`\square`$

**Corollary 58.4.** In the Cartan chambers of §50 it suffices
to supply these parabolic choices at the simple restricted
reflections. The realizing characters and their transversality
follow from the geometry.

**Proof.** The split coordinates belong to the image of the
semisimple summand of the refined Cartan decomposition, hence
to the derived ideal. Apply Proposition 58.3. $`\square`$


## 59. Restriction of the inducing representation across a central factor

**Definition 59.1.** A *central splitting* of pairs with common
compact group $`K`$ consists of a surjective equivariant Lie
homomorphism $`r:\mathfrak g_1\to\mathfrak g`$ and an equivariant
Lie section $`j`$. The maps are the identity on the compact
algebra under its two embeddings. The kernel of $`r`$ is central
in $`\mathfrak g_1`$ and fixed pointwise by $`K`$. Write
$`C=1-jr`$. Then $`\mathrm{im}C=\ker r`$, and $`C`$ kills
$`\mathfrak k`$, $`j\mathfrak g`$ and every bracket.

**Lemma 59.2.** Let $`(\tau,d_1)`$ be an irreducible admissible
module of the larger pair. Then $`(\tau,d_1j)`$ is irreducible
and admissible. There is a $`K`$-invariant character $`\chi`$ of
$`\mathfrak g_1`$, zero on $`j\mathfrak g`$, such that

$$
 d_1(X)=(d_1j)(rX)+\chi(X)1.
$$

**Proof.** For each $`X`$, the operator $`d_1(CX)`$ commutes with
the compact and infinitesimal actions. By Schur's lemma for
irreducible admissible modules, it is scalar. Pairing with
$`v,f`$ such that $`f(v)=1`$ gives the linear form
$`\chi(X)=f(d_1(CX)v)`$. This form is invariant and zero on all
brackets. The displayed formula implies that the two pairs
have the same invariant subspaces. The compact action and its
differential are unchanged. $`\square`$

Suppose that central splittings $`(r,j)`$ and $`(s,n)`$ of the
ambient and Levi pairs are compatible with the respective
Levi embeddings $`e_1,e`$, in the sense that
$`r e_1=e s`$ and $`e_1 n=j e`$. For a family of parabolics
indexed by $`i`$ write $`b_{1,i},b_i`$ for the inclusions and
$`q_{1,i},q_i`$ for the Levi projections. Assume a projection
between the two parabolics commuting with these maps and
inducing an isomorphism of their nilradicals. Assume that each
parabolic below has a positive grading and an opposite.

**Lemma 59.3.** For every $`i`$,

$$
 C b_{1,i}=e_1(1-ns)q_{1,i}.
$$

**Proof.** Let $`a`$ be the grading below. Every vector of the
lower nilradical is a bracket with the lift of $`a`$ in the
parabolic. Indeed, decompose into positive eigenspaces and
divide the components by their eigenvalues. The isomorphism
of nilradicals carries the adjoint action of the lift of $`na`$
to this action. Hence the same bracket description holds
above. In particular $`C b_{1,i}`$ kills the upper nilradical.
On the Levi the desired equality is $`C e_1=e_1(1-ns)`$,
which follows from the two compatibilities. $`\square`$

**Theorem 59.4.** Fix an arbitrary irreducible admissible action
$`(\tau,d_1)`$ of the larger Levi and a family $`\nu_{1,z}`$ of
invariant characters annihilating its compact algebra. Suppose
that the restrictions $`(\tau,d_1n)`$ and $`\nu_z=\nu_{1,z}n`$
satisfy the hypotheses on the inducing representation and
parameter in the restricted chamber theorem of §§53–54,
including the hypotheses on the relative walls for the product
assertion. Then the standard module, long image and simultaneous
product assertions of that theorem hold for the enlarged pairs.

**Proof.** Apply Lemma 59.2 to the Levi splitting, with character
$`\chi`$ zero on $`n\mathfrak l`$. Choose a linear left inverse $`t`$
of $`e_1`$. Define

$$
 c_z=(\chi+\nu_{1,z})tC.
$$

This is a $`K`$-invariant Lie character vanishing on $`\mathfrak k`$.
By Lemma 59.3, for every $`i`$,

$$
 c_z b_{1,i}=(\chi+\nu_{1,z}-\nu_zs)q_{1,i}.
$$

The half traces agree by the isomorphism of nilradicals.
Consequently every compact realization is obtained from the
corresponding restricted realization by inflation and addition
of the same scalar operator $`c_z(X)1`$. Apply §51 to the entire
system of operators. Since invariant subspaces are unchanged,
the intrinsic identifications of §54 follow as well. $`\square`$


## 60. The whole parabolic

**Proposition 60.1.** For $`P=G`$, let $`(\tau,d)`$ be an irreducible
admissible pair module. For each invariant Lie character $`\nu_z`$
annihilating $`\mathfrak k`$, the normalized induction is canonically
isomorphic to $`(\tau,d+\nu_z1)`$. The long operator is the identity.
It spans the space of endomorphisms, and the canonical map from the
head to the socle is an isomorphism. The constant identity family
satisfies every product relation.

**Proof.** The Levi projection is the identity, so its kernel and
the half trace are zero. A compact section satisfies
$`f(k)=\tau(k)f(1)`$, and every vector occurs at $`1`$. Evaluation
therefore identifies the induced representation with the indicated
twist. The twist has the same invariant subspaces as $`(\tau,d)`$.
Its radical is zero and its socle is the whole module. Schur's lemma
gives the endomorphism assertion. The coefficients of the identity
family are constant and all products are identities. $`\square`$


## 61. The restricted Weyl orbit of an ordinary slope

Use the notation of §§40–43. Let $`\mathfrak h`$ be the chosen
complex Cartan subalgebra of the semisimple summand and let
$`j`$ denote the inclusion of that summand in $`\mathfrak g`$.
Write $`Z_y\in\mathfrak h`$ for the split coordinates of §43,
so that $`jZ_y=H_y`$. Put

$$
 U=\lbrace T\in\mathfrak h:jT\in\mathfrak k\rbrace,
 \qquad \lambda(T)=\kappa_{\mathfrak g}(a,jT).
$$

In particular $`\lambda|_U=0`$ and
$`\lambda(Z_y)=\langle y,\zeta\rangle`$. Denote the complex Weyl
group by $`W_{\mathbb C}`$ and the restricted Weyl group by $`W`$.

**Definition 61.1.** The two bases have *compatible coroot
projections* if $`y\mapsto Z_{(y,0)}`$ is additive on $`X^*`$ and
if, for each simple complex root $`\alpha`$, there exist real
$`c_{\alpha i}\ge0`$ such that

$$
 \alpha^\vee-\sum_{i\in b}c_{\alpha i}Z_{(\alpha_i^\vee,0)}
       \in U,                                                     \tag{61.1}
$$

where $`b`$ indexes the simple restricted roots and
$`\alpha_i^\vee`$ is regarded as a linear form on $`X`$.

**Lemma 61.2.** Suppose that $`\lambda`$ takes real nonnegative
values on all positive complex coroots. If $`w\in W_{\mathbb C}`$
and $`\mathrm{Re}(w\lambda)`$ is nonnegative on these
coroots, then $`w\lambda=\lambda`$.

**Proof.** We induct on $`\ell(w)`$. The case $`w=1`$ is immediate.
Choose a simple root $`\alpha`$ with $`w\alpha<0`$. Then

$$
 0\le\lambda(\alpha^\vee)
    =\mathrm{Re}(w\lambda)((w\alpha)^\vee)\le0.
$$

Thus $`s_\alpha\lambda=\lambda`$. Since
$`\ell(ws_\alpha)=\ell(w)-1`$, the assertion follows by induction.
$`\square`$

**Lemma 61.3.** A split function $`f`$ is called a *recurring
slope* if there is a function $`c`$ such that $`c+zf`$ occurs as
an ordinary weight for uncountably many parameters $`z`$ on the
grading line. Under the hypotheses of §§40–42, each recurring
slope has the form

$$
 f(y)=\beta(Z_y),\qquad
 \beta\in W_{\mathbb C}\lambda,\qquad \beta|_U=0.
$$

The set of recurring slopes is stable under precomposition
with every simple restricted reflection.

**Proof.** Apply the finite affine list of §40 starting with
the uncountable set on which the specified weight occurs.
Removing the exceptional parameters leaves an uncountable
set. Since the list is finite, a single entry agrees with
$`c+zf`$ on an uncountable subset. Subtraction at two distinct
parameters gives the asserted equality of slopes. The compact
vanishing follows from §40. For a simple reflection $`s`$ which
changes $`f`$, apply Proposition 42.3. The new intercept is
$`y\mapsto c(ys)-r(ys)+r(y)`$. If $`s`$ fixes $`f`$, the original
intercept suffices. $`\square`$

**Theorem 61.4.** Assume (61.1) and the hypotheses of Lemma 61.3.
Every recurring slope has the form

$$
 f(y)=\langle y,v\zeta\rangle \qquad(v\in W).
$$

**Proof.** By Lemma 61.3 every recurring slope is additive on
the real split directions. Let $`H\in X^*`$ take the value one
on each simple restricted root. Choose $`w\in W`$ maximizing
$`\mathrm{Re}f(Hw)`$ among those $`w`$ for which
$`f'(y)=f(yw)`$ is a recurring slope. There is such a maximum
since $`W`$ is finite and the identity is allowed. For every
simple reflection $`s_i`$, the function $`y\mapsto f'(ys_i)`$
is again a recurring slope. Since $`Hs_i=H-\alpha_i^\vee`$,

$$
 \mathrm{Re}f'(\alpha_i^\vee)
   =\mathrm{Re}\thinspace f'(H)-\mathrm{Re}f'(Hs_i)\ge0 .
$$

Write $`f'(y)=\beta(Z_y)`$ as in Lemma 61.3. Apply (61.1) to
$`\lambda`$ and $`\beta`$. The values of $`\lambda`$ on simple
complex coroots are real and nonnegative, and the real parts
of the values of $`\beta`$ are nonnegative. Both conclusions
extend to every positive complex coroot by addition.
Lemma 61.2 gives $`\beta=\lambda`$. Hence
$`f(yw)=\langle y,\zeta\rangle`$ for all $`y`$, and the result
follows with $`v=w^{-1}`$. $`\square`$

**Corollary 61.5.** In the strict exponent bound of Corollary
43.3 and the long image theorem of §50, compatibility of the
coroot projections suffices for the passage from complex to
restricted Weyl orbits.

**Proof.** The slopes used in Corollary 41.3 are recurring
slopes. Apply Theorem 61.4 to these slopes and Proposition
43.2 to the resulting restricted Weyl translates. $`\square`$


## 62. A single temperedness condition on the inducing module

For normalized parabolic restriction we use
$`\mathbb C_{-\rho}\otimes V/\mathfrak n V`$.
The eigenvalues of precomposition on the dual of the
unnormalized quotient thus include the summand $`\rho`$.
This explains the sign in Definition 19.2. See
[Yom Din, §3.1, Definition 3.5 and Remarks 3.6–3.9](https://arxiv.org/pdf/1903.00582#page=9)
for this convention and the comparison with temperedness in
the real group setting.

**Lemma 62.1.** Let $`V`$ be a rational module of a complex
reductive algebraic group $`H`$, and let $`r:C\to H`$ have
Zariski dense image. Let $`B`$ be an $`r(C)`$-invariant
sesquilinear form on $`V`$, conjugate linear in the first
variable. Then $`T:v\mapsto B(v,-)`$ takes values in $`V^\vee`$
and its image is $`H`$-stable.

**Proof.** For a finite-dimensional $`H`$-submodule $`W`$, put
$`D=T(W)\subset V^*`$. This is a finite-dimensional complex
subspace stable under $`r(C)`$. For every $`f\in D`$ and
$`v\in D^\perp\subset V`$, the function
$`h\mapsto f(h^{-1}v)`$ is regular and vanishes on $`r(C)`$.
Hence it vanishes on $`H`$. Since $`D`$ is finite dimensional,
$`(D^\perp)^\perp=D`$. Thus $`D`$ is $`H`$-stable. Every vector
of $`V`$ belongs to such a $`W`$. $`\square`$

**Proposition 62.2.** In the setting of Lemma 62.1, let $`V`$
be an irreducible admissible $`(\mathfrak l,H)`$-module, with
Lie action $`d`$. Suppose $`B\ne0`$ and

$$
 B(d(X)v,w)+B(v,d(X)w)=0
$$

for all $`X`$ in a complex spanning set $`S`$ of $`\mathfrak l`$.
Then $`T`$ maps onto $`V^\vee`$ and intertwines $`d(X)`$ with
$`d^\vee(X)`$ for $`X\in S`$.

**Proof.** The displayed identity gives the asserted
intertwining relation. By Lemma 62.1 the image is stable
under $`H`$, and by the spanning condition it is stable
under $`\mathfrak l`$. Irreducibility of $`V^\vee`$ implies
surjectivity. $`\square`$

**Lemma 62.3.** Let $`E,E'`$ have split operators $`H_y,H'_y`$
and respective sets of nilradical operators $`N,N'`$, in the
notation of Definition 19.2. Let $`T:E\to E'`$ be a surjective
semilinear map with respect to a field automorphism $`e`$ of
$`\mathbb C`$ preserving real parts. Suppose that $`T(NE)\subset N'E'`$ and $`TH_y=H'_{Dy}T`$, where $`D:X^*\to X^*`$ is surjective
and

$$
 (Dy)(\rho_M)=y(\rho_M),\qquad
 (Dy)(\alpha_{\pi(i)})=y(\alpha_i) \quad(i\in J)
$$

for some permutation $`\pi`$ of $`J`$. If $`E`$ satisfies the ordinary
tempered exponent condition, then so does $`E'`$.

**Proof.** Let $`f`$ be a nonzero ordinary eigenform for $`E'`$ of
weight $`\eta`$. Then $`e^{-1}fT`$ is a nonzero linear eigenform on
$`E/NE`$, of weight $`y\mapsto e^{-1}(\eta(Dy))`$. Apply Definition
19.2, replace $`c_i`$ by $`c_{\pi^{-1}(i)}`$ and use surjectivity
of $`D`$. $`\square`$

**Theorem 62.4.** Let $`E`$ be an irreducible unitarizable
Harish-Chandra module of a Levi pair
$`(\mathfrak l_0\otimes_{\mathbb R}\mathbb C,H)`$, with a
Zariski dense real compact group. Assume the split operators
and the chosen generators of the first minimal nilradical
are real. Suppose some $`k\in H`$ sends these generators into
the complex span of the opposite generators and
$`\mathrm{Ad}(k)H_{+,y}=H_{-,Dy}`$ with $`D`$ as in
Lemma 62.3. Then the single temperedness condition on $`E`$ for
the first minimal nilradical implies both hypotheses of §50,
on $`E^\vee`$ for the first and on $`E`$ for the opposite.

**Proof.** Apply Proposition 62.2 to the invariant inner product,
with $`S`$ the real Lie algebra. Lemma 62.3 with $`e`$ complex
conjugation and $`D=1`$ gives the first assertion. For the second
use $`T=\tau(k)`$, $`e=1`$ and the given $`D`$. Covariance gives
the required inclusions and identities. $`\square`$

**Remark 62.5.** With $`H_{-,y}=-H_{+,y}`$ take $`k`$ representing
the longest element $`w_M`$ of the Levi Weyl group and
$`Dy=-y\circ w_M^{-1}`$. The operator $`-w_M`$ permutes the
simple Levi roots and fixes $`\rho_M`$, by invariance of the
root multiplicities. This gives precisely the coordinate
identities in Lemma 62.3. An imaginary split character may
be included in the inducing twist.

## 63. Conjugating the parabolics in the Weyl product

**Definition 63.1.** Let $`(\mathfrak l,H)`$ be the inducing
pair with embedding $`(e,i)`$ in $`(\mathfrak g,K)`$. For a
parabolic inclusion $`j:\mathfrak p\to\mathfrak g`$ with Levi
projection $`r`$ and section $`s`$ and for $`k\in K`$, put

$$
 e^k=\mathrm{Ad}(k)e,\qquad i^k(h)=ki(h)k^{-1},
 \qquad j^k=\mathrm{Ad}(k)j .
$$

Retain $`r,s`$ and the inducing module $`(E,\tau,d)`$ and
character $`\nu`$ of the abstract Levi. On the image of the
new embedding these are the transported module and character.
For example $`\nu^k(e^kX)=\nu(X)`$. Denote the corresponding
normalized induction by $`I^k`$.

**Lemma 63.2.** These formulas define a closed embedding of
pairs and a parabolic splitting. The normalizing character on
the abstract parabolic is unchanged.

**Proof.** Conjugation by $`k`$ is the composite of a left and
a right translation. It is regular with regular inverse given
by conjugation by $`k^{-1}`$. Its pullback on coordinate rings
is therefore onto. By equivariance the differential acts on
the compact algebra by the restriction of $`\mathrm{Ad}(k)`$.
The identity

$$
 \mathrm{Ad}(ki(h)k^{-1})\mathrm{Ad}(k)
 = \mathrm{Ad}(k)\mathrm{Ad}(i(h))
$$

proves the required covariance. Apply $`\mathrm{Ad}(k)`$
to the sum and intersection identities of the splitting.
Finally the action of $`\mathfrak p`$ on $`\ker r`$ is unchanged,
so that its half trace is unchanged. $`\square`$

**Proposition 63.3.** Let $`I`$ have compact action $`\rho`$ and
evaluation $`q:I\to E`$. Denote evaluation on $`I^k`$ by $`q^k`$.
There exists a unique isomorphism $`a_k:I\to I^k`$ satisfying

$$
 q^k a_k=q\thinspace\rho(k^{-1}).
$$

**Proof.** Put $`q'=q\thinspace\rho(k^{-1})`$. Then
$`q'\rho(i^k(h))=\tau(h)q'`$. Writing $`\sigma`$ for the
infinitesimal action on $`I`$, covariance gives

$$
 q'\sigma(j^kY)=q\thinspace\sigma(jY)\rho(k^{-1}).
$$

This is the parabolic evaluation identity by Lemma 63.2.
The translates of $`q'`$ separate points since those of $`q`$
do. For regular sections in the convention $`f(i(h)x)=\tau(h)f(x)`$,
the two mutually inverse changes of variable are
$`f(x)\mapsto f(k^{-1}x)`$ and $`f'(x)\mapsto f'(kx)`$.
Translations preserve regularity and the finite-dimensional
span of the values. Thus $`q'`$ realizes the full compact
induction for the conjugated embedding. The normalized
induction theorem gives $`a_k`$. Two such morphisms agree
after composing with all compact translates of evaluation,
hence are equal. $`\square`$

**Theorem 63.4.** Under the hypotheses of the simultaneous
standard module theorem, let $`C(u)`$ be the relative chamber
corresponding to a Weyl element $`u`$ taking the simple roots
of the Levi to simple roots. For each chamber $`C`$ choose
$`k_C\in K`$ and let $`U_C=I_C^{k_C}`$. Write $`D_{BC}:I_C\to I_B`$
for the normalized maps before conjugation. Set

$$
 T_{BC}=a_{k_B}D_{BC}a_{k_C}^{-1}:U_C\longrightarrow U_B .
$$

For $`u_0=1`$, $`u_{i+1}=v_i u_i`$ with every $`u_i`$ as above
and $`\ell(u_n)=\sum_{i<n}\ell(v_i)`$, put $`C_i=C(u_i)`$.
Then

$$
 0\ne T_{C_n C_0}=T_{C_n C_{n-1}}\cdots T_{C_1 C_0}.
$$

If $`u_n=w_Gw_M`$ is the product of the longest elements
of the ambient and Levi Weyl groups, the kernel of this
product is the greatest proper submodule of $`U_{C_0}`$,
and its image is the least nonzero submodule of $`U_{C_n}`$.
Every nonzero intertwiner between these endpoints induces a
unique isomorphism

$$
 U_{C_0}/\mathrm{rad}\thinspace U_{C_0}
 \space\xrightarrow{\space\sim\space}\space\mathrm{soc}\thinspace U_{C_n}
$$

of irreducible modules. These intertwiners span the same line.

**Proof.** The separating wall sets increase along the given
string by length additivity. Conjugation by the isomorphisms
of Proposition 63.3 preserves nonvanishing, identities and
composition on increasing intervals. Indeed, at each interior
vertex the two adjacent isomorphisms cancel. The longest
relative element reverses precisely the positive roots
outside the Levi, hence takes the initial chamber to the
opposite one. The original long operator has greatest proper
kernel, least nonzero image and spans the space of morphisms.
Precomposition and postcomposition with isomorphisms preserve
these three assertions. Passing to the quotient by the common
kernel proves the last statement. $`\square`$

**Remark 63.5.** Take $`k_{C(u)}`$ to represent $`u`$ on the
split Cartan. The parabolic of $`C(u)`$ becomes standard, with
Levi corresponding to $`uJ`$ and inducing parameter $`u\nu`$.
The intervening representative is
$`k_{C(u_{i+1})}k_{C(u_i)}^{-1}`$. This choice requires no
multiplicative section of the Weyl group. A separately chosen
representative of $`v_i`$ may differ by an element of the
centralizer of the split Cartan. Its action on the inducing
representation must then be included in the identification
of the target. Scalar changes of the normalized operators
obey the product formula of §20.

## 64. Projection of coroots for a maximally split Cartan

Let $`\mathfrak s`$ be the complex semisimple ideal in
$`\mathfrak g`$, let $`\mathfrak t`$ be a Cartan subalgebra of
$`\mathfrak s`$ and let $`\Phi`$ be its complex root system.
Write $`\kappa`$ for the Killing form of $`\mathfrak s`$.
The space $`X`$ is the real span of the restricted roots of
$`\mathfrak s`$. Denote the indivisible restricted roots by
$`R`$, their simple roots by $`\Delta`$ and the real split
inclusion by $`Z:X^*\to\mathfrak t`$. Write
$`H_i=Z(\alpha_i^\vee)`$ for $`i\in\Delta`$ and $`H_\beta`$
for the complex coroot of $`\beta\in\Phi`$.

**Lemma 64.1.** Suppose $`j:\mathfrak s\to\mathfrak g`$ is
injective and $`\mathfrak g`$ is the sum of $`j\mathfrak s`$
and its centralizer. Then
$`\kappa_{\mathfrak g}(jX,jY)=\kappa(X,Y)`$.

**Proof.** For a linear left inverse $`p`$ of $`j`$ put
$`A=\mathrm{ad}(jX)\mathrm{ad}(jY)`$. The sum
condition implies $`\mathrm{im}\thinspace A\subseteq j\mathfrak s`$,
so $`jpA=A`$. Taking traces gives

$$
 \mathrm{tr}_{\mathfrak g} A
 =\mathrm{tr}_{\mathfrak s}(pAj)
 =\mathrm{tr}_{\mathfrak s}
   (\mathrm{ad}(X)\mathrm{ad}(Y)).
$$

This proves the lemma. $`\square`$

**Lemma 64.2.** Assume that the complex simple roots restrict
to zero or to nonnegative multiples of positive restricted
roots, and every $`\alpha_i`$ occurs as a restriction. Assume
that each restricted simple reflection is induced on the
split subspace by an automorphism preserving the ambient
Killing form. Then $`d_i=\kappa(H_i,H_i)`$ and
$`d_\beta=\kappa(H_\beta,H_\beta)`$ are strictly positive
real numbers, and

$$
 2\kappa(H_i,Z(y)) =d_i\thinspace y(\alpha_i),\qquad
 2\kappa(H_\beta,Y)=d_\beta\thinspace\beta(Y)
 \quad(y\in X^*,\space Y\in\mathfrak t).
$$

**Proof.** On $`\mathfrak t`$ one has
$`\kappa(H,H)=\sum_{\gamma\in\Phi}\gamma(H)^2`$.
Each $`\gamma(H_\beta)`$ is a Cartan integer and
$`\beta(H_\beta)=2`$. Every $`\gamma(H_i)`$ is real, since
this holds on the simple complex roots. Some $`\gamma`$
restricts to $`\alpha_i`$ and thus takes value $`2`$ at $`H_i`$.
Both sums are strictly positive. The split reflection sends
$`Z(y)`$ to $`Z(y)-y(\alpha_i)H_i`$ and $`H_i`$ to $`-H_i`$.
The first identity follows by invariance and Lemma 64.1.
For the second, the complex coroot is proportional to the
Killing dual of the root. Evaluation at $`H_\beta`$ gives
the stated normalization. $`\square`$

**Theorem 64.3.** Suppose in addition that
$`\mathfrak t=\mathfrak t_c+Z(X^*)+\mathrm i Z(X^*)`$, where
$`\mathfrak t_c=\mathfrak t\cap j^{-1}(\mathfrak k)`$ and
$`\kappa(H_i,\mathfrak t_c)=0`$ for every $`i`$. If $`\beta`$
is a simple complex root and
$`\beta(Z(y))=\sum_i c_i y(\alpha_i)`$, then $`c_i\ge0`$ and

$$
 H_\beta\equiv
 \sum_i c_i\thinspace\frac{d_\beta}{d_i}\thinspace H_i
 \pmod{\mathfrak t_c}.
$$

**Proof.** Every positive restricted root is a nonnegative
integral sum of simple roots, by induction on height. This
gives the nonnegativity, also for a multiple of an indivisible
root. By Lemma 64.2 the difference between the two sides is
orthogonal to $`Z(X^*)`$. Write this difference as
$`W+Z(x)+\mathrm i Z(y)`$ with $`W\in\mathfrak t_c`$.
Pairing with $`H_i`$ gives
$`d_i(x(\alpha_i)+\mathrm i y(\alpha_i))=0`$ for each $`i`$.
As the simple roots form a basis, $`x=y=0`$. $`\square`$

**Corollary 64.4.** The compatible bases of the preceding
theorem satisfy the coroot condition of §61. The two metric
conditions on the split reflections and compact part hold for
the minimal wall Levis of §58.

**Proof.** Each representative acts by an adjoint automorphism
of $`\mathfrak g`$, and the split component of its minimal Levi
is orthogonal to $`\mathfrak k`$ under the ambient Killing form.
Apply Lemma 64.1 and Theorem 64.3. $`\square`$

## 65. The inner adjoint action and infinitesimal characters

**Definition 65.1.** For a complex semisimple Lie algebra
$`\mathfrak s`$, let $`\mathrm{Int}(\mathfrak s)`$ be
the subgroup of $`\mathrm{GL}(\mathfrak s)`$ generated by
$`e^{\mathrm{ad}X}`$ for which $`\mathrm{ad}X`$ is
nilpotent. For $`D^m=0`$ we use the finite exponential
$`e^D=\sum_{0\le r<m}D^r/r!`$.

**Lemma 65.2.** Let $`D,E`$ be nilpotent endomorphisms of
complex vector spaces $`M,N`$. The endomorphisms $`D\oplus E`$
and $`D\otimes1+1\otimes E`$ are nilpotent, with exponentials

$$
 e^{D\oplus E}=e^D\oplus e^E,\qquad
 e^{D\otimes1+1\otimes E}=e^D\otimes e^E.
$$

For a linear map $`f:M\to V`$ with $`fD=Af`$ and $`Af(v)=0`$,
one has $`f(e^Dv)=f(v)`$.

**Proof.** On the direct sum use a common nilpotence bound.
On the tensor product apply the binomial theorem to the
commuting nilpotent summands. For the last assertion observe
that $`f(D^rv)=A^rf(v)=0`$ for $`r>0`$. $`\square`$

**Proposition 65.3.** Each element of
$`\mathrm{Int}(\mathfrak s)`$ is a Lie automorphism
whose extension to $`U=U(\mathfrak s)`$ fixes $`Z(U)`$ pointwise.

**Proof.** For $`D=\mathrm{ad}X`$ nilpotent on
$`\mathfrak s`$, the bracket intertwines
$`D\otimes1+1\otimes D`$ with $`D`$. Thus $`e^D`$ preserves the
bracket by Lemma 65.2, and $`e^{-D}`$ is its inverse.
Denote its extension to $`U`$ by $`F`$ and put $`A(u)=Xu-uX`$.

We claim that for each $`u\in U`$ there is a vector space $`M`$
with a nilpotent endomorphism $`T`$, a vector $`v`$ and a linear
map $`f:M\to U`$ with

$$
 f(v)=u,\qquad fT=Af,\qquad f e^T=Ff .
$$

The canonical map $`\mathfrak s\to U`$ supplies these identities
on generators. The scalars have the trivial action. A sum of
two such vectors has a lift on the direct sum using the sum
of the two maps. For a product, take the tensor product of
the maps followed by multiplication in $`U`$. The derivation
rule for $`A`$ gives the second identity, and multiplicativity
of $`F`$ and Lemma 65.2 give the third. This proves the claim
by generation of $`U`$.

For central $`u`$ one has $`Af(v)=0`$, so $`F(u)=f(e^Tv)=u`$.
The universal property of $`U`$ shows that extensions preserve
the identity and composition, hence also inverses. This
proves the proposition. $`\square`$

**Corollary 65.4.** Suppose the compact adjoint action on
the semisimple ideal is inner. Then the centre of its
enveloping algebra acts by scalars on every irreducible
admissible module of the pair, provided the complementary
summand centralizes the ideal.

**Proof.** The central operators commute with the entire
Lie algebra by the condition on the complement. They commute
with every compact element by Proposition 65.3 and covariance
of the action of $`U`$. Apply the admissible Schur lemma.
$`\square`$

In particular one does not need connectedness of the compact
group. A covering with the same adjoint action has the same
property.

## 66. Weight vectors in the minimal nilradical

Let $`i:\mathfrak u\to\mathfrak g`$ denote the inclusion of a
minimal nilradical. In a Cartan refinement the image of $`i`$
is stable under the Cartan $`j\mathfrak t`$ and contained in
$`j\mathfrak s`$. Write $`\mathfrak n`$ for the parabolic
nilradical and $`\mathfrak u_M`$ for the minimal nilradical
in the Levi, so $`\mathfrak u=\mathfrak n+\mathfrak u_M`$.
Let $`a`$ be a central element of the Levi grading
$`\mathfrak n`$ by strictly positive real degrees.

**Proposition 66.1.** The image of $`\mathfrak u`$ has a finite
basis of simultaneous weight vectors for every split direction.
The weight of each basis vector takes a real nonnegative value
at $`a`$.

**Proof.** The inverse image $`j^{-1}(\mathrm{im}i)`$
is stable under $`\mathfrak t`$. By the weight decomposition
of a submodule for a nilpotent Lie algebra, it is the sum
of its intersections with the generalized weight spaces
in $`\mathfrak s`$. These are ordinary weight spaces since
each element of the Cartan acts semisimply in the adjoint
representation. Their images therefore give simultaneous
eigenvectors of the split directions. Their nonzero images
span $`\mathrm{im}i`$, so one can select a basis.

To verify the sign, the homogeneous vectors of $`\mathfrak n`$
have positive degree and $`\mathfrak u_M`$ has degree zero.
A nonzero eigenvector in their span cannot have a different
eigenvalue from all of theirs, by the independence of the
distinct eigenspaces of $`\mathrm{ad}a`$. $`\square`$

**Lemma 66.2.** An arbitrary spanning set $`N`$ of the Levi
nilradical can be used in the ordinary exponent criterion.
The same change of generators is valid in the leading
quotient of the induced module and in the comparison of
opposite ordinary exponents.

**Proof.** Use the positive homogeneous spanning family $`S`$
in the Iwasawa decomposition of the Levi. The spans of $`N`$
and $`S`$ agree, as do their images under the Levi inclusion.
Adjoining the parabolic nilradical preserves this equality.
For any Lie action $`d`$ and two subsets with equal spans,
the spans of their images under $`d`$ agree. Hence the
subspaces obtained by applying any fixed number of such
operators agree, by induction on that number. In particular
the spaces of linear forms annihilating their first powers
coincide. These are the spaces used in all three criteria.
$`\square`$

## 67. The real weight of the grading

**Proposition 67.1.** In the notation of §64 suppose the
restrictions of complex simple roots on the complexified
split directions have the form

$$
 \beta(Z(y,z))=y(v_\beta)+\mathrm i z(v_\beta)
$$

for $`v_\beta\in X`$. Let $`x\in X^*`$ vanish on the simple
Levi roots and be positive on the remaining simple roots.
Then there exists a unique $`\zeta\in X`$ satisfying

$$
 \kappa(Z(x,0), Z(y,z))=y(\zeta)+\mathrm i z(\zeta)
 \quad\text{for all }y,z\in X^* .
$$

The weight $`\zeta`$ vanishes on the simple Levi coroots and
is strictly positive on the other simple coroots.

**Proof.** Each simple complex root is real linear on the
real split coordinates. It takes the same value on $`Z(y,z)`$
as on $`Z(y,0)+\mathrm i Z(z,0)`$. Since the simple complex
roots form a basis of the dual of the semisimple Cartan, the
map $`y\mapsto Z(y,0)`$ is real linear and
$`Z(y,z)=Z(y,0)+\mathrm i Z(z,0)`$. By the root trace formula,

$$
 \kappa(Z(x,0),Z(y,0))
 =\sum_{\gamma\in\Phi}\gamma(Z(x,0))\thinspace\gamma(Z(y,0))
$$

is real. The canonical isomorphism $`X\simeq X^{**}`$ thus
gives a unique $`\zeta`$ representing this functional of $`y`$.
Extending by complex linearity gives the displayed identity.
For each simple restricted root, Lemma 64.2 and symmetry yield

$$
 2\langle\zeta,\alpha_i^\vee\rangle
   =d_i x(\alpha_i).
$$

This proves the assertion since $`d_i>0`$. $`\square`$

By Lemma 64.1 the same identity holds with the ambient
Killing form and the given inclusion of the split component
of the Levi.

## 68. Normalization at the two minimal parabolics

Continue to write $`H_y`$ for the real split Cartan direction
corresponding to $`y\in X^*`$. Write $`\mathfrak u_M`$ for the
minimal nilradical in the inducing Levi, and
$`\mathfrak u=\mathfrak n+\mathfrak u_M`$ for the nilradical
of the corresponding minimal parabolic of $`G`$.

**Definition 68.1.** The restricted weight $`\rho_M\in X`$ is
specified by the formula

$$
 y(\rho_M)
 =\tfrac12\mathrm{tr}(\mathrm{ad}H_y|_{\mathfrak u_M})
 \quad(y\in X^*).
$$

Here the trace is taken on the complex span of any given set
of generators of $`\mathfrak u_M`$ as a vector space. All
restricted root multiplicities are thus included.

**Lemma 68.2.** The full minimal half trace is given by

$$
 r(y,0)=\rho_P(H_y)+y(\rho_M).
$$

**Proof.** The positive eigenspaces of the parabolic grading
span the kernel of the Levi projection. This projection is
the identity on the minimal Levi nilradical, so the sum
$`\mathfrak u=\mathfrak n\oplus\mathfrak u_M`$ is direct. Both
summands are stable under $`\mathrm{ad}H_y`$. Their
inclusions identify the restrictions of this endomorphism
with the two adjoint endomorphisms used to define the half
traces. The trace of their direct sum is the sum of their
traces. In positive restricted rank, the source parabolic
for any one of the minimal walls realizes this computation
for the given $`r`$. In restricted rank zero the simple root basis is empty, hence $`y=0`$ and $`H_y=0`$. The minimal half trace is then defined to be zero. The assertion holds in this case as well. $`\square`$

**Proposition 68.3.** Use the coordinates $`H'_y=-H_y`$ in the
opposite chamber. Suppose that a compact Levi element $`k`$
carries $`\mathfrak u_M`$ to the opposite minimal Levi nilradical
and satisfies

$$
 \mathrm{Ad}(k)H_y=H'_{D y},\qquad
 (D y)(\rho_M)=y(\rho_M)
$$

for a surjection $`D:X^*\to X^*`$. Let $`a`$ have Killing weight
$`\xi`$ as in §67. Write
$`\nu=\nu_0+\kappa(a,-)`$ with $`\mathrm{Re}\nu_0(H_y)=0`$
for every $`y`$. Denote the minimal half trace in the opposite
chamber by $`r'`$. Then

$$
 \begin{aligned}
 \mathrm{Re}(-\nu(H_y)+\rho_P(H_y)-r(y,0))
   &=-y(\xi)-y(\rho_M),\\
 \mathrm{Re}(\nu(H'_y)+\rho_{\bar P}(H'_y)-r'(y,0))
   &=-y(\xi)-y(\rho_M).
 \end{aligned}
$$

**Proof.** The restriction of $`\mathrm{Ad}(k)`$ conjugates
the adjoint actions of $`H_y`$ and $`H'_{D y}`$ on the two minimal
Levi nilradicals. Conjugation invariance of trace, surjectivity
of $`D`$ and the second displayed condition give the same weight
$`\rho_M`$ in the opposite coordinates. By Lemma 68.2 the
differences of the two parabolic and minimal half traces
both equal $`-y(\rho_M)`$. The character contributions have real
part $`-y(\xi)`$ by the definition of the Killing weight and the
reversal of the split directions. $`\square`$

## 69. The split centre of the inducing Levi

Let $`\Delta=\lbrace\alpha_i\rbrace`$ denote the simple restricted roots,
$`J`$ the indices of the simple Levi roots, and $`X`$ the real
restricted weight space of the derived algebra. Write

$$
 X_J=\lbrace\mu\in X:\langle\mu,\alpha_i^\vee\rangle=0\space(i\in J)\rbrace.
$$

For $`x\in X^*`$ let $`H_x`$ be the corresponding real split direction.
We identify the Levi Lie algebra with its image in $`\mathfrak g`$.
The real split component of the centre of $`G`$ is treated separately
as in §§51 and 59.

**Proposition 69.1.** There is a unique real linear isomorphism
$`B:X\longrightarrow X^*`$ such that

$$
 \kappa(H_{B\mu},H_y)=y(\mu)
   \qquad(\mu\in X,\space y\in X^*).
$$

For every $`i`$ one has
$`2\langle\mu,\alpha_i^\vee\rangle=d_i (B\mu)(\alpha_i)`$ with
$`d_i>0`$ independent of $`\mu`$.

**Proof.** By the calculation in §67 the real linear map
$`x\mapsto(y\mapsto\kappa(H_x,H_y))`$ takes values in $`X^{**}`$.
By Lemma 64.2 any $`x`$ in its kernel vanishes on every simple
root and hence vanishes identically. Equal dimensions give
bijectivity. Compose the natural isomorphism $`X\to X^{**}`$
with the inverse. Evaluating at the simple coroots gives the
asserted identities. $`\square`$

**Definition 69.2.** For $`\mu\in X_J`$ put $`J_P(\mu)=H_{B\mu}`$.
Thus $`B\mu`$ vanishes on all simple Levi roots. If $`a=H_x`$ has
Killing weight $`\xi`$ as in §67, then $`\xi\in X_J`$ and
$`J_P(\xi)=a`$ by uniqueness.

**Lemma 69.3.** Let $`x`$ be zero on the simple roots in $`J`$ and
positive on the remaining simple roots. If $`f`$ is a linear
functional on $`X^*`$, nonnegative on the open chamber and zero
at $`x`$, then $`f(y)=0`$ for every $`y`$ vanishing on the simple
roots in $`J`$.

**Proof.** Choose a point $`z`$ in the open chamber. For each
real $`t`$, the point $`z+ty+cx`$ is in that chamber for all
sufficiently large positive $`c`$. Evaluation on the simple
Levi roots is unchanged, and each of the finitely many
remaining inequalities holds for all sufficiently large $`c`$.
Thus $`f(z)+tf(y)\geq 0`$ for every $`t`$, which implies
$`f(y)=0`$. $`\square`$

**Proposition 69.4.** For the grading $`a=H_x`$ of the preceding
lemma, $`J_P(X_J)`$ centralizes $`\mathfrak l`$.

**Proof.** Fix $`\mu\in X_J`$ and put $`y=B\mu`$. Each simple
complex root restricts to zero or to a nonnegative multiple of
a positive restricted root. Evaluation of a positive complex
root on the real split directions is therefore nonnegative
in the open chamber. Lemma 69.3 implies that each such root
vanishing on $`H_x`$ vanishes also on $`H_y`$. Negation gives the
same implication for the negative roots.

In the semisimple ideal the image of $`\mathrm{ad}H_y`$
therefore lies in the sum of the nonzero eigenspaces of
$`\mathrm{ad}H_x`$. The two adjoint actions commute, so
$`\mathrm{ad}H_y`$ preserves the kernel of
$`\mathrm{ad}H_x`$. This kernel is disjoint from the
indicated sum. Thus every element commuting with $`H_x`$ in
the ideal commutes with $`H_y`$. The complementary central
summand commutes with both elements. Since $`\mathfrak l`$
centralizes $`H_x`$, this proves the proposition. $`\square`$

**Proposition 69.5.** The compact Levi $`H`$ fixes $`J_P(X_J)`$
pointwise, also when $`H`$ is disconnected. Here we assume that
the real compact Levi is Zariski dense in $`H`$ and contained in
the chosen real form of $`K`$. In the opposite Iwasawa
coordinates of §53 write $`A(y)=-H_y`$.

**Proof.** Take a real compact Levi element $`k`$ and let $`x`$
be the point of the face defining the grading. The element $`k`$
fixes $`A(x)`$. For each fundamental weight direction $`A(d_i)`$
of §53, the real linear functional

$$
 z\longmapsto
 \kappa(A(d_i),A(z)-\mathrm{Ad}(k)A(z))
$$

is nonnegative in the open chamber, by the compact maximum
theorem applied to $`k^{-1}`$. Reality of these pairings is
part of the real Cartan decomposition. The functional vanishes
at $`x`$. By Lemma 69.3 it vanishes at $`y=B\mu`$ for
$`\mu\in X_J`$.

Put $`W=\mathrm{Ad}(k)A(y)-A(y)`$. By Proposition 69.4
both terms are central in the Levi algebra. Hence $`W`$ commutes
with all split directions. For an interior split element $`T`$
and a generator $`U`$ of the positive restricted nilradical with
$`[T,U]=cU`$, $`c>0`$, invariance gives

$$
 c\kappa(W,U)=\kappa([W,T],U)=0.
$$

Consequently $`W`$ is orthogonal to that nilradical. The same
argument applies to every split direction.

The split coefficients of $`W`$ in the Iwasawa decomposition
vanish by the fundamental weight equalities. Thus $`W`$ is a sum
of a compact vector and a vector in the indicated nilradical.
Every split element is orthogonal to both summands. The vector
$`W`$ itself belongs to the noncompact Cartan summand, hence is
orthogonal to the compact algebra. Applying the Iwasawa
decomposition to an arbitrary vector gives
$`\kappa(W,\mathfrak g)=0`$. Both terms of $`W`$ belong to the
derived ideal, where the Killing form is nondegenerate.
Therefore $`W=0`$.

Finally each matrix coefficient of the difference
$`\mathrm{Ad}(h)H_y-H_y`$ is regular on $`H`$. It vanishes
on the dense real subgroup and therefore vanishes everywhere.
Linear functionals separate vectors. $`\square`$

**Corollary 69.6.** The complex linear extension of $`J_P`$ to
$`\mathbb C\otimes_{\mathbb R}X_J`$ is a split family in the
sense of §56.

**Proof.** Propositions 69.4 and 69.5 prove centrality and
invariance. Orthogonality to the compact Lie algebra follows
from $`H_y=-A(y)`$ and the Cartan decomposition. All three
identities extend by complex linearity. $`\square`$

## 70. The two standard module theorems

Retain the notation of §§1, 62, 68 and 69. The following
statements apply to arbitrary irreducible tempered inducing
modules. We spell out the structural hypotheses on the real
reductive pair used in these statements.

* Choose opposite parabolics with a common Levi and a central
  real grading element $`a`$ whose compact centralizer is the
  compact Levi. The grading is strictly positive on the
  nilradical of $`P`$.
* Use compatible maximally split Cartans, minimal parabolics,
  compact real forms and Iwasawa decompositions in the two
  orientations, as in §§53 and 64–69. Choose the restricted
  root system of indivisible roots. Use only real generators
  of the minimal Levi nilradical in the first orientation.
* Take the real compact Levi to be Zariski dense in its
  complexification. The representative of the longest Levi
  element and its action on the radicals and the half sum
  are constructed in §72. The half sum is determined by
  the restricted weights as proved in §73.
* Assume the inducing module is an irreducible unitarizable
  Harish-Chandra module satisfying the minimal tempered
  exponent criterion of §62. The character $`\nu`$ is invariant
  under the compact Levi, vanishes on its Lie algebra and
  satisfies

  $$
  \mathrm{Re}\nu(H_y)=\mathrm{Re}\kappa(a,H_y)
                  \quad(y\in X^*).
  $$

Write $`I=I_P(E,\nu)`$ and $`O=I_{\bar P}(E,\nu)`$ for the normalized
algebraic inductions. The case of the whole group is covered in §60.
In the proper case the restricted base is nonempty.

**Theorem 70.1 (Langlands quotient).** Both $`I`$ and $`O`$ are
Harish-Chandra modules and
$`\dim_{\mathbb C}\mathrm{Hom}_{\mathfrak g,K}(I,O)=1`$.
Every nonzero $`T:I\to O`$ satisfies

$$
 \ker T=\mathrm{rad}I,\qquad
 \mathrm{im}T=\mathrm{soc}O,\qquad
 I/\mathrm{rad}I\xrightarrow{\thickspace\sim\thickspace}\mathrm{im}T.
$$

The kernel contains every proper submodule, and the image is
irreducible. For every surjection $`p:I\to L`$ onto a simple
representation there is exactly one isomorphism
$`\alpha:L\to\mathrm{im}T`$ with $`\alpha p=T`$ after
corestricting $`T`$. Moreover every homomorphism from a proper
submodule of $`I`$ to $`O`$ vanishes.

The opposite module $`O`$ is monoform. This means that $`O\ne0`$
and every nonzero morphism from a submodule of $`O`$ to $`O`$ is
injective.

**Proof.** Proposition 67.1 supplies the real weight $`\xi`$
of $`a`$, zero on the simple Levi coroots and strictly positive
on the remaining ones. By §62 the one tempered exponent
condition for $`E`$ implies the corresponding conditions for
$`E^\vee`$ in the first orientation and for $`E`$ in the opposite
orientation. The trace calculation of §68 gives the common
real shift $`-y(\xi)-y(\rho_M)`$. Apply §54 to these two
normalized algebraic inductions. In particular the vanishing
statement for proper submodules and the existence of a
nonzero morphism hold for the given character. The restriction
of any nonzero morphism to each proper submodule is zero, so
its kernel is the greatest proper submodule. Every simple
quotient has this same kernel by maximality. Hence the map on
quotients induced by $`T`$ is an isomorphism and is unique by
surjectivity. The identification with the opposite socle and
the assertion about the space of maps follow from §54. $`\square`$

For the simultaneous assertion assume, in addition, that
the real compact Levi lies in the chosen real compact form
of the ambient group. For every chamber take the parabolic
with the prescribed Levi and the corresponding opposite.
At adjacent chambers use the common larger Levi and the
two inverse images of §56. These hypotheses specify the
parabolic geometry. They do not prescribe any operators.

**Theorem 70.2 (Weyl factorization).** There is a simultaneous
rational normalization of the compact intertwining operators
for the character family

$$
  \nu_z(Y)=\nu(Y)+\kappa(J_{P,\mathbb C}(z-o),Y),\qquad
  o=1\otimes\xi,\qquad z\in\mathbb C\otimes_{\mathbb R} X_J .
$$

On each increasing interval it is regular and nonzero at $`o`$.
Let $`U_i`$ be the normalized algebraic induction at $`\nu`$ for
chamber $`i`$, and write $`T_{ij}:U_i\to U_j`$ for the resulting
intertwiner. Then $`T_{ii}=1`$ and

$$
 T_{ik}=T_{jk}T_{ij}\qquad(i\leq j\leq k).
$$

Suppose $`u_0=1`$, $`u_{j+1}=v_ju_j`$ and
$`\ell(u_n)=\sum_{j<n}\ell(v_j)`$, with every $`u_j`$ carrying
the simple Levi roots to simple roots in the fixed base. Write
$`Q_j`$ for the chamber of $`u_j`$. Then

$$
 T_{Q_0Q_n}=T_{Q_{n-1}Q_n}\cdots T_{Q_0Q_1}.
$$

For $`u_n=w_Gw_M`$, the product of the two longest elements,
this composition has the irreducible image of Theorem 70.1.

**Proof.** By Corollary 69.6 the embedding of the split
parameter space is an invariant family of central directions.
Translate $`\nu`$ by $`-J_{P,\mathbb C}(o)`$ using the Killing
pairing. The resulting character has purely imaginary values
on the real split Cartan, and adding the variable direction
$`J_{P,\mathbb C}(z)`$ gives exactly $`\nu_z`$. The exponent
comparisons of §§62 and 68 apply simultaneously. The split
standard module theorem of §56 gives the coherent rational
normalization in the compact realization. At $`o`$ the character
is $`\nu`$. The unique isomorphisms with the normalized
inductions that preserve evaluation at the identity therefore
transport the maps to $`U_i`$. Intermediate isomorphisms cancel
in every product. Length additivity gives nested sets of
separating walls, hence the displayed identity. The relative
longest element has the full set of separating walls, so its
value is nonzero between the extreme chambers. Theorem 70.1
applies. $`\square`$

The prescribed representatives of the Weyl elements can be
included by §63. Independent choices of scalar normalization
have the effect described in §55.

## 71. The individual factors and their normalizations

Let $`i<j`$ be adjacent chambers in Theorem 70.2. Thus the
separating wall sets differ by a single wall. Use the Levi
$`L'`$ of that wall and the common parabolic $`P'`$ with Levi
$`L'`$. The two parabolics at $`i,j`$ are the inverse images of
opposite parabolics $`B,B'`$ of $`L'`$ with Levi $`L`$. Write
$`\lambda`$ for the linear coordinate of the wall, normalized
by $`\lambda(o)=1`$. Denote the inner normalized inductions
by $`V_B(t),V_{B'}(t)`$, where $`t=\lambda(z)`$. They have a
common compact realization. Write $`v,v'`$ for the evaluations
on the original two compact realizations and $`e`$ for evaluation
on the inner compact realization.

**Theorem 71.1.** All the $`U_i`$ of Theorem 70.2 are
Harish-Chandra modules. At each increasing adjacency the
outer evaluations in stages $`r,q`$ satisfy $`er=v`$ and $`eq=v'`$.
For the coherent normalization $`T_{ij}`$ there is a unique
nonzero regular value

$$
 S:V_B(1)\longrightarrow V_{B'}(1)
 \quad\text{such that}\quad q T_{ij}=S r .
$$

Consequently every factor attached to a single wall is the
normalized induction of an opposite operator in $`L'`$.

**Proof.** The initial induction and the induction from the
contragredient data are finitely generated by the compact
Casimir argument. Every chamber is accessible from the initial
one by a sequence of increasing adjacencies. The theorem on
finite generation in stages therefore gives finite generation
in each chamber. Admissibility follows from compact induction.
The isomorphism with the normalized algebraic induction preserves
both properties. The same reasoning, by passage to subquotients,
applies to the head and the socle.

Use induction in stages at the specified adjacency. The composite
evaluations give $`er=v`$ and $`eq=v'`$. Finite generation descends
to the inner source by evaluation, so the opposite line theorem
gives a nonzero regular value $`S_0`$. Its induction $`U`$ is a nonzero
regular value for the given direction, and $`qU=S_0r`$. By the
uniqueness of the line of regular values, $`U=cT_{ij}`$ for a
nonzero scalar $`c`$. Hence $`S=c^{-1}S_0`$ satisfies the equation.
The map $`r`$ is surjective. It follows that the equation determines
$`S`$ uniquely. $`\square`$

**Corollary 71.2.** In an admissible length-additive product for
$`w_Gw_M`$ one may use any nonzero regular factors and change the
realization at each intermediate chamber by a fixed isomorphism.
The resulting product has the radical as kernel and the irreducible
opposite socle as image. Every simple quotient is uniquely
isomorphic to this image over the initial module.

**Proof.** By §55 each factor is a nonzero scalar multiple of the
coherently normalized value. Multiplication of the operators
multiplies these scalars and cancels the intermediate isomorphisms.
The product therefore differs from the transported long value by
a nonzero scalar. Its kernel and image are unchanged. Theorem 70.1
gives the assertion about simple quotients. $`\square`$

## 72. Opposition in the inducing Levi

We retain the Cartan decompositions of §70. The restrictions
of the two split Cartans are $`H_y`$ and $`H'_y=-H_y`$. Write
$`A(y)=-H_y`$ in the ambient restricted Iwasawa decomposition,
where the inclusion of the Levi is understood. Let $`J`$ be the
simple Levi roots and $`\xi`$ the real inducing parameter. Let
$`\mathfrak u_+,\mathfrak u_-`$ be the spans of the two sets
of minimal Levi radical generators, and let
$`\mathfrak z=\bigcap_y\ker(\mathrm{ad}H_y|_{\mathfrak l})`$.

**Lemma 72.1.** Let $`y`$ be strictly positive on the simple
restricted roots. The spaces $`\mathfrak u_+`$ and $`\mathfrak u_-`$
are the sums of eigenspaces of $`\mathrm{ad}H_y`$ in
$`\mathfrak l`$ for eigenvalues of positive and negative real
part, respectively. Moreover,

$$
   \mathfrak l=\mathfrak u_+\oplus\mathfrak u_-\oplus\mathfrak z .
$$

**Proof.** Write $`T`$ for the sum of the two ambient minimal
radicals and the ambient centralizer of all split directions.
In the notation of the restricted Iwasawa decomposition, each
$`X_i`$ lies in $`T`$, since it has either a nonzero restricted
weight of the specified sign or weight zero. For arbitrary
$`Y\in\mathfrak g`$ the Iwasawa expansion gives
$`Y+\sum_i r_i(Y) Z_i\in T`$. Substitution of $`X_j`$ shows
$`Z_j\in T`$ by $`r_i(X_j)=\delta_{ij}`$. Thus $`T=\mathfrak g`$.

Projection onto $`\mathfrak l`$ along the two parabolic radicals
restricts on either parabolic to its Levi projection. It therefore
commutes with the adjoint action of $`\mathfrak l`$. The ambient
centralizer lies in $`\mathfrak l`$ since it centralizes the
grading. Projection gives
$`\mathfrak l=\mathfrak u_++\mathfrak u_-+\mathfrak z`$.
The projected restricted root vectors in the first two
summands have the asserted signs whenever nonzero. The third
summand is killed by $`\mathrm{ad}H_y`$. Independence of
eigenspaces for distinct eigenvalues proves directness and
the two asserted equalities. $`\square`$

**Theorem 72.2.** The opposition representative and the
half-trace identity used in §§62, 68 and 70 follow from the
compatible Cartan and restricted Iwasawa decompositions and
the compact centralizer hypothesis.

**Proof.** Let $`w_J`$ be the longest element of the stabilizer
of $`\xi`$. It is an involution reversing precisely the positive
roots of zero coroot pairing. The map $`-w_J`$ preserves the
positive coroots of the Levi. If the image of a simple Levi
coroot were not simple, its decomposition as a sum of two
positive coroots would necessarily have both summands of zero
pairing by dominance. Applying $`-w_J`$ again would decompose
the initial simple coroot. Thus
$`w_J\alpha_i=-\alpha_{\pi(i)}`$ for an involution $`\pi`$ of $`J`$.

Take a reduced expression for $`w_J`$ in the simple reflections
of the Levi. Each chosen compact representative fixes the
grading, by the reflection formula, and hence belongs to the
compact Levi. Their product in reverse order is an element $`k`$
such that

$$
   \mathrm{Ad}(k)H_y=H_{y\circ w_J}=H'_{D y},
   \qquad D y=-y\circ w_J.
$$

Here the order is reversed because the action on the directions
is by precomposition. Thus $`D^2=1`$ and
$`(D y)(\alpha_{\pi(i)})=y(\alpha_i)`$.

Choose $`\delta`$ taking value one on every simple restricted
root. The direction $`D\delta-\delta`$ annihilates $`J`$, so
$`H_{D\delta}-H_\delta`$ is central in the Levi by the split
centre theorem. Consequently

$$
 \mathrm{Ad}(k)\mathrm{ad}H_\delta
 =-\mathrm{ad}H_\delta\thinspace\mathrm{Ad}(k)
 \quad\text{on }\mathfrak l .
$$

By Lemma 72.1 the representative exchanges the two minimal
radicals. Finally, the trace of $`\mathrm{ad}H_{D y}`$
on $`\mathfrak l`$ vanishes by reductivity. Its trace on
$`\mathfrak z`$ is zero and its trace on $`\mathfrak u_-`$
is the negative of the trace of $`\mathrm{ad}H_y`$ on
$`\mathfrak u_+`$ by conjugation. Hence
$`(D y)(\rho_M)=y(\rho_M)`$, as required. $`\square`$

## 73. The half sum in the exponent criterion

**Proposition 73.1.** For the initial parabolic of §70 there is
a unique $`\rho_M\in X`$ satisfying

$$
  y(\rho_M)=\tfrac12\mathrm{tr}
    (\mathrm{ad}\thinspace H_y|_{\mathfrak u_+})
  \qquad(y\in X^*).
$$

Thus specifying $`\rho_M`$ by the above trace formula imposes no
additional assumption on a standard module.

**Proof.** Project the positive ambient restricted root vectors
along the two parabolic radicals to the inducing Levi. The image
of the ambient minimal radical is precisely $`\mathfrak u_+`$,
since this minimal radical is the sum of $`\mathfrak u_+`$ and
the radical of the initial parabolic. The projection commutes
with the Levi action, so every nonzero projected vector has its
original real restricted weight. Choose a basis of
$`\mathfrak u_+`$ from these vectors. Put
$`\rho_M=\frac12\sum_j\gamma_j`$, where $`\gamma_j`$ are their
weights. In this basis the diagonal entries of the action of
$`H_y`$ are $`y(\gamma_j)`$. Summing proves the formula, also for
the empty basis. Real linear functionals separate points, which
proves uniqueness. $`\square`$

## 74. Existence of length-additive factorizations at the relative walls

Write $`\mathcal I(w)`$ for the positive restricted roots of the
reduced system carried to negative roots by $`w`$, and
$`\ell(w)=|\mathcal I(w)|`$. The admissible Weyl elements are
those carrying the simple Levi roots to simple roots. The
chamber of an admissible element $`u`$ is denoted by $`Q(u)`$.
For a positive root $`\alpha`$ outside the Levi write

$$
  r_\alpha=\frac{\alpha^\vee|_{X_J}}{\langle\xi,\alpha^\vee\rangle}.
$$

The roots with the same $`r_\alpha`$ correspond to just one
relative wall.

**Lemma 74.1.** For Weyl elements $`u,v`$, the equality
$`\ell(vu)=\ell(v)+\ell(u)`$ holds if and only if
$`\mathcal I(u)\subseteq\mathcal I(vu)`$. In this case

$$
  \mathcal I(v)=u\bigl(\mathcal I(vu)\setminus\mathcal I(u)\bigr).
$$

**Proof.** For a product of additive length the inclusion follows
by extending a reduced expression for $`u`$ on the left. Conversely,
suppose the inclusion holds. For $`\beta\in\mathcal I(v)`$ the
root $`u^{-1}\beta`$ must be positive. Otherwise $`-u^{-1}\beta`$
would be inverted by $`u`$ and made positive by $`vu`$. Thus
$`u^{-1}\beta`$ belongs to the indicated difference. Conversely,
$`u`$ carries the difference into $`\mathcal I(v)`$ by the definitions
of the signs. Counting proves the assertion. $`\square`$

**Theorem 74.2.** Let $`u_0=1`$, $`u_{j+1}=v_j u_j`$, where
$`u_0,\dots,u_n`$ are admissible. Then

$$
 \ell(u_n)=\sum_{j<n}\ell(v_j)
 \quad\Longleftrightarrow\quad
 Q(u_0)\le\cdots\le Q(u_n).
$$

For every admissible endpoint $`u_n`$ such a product exists with
exactly one relative wall crossed at each step. At a step crossing
the wall $`r`$ one has

$$
 \mathcal I(v_j)=u_j\lbrace\alpha\mid
   \langle\xi,\alpha^\vee\rangle>0,\space r_\alpha=r\rbrace.
$$

In particular there is such a product for $`w_Gw_M`$.

**Proof.** An admissible element preserves positivity of positive
Levi roots. Membership of every other positive root in its
inversion set is equivalent to membership of the corresponding
wall in its separating wall set. Thus nesting of the wall sets is
equivalent to nesting of the inversion sets. Apply Lemma 74.1
at each step. The converse uses subadditivity, which implies
additivity at every intermediate step from additivity of the
total length. The identity for $`\mathcal I(v_j)`$ follows from
the difference formula in the lemma.

For existence, choose a minimal gallery to the desired chamber.
Use the bijection between chambers and admissible representatives,
and take $`v_j=u_{j+1}u_j^{-1}`$. In the opposite chamber the
separating wall set is full. The element $`w_Gw_M`$ is admissible
and inverts precisely the positive roots outside the Levi.
Uniqueness of the representative therefore gives the last
assertion. $`\square`$

A single step of this gallery has relative rank one. Its length
in the ambient Weyl group counts all the roots with the indicated
normalized restriction and may exceed one.

**Corollary 74.3.** Suppose that $`E`$ and $`\nu`$ satisfy the
hypotheses of the standard module theorem of §71. For the
gallery in Theorem 74.2 with endpoint $`w_Gw_M`$, write $`I_j`$
for the normalized induction belonging to $`Q(u_j)`$, in any
fixed conjugate realization. There are nonzero operators
$`T_{j+1,j}:I_j\to I_{j+1}`$, each obtained by induction from
the corresponding relative rank one Levi, such that

$$
  T_{n,0}=T_{n,n-1}\cdots T_{1,0}.
$$

Here $`T_{n,0}`$ denotes the coherently normalized opposite
operator. If each factor is replaced by any nonzero regular
value of a rational intertwining family in the same direction,
the product still identifies $`I_0/\mathrm{rad}I_0`$
with $`\mathrm{soc}I_n`$. Every irreducible quotient of
$`I_0`$ is uniquely isomorphic to the image by an isomorphism
commuting with the two quotient maps.

**Proof.** Use the common normalization of §71 and transport
the operators by the same isomorphism at both occurrences of
each intermediate module. The intervening isomorphisms cancel.
Theorem 74.2 gives the inclusions of separating wall sets
required for the product formula, and the adjacent maps are
induced by the evaluation identity of §71. Each replacement
is a nonzero scalar multiple of the corresponding map by
uniqueness of the regular line. Thus the product changes by a
nonzero scalar. Its kernel and image are unchanged. The
assertion about quotient maps follows from the first
isomorphism theorem and surjectivity. $`\square`$

## 75. The two theorems for a reductive group with split centre

Let $`\mathfrak z`$ be the complexification of a split central
summand. Write $`\mathfrak g_1=\mathfrak g\oplus\mathfrak z`$,
$`\mathfrak l_1=\mathfrak l\oplus\mathfrak z`$ and
$`\mathfrak p_{1,i}=\mathfrak p_i\oplus\mathfrak z`$. The compact
groups act trivially on $`\mathfrak z`$, and their Lie algebras
lie in the first summands. Use the same compact inclusion on
the enlarged pair. Denote the projections and sections on the
ambient algebra by $`r,j`$ and on the Levi by $`m,n`$. The sections
respect the inclusions and $`n`$ is defined over the real forms.
Equivalently one may use compatible split central projections
inducing isomorphisms of the corresponding nilradicals, as
in §51.

**Lemma 75.1.** Let $`(E,\tau,d_1)`$ be any irreducible
unitarizable Harish-Chandra module for the enlarged Levi. Put
$`d=d_1n`$. Then $`(E,\tau,d)`$ is again an irreducible
unitarizable Harish-Chandra module. For a character $`\chi`$
of $`\mathfrak l_1`$ vanishing on $`n\mathfrak l`$ one has

$$
 d_1(Y)=d(mY)+\chi(Y)1_E.
$$

**Proof.** The character and irreducibility follow from §59.
A subspace is stable under $`d_1`$ if and only if it is stable
under $`d`$ by surjectivity of $`m`$ and the scalar formula. Hence
the same finite sets generate over the respective enveloping
algebras. Finite multiplicities follow from equality of the
compact actions. Restrict the invariant positive form along
the real section $`n`$. The infinitesimal invariance equations
hold because $`n`$ carries real Lie elements to real Lie
elements. $`\square`$

Let $`\nu_1`$ be an invariant character of $`\mathfrak l_1`$
vanishing on the compact Lie algebra, and put $`\nu=\nu_1n`$.
Write $`\mu_z`$ for the variable parameter of Theorem 70.2
on the smaller Levi, with $`\mu_o=\nu`$. For a single parameter
one may simply put $`\mu_o=\nu`$.

**Proposition 75.2.** The characters

$$
 \eta_z(Y)=\nu_1(Y)+\mu_z(mY)-\nu_1(nmY)
$$

satisfy $`\eta_o=\nu_1`$. There is a single invariant character
$`c`$ of $`\mathfrak g_1`$, trivial on the compact Lie algebra,
such that the enlarged normalized induction at $`\eta_z`$ is
isomorphic, by equality of evaluations at the identity, to
the original normalized induction at $`\mu_z`$ with action

$$
 \sigma_{1,i,z}(X)=\sigma_{i,z}(rX)+c(X)1.
$$

In particular $`c`$ is independent of $`i,z`$.

**Proof.** All three summands defining $`\eta_z`$ vanish on
brackets. Extend $`\chi+\nu_1`$ linearly from the enlarged
Levi to the ambient algebra and compose with $`1-jr`$. This
defines $`c`$, since $`1-jr`$ kills brackets and the compact Lie
algebra and has pointwise fixed central image. If $`p_{1,i}`$
is the Levi projection of the enlarged parabolic, the central
projection identity of §59 gives

$$
  c|_{\mathfrak p_{1,i}}
   =(\chi+\nu_1-\nu_1nm)p_{1,i}
   =(\chi+\eta_z-\mu_zm)p_{1,i}.
$$

The two nilradicals are isomorphic under projection, so their
normalizing half traces agree. The formula is therefore the
normalized parabolic evaluation equation. The compact action,
separation and the space of possible compact sections are
unchanged. The compact realization theorem proves the desired
isomorphism. $`\square`$

**Theorem 75.3.** Under the geometric assumptions of
Theorem 70.1 for the smaller pair, suppose that $`E`$ is as in
Lemma 75.1 and satisfies the ordinary tempered exponent
inequalities for the minimal Levi radical. Suppose that
$`\nu_1n`$ has the prescribed strictly positive real part on
the restricted root directions. Then all the conclusions of
Theorem 70.1 hold for the enlarged normalized inductions.
Under the additional geometric assumptions of Theorem 70.2
the exact product formulas there also hold, for the family
$`\eta_z`$. There is no inequality on the real part of
$`\nu_1|_{\mathfrak z}`$.

**Proof.** The ordinary exponent inequalities are precisely
those for the restriction of Lemma 75.1. Apply Theorem 70.1
to this restriction. By Proposition 75.2 the enlarged
inductions differ from the original ones by a common scalar
character after pullback. Subtracting this scalar from the
intertwining equations, including those on a submodule, and
using surjectivity of $`r`$ gives the same morphisms. Thus
vanishing on proper submodules, monoformness of the target
and existence of a nonzero morphism are preserved. Apply
the image argument of Theorem 70.1. This part uses only two
opposite parabolics. For the simultaneous statement apply
Theorem 70.2 and Proposition 75.2 in each chamber. The
underlying operators and their rational dependence are
unchanged. The evaluation isomorphisms cancel between
successive factors. $`\square`$

## 76. Multiplicity one without a length hypothesis

**Proposition 76.1.** Let $`I,O`$ satisfy the conclusions of
Theorem 70.1 or 75.3, let $`0\ne T:I\to O`$ and put
$`J=\mathrm{im}T`$. If $`C\subseteq I`$ and
$`0\ne q:C\to J`$, then $`C=I`$ and $`\ker q=\ker T`$.
If $`D\subseteq O`$ and $`0\ne q:D\to J`$, then $`D=J`$ and
$`\ker q=0`$. Thus the only subquotient isomorphic to $`J`$
in the source is $`I/\ker T`$, and the only one in the target
is $`J/0`$.

**Proof.** Compose $`q:C\to J`$ with the inclusion into $`O`$.
Vanishing on proper submodules forces $`C=I`$. The map $`q`$
is then surjective by simplicity, and its kernel is the
unique maximal submodule. On the other side, monoformness
of $`O`$ makes $`q:D\to J`$ injective. Since $`J`$ is the least
nonzero submodule of $`O`$, one has $`J\subseteq D`$. The
restriction $`q|_J`$ is injective and hence nonzero, and is
surjective by simplicity. Therefore $`D=J`$. $`\square`$

## 77. A scalar test for the exact normalization

Fix a common compact realization of the standard system of
Theorem 70.2. Write $`s,t`$ for the initial and opposite chambers
and $`D_{ij}`$ for the coherent maps. Let $`B_{ij}`$ be any nonzero
regular choice for $`i\le j`$, with no prior product identities.
Here regularity has the meaning of §§15 and 20. Values off the
increasing intervals will play no role.

**Lemma 77.1.** For any collection of constants
$`c_i\in\mathbb C^\times`$ the operators
$`(c_j/c_i)D_{ij}`$ on increasing intervals are the values of a
simultaneous rational standard system.

**Proof.** Multiply the entire rational family from $`i`$ to $`j`$
by $`c_j/c_i`$. This changes no regular line. The intermediate
factors cancel in every product, including the identities on
the generic set. $`\square`$

**Theorem 77.2.** Choose $`v`$ in the initial module and a
linear functional $`f`$ on the opposite module such that
$`f(B_{st}v)\ne0`$. Set

$$
 m_j=f(B_{jt}B_{sj}v),\qquad
 n_{ij}=f(B_{jt}B_{ij}B_{si}v)\quad(i\le j).
$$

Then all these numbers are nonzero. The operators

$$
  A_{ij}=\frac{m_j}{n_{ij}}B_{ij}
$$

are independent of $`v,f`$ and form a simultaneous rational
standard system. In particular they satisfy the exact product
formula along every admissible length-additive factorization.
The original choices $`B_{ij}`$ themselves form such a system
if and only if $`m_j=n_{ij}`$ for every $`i\le j`$.

**Proof.** There exist unique $`b_{ij}\in\mathbb C^\times`$ with
$`B_{ij}=b_{ij}D_{ij}`$ by the one-dimensionality of the regular
lines. The common normalization gives

$$
 \begin{aligned}
 m_j &= b_{jt}b_{sj} f(D_{st}v),\\
 n_{ij} &= b_{jt}b_{ij}b_{si} f(D_{st}v).
 \end{aligned}
$$

The coefficient $`f(D_{st}v)`$ is nonzero because $`b_{st}\ne0`$.
Division proves $`A_{ij}=(b_{sj}/b_{si})D_{ij}`$. Apply
Lemma 77.1 and Theorem 74.2. If the coefficients agree, the
correction factors are one. Conversely the product identity
$`B_{ij}B_{si}=B_{sj}`$ implies $`n_{ij}=m_j`$. $`\square`$

**Remark 77.3.** If $`B_{ss}=1`$, the normalization preserves
every prescribed map $`B_{sj}`$ out of the initial chamber.
It also preserves the prescribed long operator. All choices
of a detecting vector and functional give the same result,
even when the compact representation has multiplicities.

## 78. Comparison using only the finite dual of the Levi

Fix an increasing interval $`i\le j`$. Write $`V`$ for the space
of compact sections, $`q:V\to E`$ for evaluation at the identity,
and $`E^\vee`$ for the finite contragredient of $`E`$. Let $`x`$
be the parameter, $`u`$ a direction of generic simplicity as in
§20. Thus along every parallel complex line the exceptional
set for each chamber is at most countable. Suppose
$`U\subseteq\mathbb C`$ has the property

$$
  0\in\overline{U\setminus C}\quad\text{for every countable }
  C\subseteq\mathbb C.
$$

For example one may use a punctured disc or an open real
interval with endpoint zero. In the latter case every sufficiently
small real interval contains uncountably many points.

**Theorem 78.1.** Let $`B(t)`$ be compact intertwiners intertwining
the two Lie actions at $`x+tu`$ for $`t\in U`$ sufficiently close to
zero. Suppose the following limits exist for all $`v,f`$ and
are not all zero,

$$
 L(v,f)=\lim_{\substack{t\to0\\t\in U}}
       f(q(B(t)v)),\qquad v\in V,\space f\in E^\vee .
$$

There is a unique intertwiner $`B_{ij}`$ at $`x`$ such that
$`f(q(B_{ij}v))=L(v,f)`$ for every $`v,f`$. This intertwiner is
nonzero and regular.

**Proof.** Let $`T`$ be the nonzero regular value of the standard
system for this interval. For any compact intertwiner $`D`$ the
vanishing of all $`f(q(Dv))`$ implies $`q(Dv)=0`$ by separation
using the finite dual. Replacing $`v`$ by each compact translate
and using equivariance gives $`D=0`$ because compact translates of
the evaluation separate points. In particular there exist
$`w,f_0`$ with $`f_0(q(Tw))\ne0`$.

Take a regular representative of $`T`$ on a generic set. On the
intersection of this set with both simplicity sets all minors
of the two families of coefficients vanish by the scalar
endomorphism theorem. Restricting to this intersection deletes
at most countably many parameters of $`U`$. Zero remains in its
closure, so passage to the limit as in Lemma 20.1 gives

$$
 L(v,f) f_0(q(Tw))=f(q(Tv)) L(w,f_0).
$$

Consequently $`B_{ij}=L(w,f_0)T/f_0(q(Tw))`$ has the desired
values. Since some limit is nonzero, this is a nonzero scalar
multiple of $`T`$. The separation argument gives uniqueness.
$`\square`$

**Corollary 78.2.** Suppose we are given such limits
$`L_{ij}`$ separately on every increasing interval of the
standard system. For $`v,f`$ with $`L_{st}(v,f)\ne0`$, put

$$
  m_j=L_{jt}(B_{sj}v,f),\qquad
  n_{ij}=L_{jt}(B_{ij}B_{si}v,f).
$$

Then all these numbers are nonzero, and $`(m_j/n_{ij})B_{ij}`$
form a coherent rational system. The uncorrected values form
such a system exactly when $`m_j=n_{ij}`$ for every increasing
interval.

**Proof.** Use Theorem 78.1 on each interval and apply
Theorem 77.2 to the resulting maps, with functional $`f q`$.
$`\square`$

**Remark 78.3.** No space of completed vectors is required
for the limiting operator in Theorem 78.1. The scalar convergence
and the intertwining equations at approaching parameters must
still be proved for any specified integral realization.

## 79. Construction of the determinant coordinates

Retain the real Cartan chamber of §§64–72. Write $`A(y)=-H_y`$ for
the split Cartan map used in the determinant calculation. Thus the
positive minimal radical for $`H_y`$ is the opposite radical for $`A(y)`$.
For $`v\in X`$ set

$$
 \mathfrak g^-(v)=
 \lbrace Y\in\mathfrak g\mid [A(y),Y]=-y(v)Y\text{ for all }y\in X^\vee\rbrace.
$$

**Lemma 79.1.** For every $`v\in X`$ and $`w`$ in the restricted Weyl group,

$$
 \dim_{\mathbb C}\mathfrak g^-(wv)=\dim_{\mathbb C}\mathfrak g^-(v).
$$

If $`\alpha`$ is simple, $`\mathfrak g^-(\alpha)\ne0`$.

**Proof.** Choose a word for $`w`$ in simple reflections. The product,
in reverse order, of the corresponding minimal wall representatives
gives $`k`$ with
$`\mathrm{Ad}(k)A(y)=A(y\circ w)`$. Hence
$`\mathrm{Ad}(k^{-1})`$ maps $`\mathfrak g^-(v)`$ injectively into
$`\mathfrak g^-(wv)`$. Applying this also to $`w^{-1}`$ proves the equality.
For a simple root $`\alpha`$, choose a complex root of the derived
algebra restricting to $`\alpha`$ as in §64. The image in $`\mathfrak g`$
of a nonzero vector in its root space is a nonzero element of
$`\mathfrak g^-(\alpha)`$. $`\square`$

Let $`\Phi^+`$ denote the positive roots of the reduced restricted
system. Suppose $`N^-`$ consists of vectors of positive $`A`$-weights
$`c\alpha`$, where $`c>0`$ and $`\alpha\in\Phi^+`$. Let $`X_j`$, $`j\in I`$,
be a finite family with $`X_j\in\mathfrak g^-(\gamma_j)`$, where
$`\gamma_j=0`$ or $`\gamma_j`$ is such a positive multiple. Write
$`\mathfrak n^-=\langle N^-\rangle_{\mathbb C}`$ and
$`\mathfrak n^+=\langle X_j\mid\gamma_j\ne0\rangle_{\mathbb C}`$.
Let $`Z_j`$ be the compact generators, viewed in $`\mathfrak g`$. Fix
coordinate forms $`r_j`$ with $`r_j(X_i)=\delta_{ij}`$. In the notation
of §53 the linear Iwasawa expansion is

$$
 Y=V+\sum_{\alpha\text{ simple}}
 \kappa(A(d_\alpha),Y)A(\alpha^\vee)-\sum_{j\in I} r_j(Y)Z_j,
 \qquad V\in\mathfrak n^-.
$$

**Proposition 79.2.** Suppose this expansion holds for every $`Y`$.
Choose $`\delta\in X^\vee`$ with value one on every simple root.
Then $`\mathfrak n^+`$ is the entire negative spectral subspace for
$`\mathrm{ad}A(\delta)`$. It has basis $`(X_j)_{\gamma_j\ne0}`$.
Projection along the sum of the nonnegative eigenspaces followed
by the corresponding coordinate forms gives a map $`p`$ satisfying

$$
 [A(y),\ker p]\subseteq\ker p,\qquad
 [\mathfrak n^-,\ker p]\subseteq\ker p,\qquad
 [X_j,\mathfrak n^+]\subseteq\mathfrak n^+
$$

for all $`y,j`$.

**Proof.** Let $`\mathfrak z`$ be the centralizer of the split Cartan.
All $`X_j`$ lie in $`\mathfrak n^-+\mathfrak n^++\mathfrak z`$.
Apply the expansion to $`X_i`$. Duality of the $`r_j`$ shows that
$`Z_i`$ lies in the same sum. By the expansion again, the sum is all
of $`\mathfrak g`$. Its summands lie, respectively, in the positive,
negative and zero spectral subspaces. Independence of distinct
eigenspaces gives equality in each inclusion. The coordinate
forms imply linear independence of the displayed basis.
The Jacobi identity gives
$`[\mathfrak g_s,\mathfrak g_t]\subseteq\mathfrak g_{s+t}`$ for the
eigenspaces of $`\mathrm{ad}A(\delta)`$. This gives the two
kernel assertions and the invariance of the negative summand. $`\square`$

**Theorem 79.3.** In the preceding setting, assume also the reality
of the $`r_j`$ on compact conjugates of $`A(y)`$ for real $`y`$. Then the
linear expansion extends to all the restricted Iwasawa coordinates
of §53, including the multiplicities in the determinant character.

**Proof.** Enumerate the nonzero weights, with repetitions, as
$`c_i\alpha_i`$ with $`\alpha_i\in\Phi^+`$ and $`c_i>0`$. Put

$$
 D=\lbrace1\rbrace\cup\lbrace c_i\mid i\rbrace,\qquad
 m_D(\beta)=\sum_{d\in D}d\thinspace\dim_{\mathbb C}\mathfrak g^-(d\beta).
$$

By Lemma 79.1 this function is Weyl invariant and strictly positive
on the simple roots. For $`\beta>0`$ and $`d\in D`$, the space
$`\mathfrak g^-(d\beta)`$ lies in the negative spectral subspace.
Let $`f_i`$ denote the basis vector of weight $`-c_i\alpha_i`$ for $`A`$
from Proposition 79.2. Comparing the coefficients of $`f_i`$ in
the weight equations for every $`y`$ shows that

$$
 \dim_{\mathbb C}\mathfrak g^-(d\beta)
 =\lvert\lbrace i\mid c_i\alpha_i=d\beta\rbrace\rvert.
$$

Reducedness and positivity imply $`c_i\alpha_i=d\beta`$ if and only if
$`\alpha_i=\beta`$ and $`c_i=d`$. Interchanging the finite sums gives
$`\sum_{\alpha_i=\beta} c_i=m_D(\beta)`$. For a negative root the sum
on the left is empty. This gives exactly the trace formula required
in §52. In particular, if both $`\beta`$ and $`2\beta`$ occur over an
indivisible root, their contributions are
$`\dim\mathfrak g^-(\beta)+2\dim\mathfrak g^-(2\beta)`$. $`\square`$

## 80. The compact real form of a complexified pair

Let $`C`$ be a compact real Lie group, with Lie algebra $`\mathfrak c`$,
and let $`K`$ be the complex algebraic compact group of a Harish-Chandra
pair. Suppose $`r:C\to K`$ is a compact real form in the sense of the
project. Thus $`r`$ is injective, the pullback $`r^*`$ on regular functions
is injective with smooth image, and every smooth function on $`C`$
whose right translates span a finite-dimensional space lies in this
image. Let $`Y_j`$ be a finite real spanning family of $`\mathfrak c`$.
Choose $`Z_j\in\mathrm{Lie}K`$, acting as left-invariant derivations
on $`\mathbb C[K]`$, such that

$$
  (Z_j f)(1)=d(r^*f)_1(Y_j)\qquad(f\in\mathbb C[K]).
$$

For a complexified pair this is the specified tangent identity with
$`Z_j`$ the image of $`1\otimes Y_j`$.

**Lemma 80.1.** The restriction algebra is closed under complex
conjugation. There is a Haar probability on the whole compact group
invariant under both left and right translations and positive on
nonempty open sets.

**Proof.** For $`\Delta f=\sum_i a_i\otimes b_i`$ the right translates
of $`\overline{r^*f}`$ lie in the span of the $`\overline{r^*a_i}`$.
These functions are smooth by real linearity of conjugation. The
representative function condition gives the first assertion. Normalize
a left Haar measure by its mass on $`C`$. Each right translate is again
a left Haar probability, hence equals the original measure by
uniqueness. Positivity is the open set property of Haar measure.
$`\square`$

**Lemma 80.2.** For $`Y\in\mathfrak c`$ and a left-invariant derivation
$`Z`$ satisfying the same tangent identity, for every $`k\in C`$,
$`t\in\mathbb R`$ and $`f\in\mathbb C[K]`$,

$$
 \frac{d}{dt}(r^*f)(k\exp(tY))=(r^*(Zf))(k\exp(tY)).
$$

**Proof.** At $`k=1`$ and $`t=0`$, use the differential of the
exponential at zero. Apply that identity to the regular function
$`x\mapsto f(r(k\exp(tY))x)`$. The one-parameter subgroup law and
left invariance give the formula. $`\square`$

**Theorem 80.3.** The given compact real form and spanning family
satisfy the compact hypotheses on the restriction algebra, measure,
directions and short paths used in §§46–47 and 53. The group and
the homomorphism $`r`$ are unchanged.

**Proof.** Lemma 80.1 supplies the conjugation and the measure.
By Lemma 80.2, the curves $`k\exp(tY_j)`$ realize all the specified
directions at every $`k`$. Let $`U`$ be any neighborhood of $`1`$ in $`C`$
and let $`\delta>0`$. The map
$`(a_j)\mapsto\sum_j a_jY_j`$ admits a continuous linear section $`s`$.
Choose a ball about zero in $`\mathfrak c`$ on which the exponential
is a homeomorphism onto its image, contained in $`U`$, and for which
$`\sum_j |s(X)_j|\le\delta`$ throughout the ball. The image contains
a neighborhood of $`1`$. If $`k=\exp X`$ belongs to this image, the
path $`\exp(tX)`$, $`0\le t\le1`$, stays in $`U`$. The derivation
$`\sum_j s(X)_jZ_j`$ satisfies the tangent identity for $`X`$ by
linearity. Lemma 80.2 therefore gives the required short path with
constant coefficients. No connectedness of $`C`$ was used. $`\square`$

## 81. The form attached to an opposite morphism

Let $`\mathfrak g=\mathbb C\otimes_{\mathbb R}\mathfrak g_0`$ and let
$`K_0`$ be a Zariski dense compact real form of $`K`$. We identify
$`\mathfrak g_0`$ with $`1\otimes\mathfrak g_0`$. In this section $`V`$ and
$`W`$ are algebraic $`(\mathfrak g,K)`$-modules. The symbol $`V^\vee`$
denotes the restricted contragredient as in §1.

**Definition 81.1.** A *Hermitian duality* of $`W`$ with $`V`$ is a
conjugate-linear bijection $`D:W\to V^\vee`$ for which the pairing
$`\langle w,v\rangle=(Dw)(v)`$ satisfies

$$
 \langle kw,kv\rangle=\langle w,v\rangle,\qquad
 \langle Xw,v\rangle+\langle w,Xv\rangle=0
 \quad(k\in K_0,\space X\in\mathfrak g_0).
$$

A sesquilinear form on $`V`$ is conjugate-linear in its first variable.
It is *invariant* if it satisfies these two identities with both
variables in $`V`$. Hermitian symmetry is the additional identity
$`H(v,w)=\overline{H(w,v)}`$.

**Lemma 81.2.** Given a Hermitian duality $`D`$, the assignment

$$
 T\longmapsto B_T,\qquad B_T(v,w)=(D(Tv))(w)
$$

is a conjugate-linear bijection from
$`\mathrm{Hom}_{\mathfrak g,K}(V,W)`$ to the space of all
invariant sesquilinear forms on $`V`$.

**Proof.** Equivariance gives both invariance identities. Conversely,
let $`B`$ be invariant and define $`Fv=B(v,\cdot)`$. For each $`v`$ take a
finite-dimensional $`K`$-stable subspace $`U`$ containing $`v`$. Its image
$`F(U)`$ is finite-dimensional and stable under the contragredient
action of $`K_0`$. For $`f\in F(U)`$ and $`x`$ annihilated by $`F(U)`$ the
regular function $`k\mapsto f(k^{-1}x)`$ vanishes on $`K_0`$, hence on
$`K`$. The annihilator of the annihilator of a finite-dimensional
space of linear functionals is that space. Thus $`F(U)`$ is $`K`$-stable
and $`Fv\in V^\vee`$.

Now $`T=D^{-1}F`$ is linear. Invariance of the two pairings gives
equivariance for $`K_0`$ and $`\mathfrak g_0`$. Density and regularity
give equivariance for $`K`$, and complex linearity gives equivariance
for $`\mathfrak g`$. Injectivity of $`D`$ proves uniqueness. Finally,
$`B_{cT}=\overline c B_T`$. $`\square`$

**Theorem 81.3.** Suppose that $`T:V\to W`$ is nonzero and spans the
space of morphisms. Let $`D`$ be a Hermitian duality and let
$`q:V\to J`$ be a surjective morphism with $`\ker q=\ker T`$. There
exists $`u\in V`$ with $`B_T(u,u)\ne0`$. For any such $`u`$ set

$$
 H_u(v,w)=\frac{B_T(v,w)}{B_T(u,u)}.
$$

Then $`H_u`$ is invariant Hermitian, $`H_u(u,u)=1`$, and every invariant
sesquilinear form $`A`$ satisfies $`A=A(u,u)H_u`$. The radical of $`H_u`$
is $`\ker T`$. There is a unique nondegenerate invariant Hermitian form
$`h_u`$ on $`J`$ satisfying $`h_u(qv,qw)=H_u(v,w)`$. Moreover,

$$
 J\text{ is unitarizable}
 \quad\Longleftrightarrow\quad
 H_u(v,v)\ge 0\quad\text{for every }v\in V.
$$

**Proof.** By Lemma 81.2 the invariant sesquilinear forms constitute
the line generated by $`B_T`$. If $`B_T(v,v)=0`$ for all $`v`$, expansion at
$`v+w`$ and $`v+iw`$ gives both $`B_T(v,w)+B_T(w,v)=0`$ and
$`B_T(v,w)-B_T(w,v)=0`$. This contradicts $`B_T\ne0`$. The normalization
then gives the formula for every $`A`$. The adjoint form
$`(v,w)\mapsto\overline{H_u(w,v)}`$ is invariant and has value $`1`$ at
$`(u,u)`$, so it equals $`H_u`$. By injectivity of $`D`$, the left radical
is precisely $`\ker T`$. Hermitian symmetry gives the same right
radical. Hence $`H_u`$ descends uniquely to a nondegenerate form on $`J`$.

Suppose first that $`J`$ admits a positive invariant form. Its pullback
is a scalar multiple of $`H_u`$, and the scalar is positive because
$`qu\ne0`$. Conversely, nonnegativity gives a positive semidefinite
form on $`J`$. If $`h_u(x,x)=0`$, nonnegativity at $`x+ty`$ for all real
$`t`$ implies $`\mathrm{Re}h_u(x,y)=0`$. Replacing $`y`$ by $`iy`$
gives $`\mathrm{Im}h_u(x,y)=0`$ as well. Nondegeneracy implies
$`x=0`$. Thus the descended form is positive definite. $`\square`$

For the long morphism one may take $`q`$ to be the projection onto
the head of the standard module. Theorem 81.3 applies just as well
to any realization of the quotient with the indicated kernel. It
requires no choice of a compact type.

## 82. Hermitian duality of normalized induction

Keep the compact real form of §80. Write $`H_0`$ and $`H`$ for the
compact real Levi group and its complexification. Assume that the
inclusion $`i:H\hookrightarrow K`$ maps $`H_0`$ into $`K_0`$ and that $`H_0`$
is Zariski dense in $`H`$. Write $`j:\mathfrak p\hookrightarrow\mathfrak g`$
for the parabolic inclusion and $`r:\mathfrak p\to\mathfrak l`$ for its
Levi projection. We assume the parabolic splitting hypotheses of
the compact realization theorem. The ambient and Levi Lie algebras
and the two complex compact Lie algebras are reductive. Characters
of the Levi algebra used below are invariant under $`H`$ and zero on
$`\mathrm{Lie}H`$.

**Lemma 82.1.** An irreducible unitarizable Harish-Chandra module $`E`$
is in Hermitian duality with itself.

**Proof.** Fix a positive invariant form $`B`$. The map $`v\mapsto B(v,\cdot)`$
lands in $`E^\vee`$ by the finite-dimensional argument in Lemma 81.2.
Its image is stable under $`H`$ by density and under $`\mathfrak l`$
by infinitesimal invariance on the real form and complex linearity of
the action. The restricted contragredient of an irreducible admissible
module is irreducible, by admissible biduality and exactness of the
restricted dual. Thus the map is surjective. It is injective by
positivity. $`\square`$

Let $`Z_j`$ be the finite family of compact directions of §80. For the
next lemma assume that for every $`k\in K_0`$ and $`X\in\mathfrak g_0`$
one can write

$$
 \mathrm{Ad}(k)X=jY+\sum_j c_j Z_j,
 \qquad Y\in\mathfrak p_0,\quad c_j\in\mathbb R ,
$$

where the compact directions are identified with their ambient
images and $`\mathfrak p_0=j^{-1}(\mathfrak g_0)`$.

**Lemma 82.2.** Suppose a conjugate-linear isomorphism $`D_0:F\to F'`$
intertwines the $`H_0`$ actions and the two normalized parabolic actions
on $`\mathfrak p_0`$. It induces a conjugate-linear isomorphism $`S`$ of
the corresponding compact realizations intertwining $`K_0`$ and
$`\mathfrak g_0`$. If $`p,q`$ denote evaluation at the identity, then
$`qS=D_0p`$.

**Proof.** For a regular section $`v`$ of the first realization prescribe
$`(Sv)(k)=D_0(v(k))`$ for $`k\in K_0`$. To see that the prescription
extends to a regular section on $`K`$, expand $`v`$ in a basis of a
finite-dimensional subspace containing its values. Apply $`D_0`$ to
these basis vectors and conjugate the scalar coefficients on $`K_0`$.
The latter extend to regular functions by §80. The extension is
unique by density. The covariance identity extends first from $`K_0`$
to $`K`$ and then from $`H_0`$ to $`H`$ by regularity. In the second
extension one uses rationality of the target $`H`$-action. The same
construction for $`D_0^{-1}`$ is inverse to $`S`$.

On $`K_0`$ the formula commutes with translations, and at $`1`$ it gives
$`qS=D_0p`$. Differentiating along the curves of §80 yields equivariance
for each $`Z_j`$. This differentiation reduces to scalar coefficients
on finite-dimensional spaces, and differentiation in a real variable
commutes with complex conjugation. The evaluation laws and the
hypothesis on $`D_0`$ give

$$
 qS\thinspace d\pi(jY)=q\thinspace d\pi'(jY)S\qquad(Y\in\mathfrak p_0).
$$

For $`X\in\mathfrak g_0`$, apply $`q\pi'(k)`$ to
$`S\thinspace d\pi(X)v-d\pi'(X)Sv`$. By covariance its value is computed
at $`\mathrm{Ad}(k)X`$. Each term of the displayed decomposition
has zero contribution. Since translates by $`K_0`$ separate the
sections, the difference vanishes. $`\square`$

**Theorem 82.3.** Let $`E`$ be admissible and $`D_0:F\to E^\vee`$ a
Hermitian duality on the Levi. Suppose $`r\mathfrak p_0\subset \mathfrak l_0`$, the half-trace $`\rho_P`$ is real on $`\mathfrak p_0`$,
and

$$
 \overline{\eta(rY)}=-\nu(rY)\qquad (Y\in\mathfrak p_0).
$$

Then $`I_P(F,\eta)`$ is in Hermitian duality with $`I_P(E,\nu)`$.

**Proof.** The real infinitesimal action on $`E^\vee`$ is the negative
transpose. Consequently the map $`D_0`$ intertwines the two normalized
parabolic actions on $`F`$ at $`\eta`$ and on $`E^\vee`$ at $`-\nu`$.
Indeed the scalar term changes according to

$$
 \overline{\eta(rY)+\rho_P(Y)}=-\nu(rY)+\rho_P(Y).
$$

Lemma 82.2 gives a conjugate-linear equivalence with
$`I_P(E^\vee,-\nu)`$. Compose it with the algebraic contragredient
isomorphism $`I_P(E^\vee,-\nu)\simeq I_P(E,\nu)^\vee`$.
The contragredient evaluation identities give the required invariance.
$`\square`$

The parameter on the same parabolic is therefore $`-\overline\nu`$,
where the bar denotes conjugation with respect to the real Levi.
For the parameter formulation, including the interchange of the
quotient and submodule realizations, see
[Adams, van Leeuwen, Trapa and Vogan, Definition 10.3 and Proposition 10.4](https://arxiv.org/pdf/1212.2192#page=57).

## 83. Real structure and the normalizing character

Suppose $`\mathfrak g=\mathbb C\otimes_{\mathbb R}\mathfrak g_0`$ and
$`\mathfrak l=\mathbb C\otimes_{\mathbb R}\mathfrak l_0`$. Write
$`\sigma_{\mathfrak g}`$ and $`\sigma_{\mathfrak l}`$ for their canonical
conjugations, given by $`z\otimes X\mapsto\overline z\otimes X`$.
On a complexification this conjugation is an involution with fixed
space $`1\otimes\mathfrak g_0`$. Indeed, $`v+\sigma_{\mathfrak g}v`$
lies in the real image by expansion on pure tensors, and division by
two gives the assertion for fixed $`v`$. The bracket commutes with
conjugation by the product formula for the bracket of pure tensors.

**Lemma 83.1.** Let $`\sigma`$ be a conjugate-linear involution of a
finite-dimensional complex vector space and $`T`$ an endomorphism
commuting with $`\sigma`$. Then $`\mathrm{tr}T`$ is real.

**Proof.** If $`(e_j)`$ has dual basis $`(e_j^*)`$, then $`(\sigma e_j)`$
has dual basis $`v\mapsto\overline{e_j^*(\sigma v)}`$. The trace in
the second basis is the complex conjugate of the trace in the first.
$`\square`$

Let $`P`$ and $`\bar P`$ be opposite for a grading $`a\in\mathfrak l_0`$.
In the following proof we identify the Levi and the two parabolic
algebras with their images in $`\mathfrak g`$. Assume the Levi inclusion
is defined over $`\mathbb R`$.

**Proposition 83.2.** The two nilradicals and the two parabolic
algebras are stable under $`\sigma_{\mathfrak g}`$. The projections to
the Levi commute with conjugation. Consequently $`\rho_P`$ is real
on $`\mathfrak p_0`$.

**Proof.** The parabolic splitting gives a spanning sum
$`\mathfrak n+\overline{\mathfrak n}+\mathfrak l`$. The three terms
lie respectively in the sums of the positive, negative and zero
eigenspaces of $`\mathrm{ad}a`$. Distinct eigenspaces are
independent. Thus each of these spectral subspaces equals the
corresponding summand. Since $`\sigma_{\mathfrak g}a=a`$, conjugation
preserves every real eigenspace. It restricts on the Levi to
$`\sigma_{\mathfrak l}`$ by the real inclusion and conjugate linearity.
This proves the assertions about parabolics and projections. Apply
Lemma 83.1 to $`\mathrm{ad}Y|_{\mathfrak n}`$ for
$`Y\in\mathfrak p_0`$ and multiply by $`1/2`$. $`\square`$

**Proposition 83.3.** Suppose the $`Z_j`$ of §82 span the complex compact
algebra and have real images in $`\mathfrak g`$. If $`K_0`$ acts on
$`\mathfrak g_0`$, then the real decomposition required in Lemma 82.2
holds.

**Proof.** For $`X\in\mathfrak g_0`$ and $`k\in K_0`$ the complex
parabolic sum gives $`\mathrm{Ad}(k)X=Y+\sum_j z_jZ_j`$.
Taking the average with the conjugate identity replaces $`Y`$ by
$`(Y+\sigma_{\mathfrak g}Y)/2\in\mathfrak p_0`$ and $`z_j`$ by
$`\mathrm{Re}z_j`$. $`\square`$

## 84. A Weyl symmetry and the invariant form on the quotient

Retain the hypotheses of §§82–83. Let $`b:\mathfrak l\to\mathfrak g`$
denote the Levi inclusion. Assume $`i(H)`$ is the full stabilizer of
$`b(a)`$ in $`K`$.

**Lemma 84.1.** Suppose $`k\in K`$ satisfies
$`\mathrm{Ad}(k)b(a)=-b(a)`$. Then $`k`$ normalizes $`i(H)`$ and
$`b(\mathfrak l)`$ and interchanges the two parabolic algebras and
their nilradicals. Let $`b_k:H\to H`$ and $`f_k:\mathfrak l\to\mathfrak l`$
denote the induced automorphisms. For any inducing module $`F`$ and
linear isomorphism $`\alpha:E\to F`$ such that

$$
 \alpha\tau_E(b_k(h))=\tau_F(h)\alpha,\qquad
 \alpha d_E(f_kX)=d_F(X)\alpha,
$$

there is an isomorphism

$$
 T_k:I_{\bar P}(E,\nu)\longrightarrow I_P(F,\nu\circ f_k)
$$

whose evaluation at $`1`$ is $`\alpha`$ composed with evaluation at $`k`$.

**Proof.** The stabilizers of $`b(a)`$ and $`-b(a)`$ coincide. Their Lie
centralizer in the ambient algebra is the Levi by the spectral
decomposition in Proposition 83.2. Conjugation by $`k`$ interchanges the
positive and negative eigenspaces. This gives the claimed isomorphisms,
compatible with the projections to the Levi. The character
$`\nu\circ f_k`$ is invariant by the compact Levi, and it vanishes on
the compact Levi algebra since the latter is the intersection of the
parabolic with the compact Lie algebra. Conjugacy of the actions on
the nilradicals transports their half-traces. Apply change of
parabolic for normalized induction and identify the pullback by the
inner automorphism with the original module by the action of $`k`$.
This gives the evaluation formula. $`\square`$

**Theorem 84.2.** Let $`E`$ be an irreducible unitarizable Harish-Chandra
module. In Lemma 84.1 take $`F=E`$ and suppose that

$$
 \overline{\nu(f_kX)}=-\nu(X)\qquad(X\in\mathfrak l_0).
$$

Then $`I_{\bar P}(E,\nu)`$ is in Hermitian duality with $`I_P(E,\nu)`$.
If the hypotheses of the long operator theorem of §72 hold, every
nonzero long operator gives the nondegenerate invariant Hermitian
form on the irreducible Langlands quotient as in Theorem 81.3.
For each normalization there the quotient is unitarizable precisely
when the form on the standard module is positive semidefinite.

**Proof.** Apply Lemma 82.1 to $`E`$. Propositions 83.2 and 83.3 verify
the real parabolic hypotheses in Theorem 82.3. Apply that theorem at
$`\eta=\nu\circ f_k`$ and pull the pairing back by $`T_k`$ of Lemma 84.1.
The long operator theorem identifies the kernel with the radical,
proves simplicity of the head, and proves that the long operator
spans the space of morphisms to the opposite module. Theorem 81.3
now applies to the canonical projection onto the head. $`\square`$

**Remark.** The symmetry hypothesis in Theorem 84.2 is a sufficient
condition. The theorem makes no assertion that every standard module
has a Hermitian Langlands quotient. The image and factorization
theorems of §§71–76 hold independently of this symmetry.

## 85. The compact and split projections

We use the notation of §79. The sign of the split coordinates in the
determinant argument is $`A(y)=-e(H_y)`$, where $`e`$ embeds the Levi in
the ambient algebra. Thus $`A(y)`$ agrees with the split embedding of
the opposite refinement $`F`$. Write $`\mathfrak n^-`$ for the radical of
$`F`$ and put

$$
 \mathfrak a_{\mathbb C}=\langle A(y):y\in X^*\rangle_{\mathbb C},
 \qquad U=\mathfrak n^-+\mathfrak a_{\mathbb C}.
$$

Here $`X`$ is the real restricted weight space. Write
$`\kappa`$ for the Killing form of $`\mathfrak g`$.

**Proposition 85.1.** Suppose that the radical of $`F`$ is spanned by
vectors of weights $`c\alpha`$ relative to $`A`$, with $`\alpha`$ positive
and $`c>0`$. Then $`\mathfrak g=U\oplus\mathfrak k`$.

**Proof.** The complex extension formula for the split coordinates of
$`F`$ identifies the two real entries of $`F.H_0`$ with the real split
directions and their multiples by $`\sqrt{-1}`$. The sum assertion
therefore follows from the minimal Iwasawa sum. If the base is empty,
the split space is zero and there are no positive roots. In this case
$`U=0`$. Otherwise use the minimal Levi splitting supplied at any simple
wall. Projection from the minimal parabolic onto its Levi, followed by
projection of the Levi onto its compact summand, vanishes on $`U`$.
The intersection assertion for the minimal parabolic identifies its
intersection with $`\mathfrak k`$ with the embedded compact summand of
the minimal Levi. On this intersection the composite is injective.
This proves the direct sum assertion. $`\square`$

**Theorem 85.2.** Let $`Z_j`$ be a basis of $`\mathfrak k`$, and let
$`\omega_i`$ be the fundamental weights, dual to the simple coroots
$`\alpha_i^\vee`$. Suppose $`\kappa(A(d_i),A(y))=y(\omega_i)`$.
There exist unique linear forms $`r_j`$ such that

$$
 Y+\sum_j r_j(Y)Z_j\in U\qquad(Y\in\mathfrak g).
$$

For every $`Y`$ there exists $`V\in\mathfrak n^-`$ with

$$
 Y=V+\sum_i\kappa(A(d_i),Y)A(\alpha_i^\vee)-\sum_j r_j(Y)Z_j.
$$

**Proof.** Use the negatives of the coordinates of the second
projection in Proposition 85.1. Write
$`Y+\sum_jr_j(Y)Z_j=V+W`$ with $`V\in\mathfrak n^-`$ and
$`W\in\mathfrak a_{\mathbb C}`$. Invariance of $`\kappa`$ makes each
$`A(d_i)`$ orthogonal to the radical. Indeed, if $`[A(x),E]=cE`$ with
$`c\ne0`$, then

$$
 c\kappa(A(d_i),E)=\kappa([A(d_i),A(x)],E)=0.
$$

Choose $`x`$ in the open chamber to apply this to every generating
weight vector. The split directions are also orthogonal to
$`\mathfrak k`$. Consequently $`\kappa(A(d_i),W)=\kappa(A(d_i),Y)`$.
The equality $`y=\sum_i y(\omega_i)\alpha_i^\vee`$ gives the claimed
expansion for $`W=A(y)`$, hence for its complex span. $`\square`$

**Corollary 85.3.** Suppose that $`T_j+Z_j\in U`$ for all $`j`$, where
$`T_j`$ is homogeneous of weight $`-\gamma_j`$ and $`\gamma_j`$ is either
zero or a positive multiple of a positive root. Let $`\sigma`$ be a
conjugate-linear Lie map fixing all $`Z_j`$ and the conjugates
$`\mathrm{Ad}(k^{-1})A(y)`$ for real compact $`k`$. The coefficient
forms satisfy

$$
 r_j(T_i)=\delta_{ij},\qquad
 r_j(\mathrm{Ad}(k^{-1})A(y))\in\mathbb R .
$$

These data determine the restricted Iwasawa coordinates required in
§79, with opposite generating set $`\lbrace T_j:\gamma_j\ne0\rbrace`$.

**Proof.** The first equality follows by uniqueness. By §79 the two
radicals and the split centralizer span $`\mathfrak g`$. Evaluation
on an interior split direction identifies $`\mathfrak n^-`$ with the
positive spectral subspace for that direction. Conjugation preserves
this subspace since conjugate eigenvalues have equal real parts.
It preserves the split span as well. Conjugate the defining relation
for the signed projection and use uniqueness once more. The remaining
coordinates are supplied by the construction of §79. $`\square`$

The principal assertions are
[the direct sum](LanglandsLean/RepresentationTheory/HarishChandra/CartanDecomposition/MinimalComplement.lean),
[the expansion](LanglandsLean/RepresentationTheory/HarishChandra/BruhatDecomposition/MinimalExpansion.lean)
and [the construction from homogeneous lifts](LanglandsLean/RepresentationTheory/HarishChandra/CartanDecomposition/RestrictedIwasawaBasis.lean).

## 86. Construction of the compact basis

**Lemma 86.1.** Let $`Z=(Z_j)`$ be the compact directions of §80.
Let $`Y=(Y_i)`$ be a finite family in their real span such that all
$`Z_j`$ belong to the complex span of the $`Y_i`$. Then $`Y`$ is a family
of compact directions for the same compact real form. The split
embedding, compact inclusion and normalized Haar measure are unchanged.

**Proof.** If two curves through the identity have velocities $`D,E`$
on all regular functions, their product has velocity $`D+E`$. Indeed,
the comultiplication expresses the value $`f(xy)`$ as a finite sum
$`\sum_i a_i(x)b_i(y)`$. The product rule and the identities obtained
by setting either argument equal to $`1`$ give the assertion.
Reparametrizing by a real scalar gives the corresponding multiple
of a velocity. Translate the resulting curves to the required
points using left invariance of the derivations.

For the short paths, write $`Z_j=\sum_i c_{ji}Y_i`$. In the original
path equation replace the coefficients $`w_j(t)`$ by
$`v_i(t)=\sum_jw_j(t)c_{ji}`$. The derivative is unchanged, and

$$
 \sum_i|v_i(t)|\le B\sum_j|w_j(t)|,\qquad
 B=1+\sum_{j,i}|c_{ji}|.
$$

Use the original short paths with bound $`\delta/B`$ for a prescribed
bound $`\delta>0`$. All the remaining assertions follow by retaining
the original compact group and its inclusion. $`\square`$

**Theorem 86.2.** Keep the two minimal refinements of §85. Let
$`\mathfrak n_+`$ and $`\mathfrak n_-`$ denote their two radicals, with
signs taken relative to $`A`$. Let each radical be spanned by vectors
of the indicated restricted weights, and suppose

$$
 \mathfrak g=\mathfrak n_++\mathfrak n_-+
 \mathfrak z_{\mathfrak g}(\mathrm{im}\thinspace A).
$$

Suppose a conjugate-linear Lie involution $`\sigma`$ fixes the given
compact generators and the real compact conjugates of $`A(y)`$.
Then a compact basis as in Corollary 85.3 exists. Its homogeneous
lifts can be chosen real, and those of nonzero weight span precisely
$`\mathfrak n_-`$.

**Proof.** By Proposition 85.1 the projection along
$`U=\mathfrak n_++\mathfrak a_{\mathbb C}`$ identifies
$`\mathfrak g/U`$ with $`\mathfrak k`$. The space $`U`$ is stable under
$`\sigma`$ by the positive spectral description. The images of the
zero and negative simultaneous weight spaces span the quotient.
Each such weight space is stable under $`\sigma`$. A vector $`v`$ therein
is in the complex span of the two fixed vectors
$`v+\sigma v`$ and $`i(v-\sigma v)`$ of the same weight.

For each fixed lift $`T`$, write $`T=u+\sum_j c_j Z_j`$ with $`u\in U`$.
Average this equation with its conjugate. Then
$`Y=-\sum_j\mathrm{Re}(c_j)Z_j`$ is in the real span of the compact
directions and $`T+Y\in U`$. These $`Y`$ span the compact algebra over
$`\mathbb C`$ since their images span the quotient. Choose a basis
from this family, retaining the corresponding lifts. Lemma 86.1
permits the change to that basis.

Apply Corollary 85.3. Let $`\mathfrak n'_-`$ be the span of the lifts
of nonzero weight. The coordinates just constructed show that
$`\mathfrak n_+,\mathfrak n'_-`$ and the split centralizer span
$`\mathfrak g`$. Evaluate at one interior direction. By independence
of distinct eigenspaces both $`\mathfrak n_-`$ and $`\mathfrak n'_-`$
are the full negative spectral space, proving equality. $`\square`$

See [the real complement lemma](LanglandsLean/RepresentationTheory/HarishChandra/RealForms/RealComplementBasis.lean),
[change of compact directions](LanglandsLean/RepresentationTheory/HarishChandra/CompactGroups/ChangeCompactDirections.lean)
and [the two root families](LanglandsLean/RepresentationTheory/HarishChandra/CartanDecomposition/RestrictedIwasawaRoots.lean).

## 87. The spanning assertion for the two minimal radicals

In this section $`\mathfrak p`$ denotes the noncompact subspace of the
Cartan decomposition. Write $`\mathfrak p_0=\mathfrak p\cap [\mathfrak g,\mathfrak g]`$. Assume $`\mathfrak g`$ is reductive.

**Lemma 87.1.** Under the hypotheses of §86 on the minimal refinements
and the restricted weights, one has
$`\mathfrak g=\mathfrak k\oplus\mathfrak p_0`$. The linear involution
$`\theta`$ acting by $`1`$ and $`-1`$ on these summands, respectively,
anticommutes with each $`\mathrm{ad}A(x)`$. The spanning assertion
of Theorem 86.2 is unnecessary for this lemma.

**Proof.** For $`X\in\mathfrak p`$ and a linear form $`f`$ vanishing on
$`\mathfrak p`$, the regular function $`k\mapsto f(\mathrm{Ad}(k)X)`$
vanishes on the compact real form. By density it vanishes on $`K`$.
Differentiation proves $`[\mathfrak k,\mathfrak p]\subset\mathfrak p_0`$.
Any vector in $`\mathfrak k\cap\mathfrak p_0`$ is orthogonal to
$`\mathfrak k+\mathfrak p=\mathfrak g`$ for the Killing form, and hence
vanishes by nondegeneracy on the derived ideal.

The split directions lie in the image of the semisimple algebra
of the refinement and belong to $`\mathfrak p_0`$. For any nonzero
weight generator $`X`$, choose $`x`$ with $`[A(x),X]=cX`$, $`c\ne0`$.
Write $`X=Z+Y`$ with $`Z\in\mathfrak k`$, $`Y\in\mathfrak p`$. Then
$`[A(x),Z]\in\mathfrak p_0`$ and $`[A(x),Y]\in\mathfrak k`$.
It follows that $`X\in\mathfrak k+\mathfrak p_0`$. The minimal
Iwasawa sum proves that these two summands exhaust $`\mathfrak g`$.
The bracket inclusions show that $`\mathrm{ad}A(x)`$ interchanges
them, proving the anticommutation relation. $`\square`$

**Theorem 87.2.** In Theorem 86.2 the spanning assertion follows from
the two minimal Iwasawa sums and the signs of the restricted weights.

**Proof.** Fix an interior direction $`x`$ and put $`D=\mathrm{ad}A(x)`$.
Let $`E_-`$ be the sum of its eigenspaces with eigenvalues of negative
real part. The inclusion $`\mathfrak n_-\subseteq E_-`$ follows from
the signs. For $`v\in E_-`$ write $`v=w+a+k`$, where
$`w\in\mathfrak n_-`$, $`a\in\mathfrak a_{\mathbb C}`$ and $`k\in\mathfrak k`$.
Now $`u=v-w`$ is in $`E_-`$. Its transform $`\theta u`$ is in the positive
spectral subspace and $`u-\theta u=2a\in\ker D`$. Independence of
eigenspaces gives $`u=0`$. Thus $`E_-=\mathfrak n_-`$, so
$`\theta\mathfrak n_+\subseteq\mathfrak n_-`$.

Put $`W=\mathfrak n_++\mathfrak n_-+ \mathfrak z_{\mathfrak g}(\mathrm{im}\thinspace A)`$. The other minimal
Iwasawa sum now gives $`(1-\theta)\mathfrak g\subseteq W`$. In particular
$`[A(y),\mathfrak k]\subseteq W`$ for every $`y`$, since these brackets
have sign $`-1`$ under $`\theta`$. Stability of $`\mathfrak n_+`$ under
$`\mathrm{ad}A(y)`$ and commutativity of the split Cartan then
give $`[A(y),\mathfrak g]\subseteq W`$. Each member of the simultaneous
weight family spanning $`\mathfrak g`$ either centralizes the split
Cartan or is a multiple of such a bracket. Thus $`W=\mathfrak g`$.
$`\square`$

The [one-sided spectral lemma](LanglandsLean/RepresentationTheory/HarishChandra/CartanDecomposition/OneSidedSpectrum.lean)
and [the restricted decomposition](LanglandsLean/RepresentationTheory/HarishChandra/Parabolics/SplitRadicalSum.lean)
give [the construction from the two sums](LanglandsLean/RepresentationTheory/HarishChandra/Parabolics/MinimalRadicalsSpan.lean).

## 88. Recognition of the restricted weights by a single grading

Write $`H(y)`$ for the split element determined by a real direction $`y`$.
Here $`R`$ denotes the reduced root system specifying the restricted
walls. The weights of the nilradical need not form a reduced system.

**Proposition.** Let $`C`$ be a Cartan chamber as in §72. Let
$`\mathfrak u`$ be its minimal nilradical. Suppose that there is a real
direction $`\delta`$ in the open positive chamber such that every
nonzero eigenvector of $`\mathrm{ad}\thinspace H(\delta)`$ belonging to
$`\mathfrak u`$ has eigenvalue with strictly positive real part.
Then $`\mathfrak u`$ is spanned by simultaneous weight vectors whose
weights are of the form $`y\mapsto c\thinspace y(\alpha)`$ with $`c>0`$ and
$`\alpha\in R^+`$.

**Proof.** For an interior direction $`x`$, a complex root vanishing on
$`H(x)`$ vanishes on every split direction. Indeed its restriction, up
to sign, is a sum of nonnegative multiples of simple restricted roots.
The absolute root decomposition gives

$$
\mathfrak z_{\mathfrak g}(H(x))
=\bigcap_y\mathfrak z_{\mathfrak g}(H(y)).
$$

The same equality holds whenever $`x`$ avoids the restricted root
hyperplanes. To see this, translate $`x`$ to an interior point using
the simple wall representatives. The centralizer of the semisimple
ideal commutes with every $`H(y)`$, so the argument applies also to
the complementary summand in the chamber hypotheses.

Consider a nonzero simultaneous weight vector in $`\mathfrak u`$.
Its weight $`\lambda`$ is real on real split directions, by the
absolute root decomposition. Since $`\lambda(\delta)>0`$, the
centralizer equality implies

$$
\ker\lambda\subseteq\bigcup_{\alpha\in R}
\lbrace x\mid x(\alpha)=0\rbrace.
$$

A real vector space cannot be covered by finitely many proper
linear subspaces. Thus $`\ker\lambda`$ is contained in a restricted
root hyperplane. The two hyperplanes have codimension one, so
they coincide. Choose the positive root on this line. Evaluation
at $`\delta`$ gives the positive factor
$`c=\lambda(\delta)/\delta(\alpha)`$. The weight decomposition of the
minimal refinement completes the proof. $`\square`$

**Corollary.** Take opposite Cartan chambers and impose the
hypothesis of the proposition separately on their minimal nilradicals.
With the split Cartan, fundamental weights and real structure of §86,
one obtains the restricted Iwasawa decomposition with both prescribed
nilradical spans after a real change of compact directions.

**Proof.** Apply the proposition in the two chambers, followed by
§87 and the construction of §86. $`\square`$

See [the centralizer identity](LanglandsLean/RepresentationTheory/HarishChandra/WeylGroups/RegularCentralizer.lean),
[the root lines](LanglandsLean/RepresentationTheory/HarishChandra/RootSystems/RestrictedRay.lean),
[the graded nilradical](LanglandsLean/RepresentationTheory/HarishChandra/Parabolics/GradedMinimalRadical.lean)
and [the corollary](LanglandsLean/RepresentationTheory/HarishChandra/CartanDecomposition/RestrictedIwasawaGradings.lean).

## 89. The restricted normalizer from inner conjugacy

Use the convention $`x\cdot w=x\circ w`$ for the right action of the
restricted Weyl group on split directions. We first consider a
complex semisimple Lie algebra $`\mathfrak s`$ with Cartan subalgebra
$`\mathfrak t`$. Its inner group here is generated by the
$`\exp(\mathrm{ad}X)`$ with $`\mathrm{ad}X`$ nilpotent.

**Lemma.** Let $`H,H'\in\mathfrak t`$ be inner-conjugate. Suppose all
roots are real on $`H,H'`$ and the simple roots of a fixed base are
nonnegative on both. Then $`H=H'`$.

**Proof.** For a finite-dimensional representation $`\pi`$ of
$`\mathfrak s`$ and an integer $`m\geq0`$,

$$
\mathrm{tr}(\pi(H)^m)=\mathrm{tr}(\pi(H')^m).
$$

Indeed the corresponding linear trace functional on
$`U(\mathfrak s)`$ annihilates commutators. The exponential of
$`\mathrm{ad}X`$ on each element of $`U(\mathfrak s)`$ is a
finite sum when $`\mathrm{ad}X`$ is nilpotent on $`\mathfrak s`$.
All terms of positive degree are commutators. Apply this to $`H^m`$
and use generation of the inner group.

Take a weight basis. The two lists of weight values have the same
power sums. For each $`z`$ in their union, sum the polynomial
$`\prod_{u\ne z}(t-u)`$, where $`u`$ runs over the distinct remaining
values, over both lists. This gives equality of the multiplicities
of $`z`$.

For each fundamental weight $`\omega`$, take the nonzero
finite-dimensional highest-weight quotient of the Verma module of
highest weight $`\omega`$. The positive system may be specified by
the Cartan element representing root height. On each of $`H,H'`$ the
largest real part of a weight value is the real part of the highest
weight value. Hence
$`\mathrm{Re}\omega(H)=\mathrm{Re}\omega(H')`$.
These are the real parts of the coordinates in the simple coroot
basis. Roots take integral values on coroots, so their real parts
agree on $`H,H'`$. The roots are real on both elements and the simple
roots span $`\mathfrak t^*`$. Thus $`H=H'`$. $`\square`$

**Proposition.** Let $`A(x)=-H_C(x)`$ be the negative split embedding
of a Cartan chamber and $`\mathfrak a_{\mathbb C}`$ its complex span.
Suppose $`\mathrm{Ad}(k)`$ preserves this span and a fixed
conjugation fixes both $`A(x)`$ and $`\mathrm{Ad}(k^{-1})A(x)`$
for every real $`x`$. Then a single restricted Weyl element $`w`$
satisfies

$$
\mathrm{Ad}(k^{-1})A(x)=A(x\circ w)\quad\text{for every }x.
$$

**Proof.** The restriction of $`\mathrm{Ad}(k)`$ is an
automorphism of the span by finite dimensionality. Taking real
parts of the coefficients in a complex linear combination of
vectors $`A(y)`$ shows that each $`\mathrm{Ad}(k^{-1})A(x)`$
equals $`A(y)`$ for a real direction $`y`$.

Translate $`x,y`$ into the closed positive chamber separately.
The compact representatives of the simple reflections preserve
conjugacy of the corresponding elements. In the compatible absolute
base the two translated elements $`H_C`$ are dominant, since each
simple root restricts to zero or a nonnegative multiple of a positive
restricted root. Compact conjugation on the semisimple ideal is inner
by the chamber hypothesis. The lemma, applied in that ideal, shows
that the translated elements coincide. The restricted simple roots
occur among the restrictions and separate directions. Undoing the
translations yields $`y=x\circ w`$ for some $`w`$. The equalizer of
$`\mathrm{Ad}(k^{-1})A`$ and $`x\mapsto A(x\circ w)`$ is a real
linear subspace. These finitely many equalizers cover the entire
space, so one is the entire space. $`\square`$

See [trace invariance](LanglandsLean/RepresentationTheory/HarishChandra/InfinitesimalCharacters/InnerTracePowers.lean),
[the highest-weight bound](LanglandsLean/RepresentationTheory/HarishChandra/WeylGroups/InnerDominantBound.lean),
[uniqueness in the closed chamber](LanglandsLean/RepresentationTheory/HarishChandra/WeylGroups/InnerDominantCartan.lean)
and [the normalizer](LanglandsLean/RepresentationTheory/HarishChandra/WeylGroups/SplitNormalizer.lean).

## 90. Construction from the involution and real form

Fix the two Cartan refinements $`C,F`$ of opposite parabolics. Assume
$`H_F(x)=-H_C(x)`$ on real directions and the grading hypothesis of
§88 for each refinement. Assume $`\mathfrak g`$ is reductive. Let
$`\theta`$ be a complex linear involutive Lie automorphism fixing
$`\mathfrak k`$ pointwise and reversing $`H_C(x)`$. Fix the compact real
form and a spanning family of real compact directions as in §86.
Suppose that a conjugate-linear involutive Lie automorphism $`\sigma`$
fixes these directions and the translates of $`H_C(x)`$ by the compact
real form. Here $`\mathfrak k`$ denotes the embedded complexified compact
Lie algebra.

**Theorem.** These data give the split Cartan and restricted Iwasawa
coordinates used in §§70–74. Their split embedding is $`A=-H_C=H_F`$,
their compact real subgroup has the prescribed image and their two
minimal nilradicals have the prescribed spans. In particular one need
not prescribe the restricted normalizer action, a simultaneous weight
basis, compact projections or determinant multiplicities.

**Proof.** Write $`\mathfrak a_{\mathbb C}`$ for the complex span of
$`A`$ and $`\mathfrak p_\theta=\ker(\theta+1)`$. Fix an interior $`x`$.
Let $`D=\mathrm{ad}H_C(x)`$. In the decomposition

$$
v=w+h+k,\qquad
w\in\mathfrak u_C,\quad h\in\mathfrak a_{\mathbb C},\quad
k\in\mathfrak k,
$$

$`w`$ belongs to the positive spectral subspace by §88. Since
$`\theta D=-D\theta`$, its image $`\theta w`$ belongs to the negative
spectral subspace. If $`D(v-\theta v)=0`$, then
$`w=\theta w+(v-\theta v)-2h`$ belongs to the sum of the nonpositive
eigenspaces and hence vanishes. In particular $`\theta v=v`$ implies
$`v=k`$, and $`\theta v=-v`$, $`Dv=0`$ imply $`v=h`$. Conversely the two
inclusions follow from the fixed compact algebra and commutativity
of the split elements. Thus

$$
\ker(\theta-1)=\mathfrak k,\qquad
\mathfrak z_{\mathfrak g}(A(x))\cap\mathfrak p_\theta
=\mathfrak a_{\mathbb C}.
$$

The operators $`(1\pm\theta)/2`$ give the Cartan decomposition and
$`[\mathfrak p_\theta,\mathfrak p_\theta]\subseteq\mathfrak k`$.
Both $`w`$ and $`h`$ in the minimal sum belong to the image of the
semisimple ideal of the refinement. Consequently
$`v-\theta v\in[\mathfrak g,\mathfrak g]`$ for every $`v`$, and
$`\mathfrak p_\theta`$ lies in the derived ideal. The two eigenspaces
of $`\theta`$ are Killing orthogonal. A compact translate of an element
of $`\mathfrak p_\theta`$ still lies in the derived ideal and remains
orthogonal to $`\mathfrak k`$. Its compact component therefore belongs
to the derived ideal and pairs trivially with all of $`\mathfrak g`$.
Nondegeneracy on the derived ideal makes this component zero. This
proves stability under the full compact group.

Take a simultaneous weight basis from the absolute root spaces and
the centralizer of the semisimple ideal. The basis dual to the simple
coroots gives the weights $`\omega_i`$ and the split metric gives their
Killing duals $`d_i`$. Thus

$$
\langle\omega_i,\alpha_j^\vee\rangle=\delta_{ij},\qquad
B(A(d_i),A(y))=y(\omega_i).
$$

The trace of a complex linear operator commuting with $`\sigma`$ is
real. Applied to products of the appropriate two adjoint operators
this gives reality of the required Killing pairings. The normalizer
identities now follow from §89. Applying §88 yields the asserted
restricted Iwasawa coordinates. $`\square`$

The [split Cartan theorem](LanglandsLean/RepresentationTheory/HarishChandra/CartanDecomposition/SplitCartanOfInvolution.lean)
and the [restricted Iwasawa theorem](LanglandsLean/RepresentationTheory/HarishChandra/CartanDecomposition/RestrictedIwasawaOfInvolution.lean)
apply to the existing Cartan refinements. The existence of those
refinements for a particular group remains a distinct assertion.

**Corollary 90.1 (The long operator).** Suppose the two Cartan
refinements in this section refine opposite parabolics $`P,\bar P`$
with common Levi $`M`$. Suppose the grading element $`a`$ has compact
stabilizer $`K_M`$. Let $`\nu`$ be a $`K_M`$-invariant Lie character
vanishing on $`\mathfrak k_M`$ whose real part on the split directions
is the Killing dual of $`a`$. Let $`E`$ be any irreducible unitarizable
Harish-Chandra module of the Levi satisfying the tempered exponent
inequality of §70, for the indicated real form. Use the real split
directions and real generators of the minimal Levi nilradical.
Write $`I=I_P(E,\nu)`$ and $`O=I_{\bar P}(E,\nu)`$ for normalized
algebraic induction.

Then $`\dim\mathrm{Hom}_{(\mathfrak g,K)}(I,O)=1`$ and for
every nonzero $`T`$ in this line

$$
\ker T=\mathrm{rad}I,\qquad
\mathrm{im}T=\mathrm{soc}O,\qquad
I/\mathrm{rad}I\xrightarrow[\thickspace\sim\thickspace]{\thinspace\overline T\thinspace}
\mathrm{soc}O.
$$

The kernel is the greatest proper submodule, and the image is
irreducible. For each irreducible quotient $`q:I\twoheadrightarrow V`$
there is a unique isomorphism $`j:V\to\mathrm{im}T`$ such that
$`j q=T`$ with codomain restricted to the image.

**Proof.** By §90 the restricted coordinates exist. By §73 there
is a unique half sum satisfying the defining trace formula.
Apply the assumed tempered inequality with this half sum and use
§72. The last assertion follows from $`\ker q=\ker T`$ and
surjectivity of $`q`$. $`\square`$

The [long-operator theorem](LanglandsLean/RepresentationTheory/HarishChandra/IntertwiningOperators/LongFromInvolution.lean)
uses the two end parabolics and their minimal refinements alone.

## 91. Prescribing the long operator

**Lemma 91.1.** Let $`D`$ be a standard rational system in the sense
of §77. Write $`s,t`$ for the initial and final chambers. Suppose
that nonzero regular values $`B_i:I_s\to I_i`$ are given for all
$`i`$, with $`B_s=1`$. Then there is a standard rational system $`F`$
such that $`F_{si}=B_i`$. Its values on increasing intervals are
uniquely determined by this property. More precisely, for $`i\leq j`$
and every regular value $`U:I_i\to I_j`$,

$$
U B_i=B_j\quad\Longleftrightarrow\quad U=F_{ij}.
$$

**Proof.** Write $`B_i=c_iD_{si}`$ by the regular line theorem.
All $`c_i`$ are nonzero and $`c_s=1`$. Put
$`F_{ij}=(c_j/c_i)D_{ij}`$. The rescaling theorem gives a standard
system. Its product law implies $`F_{ij}B_i=B_j`$. Since $`U`$ is a
scalar multiple of $`F_{ij}`$ and $`B_j\ne0`$, the asserted equivalence
follows. $`\square`$

**Theorem 91.2.** In the situation of Corollary 90.1, suppose the
relative chambers, compatible opposite pairs, compact inclusions,
wall Levis, and the positive parameter $`\xi`$ are as in the tempered
system theorem of §71. Every normalized induction $`I_i`$ in this
chamber family is a Harish-Chandra module. Fix any nonzero
$`T:I_s\to I_t`$. If $`s=t`$, require $`T=1`$. There is a single rational
system with nonzero increasing values $`B_{ij}:I_i\to I_j`$ at the
specified parameter such that

$$
B_{st}=T,\quad B_{ii}=1,\quad B_{ik}=B_{jk}B_{ij}
\quad (i\leq j\leq k).
$$

Every adjacent value in the common compact realization is induced
from a nonzero regular operator in the corresponding wall Levi.
For every admissible length-additive factorization with partial
products $`u_0=1`$, $`u_{i+1}=v_i u_i`$, and associated chambers $`L_i`$,

$$
B_{L_0 L_n}=B_{L_{n-1} L_n}\cdots B_{L_0 L_1}.
$$

**Proof.** Apply §§90 and 73 and the tempered system theorem.
The equivalences to normalized induction preserve compact
evaluation. By Corollary 90.1 the transported long value spans
the full intertwining line. Prescribe its scalar to be the given
$`T`$, retaining the identity on an empty interval, and apply
Lemma 91.1. Nonzero scalar rescaling preserves regularity, so the
one-wall theorem applies to each adjacent value. By §74 the
chambers occurring in the formula form an increasing sequence.
Repeated application of the product identity finishes the proof.
$`\square`$

See the [source normalization](LanglandsLean/RepresentationTheory/HarishChandra/IntertwiningOperators/PrescribeSource.lean)
and the [simultaneous factorization](LanglandsLean/RepresentationTheory/HarishChandra/WeylGroups/WeylFromInvolution.lean).
The prescribed long value by itself need not determine the
individual factors.

## 92. Normalization and a split central summand

**Theorem 92.1.** Adjoin a split central summand by compatible
central splittings as in §75, with real section on the Levi.
Assume the hypotheses of Theorem 91.2 on the complementary
directions. Allow an arbitrary irreducible unitarizable Levi
module of the enlarged pair satisfying the given tempered exponent
inequality there, and any extension of the inducing character to
the new split centre. All the product identities of Theorem 91.2
hold with a prescribed nonzero long operator, subject to the same
empty-product convention. The increasing values on the common
compact space are the very same linear maps as for a coherent
system on the original pair.

**Proof.** The added centre acts on the inducing module by a scalar
character. Restriction along the real section preserves irreducibility,
unitarizability, and the given exponent inequality. Apply the
tempered system theorem to the restriction. Central extension
leaves the operators on the compact space unchanged. After
prescribing the long operator on the enlarged pair, the new
increasing values differ from the previous ones by ratios $`c_j/c_i`$
by §77. Apply the same ratios to the system on the original pair.
The resulting adjacent maps still have the one-wall description.
Transport to the enlarged algebraic inductions and apply §74.
$`\square`$

See the [comparison of normalizations](LanglandsLean/RepresentationTheory/HarishChandra/Normalization/MatchNormalization.lean)
and the [theorem with a split centre](LanglandsLean/RepresentationTheory/HarishChandra/WeylGroups/CentralWeylFromInvolution.lean).

## 93. A parabolic and its projection from a grading

**Definition 93.1.** For $`A`$ in a complex Lie algebra $`\mathfrak g`$
write $`\mathfrak g_c(A)=\ker(\mathrm{ad}A-c)`$ and put

$$
\mathfrak n(A)=\sum_{c\in\mathbb R_{>0}}\mathfrak g_c(A).
$$

Let $`e:(\mathfrak m,C)\hookrightarrow(\mathfrak g,K)`$ be a
closed embedding of pairs. A splitting with inclusion $`j`$ and
projection $`r`$ is *graded by* $`a\in\mathfrak m`$ if

$$
\lbrace(jZ,rZ):Z\in\mathfrak p\rbrace
=\lbrace(X,Y):X-e(Y)\in\mathfrak n(e(a))\rbrace.
$$

**Proposition 93.2.** Suppose $`a`$ is central and fixed by $`C`$.
Write $`A=e(a)`$. Suppose $`\mathrm{ad}A`$ is diagonalizable
with real eigenvalues, its kernel is $`e(\mathfrak m)`$, and
$`e(\mathfrak m)\cap\mathfrak k=e(\mathrm{Lie}C)`$. Suppose
$`\theta`$ is a complex Lie algebra involution with fixed algebra
$`\mathfrak k`$ and $`\theta A=-A`$. There are opposite splittings
graded by $`a`$ and $`-a`$. All opposite splittings of these degrees
have the indicated graphs.

**Proof.** By the Jacobi identity,
$`[\mathfrak g_c(A),\mathfrak g_d(A)]\subseteq\mathfrak g_{c+d}(A)`$.
Thus $`\mathfrak p=e(\mathfrak m)\oplus\mathfrak n(A)`$
is a Lie subalgebra and projection along the second summand
is a Lie homomorphism. The $`C`$-action commutes with the grading.
For each $`X\in\mathfrak g_c(A)`$ with $`c<0`$ write

$$
X=-\theta X+(X+\theta X).
$$

The first term has positive weight and the second is fixed.
Hence $`\mathfrak g=\mathfrak p+\mathfrak k`$. If a vector in
$`\mathfrak p`$ is fixed by $`\theta`$, it belongs also to the
nonpositive summand and therefore to the Levi. This gives exactly
the required compact intersection.

Replacing $`a`$ by $`-a`$ gives the other splitting. The two graphs
place the nonnegative and nonpositive eigenspaces in the two
parabolics and identify their kernels with the sums of the
strictly positive and strictly negative eigenspaces. This proves
opposition. Conversely the spectral theorem for opposite
parabolics identifies their embedded projection kernels with
these two sums. Subtracting the Levi component proves the graph
equalities. $`\square`$

**Lemma 93.3.** Let $`e_0=j\circ n`$ be a composition of closed
embeddings through a larger Levi $`\mathfrak l`$. Suppose $`U,A,B`$
are splittings over $`e_0,j,n`$ graded by $`a,c,d`$, respectively.
If

$$
\mathfrak n_{\mathfrak g}(e_0(a))
=\mathfrak n_{\mathfrak g}(j(c))+
j\big(\mathfrak n_{\mathfrak l}(n(d))\big),
$$

then $`U`$ is the inverse image of $`B`$ under the projection of $`A`$,
and its Levi projection is the composite projection.

**Proof.** The sum identity says that $`X-e_0(Y)`$ belongs to
the left hand side precisely when there is a $`Z\in\mathfrak l`$
with $`X-j(Z)`$ in the outer positive summand and $`Z-n(Y)`$ in
the inner positive summand. Hence the graph for $`U`$ is the
composition of the graphs for $`A`$ and $`B`$. The intermediate
lifts are unique by injectivity of the inclusions. They preserve
brackets because their compositions with those inclusions do.
This proves the claimed inverse-image identity. $`\square`$

See the [existence theorem](LanglandsLean/RepresentationTheory/HarishChandra/Parabolics/ExistGradedOpposite.lean),
[comparison for given opposite pairs](LanglandsLean/RepresentationTheory/HarishChandra/Parabolics/GradedGraph.lean),
and [composition theorem](LanglandsLean/RepresentationTheory/HarishChandra/Parabolics/PositiveInverse.lean).

## 94. Passage to a face

**Definition 94.1.** For a real vector space $`V`$, a family of
real forms $`(\gamma_i)_{i\in I}`$ and a real linear map
$`D:V\to\mathfrak g`$, say the relative weights of $`D`$ lie on
the given lines if the simultaneous vectors

$$
[D(v),X]=\lambda(v)X\qquad(v\in V)
$$

for $`\lambda=0`$ or $`\lambda=c\gamma_i`$, $`c\in\mathbb R^\times`$,
span $`\mathfrak g`$ over $`\mathbb C`$. A point $`v`$ is regular if
$`\gamma_i(v)\ne0`$ for all $`i`$.

**Proposition 94.2.** Under this weight hypothesis, vanishing
indices determine the centralizer and strict signs determine
the positive summand. In particular, in the setting of
Proposition 93.2 with $`D=e\circ J`$, where $`J`$ takes values in
the $`C`$-fixed centre and $`\theta D=-D`$, one opposite pair at
a regular point gives opposite splittings at every regular point.

**Proof.** Each eigenspace of $`\mathrm{ad}D(v)`$ is spanned
by the simultaneous vectors having that eigenvalue at $`v`$.
Indeed, after separating these vectors the remaining ones span
a subspace with zero intersection with the given eigenspace.
This proves the assertions about signs. The given opposite pair
supplies the centralizer at one regular point and the compact
intersection. Apply Proposition 93.2 at every regular point.
$`\square`$

**Proposition 94.3.** Let $`\gamma_r(z)=0`$ and suppose
$`\gamma_i(x)\gamma_i(z)>0`$ for every $`i\ne r`$.
Suppose $`D=j\circ J'`$ where $`j:\mathfrak l\hookrightarrow \mathfrak g`$ identifies $`\mathfrak l`$ with the centralizer of
$`D(z)`$. If $`\gamma_r(x)\gamma_r(u)>0`$, then

$$
\mathfrak n_{\mathfrak g}(D(x))=
\mathfrak n_{\mathfrak g}(D(z))+
j\big(\mathfrak n_{\mathfrak l}(J'(u))\big).
$$

**Proof.** The zero eigenspace at $`z`$ leaves only the weight
line of $`\gamma_r`$ in $`\mathfrak l`$. Its weights at $`x`$ and
$`u`$ have the same signs. All the other weights have the same
signs at $`x`$ and $`z`$. Separating the simultaneous generators
as in Proposition 94.2 proves the assertion. $`\square`$

If $`x,y`$ give adjacent negative sets with the single added
index $`r`$, the point $`z=-\gamma_r(y)x+\gamma_r(x)y`$ works
for both chambers, with opposite transverse directions.
See the [open face](LanglandsLean/RepresentationTheory/HarishChandra/IntertwiningOperators/AdjacentFace.lean)
and [positive summands](LanglandsLean/RepresentationTheory/HarishChandra/Parabolics/PositiveFace.lean).

## 95. The weights on the actual inducing directions

**Theorem 95.1.** Under the compatible Cartan and restricted
Iwasawa refinements of §90, the map $`D(\mu)=e(J(\mu))`$ given by
the Killing dual $`J`$ of the inducing parameter has relative
weights on the lines of the normalized relative forms of §74.

**Proof.** Let $`B:X\to X^*`$ be the inverse Killing identification
in the real split coordinates. For every restricted root $`\alpha`$
the corresponding reflection has a representative and is therefore
a Killing isometry. The squared Killing length $`d_\alpha`$ of
$`\alpha^\vee`$ is positive. Indeed some simple restricted root
is nonzero on this coroot, and each simple restricted root occurs
as the restriction of an absolute root. The real sum of squares
formula applies. The reflection identity now gives

$$
2\langle\mu,\alpha^\vee\rangle=d_\alpha(B\mu)(\alpha).
$$

The two minimal radicals together with the split centralizer
span by §87. For the centralizer the weight is zero. The other
generators have weights $`c\alpha`$ with $`c\in\mathbb R^\times`$
and $`\alpha`$ positive. If $`\langle\xi,\alpha^\vee\rangle=0`$,
the same pairing vanishes for every relative parameter $`\mu`$.
Otherwise

$$
c(B\mu)(\alpha)=
\frac{2c\langle\xi,\alpha^\vee\rangle}{d_\alpha}
\frac{\langle\mu,\alpha^\vee\rangle}{\langle\xi,\alpha^\vee\rangle}.
$$

The final quotient is the normalized relative form. This proves
the theorem. $`\square`$

See [the coroot identity](LanglandsLean/RepresentationTheory/HarishChandra/RootSystems/AllCorootMetric.lean)
and [the relative weight theorem](LanglandsLean/RepresentationTheory/HarishChandra/Induction/InducingWeights.lean).

## 96. Centralizers of unoriented walls

Keep the two compatible refinements of §95. Write
$`V=\mathfrak a_M^*`$ for the real parameter space of the Levi,
$`J:V\to\mathfrak m`$ for the inducing direction and
$`D=e\circ J`$. Let $`o\in V`$ be the real part of the parameter.
Write $`\gamma_r`$ for the distinct relative linear forms
normalized by $`\gamma_r(o)=1`$.

**Definition 96.1.** A reductive pair at the wall $`r`$ consists of
a reductive pair $`(\mathfrak l,H)`$ and closed embeddings

$$
(\mathfrak m,C)\xrightarrow{n}(\mathfrak l,H)
\xrightarrow{j}(\mathfrak g,K),\qquad jn=e,
$$

where the two Lie algebras $`\mathfrak l`$ and $`\mathrm{Lie}H`$
are reductive,

$$
j(\mathfrak l)=\mathfrak z_{\mathfrak g}(D(\ker\gamma_r)),
\qquad
j(\mathrm{Lie}H)=j(\mathfrak l)\cap\mathfrak k,
$$

and $`H`$ fixes $`nJ(\ker\gamma_r)`$ pointwise. Here and below
the Lie algebra and group maps of an embedding are denoted by
the same letter. These conditions are independent of the choice
of side of the wall.

**Lemma 96.2.** Every normalized wall form $`\gamma_r`$ occurs up
to a nonzero real multiple as a weight of $`D`$ on $`\mathfrak g`$.
The centre of $`\mathfrak m`$ on which the Cartan involution acts
by $`-1`$ is the complex span of $`J(V)`$.

**Proof.** Choose a positive restricted root representing $`r`$.
Such a root is a Weyl translate of a simple restricted root.
The multiplicity result of §79 applied to the singleton
$`\lbrace1\rbrace`$ gives a nonzero vector of this weight. Restrict it
to $`D(V)`$ and use the formula of §95. For the second assertion,
a central element of $`\mathfrak m`$ commutes with the full split
Cartan subspace. The centralizer decomposition of §87 writes
its image in the negative eigenspace as the sum of a real
split element and $`i`$ times such an element. Both real coordinates
vanish on the Levi simple roots. Indeed a root vector for each
such root commutes with $`D(o)`$, hence belongs to $`\mathfrak m`$,
and the two real parts of its complex weight on the given central
element vanish. The coroot identity of §95 now places both
coordinates in the image of $`J`$. Conversely, the inducing
directions are central in $`\mathfrak m`$ and are negated by the
involution. $`\square`$

**Theorem 96.3.** Let $`(\mathfrak l,H)`$ be a pair at $`r`$.
There is a real $`u\in V`$ such that

$$
\gamma_r(u)=1,\qquad nJ(u)\in[\mathfrak l,\mathfrak l].
$$

**Proof.** Decompose $`nJ(o)=Z+Y`$ into its central and derived
components in $`\mathfrak l`$. The Cartan involution and real
conjugation preserve the centralizer and its two summands.
Consequently $`jY`$ is real and is negated by the involution.
Both $`Z`$ and $`nJ(o)`$ commute with $`n(\mathfrak m)`$.
It follows that $`Y`$ commutes with $`n(\mathfrak m)`$. In
particular $`jY`$ centralizes $`D(o)`$, so $`Y=nX`$ with
$`X\in\mathfrak z(\mathfrak m)`$. By Lemma 96.2 and reality
we have $`X=J(u)`$ for a real $`u`$. A nonzero weight vector
for $`c\gamma_r`$, $`c\ne0`$, belongs to $`j(\mathfrak l)`$.
Since $`jZ=D(o-u)`$ commutes with that vector,
$`\gamma_r(o-u)=0`$. This gives the asserted normalization.
$`\square`$

See [the larger Levi](LanglandsLean/RepresentationTheory/HarishChandra/Parabolics/RelativeLevi.lean),
[occurrence](LanglandsLean/RepresentationTheory/HarishChandra/RootSystems/RelativeOccurrence.lean),
[the split centre](LanglandsLean/RepresentationTheory/HarishChandra/CartanDecomposition/CentralSplitCoordinates.lean)
and [the transverse direction](LanglandsLean/RepresentationTheory/HarishChandra/Parabolics/RelativeTransverse.lean).

## 97. Both orientations and all intermediate parabolics

**Theorem 97.1.** Suppose a pair as in Definition 96.1 is
given at each unoriented relative wall. The open chambers
determine a family of parabolics with common Levi $`(\mathfrak m,C)`$.
For each adjacent pair of chambers, their two parabolics are the
inverse images, in one outer parabolic with Levi $`(\mathfrak l,H)`$,
of opposite parabolics of relative rank one. The wall direction,
the two inner projections and the outer projection may all be
constructed from the given pairs.

**Proof.** For a regular point $`x`$ use the graph of the Levi
projection for the grading $`D(x)`$ of §93. By Proposition 94.2
this graph depends only on the chamber, and $`-x`$ gives the
opposite. For adjacent chambers choose $`z`$ in their common open
face as in §94. The weight decomposition of §95 identifies
$`\mathfrak z_{\mathfrak g}(D(z))`$ with $`j(\mathfrak l)`$.
Its compact Lie intersection is the fixed algebra of the
restricted Cartan involution. The positive grading at $`z`$ therefore
gives the outer parabolic. The inner gradings are $`nJ(u)`$ and
$`-nJ(u)`$, with $`u`$ as in Theorem 96.3. Their common zero
eigenspace is $`n(\mathfrak m)`$ by restriction to the single
remaining nonzero weight line. This line occurs by Lemma 96.2.
The two inverse image statements follow from Proposition 94.3.

The compact stabilizer of $`nJ(u)`$ in $`H`$ equals $`n(C)`$ since
$`nJ(o-u)`$ is central and fixed by $`H`$ and the stabilizer of
$`D(o)`$ in $`K`$ equals $`e(C)`$. By complex linearity $`H`$ fixes
$`nD_M(z)-\gamma_{r,\mathbb C}(z)nJ(u)`$, where
$`D_M=J_{\mathbb C}`$ is the complex extension of $`J`$.
Finally the centre decomposition of Lemma 96.2, the compact
summand, and $`[\mathfrak m,\mathfrak m]`$ span $`\mathfrak m`$.
The wall direction criterion applied to this decomposition and
Theorem 96.3 gives the rank-one condition. $`\square`$

See [the wall calculation](LanglandsLean/RepresentationTheory/HarishChandra/WeylGroups/WallFromCentralizer.lean)
and [the chamber family](LanglandsLean/RepresentationTheory/HarishChandra/CartanDecomposition/CartanArrangement.lean).

## 98. Independence of the presentations of the end parabolics

**Proposition 98.1.** Two presentations with the same grading
are related by a unique Lie isomorphism preserving the ambient
inclusion and the Levi projection. This isomorphism preserves
the half trace. The compact evaluation law and the minimal
Cartan refinement pass to the second presentation with unchanged
split coordinates and inducing directions.

**Proof.** The two graphs in $`\mathfrak g\times\mathfrak m`$
are equal by the definition in §93. Each inclusion into
$`\mathfrak g`$ is injective. The identification through the
common graph is therefore the unique Lie isomorphism with the
asserted properties. Its restriction to the kernels of the
projections intertwines the two adjoint actions. Invariance
of trace under conjugation gives equality of the half traces.
In the compact evaluation identity substitute this isomorphism
in the variable in the parabolic. The positive directions and
the lifts required by the minimal refinement are preserved by the
same graph equality. The Killing form defining the inducing
directions uses only the ambient split coordinates. $`\square`$

See [the graph comparison](LanglandsLean/RepresentationTheory/HarishChandra/Parabolics/GradedComparison.lean)
and [the comparison of refinements](LanglandsLean/RepresentationTheory/HarishChandra/CartanDecomposition/RegradeCartan.lean).

## 99. A prescribed long operator on the original inductions

**Theorem 99.1.** Retain the hypotheses on the two real Cartan
refinements, compact and real forms, and Cartan involution of
§90. For the compact Levi assume the real stabilizer equality
of §107 below, which implies the three compact subgroup conditions.
Let $`E`$ be an irreducible unitarizable Harish-Chandra
module of the common Levi. Impose the normalized tempered
exponent inequalities of §71 on $`E`$. Let $`\nu`$ be a Lie
character invariant under the compact Levi, zero on its Lie
algebra, with real part in the open relative positive chamber.
Use the real grading dual to this real part. Put

$$
I=I_P^G(E,\nu),\qquad O=I_{\bar P}^G(E,\nu),
$$

with the half-trace normalization. Then $`I,O`$ and all
intervening inductions are Harish-Chandra modules. The space
$`\mathrm{Hom}_{\mathfrak g,K}(I,O)`$ is one-dimensional.
Every nonzero element $`T`$ satisfies

$$
\ker T=\mathrm{rad}\thinspace I,\qquad
I/\mathrm{rad}I\xrightarrow[\space\sim\space]{\space\bar T\space}
\mathrm{im}T=\mathrm{soc}\thinspace O.
$$

The kernel is the greatest proper submodule and the image is the
least nonzero submodule. In particular the image is irreducible.

Write $`\alpha,\beta`$ for the evaluation isomorphisms from the
compact realizations at the initial and final chambers $`s,t`$
onto $`I,O`$, respectively. One can normalize a single rational
system $`F`$ such that for every admissible factorization as in
§74, with partial products $`w_i`$ and chambers $`Q_i`$,

$$
\ell(w_n)=\sum_{i=0}^{n-1}\ell(w_{i+1}w_i^{-1}),\qquad
w_0=1,\quad Q_0=s,\quad Q_n=t
$$

implies

$$
T\alpha=\beta F_{Q_{n-1},Q_n}\cdots F_{Q_0,Q_1}.
$$

The corresponding product equals $`F_{Q_0,Q_n}`$ also for any
admissible terminal chamber before applying $`\beta`$. Each
adjacent factor is induced from a rank-one operator in the
sense of §71. For $`s=t`$ the normalization of $`T`$ is required
to satisfy $`T\alpha=\beta`$, as follows from the empty product.

**Proof.** By §107 the real compact stabilizer gives Zariski density
and the full algebraic stabilizer. The centralizer theorem proved below in §104 gives
all the pairs of Definition 96.1. Theorem 97.1 constructs the parabolic family, and
Proposition 98.1 identifies the two prescribed presentations with
the extreme ones. Apply the theorem of §71 with the restricted
Iwasawa decomposition of §90 and the unique half sum of §73.
The evaluation isomorphisms preserve the order on submodules
and conjugate homomorphisms bijectively. Hence the kernel,
image and line assertions hold on the given inductions.
The first isomorphism theorem gives $`\bar T`$.

Prescribe $`\beta^{-1}T\alpha`$ as the long value in §91.
The resulting coherent normalization retains regularity and
nonvanishing at every increasing pair. Thus the induction
theorem at each adjacent wall applies to the new values as
well. By the Weyl inversion criterion the relative wall sets
are nested. Successive use of the composition law gives the
displayed identity. $`\square`$

The [real standard system](LanglandsLean/RepresentationTheory/HarishChandra/StandardModules/RealStandardSystem.lean)
also gives generic irreducibility on the indicated affine lines.
See [independent end realizations](LanglandsLean/RepresentationTheory/HarishChandra/IntertwiningOperators/PrescribeEndpoints.lean),
[products](LanglandsLean/RepresentationTheory/HarishChandra/WeylGroups/WeylEndpoints.lean)
and [Theorem 99.1](LanglandsLean/RepresentationTheory/HarishChandra/IntertwiningOperators/RealWeylFactorization.lean).
The image assertion alone was already obtained in §90 without
any hypothesis at the intermediate relative walls.

## 100. Closed subgroups and their differentials

We give the construction of the larger Levi pairs used in
Theorem 99.1. Write $`K`$ for the complex affine group of a
Harish-Chandra pair, and write $`U`$ for its compact real form.
We identify the Lie algebra of an affine group with the
left invariant derivations of its coordinate ring. For a
regular function $`a`$ put $`\epsilon(a)=a(1)`$.

**Proposition 100.1.** Let $`r:C\to K`$ be a homomorphism of
groups. There is a closed embedding $`j:H\hookrightarrow K`$
such that $`r`$ factors through $`j`$ with Zariski dense image in
$`H`$ and

$$
\ker j^*=\lbrace a\in\mathbb C[K]\mid a(r(c))=0
                      \text{ for all }c\in C\rbrace.
$$

The differential $`dj`$ is injective, with image

$$
\lbrace X\in\mathrm{Lie}K\mid \epsilon(Xa)=0
                   \text{ for every }a\in\ker j^*\rbrace.
$$

If $`C`$ is compact Hausdorff and all restricted regular functions
are continuous, $`H`$ is reductive.

**Proof.** Identify complex points with characters of the
coordinate Hopf algebra, with multiplication given by convolution.
The vanishing ideal of a subgroup of points is a Hopf ideal.
Take its quotient and the corresponding affine group $`H`$. Every
point $`r(c)`$ descends uniquely. If a regular function on $`H`$
vanishes on all descended points, any lift belongs to the
vanishing ideal. This proves density.

A tangent functional at $`1`$ has a unique extension to a left
invariant derivation, obtained by applying the functional to
left translates. Consequently the identity

$$
\epsilon((dj\thinspace Y)a)=\epsilon\big(Y(j^*a)\big)
$$

defines the differential. Applying the identity to translates
gives $`j^*((dj\thinspace Y)a)=Y(j^*a)`$, which implies preservation of
brackets. Surjectivity of $`j^*`$ gives injectivity of $`dj`$.
A tangent functional killing $`\ker j^*`$ descends through
$`j^*`$, since the Leibniz identity on the quotient follows by
lifting the two factors.

For compact $`C`$, normalized Haar integration defines a mean on
$`\mathbb C[H]`$. Its left invariance extends to $`H`$ by density.
Let $`W`$ be an invariant subspace of a finite-dimensional rational
representation $`\rho`$ and let $`p`$ be a linear projection onto $`W`$.
Apply the mean coefficientwise to
$`\rho(h)p\rho(h^{-1})`$. The resulting endomorphism commutes with
$`H`$, takes values in $`W`$ and restricts to the identity on $`W`$.
Its kernel is an invariant complement. $`\square`$

See [the closure](LanglandsLean/RepresentationTheory/HarishChandra/AlgebraicGroups/ClosedImage.lean),
[the differential](LanglandsLean/RepresentationTheory/HarishChandra/AlgebraicGroups/GroupDifferential.lean)
and [reductivity](LanglandsLean/RepresentationTheory/HarishChandra/AlgebraicGroups/CompactReductive.lean).

## 101. Infinitesimal stabilizers on the compact real form

**Lemma 101.1.** Let $`U`$ be compact, $`e\in U`$, and let
$`p_i:U\to\mathbb R_{\ge0}`$ be continuous functions vanishing
at $`e`$. Suppose $`F,D:U\to\mathbb R`$ are continuous, $`F(e)=0`$,
and through each $`x\in U`$ there is a curve along which the
derivative of $`F`$ at $`x`$ is $`D(x)`$ and the derivatives of
all $`p_i`$ are zero. There is a common zero of the $`p_i`$ at
which $`F\ge0`$ and $`D=0`$.

**Proof.** Suppose otherwise. The compact set
$`\lbrace F\ge0,\space D=0\rbrace`$ is covered by the open sets
$`\lbrace F<n p_i\rbrace`$ for positive integers $`n`$. Extract a finite
subcover and let $`P`$ be the sum of the corresponding $`n p_i`$.
At a maximum of $`F-P`$ we have $`F\ge P\ge0`$ by comparison with
$`e`$. Differentiating along the specified curve gives $`D=0`$.
The finite subcover then gives $`F<P`$, a contradiction. $`\square`$

**Proposition 101.2.** Let $`\rho`$ be a rational representation of
$`K`$, let $`S`$ be any subset of its space, and let $`C`$ be its
pointwise stabilizer in $`U`$. If $`X`$ lies in the real span of
the compact directions $`Z_j`$ and $`d\rho(X)v=0`$ for every $`v\in S`$,
then $`X`$ belongs to the Lie algebra of the Zariski closure of $`C`$.

**Proof.** The functions
$`b_{v,\ell}(k)=\ell(\rho(k)v)-\ell(v)`$, with $`v\in S`$ and $`\ell`$
a linear functional, cut out $`C`$ on $`U`$. Their left invariant
derivatives along $`X`$ vanish identically. Suppose a regular
function $`a`$ vanishes on $`C`$ but $`(Xa)(1)\ne0`$. Divide $`a`$ by
$`(Xa)(1)`$, and set

$$
h=\mathrm{Re}(Xa),\qquad
F=\mathrm{Re}a-(h-1)^2,\qquad
D=h-2(h-1)\mathrm{Re}(X^2a).
$$

Thus $`F(1)=0`$. Along the translates of compact curves representing
$`X`$, the derivative of $`F`$ is $`D`$ and each $`|b_{v,\ell}|^2`$
has zero derivative. Lemma 101.1 gives $`x\in C`$ with $`F(x)\ge0`$
and $`D(x)=0`$. Since $`a(x)=0`$, one has $`h(x)=1`$ and $`D(x)=1`$.
This contradiction and Proposition 100.1 give the conclusion.
$`\square`$

See [the compact extremum lemma](LanglandsLean/RepresentationTheory/HarishChandra/CompactGroups/CriticalFiber.lean),
[the common zero set](LanglandsLean/RepresentationTheory/HarishChandra/CompactGroups/CompactZeroDerivative.lean)
and [the compact stabilizer](LanglandsLean/RepresentationTheory/HarishChandra/AlgebraicGroups/FixingClosure.lean).

## 102. The compact Lie intersection

**Theorem 102.1.** Let $`(\mathfrak g,K)`$ be a Harish-Chandra
pair, and identify $`\mathfrak k=\mathrm{Lie}K`$ with its
image in $`\mathfrak g`$. Assume that the compact directions $`Z_j`$
span $`\mathfrak k`$ over $`\mathbb C`$. Suppose a conjugate-linear
bracket-preserving map $`\sigma`$ fixes every $`Z_j`$ and every
member of a set $`S\subseteq\mathfrak g`$. Put

$$
\mathfrak l=\mathfrak z_{\mathfrak g}(S),\qquad
H=\overline{\lbrace u\in U\mid\mathrm{Ad}(u)X=X
                       \text{ for all }X\in S\rbrace}^{\thinspace\mathrm{Zar}}.
$$

Then $`H`$ is reductive and fixes $`S`$ pointwise. Moreover

$$
\mathrm{Lie}H=\mathfrak k\cap\mathfrak l.
$$

The inclusions define a closed embedding of Harish-Chandra
pairs $`(\mathfrak l,H)\hookrightarrow(\mathfrak g,K)`$.

**Proof.** The stabilizer in $`U`$ is compact, so reductivity
follows from Proposition 100.1. All its defining coefficient
equations continue to hold on $`H`$. Differentiation gives
$`\mathrm{Lie}H\subseteq\mathfrak k\cap\mathfrak l`$.
Conversely write $`X\in\mathfrak k\cap\mathfrak l`$ as $`Y+iZ`$
with $`Y,Z`$ in the real span of the $`Z_j`$. Since
$`\sigma X=Y-iZ`$ centralizes $`S`$, both $`Y`$ and $`Z`$ centralize
$`S`$. Apply Proposition 101.2 to the adjoint representation.
It follows that $`Y,Z\in\mathrm{Lie}H`$, as required.

The adjoint action of $`H`$ preserves $`\mathfrak l`$, and its
restriction is rational. The preceding equality supplies the
compact Lie embedding. Compatibility with conjugation follows
by lifting regular functions from $`H`$ to $`K`$ and differentiating.
The derived action is the Lie bracket by restriction of the
ambient identity. $`\square`$

**Proposition 102.2.** Let $`e:(\mathfrak m,C)\hookrightarrow (\mathfrak g,K)`$ and $`j:(\mathfrak l,H)\hookrightarrow(\mathfrak g,K)`$
be closed embeddings of pairs. If $`e(\mathfrak m)\subseteq j(\mathfrak l)`$ and $`\ker j^*\subseteq\ker e^*`$, then there
exists a closed embedding $`n:(\mathfrak m,C)\hookrightarrow (\mathfrak l,H)`$ with $`jn=e`$.

**Proof.** Factor $`e^*`$ through the surjection $`j^*`$.
The induced pullback on $`\mathbb C[H]`$ is surjective and
preserves comultiplication by surjectivity of $`j^*`$. Its
differential agrees with the factored map on the compact
Lie algebras by Proposition 100.1. Lift the Lie algebra
embedding through $`j`$ using the image inclusion. The Lie
identity, compact equivariance and compatibility with the
differential follow by injectivity of $`j`$. $`\square`$

See [the centralizer pair](LanglandsLean/RepresentationTheory/HarishChandra/CartanDecomposition/CentralizerPair.lean)
and [factorization of embeddings](LanglandsLean/RepresentationTheory/HarishChandra/Modules/PairFactor.lean).

## 103. Reductivity of the two Lie algebras

**Lemma 103.1.** Let $`\mathfrak r`$ be a solvable ideal of a
complex Lie algebra $`\mathfrak h`$, and let $`\pi`$ be a
representation on a finite-dimensional complex space $`V`$.
For $`X,Y\in\mathfrak h`$ and $`Z\in\mathfrak r`$ one has

$$
\mathrm{tr}_V(\pi([X,Z])\pi(Y))=0.
$$

**Proof.** Induct on $`\dim V`$, the case $`V=0`$ being immediate.
By Lie's theorem there is a nonzero simultaneous eigenspace
$`W`$ of $`\mathfrak r`$. The invariance theorem for the weight
spaces of a solvable ideal in characteristic zero makes $`W`$
an $`\mathfrak h`$-submodule. Since $`\pi(Z)`$ acts on $`W`$ by a
scalar, $`\pi([X,Z])`$ kills $`W`$. The product in the trace
therefore vanishes on $`W`$. Its trace on the quotient vanishes
by induction. $`\square`$

**Proposition 103.2.** Suppose that $`\mathfrak g`$ is reductive
and that $`D:V\to\mathfrak g`$ is a real linear map for which
$`\mathfrak g`$ is spanned by joint eigenvectors of the
$`\mathrm{ad}D(v)`$. For any $`A\subseteq V`$, put
$`\mathfrak l=\mathfrak z_{\mathfrak g}(D(A))`$. If a complex
linear Lie involution $`\theta`$ reverses $`D`$, then
$`\mathfrak l`$ and $`\mathfrak l^\theta`$ are reductive.

**Proof.** Let $`\kappa`$ denote the Killing form of $`\mathfrak g`$.
A subalgebra $`\mathfrak h`$ is reductive if
$`\mathfrak h\cap\mathfrak h^\perp\subseteq\mathfrak g^\perp`$,
where orthogonality is for $`\kappa`$. Indeed, Lemma 103.1
applied to $`\mathrm{ad}_{\mathfrak g}|_{\mathfrak h}`$
places $`[\mathfrak h,\mathrm{rad}_{\mathrm{solv}}\mathfrak h]`$
in $`\mathfrak h\cap\mathfrak h^\perp`$, where
$`\mathrm{rad}_{\mathrm{solv}}`$ denotes the solvable radical.
The derived algebra of $`\mathfrak g`$ meets $`\mathfrak g^\perp`$
trivially, so this bracket vanishes.

If $`Z\in\mathfrak l\cap\mathfrak l^\perp`$, each joint eigenvector
$`X`$ belongs to $`\mathfrak l`$ or satisfies $`[D(v),X]=cX`$ for
some $`v\in A`$ and $`c\ne0`$. In the second case
$`c\kappa(Z,X)=\kappa([Z,D(v)],X)=0`$. This proves the criterion
for $`\mathfrak l`$. The algebra $`\mathfrak l`$ is $`\theta`$-stable.
If $`Z\in\mathfrak l^\theta`$ is orthogonal to
$`\mathfrak l^\theta`$, then
$`2\kappa(Z,X)=\kappa(Z,X+\theta X)=0`$ for every $`X\in\mathfrak l`$.
The same criterion applies to the fixed algebra. $`\square`$

See [the trace identity](LanglandsLean/RepresentationTheory/HarishChandra/AlgebraicGroups/SolvableTrace.lean),
[the reductivity criterion](LanglandsLean/RepresentationTheory/HarishChandra/CartanDecomposition/ReductiveEmbedding.lean)
and [the two centralizers](LanglandsLean/RepresentationTheory/HarishChandra/CartanDecomposition/ReductiveCentralizer.lean).

## 104. Construction of the Levi pairs at all relative walls

**Theorem 104.1.** In the situation of Theorem 99.1 the pair
of Definition 96.1 exists for every relative wall. More generally,
let $`e:(\mathfrak m,C)\hookrightarrow(\mathfrak g,K)`$ be a
closed embedding of pairs with $`\mathfrak g`$ reductive, and
let $`J:V\to\mathfrak z(\mathfrak m)^C`$ be real linear. Put
$`D=eJ`$. Suppose that $`D`$ has real relative weights as in §94,
that a complex linear Lie involution with fixed algebra
$`\mathfrak k`$ reverses $`D`$, and that the hypotheses of
Theorem 102.1 hold with $`S=D(V)`$. Assume that a Zariski dense
subset of $`C`$ maps into $`U`$. For every $`f\in V^*`$ there is a
pair $`(\mathfrak l,H)`$ with both Lie algebras reductive such that

$$
\mathfrak l=\mathfrak z_{\mathfrak g}(D(\ker f)),\qquad
\mathrm{Lie}H=\mathfrak l\cap\mathfrak k,\qquad
e=jn
$$

for closed embeddings $`n:(\mathfrak m,C)\hookrightarrow (\mathfrak l,H)`$ and $`j:(\mathfrak l,H)\hookrightarrow(\mathfrak g,K)`$.
The group $`H`$ fixes $`nJ(\ker f)`$ pointwise.

**Proof.** Apply Theorem 102.1 to $`D(\ker f)`$ and establish
reductivity of the two Lie algebras by Proposition 103.2. Centrality gives
$`e(\mathfrak m)\subseteq\mathfrak l`$. The given dense subset
of $`C`$ maps into the pointwise stabilizer in $`U`$. Consequently
every regular function vanishing on $`H`$ pulls back to zero
on $`C`$. Proposition 102.2 yields $`n`$. The group $`H`$ fixes
$`nJ(\ker f)`$ since its image in $`K`$ fixes $`D(\ker f)`$.
For the first assertion use the real weights and central split
directions of §95 and the compact fixed algebra of §90. $`\square`$

**Lemma 104.2.** Suppose $`f(u)=1`$ and $`d=nJ(u)`$ belongs to
$`[\mathfrak l,\mathfrak l]`$. Then $`H`$ fixes

$$
Z(z)=nJ_{\mathbb C}(z)-f_{\mathbb C}(z)d
$$

for all complexified split directions $`z`$. In particular the
outer wall character of §71 is $`H`$-invariant.

**Proof.** The assertion on fixed vectors follows from
$`v-f(v)u\in\ker f`$ and complex linearity. The outer character
vanishes on $`[\mathfrak l,\mathfrak l]`$ by the transverse
calculation. On $`\mathfrak z(\mathfrak l)`$ it is the
restriction of
$`X\mapsto\kappa_{\mathfrak g}(jZ(z),jX)`$.
Indeed the intrinsic Killing form vanishes there, and
$`\kappa_{\mathfrak g}(jd,jX)=0`$ by invariance of the Killing
form and $`d\in[\mathfrak l,\mathfrak l]`$. The compact action
preserves both summands of the reductive decomposition and
the ambient Killing form. This proves invariance. $`\square`$

No condition on the action of the component group on the
entire centre is needed. The earlier sufficient hypothesis of
trivial action on the abelianization implies fixation of $`Z(z)`$,
since $`Z(z)`$ is central and the centre meets the derived algebra
trivially.

See [existence of the wall pair](LanglandsLean/RepresentationTheory/HarishChandra/Parabolics/RelativeLeviExists.lean),
[fixation over the complex numbers](LanglandsLean/RepresentationTheory/HarishChandra/WeylGroups/FixedComplexWall.lean),
[the character calculation](LanglandsLean/RepresentationTheory/HarishChandra/Parabolics/WallCharacterInvariance.lean)
and [the abelianization criterion](LanglandsLean/RepresentationTheory/HarishChandra/Parabolics/WallPointwise.lean).

## 105. Lifting the entire family through a split central extension

Retain the split central projections of §§75–76. More explicitly,
let $`r:\mathfrak g_1\to\mathfrak g`$ and
$`s:\mathfrak m_1\to\mathfrak m`$ be surjective Lie maps with
sections $`j,n`$. On each of the two pairs the compact group is
unchanged. Both projections and sections intertwine the compact
actions and identify the compact Lie embeddings. Each kernel is
central and pointwise fixed by the corresponding compact group.
Let $`e_1,e`$ be the two Levi embeddings with the same compact
homomorphism, and assume

$$
re_1=es,\qquad e_1n=je.
$$

Write $`\mathfrak n(b)`$ for the sum of the positive real
eigenspaces of $`\mathrm{ad}b`$.

**Lemma 105.1.** For every $`b\in\mathfrak g_1`$ one has

$$
\mathfrak n(b)=j\mathfrak n(rb).
$$

The restriction of $`r`$ to $`\mathfrak n(b)`$ is an isomorphism
onto $`\mathfrak n(rb)`$.

**Proof.** Since the kernel of $`r`$ is central, $`1-jr`$ kills
all brackets, hence each nonzero eigenspace of
$`\mathrm{ad}\thinspace b`$. The projection therefore embeds the
positive part into $`\mathfrak n(rb)`$. Conversely
$`\mathrm{ad}(jrb)=\mathrm{ad}\thinspace b`$ and the section
carries $`\mathfrak n(rb)`$ into $`\mathfrak n(b)`$. $`\square`$

**Proposition 105.2.** Suppose there is an opposite pair with
Levi embedding $`e_1`$. Let $`(A_i)_{i\in I}`$ be a family of
parabolic splittings with Levi embedding $`e`$, such that each
member has an opposite in the family. There exist splittings
$`B_i`$ with Levi embedding $`e_1`$ and parabolic projections
$`B_i\to A_i`$ inducing $`r,s`$ on the ambient and Levi algebras.
For every $`i`$ and $`b\in\mathfrak m_1`$, if $`A_i`$ has grading
$`sb`$, then $`B_i`$ has grading $`b`$.

**Proof.** The kernel of $`r`$ centralizes the grading of the
opposite pair and is therefore contained in $`e_1(\mathfrak m_1)`$.
Choose a grading $`a`$ for $`A_i`$ given by a choice of opposite.
The vector $`na`$ is central in $`\mathfrak m_1`$ and fixed by the
compact Levi. Consider

$$
\mathfrak p_1=e_1(\mathfrak m_1)+\mathfrak n(e_1na).
$$

By Lemma 105.1 this contains $`j(\mathfrak p)`$, where
$`\mathfrak p`$ is the image of $`A_i`$. Since it contains
$`\ker r`$, the compact sum follows by lifting the compact sum
in $`\mathfrak g`$. A compact vector in $`\mathfrak p_1`$ projects
into the compact part of the original Levi and equals the image
under $`j`$ of its projection. It therefore belongs to the compact
part of the enlarged Levi. The graded graph criterion produces
$`B_i`$.

Apply $`r`$ to $`X-e_1Y\in\mathfrak n(e_1na)`$ to obtain
$`rX-e(sY)\in\mathfrak n(ea)`$. This proves compatibility with
Levi projection. Lemma 105.1 identifies the kernels of the
projections, and hence the half traces agree. If $`A_i`$ is also
graded by $`sb`$, the graph at Levi coordinate zero gives
$`\mathfrak n(e(sb))=\mathfrak n(ea)`$. Lemma 105.1 now identifies
the two positive subspaces in $`\mathfrak g_1`$, so the graph
of $`B_i`$ is also the graph for $`b`$. $`\square`$

**Theorem 105.3.** Assume the Cartan and real form hypotheses
of Theorem 99.1 on the pairs after removal of a split central
summand. Assume that $`n`$ preserves the real Levi and let
$`P_1,\bar P_1`$ be given opposite parabolics with grading $`a_1`$,
where $`s a_1=a`$. Let $`E`$ be an irreducible unitarizable
Harish-Chandra module of the enlarged Levi whose restriction
along $`n`$ satisfies the tempered exponent inequalities. Let
$`\nu_1`$ be an invariant Lie character vanishing on the compact
algebra, with $`\nu_1 n`$ satisfying the strict positivity and
metric identities for $`a`$. Its value on $`\ker s`$ is arbitrary.
For

$$
 I_1=I_{P_1}(E,\nu_1),\qquad O_1=I_{\bar P_1}(E,\nu_1),
$$

all the image, kernel, dimension and simultaneous factorization
assertions of Theorem 99.1 hold. Every intermediate induction
is a Harish-Chandra module. In the common compact realization,
the operators for increasing pairs agree with the corresponding
operators for the restricted datum, including the adjacent
operators induced from rank one.

**Proof.** The central kernel acts on $`E`$ by a scalar character.
Restriction along $`n`$ preserves irreducibility and unitarizability
by §75. Form the chamber family for the restricted module at
$`\nu_1 n`$ and lift its parabolics by Proposition 105.2. If $`\mu_z`$
denotes the varying character of the restriction, set

$$
\eta_z(Y)=\nu_1(Y)+\mu_z(sY)-\nu_1(nsY).
$$

The central comparison in §76 identifies the compact actions
up to one scalar Lie character independent of the chamber and
the parameter. It preserves the homomorphism spaces, submodules
and Harish-Chandra property. By the last assertion of
Proposition 105.2 the extreme parabolics have the same gradings
as the two given ones. Proposition 98.1 identifies their compact
evaluation maps. Apply the line and extremal submodule assertions
of Theorem 99.1 in these realizations.

Prescribe the given nonzero long operator as the long value, with
the identity convention of Theorem 99.1 in the empty case.
Matching the scalar normalizations of §91 makes the systems
agree on every increasing pair. The induced rank-one assertion
holds for the restricted system by §71. The Weyl product law
for the enlarged system gives all the desired factorizations.
$`\square`$

See [the compact sum criterion](LanglandsLean/RepresentationTheory/HarishChandra/Parabolics/GradedCompactSum.lean),
[the positive subspaces](LanglandsLean/RepresentationTheory/HarishChandra/Parabolics/CentralPositive.lean),
[projection of the graded graph](LanglandsLean/RepresentationTheory/HarishChandra/Parabolics/CentralProjection.lean),
[lifting all chambers](LanglandsLean/RepresentationTheory/HarishChandra/Parabolics/LiftParabolicFamily.lean)
and [Theorem 105.3](LanglandsLean/RepresentationTheory/HarishChandra/IntertwiningOperators/RealReductiveFactorization.lean).

## 106. The algebraic components of the real stabilizer

The Lie algebra equality in §102 leaves open a question about
components. We prove a density assertion under the additional
hypothesis that the relevant compact orbits are real.

**Lemma 106.1.** Let $`\mu`$ be a finite Borel measure of full
support on a compact space $`U`$. If a continuous nonnegative
function $`w`$ satisfies

$$
\int_U w^{n+1}\thinspace d\mu\le \int_U w^n\thinspace d\mu
\qquad(n\in\mathbb N),
$$

then $`w\le1`$.

**Proof.** Put $`d=\max(w-1,0)`$. Bernoulli's inequality gives
$`nd\le w^n`$, including the points where $`w\le1`$. Integration
gives $`n\int d\thinspace d\mu\le\mu(U)`$ for all $`n`$. Hence $`\int d\thinspace d\mu=0`$.
Full support and continuity imply $`d=0`$. $`\square`$

**Proposition 106.2.** Let $`U`$ be a compact real form of a
complex affine group $`K`$ with Haar probability $`\mu`$. Let $`z\in K`$
and let $`p\in\mathbb C[K]`$ satisfy $`p(zx)=p(x)`$ for every
$`x\in K`$, $`p(1)=0`$ and $`p(U)\subseteq\mathbb R_{\ge0}`$. For
$`f\in\mathbb C[K]`$ put $`F(u)=\mathrm{Re}(f(zu)-f(u))`$.
Then $`F+p`$ cannot be strictly positive on $`U`$.

**Proof.** If $`F+p>0`$, choose $`\delta=\min_U(F+p)>0`$ and
$`B=1+\max_U p`$. Put $`w=1+(\delta-p)/B`$. This regular function
is invariant under left multiplication by $`z`$. The compact
mean on regular functions is invariant under translation by
every complex point, by Zariski density of $`U`$. Apply this
invariance to $`fw^n`$ and take real parts. It follows that
$`\int Fw^n\thinspace d\mu=0`$. Since $`0\le w\le1+F/B`$, the successive
moments of $`w`$ are nonincreasing. Lemma 106.1 contradicts
$`w(1)=1+\delta/B>1`$. $`\square`$

**Theorem 106.3.** Let $`\rho`$ be a rational representation of
$`K`$ on a complex vector space $`V`$, and let $`S\subset V`$. Suppose
a conjugate-linear map $`\sigma:V\to V`$ fixes $`\rho(u^{-1})v`$
for every $`u\in U`$ and every $`v\in S`$. Then

$$
\overline{\lbrace u\in U\mid \rho(u)|_S=\mathrm{id}_S\rbrace}^{\thinspace\mathrm{Zar}}
  = \lbrace k\in K\mid \rho(k)|_S=\mathrm{id}_S\rbrace.
$$

**Proof.** Write $`T`$ for the pointwise stabilizer in $`U`$.
The pointwise stabilizer in $`K`$ is closed by regularity of
matrix coefficients. Suppose a closed subgroup $`H`$ of $`K`$
contains $`T`$ and some $`z`$ of the complex stabilizer is outside
$`H`$. We shall contradict Proposition 106.2.

For each $`u\in T`$ one has $`zu\notin H`$. Thus some regular
function $`a`$ vanishing on $`H`$ satisfies $`a(zu)\ne0`$.
There is a regular function $`a'`$ on $`K`$ such that
$`a'(zx)=\overline{a(zx)}`$ for all $`x\in U`$. Indeed, translate
$`a`$ by $`z`$, conjugate on the compact form and translate back.
Consequently $`aa'`$ vanishes on $`T`$ and is nonnegative on
$`zT`$. By compactness finitely many such products have a sum
$`f`$ which is strictly positive on $`zT`$. In the notation of
Proposition 106.2 we have $`F>0`$ on $`T`$.

For $`u\notin T`$ choose $`v\in S`$ with $`\rho(u^{-1})v\ne v`$
and $`\ell\in V^*`$ with $`\ell(\rho(u^{-1})v-v)\ne0`$.
The form $`\ell'(Y)=\overline{\ell(\sigma Y)}`$ is complex linear.
For $`\lambda=\ell,\ell'`$ put

$$
 b_\lambda(x)=\lambda(\rho(x^{-1})v-v).
$$

The regular function $`b_\ell b_{\ell'}`$ vanishes at $`1`$, is
invariant under left multiplication by $`z`$ and restricts to
$`|b_\ell|^2`$ on $`U`$. It is positive at $`u`$. On the compact
set $`\lbrace F\le0\rbrace`$, sufficiently large natural multiples of
these functions locally exceed $`-F`$. A finite subcover and
the sum $`p`$ of the corresponding multiples give $`F+p>0`$
everywhere. This contradicts Proposition 106.2. Taking $`H`$
to be the Zariski closure of $`T`$ proves the assertion. $`\square`$

See [the moment bound](LanglandsLean/RepresentationTheory/HarishChandra/CompactGroups/PositiveMoments.lean),
[the invariant moments](LanglandsLean/RepresentationTheory/HarishChandra/CompactGroups/InvariantMoments.lean),
[separation](LanglandsLean/RepresentationTheory/HarishChandra/CompactGroups/SeparatingTranslate.lean),
[the regular equations](LanglandsLean/RepresentationTheory/HarishChandra/CompactGroups/StabilizerEquation.lean)
and [Theorem 106.3](LanglandsLean/RepresentationTheory/HarishChandra/CompactGroups/StabilizerDense.lean).

## 107. The real compact Levi condition

**Corollary 107.1.** Let $`e:(\mathfrak m,C)\hookrightarrow (\mathfrak g,K)`$ be a closed embedding of pairs. Suppose
$`a\in\mathfrak m^C`$ and the compact orbit of $`e(a)`$ is fixed by a
conjugate-linear map on $`\mathfrak g`$. Suppose that $`r:L\to C`$
is a homomorphism and

$$
 e(r(L))=\lbrace u\in U\mid\mathrm{Ad}(u)e(a)=e(a)\rbrace.
$$

Then $`r(L)`$ is Zariski dense in $`C`$ and
$`e(C)=Z_K(e(a))`$. In particular this single equality suffices
for the compact Levi hypotheses in Theorems 99.1 and 105.3.

**Proof.** The image $`e(C)`$ fixes $`e(a)`$ and contains its
real compact stabilizer. Apply Theorem 106.3 to the adjoint
representation to obtain equality. A regular function on $`C`$
vanishing on $`r(L)`$ lifts, by closedness of $`e`$, to a regular
function on $`K`$ vanishing on the real stabilizer. The lift
vanishes on $`e(C)`$ by Theorem 106.3. Its pullback is therefore
zero. The grading in the two factorization theorems is a real
split direction, so the asserted reality holds by the real
Cartan hypotheses. $`\square`$

See [vanishing on the algebraic stabilizer](LanglandsLean/RepresentationTheory/HarishChandra/CompactGroups/StabilizerVanishing.lean)
and [Corollary 107.1](LanglandsLean/RepresentationTheory/HarishChandra/Parabolics/CompactLeviStabilizer.lean).

## 108. The full minimal Levi

Let $`U`$ be a compact real form of $`K`$. In this section
$`\mathfrak g`$ is reductive and $`\theta`$ is a complex linear
involution with fixed algebra $`\mathfrak k`$. Let $`V`$ be a real
vector space, let $`D:V\to\mathfrak g`$ be real linear with
commuting image, and suppose that $`\theta D=-D`$. Suppose there
is a conjugate-linear bracket-preserving map fixing the real
tangent generators of $`U`$ and every $`\mathrm{Ad}(u)D(v)`$
for $`u\in U`$, $`v\in V`$. The generators are assumed to span
$`\mathfrak k`$ over $`\mathbb C`$. Assume $`\mathfrak g`$ is spanned
by simultaneous eigenvectors of $`\mathrm{ad}D(v)`$, with
weights zero or nonzero real multiples of a finite family
$`\gamma_i\in V^*`$. Assume

$$
 \mathcal C=\lbrace v\mid\gamma_i(v)>0\text{ for all }i\rbrace
 \ne\varnothing.
$$

**Lemma 108.1.** If $`D(V)\subset[\mathfrak g,\mathfrak g]`$,
there exists $`x\in\mathcal C`$ such that
$`Z_K(Dx)=Z_K(D(V))`$.

**Proof.** Choose a finite spanning family of joint weight
vectors. There exists $`x\in\mathcal C`$ distinguishing all
distinct weights in this family. Indeed one can avoid the
kernels of the finitely many nonzero differences successively
by arbitrarily small perturbations along suitable lines.
Every eigenspace of $`\mathrm{ad}Dx`$ is then a joint
weight space. Thus every element of $`Z_K(Dx)`$ commutes in
the adjoint representation with $`\mathrm{ad}D(v)`$ for
every $`v`$. The difference $`\mathrm{Ad}(k)D(v)-D(v)`$
belongs to the intersection of the centre and the derived
ideal, hence vanishes. $`\square`$

**Proposition 108.2.** Suppose that every anti-invariant element
centralizing $`D(V)`$ lies in the complex span of $`D(V)`$.
There is a reductive pair $`(\mathfrak m,C)`$ with a closed
embedding $`e`$ into $`(\mathfrak g,K)`$ such that

$$
 e(\mathfrak m)=\mathfrak z_{\mathfrak g}(D(V)),\qquad
 e(C)=Z_K(D(V)),\qquad
 e(\mathrm{Lie}\thinspace C)=\mathfrak k\cap e(\mathfrak m).
$$

Writing $`D=eJ`$, the complex span of $`J(V)`$ is central, fixed
pointwise by $`C`$, and complementary to $`\mathrm{Lie}\thinspace C`$
in $`\mathfrak m`$. For every $`v`$ with $`\gamma_i(v)\ne0`$
for all $`i`$, the Lie centralizer of $`D(v)`$ is $`e(\mathfrak m)`$.

**Proof.** Take the centralizer pair constructed from the
real compact stabilizer of $`D(V)`$. Its Lie algebras are
reductive by the trace criterion for split centralizers and
their compact intersections. Theorem 106.3 identifies the
compact group, including all components. Since $`D(V)`$ is
commutative it lifts to $`J`$ with central, fixed image.
The assertion for regular $`v`$ follows by testing on joint
weight spaces. Restrict $`\theta`$ to this Lie centralizer.
Its positive eigenspace is the indicated compact intersection
and its negative eigenspace consists of the elements
$`J(v)+\mathrm iJ(w)`$ by the span hypothesis. Projection by
$`(1+\theta)/2`$ gives the compact retraction. $`\square`$

**Corollary 108.3.** Let $`e_0:(\mathfrak l,L)\to(\mathfrak g,K)`$
be any closed Levi pair through which $`D`$ factors by a centrally
valued, $`L`$-fixed map. For every linear form $`f`$ on $`V`$ the
larger pair centralizing $`D(\ker f)`$ can be chosen with compact
group $`Z_K(D(\ker f))`$, and $`e_0`$ factors through this pair.

**Proof.** Apply the same construction to the subset
$`D(\ker f)`$. Both the Lie algebra inclusion and the compact
group inclusion follow from the hypotheses. Apply the
factorization theorem for closed embeddings of pairs. $`\square`$

See [the separating grading](LanglandsLean/RepresentationTheory/HarishChandra/Parabolics/SeparatingGrading.lean),
[the reductive centralizer pair](LanglandsLean/RepresentationTheory/HarishChandra/Parabolics/ReductiveCentralizerPair.lean),
[the minimal centralizer](LanglandsLean/RepresentationTheory/HarishChandra/Parabolics/MinimalCentralizer.lean)
and [the full compact wall stabilizer](LanglandsLean/RepresentationTheory/HarishChandra/Parabolics/RelativeLeviExists.lean).

## 109. Construction of all the simple walls

**Theorem 109.1.** In the setting of §108 suppose that the
conjugate-linear map is involutive, $`D(V)`$ belongs to the
derived ideal, and the hypothesis on the anti-invariant
centralizer in Proposition 108.2 holds. Let
$`i:\mathfrak u\to\mathfrak g`$ have image the full positive
subspace for $`D(x)`$ for $`x\in\mathcal C`$. Suppose that for
each of a collection of indices $`r`$, the weight line of
$`\gamma_r`$ occurs and a representative $`k_r\in K`$ acts
on $`D(V)`$ by $`s_r`$, where $`s_r`$ fixes $`\ker\gamma_r`$
and for every $`x\in\mathcal C`$

$$
 \gamma_r(s_rx)=-\gamma_r(x),\qquad
 \gamma_j(s_rx)>0\quad (j\ne r).
$$

Then one can construct all the minimal walls with a single
initial parabolic and hence a common initial half trace.

**Proof.** Choose $`x`$ as in Lemma 108.1 and take the pair of
Proposition 108.2. At $`x`$ construct the two splittings from
positive and negative weights. Denote the initial one by $`A`$.
Put $`y=s_rx`$. The corresponding splitting $`B`$ at $`y`$ has
the same Levi. Conjugation by $`k_r`$ identifies their
projections, because it maps the zero and positive subspaces
of the first grading onto those of the second. The positive
subspace equals the prescribed nilradical. The grading acts
surjectively on this subspace, by division by each positive
eigenvalue.

Apply Corollary 108.3 to $`\ker\gamma_r`$. Its full compact
stabilizer contains $`k_r`$. Normalize the reference grading by
$`o=x/\gamma_r(x)`$, which does not change either centralizer.
Since $`x+y`$ lies on the common open face, the construction of
the two inverse images gives the wall Levi with transverse
form $`(\gamma_r)_{\mathbb C}`$. Restrict the parameter family
to the complex span of $`J(V)`$ by a linear section of
$`J_{\mathbb C}`$ onto its image. This preserves both the wall
identities and the image of the compact group. The initial
half trace is the one defined using $`A`$ in every case.
$`\square`$

**Corollary 109.2.** A Cartan presentation, with the real
form, involution and interior positivity hypotheses of §99,
admits a Cartan chamber with the given presentation.

**Proof.** The simple representatives are required only on
split coordinates. The geometry of a simple reflection gives
the sign properties of Theorem 109.1. A nonzero vector in an
absolute root space restricting to each simple root gives
occurrence. Every joint weight lies on a restricted root line
or vanishes. Indeed, a positive value on an interior grading
gives such a line by the restricted ray theorem, a negative
value reduces to this case by the involution, and the zero
eigenspace is the common Lie centralizer.

It remains to verify equality of the prescribed radical with
the full positive subspace. The inclusion follows from the
positive grading and the restricted rays. Given an element
$`X`$ of the positive subspace, use the Iwasawa sum to write
$`X=Y+A+B`$ with $`Y`$ in the given radical, $`A`$ split and $`B`$
compact. Then $`T=X-Y`$ belongs to the positive subspace and
$`T-2A=\theta T`$ to the negative subspace. As $`A`$ has weight
zero for the grading, independence gives $`T=0`$.
The regular centralizer theorem for the noncompact summand
gives maximality of the split subspace. Apply Theorem 109.1.
$`\square`$

See [graded conjugation](LanglandsLean/RepresentationTheory/HarishChandra/Parabolics/GradedConjugation.lean),
[the single wall](LanglandsLean/RepresentationTheory/HarishChandra/WeylGroups/SimpleRealWall.lean),
[Theorem 109.1](LanglandsLean/RepresentationTheory/HarishChandra/WeylGroups/MinimalWallFamily.lean)
and [Corollary 109.2](LanglandsLean/RepresentationTheory/HarishChandra/WeylGroups/PresentationChamber.lean).

## 110. The opposite parabolic from a single presentation

**Proposition 110.1.** Suppose that $`P`$ and $`\bar P`$ are
opposite for a grading $`a`$ in their common Levi Lie algebra
$`\mathfrak l`$. Let $`C`$ be a Cartan presentation for $`P`$, with
minimal radical $`\mathfrak u`$ and real split map $`D`$.
Assume the interior positivity of §109. Let $`\theta`$ be a
complex Lie algebra involution fixing the compact Lie algebra
pointwise and satisfying $`\theta D(v)=-D(v)`$ for all $`v`$.
Then $`\bar P`$ has a Cartan presentation for $`-a`$, with the
same abstract root system, base, and subset of the base,
minimal radical $`\theta\mathfrak u`$, and real split map $`-D`$.
Every interior direction positive on $`\mathfrak u`$ for $`D`$
is positive on $`\theta\mathfrak u`$ for $`-D`$.

**Proof.** Regularity of an interior grading and the Iwasawa
decomposition identify the fixed space of $`\theta`$ with the
compact Lie algebra. The Killing form argument for the derived
algebra then shows that $`\theta`$ commutes with every compact
adjoint action. Since $`\theta a=-a`$, the involution preserves
the centralizer of $`a`$. Denote its restriction by $`\phi`$.
It takes the positive eigenspaces of $`\mathrm{ad}(a)`$
onto the negative ones, so the projection along the radical
is transported to the opposite projection by $`\phi`$.

Transport the two Iwasawa decompositions by $`\theta`$ and $`\phi`$,
respectively. Both maps preserve the compact directions and
the relations expressing the prescribed simple reflections.
Composing the inclusion of the semisimple ideal with $`\theta`$
preserves the abstract Cartan and all absolute root values.
Finally, for $`V\in\mathfrak u`$ and $`z\in\mathbb C`$,

$$
 [D(v),V]=zV\quad\Longleftrightarrow\quad
 [-D(v),\theta V]=z\theta V .
$$

This gives the asserted positivity. $`\square`$

See [transport of the presentation](LanglandsLean/RepresentationTheory/HarishChandra/WeylGroups/TransportPresentation.lean)
and [Proposition 110.1](LanglandsLean/RepresentationTheory/HarishChandra/WeylGroups/OppositePresentation.lean).

## 111. Independence of the grading

Let $`\mathfrak t`$ be a Cartan subalgebra of the complex
semisimple ideal of $`\mathfrak g`$. Call an element of
$`\mathfrak t`$ real if all its root values are real.

**Lemma 111.1.** Suppose $`H,Y\in\mathfrak t`$ are real and $`H`$
is dominant for an absolute base $`\Delta`$. Assume that
$`\alpha(H)=0`$ implies $`\alpha(Y)=0`$ for every root $`\alpha`$.
Then every inner automorphism fixing $`H`$ fixes $`Y`$.

**Proof.** Let $`u`$ be such an automorphism and put $`Z=uY`$.
By the root decomposition, $`Y`$ commutes with the full Lie
centralizer of $`H`$. The same is true of $`Z`$. In particular
$`Z`$ normalizes $`\mathfrak t`$ and thus belongs to $`\mathfrak t`$.
It is real since $`\mathrm{ad}\thinspace Z`$ and $`\mathrm{ad}\thinspace Y`$
are conjugate. Each root space for a root vanishing on $`H`$
commutes with $`Z`$, so that root vanishes on $`Z`$ as well.

Choose a real $`c`$ at least as large as both
$`-\alpha(Y)/\alpha(H)`$ and $`-\alpha(Z)/\alpha(H)`$ for every
$`\alpha\in\Delta`$ with $`\alpha(H)>0`$. Then $`cH+Y`$ and $`cH+Z`$
are dominant and conjugate under $`u`$. By uniqueness of the
dominant member of the inner orbit proved in §89 they agree.
Subtracting $`cH`$ proves the assertion. $`\square`$

**Proposition 111.2.** Let $`x,y`$ be points of the same
relatively open face of the positive restricted chamber
with vanishing simple roots $`J`$. Write $`D`$ for the real split map
into $`\mathfrak g`$ in a Cartan presentation. Then the compact
stabilizers of $`D(x)`$ and $`D(y)`$ coincide, including all
components. If a Lie algebra automorphism negates the split
directions, every pair of splittings for this Levi opposite
at $`D(x)`$ is opposite at $`D(y)`$.

**Proof.** On the semisimple ideal the action is inner. The
Cartan lift of $`D(x)`$ is dominant for a compatible absolute base.
Each positive absolute root restricts to a nonnegative sum of
positive restricted roots. Its vanishing at $`D(x)`$ forces its
vanishing on the entire span of the face. The negative roots
satisfy the same implication. Lemma 111.1 now gives the first
assertion, by symmetry.

Every nonzero simultaneous weight of the real split directions
is proportional to a restricted root. Each positive restricted
root is either zero throughout the face or strictly positive
there, according as it belongs to the span of $`J`$ or does not.
Consequently the two centralizers coincide, as do the positive
and the negative sums of eigenspaces. The compact Levi fixes both
gradings. The graph criterion of §93 identifies the two projection
graphs in each orientation and proves opposition. $`\square`$

**Corollary 111.3.** In Theorems 99.1 and 105.3 the initial
grading can be chosen independently of the real inducing weight
$`\xi`$. It suffices that the grading and the Killing dual of
$`\xi`$ lie in the same relatively open face.

**Proof.** For each simple restricted root $`\alpha`$ the inverse
Killing map $`\xi\mapsto x_\xi`$ of §69 satisfies

$$
 2\langle\xi,\alpha^\vee\rangle=d_\alpha\alpha(x_\xi),
 \qquad d_\alpha>0 .
$$

Use the grading $`D(x_\xi)`$ for the construction. Proposition
111.2 preserves opposition and the full compact stabilizer.
The span of the positive directions for the initial parabolic
is the image of the kernel of its Levi projection for either
grading. Thus the minimal radical, split coordinates and inducing
directions of the presentation can be retained. Apply Proposition
111.2 once more to the end chambers of the constructed family.
Their grading can be taken to be the initial grading. $`\square`$

See [Lemma 111.1](LanglandsLean/RepresentationTheory/HarishChandra/WeylGroups/InnerFixedFace.lean),
[the compact stabilizer](LanglandsLean/RepresentationTheory/HarishChandra/WeylGroups/PresentationFixedFace.lean),
[opposition](LanglandsLean/RepresentationTheory/HarishChandra/WeylGroups/PresentationOpposition.lean)
and [Corollary 111.3](LanglandsLean/RepresentationTheory/HarishChandra/WeylGroups/MetricPresentation.lean).

## 112. Construction of the directions for the compact Casimir argument

Let $`U`$ be the real span of the compact directions of a compact
real form in $`\mathfrak g`$. Give the underlying real vector
space of $`\mathfrak g`$ a positive inner product. Write
$`\langle\thinspace,\thinspace\rangle`$ for this product.

**Proposition 112.1.** Let $`W`$ be a real subspace with
$`[U,U]\subset U`$ and $`[U,W]\subset W`$. Let $`H\in W`$ satisfy
$`[H,W]\subset U`$. Suppose that $`D=\mathrm{ad}H`$ is
self-adjoint, that the real compact group acts isometrically
on $`U`$, and that $`\mathrm{ad}Z`$ acts skew-adjointly on
$`W`$ for every $`Z\in U`$. Then there are adapted directions as
in Definition 34.1 defining the same compact real subgroup.
Their differences $`X_i-Z_i`$ have nonnegative real weights
for $`H`$, with zero vectors allowed. The compact directions
transform orthogonally under the whole complex compact group.

**Proof.** The operator $`D`$ interchanges $`U`$ and $`W`$. Choose
an orthonormal basis $`(Z_i)`$ of $`U`$ of eigenvectors of $`D^2`$.
Put $`s_i=\Vert DZ_i\Vert`$. Self-adjointness gives
$`D^2 Z_i=s_i^2 Z_i`$. For $`s_i>0`$ put $`X_i=-DZ_i/s_i`$ and
otherwise put $`X_i=0`$. Then

$$
 DZ_i=-s_i X_i,\qquad DX_i=-s_i Z_i.
$$

The nonzero $`X_i`$ are orthonormal since
$`\langle DZ_i,DZ_j\rangle=s_j^2\langle Z_i,Z_j\rangle`$.
For $`v\in W`$, expanding $`Dv`$ in the compact basis shows that
$`v-\sum_i\langle X_i,v\rangle X_i`$ lies in $`\ker D`$.

Add an orthonormal basis of $`W\cap\ker D\cap H^\perp`$ and the
vector $`X_h=H/\Vert H\Vert`$, interpreted as zero for $`H=0`$. Set
$`Z_i=0`$ and $`s_i=0`$ at all added indices. Since $`\mathrm{im}D`$
is orthogonal to $`\ker D`$, the two families now give the
orthogonal expansions on $`U`$ and $`W`$ respectively. Expand
the brackets using these families. The coefficients

$$
 a_{ijk}=\langle X_k,[Z_i,X_j]\rangle
$$

are skew in the last two indices. For $`H\ne0`$,

$$
 a_{ihk}=\frac{s_k}{\Vert H\Vert}\langle Z_k,Z_i\rangle.
$$

Thus $`a_{ihk}=0`$ for $`i\ne k`$. Each $`a_{ihi}`$ is positive
unless $`Z_i`$ or $`X_i`$ vanishes, when it is zero. For $`H=0`$
every $`X_i`$ at an original compact index vanishes, so the
same conclusion holds. A common positive rescaling of both
families multiplies all coefficients by that scalar. Take
it sufficiently large that $`2a_{ihi}\ge1`$ whenever
$`a_{ihi}>0`$. The equality $`D(X_i-Z_i)=s_i(X_i-Z_i)`$ is
preserved.

The compact directions still span $`U`$ and hence define the
same compact real form by §86. On the real compact group the
matrix on the nonzero compact directions is orthogonal.
Extend it by the identity at the zero indices. Each entry
is the restriction of a regular function. Indeed a real
linear functional $`f`$ is the real part of the complex linear
functional $`v\mapsto f(v)-\mathrm i f(\mathrm i v)`$, and
the restrictions of regular functions are stable under
complex conjugation. The orthogonality equations and the
expansions of the adjoint transforms of the $`Z_i`$ hold on
the dense compact real form, so they hold on the whole
algebraic compact group. $`\square`$

**Lemma 112.2.** Suppose the positive subspace for $`H`$ is
$`\mathfrak n_P+\mathfrak u_M`$, where $`\mathfrak u_M`$ is the
minimal positive radical in the Levi. Assume also that the
centralizer of $`H`$ is contained in $`\mathfrak l`$. Then every
$`X_i-Z_i`$ of Proposition 112.1 belongs to $`\mathfrak p`$ and
its Levi projection normalizes $`\mathfrak u_M`$.

**Proof.** A positive weight vector projects into
$`\mathfrak u_M`$. A zero weight vector lies in $`\mathfrak l`$
and preserves the positive subspace under brackets. Its
bracket with $`\mathfrak u_M`$ therefore lies in the intersection
of that subspace with $`\mathfrak l`$, namely $`\mathfrak u_M`$.
$`\square`$

See [the paired directions](LanglandsLean/RepresentationTheory/HarishChandra/CartanDecomposition/PairedDirections.lean),
[the orthogonal action](LanglandsLean/RepresentationTheory/HarishChandra/JacquetModules/RegularFrameAction.lean),
[Proposition 112.1](LanglandsLean/RepresentationTheory/HarishChandra/CartanDecomposition/AdaptedDirections.lean)
and [Lemma 112.2](LanglandsLean/RepresentationTheory/HarishChandra/Parabolics/NonnegativeProjection.lean).
