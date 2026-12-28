---
id: unitary_shimura.highest_weight_level
title: Highest-weight characterization of the level of a compact type
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.original_reductive_highest_weight
- unitary_shimura.highest_weight_spectral_comparison
- unitary_shimura.adjoint_differential_spectra
- unitary_shimura.finite_representation_lie_differential
- unitary_shimura.finite_representation_cartan_weights
- unitary_shimura.compact_cartan_pullback
- unitary_shimura.covered_cartan_weight_comparison
- unitary_shimura.covered_fixed_cartan
- unitary_shimura.highest_weight_lowering
- unitary_shimura.finite_representation_irreducibility
- unitary_shimura.highest_weight_vector
- unitary_shimura.highest_weight_vector_existence
- unitary_shimura.finite_representation_highest_weight
- unitary_shimura.compact_fixed_cartan
- unitary_shimura.positive_root_subalgebras
- unitary_shimura.root_triangular_decomposition
- unitary_shimura.positive_root_highest_weight
- unitary_shimura.compact_cartan_root_spaces
- unitary_shimura.cartan_root_negation
- unitary_shimura.compact_root_highest_weight
- unitary_shimura.cartan_weight_conjugacy
- unitary_shimura.finite_orbit_dominance
- unitary_shimura.cartan_normalizer_action
- unitary_shimura.normalizer_highest_weight_bounds
- unitary_shimura.compact_cartan_root_reality
- unitary_shimura.compact_root_triple
- unitary_shimura.compact_root_reflection
- unitary_shimura.fundamental_cartan_normalizer
- unitary_shimura.compact_normalizer_ambient_cartan
- unitary_shimura.compact_short_coroot_of_cayley
- unitary_shimura.compact_short_coroot_at_fundamental_cartan
- unitary_shimura.normalized_generators_weyl_transport
- unitary_shimura.short_generator_at_fundamental_cartan
- unitary_shimura.g2_noncompact_coroot_conjugacy
- unitary_shimura.compact_imaginary_root_reflections
- unitary_shimura.noncompact_coroot_difference
- unitary_shimura.spanning_strongly_orthogonal_roots
- unitary_shimura.standard_long_root_families
- unitary_shimura.odd_type_b_generator_conjugacy
- root_data.short_root_differences_type_b
- unitary_shimura.self_centralizing_compact_root_span
- unitary_shimura.linear_pseudospherical_criteria
- unitary_shimura.compact_root_rotation_construction
- unitary_shimura.periodic_compact_spectrum
- unitary_shimura.compact_type_level
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 4.18 and its proof, p. 714
generality:
  reviewed: true
  prompt: Does the highest-weight convention include possibly disconnected compact groups and retain the original normalized generators?
  verdict: Highest weights are taken on an irreducible constituent of the restriction to the identity component. The imaginary-root set is defined component by component, with strictly shorter roots distinguished from long roots. The comparison in both directions uses the original normalized generators up to sign, which suffices for the original absolute spectral bound.
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactTypeHighestWeight
  declarations:
    - Langlands.RealCoveringGroups.exists_original_compact_type_highestWeight_level
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Highest-weight characterization of the level of a compact type

**Source.** [ABPTV, Lemma 4.18](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 714.

**Definitions.** Let $`G=\mathbf G(\mathbb R)`$ for a connected split reductive real algebraic group $`\mathbf G`$, let $`\theta`$ be a Cartan involution, and let $`p:\widetilde G\to G`$ be a central double cover. Put $`K=G^\theta`$ and $`\widetilde K=p^{-1}(K)`$, and identify the Lie algebras of the cover and the original group by $`dp_1`$. Write $`\mathfrak g=\mathfrak k\oplus\mathfrak p`$ for the eigenspace decomposition of $`d\theta_1`$, with eigenvalues $`1`$ and $`-1`$, respectively. Let $`A`$ be the prescribed split Cartan subgroup with Lie algebra $`\mathfrak a\subseteq\mathfrak p`$. For each split root $`\alpha`$, write $`(X_\alpha,Y_\alpha,H_\alpha)`$ for the normalized triple of [[node:unitary_shimura.compact_root_rotation_construction|Theorem II]], so that $`H_\alpha=\alpha^\vee`$, $`Y_\alpha=-\theta X_\alpha`$, and $`Z_\alpha=X_\alpha-Y_\alpha`$. Here and below $`\theta`$ also denotes the involution on the Lie algebra and its complexification.

Choose a maximal torus $`T^0`$ of $`\widetilde K^0`$ and put $`\mathfrak t=\mathrm{Lie}(T^0)`$. A fundamental $`\theta`$-stable Cartan subalgebra is a $`\theta`$-stable Cartan subalgebra $`\mathfrak h_f=\mathfrak t\oplus\mathfrak a_f`$ of $`\mathfrak g`$, where $`\mathfrak a_f\subseteq\mathfrak p`$. A root $`\beta`$ of $`(\mathfrak g_{\mathbb C},\mathfrak h_{f,\mathbb C})`$ is imaginary if it vanishes on $`\mathfrak a_f`$. Such a root is compact if its root space lies in $`\mathfrak k_{\mathbb C}`$, and noncompact if its root space lies in $`\mathfrak p_{\mathbb C}`$. Its coroot is denoted by $`\beta^\vee`$; for an imaginary root it belongs to $`i\mathfrak t`$.

Measure root lengths using a Weyl-invariant Euclidean form on each irreducible component. Call a root long if its length is maximal and short if its length is strictly smaller than the maximal length in that component. Thus a simply laced component has no short roots in this convention. Define $`\mathcal C`$ component by component by

$$
\mathcal C=
\begin{cases}
\lbrace\beta:\beta\text{ is noncompact imaginary}\rbrace,
  &\text{in a component of type }B_{2n+1}\text{ or }G_2,\\
\lbrace\beta:\beta\text{ is noncompact long imaginary or compact short imaginary}\rbrace,
  &\text{in every other component}.
\end{cases}
$$

The set for a reductive group is the union of these sets for its irreducible components. Both signs of each indicated root are included.

Let $`\mu`$ be a smooth irreducible finite-dimensional complex representation of the compact group $`\widetilde K`$. Choose an irreducible constituent $`\sigma`$ of $`\mu|_{\widetilde K^0}`$ and positive roots for $`(\mathfrak k_{\mathbb C},\mathfrak t_{\mathbb C})`$. Let $`\lambda\in(i\mathfrak t)^*`$ be the highest weight of $`\sigma`$. Extend representation differentials complex linearly. For $`k\geq0`$, the representation $`\mu`$ has [[node:unitary_shimura.compact_type_level|level at most $`k`$]] if $`|\gamma|\leq k`$ for every split root $`\alpha`$ and every eigenvalue $`\gamma`$ of $`d\mu(iZ_\alpha)`$.

**Theorem (ABPTV 4.18, with the identity-component convention).** For every $`k\geq0`$, the representation $`\mu`$ has level at most $`k`$ if and only if

$$
\langle\lambda,\beta^\vee\rangle\leq k
\qquad\text{for every }\beta\in\mathcal C.
$$

For every $`\beta\in\mathcal C`$, the pairing belongs to $`\tfrac12\mathbb Z`$. The criterion is independent of the choice of the constituent $`\sigma`$.

## Proof

**Lemma (Split rank two).** In a split simple real Lie algebra of type $`B_2=C_2`$, let $`\mathfrak k'`$ be the fixed subalgebra of a Cartan involution and let $`\mathfrak t'`$ be a maximal abelian subalgebra of $`\mathfrak k'`$. The compact roots relative to $`\mathfrak t'_{\mathbb C}`$ comprise one pair of opposite short roots. The imaginary multiple of every normalized split short-root generator is conjugate, up to sign, to the coroot of either member of this pair under the group generated by $`\exp(\mathrm{ad}Y)`$ for $`Y\in\mathfrak k'`$.

**Proof.** Use the split realization $`\mathfrak{sp}_4(\mathbb R)`$ with the Cartan involution given by negative transpose. The standard conjugacy theorems for Cartan involutions and maximal abelian subspaces of their $`-1`$ eigenspaces permit the split Cartan to be taken diagonal. The split root Weyl group is realized by the compact rotations at angle $`\pi/2`$. Indeed, in each root triple the rotation interchanges the two diagonal entries of $`\mathrm{diag}(1,-1)`$ and centralizes the kernel of the root in the split Cartan. The Weyl group is transitive on short roots. Since a normalized triple for a fixed split root is unique up to simultaneous sign on its two root vectors, it suffices to consider the short root given by the difference of the first two diagonal coordinates.

Its rank-one homomorphism is $`X\mapsto\mathrm{diag}(X,-X^{\mathsf T})`$ for $`X\in\mathfrak{sl}_2(\mathbb R)`$. The compact generator is $`\mathrm{diag}(J,J)`$, where $`J=E_{12}-E_{21}`$ and $`E_{ij}`$ denotes a matrix unit. The compact subalgebra identifies with $`\mathfrak u(2)`$ through its action on $`\mathbb R^4=\mathbb C^2`$, and the generator corresponds to $`J`$. In $`\mathfrak u(2)`$ take the diagonal maximal abelian subalgebra. On its complexification write $`e_1,e_2`$ for the two diagonal coordinates. The defining complex symplectic representation has weights $`\pm e_1,\pm e_2`$, since the complexification of the real action is the sum of the defining $`\mathfrak{gl}_2(\mathbb C)`$ representation and its dual. Its symmetric square is the adjoint representation of $`\mathfrak{sp}_4(\mathbb C)`$, so the ambient roots are $`\pm 2e_j`$ and $`\pm e_1\pm e_2`$. The compact roots are exactly $`\pm(e_1-e_2)`$, with ambient coroots $`\pm H`$ for $`H=\mathrm{diag}(1,-1)`$.

The columns of

$$
U=\frac12\begin{pmatrix}1+i&1+i\\1-i&-1+i\end{pmatrix}
$$

are orthonormal eigenvectors of $`J`$ with respective eigenvalues $`-i`$ and $`i`$. Thus $`iJ=UHU^{-1}`$. The group $`\mathrm{U}(2)`$ is connected and conjugates all maximal abelian subalgebras of $`\mathfrak u(2)`$. This proves the assertion for every $`\mathfrak t'`$. $`\square`$

**Lemma (Comparison of normalized generators and imaginary coroots).** For every split root $`\alpha`$, the element $`iZ_\alpha`$ is conjugate under $`\widetilde K^0`$, up to sign, to $`\beta^\vee`$ for some $`\beta\in\mathcal C`$. Conversely, for every $`\beta\in\mathcal C`$, the coroot $`\beta^\vee`$ is conjugate under $`\widetilde K^0`$, up to sign, to $`iZ_\alpha`$ for some split root $`\alpha`$.

**Proof.** The adjoint actions of $`\widetilde K^0`$ and $`K^0`$ have the same image because $`p`$ maps $`\widetilde K^0`$ onto $`K^0`$. The centralizer of $`\mathfrak t`$ in $`\mathfrak g`$ is $`\mathfrak h_f`$. Indeed, if a root $`\delta`$ of $`\mathfrak h_{f,\mathbb C}`$ vanishes on $`\mathfrak t`$, then $`\theta\delta=-\delta`$. For a nonzero vector $`E`$ in the $`\delta`$-root space, $`E+\theta E`$ would be a nonzero element of $`\mathfrak k_{\mathbb C}`$ centralizing $`\mathfrak t_{\mathbb C}`$ and lying outside $`\mathfrak t_{\mathbb C}`$. This contradicts maximality of $`\mathfrak t`$ in $`\mathfrak k`$. It follows that conjugacy of maximal tori in $`K^0`$ identifies any two fundamental Cartan subalgebras, preserving coroots, lengths, and compactness of imaginary roots. In particular, the compact Weyl group preserves $`\mathcal C`$.

The split center lies in $`\mathfrak a\subseteq\mathfrak p`$. The involution preserves each simple ideal, since distinct simple ideals are orthogonal for the Killing form $`B`$ and $`-B(X,\theta X)>0`$ for every nonzero $`X`$ in the derived algebra. The projections of $`\mathfrak t`$ to the fixed subalgebras of the simple ideals are abelian, and maximality implies that $`\mathfrak t`$ is their direct sum. The comparison can thus be made separately in the split simple ideals, whose connected compact adjoint actions are generated by exponentials of their compact subalgebras. In each ideal the split Weyl group is represented in $`K^0`$ by the rank-one rotations at angle $`\pi/2`$, as in the preceding lemma. These representatives carry normalized triples to normalized triples. By sign uniqueness, it suffices in the forward direction to find one split root of each length whose generator is conjugate to a coroot in $`\mathcal C`$.

Choose a long split root as the first root in the proof of the [[node:unitary_shimura.self_centralizing_compact_root_span|compact centralizer theorem]]. The induction there gives a strongly orthogonal family containing that root whose compact generators span a maximal abelian subalgebra of $`\mathfrak k`$. Here strong orthogonality means that distinct roots are neither opposite nor have a sum or difference that is a root. By [[node:unitary_shimura.highest_weight_spectral_comparison|simultaneous Cayley conjugation]], this family gives a fundamental Cartan, and the imaginary multiple of the generator of each member is the coroot of its transported noncompact imaginary root. In particular, this proves the forward assertion for long roots.

For the converse, let $`\beta`$ be any noncompact long imaginary root and write $`H=\beta^\vee`$. Write $`\overline{E}`$ for conjugation in $`\mathfrak g_{\mathbb C}`$ with respect to $`\mathfrak g`$. If $`E`$ is a nonzero $`\beta`$-root vector, then $`\overline E`$ belongs to the $`(-\beta)`$-root space, since $`\beta`$ is imaginary on the real Cartan. The bracket $`[E,\overline E]`$ is a positive real multiple of $`H`$. Indeed, using the complex bilinear extension of $`B`$,

$$
B([E,\overline E],H)=2B(E,\overline E)>0,\qquad B(H,H)>0.
$$

The first positivity holds because $`E\in\mathfrak p_{\mathbb C}`$ and $`B`$ is positive definite on $`\mathfrak p`$ in the simple ideal. The second holds because $`H\in i\mathfrak t`$ and $`B`$ is negative definite on $`\mathfrak k`$. Rescale $`E`$ by a positive real number so that $`[E,\overline E]=H`$. Put

$$
A_0=E+\overline E,\qquad B_0=i(E-\overline E),\qquad Z=-iH.
$$

Then $`A_0,B_0\in\mathfrak p`$ and $`Z\in\mathfrak k`$. The three brackets are $`[A_0,B_0]=2Z`$, $`[A_0,Z]=2B_0`$, and $`[Z,B_0]=2A_0`$. Thus $`X=(B_0+Z)/2`$ and $`Y=(B_0-Z)/2`$ satisfy

$$
[A_0,X]=2X,\qquad [A_0,Y]=-2Y,\qquad [X,Y]=A_0,\qquad
\theta X=-Y,\qquad i(X-Y)=H.
$$

The triple $`(-iE,i\overline E,H)`$ satisfies the hypotheses of the [[node:unitary_shimura.highest_weight_spectral_comparison|rank-one Cayley conjugation]]. The adjoint actions of its root vectors are nilpotent by the root space decomposition. The resulting automorphism of $`\mathfrak g_{\mathbb C}`$ sends $`H`$ to $`i(-iE-i\overline E)=A_0`$.

The eigenspaces of $`\mathrm{ad}H`$ for $`2`$ and $`-2`$ are one-dimensional. In fact, for an ambient root $`\delta`$, the equality $`|\delta(H)|=2`$ gives $`|(\delta,\beta)|=(\beta,\beta)`$ in the Euclidean root space. Since $`\beta`$ is long, equality in the Cauchy–Schwarz inequality forces $`\delta=\pm\beta`$. Hence the eigenspaces of $`\mathrm{ad}A_0`$ for $`2`$ and $`-2`$ are also one-dimensional, spanned by $`X`$ and $`Y`$. Choose a maximal abelian subspace of $`\mathfrak p`$ containing $`A_0`$. Its adjoint action preserves each of these lines because it commutes with $`\mathrm{ad}A_0`$. By the conjugacy theorem for maximal abelian subspaces of $`\mathfrak p`$, this subspace is a split Cartan and is $`K^0`$-conjugate to the original split Cartan. The lines of $`X`$ and $`Y`$ are opposite root spaces for it, and $`[X,Y]=A_0`$ identifies the canonical coroot. Transporting the triple to the original split Cartan proves the converse for $`\beta`$ by sign uniqueness.

For the short roots, consider the following families in the split root systems with two root lengths. In the classical types and $`F_4`$, the $`e_j`$ are the standard orthonormal coordinate vectors in the Euclidean root space. In $`G_2`$, $`u`$ is a long root and $`v`$ is a short root orthogonal to $`u`$. For instance, one may take $`u=3v+2b`$ for simple roots $`v`$ short and $`b`$ long.

| Type | Strongly orthogonal family |
| --- | --- |
| $`B_{2n}`$ | $`e_{2j-1}+e_{2j},\space e_{2j-1}-e_{2j}`$ for $`1\leq j\leq n`$ |
| $`B_{2n+1}`$ | $`e_{2j-1}+e_{2j},\space e_{2j-1}-e_{2j}`$ for $`1\leq j\leq n`$, and $`e_{2n+1}`$ |
| $`C_n`$ | $`2e_j`$ for $`1\leq j\leq n`$ |
| $`F_4`$ | $`e_1+e_2,\space e_1-e_2,\space e_3+e_4,\space e_3-e_4`$ |
| $`G_2`$ | $`u,v`$ |

Each displayed family is orthogonal, and at least one root in each pair is long. Thus every sum or difference of two distinct members has length greater than that of a long root. Each family has cardinality equal to the rank, so its simultaneous Cayley transform gives a compact Cartan. We retain the split root labels on the transported roots. All family members are noncompact imaginary in the transported Cartan. At this Cartan, the reflection in a compact root is realized by the compact Weyl group, since the opposite compact root spaces give the same coroot in the compact and ambient Lie algebras.

In type $`B_{2n+1}`$, the short root $`v=e_{2n+1}`$ gives the forward assertion. If another short root $`e_i`$ is noncompact, then $`e_i-v`$ is a compact long root. Indeed, $`\theta`$ acts by $`-1`$ on both the $`e_i`$ and $`-v`$ root spaces, and their bracket spans the $`(e_i-v)`$-root space. The reflection in the compact root $`e_i-v`$ sends $`v`$ to $`e_i`$. Since this reflection is realized by the compact Weyl group, the converse follows for all noncompact short roots, including their negatives.

In type $`G_2`$, $`v`$ again gives the forward assertion. There are four compact roots. Indeed, $`\dim\mathfrak k=6`$ because each of the six opposite pairs of split roots contributes one fixed direction, and the compact Cartan has dimension two. At most one pair of opposite short roots is compact. Otherwise the reflections in two nonparallel compact short roots would force all six short roots to be compact, since the short roots form a root system of type $`A_2`$. This would contradict the noncompactness of $`v`$. The same argument for long roots, using $`u`$, gives at most one pair of opposite compact long roots. There is therefore one pair of each length. If $`\delta`$ is a compact long root, it is neither parallel nor orthogonal to $`v`$, since the only long roots orthogonal to $`v`$ are $`\pm u`$. Thus $`\pm v`$ and $`\pm s_\delta v`$ are four distinct noncompact short roots. They exhaust the noncompact short roots, proving the converse.

In each of types $`B_{2n}`$, $`C_n`$, and $`F_4`$, every short root is $`(u+v)/2`$ for distinct signed members $`u,v`$ of the displayed family. For $`B_{2n}`$ this follows by taking the half-sum or half-difference of the two long roots on the corresponding coordinate pair. For $`C_n`$ it follows from the expression $`\pm e_i\pm e_j=(\pm 2e_i\pm 2e_j)/2`$ for $`i\ne j`$. In $`F_4`$, the short coordinate roots are obtained as in $`B_{2n}`$, and a short root of the form $`\tfrac12\sum_{j=1}^4\varepsilon_j e_j`$, with $`\varepsilon_j\in\lbrace1,-1\rbrace`$, is the half-sum of the two signed long roots on the first and second coordinate pairs.

The roots in the plane of $`u,v`$ constitute a closed subsystem of type $`B_2=C_2`$. Indeed, they contain $`\pm u,\pm v`$ and the four short roots $`\pm(u\pm v)/2`$, and the two ambient root lengths have squared ratio $`2`$, so the rank-two classification gives precisely these eight roots. The corresponding split simple subalgebra is the sum of the coroot span of $`u,v`$ and the root spaces in the plane. It is $`\theta`$-stable, with the restricted Cartan involution. The Cayley transformations for $`u,v`$ preserve this subalgebra and transport its split Cartan to a compact Cartan. Every other member of the displayed family has a rank-one subalgebra commuting with the plane subalgebra. Its root is long and orthogonal to the plane, so adding or subtracting any root in the plane gives a vector longer than a long root. The simultaneous Cayley transform therefore gives the same compactness signs and coroots on the plane as the rank-two transform alone.

By the rank-two lemma, the compact short roots in each such plane have coroots conjugate up to sign to normalized split short-root generators within the plane subalgebra. The connected compact adjoint action of that subalgebra is realized in $`K^0`$ by exponentials. This proves the converse for every prescribed compact short root. It also proves the forward assertion, since in each of the three types at least one such plane exists and contains a compact short root after transport. The Weyl-group transitivity and fundamental Cartan conjugacy established above complete the proof. $`\square`$

### Conclusion of the proof

By the comparison lemma, the absolute spectral bounds for $`d\sigma(iZ_\alpha)`$ over all split roots are equivalent to those for $`d\sigma(\beta^\vee)`$ over all $`\beta\in\mathcal C`$. On a weight space of weight $`\xi`$, the latter operator acts by $`\langle\xi,\beta^\vee\rangle`$.

Write $`W_K=N_{\widetilde K^0}(T^0)/T^0`$ for the compact Weyl group. The set $`\mathcal C`$ is invariant under $`W_K`$ and under negation. For any $`\beta\in\mathcal C`$, choose $`w\in W_K`$ such that $`w\beta^\vee`$ lies in the closed dominant chamber for the compact positive roots. Every weight $`\xi`$ of $`\sigma`$ is of the form $`\lambda-\sum_j n_j\delta_j`$, where the $`n_j`$ are nonnegative integers and the $`\delta_j`$ are positive compact roots. Consequently

$$
\langle\xi,w\beta^\vee\rangle
\leq\langle\lambda,w\beta^\vee\rangle.
$$

The weights are $`W_K`$-invariant. Thus the highest-weight inequalities imply $`\langle\xi,\beta^\vee\rangle\leq k`$ for every weight $`\xi`$ and $`\beta\in\mathcal C`$. Applying this to $`-\beta`$ gives the lower bound $`-k`$. Conversely, $`\lambda`$ is a weight, so each highest-weight inequality follows from the absolute spectral bound.

Put $`\widetilde M=p^{-1}(A\cap G^\theta)`$, where $`A`$ is the original split Cartan. By the [[node:unitary_shimura.linear_pseudospherical_criteria|compact component comparison]], one has $`\widetilde K=\widetilde M\widetilde K^0`$. For $`m\in\widetilde M`$, the adjoint action on $`Z_\alpha`$ is multiplication by the root value $`\alpha(p(m))\in\lbrace1,-1\rbrace`$. The action of $`m`$ on the representation therefore conjugates $`d\mu(iZ_\alpha)`$ to itself or its negative. The restriction of this operator to any $`\widetilde K^0`$-constituent is diagonalizable by periodicity of the normalized root rotation. The [[node:unitary_shimura.highest_weight_spectral_comparison|spectral comparison for signed translates]] now gives the same absolute spectral bound on every constituent as on $`\mu`$. This proves the asserted independence.

Finally, each $`\beta^\vee`$ is conjugate to $`\pm iZ_\alpha`$ for some split root $`\alpha`$. The [[node:unitary_shimura.periodic_compact_spectrum|periodic spectral theorem]] puts the eigenvalues of $`d\sigma(iZ_\alpha)`$ in $`\tfrac12\mathbb Z`$. This set is stable under negation, so it contains $`\langle\lambda,\beta^\vee\rangle`$. $`\square`$

**Formal proof status.** The complete original-cover target is verified in
`OriginalCompactTypeHighestWeight.lean`. It retains the original normalized
families, the literal componentwise coroot test set with strict shortness and
both exceptional cases, every prescribed compact positive base, every
irreducible identity-component constituent, and half-integrality. The original
public type was checked independently at six distinct universe parameters;
the private Cartan-bracket lemma has its original type and universe. Both
completed declarations depend only on `propext`, `Classical.choice` and
`Quot.sound`. The exact accepted source and object were integrated on
2026-11-10. The fixed 193-declaration source-acceptance cohort is complete.
This is distinct from the unfinished local-isomorphism work in [Lemma 4.20](https://doi.org/10.1090/S0894-0347-06-00530-3).

The verification record is
`docs/knowledge/reviews/highest_weight_level_verified_2026-11-10.md`.
