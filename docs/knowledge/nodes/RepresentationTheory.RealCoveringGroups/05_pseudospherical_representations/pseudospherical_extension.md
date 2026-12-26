---
id: unitary_shimura.pseudospherical_extension
title: Extension of pseudospherical types to the compact group
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.compact_root_rotation_construction
- unitary_shimura.integrated_root_rotation_periods
- unitary_shimura.periodic_compact_spectrum
- unitary_shimura.pseudospherical_types
- unitary_shimura.pseudospherical_rotation_differential
- unitary_shimura.pseudospherical_restriction_classes
- unitary_shimura.opposite_cocharacter_filtrations
- unitary_shimura.compact_rotation_generation
- unitary_shimura.compact_rotation_product_periods
- unitary_shimura.pseudospherical_endpoint_relations
- unitary_shimura.finite_representation_graph_integration
- unitary_shimura.pseudospherical_quarter_transport
- unitary_shimura.pseudospherical_conditional_compact_extension
- unitary_shimura.strongly_orthogonal_rotations
- unitary_shimura.self_centralizing_compact_root_span
- unitary_shimura.maximal_compact_rotation_subgroup
- unitary_shimura.radial_lie_exponential_differential
- unitary_shimura.compact_adjoint_invariant_form
- unitary_shimura.invariant_form_exponential_surjectivity
- unitary_shimura.central_kernel_in_exponential_subgroup
- unitary_shimura.compact_adjoint_conjugacy
- unitary_shimura.cartan_fixed_cover_rotation_kernel
- unitary_shimura.pseudospherical_cartan_compact_extension
- unitary_shimura.covering_cartan_endpoint_generation
- unitary_shimura.compact_cover_connectedness
- unitary_shimura.normalized_algebraic_root_family
- unitary_shimura.normalized_family_on_split_cartan
- unitary_shimura.pseudospherical_extension_on_split_cartan
- unitary_shimura.real_lie_simplicity
- unitary_shimura.cocharacter_conjugation
- unitary_shimura.projected_cartan_sign_generation
- unitary_shimura.compact_positive_root_basis
- unitary_shimura.pseudospherical_linear_action
- unitary_shimura.pseudospherical_quarter_equivariance
- unitary_shimura.long_root_compact_adjoint
- unitary_shimura.bounded_root_compact_adjoint
- unitary_shimura.quartic_compact_adjoint
- unitary_shimura.g2_compact_root_string
- unitary_shimura.smooth_cover_product_factors
- unitary_shimura.pseudospherical_weyl_invariance
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Proposition 5.2, pp. 716-718
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedFamilyOnSplitCartan
  declarations:
  - Langlands.RealCoveringGroups.exists_original_pseudospherical_compact_extension
generality:
  reviewed: true
  prompt: Does the declaration give same-space uniqueness and the actual restriction bijection for the given Borel and cover?
  verdict: The original statement includes every pseudospherical type, and the compatible split torus is constructed from the original hypotheses.
verification:
  alignment: aligned
---

# Extension of pseudospherical types to the compact group

**Source in ABPTV.** [Proposition 5.2](https://doi.org/10.1090/S0894-0347-06-00530-3), pp. 716–718.

**Proposition ([ABPTV, Proposition 5.2](https://doi.org/10.1090/S0894-0347-06-00530-3)).** Suppose that $`G`$ is the split real form of a simple simply connected algebraic group and that $`\widetilde G`$ is its connected nontrivial double cover. Let $`\widetilde M`$ and $`\widetilde K`$ be the inverse images of the compact Cartan subgroup and the maximal compact subgroup, respectively, as in [[node:unitary_shimura.notation|the notation of the paper]]. Then every irreducible pseudospherical representation $`(\widetilde\delta,V)`$ of $`\widetilde M`$ extends to a unique irreducible pseudospherical representation $`(\mu,V)`$ of $`\widetilde K`$ with $`\mu|_{\widetilde M}=\widetilde\delta`$. Restriction and extension give mutually inverse bijections on isomorphism classes.

**Proof.** Let $`\mathbf B`$ be the prescribed real Borel, let $`\theta`$ be the Cartan involution, and put $`\mathfrak b=\mathrm{Lie}(\mathbf B)(\mathbb R)`$ and $`\tau=d\theta`$. A geometrically maximal split torus exists by splitness. Its real differential is a split Cartan subalgebra. A regular element of this subalgebra determines a solvable subgroup with the corresponding nonnegative root-space Lie algebra $`\mathfrak b_0`$. Write $`U`$ for the compact real form of $`\mathbf G(\mathbb C)`$ and let $`C`$ be its projective orbit of the line $`\bigwedge^{\dim\mathfrak b_0}\mathfrak b_{0,\mathbb C}`$ in the corresponding exterior power of $`\mathfrak g_{\mathbb C}`$.

Write $`\kappa`$ for compact conjugation and $`Q`$ for the complex Killing form. The $`Q`$-orthogonal of $`\mathfrak b_{0,\mathbb C}`$ is its positive root sum. The orthogonal for the positive Hermitian form $`-Q(X,\kappa Y)`$ is therefore contained in $`\kappa(\mathfrak b_{0,\mathbb C})`$. Consequently $`\mathfrak b_{0,\mathbb C}+\kappa(\mathfrak b_{0,\mathbb C})=\mathfrak g_{\mathbb C}`$. Writing $`Y+\kappa Z=(Y-Z)+(Z+\kappa Z)`$ in this sum shows that $`\mathfrak b_{0,\mathbb C}`$ and the fixed real Lie algebra of $`\kappa`$ span $`\mathfrak g_{\mathbb C}`$ over $`\mathbb R`$.

The infinitesimal action of any $`X\in\mathfrak b_{\mathbb C}`$ on $`C`$ is therefore tangent to $`C`$. Indeed, at a translate of the exterior line by $`u\in U`$, decompose $`\mathrm{Ad}(u^{-1})X`$ into a compact tangent vector and an element of $`\mathfrak b_{0,\mathbb C}`$. The latter preserves the line. Thus the complex exponential of each $`X`$ preserves the compact orbit $`C`$. By Lie's theorem the exterior representation of $`\mathfrak b_{\mathbb C}`$ has a full invariant flag. Let $`F`$ be the first member of this flag whose projectivization meets $`C`$, and let $`F'`$ be its predecessor. The compact intersection $`C\cap\mathbb P(F)`$ lies in the affine chart $`\mathbb P(F)\setminus\mathbb P(F')`$. For a point of this intersection, the orbit under $`\exp(zX)`$, $`z\in\mathbb C`$, is entire in the chart and has bounded coordinates. Liouville's theorem gives constancy. Hence $`\mathfrak b_{\mathbb C}`$ fixes a point of $`C`$. The standard Borel Lie algebra is self-normalizing, so $`\mathfrak b_{\mathbb C}`$ is contained in its compact conjugate. The prescribed Borel is connected, so the Lie inclusion gives inclusion in the conjugate of the standard solvable subgroup. Algebraic Borel maximality yields equality.

Put $`W=\mathfrak b_{\mathbb C}`$ and let $`s`$ be the complexification of $`\tau`$. The $`Q`$-orthogonal of $`W`$ is the nilpotent radical $`\mathfrak n`$ of $`W`$. Since $`\kappa=sc`$ for conjugation $`c`$ over the split real form, the Hermitian orthogonal of $`W`$ is $`s\mathfrak n\subset sW`$. It follows that $`W+sW=\mathfrak g_{\mathbb C}`$. The Hermitian orthogonal of $`sW`$ is $`\mathfrak n`$, so $`W\cap sW`$ meets $`\mathfrak n`$ trivially. Its dimension is the rank, and consequently it complements $`\mathfrak n`$ in $`W`$.

Let $`\mathfrak a=\mathfrak b\cap\tau(\mathfrak b)`$. The subalgebra $`\mathfrak a`$ is solvable and stable under $`\tau`$. In a faithful representation with $`\tau`$ acting by negative transpose, its complexification is closed under Hermitian transpose. The invariant flag given by Lie's theorem splits into invariant orthogonal lines, which proves abelianness. Choose an element of $`\mathfrak a_{\mathbb C}`$ whose image in $`W/\mathfrak n`$ has regular Cartan component. In the root-height filtration its adjoint action has the same diagonal as that Cartan component. Its kernel thus has dimension at most the rank, and it contains $`\mathfrak a_{\mathbb C}`$. This gives $`Z_{\mathfrak g}(\mathfrak a)=\mathfrak a`$. Moreover, projection onto the $`(-1)`$-eigenspace of $`\tau`$ maps $`\mathfrak b`$ onto that eigenspace by the sum equality. The signature of the Killing form, computed using the split root decomposition, gives equality of dimensions. Hence this projection is an isomorphism and $`\tau`$ acts by $`-1`$ on the stable subalgebra $`\mathfrak a`$.

In a faithful algebraic representation in which $`\tau`$ acts by negative transpose, the image of $`\mathfrak a`$ consists of commuting real symmetric matrices. Simultaneous diagonalization and the Zariski closure of their exponential lines give a split torus $`\mathbf T\subseteq\mathbf B`$ with real differential $`\mathfrak a`$. The self-centralizing differential gives geometric maximality. The real points of $`\mathbf T`$ are stable under $`\theta`$. The comparison with the opposite cocharacter filtration therefore gives $`\mathbf T(\mathbb R)=\mathbf B(\mathbb R)\cap\theta(\mathbf B(\mathbb R))`$.

Geometric almost-simplicity gives simplicity of the real Lie algebra. The [[node:unitary_shimura.pseudospherical_extension_on_split_cartan|extension theorem on the original split Cartan]] now applies. Its normalized root endpoints generate the actual covering compact Cartan. The prescribed infinitesimal operators satisfy the compact bracket identities, and their integration descends through the covering kernel by the rotation period identities. The descended action restricts to the given action on $`V`$ and is irreducible. The endpoint operators determine the infinitesimal action and hence the extension, since $`\widetilde K`$ is connected. The theorem identifies restriction on each representative, which proves the asserted bijection. $`\square`$
