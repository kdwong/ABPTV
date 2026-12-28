---
id: unitary_shimura.associated_linear_group
title: The Associated Split Linear Group
kind: definition
status: formalized
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.notation
- unitary_shimura.lattice_radical
- unitary_shimura.associated_root_datum_and_cartan_image
- unitary_shimura.algebraic_coroot_differential
- unitary_shimura.metaplectic_roots
- reductive_groups.geometric_almost_simple_definition
- reductive_groups.split_maximal_torus_definition
- root_data.classification_of_split_reductive_groups
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.AssociatedSplitLinearGroup
  declarations:
  - Langlands.RealCoveringGroups.SplitRealRootDatum
  - Langlands.RealCoveringGroups.SplitRealRootDatum.exists_torusHom
  - Langlands.RealCoveringGroups.IsAssociatedSplitLinearGroup
  - Langlands.RealCoveringGroups.isAssociatedSplitLinearGroup_iff_of_retained
  - Langlands.RealCoveringGroups.isAssociatedSplitLinearGroup_iff_of_dual
  - Langlands.RealCoveringGroups.associatedSplitLinearGroup
  - Langlands.RealCoveringGroups.associatedSplitMaximalTorus
  - Langlands.RealCoveringGroups.isAssociatedSplitLinearGroup_associatedSplitLinearGroup
  - Langlands.RealCoveringGroups.exists_associatedTorusHom_of_retained
  - Langlands.RealCoveringGroups.exists_associatedTorusHom_of_dual
verification:
  definition: accepted
  proof: accepted
  alignment: pending
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Definitions 1.6-1.7, pp. 704-705; equations (3.4)-(3.9), pp. 707-708;
      Definition 6.1, equation (6.2), and Lemma 6.3, pp. 719-720
generality:
  reviewed: true
  prompt: "Does the construction retain the actual cocharacter lattice and the distinction between root lengths?"
  verdict: "Both the root system and the integral cocharacter lattice are specified. The type G2 convention and the symplectic identity normalization are explicit."
tags:
- unitary-shimura
- abptv
---

# The Associated Split Linear Group

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Definitions 1.6-1.7, pp. 704-705; equations (3.4)-(3.9), pp. 707-708; [Definition 6.1](https://doi.org/10.1090/S0894-0347-06-00530-3), equation (6.2), and [Lemma 6.3](https://doi.org/10.1090/S0894-0347-06-00530-3), pp. 719-720. This entry collects the construction of the associated split linear group, its lattice, and the torus comparison from these passages.

Retain the [[node:unitary_shimura.notation|split simple simply connected group]] $`G`$ and its nontrivial double cover. Write $`\Delta\subseteq\mathfrak a^*`$ for its root system, $`R`$ for the root lattice, $`R^\vee`$ for the coroot lattice, and $`P=\mathrm{Hom}_{\mathbb Z}(R^\vee,\mathbb Z)`$ for the weight lattice. Write

$$
P^\vee=\lbrace x\in\mathfrak a:\langle\alpha,x\rangle\in\mathbb Z
\text{ for every }\alpha\in\Delta\rbrace
$$

for the coweight lattice. All lattices below are viewed in their rational spans.

**Definition.** Normalize the invariant positive definite form on
$`R^\vee\otimes\mathbb Q`$ so that a coroot belonging to a long root has squared length $`2`$. Its dual form on the root space gives squared length $`2`$ to a long root. Let

$$
\Gamma:P\otimes\mathbb Q\longrightarrow R^\vee\otimes\mathbb Q
$$

be the unique isomorphism satisfying

$$
\langle\lambda,x\rangle=(\Gamma\lambda,x)
\qquad(\lambda\in P\otimes\mathbb Q,\space x\in R^\vee\otimes\mathbb Q).
$$

If the roots have two lengths, let $`c\in\lbrace2,3\rbrace`$ be the ratio of long to short squared root lengths. Put $`t(\alpha)=1`$ for long roots and $`t(\alpha)=c`$ for short roots; put $`t(\alpha)=1`$ for every root in the simply laced case. Then

$$
\Gamma(\alpha)=t(\alpha)^{-1}\alpha^\vee.
$$

Indeed, the defining equation of $`\Gamma`$, applied to the root-coroot pairing, determines this scalar. The map $`\Gamma`$ is Weyl equivariant.

**Definition ([ABPTV, Definition 6.1](https://doi.org/10.1090/S0894-0347-06-00530-3)).** Define a root system $`\Delta^\sharp`$, a root correspondence, and a lattice $`L`$ as follows.

If $`\Delta`$ is simply laced or has type $`G_2`$, set

$$
\Delta^\sharp=\Delta,\qquad
\alpha^\sharp=\alpha,\qquad
L=\lbrace\gamma\in P^\vee:2\gamma\in R^\vee\rbrace.
$$

In every other case, set

$$
\Delta^\sharp=\Delta^\vee,\qquad
\alpha^\sharp=\alpha^\vee,\qquad
L=\lbrace\gamma\in P:2\Gamma(\gamma)\in R^\vee\rbrace.
$$

The two descriptions agree in the simply laced case after using $`\Gamma`$ to identify the root and coroot spaces.

The character lattice is $`L^*=\mathrm{Hom}_{\mathbb Z}(L,\mathbb Z)`$.
The evaluation pairing and the roots and coroots of $`\Delta^\sharp`$ give the
[[node:unitary_shimura.associated_root_datum_and_cartan_image|associated root datum]].
Fix a smooth geometrically connected affine algebraic group $`\mathbf H`$
over $`\mathbb R`$ with a
[[node:reductive_groups.split_maximal_torus_definition|split geometrically maximal torus]]
$`\mathbf T`$. Require that $`\mathbf H_{\mathbb C}`$ be
[[node:reductive_groups.geometric_almost_simple_definition|almost simple]] and that the root
datum of $`(\mathbf H,\mathbf T)`$ be the associated root datum. Thus the
characters $`\mathrm{Hom}(\mathbf T,\mathbb G_m)`$ and cocharacters
$`\mathrm{Hom}(\mathbb G_m,\mathbf T)`$ are identified with $`L^*`$
and $`L`$, respectively. If $`\chi_x`$ is the character corresponding to
$`x\in L^*`$ and $`c_y`$ is the cocharacter corresponding to $`y\in L`$,
then $`(\chi_x\circ c_y)(t)=t^{x(y)}`$.
The roots are precisely the nontrivial characters that occur as weights
of the adjoint action, and the corresponding cocharacters are the
[[node:unitary_shimura.algebraic_coroot_differential|algebraic coroots]].

The [[node:root_data.classification_of_split_reductive_groups|classification of split reductive groups]]
gives a realizing pair. Set $`\mathbf G^\sharp=\mathbf H_{\mathbb C}`$,
$`G^\sharp=\mathbf H(\mathbb R)`$, and $`A^\sharp=\mathbf T(\mathbb R)`$.
The split torus has real points

$$
A^\sharp=L\otimes_{\mathbb Z}\mathbb R^\times.
$$

Define a homomorphism of lattices by

$$
\Psi:L\longrightarrow R^\vee,\qquad
\Psi(\gamma)=
\begin{cases}
2\gamma,&\Delta\text{ simply laced or of type }G_2,\\
2\Gamma(\gamma),&\text{otherwise}.
\end{cases}
$$

The induced homomorphism of split tori is characterized by sending the
algebraic cocharacter for $`y\in L`$ to the cocharacter for $`\Psi(y)\in R^\vee`$.
On real points it is also denoted $`\Psi:A^\sharp\to A`$.
Its differential and transpose are

$$
d\Psi:\mathfrak a^\sharp\longrightarrow\mathfrak a,
\qquad
d\Psi^t:\mathfrak a_\mathbb C^*
\longrightarrow(\mathfrak a^\sharp)_\mathbb C^*.
$$

**Proposition.** There exists a homomorphism $`\mathbf T\to\mathbf A`$
inducing $`\Psi`$ on cocharacter lattices, where $`\mathbf A`$ is the
original split maximal torus.

**Proof.** Let $`(y_j)_j`$ be a basis of $`L`$, and let $`(x_j)_j`$ be its
dual basis in $`L^*`$. For each $`j`$, write $`c'_j`$ for the cocharacter
of $`\mathbf A`$ corresponding to $`\Psi(y_j)`$.
The product of the homomorphisms $`c'_j\circ\chi_{x_j}`$ is a homomorphism
because the original torus is commutative. On composing with the cocharacter
$`c_y`$ for $`y\in L`$, the $`j`$-th factor is $`c'_j`$ composed with the
power map of exponent $`x_j(y)`$. The resulting cocharacter corresponds to
$`\sum_j x_j(y)\Psi(y_j)=\Psi(y)`$. $`\square`$

**Scope of the formalization.** The definition fixes a realizing pair given
the existence assertion of the split classification. The torus homomorphism
is constructed for the two specified root data on their realizing tori.
The lattice comparison and the conditional center-image formula are proved in
the [[node:unitary_shimura.associated_root_datum_and_cartan_image|companion proposition]].
The comparisons below also use the criterion for
[[node:unitary_shimura.metaplectic_roots|metaplectic roots]] and the
commutator formula for the original cover.

## Further comparisons

**Proposition.** The lattice $`L`$ satisfies

$$
(R^\sharp)^\vee\subseteq L\subseteq(P^\sharp)^\vee.
$$

The map $`\Psi`$ is Weyl equivariant and has invertible differential. Identify the Weyl groups by $`s_\alpha\leftrightarrow s_{\alpha^\sharp}`$, and put

$$
\tau(\alpha)=
\begin{cases}
2,&\alpha\text{ is metaplectic},\\
1,&\alpha\text{ is not metaplectic}.
\end{cases}
$$

Then

$$
d\Psi((\alpha^\sharp)^\vee)=\tau(\alpha)\alpha^\vee
$$

for every root $`\alpha`$. Consequently, for every
$`\nu\in\mathfrak a_\mathbb C^*`$,

$$
\langle d\Psi^t\nu,(\alpha^\sharp)^\vee\rangle
=\tau(\alpha)\langle\nu,\alpha^\vee\rangle.
$$

**Proof.** In the first case, the inclusions for $`L`$ follow directly from
$`R^\vee\subseteq P^\vee`$. In the second case,
$`(P^\sharp)^\vee=P`$ and $`(R^\sharp)^\vee=R`$. For each root $`\alpha`$,

$$
2\Gamma(\alpha)=\frac{2}{t(\alpha)}\alpha^\vee\in R^\vee,
$$

because the excluded type $`G_2`$ is the only case with $`t(\alpha)=3`$.
This proves $`R\subseteq L`$. The root datum with character lattice
$`\mathrm{Hom}_{\mathbb Z}(L,\mathbb Z)`$ and cocharacter lattice $`L`$
therefore exists by the classification of split reductive groups.

The equivariance follows from that of $`\Gamma`$. The differential is either twice the identity or $`2\Gamma`$, and is consequently invertible.
In the first case all roots are metaplectic and the coroot identity is immediate.
In the second case $`(\alpha^\sharp)^\vee=\alpha`$, so its image is
$`2t(\alpha)^{-1}\alpha^\vee`$. This is $`2\alpha^\vee`$ for long roots and
$`\alpha^\vee`$ for short roots. These are precisely the metaplectic and
nonmetaplectic roots, respectively. The transpose identity follows by evaluation.
$`\square`$

**Proposition ([ABPTV, Lemma 6.3](https://doi.org/10.1090/S0894-0347-06-00530-3)).** For a subgroup $`H\subseteq G`$, write
$`Z_0(H)`$ for the image in $`H`$ of $`Z(\widetilde H)`$. Then

$$
\Psi(A^\sharp)=Z_0(A),\qquad
\Psi(M^\sharp)=Z_0(M).
$$

**Proof.** Identify $`M=R^\vee/2R^\vee`$. Apply the
[[node:unitary_shimura.lattice_radical|lattice-radical lemma]] to the
normalized form on $`R^\vee`$, whose dual lattice is $`\Gamma(P)`$,
and the commutator formula of ABPTV, equation (3.3). This gives

$$
Z_0(M)=\frac{2\Gamma(P)\cap R^\vee}{2R^\vee}.
$$

For the cases defined using $`\Gamma`$, the image of
$`M^\sharp=L/2L`$ is exactly this subgroup, by the definition of $`L`$.
The simply laced description agrees with it through $`\Gamma`$. In type
$`G_2`$, $`L=R^\vee`$, $`\Psi`$ is squaring, and both the image on $`M^\sharp`$
and $`Z_0(M)`$ are trivial. Finally, $`\Psi`$ maps $`(A^\sharp)^0`$
isomorphically onto $`A^0`$, and $`A^0`$ is central in $`\widetilde A`$.
The assertion for $`A`$ follows. $`\square`$

**Example.** If $`G=\mathrm{Sp}(2n,\mathbb R)`$, the construction gives
$`G^\sharp=\mathrm{SO}(n+1,n)`$, and $`d\Psi`$ is the identity in the usual coordinate realizations. For a simply laced group, or a group of type $`G_2`$, the local identification of the two Lie algebras makes $`d\Psi`$ multiplication by $`2`$. These identifications concern parameters; the integral lattice remains part of the definition of $`\mathbf G^\sharp`$.
