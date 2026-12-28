---
id: unitary_shimura.cartan_decomposition
title: The eigenspace decomposition of a Cartan involution
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cartan_involutions
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
generality:
  reviewed: true
  prompt: Which conclusions require the Cartan positivity condition?
  verdict: The direct sum and bracket relations require only an involutive real Lie
    automorphism. Killing orthogonality requires finite dimension but not semisimplicity;
    the signs require a Cartan involution of a finite-dimensional real semisimple
    Lie algebra.
tags:
- unitary-shimura
- abptv
- cartan-decomposition
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanDecomposition
  declarations:
  - Langlands.RealCoveringGroups.fixedLieSubalgebra
  - Langlands.RealCoveringGroups.mem_fixedLieSubalgebra
  - Langlands.RealCoveringGroups.half_add_mem_eigenspace
  - Langlands.RealCoveringGroups.half_sub_mem_eigenspace
  - Langlands.RealCoveringGroups.half_add_add_half_sub
  - Langlands.RealCoveringGroups.involution_eigenspaces_isCompl
  - Langlands.RealCoveringGroups.lie_mem_antifixed_antifixed
  - Langlands.RealCoveringGroups.IsCartanInvolution.killingForm_neg
  - Langlands.RealCoveringGroups.IsCartanInvolution.killingForm_pos
  - Langlands.RealCoveringGroups.lie_eq_zero_of_antifixed_subalgebra
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Section 1, p. 701, and the discussion of (4.3), p. 710
---

# The eigenspace decomposition of a Cartan involution

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Section 1, p. 701, and the discussion of (4.3), p. 710. Auxiliary semisimple Lie theory: the eigenspace decomposition, bracket relations, and Killing-form signs make explicit the Cartan-involution background used there. They are not a separately numbered theorem of ABPTV.

Let $`L`$ be a real Lie algebra, and let $`\vartheta:L\to L`$ be an involutive
Lie algebra automorphism.

**Definition.** Put

$$
\mathfrak k=\ker(\vartheta-\mathrm{id}),\qquad
\mathfrak p=\ker(\vartheta+\mathrm{id}).
$$

The space $`\mathfrak k`$ is a Lie subalgebra. The notation $`\mathfrak p`$
denotes a vector subspace; closure under the Lie bracket is not required.

**Theorem.** There is a direct sum of real vector spaces
$`L=\mathfrak k\oplus\mathfrak p`$. For every $`X\in L`$, its components are

$$
X_{\mathfrak k}=\tfrac12(X+\vartheta X),\qquad
X_{\mathfrak p}=\tfrac12(X-\vartheta X).
$$

Furthermore,

$$
[\mathfrak k,\mathfrak k]\subseteq\mathfrak k,\qquad
[\mathfrak k,\mathfrak p]\subseteq\mathfrak p,\qquad
[\mathfrak p,\mathfrak p]\subseteq\mathfrak k,
$$

If $`L`$ is finite dimensional, let $`\kappa`$ denote its Killing form. Then
$`\kappa(X,Y)=0`$ for all $`X\in\mathfrak k`$ and $`Y\in\mathfrak p`$.
If $`L`$ is finite dimensional and semisimple and $`\vartheta`$ is a
[[node:unitary_shimura.cartan_involutions|Cartan involution]], then

$$
\kappa(X,X)<0\quad(0\ne X\in\mathfrak k),\qquad
\kappa(Y,Y)>0\quad(0\ne Y\in\mathfrak p).
$$

**Proof.** Applying $`\vartheta`$ to the two displayed components and using
$`\vartheta^2=\mathrm{id}`$ shows that they belong to $`\mathfrak k`$
and $`\mathfrak p`$, respectively. Their sum is $`X`$. If a vector belongs to
both spaces, then $`X=\vartheta X=-X`$, whence $`X=0`$. This proves the direct
sum and uniqueness of the components.

For eigenvectors with eigenvalues $`a,b\in\lbrace1,-1\rbrace`$,

$$
\vartheta[X,Y]=[\vartheta X,\vartheta Y]=ab[X,Y].
$$

This proves the three bracket inclusions. Invariance of the Killing form
gives, for $`X\in\mathfrak k`$ and $`Y\in\mathfrak p`$,

$$
\kappa(X,Y)=\kappa(\vartheta X,\vartheta Y)=-\kappa(X,Y),
$$

so $`\kappa(X,Y)=0`$. Finally, positive definiteness of
$`-\kappa(X,\vartheta X)`$ gives the two asserted signs after substituting
$`\vartheta X=X`$ and $`\vartheta Y=-Y`$. $`\square`$

This theorem concerns Lie algebras with a specified involution. The global
decomposition of a real Lie group and the identification of $`\mathfrak k`$
with the Lie algebra of a fixed subgroup are separate assertions.

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/00_prerequisites/01_lie_groups/cartan_decomposition.md) includes supplementary proofs for this entry.
