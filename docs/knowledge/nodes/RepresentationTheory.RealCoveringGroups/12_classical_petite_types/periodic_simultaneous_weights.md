---
id: unitary_shimura.periodic_simultaneous_weights
title: Simultaneous weights of commuting periodic rotations
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.periodic_compact_spectrum
- unitary_shimura.pseudospherical_rotation_differential
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PeriodicSimultaneousWeights
  declarations:
  - Langlands.RealCoveringGroups.periodic_iSup_jointIntegerWeights_eq_top
  - Langlands.RealCoveringGroups.periodic_iSup_jointBoundedIntegerWeights_eq_top
  - Langlands.RealCoveringGroups.periodic_iSup_jointBoundedImaginaryWeights_eq_top
  - Langlands.RealCoveringGroups.periodic_iSup_jointBoundedImaginaryWeights_eq_top_of_bound
  - Langlands.RealCoveringGroups.periodic_halfTurnFixed_eq_iSup_boundedEvenWeights
verification:
  alignment: pending
---

# Simultaneous weights of commuting periodic rotations

**Proposition.** For a smooth finite-dimensional complex
representation of a real Lie group, let $`D_j`$ denote the differential
of a smooth one-parameter subgroup of period $`2\pi`$ at zero.
If the operators $`D_j`$ commute pairwise, the simultaneous eigenspaces
with $`D_j`$-eigenvalues $`-im_j`$, for $`m_j\in\mathbb Z`$, span the
representation.

**Proof.** Each generalized eigenspace equals its ordinary eigenspace
by periodicity. Since the operators commute, these eigenspaces admit
a simultaneous decomposition. The scalar character on each nonzero
simultaneous eigenspace has period $`2\pi`$, so its infinitesimal
weights belong to $`-i\mathbb Z`$. $`\square`$

**Proposition.** Let $`K`$ be a real Lie group, let $`V`$ be a finite-dimensional complex vector space, and let $`\rho`$ be a smooth representation of $`K`$ on $`V`$. Let $`(\gamma_j)_{j\in J}`$ be commuting smooth one-parameter subgroups of period $`2\pi`$. Put $`D_j=d\rho(\gamma_j'(0))`$. If every eigenvalue of $`iD_j`$ has absolute value at most two for each $`j\in J`$, then

$$
V=\bigoplus_{m\in\lbrace-2,-1,0,1,2\rbrace^{J}}\space\thinspace\bigcap_{j\in J}\ker(D_j+i m_j\mathrm{id}_V).
$$

**Proof.** Periodicity implies that each generalized eigenspace of $`D_j`$ equals its ordinary eigenspace and that its eigenvalues belong to $`-i\mathbb Z`$. The spectral bound restricts these eigenvalues to $`-i\lbrace-2,-1,0,1,2\rbrace`$. The $`D_j`$ commute by differentiation, so their simultaneous eigenspaces span $`V`$. They are independent because eigenspaces with distinct eigenvalues for any individual $`D_j`$ are independent. $`\square`$

**Corollary.** If the eigenvalues of the imaginary differentials have
absolute value at most an integer $`q\le2`$, the simultaneous spaces
with $`|m_j|\le q`$ for all $`j`$ span $`V`$.

**Proof.** A nonzero vector in a simultaneous weight space is an
eigenvector for each individual imaginary differential. Thus each
coordinate of its weight satisfies the smaller bound. $`\square`$

**Theorem.** Let $`K`$ be a real Lie group and let $`\rho`$ be a smooth representation of $`K`$ on a finite-dimensional complex vector space $`V`$. Let $`(\gamma_j)_{j\in J}`$ be smooth one-parameter subgroups of $`K`$ with $`\gamma_j(2\pi)=1`$. Assume that $`\gamma_j(s)`$ and $`\gamma_k(t)`$ commute for all $`j,k\in J`$ and all $`s,t\in\mathbb R`$. Put $`D_j=d\rho(\gamma_j'(0))`$ and suppose every eigenvalue of $`iD_j`$ has absolute value at most two. The vectors fixed by all $`\rho(\gamma_j(\pi))`$ form the direct sum of the spaces

$$
V_m=\bigcap_{j\in J}\ker(D_j+i m_j\mathrm{id}_V),\qquad m\in\lbrace-2,0,2\rbrace^{J}.
$$

**Proof.** Differentiating the commutation relations shows that the $`D_j`$ commute with one another and with the half-turn operators $`\rho(\gamma_k(\pi))`$. Hence the common half-turn fixed space is invariant under all the $`D_j`$. The period implies that each generalized eigenspace of $`D_j`$ equals its ordinary eigenspace. The same holds on the fixed space, so the simultaneous eigenspaces there span it. On a joint eigenvector with $`D_j`$-eigenvalue $`-i m_j`$, periodicity gives $`m_j\in\mathbb Z`$. The half turn acts on that vector by $`(-1)^{m_j}`$, so $`m_j`$ is even. The norm bound gives $`|m_j|\leq 2`$. Conversely, for any tuple of even integers, the joint eigenspace is fixed by all the half turns. Simultaneous eigenspaces indexed by distinct eigenvalue tuples are independent, since the eigenspaces of each individual endomorphism are independent. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PeriodicSimultaneousWeights.lean#L330) includes supplementary proofs for this entry.
