---
id: unitary_shimura.sl2_compact_generator_period
title: The two-pi identity for finite-dimensional rank-one representations
kind: lemma
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.normalized_root_homomorphisms
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Integration paragraph following equation (4.3), p. 710
generality:
  reviewed: true
  prompt: Does the two-pi identity hold for every finite-dimensional complex representation, without an irreducibility, diagonalizability, or period assumption?
  verdict: The original real matrix generators are mapped into the existing complex endomorphism algebra. A nonzero compact generator produces a rotated complex sl2 triple; the general integer eigenspace theorem and the actual Banach-algebra exponential prove the period. The zero-generator and zero-dimensional cases are included. No faithful representation of the original group or group-level descent is claimed here.
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2RepresentationPeriod
  declarations:
  - Langlands.RealCoveringGroups.isSl2Triple_rotated_compact
  - Langlands.RealCoveringGroups.exp_apply_of_eigenvector
  - Langlands.RealCoveringGroups.exp_two_pi_eq_one_of_integer_eigenspaces
  - Langlands.RealCoveringGroups.exp_two_pi_sub_eq_one
  - Langlands.RealCoveringGroups.exp_two_pi_sl2_compactGenerator
---

# The two-pi identity for finite-dimensional rank-one representations

**Source in ABPTV.** The integration paragraph following (4.3), p. 710, of
[ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3)
uses integration of a rank-one Lie homomorphism into the original linear
group. The lemma below is a standard representation-theoretic ingredient
of that assertion, rather than a separately numbered result of ABPTV.

Let $`V`$ be a finite-dimensional complex normed space. Write
$`\mathrm{End}_{\mathbb C}(V)`$ for its complex linear endomorphisms,
with their operator norm, and equip this algebra with the commutator Lie
bracket. Let

$$
\rho:\mathfrak{sl}_2(\mathbb R)\longrightarrow
\mathrm{End}_{\mathbb C}(V)
$$

be a real Lie algebra homomorphism. Put

$$
H=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\quad
E=\begin{pmatrix}0&1\\0&0\end{pmatrix},\quad
F=\begin{pmatrix}0&0\\1&0\end{pmatrix},\quad J=E-F.
$$

**Lemma.** The actual endomorphism exponential satisfies

$$
\exp(2\pi\rho(J))=\mathrm{id}_V.
$$

**Proof.** If $`\rho(J)=0`$, the assertion follows from $`\exp(0)=1`$.
Otherwise, set

$$
h=-i\rho(J),\qquad
e=\tfrac12\bigl(\rho(H)+i(\rho(E)+\rho(F))\bigr),\qquad
f=\tfrac12\bigl(\rho(H)-i(\rho(E)+\rho(F))\bigr).
$$

The original rank-one bracket relations give
$`[e,f]=h`$, $`[h,e]=2e`$, and $`[h,f]=-2f`$, with $`h\ne0`$.
Finite-dimensional rank-one representation theory decomposes $`V`$ as
the sum of the eigenspaces of $`h`$ at integer eigenvalues. On the
$`n`$-eigenspace, $`\rho(J)=ih`$ acts by $`in`$, so its exponential at $`2\pi`$
acts by $`e^{2\pi in}=1`$. The eigenspaces span $`V`$, proving the identity.
$`\square`$

The general integer eigenspace theorem is available in
[TauCeti's rank-one spectrum formalization](https://github.com/TauCetiProject/TauCeti/blob/634a8ec47d4dcde270b20916368f5ab2497ab353/TauCeti/Algebra/Lie/Sl2/Spectrum.lean).
Its supporting classification, rank-one complete-reducibility and
eigenspace proofs have been checked with the project's Lean 4.33 and
pinned Mathlib. The application above has also compiled, and its axiom
inspection contains only `propext`, `Classical.choice`, and `Quot.sound`.

Applying this lemma to the differential of a faithful smooth
finite-dimensional representation of the original group would give
the two-pi identity required by the previously proved universal-cover
descent criterion.
The existence of that representation and this application to the
original group are separate obligations of the full root-rotation goal.
