---
id: unitary_shimura.g2_compact_root_string
title: The bracket comparison in type G₂
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.long_root_compact_adjoint
- unitary_shimura.bounded_root_compact_adjoint
- unitary_shimura.quartic_compact_adjoint
- unitary_shimura.pseudospherical_quarter_equivariance
- unitary_shimura.pseudospherical_conditional_compact_extension
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Proposition 5.2, p. 717
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.G2ShortRootString
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.FourTermCompactRootString
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalG2Bracket
  declarations:
  - Langlands.RealCoveringGroups.exists_pairingIn_neg_three_of_short_of_isG2
  - Langlands.RealCoveringGroups.rootLength_max_of_pairingIn_neg_three_of_isG2
  - Langlands.RealCoveringGroups.normalized_compact_four_term_string
  - Langlands.RealCoveringGroups.pseudosphericalLinearAction_map_lie_of_short_of_isG2
  - Langlands.RealCoveringGroups.exists_lieHom_agreeing_with_endpoints_of_irreducible
verification:
  alignment: pending
---

# The bracket comparison in type $`G_2`$

**Lemma.** Let $`\alpha`$ be a short root in an irreducible root system
of type $`G_2`$. There is a long root $`\beta`$ such that
$`\langle\beta,\alpha^\vee\rangle=-3`$. For such a pair, the roots up to
sign are

$$
\alpha,\quad \beta,\quad \beta+\alpha,\quad
\beta+2\alpha,\quad \beta+3\alpha,\quad 2\beta+3\alpha.
$$

Of these, $`\beta`$, $`\beta+3\alpha`$, and $`2\beta+3\alpha`$ have maximal
length.

**Proof.** The Weyl orbit of a long root spans the ambient space, so
it contains a root that is nonorthogonal to $`\alpha`$. For nonorthogonal
roots of unequal lengths in type $`G_2`$, the pair of Cartan integers is
$`(\pm3,\pm1)`$ in long–short order, with matching signs. Changing the
sign of the long root if necessary gives $`\beta`$. The list follows
from the $`G_2`$ root system based on this pair. The last two roots
$`\beta+3\alpha`$ and $`2\beta+3\alpha`$ are Weyl conjugate to $`\beta`$
and hence have maximal length. $`\square`$

**Lemma.** Retain the normalized semisimple hypotheses of the
[[node:unitary_shimura.long_root_compact_adjoint|maximal-length bracket comparison]].
Fix $`\alpha,\beta`$ as in the preceding lemma. Write
$`Z_\alpha=e_\alpha-f_\alpha`$ for the ambient normalized compact
generator and $`T=\mathrm{ad}Z_\alpha`$. Put
$`u_i=(\mathrm{ad}e_\alpha)^i e_\beta/i!`$ and
$`X_i=u_i+\vartheta(u_i)`$ for $`0\leq i\leq3`$. Each $`X_i`$ is a
nonzero multiple of the normalized compact generator of $`\beta+i\alpha`$.
Moreover,

$$
TX_0=X_1,\quad TX_1=2X_2-3X_0,\quad
TX_2=3X_3-2X_1,\quad TX_3=-X_2.
$$

**Proof.** The vectors $`u_i`$ have weights $`\beta+i\alpha`$ for the
split Cartan and weights $`-3+2i`$ for $`\alpha^\vee`$. Neither the weight
$`-5`$ nor the weight $`5`$ occurs on $`\alpha^\vee`$. Thus
$`[f_\alpha,u_0]=[e_\alpha,u_3]=0`$. The identity
$`[e_\alpha,f_\alpha]=\alpha^\vee`$ gives
$`[f_\alpha,u_1]=3u_0`$, $`[f_\alpha,u_2]=2u_1`$, and
$`[f_\alpha,u_3]=u_2`$. These equations also show that all $`u_i`$
are nonzero. Each root space is one-dimensional, so $`u_i`$ is a
nonzero multiple of its normalized upper root vector. Applying
$`1+\vartheta`$ yields the claimed proportionality and the bracket
formulas, since $`T`$ commutes with $`\vartheta`$. $`\square`$

**Proposition.** Retain the normalized group and representation
hypotheses of the
[[node:unitary_shimura.pseudospherical_quarter_equivariance|quarter-rotation comparison]].
Suppose the root system has type $`G_2`$. Then the prescribed real linear
action $`D`$ on $`\mathrm{Lie}(\widetilde K)`$ is a Lie algebra
homomorphism.

**Proof.** Let $`\alpha`$ be short. The differential of the covering
projection sends $`z_\alpha=\gamma_\alpha'(0)`$ to $`Z_\alpha`$ and is
injective. Thus the bracket formulas of the preceding lemma hold for
the corresponding multiples of the lifted root tangents. Denote these
multiples again by $`X_i`$, and write $`T=\mathrm{ad}z_\alpha`$.
The bracket formulas imply $`(T^2+1)(T^2+9)X_i=0`$ for each $`i`$.
By the [[node:unitary_shimura.quartic_compact_adjoint|quartic formula]],
the quarter adjoint rotation $`Q`$ sends $`X_i`$ to
$`(-1)^iX_{3-i}`$.

If the endpoint of $`\alpha`$ is involutive, then $`D(z_\alpha)=0`$ and
$`DQ=D`$. Since $`Q^2X_i=-X_i`$, all $`D(X_i)`$ vanish. The bracket formulas
give $`D(TX_i)=[D(z_\alpha),D(X_i)]`$.

Otherwise the endpoint square is the nonidentity covering element.
The quarter-rotation comparison and $`Q^{-1}X_i=-QX_i`$ give
$`[D(z_\alpha),D(X_i)]=D(QX_i)`$. The comparison for maximal-length roots,
applied in the opposite bracket order at $`X_0`$ and $`X_3`$, therefore
gives $`D(X_1)=D(X_3)`$ and $`D(X_2)=D(X_0)`$. Substituting these two
equalities into the formulas for $`TX_1`$ and $`TX_2`$ yields the
required bracket comparison at both middle roots.

For the bracket with $`z_\alpha`$ itself the assertion is immediate.
The three long-root directions are covered by the maximal-length
comparison and skew symmetry. Opposite roots have proportional compact
generators, so these cases exhaust the roots by the first lemma.
The positive-root tangents form a basis, and bilinearity completes
the proof. $`\square`$

**Corollary.** Retain the normalized group hypotheses above and suppose
the root system is irreducible and $`\widetilde K`$ is connected. Assume
that the lifted endpoints generate $`\widetilde M`$ and that the subgroup
generated by the lifted rotations of some finite pairwise strongly
orthogonal family of roots surjects on fundamental groups by inclusion.
Every finite-dimensional irreducible pseudospherical representation of
$`\widetilde M`$ has a unique smooth irreducible extension on its
representation space to $`\widetilde K`$ of level at most $`1/2`$.

**Proof.** The proposition and the
[[node:unitary_shimura.bounded_root_compact_adjoint|comparison outside type G₂]]
give the prescribed Lie algebra action for every genuine type. The
[[node:unitary_shimura.pseudospherical_conditional_compact_extension|compact extension theorem]]
then gives existence and uniqueness for both genuine and nongenuine
types. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PseudosphericalG2Bracket.lean#L384) includes supplementary proofs for this entry.
