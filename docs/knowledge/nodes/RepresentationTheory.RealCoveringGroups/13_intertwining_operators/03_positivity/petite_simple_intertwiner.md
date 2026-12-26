---
id: unitary_shimura.petite_simple_intertwiner
title: Simple intertwining operators on petite compact types
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.normalized_rank_one_scalars
- unitary_shimura.compact_multiplicity_weyl_action
- unitary_shimura.periodic_compact_spectrum
- unitary_shimura.pseudospherical_rotation_differential
- unitary_shimura.rank_one_cover_factorization
- unitary_shimura.integrated_root_rotation_periods
- unitary_shimura.rank_one_weyl_operator
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteRankOneWeights
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteRankOneFormula
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactPetiteSimpleIntertwiner
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPetiteSimpleIntertwiner
  declarations:
  - Langlands.RealCoveringGroups.petite_compatible_rotation_weights
  - Langlands.RealCoveringGroups.quarter_conjugation_rotation_weight
  - Langlands.RealCoveringGroups.iSup_rotationWeightSpace_eq_top
  - Langlands.RealCoveringGroups.abs_rotation_weight_le_of_level
  - Langlands.RealCoveringGroups.quarter_conjugation_absolute_weight
  - Langlands.RealCoveringGroups.petite_rankOne_positive_formula
  - Langlands.RealCoveringGroups.petite_rankOne_meromorphic_formula
  - Langlands.RealCoveringGroups.compact_petite_simple_intertwiner
  - Langlands.RealCoveringGroups.original_petite_simple_intertwiner
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Proposition 13.18 and equation (13.17), pp. 740-741
generality:
  reviewed: true
  prompt: Does the assertion use the actual compact Weyl action and prove the contributing-weight and quarter-rotation comparisons?
  verdict: The original Cartan-equivariant maps and compact Weyl action are retained. The four weights and their signs are derived. Metaplecticity is smooth nonfactorization, with its original kernel criterion. Ordinary values retain the displayed nonzero denominator.
tags:
- unitary-shimura
- abptv
---

# Simple intertwining operators on petite compact types

Use the pseudospherical and petite level conditions of [[result:4.9]]
and the compact multiplicity Weyl action of [[result:10.5]].
Let $`M`$ be the compact Cartan subgroup of $`K`$, let $`\mu_0`$ be the
pseudospherical compact extension of the inducing representation $`\delta`$,
and let $`\mu`$ be petite. Write
$`\mathcal H=\mathrm{Hom}_M(V_\mu,V_{\mu_0})`$.
For a simple root $`\alpha`$, let $`r(t)=\exp(tZ_\alpha)`$ be its
normalized compact rotation and put $`q=r(\pi/2)`$.
The existing compact Weyl representation acts at $`s_\alpha`$ by

$$
(Q\phi)(v)=\mu_0(q)\phi(\mu(q^{-1})v).
$$

The standard simple intertwiner is the meromorphic continuation of its
normalized compact integral, as in [[node:unitary_shimura.normalized_rank_one_scalars]].
An ordinary value means the value of a holomorphic representative of this
meromorphic family at the parameter in question.

**Proposition (ABPTV 13.18).** Put
$`z=\langle\nu,\alpha^\vee\rangle`$, and set $`\tau=1`$ for a
nonmetaplectic root and $`\tau=2`$ for a metaplectic root with genuine
inducing representation. As a meromorphic identity,

$$
T(s_\alpha,\mu,\delta,\nu)=\frac{1+\tau zQ}{1+\tau z}.
$$

At every ordinary parameter with $`1+\tau z\ne0`$, the operator acts
as the identity on the positive eigenspace of $`Q`$, and on the negative
eigenspace it acts by

$$
\frac{1-z}{1+z}\quad\text{or}\quad
\frac{1/2-z}{1/2+z},
$$

respectively.

**Proof.** For $`k\in\mathbb R`$, let $`V(k)`$ consist of the vectors
on which $`r(t)`$ acts by $`e^{ikt}`$ for every $`t\in\mathbb R`$.
The proved periodic spectral theorem and the character-differential
comparison show that these spaces span $`V_\mu`$. The petite bound
implies $`|k|\le2`$ whenever $`V(k)\ne0`$.

The pseudospherical level bound and the actual two-pi action give minimal
target weights $`\pm\kappa`$, where $`\kappa=0`$ in the nonmetaplectic
case and $`\kappa=1/2`$ in the genuine metaplectic case. These
alternatives follow from the original smooth rank-one lift: its two-pi
value is the image of the distinguished source kernel element. The proved
smooth factorization criterion makes this image the identity in the first
case and the distinguished target kernel element in the second. Genuineness
gives the asserted negative action in the latter case.

Equivariance under $`r(\pi)\in M`$ forces a contributing source weight
to satisfy $`k\equiv\kappa`$ or $`-\kappa\pmod{2\mathbb Z}`$.
Together with $`|k|\le2`$, this leaves $`0,\pm2`$ or
$`\pm1/2,\pm3/2`$, respectively. If neither congruence holds, every
Cartan-equivariant map vanishes on $`V(k)`$.

Suppose $`k=\eta+2n`$, with $`\eta\in\lbrace0,1/2,-1/2\rbrace`$ the
compatible minimal target weight and $`n\in\mathbb Z`$. Endpoint
equivariance selects the target weight $`\eta`$, and hence

$$
(Q\phi)(v)=e^{-ik\pi/2}e^{i\eta\pi/2}\phi(v)
=(-1)^n\phi(v)\qquad(v\in V(k)).
$$

Opposite weights give the same sign. Thus $`Q`$ acts positively on
absolute weights $`0,1/2`$ and negatively on absolute weights $`2,3/2`$.

For positive real $`z`$, [[result:13.13]] gives precisely the four scalar
values of the asserted factor. The evenness of the centered normalizer
permits the negative minimal weight used for absolute weight $`3/2`$.
On forbidden weights both operators vanish, since their values are
Cartan-equivariant maps. The spanning assertion therefore proves equality
on the entire multiplicity space. Meromorphic uniqueness extends equality
to all complex parameters after every evaluation. The rational expression
is holomorphic away from its displayed denominator and supplies the
ordinary values there. Substitution of $`Q\phi=\pm\phi`$ gives the
stated eigenvalues. $`\square`$

**Remark.** Meromorphic equality means equality on a punctured neighborhood
of each parameter after evaluation at every multiplicity map and source
vector. A continuous representative of the standard family has the same
ordinary value away from the pole. An arbitrary isolated value assigned
to a meromorphic function is not asserted to be an ordinary intertwiner.

**Remark.** This proposition concerns a simple root. Factorization along
a reduced expression, required for [[result:13.19]], is a separate assertion.

### Lean verification

The four supporting sources and the complete single-file proof passed Lean 4.33.0. All eleven principal transitive-axiom checks contain only `propext`, `Classical.choice`, and `Quot.sound`. The complete proof is `lean/tmp/prop1318/Complete.lean`; the source hashes and successful checks are recorded in `lean/tmp/prop1318/verification.json`. No whole-project build is asserted.

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/13_intertwining_operators/03_positivity/petite_simple_intertwiner.md) includes supplementary proofs for this entry.
