# Formalization blueprint for unitary Shimura correspondences

The blueprint follows the numbered results of ABPTV. Each entry gives the
statement, its mathematical proof or a reference for a cited calculation,
and the Lean verification of the indicated steps. A Lean reference to a
specialization or a conditional assertion retains its stated hypotheses.
The [supporting results](docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/topics.md)
include the prerequisite constructions and the formalization status of each entry.

Restriction to the derived Cartan is treated over an arbitrary field of characteristic zero. The real root correspondence and the transport of the root system on the span are its specializations. For a diagonal Cartan element representing the imaginary part of a parameter, the description of the raising subspace follows from the same general weight-space theorem. The common arguments and their relation to Sections 4, 8 and 12 are recorded in the [geometric comparison](reduction/geometry.md). The [statement catalogue](MAIN_THEOREM_PRESERVATION.md) links each numbered result to its full statement and hypotheses.

| Section | Numbered results |
| --- | --- |
| 1 | [Introduction and principal theorems](docs/knowledge/paper/01.md) |
| 2 | [Representations of covers of abelian groups](docs/knowledge/paper/02.md) |
| 3 | [The centre of the covering Cartan](docs/knowledge/paper/03.md) |
| 4 | [Pseudospherical principal series](docs/knowledge/paper/04.md) |
| 5 | [Pseudospherical representations of nonlinear groups](docs/knowledge/paper/05.md) |
| 6 | [The associated linear group](docs/knowledge/paper/06.md) |
| 7 | [The conjectural correspondence](docs/knowledge/paper/07.md) |
| 8 | [Reduction to real infinitesimal character](docs/knowledge/paper/08.md) |
| 9 | [Petite representations of the Weyl group](docs/knowledge/paper/09.md) |
| 10 | [Action of the Weyl group](docs/knowledge/paper/10.md) |
| 11 | [Petite compact types in the simply laced case](docs/knowledge/paper/11.md) |
| 12 | [Petite compact types for classical groups](docs/knowledge/paper/12.md) |
| 13 | [Intertwining operator methods](docs/knowledge/paper/13.md) |
| 14 | [The metaplectic–orthogonal correspondence](docs/knowledge/paper/14.md) |

The goal is to formalize the whole paper, including the required foundations.
Theorems 1.4 and 1.5 are principal milestones. The source is J. Adams, D. Barbasch,
A. Paul, P. Trapa, and D. A. Vogan, Jr., *Unitary Shimura correspondences
for split real groups*, J. Amer. Math. Soc. **20** (2007), 701--751,
[DOI](https://doi.org/10.1090/S0894-0347-06-00530-3).

The [record of admitted results](docs/knowledge/paper/admissions.md) and
the [progress page](https://kdwong.github.io/ABPTV/progress.html) list the admitted results and their
direct applications. Complete proofs using an admission are labelled
“Proved in Lean (with admitted result)”. The report also distinguishes
formalized definitions, unfinished proofs, assertions not yet formalized,
and conjectures for every numbered entry. It lists the direct mathematical
prerequisites of each entry and links to the corresponding status and formal
sources. Theorems 1.4 and 1.5 are proved relative to their recorded
admissions. Lemmas 4.18–4.20 appear together in Section 4.
See [README.md](README.md) for the project organization and build instructions.

The [assessment of 12 November 2026](docs/knowledge/reviews/abptv-project-review-2026-11-12.md)
records the mathematical scope and outstanding verification obligations at that date.

### Algebraic arguments for the unitary correspondence

Fix a [Harish-Chandra pair](docs/knowledge/nodes/RepresentationTheory.HarishChandra/00_prerequisites/02_representations/harish_chandra_modules.md) $`(\mathfrak g,K)`$.
Here $`K`$ is a possibly disconnected complex reductive algebraic group
and $`\mathfrak g`$ is a finite-dimensional complex Lie algebra. Write
$`\iota\colon\mathrm{Lie}(K)\hookrightarrow\mathfrak g`$ for the
equivariant embedding. The differential of the algebraic action
$`\mathrm{Ad}`$ of $`K`$ on $`\mathfrak g`$ is $`\mathrm{ad}\circ\iota`$.

A Harish-Chandra module has a rational $`K`$-action $`\rho`$ and a complex Lie
algebra action $`\sigma`$ such that

$$
\rho(k)\sigma(X)\rho(k)^{-1}=\sigma(\mathrm{Ad}(k)X),\qquad
d\rho(Y)=\sigma(\iota(Y))
$$

for all $`k\in K`$, $`X\in\mathfrak g`$ and $`Y\in\mathrm{Lie}(K)`$.
The module is finitely generated over $`U(\mathfrak g)`$, and
$`\mathrm{Hom}_K(\tau,V)`$ is finite dimensional for each irreducible
finite-dimensional rational representation $`\tau`$ of $`K`$.

The [equivalence with right comodules](lean/LanglandsLean/RepresentationTheory/HarishChandra/RationalRepresentations/RationalRestriction.lean)
over $`\mathbb C[K]`$ holds without a dimension restriction on $`V`$.
Indeed, given $`v\in V`$, choose a basis $`v_1,\ldots,v_m`$ of the
finite-dimensional span of its orbit. Write
$`\rho(k)v=\sum_i f_i(k)v_i`$ with $`f_i\in\mathbb C[K]`$. Then

$$
\delta(v)=\sum_i v_i\otimes f_i,\qquad d\rho(Y)v=(1\otimes Y_e)\delta(v),
$$

where $`Y_e`$ is the derivation at the counit obtained by evaluating $`Y`$
at the identity. Evaluation at every $`k\in K`$ determines the tensor
uniquely. Thus the construction is independent of the basis and linear
in $`v`$. The group law and the identity give coassociativity and the
counit identity. Conversely, evaluation of a coaction gives the
rational action. The intertwining maps are precisely the linear maps
that commute with the coactions.

In Sections 5 and 14 we restrict to the specified compact real form $`C`$.
It is Zariski dense, so a subspace is $`K`$-stable precisely when it is
$`C`$-stable. For a double cover, the compact group includes the kernel
element $`z`$ of order two, and genuineness means $`\rho(z)=-1`$.
Unitarizability requires a positive definite Hermitian form invariant
under $`C`$ for which the original real Lie algebra acts by skew-symmetric
operators. The [proof of Theorem 1.5](docs/knowledge/paper/01.md)
records the hypotheses on the theta correspondence.

### The compact proof of Proposition 8.1

On the Levi determined by the imaginary part of the parameter, the split and nonsplit simple-factor comparisons follow from the same two coroot identities. The identification of the split centres and the corresponding simple factors then gives (8.4). Invariance under the simple reflections extends the correspondence to every complex parameter. [Proofs of the Levi comparisons](PROPOSITION81_CHECKPOINT.md).
