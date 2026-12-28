---
id: unitary_shimura.compact_multiplicity_summands
title: Spherical multiplicities of irreducible compact summands
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.compact_component_coinduction
- unitary_shimura.compact_multiplicity_weyl_action
- unitary_shimura.spherical_multiplicity_dual_invariants
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompactMultiplicitySummands
  declarations:
  - Langlands.RealCoveringGroups.exists_sphericalMultiplicity_equiv_of_injective_intertwiner
  - Langlands.RealCoveringGroups.compactMultiplicityPrecomp
  - Langlands.RealCoveringGroups.exists_sphericalMultiplicity_equiv_irreducible_summand
  - Langlands.RealCoveringGroups.exists_sphericalMultiplicity_equiv_irreducible_summand_of_pullback
  - Langlands.RealCoveringGroups.exists_irreducible_summand_of_normalizerSphericalEmbedding
  - Langlands.RealCoveringGroups.exists_spherical_irreducible_restriction_summand
verification:
  alignment: pending
---

# Spherical multiplicities of irreducible compact summands

**Proposition.** Let $`A`$ and $`K`$ be subgroups of a group $`G`$, and let
$`V`$ be a semisimple complex representation of $`K`$. Put $`M=A\cap K`$
and give $`\mathrm{Hom}_M(V,\mathbb C)`$ the spherical Weyl action
of (10.6), with trivial action on $`\mathbb C`$. If this Weyl
representation is irreducible, then $`V`$ has an irreducible direct
summand $`S`$ for which restriction is a Weyl isomorphism

$$
\mathrm{Hom}_M(V,\mathbb C)\space\simeq\
\mathrm{Hom}_M(S,\mathbb C).
$$

**Proof.** Precomposition with a $`K`$-intertwiner commutes with the
Weyl actions, by the formula on compact normalizer representatives.
Choose a nonzero $`M`$-invariant functional on $`V`$. The simple
$`\mathbb C[K]`$-submodules span $`V`$, so the restriction of the
functional to at least one such submodule $`S`$ is nonzero. Restriction
to $`S`$ is therefore an injective map from the irreducible Weyl
multiplicity representation. A $`K`$-invariant complement to $`S`$
supplies a $`K`$-equivariant projection onto $`S`$. Precomposition with
this projection is a right inverse to restriction, proving
surjectivity. $`\square`$

**Lemma.** Let $`A`$ and $`K`$ be subgroups of a group, let $`H\leq K`$,
and let $`V`$ be a complex representation of $`K`$ whose restriction
to $`H`$ is semisimple. For every nonzero
$`f\in\mathrm{Hom}_{A\cap K}(V,\mathbb C)`$ there exists an
irreducible $`H`$-subrepresentation $`S\subseteq V`$ such that
$`f|_S`$ is nonzero in $`\mathrm{Hom}_{A\cap H}(S,\mathbb C)`$.

**Proof.** The irreducible $`H`$-subrepresentations span $`V`$, so
at least one has nonzero restriction under $`f`$. The restriction is
$`A\cap H`$-invariant because $`A\cap H\leq A\cap K`$. $`\square`$

**Proposition.** Let $`V`$ be a semisimple complex representation of a group $`K`$, let $`N\leq K`$, and let $`M`$ be normal in $`N`$. Suppose an irreducible representation $`T`$ of $`N/M`$ embeds in $`\mathrm{Hom}_M(V,\mathbb C)`$, where the action is by inverse translation. Then some irreducible $`K`$-summand $`S`$ of $`V`$ has an embedding of $`T`$ into $`\mathrm{Hom}_M(S,\mathbb C)`$.

**Proof.** A nonzero vector of $`T`$ determines a nonzero $`M`$-invariant functional on $`V`$. The simple $`K`$-submodules span $`V`$, so the functional has nonzero restriction to a simple submodule $`S`$. Precomposition with $`S\hookrightarrow V`$ commutes with the $`N/M`$-actions. Composing with the embedding of $`T`$ gives a nonzero map, which is injective by irreducibility. $`\square`$

**Corollary.** Let $`H\leq K`$, suppose $`M`$ is finite and $`K=MH`$, and
let $`E`$ be a complex $`H`$-module with irreducible spherical Weyl
multiplicity. If $`\mathrm{Coind}_H^K E`$ is semisimple, it has
an irreducible direct summand whose spherical Weyl multiplicity
identifies with that of $`E`$ under the inclusion of normalizer
quotients. The semisimplicity hypothesis holds if $`H`$ is normal in $`K`$
and $`E`$ is finite-dimensional and unitary.

**Proof.** The coinduction comparison identifies the spherical
multiplicity of $`\mathrm{Coind}_H^K E`$ with that of $`E`$ after
pullback along the quotient isomorphism. Thus the former is
irreducible, and the proposition applies. Under the normality and
unitarity hypotheses, the coinduced form gives semisimplicity. $`\square`$

**Proposition.** Suppose an irreducible Weyl representation embeds into the spherical multiplicity of a semisimple compact representation. Then it embeds into the spherical multiplicity of an irreducible compact summand.

**Proof.** The image of a nonzero vector is a nonzero invariant functional. Since the compact representation is a sum of irreducible subrepresentations, the functional restricts nontrivially to one of them. Restriction is Weyl equivariant. Its composite with the given embedding is therefore injective by irreducibility. $`\square`$

If a specified compact summand has nonzero spherical multiplicity and the ambient spherical multiplicity is irreducible, restriction is an equivalence. Indeed, the compact projection gives a right inverse on spherical functionals, so restriction is surjective. The nonzero target implies that restriction is nonzero, and its kernel vanishes by irreducibility of the source.

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/CompactMultiplicitySummands.lean#L286) includes supplementary proofs for this entry.
