---
id: unitary_shimura.original_ideal_level_coroot_comparison
title: The complete original simple-ideal coroot comparison
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.original_ideal_long_coroot_comparison
  - unitary_shimura.original_ideal_short_generator
  - unitary_shimura.original_ideal_short_coroot
  - unitary_shimura.original_ideal_exceptional_comparisons
  - unitary_shimura.classified_long_root_families
  - unitary_shimura.original_ideal_cartan_type
  - unitary_shimura.highest_weight_tested_roots
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalIdealLevelCorootComparison
  declarations:
    - Langlands.RealCoveringGroups.original_ideal_levelCorootSet_comparisons
verification: {}
---

# The complete original simple-ideal coroot comparison

Retain the original connected compact group and smooth homomorphism to the
original real group, with full fixed differential range, faithful smooth
linear realization, reductive ambient algebra, split center, and derived
Cartan involution of the original ideal comparison theorems. Let \(I\)
be an original simple ideal, \(\mathfrak a_I\) its prescribed split
Cartan with the original normalized root homomorphisms, and
\(\mathfrak b_I\) its prescribed fundamental Cartan. Let
\(D_I\) be its literal tested coroot set.

**Theorem.** For every original split root \(\alpha\), there exist
\(T\in D_I\) and an element \(k\) of the original connected compact
group such that \(T=\pm\operatorname{Ad}(p(k))(iZ_\alpha)\).
Conversely, every \(T\in D_I\) has such an expression for some original
split root \(\alpha\) and some original \(k\).

**Proof.** Classify the original irreducible root system. The actual
Cartan conjugacy identifies its type and root lengths with those at the
prescribed fundamental Cartan. In a simply laced component, all roots are
long, and the long comparison gives both assertions. In even B, C and F4,
the classified type supplies the self-centralizing strongly orthogonal
all-long family. Apply the long comparison to the noncompact long roots
and the two strictly short comparisons to the compact strictly short
roots. At a complex Cartan of type G2, the two simple roots have nonzero
mutual Cartan pairings. We claim that their reflection representation is
irreducible. Let \(U\) be a nonzero reflection-invariant subspace of the
root span. If neither simple root belonged to \(U\), invariance under the
two simple reflections would force both simple coroots to annihilate
\(U\). Since those coroots span the dual space, this would give \(U=0\),
a contradiction. Thus one simple root belongs to \(U\). Reflection in the
other simple root and the nonzero mutual Cartan pairing imply that the
other simple root also belongs to \(U\). The simple roots span the whole
root space, so \(U\) is the whole root space. The same argument applies
to the dual reflection representation. This proves the claim and supplies
the irreducibility required by the G2 comparison. In odd B and G2, the
tested set consists of all noncompact imaginary roots, so the exceptional
comparisons give both assertions. Inverting a
conjugating element reverses the direction of a comparison and preserves
the possible sign. These are all irreducible types. \(\square\)

**Formal proof status.** The original long, short and exceptional comparison
assertions have passed their checks. Lean accepted the complete case assembly,
including the complex G2 irreducibility argument above, with only `propext`,
`Classical.choice` and `Quot.sound`. The declaration has also passed
revalidation after restoring the independent universe parameters of the
original statement, and its refreshed axiom report contains the same three
standard axioms.
Admission with the completed dependency cluster remains pending; this theorem
is staged.
