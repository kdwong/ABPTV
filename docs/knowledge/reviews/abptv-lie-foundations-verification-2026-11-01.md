---
agent: admission-referee
created_at: "2026-11-01"
decision: admit
targets:
  - affine_group_schemes.closed_normal_subgroups
  - reductive_groups.geometric_borel_definition
  - reductive_groups.geometric_almost_simple_definition
  - root_data.lie_root_system
  - unitary_shimura.cartan_decomposition
---

# Lie-theoretic continuation of the ABPTV foundations

The five constituents below have complete definitions or proofs within
their stated scope. They extend the earlier
[notation foundations](abptv-remaining-foundations-verification-2026-11-01.md).
The complete `unitary_shimura.notation` entry remains staged.

| Constituent | Principal content | Status |
|---|---|---|
| Closed and normal subgroup schemes | Existing subobjects, point-subgroup images, all-test normality, inclusion properties, and actual categorical base change | Formalized |
| Geometric Borel subgroups | Smooth connected algebraic scope, solvability over an algebraically closed field, geometric maximality, and comparable-Borel equality | Formalized |
| Geometric almost-simplicity | Trivial geometric solvable radical, the explicit semisimplicity clause, noncommutativity, and exclusion of proper smooth connected closed normal subgroups | Formalized |
| Lie roots and Weyl evaluation | Genuine root-space equations, root-coroot pairing and integrality, reflection evaluation, and the actual contravariant Cartan map | Proved |
| Cartan eigenspace decomposition | Complementary eigenspaces, unique components, bracket relations, finite-dimensional Killing orthogonality, and Cartan signs | Proved |

## Mathematical scope and existing constructions

The scheme-theoretic definitions retain the existing `Grp (Over S)` and
`Subobject` carriers. The canonical comparison to the project's existing
`IsAlgebraicGroup` aggregate retains the original structure morphism and
group law. No second scheme, group, subgroup, root system, or Weyl action
is supplied.

Normality is tested on every test-scheme point group. Point-group
solvability is used only for smooth affine algebraic groups over an
algebraically closed field, following Conrad's explicit convention.
The geometric predicates retain a specified algebraic closure and use
the actual pullback of the original group and subgroup inclusion.
Borel maximality ranges over all eligible subgroups after that extension.
Almost-simplicity includes semisimplicity, as in Milne's corrected
definition, and permits finite central subgroup schemes.

The Cartan direct sum and bracket relations hold for an arbitrary real
Lie algebra with a specified involutive Lie automorphism. Killing
orthogonality is stated in finite dimension; the signs additionally
require the existing semisimple Cartan-involution predicate. The fixed
space is a `LieSubalgebra`, and the anti-fixed space is the existing
eigenspace submodule, without a false Lie-subalgebra assertion.

The Lie-root theorems use Mathlib's canonical root system of the given
Cartan subalgebra, with finite dimension, characteristic zero,
nondegenerate Killing form, and triangularizability retained. The
contravariant Cartan map is denoted by $`c_w`$ and satisfies
$`c_{uv}=c_v\circ c_u`$. The checked evaluation formula is
$`(w\lambda)(H)=\lambda(c_w(H))`$. Its conventional left Cartan action is
$`wH=c_w^{-1}(H)`$, so the formula has the usual inverse-pullback meaning.

## Independent review and admission

The independent reviews are:

- [Closed and normal subgroups](abptv-closed-subgroups-review-2026-11-01.md).
- [Geometric Borel and almost-simple groups](abptv-geometric-subgroups-review-2026-11-01.md).
- [Lie roots and Weyl evaluation](abptv-lie-roots-review-2026-11-01.md).
- [Cartan decomposition](abptv-cartan-decomposition-review-2026-11-01.md).

The statement, definition, proof, generality, and alignment reviews accept
the stated constituents. All five semantic gates pass, with the reference
gate waived for the self-contained Cartan and Lie-root comparisons under
the project's source policy. The deterministic admission checks passed
in dependency order. The referee admits these five constituents into the
canonical dotted-topic directories; theorem entries are marked proved
and definition entries formalized. Five bounded alignment reports were
also validated and retained in this directory.

## Verification

The four new source modules passed focused Lean 4.33 checks without
warnings. The touched topic umbrellas were checked separately. The
knowledge check reports zero errors and the same 22 inherited warnings;
the reverse-reference check reports 221 matched links, 69 inherited
Markdown-only links, no Lean-only links, and no mismatches. Design lint
reports the same 15 inherited findings in untouched sources and no new
findings. No full-library build is claimed for this ordinary continuation.

The final aggregate check imported the four topic umbrellas together and
successfully specialized the geometric definitions to the actual extension
from the real field to the complex field, using its existing algebraic
closedness and finite-dimensional algebraicity. All 43 public declarations
were checked with `#print axioms`; each uses only `propext`,
`Classical.choice`, and `Quot.sound`. The aggregate check produced no errors
or warnings. Its exact source and complete output are retained outside the
repository at `tmp/CheckLieFoundations.lean` and
`tmp/abptv-lie-foundations-integration.log`. All touched topic and area
umbrellas also passed their focused checks.

## Local blueprint verification

All 294 generated mathematical pages and their 294 payloads passed the
static page, title, status, source-reference, and formula checks. The
290 declaration references and 75 module references have resolved source
URL fields. No Markdown emphasis damage was found in 12,625 TeX spans.
The ABPTV catalogue contains 36 entries: eight proved, six formalized,
and 22 staged. All five new constituents have directed dependency paths
through the notation entry to both principal targets.

The five new pages and the revised notation page were also inspected in
the in-app browser. They rendered 29, 30, 13, 53, 35, and 59 formulas,
respectively, with zero KaTeX errors and zero browser console errors.
The refreshed graph displayed all 42 expected vertices in the ABPTV
view, including the new Cartan theorem and its edge into the notation
entry. Its five external-topic vertices and the topic vertex account
for the difference from the 36 mathematical entries.

The local preview helper now requests fresh topic and statement JSON
after a rebuild, preventing an older graph view from persisting while
the mathematical pages have already changed. The served directory was
refreshed by copying the checked output without deletion. The temporary
verification tabs were closed.

Two unrelated numeric citation links in the inherited pseudospherical
entry remain broken; both were confirmed in the unchanged Git HEAD.
They are recorded in `tmp/abptv-lie-preview-static.log` and were not
altered in this continuation. The all-page check above is static; the
actual browser rendering check covers the six changed mathematical
pages and the dependency graph.

## Remaining Lie-theoretic assertions

The following remain separate obligations:

1. The split maximal-torus definition on the actual algebraic subgroup,
   with the comparison between the existing torus constructions.
2. A compatible smooth manifold and Lie-group structure on the actual
   algebraic real points.
3. Preservation of brackets by the actual differential of a smooth group
   homomorphism, and identification of fixed-group and fixed-Lie-algebra
   constructions.
4. Existence of Cartan involutions, maximal compactness, and global Cartan
   or Iwasawa decompositions.
5. Comparison of the actual Lie roots with algebraic-torus characters,
   passage from the stated $`K`$-valued Cartan dual to complex-valued real
   parameters, and construction of the particular ABPTV representations.
6. Borel existence and conjugacy, independence of the chosen algebraic
   closure, and the required descent and base-change properties.

The new definitions do not prove these existence or comparison theorems.
No source has been committed or pushed.
