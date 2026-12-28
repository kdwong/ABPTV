# Section 3: the radical of an even lattice modulo two

Date: 2026-11-03.

## Mathematical scope

The existing entry `unitary_shimura.lattice_radical` is proved and has moved from
`staged/RepresentationTheory.RealCoveringGroups/03_root_lattices/` to the corresponding
directory under `nodes/`. Its identifier and mathematical topic are unchanged.

For a finite free abelian group $`L`$ with an even symmetric integral bilinear form $`B`$,
whose rational extension is nondegenerate, the proved assertions are the existence
and uniqueness of the reduced bilinear form on $`L/2L`$, its alternation, and

$$
\mathrm{rad}(\overline B)=(L\cap2L^*)/2L.
$$

The right-hand side is identified with its image under the original quotient map.
The inclusion $`2L\subseteq L\cap2L^*`$ is also proved. For the original central double
cover with the explicitly prescribed commutator, the image of the center is proved
equal to this same subspace.

The identification with the actual covering Cartan, including ABPTV equation (3.3),
is not asserted here. The corollary retains that commutator formula as a hypothesis
for all representatives and all lifts.

## Definitions and alignment

The formal quotient is the actual submodule quotient by the pointwise multiple
`(2 : ℤ) • ⊤`. Its vector-space structure is the standard `ZMod 2`-module structure
on an abelian group killed by two. Integer scalar multiplication is the canonical
one on the original abelian group.

The rational extension is `ℚ ⊗[ℤ] L`, and its integral lattice is the image of
`TensorProduct.mk ℤ ℚ L 1`. The injectivity of this map for free $`L`$ is proved using
Mathlib's flatness theorem. The integral dual is the existing
`BilinForm.dualSubmodule`, applied to the actual scalar extension `B.baseChange ℚ`.
It is defined by integrality of the pairing, not by a substitute condition on even
pairings. The equivalence with the latter condition is proved separately.

The radical is the existing kernel of the reduced bilinear map. Its equality with
the quotient image is proved as equality of submodules, with integer scalars on both
sides. The conversion `Multiplicative` in the covering theorem changes only the
notation of the additive base group; the extension and the commutator pairing are
the previously established objects.

The formal radical identity is proved more generally as a preimage-and-image identity
for every integral bilinear form on an abelian group. Freeness gives the literal
intersection interpretation in the stated lattice setting. Finite generation gives
finite-dimensionality over $`\mathbb F_2`$, and evenness gives alternation. Thus the
original hypotheses suffice, and no additional premise is introduced.

The mathematical statements and their formal witnesses were reviewed together in
this session. No independent review is asserted.

## Mathlib survey and reuse

The principal existing constructions used are `LinearMap.liftQ₂`,
`AddCommGroup.zmodModule`, `AddMonoidHom.toZModLinearMap`, `BilinForm.baseChange`,
`BilinForm.dualSubmodule`, `Module.Flat.tensorProduct_mk_injective`, and the original
`Submodule.Quotient`. The covering corollary uses the existing
`map_center_eq_commutatorRadical` and the order-two criterion for integer powers.
No additional mathematical prerequisite is left unproved within this entry.

## Formal verification

- Lean: `4.33.0`, revision `d8b18978322de05a8f3dba51ef03cf5461676c17`.
- Mathlib: `db584cd6d46c92f209a44c0f1c829460d327499d`.
- RealCoveringGroup: `be76493e5a4a835dd723eece3037feb048febff8`.
- Both new modules passed individual Lean checks and their dependency-aware builds.
- The complete `lake build` passed (9079 jobs). Existing warnings, including unfinished
  proofs in unrelated modules, remain; none occurs in the two new modules or in the
  axiom dependencies of their linked declarations.
- All fifteen linked declarations were checked with `#print axioms`. Every one
  depends only on `propext`, `Classical.choice`, and `Quot.sound`.
- Neither new module contains `sorry`, a new axiom, or an admitted proof.
- The two modules are imported by the existing topic module.

The principal declarations are `modTwoBilinForm_isAlt`, `modTwoBilinForm_ker_eq`,
`map_center_eq_modTwoBilinForm_ker`, and `map_center_eq_lattice_inter_dual`, all in
`Langlands.RealCoveringGroups`. The entry lists all fifteen declarations explicitly.

## Catalogue and presentation checks

- Knowledge check: zero errors; the remaining 22 warnings concern other entries.
- Forward and reverse references: 714 matching references, 69 pre-existing references
  without reverse markers, three unrelated Lean-only references, and zero cross-mismatches.
- Design review: the two new modules satisfy the placement, naming, definition,
  conversion, line-width, and declaration-marker requirements. The design checker
  reports 15 existing findings elsewhere and none in either new module.
- The generated mathematical page and the topic catalogue passed the browser
  checks. The mathematical page contains 59 rendered formulas with no reported
  rendering errors. The installed Microsoft Edge was used because the default
  Playwright Chromium executable was unavailable.
- References to the previous staged location were replaced. The topic totals were
  recounted from the entries: 33 proved results, 17 formalized definitions, and
  34 proposed entries. This also includes the previously added Section 4
  highest-weight criterion in that section's proposed-entry count.

Evidence is retained in `../../../../tmp/lattice-radical-axioms.log`,
`../../../../tmp/lattice-radical-full-build.log`,
`../../../../tmp/lattice-radical-knowledge-check.log`,
`../../../../tmp/lattice-radical-reverse-check.log`,
`../../../../tmp/lattice-radical-design-lint.log`, and
`../../../../tmp/lattice-radical-render-check.log`, relative to this review directory.
