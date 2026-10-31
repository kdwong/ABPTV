# Design ledger (settled decisions — owner sign-off required to change)

Every contested design surface gets one row: the definitional form,
the working carrier, the bridge, and the names. A review that
touches a settled row **amends this ledger first** (with owner
approval), then the code — never the reverse. This file exists
because the X^* stack was redesigned three times in one day
(2026-08-19), each rotation satisfying only the newest constraint;
the ledger forces every change to be checked against the whole
constraint set at once.

Constraint set (all binding, conventions §4/§6/§7/§8): textbook
transcription; hierarchy transcribed; one object one name; reuse
before define; no invented pseudo-standard names — working carriers
are Mathlib objects under Mathlib names, licensed by a KB bridge
node, never masquerading as definitions; no structure-∃; `Type*`;
node-driven file placement; fixes replace, never layer; dual pairs
same shape.

## The X^* / X_* stack (settled 2026-08-19)

| Surface | Decision |
|---|---|
| Definition of X^*(G) | `CharacterGroup G := G ⟶ 𝔾ₘ R` — Hom of algebraic groups, `G : Grp (Over (Spec R))` the subject |
| Definition of X_*(G) | `CocharacterGroup G := 𝔾ₘ R ⟶ G` — same shape, one arrow flipped |
| 𝔾ₘ | Three levels, all in `AlgebraicGeometry/Gm.lean` (the key construction's home): `Gm R : Scheme`, `multiplicativeGroup R : Over (Spec R)`, and **`𝔾ₘ R : Grp (Over (Spec R))`** — the algebraic-group level, defined once; definitions reference `𝔾ₘ R`, never inline `Grp.mk` plumbing. `O(𝔾ₘ)` is `LaurentPolynomial R`, never raw `AddMonoidAlgebra R ℤ` |
| Working carrier of X^* | Mathlib's `GroupLike R A` (its `CommGroup` is Mathlib's, proven). `CharLattice R A := Additive (GroupLike R A)` — the literature's additive lattice; the one mult/add point |
| License for the carrier | KB node `tori.characters_as_group_like_elements` + the (M0) bridge statement `CharacterGroup (Grp.mk (specObjOver R A)) ≃ GroupLike R A`-form. The carrier never appears as a *definition* of characters |
| Working carrier of X_* | spelled inline, Mathlib names only: `WithConv ((E ⊗[k] A) →ₐc[E] LaurentPolynomial E)` (`CocharLattice`); no alias name for the intermediate |
| Intermediate Hopf-hom character type | **no repo name** (`HopfCharacterGroup` deleted; "character group of a Hopf algebra" means something else in the literature). Convolution-layer lemmas state the `WithConv (… →ₐc …)` type directly |
| Galois action on X^* | on the `GroupLike` carrier via `γ ⊗ 1` (`galAlgAut`), `charRep : Representation ℤ Gal(E/k) (CharLattice E (E ⊗[k] A))`; well-definedness by `isGroupLikeElem_galAlgAut` (proved, `sqBaseChange` engine) |
| Functoriality of X^* | `charLatticeMap` along `Bialgebra.TensorProduct.map (BialgHom.id) f` on the carrier |
| Pairing | `charPairing` = image of the group-like under the cocharacter, integer by `diagGroupLikeEquiv` (group-like rigidity) |

## The torus stack (settled 2026-08-19)

| Surface | Decision |
|---|---|
| Diagonalizable | `IsDiagonalizableAlgebra R A : Prop`, class; canonical decomposition `A ≅ R[X(A)]`: `Bijective (charLift R A)` where `charLift : MonoidAlgebra R (GroupLike R A) →ₐc[R] A`, `e^χ ↦ χ` (carrier per the bridge; docstring cites the node) |
| Torus | `class IsTorusAlgebra k E A`: fields `diagonalizable : IsDiagonalizableAlgebra E (E ⊗[k] A)`, `free`/`finite : Module.Free/Finite ℤ (CharLattice E (E ⊗[k] A))` — torus = special diagonalizable |
| Split torus | `IsSplitTorusAlgebra k A`, same shape over `k` |
| `𝔾ₘⁿ` form | interop theorem `isTorusAlgebra_iff_gm_pow`, never the definition |
| Classification | `toriClassification : (TorusCat k E)ᵒᵖ ≌ LatticeCat Gal(E/k)` via `charLatticeFunctor` + Full/Faithful/EssSurj |

## Infrastructure (settled 2026-08-19)

| Surface | Decision |
|---|---|
| hopfSpec machinery | MIGRATE to Mathlib `AlgebraicGeometry/Group/Affine.lean` (`hopfSpec`, Full/Faithful proved) — TODO item; repo Yoneda chain retires |
| File map | conventions §4 node-driven placement table; 1000-line cap |
| Universe style | `Type*`; named universes only at scheme/bundled-category pins |

## Unitary Shimura correspondences (proposed blueprint, 2026-10-30)

These rows record the proposed ABPTV statements before any new Lean
definitions are introduced. They do not amend the settled algebraic-group
definitions above. The present contribution consists of mathematical
blueprint nodes; all ABPTV Lean witnesses and alignment reviews remain pending.

| Surface | Proposed mathematical definition and comparison |
|---|---|
| Central double cover | An exact sequence of Lie groups with central kernel of order two; take the covering map and its properties as specified objects, rather than define a cover by its Lie algebra |
| Shared algebraic extension | The proposed underlying algebraic structure is `RealCoveringGroup.AlgebraicDoubleCover` from `jiajunma/realcoveringgroup` at `be76493e5a4a835dd723eece3037feb048febff8`; compatibility with the prescribed Lean version must be checked before adding a dependency. Topological and smooth covering properties are additional requirements |
| Genuine representation | The nonidentity element of the covering kernel acts as minus the identity; retain the underlying representation and this additional condition |
| Principal series | Normalized smooth parabolic induction, followed by its Harish-Chandra module; Mathlib's algebraic induction is a different construction and requires a comparison theorem before use |
| Distinguished irreducible representation | The unique irreducible composition factor containing the specified pseudospherical compact type, not a quotient chosen without a uniqueness theorem |
| Unitarizability | Existence of a positive definite invariant Hermitian form on the Harish-Chandra module, together with the standard globalization comparison when a Hilbert-space assertion is made |
| Multiplicity space | The literal ABPTV convention `Hom_M(V_mu, V_mu0)`; any opposite Hom convention requires an explicit duality theorem |
| Petite compact type | ABPTV Definition 4.9: every eigenvalue of `d mu(i Z_alpha)` has absolute value at most two; the bounds for fine and pseudospherical types are one and one half |
| Weyl operator | A specified ordered product of rank-one rational endomorphisms along a chosen reduced expression; independence of expressions is a separate theorem |
| Form comparison | Positive semidefiniteness on a principal-series multiplicity space; positive definiteness only on the quotient by the radical |
| Parameter comparison | Pullback by `d Psi`, with doubled coroots at metaplectic roots; explicitly retain Weyl equivariance and the map's direction |
| Theta correspondence | The oscillator-representation construction, its character twist and nonvanishing assertions; do not replace the definition by equality of infinitesimal characters |

Mathematical home: `RepresentationTheory.RealCoveringGroups`. Permanent
node namespace: `unitary_shimura`. Algebraic prerequisites refer to the
existing `covers`, `tori`, and `root_data` nodes. The main targets are
ABPTV Theorems 1.4 and 1.5. Conjectures 1.3 and 7.1 remain conjectural.

## Commutator pairing (2026-10-31)

The requested first formalization uses the existing algebraic extension
definition without modification. Its mathematical home is
`RepresentationTheory.RealCoveringGroups`, node
`unitary_shimura.central_cover_pairing`.

| Surface | Definition and formal representation |
|---|---|
| Cover | Import `RealCoveringGroup.AlgebraicDoubleCover` at the recorded revision; retain the root project's Lean 4.33 and mathlib versions |
| Pairing | For lifts of `x,y`, take their commutator `x̃*ỹ*x̃⁻¹*ỹ⁻¹`; `commutatorPairing C x y : C.proj.ker`, with independence of the lifts proved explicitly |
| Radical | `commutatorRadical C : Subgroup G`, defined by `∀ y, commutatorPairing C x y = 1`; it is not defined as the image of the center |
| Center comparison | Prove `(Subgroup.center E).map C.proj = commutatorRadical C` from the preceding definitions |
| Scope | Arbitrary groups `E` and abelian groups `G`, without finiteness or topological assumptions; the kernel subtype is the literal kernel, with its inherited group operations |

## Genuine characters and Proposition 2.2 (2026-10-31)

The next unit is the finite-group specialization already specified by
`unitary_shimura.finite_central_character`. Its proof begins with the
character-support assertion in ABPTV Proposition 2.2, p. 706.

| Surface | Definition and formal representation |
|---|---|
| Genuine representation | Import Ma's existing `AlgebraicDoubleCover.IsGenuine`; the distinguished kernel element acts as negative identity |
| Character | Mathlib's `Representation.character`, the trace of the representing endomorphism, on a finite-dimensional complex vector space |
| Central character | `chi : Subgroup.center E →* ℂˣ`; `HasCentralCharacter rho chi` means that every central element acts on every vector by the scalar `chi z`. This is a condition on the given representation, not a trace identity used as its definition |
| One-dimensional central representation | `centralCharacterRepresentation chi` is the representation on `ℂ` with `z` acting by `a ↦ chi(z) * a`; the standard scalar-action homomorphism constructs precisely this action. No corresponding named construction was found in the pinned representation-theory sources |
| Induction and existence | Use Mathlib's `Rep.ind`, `Rep.coind`, and their finite-index comparison. The finite-group algebraic induction here is not the analytic principal-series induction elsewhere in the paper. Existential irreducible representations use the existing bundled `FDRep` category |
| Support assertion | For every genuine finite-dimensional complex representation and every `g` outside the center, `rho.character g = 0`. This step does not require finiteness of the group or irreducibility |
| Irreducibility and equivalence | Use Mathlib's `Representation.IsIrreducible` and `Representation.Equiv`; no alternative representation structure |
| Finite-group target | Existence, uniqueness up to equivalence, the dimension-square formula, and the induced-representation decomposition are distinct obligations. Conditional uniqueness or dimension results alone do not establish the entire proposition |
