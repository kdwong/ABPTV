import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactTypeLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootElementSpectral
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootParameters
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Notation

/-!
# Pseudospherical, fine, and petite types

The home node is `unitary_shimura.pseudospherical_types`. The roots index the
existing nonzero weights of the actual Cartan subalgebra. The Cartan is the
range of the actual inclusion differential for `A = B ∩ θ(B)`; the compact
and finite subgroups are the original fixed/intersected subgroups. Every
compact root vector and prescribed root element is computed from an actual
normalized compact one-parameter subgroup. No independent operator or
arbitrary choice of a covering-fiber lift is supplied.

The definitions permit the general reductive setting: there is no Killing
nondegeneracy assumption on the whole ambient Lie algebra, and genuineness
is not a condition in Definition 4.9. Geometric existence, canonical-coroot,
exponentiation and period comparisons, and the extension theorem remain
separate goals. Existing `CompactType`, `FDRep`, `Representation`, and
`Representation.IntertwiningMap` are retained.

## Conversion glossary

The real scalar action on a finite-dimensional complex representation is
the existing scalar restriction, with its existing scalar tower. The tangent
vector at zero of each curve is transported to the identity using its actual
zero-value equation in `rootCompactGenerator`.
-/

noncomputable section

open scoped Manifold ContDiff
open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

variable {EG HG G E : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [Group E] [TopologicalSpace E]
  (C : RealCoveringGroup.AlgebraicDoubleCover G E) (B K M : Subgroup G)
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [ChartedSpace HK (C.preimage K)] [LieGroup IK ∞ (C.preimage K)]
  [CompactSpace (C.preimage K)]
  (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ)
  (hθi : ContMDiff IG IG ∞ θ.symm)
  {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  [CompleteSpace EA] [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  [ChartedSpace HA (borelThetaIntersection θ B)]
  [LieGroup IA ∞ (borelThetaIntersection θ B)]

local instance : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance : FiniteDimensional ℝ (GroupLieAlgebra IG G) := by
  change FiniteDimensional ℝ EG
  infer_instance

variable (a : LieSubalgebra ℝ (GroupLieAlgebra IG G)) [a.IsCartanSubalgebra]
  (φ : a.root → (SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G))
  (γ : a.root → ℝ → C.preimage K)

/-- A normalized root family retains the actual fixed/intersected subgroups,
the actual Cartan inclusion differential, the splitting condition, the actual
rank-one homomorphisms and compact one-parameter subgroups, and membership of
their prescribed endpoints in the actual inverse-image finite subgroup.

Blueprint: unitary_shimura.pseudospherical_types
-/
def IsNormalizedRootFamily : Prop :=
  K = cartanFixedSubgroup θ ∧ M = compactCartanIntersection θ B ∧
    Function.Involutive θ ∧
    IsSubgroupLieAlgebra (I := IG) (IS := IA) (borelThetaIntersection θ B) a ∧
    IsTriangularizable ℝ a (GroupLieAlgebra IG G) ∧
    ∀ α : a.root,
      IsNormalizedRootHom (IG := IG) (IC := IK) a
        (C.proj.comp (C.preimage K).subtype) θ hθ hθi α (φ α) ∧
      IsNormalizedRootRotation (IG := IG) (IK := IK)
        (C.proj.comp (C.preimage K).subtype) (φ α) (γ α) ∧
      ((γ α Real.pi : C.preimage K) : E) ∈ C.preimage M

variable {C B K M θ hθ hθi a φ γ}
  (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
    C B K M θ hθ hθi a φ γ)

/-- The compact root-vector family is the actual tangent generator of each
specified normalized root rotation, with its actual zero-value transport.

Blueprint: unitary_shimura.pseudospherical_types
-/
def compactRootVectors : a.root → GroupLieAlgebra IK (C.preimage K) :=
  fun α ↦ rootCompactGenerator (I := IK) (γ α)
    (hR.2.2.2.2.2 α).2.1.2.1

/-- The prescribed root elements are the actual rotation endpoints at pi,
regarded as elements of the original inverse-image subgroup of M.

Blueprint: unitary_shimura.pseudospherical_types
-/
def prescribedRootElements : a.root → C.preimage M :=
  fun α ↦ rootCoverElement C K M (γ α) (hR.2.2.2.2.2 α).2.2

/-- Definition 4.9(1): an irreducible complex M-type excludes the eigenvalue
minus one at every prescribed root element. Genuineness is not required.

Blueprint: unitary_shimura.pseudospherical_types
-/
def IsPseudosphericalMType {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (C.preimage M) V) : Prop :=
  Representation.IsIrreducible ρ ∧
    ∀ α : a.root,
      ¬ Module.End.HasEigenvalue (ρ (prescribedRootElements hR α)) (-1 : ℂ)

/-- Definition 4.9(2): a pseudospherical compact type has level at most one
half for the actual normalized compact tangent family.

Blueprint: unitary_shimura.pseudospherical_types
-/
def IsPseudosphericalCompactType (τ : CompactType (I := IK) (K := C.preimage K)) : Prop :=
  HasCompactTypeLevelAtMost (compactRootVectors hR) (1 / 2) τ

/-- Definition 4.9(2): a fine compact type has level at most one for the
actual normalized compact tangent family.

Blueprint: unitary_shimura.pseudospherical_types
-/
def IsFineCompactType (τ : CompactType (I := IK) (K := C.preimage K)) : Prop :=
  HasCompactTypeLevelAtMost (compactRootVectors hR) 1 τ

/-- Definition 4.9(2): a petite compact type has level at most two for the
actual normalized compact tangent family.

Blueprint: unitary_shimura.pseudospherical_types
-/
def IsPetiteCompactType (τ : CompactType (I := IK) (K := C.preimage K)) : Prop :=
  HasCompactTypeLevelAtMost (compactRootVectors hR) 2 τ

/-- Every pseudospherical compact type is fine.

Blueprint: unitary_shimura.pseudospherical_types
-/
theorem IsPseudosphericalCompactType.isFine
    {τ : CompactType (I := IK) (K := C.preimage K)}
    (hτ : IsPseudosphericalCompactType hR τ) : IsFineCompactType hR τ :=
  HasCompactTypeLevelAtMost.one_of_half hτ

/-- Every fine compact type is petite.

Blueprint: unitary_shimura.pseudospherical_types
-/
theorem IsFineCompactType.isPetite
    {τ : CompactType (I := IK) (K := C.preimage K)}
    (hτ : IsFineCompactType hR τ) : IsPetiteCompactType hR τ :=
  HasCompactTypeLevelAtMost.two_of_one hτ

local instance (τ : FDRep ℂ (C.preimage K)) : Module ℝ τ :=
  Module.restrictScalars ℝ ℂ τ

local instance (τ : FDRep ℂ (C.preimage K)) : IsScalarTower ℝ ℂ τ :=
  IsScalarTower.restrictScalars ℝ ℂ τ

/-- Definition 4.9(3): the actual compact restriction contains a smooth
irreducible pseudospherical type through an existing injective intertwiner.
No irreducibility or genuineness of the full representation is required.

Blueprint: unitary_shimura.pseudospherical_types
-/
def IsPseudosphericalRepresentation {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ E V) : Prop :=
  ∃ τ : FDRep ℂ (C.preimage K),
    ∃ hs : IsSmoothFiniteRepresentation (I := IK)
      (inferInstance : Module.Finite ℂ τ) τ.ρ,
    ∃ hi : Representation.IsIrreducible τ.ρ,
      IsPseudosphericalCompactType hR (compactTypeMk τ hs hi) ∧
        ∃ f : Representation.IntertwiningMap τ.ρ (ρ.comp (C.preimage K).subtype),
          Function.Injective f

end Langlands.RealCoveringGroups
