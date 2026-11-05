import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRootBasis
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedCompactGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootRotationSign
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalEndpointRelations

/-! # The prescribed linear action of the compact Lie algebra -/

noncomputable section

open scoped ContDiff Manifold
open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

variable {EG HG G E : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [Group E] [TopologicalSpace E] [T2Space E]
  {C : RealCoveringGroup.AlgebraicDoubleCover G E} {B M : Subgroup G}
  {θ : MulAut G} {hθ : ContMDiff IG IG ∞ θ} {hθi : ContMDiff IG IG ∞ θ.symm}
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}

local notation "K̃[" c "," t "]" =>
  RealCoveringGroup.AlgebraicDoubleCover.preimage c (cartanFixedSubgroup t)

variable [ChartedSpace HK K̃[C, θ]] [LieGroup IK ∞ K̃[C, θ]]
  [BoundarylessManifold IK K̃[C, θ]] [CompactSpace K̃[C, θ]]
  {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  [ChartedSpace HA (borelThetaIntersection θ B)] [LieGroup IA ∞ (borelThetaIntersection θ B)]

local instance : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance : FiniteDimensional ℝ (GroupLieAlgebra IG G) := by
  change FiniteDimensional ℝ EG
  infer_instance

variable [IsKilling ℝ (GroupLieAlgebra IG G)]
  {a : LieSubalgebra ℝ (GroupLieAlgebra IG G)} [a.IsCartanSubalgebra]
  [IsTriangularizable ℝ a (GroupLieAlgebra IG G)]
  {φ : a.root → (SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)}
  {γ : a.root → ℝ → K̃[C, θ]}
  (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
    C B (cartanFixedSubgroup θ) M θ hθ hθi a φ γ)
  (hp : IsCoveringMap (C.proj : E → G))
  (hi : ContMDiff IK IG ∞ (C.proj.comp (K̃[C, θ]).subtype))
  (ha : ∀ h : a, mulAutDifferential θ hθ hθi
    (h : GroupLieAlgebra IG G) = -(h : GroupLieAlgebra IG G))

local notation "k" => GroupLieAlgebra IK K̃[C, θ]
local notation "g" => GroupLieAlgebra IG G

variable (b : (IsKilling.rootSystem a).Base)

local notation "Pos" => {α : a.root // b.IsPos α}

/-- The positive-root rotation tangents form a basis of the Lie algebra of
the compact covering subgroup.

Blueprint: unitary_shimura.compact_positive_root_basis
-/
def compactRootBasis : Module.Basis Pos ℝ k := by
  let i := C.proj.comp (K̃[C, θ]).subtype
  let d : k →ₗ[ℝ] g := (mfderiv IK IG i (1 : K̃[C, θ])).toLinearMap
  let : Finite i.ker := preimage_proj_comp_ker_finite C (cartanFixedSubgroup θ)
  have hdi : Function.Injective d := injective_mfderiv_of_finite_ker i hi
  have hproj (α : a.root) : d (compactRootVectors hR α) = normalizedRootGenerator (φ α) :=
    ((hR.2.2.2.2.2 α).2.1).mfderiv_rootCompactGenerator hi
  have hφ (α : a.root) := (hR.2.2.2.2.2 α).1
  have hE := fun α ↦ (hφ α).2.2.2.1
  have hτ := fun α ↦ (hφ α).2.2.2.2.2
  have hne := fun α ↦ (hφ α).2.1
  let Z (α : Pos) := compactRootVectors hR α
  have hZ : d ∘ Z = fun α : Pos ↦ normalizedRootGenerator (φ α) := funext fun α ↦ hproj α
  have hlin := linearIndependent_normalizedRootGenerators_positive a b (mulAutDifferential θ hθ hθi)
    ha φ hne hE hτ
  have hspan := span_normalizedRootGenerators_positive_eq_fixed a b (mulAutDifferential θ hθ hθi)
    ha φ hne hE hτ
  have hRange : d.range = (fixedLieSubalgebra (mulAutDifferential θ hθ hθi)).toSubmodule :=
    range_mfderiv_preimage_cartanFixedSubgroup θ C hθ hθi hp hi
  refine Module.Basis.mk (LinearIndependent.of_comp d (hZ.symm ▸ hlin)) ?_
  suffices h : Submodule.span ℝ (Set.range Z) = ⊤ from h.ge
  apply Submodule.map_injective_of_injective hdi
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, hRange, hZ]
  exact hspan

/-- The basis element at a positive root is its actual rotation tangent.

Blueprint: unitary_shimura.compact_positive_root_basis
-/
@[simp] theorem compactRootBasis_apply (α : Pos) :
    compactRootBasis hR hp hi ha b α = compactRootVectors hR α := by
  simp [compactRootBasis]

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

local instance compactLinearActionRealEndAlgebra : Algebra ℝ (Module.End ℂ V) :=
  Algebra.compHom _ Complex.ofRealHom

/-- The prescribed linear action is the real linear extension of the
endpoint operators on the positive-root basis.

Blueprint: unitary_shimura.pseudospherical_linear_action
-/
def pseudosphericalLinearAction (δ : Representation ℂ (C.preimage M) V) :
    k →ₗ[ℝ] Module.End ℂ V :=
  (compactRootBasis hR hp hi ha b).constr ℝ
    (fun α ↦ pseudosphericalEndpointOperator δ (prescribedRootElements hR α))

/-- The prescribed linear action has the required endpoint operator at every
root, including the negative roots.

Blueprint: unitary_shimura.pseudospherical_linear_action
-/
theorem pseudosphericalLinearAction_apply_root (δ : Representation ℂ (C.preimage M) V)
    (α : a.root) :
    pseudosphericalLinearAction hR hp hi ha b δ (compactRootVectors hR α) =
      pseudosphericalEndpointOperator δ (prescribedRootElements hR α) := by
  let P := IsKilling.rootSystem a
  let := P.indexNeg
  let Z := compactRootVectors hR
  let m := prescribedRootElements hR
  let D := pseudosphericalLinearAction hR hp hi ha b δ
  have hPos (β : a.root) (hβ : b.IsPos β) :
      D (Z β) = pseudosphericalEndpointOperator δ (m β) := by
    have h := (compactRootBasis hR hp hi ha b).constr_basis ℝ
      (fun j ↦ pseudosphericalEndpointOperator δ (m j)) (⟨β, hβ⟩ : Pos)
    simpa only [D, Z, pseudosphericalLinearAction, compactRootBasis_apply] using h
  rcases RootPairing.Base.IsPos.or_neg b α with hα | hβ
  · exact hPos α hα
  let β := -α
  let i := C.proj.comp (K̃[C, θ]).subtype
  let d : k →ₗ[ℝ] g := (mfderiv IK IG i (1 : K̃[C, θ])).toLinearMap
  let : Finite i.ker := preimage_proj_comp_ker_finite C (cartanFixedSubgroup θ)
  have hdi : Function.Injective d := injective_mfderiv_of_finite_ker i hi
  have hφ (j : a.root) := (hR.2.2.2.2.2 j).1
  have hγ (j : a.root) := (hR.2.2.2.2.2 j).2.1
  have hproj (j : a.root) : d (Z j) = normalizedRootGenerator (φ j) :=
    (hγ j).mfderiv_rootCompactGenerator hi
  have hsign := normalizedRootGenerator_opposite_eq_or_eq_neg a (mulAutDifferential θ hθ hθi)
    ha α φ (fun j ↦ (hφ j).2.1) (fun j ↦ (hφ j).2.2.2.1)
    (fun j ↦ (hφ j).2.2.2.2.2)
  change D (Z α) = pseudosphericalEndpointOperator δ (m α)
  rcases hsign with he | hn
  · have hZ : Z β = Z α := hdi ((hproj β).trans (he.trans (hproj α).symm))
    have hc := (hγ α).eq_of_generator_eq (hγ β) hi he
    have hm : m β = m α := Subtype.ext
      (congrArg (fun y : K̃[C, θ] ↦ (y : E)) (congrFun hc Real.pi))
    simpa only [hZ, hm] using hPos β hβ
  · have hZ : Z β = -Z α := hdi (by rw [hproj, map_neg, hproj]; exact hn)
    have hc := ((hγ α).reverse_of_generator_eq_neg hi hn).eq_of_generator_eq (hγ β) hi rfl
    have hm : m β = (m α)⁻¹ := Subtype.ext
      (congrArg (fun y : K̃[C, θ] ↦ (y : E))
        ((congrFun hc Real.pi).trans ((hγ α).map_neg Real.pi)))
    have h := hPos β hβ
    rw [hZ, hm, map_neg, pseudosphericalEndpointOperator_inv] at h
    exact neg_injective h

attribute [local instance] LieRing.ofAssociativeRing

/-- The endpoint prescription extends to a Lie algebra homomorphism
exactly when the prescribed linear action preserves the brackets of
the positive-root basis elements.

Blueprint: unitary_shimura.pseudospherical_linear_action
-/
theorem exists_lieHom_agreeing_with_endpoints_iff (δ : Representation ℂ (C.preimage M) V) :
    (∃ D : k →ₗ⁅ℝ⁆ Module.End ℂ V, ∀ α,
      D (compactRootVectors hR α) = pseudosphericalEndpointOperator δ (prescribedRootElements hR α)) ↔
    ∀ α β : Pos, pseudosphericalLinearAction hR hp hi ha b δ
      ⁅compactRootVectors hR α, compactRootVectors hR β⁆ =
      ⁅pseudosphericalEndpointOperator δ (prescribedRootElements hR α),
        pseudosphericalEndpointOperator δ (prescribedRootElements hR β)⁆ := by
  let B := compactRootBasis hR hp hi ha b
  let D := pseudosphericalLinearAction hR hp hi ha b δ
  have hZ (α : Pos) : B α = compactRootVectors hR α := compactRootBasis_apply hR hp hi ha b α
  have hD := pseudosphericalLinearAction_apply_root hR hp hi ha b δ
  constructor
  · rintro ⟨F, hF⟩ α β
    have hDF : D = F.toLinearMap := B.ext fun j ↦ by
      change D (B j) = F (B j)
      rw [hZ, hD, hF]
    change D _ = _
    rw [hDF]
    exact (F.map_lie _ _).trans (by rw [hF, hF])
  · intro h
    let lhs := (LieModule.toEnd ℝ k k).toLinearMap.compr₂ D
    let rhs := (LieModule.toEnd ℝ (Module.End ℂ V) (Module.End ℂ V)).toLinearMap.compl₁₂ D D
    have hEq : lhs = rhs := B.ext fun α ↦ B.ext fun β ↦ by
      change D ⁅B α, B β⁆ = ⁅D (B α), D (B β)⁆
      rw [hZ, hZ, hD, hD]
      exact h α β
    refine ⟨{ D with map_lie' := ?_ }, hD⟩
    intro X Y
    exact LinearMap.congr_fun₂ hEq X Y

end Langlands.RealCoveringGroups
