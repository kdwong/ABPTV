import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteCompactBrackets
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteQuarterOperators
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalQuarterEquivariance

/-!
# Infinitesimal extension of the petite quarter operators

Home node: `unitary_shimura.petite_rank_two_relations`.
-/

noncomputable section

open scoped ContDiff Manifold
open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

variable {EG HG G E : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [CompleteSpace EG] [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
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
  [IsTriangularizable ℝ a (GroupLieAlgebra IG G)] [(IsKilling.rootSystem a).IsNotG2]
  {φ : a.root → (SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)}
  {γ : a.root → ℝ → K̃[C, θ]}
  (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
    C B (cartanFixedSubgroup θ) M θ hθ hθi a φ γ)

local notation "k" => GroupLieAlgebra IK K̃[C, θ]

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

local instance : Algebra ℝ (Module.End ℂ V) := Algebra.compHom _ Complex.ofRealHom
attribute [local instance] LieRing.ofAssociativeRing

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The quarter prescriptions extend to the compact Lie algebra if the
represented brackets satisfy the odd Cartan relation. In the even case,
equivariance of the prescription implies commutation.

Blueprint: unitary_shimura.petite_rank_two_relations
-/
theorem exists_lieHom_agreeing_with_petiteQuarters
    (hp : IsCoveringMap (C.proj : E → G))
    (hi : ContMDiff IK IG ∞ (C.proj.comp (K̃[C, θ]).subtype))
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi
      (h : GroupLieAlgebra IG G) = -(h : GroupLieAlgebra IG G))
    (b : (IsKilling.rootSystem a).Base)
    (f : a.root → RealCoveringGroup.RealSL 2 →* G)
    (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ (f α))
    (hdf : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (f α) 1 X = φ α (sl2TangentLieEquiv X))
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
    (F : (IsKilling.rootSystem a).RootPositiveForm ℤ)
    (hlen : ∀ α β, F.rootLength α = F.rootLength β)
    (N : Subgroup K̃[C, θ]) (q : a.root → N)
    (hq : ∀ α, (q α : K̃[C, θ]) = γ α (Real.pi / 2))
    (τ : N →* (Module.End ℂ V)ˣ) :
    let T (α : a.root) := petiteQuarterDifferentialOperator (τ (q α))
    (∀ α, (τ (q α) : Module.End ℂ V) ^ 4 = -1) →
    (∀ α β, ¬ Even ((IsKilling.rootSystem a).pairingIn ℤ β α) →
      ⁅T α, T β⁆ = (τ (q α) : Module.End ℂ V) * T β * (↑(τ (q α))⁻¹ : Module.End ℂ V)) →
    ∃ D : k →ₗ⁅ℝ⁆ Module.End ℂ V, ∀ α, D (compactRootVectors hR α) = T α := by
  intro T hz hOdd
  let P := IsKilling.rootSystem a
  let := P.indexNeg
  let Z := compactRootVectors hR
  let Pos := {α : a.root // b.IsPos α}
  let B := compactRootBasis hR hp hi ha b
  let D := B.constr ℝ (fun α : Pos ↦ T α)
  have hγ (α : a.root) := (hR.2.2.2.2.2 α).2.1
  have hD (α : a.root) : D (Z α) = T α := by
    have hPos (β : a.root) (hβ : b.IsPos β) : D (Z β) = T β := by
      simpa only [B, D, Z, compactRootBasis_apply] using
        B.constr_basis ℝ (fun j : Pos ↦ T j) (⟨β, hβ⟩ : Pos)
    rcases RootPairing.Base.IsPos.or_neg b α with hα | hβ
    · exact hPos α hα
    let β := -α
    let j := C.proj.comp (K̃[C, θ]).subtype
    let d := LieGroups.homLieHom j hi
    let : Finite j.ker := preimage_proj_comp_ker_finite C (cartanFixedSubgroup θ)
    have hdi : Function.Injective d := injective_mfderiv_of_finite_ker j hi
    have hproj (i : a.root) : d (Z i) = normalizedRootGenerator (φ i) :=
      (hγ i).mfderiv_rootCompactGenerator hi
    have hφ (i : a.root) := (hR.2.2.2.2.2 i).1
    rcases normalizedRootGenerator_opposite_eq_or_eq_neg a (mulAutDifferential θ hθ hθi)
        ha α φ (fun i ↦ (hφ i).2.1) (fun i ↦ (hφ i).2.2.2.1)
        (fun i ↦ (hφ i).2.2.2.2.2) with he | hn
    · have hZ : Z β = Z α := hdi ((hproj β).trans (he.trans (hproj α).symm))
      have hc := (hγ α).eq_of_generator_eq (hγ β) hi he
      have hq' : q β = q α := Subtype.ext
        ((hq β).trans ((congrFun hc (Real.pi / 2)).trans (hq α).symm))
      simpa only [hZ, T, hq'] using hPos β hβ
    · have hZ : Z β = -Z α := hdi (by rw [hproj, map_neg, hproj]; exact hn)
      have hc := ((hγ α).reverse_of_generator_eq_neg hi hn).eq_of_generator_eq (hγ β) hi rfl
      have hq' : q β = (q α)⁻¹ := by
        apply Subtype.ext
        change (q β : K̃[C, θ]) = (q α : K̃[C, θ])⁻¹
        rw [hq, hq]
        exact (congrFun hc (Real.pi / 2)).trans ((hγ α).map_neg _)
      have h := hPos β hβ
      rw [hZ, map_neg] at h
      apply neg_injective
      exact h.trans (by
        dsimp only [T]
        rw [hq', map_inv, petiteQuarterDifferentialOperator_inv _ (hz α)])
  have hAd (α β : a.root) :
      D (LieGroups.lieAdjoint (I := IK) (γ α (Real.pi / 2)) (Z β)) =
        (τ (q α) : Module.End ℂ V) * T β * (↑(τ (q α))⁻¹ : Module.End ℂ V) := by
    let β' := P.reflectionPerm α β
    obtain ⟨ε, hc⟩ := normalizedQuarterRotation_conj_eq_or_reverse hR f hf hdf hp ha ρ hρ hρi β α
    have had := lieAdjoint_compactRootVector_of_conj hR (γ α (Real.pi / 2)) β β' ε hc
    have hgroup : q α * q β * (q α)⁻¹ = if ε then q β' else (q β')⁻¹ := by
      apply Subtype.ext
      cases ε
      · change (q α : K̃[C, θ]) * (q β : K̃[C, θ]) * (q α : K̃[C, θ])⁻¹ =
          (q β' : K̃[C, θ])⁻¹
        simp only [hq]
        exact (hc (Real.pi / 2)).trans ((hγ β').map_neg _)
      · change (q α : K̃[C, θ]) * (q β : K̃[C, θ]) * (q α : K̃[C, θ])⁻¹ =
          (q β' : K̃[C, θ])
        simpa only [hq, if_true] using hc (Real.pi / 2)
    change D (LieGroups.lieAdjoint (I := IK) (γ α (Real.pi / 2)) (compactRootVectors hR β)) = _
    rw [had]
    dsimp only [T]
    rw [← petiteQuarterDifferentialOperator_conj, ← map_inv, ← map_mul, ← map_mul, hgroup]
    cases ε
    · change D (-Z β') = petiteQuarterDifferentialOperator (τ ((q β')⁻¹))
      rw [map_neg, hD, map_inv, petiteQuarterDifferentialOperator_inv _ (hz β')]
    · exact hD β'
  have hBracket (α β : a.root) : D ⁅Z α, Z β⁆ = ⁅T α, T β⁆ := by
    obtain ⟨heven, hodd⟩ := compactRootBracket_of_equal_rootLengths hR hp hi ha ρ hρ hρi F hlen α β
    by_cases he : Even (P.pairingIn ℤ β α)
    · let u := τ (q α)
      have hc : (u : Module.End ℂ V) * T β * (↑u⁻¹ : Module.End ℂ V) = T β :=
        (hAd α β).symm.trans ((congrArg D (heven he).2).trans (hD β))
      have hu : Commute (u : Module.End ℂ V) (T β) := by
        have h := congrArg (fun x : Module.End ℂ V ↦ x * (u : Module.End ℂ V)) hc
        change (u : Module.End ℂ V) * T β * (↑u⁻¹ : Module.End ℂ V) * (u : Module.End ℂ V) =
          T β * (u : Module.End ℂ V) at h
        rw [mul_assoc (_ * _), Units.inv_mul, mul_one] at h
        exact h
      have hsmul (c : ℂ) (v : Module.End ℂ V) (hv : Commute v (T β)) :
          Commute (c • v) (T β) := by
        show (c • v) * T β = T β * (c • v)
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hv.eq]
      have hT : Commute (T α) (T β) :=
        (hsmul _ _ (hu.sub_left hu.units_inv_left)).sub_left (hsmul _ _ (hu.pow_left 2))
      change D ⁅compactRootVectors hR α, compactRootVectors hR β⁆ = _
      rw [(heven he).1, map_zero, Ring.lie_def, hT.eq, sub_self]
    · change D ⁅compactRootVectors hR α, compactRootVectors hR β⁆ = _
      rw [hodd he, hAd, hOdd α β he]
  let lhs := (LieModule.toEnd ℝ k k).toLinearMap.compr₂ D
  let rhs := (LieModule.toEnd ℝ (Module.End ℂ V) (Module.End ℂ V)).toLinearMap.compl₁₂ D D
  have hEq : lhs = rhs := B.ext fun α ↦ B.ext fun β ↦ by
    change D ⁅B α, B β⁆ = ⁅D (B α), D (B β)⁆
    dsimp only [B]
    simp only [compactRootBasis_apply]
    exact (hBracket α β).trans (by rw [hD, hD])
  refine ⟨{ D with map_lie' := ?_ }, hD⟩
  intro X Y
  exact LinearMap.congr_fun₂ hEq X Y

end Langlands.RealCoveringGroups

