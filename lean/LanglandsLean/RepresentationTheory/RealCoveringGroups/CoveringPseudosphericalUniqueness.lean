import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringPseudosphericalCentralGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringCompactLieInducingAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactLieInducedUniqueness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraCoveringTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InfinitesimalCharacterLieEquiv
import LanglandsLean.RepresentationTheory.RealCoveringGroups.JointActionReparametrization

/-! # Uniqueness at fixed infinitesimal character -/

noncomputable section

open LieAlgebra LieModule
open scoped ContDiff Manifold TensorProduct Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F T G Ghat V W₁ W₂ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [Group Ghat]

local notation "IG₀" => 𝓘(ℝ, E)
local notation "L" => GroupLieAlgebra IG₀ G
local notation "gC" => (ℂ ⊗[ℝ] L)
local notation "U" => UniversalEnvelopingAlgebra ℂ gC
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

local instance coveringUniquenessMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance coveringUniquenessFiniteDimensional : FiniteDimensional ℝ L :=
  inferInstanceAs (FiniteDimensional ℝ E)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- At a fixed infinitesimal character, two irreducible joint modules
with the given pseudospherical compact type are jointly isomorphic.
The Lie actions are expressed in the Lie algebra of the base group.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_jointEquiv_of_covering_pseudospherical_type
    [IsKilling ℝ L] [LieAlgebra.IsSemisimple ℝ L]
    (C : RealCoveringGroup.AlgebraicDoubleCover G Ghat)
    (B : Subgroup G) (θ : MulAut G)
    (hs : ContMDiff IG₀ IG₀ ∞ θ) (hi : ContMDiff IG₀ IG₀ ∞ θ.symm)
    (hθ : IsCartanInvolution (mulAutDifferential θ hs hi))
    [CompactSpace (cartanFixedSubgroup θ)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    [TopologicalSpace Ghat] [T2Space Ghat]
    [ChartedSpace F (C.preimage (cartanFixedSubgroup θ))]
    [LieGroup 𝓘(ℝ, F) ∞ (C.preimage (cartanFixedSubgroup θ))]
    [ConnectedSpace (C.preimage (cartanFixedSubgroup θ))]
    [CompactSpace (C.preimage (cartanFixedSubgroup θ))]
    (hC : IsCoveringMap (C.proj : Ghat → G))
    (hj : ContMDiff 𝓘(ℝ, F) IG₀ ∞ (C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype))
    [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
    [ChartedSpace T (borelThetaIntersection θ B)] [LieGroup 𝓘(ℝ, T) ∞ (borelThetaIntersection θ B)]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (hA : IsSubgroupLieAlgebra (I := IG₀) (IS := 𝓘(ℝ, T)) (borelThetaIntersection θ B) a)
    (hcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : L) = -(X : L))
    (H : a) (hH : ∀ X : L, ⁅(H : L), X⁆ = 0 ↔ X ∈ a)
    (hreg : ∀ α : a.root, α.1 H ≠ 0)
    {m : ℕ} (M : G →* (Matrix (Fin m) (Fin m) ℝ)ˣ)
    (hM : ContMDiff IG₀ 𝓘(ℝ, Matrix (Fin m) (Fin m) ℝ) ∞ M)
    (hMi : Function.Injective M)
    (hMθ : ∀ t, (M (θ t) : Matrix (Fin m) (Fin m) ℝ) =
      (↑((M t)⁻¹) : Matrix (Fin m) (Fin m) ℝ)ᵀ)
    (hreflect : ∀ α : a.root, ∃ t : C.preimage (cartanFixedSubgroup θ), ∀ X : a,
      LieGroups.lieAdjoint (I := IG₀) (C.proj (t : Ghat)) (X : L) =
        (X : L) - α.1 X • (IsKilling.coroot α.1 : L))
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (μ : Representation ℂ (C.preimage (cartanFixedSubgroup θ)) V)
    (hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, F)) inferInstance μ)
    (hμirr : Representation.IsIrreducible (μ.comp (Subgroup.inclusion
      (Subgroup.comap_mono ((compactCartanIntersection_eq θ B).le.trans inf_le_right))))) :
    let K := C.preimage (cartanFixedSubgroup θ)
    let j := C.proj.comp K.subtype
    let r := complexifiedGroupAdjoint (I := IG₀) j
    ∀ [AddCommGroup W₁] [Module ℂ W₁] [Module ℝ W₁] [IsScalarTower ℝ ℂ W₁]
      [AddCommGroup W₂] [Module ℂ W₂] [Module ℝ W₂] [IsScalarTower ℝ ℂ W₂]
      (π₁ : Representation ℂ K W₁) (l₁ : gC →ₗ⁅ℂ⁆ Module.End ℂ W₁)
      (π₂ : Representation ℂ K W₂) (l₂ : gC →ₗ⁅ℂ⁆ Module.End ℂ W₂)
      [IsSimpleModule (jointActionAlgebra π₁ l₁) W₁] [IsSimpleModule (jointActionAlgebra π₂ l₂) W₂],
      (∀ t X w, π₁ t (l₁ X w) = l₁ (r t X) (π₁ t w)) →
      (∀ t X w, π₂ t (l₂ X w) = l₂ (r t X) (π₂ t w)) →
      ∀ (h₁ : IsSmoothLocallyFinite (I := 𝓘(ℝ, F)) π₁)
        (h₂ : IsSmoothLocallyFinite (I := 𝓘(ℝ, F)) π₂),
        (∀ X w, smoothLocallyFiniteDifferential h₁ X w =
          l₁ (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := 𝓘(ℝ, F)) (J := IG₀) j X) w) →
        (∀ X w, smoothLocallyFiniteDifferential h₂ X w =
          l₂ (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := 𝓘(ℝ, F)) (J := IG₀) j X) w) →
        ∀ (f₁ : μ.IntertwiningMap π₁) (f₂ : μ.IntertwiningMap π₂),
          f₁ ≠ 0 → f₂ ≠ 0 →
          ∀ (χ : Subalgebra.center ℂ U →ₐ[ℂ] ℂ),
            HasInfinitesimalCharacter l₁ χ → HasInfinitesimalCharacter l₂ χ →
            ∃ E : W₁ ≃ₗ[ℂ] W₂, (∀ t w, E (π₁ t w) = π₂ t (E w)) ∧
              ∀ X w, E (l₁ X w) = l₂ X (E w) := by
  intro K j r _ _ _ _ _ _ _ _ π₁ l₁ π₂ l₂ _ _ hcov₁ hcov₂ h₁ h₂ hd₁ hd₂
    f₁ f₂ hf₁ hf₂ χ hχ₁ hχ₂
  let k := complexifiedLieSubalgebra (fixedLieSubalgebra (mulAutDifferential θ hs hi))
  obtain ⟨e, he⟩ := exists_complexified_compact_differential_equiv C θ hs hi hC hj
  let d : k →ₗ⁅ℂ⁆ Module.End ℂ V :=
    (complexifiedFiniteRepresentationLieHom inferInstance μ hμ).comp e.symm.toLieHom
  have hcov := covering_compact_inducing_action_covariant j hj k e he inferInstance μ hμ
  let b := (Module.finBasis ℂ V).equivFun
  have hcoords := (isSmoothFiniteRepresentation_iff_contMDiff inferInstance μ b).mp hμ
  have hμ' :
      let : Module ℝ V := Module.restrictScalars ℝ ℂ V
      let : IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V
      IsSmoothFiniteRepresentation (I := 𝓘(ℝ, F)) inferInstance μ := by
    intro _ _
    exact (isSmoothFiniteRepresentation_iff_contMDiff inferInstance μ b).mpr hcoords
  obtain ⟨σ, ρ, hσ, hρgen, hρ, hρs, hgen⟩ :=
    exists_covering_pseudospherical_central_generation C B θ hs hi hθ hj a hA hcomm ha H hH hreg
      M hM hMi hMθ hreflect μ hμ' hμirr d hcov
  let : IsTopologicalGroup K := topologicalGroup_of_lieGroup 𝓘(ℝ, F) ∞
  exact exists_jointEquiv_of_compactLieInduced_central_generation
    𝓘(ℝ, F) k d μ hμ r σ hσ ρ hρgen hρ hρs hgen π₁ l₁ π₂ l₂ hcov₁ hcov₂
    f₁ hf₁ f₂ hf₂
    (compact_intertwiner_intertwines_covering_inducing_action j k e he inferInstance μ hμ π₁ l₁ h₁ hd₁ f₁)
    (compact_intertwiner_intertwines_covering_inducing_action j k e he inferInstance μ hμ π₂ l₂ h₂ hd₂ f₂)
    χ hχ₁ hχ₂

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3800000 in
/-- Irreducible Harish-Chandra modules of the covering group which
contain the same pseudospherical compact type and have the same
infinitesimal character are jointly isomorphic.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_jointEquiv_of_covering_pseudospherical_harishChandra
    [IsKilling ℝ L] [LieAlgebra.IsSemisimple ℝ L]
    {Ehat : Type*} [NormedAddCommGroup Ehat] [NormedSpace ℝ Ehat]
    [CompleteSpace Ehat] [FiniteDimensional ℝ Ehat]
    [TopologicalSpace Ghat] [T2Space Ghat] [ChartedSpace Ehat Ghat]
    [LieGroup 𝓘(ℝ, Ehat) ∞ Ghat]
    (C : RealCoveringGroup.AlgebraicDoubleCover G Ghat)
    (hC : IsLieGroupDoubleCover (IE := 𝓘(ℝ, Ehat)) (IG := IG₀) C)
    (B : Subgroup G) (θ : MulAut G)
    (hs : ContMDiff IG₀ IG₀ ∞ θ) (hi : ContMDiff IG₀ IG₀ ∞ θ.symm)
    (hθ : IsCartanInvolution (mulAutDifferential θ hs hi))
    [CompactSpace (cartanFixedSubgroup θ)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    [ChartedSpace F (C.preimage (cartanFixedSubgroup θ))]
    [LieGroup 𝓘(ℝ, F) ∞ (C.preimage (cartanFixedSubgroup θ))]
    [ConnectedSpace (C.preimage (cartanFixedSubgroup θ))]
    [CompactSpace (C.preimage (cartanFixedSubgroup θ))]
    (hj : ContMDiff 𝓘(ℝ, F) IG₀ ∞ (C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype))
    [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
    [ChartedSpace T (borelThetaIntersection θ B)] [LieGroup 𝓘(ℝ, T) ∞ (borelThetaIntersection θ B)]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (hA : IsSubgroupLieAlgebra (I := IG₀) (IS := 𝓘(ℝ, T)) (borelThetaIntersection θ B) a)
    (hcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : L) = -(X : L))
    (H : a) (hH : ∀ X : L, ⁅(H : L), X⁆ = 0 ↔ X ∈ a)
    (hreg : ∀ α : a.root, α.1 H ≠ 0)
    {m : ℕ} (M : G →* (Matrix (Fin m) (Fin m) ℝ)ˣ)
    (hM : ContMDiff IG₀ 𝓘(ℝ, Matrix (Fin m) (Fin m) ℝ) ∞ M)
    (hMi : Function.Injective M)
    (hMθ : ∀ t, (M (θ t) : Matrix (Fin m) (Fin m) ℝ) =
      (↑((M t)⁻¹) : Matrix (Fin m) (Fin m) ℝ)ᵀ)
    (hreflect : ∀ α : a.root, ∃ t : C.preimage (cartanFixedSubgroup θ), ∀ X : a,
      LieGroups.lieAdjoint (I := IG₀) (C.proj (t : Ghat)) (X : L) =
        (X : L) - α.1 X • (IsKilling.coroot α.1 : L))
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (μ : Representation ℂ (C.preimage (cartanFixedSubgroup θ)) V)
    (hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, F)) inferInstance μ)
    (hμirr : Representation.IsIrreducible (μ.comp (Subgroup.inclusion
      (Subgroup.comap_mono ((compactCartanIntersection_eq θ B).le.trans inf_le_right))))) :
    let K := C.preimage (cartanFixedSubgroup θ)
    let ghat := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat
    ∀ [AddCommGroup W₁] [Module ℂ W₁] [Module ℝ W₁] [IsScalarTower ℝ ℂ W₁]
      [AddCommGroup W₂] [Module ℂ W₂] [Module ℝ W₂] [IsScalarTower ℝ ℂ W₂]
      (π₁ : Representation ℂ K W₁) (d₁ : ghat →ₗ⁅ℂ⁆ Module.End ℂ W₁)
      (π₂ : Representation ℂ K W₂) (d₂ : ghat →ₗ⁅ℂ⁆ Module.End ℂ W₂)
      [IsSimpleModule (jointActionAlgebra π₁ d₁) W₁] [IsSimpleModule (jointActionAlgebra π₂ d₂) W₂],
      IsHarishChandraModule (IG := 𝓘(ℝ, Ehat)) (IK := 𝓘(ℝ, F)) K.subtype π₁ d₁ →
      IsHarishChandraModule (IG := 𝓘(ℝ, Ehat)) (IK := 𝓘(ℝ, F)) K.subtype π₂ d₂ →
      ∀ (f₁ : μ.IntertwiningMap π₁) (f₂ : μ.IntertwiningMap π₂),
        f₁ ≠ 0 → f₂ ≠ 0 →
        ∀ (χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ ghat) →ₐ[ℂ] ℂ),
          HasInfinitesimalCharacter d₁ χ → HasInfinitesimalCharacter d₂ χ →
          ∃ J : W₁ ≃ₗ[ℂ] W₂, (∀ t w, J (π₁ t w) = π₂ t (J w)) ∧
            ∀ X w, J (d₁ X w) = d₂ X (J w) := by
  intro K ghat _ _ _ _ _ _ _ _ π₁ d₁ π₂ d₂ hs₁ hs₂ h₁ h₂ f₁ f₂ hf₁ hf₂ χ hχ₁ hχ₂
  let dq := LieGroups.homLieHom (I := 𝓘(ℝ, Ehat)) (J := IG₀) C.proj hC.2
  let e := LieEquiv.ofBijective dq (hC.bijective_mfderiv 1)
  let c := complexificationLieEquiv e
  let l₁ := d₁.comp c.symm.toLieHom
  let l₂ := d₂.comp c.symm.toLieHom
  have hA₁ : jointActionAlgebra π₁ l₁ = jointActionAlgebra π₁ d₁ :=
    jointActionAlgebra_comp_eq_of_surjective π₁ d₁ (MonoidHom.id K)
      Function.surjective_id c.symm.toLieHom c.symm.surjective
  have hA₂ : jointActionAlgebra π₂ l₂ = jointActionAlgebra π₂ d₂ :=
    jointActionAlgebra_comp_eq_of_surjective π₂ d₂ (MonoidHom.id K)
      Function.surjective_id c.symm.toLieHom c.symm.surjective
  let : IsSimpleModule (jointActionAlgebra π₁ l₁) W₁ := by rw [hA₁]; exact hs₁
  let : IsSimpleModule (jointActionAlgebra π₂ l₂) W₂ := by rw [hA₂]; exact hs₂
  obtain ⟨hcov₁, hdiff₁⟩ := harishChandra_covering_transported_actions
    C.proj hC.2 e (fun _ ↦ rfl) K.subtype π₁ d₁ h₁
  obtain ⟨hcov₂, hdiff₂⟩ := harishChandra_covering_transported_actions
    C.proj hC.2 e (fun _ ↦ rfl) K.subtype π₂ d₂ h₂
  obtain ⟨J, hJK, hJL⟩ := exists_jointEquiv_of_covering_pseudospherical_type C B θ hs hi hθ hC.1 hj
    a hA hcomm ha H hH hreg M hM hMi hMθ hreflect μ hμ hμirr π₁ l₁ π₂ l₂
    hcov₁ hcov₂ h₁.2.2.1 h₂.2.2.1 hdiff₁ hdiff₂ f₁ f₂ hf₁ hf₂
    (χ.comp (envelopingCenterMapOfLieEquiv c.symm))
    (hχ₁.comp_lieEquiv c.symm) (hχ₂.comp_lieEquiv c.symm)
  refine ⟨J, hJK, fun X w ↦ ?_⟩
  have hX := hJL (c X) w
  change J (d₁ (c.symm (c X)) w) = d₂ (c.symm (c X)) (J w) at hX
  simpa only [c.symm_apply_apply] using hX

end Langlands.RealCoveringGroups
