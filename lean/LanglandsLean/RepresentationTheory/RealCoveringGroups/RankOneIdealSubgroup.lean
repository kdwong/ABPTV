import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneIdealImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExponentialSubgroupDifferentialImage
import LieGroups.LieSubalgebraIntegration

/-! # Generation by the rank-one directions of a Lie ideal -/

noncomputable section

open LieAlgebra LieModule IsKilling LieGroups Langlands.RootData
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {E G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [T2Space G]

local notation "IG" => 𝓘(ℝ, E)
local notation "𝔤" => GroupLieAlgebra IG G

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
/-- If a set spans a Lie subalgebra as a real vector space, the corresponding
one-parameter subgroups generate its connected immersed subgroup.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem closure_exp_lines_eq_exponentialSubgroup_of_span
    (S : LieSubalgebra ℝ 𝔤) (V : Set 𝔤)
    (hV : Submodule.span ℝ V = S.toSubmodule) :
    Subgroup.closure (Set.range fun p : V × ℝ ↦ lieGroupExp (I := IG) (p.2 • p.1.val)) =
      exponentialSubgroup (M := IG) (G := G) S.toSubmodule := by
  classical
  let : FiniteDimensional ℝ 𝔤 := inferInstanceAs (FiniteDimensional ℝ E)
  let B := Subgroup.closure (Set.range fun p : V × ℝ ↦ lieGroupExp (I := IG) (p.2 • p.1.val))
  have hVS : V ⊆ S := by
    intro x hx
    change x ∈ S.toSubmodule
    rw [← hV]
    exact Submodule.subset_span hx
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ?_
  · rintro _ ⟨⟨x, t⟩, rfl⟩
    exact Subgroup.subset_closure ⟨t • x.val, S.smul_mem t (hVS x.property), rfl⟩
  obtain ⟨A⟩ := nonempty_lieSubalgebraIntegration S
  let J := 𝓘(ℝ, lieSubalgebraModelSubmodule S)
  let : IsTopologicalGroup A.Carrier := topologicalGroup_of_lieGroup J ∞
  let : CompleteSpace (lieSubalgebraModelSubmodule S) := FiniteDimensional.complete ℝ _
  let j := A.presentation.toMonoidHom
  have hj : ContMDiff J IG ∞ j := A.presentation.contMDiff
  let d := homLieHom j hj
  let e : GroupLieAlgebra J A.Carrier ≃ₗ⁅ℝ⁆ S :=
    A.presentation.lieAlgebraEquiv.trans (LieEquiv.ofEq _ _ (congrArg (fun T : LieSubalgebra ℝ 𝔤 ↦ (T : Set 𝔤)) A.lieAlgebra_eq))
  have he (X : GroupLieAlgebra J A.Carrier) : (e X : 𝔤) = d X := rfl
  obtain ⟨v, hv, hspan, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ V
  let X i := e.symm ⟨v i, hVS (hv i)⟩
  have hX (i) : d (X i) = v i := by
    rw [← he]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨v i, hVS (hv i)⟩)
  have hspanX : Submodule.span ℝ (Set.range X) = ⊤ := by
    have hd : Function.Injective d.toLinearMap := A.presentation.homLieDifferential_injective
    apply (Submodule.map_injective_of_injective hd)
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top]
    change Submodule.span ℝ (Set.range fun i ↦ d (X i)) = d.toLinearMap.range
    simp only [hX]
    rw [hspan, hV]
    exact congrArg LieSubalgebra.toSubmodule A.lieAlgebra_eq.symm
  let c i (t : ℝ) := lieGroupExp (I := J) (t • X i)
  have hc i : ContMDiff 𝓘(ℝ, ℝ) J ∞ (c i) := contMDiff_lieGroupExp_smul (X i)
  have hc₀ i : c i 0 = 1 := by simp [c, lieGroupExp_zero]
  have hdc i : rootCompactGenerator (I := J) (c i) (hc₀ i) = X i :=
    mfderiv_lieGroupExp_smul_zero (X i)
  have hgen := closure_curves_eq_connectedComponentOfOne c hc hc₀ (by
    simpa only [hdc] using hspanX)
  have hle : Subgroup.connectedComponentOfOne A.Carrier ≤ B.comap j := by
    rw [← hgen, Subgroup.closure_le]
    rintro _ ⟨⟨i, t⟩, rfl⟩
    change j (lieGroupExp (I := J) (t • X i)) ∈ B
    rw [lieGroupExp_naturality j hj]
    change lieGroupExp (I := IG) (d (t • X i)) ∈ B
    rw [map_smul, hX]
    exact Subgroup.subset_closure ⟨(⟨v i, hv i⟩, t), rfl⟩
  have hdiff : d.toLinearMap.range = S.toSubmodule :=
    congrArg LieSubalgebra.toSubmodule A.lieAlgebra_eq
  have himage := map_connectedComponentOfOne_eq_exponentialSubgroup j hj
  change (Subgroup.connectedComponentOfOne A.Carrier).map j =
    exponentialSubgroup (M := IG) (G := G) d.toLinearMap.range at himage
  rw [hdiff] at himage
  rw [← himage]
  exact Subgroup.map_le_iff_le_comap.mpr hle

variable {D : Type*} [LieRing D] [LieAlgebra ℝ D] [FiniteDimensional ℝ D] [IsKilling ℝ D]
  (a : LieSubalgebra ℝ D) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a D]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- If the differentials of smooth rank-one maps are the prescribed
normalized homomorphisms of the roots of an ideal, the images of their
identity components generate the exponential subgroup of the ideal image.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem iSup_map_rankOne_connectedComponent_eq_exponentialSubgroup
    {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [FiniteDimensional ℝ F] [Group K] [TopologicalSpace K] [ChartedSpace F K]
    [LieGroup 𝓘(ℝ, F) ∞ K] [IsTopologicalGroup K] [T2Space K]
    (d : D →ₗ⁅ℝ⁆ 𝔤) (I : LieIdeal ℝ D)
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ D) (hφ : ∀ α, φ α ≠ 0)
    (hE : ∀ α, φ α sl2E ∈ rootSpace a (α.1 : a → ℝ))
    (hF : ∀ α, φ α sl2F ∈ rootSpace a (-α.1 : Weight ℝ a D))
    (p : I.rootSet (H := a) → K →* G)
    (hp : ∀ α, ContMDiff 𝓘(ℝ, F) IG ∞ (p α))
    (hDiff : ∀ α : I.rootSet (H := a),
      (homLieHom (p α) (hp α)).range = (d.comp (φ α.1)).range) :
    (⨆ α, (Subgroup.connectedComponentOfOne K).map (p α)) =
      exponentialSubgroup (M := IG) (G := G) (I.toLieSubalgebra.map d).toSubmodule := by
  let S := I.toLieSubalgebra.map d
  let V := ⋃ α : I.rootSet (H := a), Set.range (d.comp (φ α.1))
  let W (α : I.rootSet (H := a)) := (d.comp (φ α.1)).range.toSubmodule
  have hmap (α : I.rootSet (H := a)) :
      (Subgroup.connectedComponentOfOne K).map (p α) =
        exponentialSubgroup (M := IG) (G := G) (W α) := by
    have h := map_connectedComponentOfOne_eq_exponentialSubgroup (p α) (hp α)
    change _ = exponentialSubgroup (M := IG) (G := G)
      (homLieHom (p α) (hp α)).range.toSubmodule at h
    rw [hDiff α] at h
    exact h
  rw [show (⨆ α, (Subgroup.connectedComponentOfOne K).map (p α)) =
      ⨆ α, exponentialSubgroup (M := IG) (G := G) (W α) from
    congrArg iSup (funext hmap)]
  have hspan : Submodule.span ℝ V = S.toSubmodule :=
    span_range_rootHom_eq_map_ideal a d I φ hφ hE hF
  rw [← closure_exp_lines_eq_exponentialSubgroup_of_span S V hspan]
  refine le_antisymm (iSup_le fun α ↦ ?_) ((Subgroup.closure_le _).mpr ?_)
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨X, hX, rfl⟩
    have hXV : X ∈ V := Set.mem_iUnion.mpr ⟨α, hX⟩
    exact Subgroup.subset_closure ⟨(⟨X, hXV⟩, 1), by simp⟩
  · rintro _ ⟨⟨X, t⟩, rfl⟩
    obtain ⟨α, hα⟩ := Set.mem_iUnion.mp X.property
    exact le_iSup (fun β ↦ exponentialSubgroup (M := IG) (G := G) (W β)) α
      (Subgroup.subset_closure ⟨t • X.val, (W α).smul_mem t hα, rfl⟩)

end Langlands.RealCoveringGroups
