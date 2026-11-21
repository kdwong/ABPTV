import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteRotationDifferential

/-! # Intertwiners of genuine petite representations -/

noncomputable section

open CategoryTheory LieAlgebra
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {E H K V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]

/-- Intertwining the quarters of generating periodic genuine petite rotations
implies intertwining the two actions of the whole compact group.

Blueprint: unitary_shimura.petite_rotation_differential
-/
theorem intertwines_of_genuine_petite_quarter_rotations
    {J : Type*} (hV : Module.Finite ℂ V) (hW : Module.Finite ℂ W)
    (ρ : Representation ℂ K V) (σ : Representation ℂ K W)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hσ : IsSmoothFiniteRepresentation (I := I) hW σ)
    (rot : J → ℝ → K)
    (hs : ∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (rot j)) (h0 : ∀ j, rot j 0 = 1)
    (hmul : ∀ j s t, rot j (s + t) = rot j s * rot j t)
    (hperiod : ∀ j, rot j (4 * Real.pi) = 1)
    (hρg : ∀ j, ρ (rot j (2 * Real.pi)) = -1)
    (hσg : ∀ j, σ (rot j (2 * Real.pi)) = -1)
    (hρlevel : ∀ j z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (I := I) (rot j) (h0 j))).HasEigenvalue z → ‖z‖ ≤ 2)
    (hσlevel : ∀ j z, (imaginaryFiniteRepresentationDifferential hW σ hσ
      (rootCompactGenerator (I := I) (rot j) (h0 j))).HasEigenvalue z → ‖z‖ ≤ 2)
    (hgen : Subgroup.closure (Set.range fun p : J × ℝ ↦ rot p.1 p.2) = ⊤)
    (F : V →ₗ[ℂ] W) (hends : ∀ j v, F (ρ (rot j (Real.pi / 2)) v) = σ (rot j (Real.pi / 2)) (F v)) :
    ∀ g v, F (ρ g v) = σ g (F v) := by
  have hinv (g : K) (h : ∀ v, F (ρ g v) = σ g (F v)) (v : V) :
      F (ρ g⁻¹ v) = σ g⁻¹ (F v) := by
    have he := h (ρ g⁻¹ v)
    change F ((ρ g * ρ g⁻¹) v) = σ g (F (ρ g⁻¹ v)) at he
    rw [← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at he
    have he' := congrArg (σ g⁻¹) he
    change σ g⁻¹ (F v) = (σ g⁻¹ * σ g) (F (ρ g⁻¹ v)) at he'
    rw [← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at he'
    exact he'.symm
  have hrot (j : J) (t : ℝ) : ∀ v, F (ρ (rot j t) v) = σ (rot j t) (F v) := by
    have hneg : rot j (-(Real.pi / 2)) = (rot j (Real.pi / 2))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← hmul, neg_add_cancel, h0]
    have hneg' (v : V) : F (ρ (rot j (-(Real.pi / 2))) v) = σ (rot j (-(Real.pi / 2))) (F v) := by
      rw [hneg]
      exact hinv _ (hends j) v
    let Z := rootCompactGenerator (I := I) (rot j) (h0 j)
    let Dρ := finiteRepresentationDifferential hV ρ hρ Z
    let Dσ := finiteRepresentationDifferential hW σ hσ Z
    have hπ : rot j Real.pi = rot j (Real.pi / 2) * rot j (Real.pi / 2) := by
      rw [← hmul, show Real.pi / 2 + Real.pi / 2 = Real.pi by ring]
    have hhalf (v : V) : F (ρ (rot j Real.pi) v) = σ (rot j Real.pi) (F v) := by
      rw [hπ]
      simp only [map_mul, Module.End.mul_apply, hends]
    have hρD := genuine_petite_rotation_differential hV ρ hρ _ (hs j) (h0 j) (hmul j)
      (hperiod j) (hρg j) (hρlevel j)
    have hσD := genuine_petite_rotation_differential hW σ hσ _ (hs j) (h0 j) (hmul j)
      (hperiod j) (hσg j) (hσlevel j)
    have hD (v : V) : F (Dρ v) = Dσ (F v) := by
      change F (finiteRepresentationDifferential hV ρ hρ Z v) =
        finiteRepresentationDifferential hW σ hσ Z (F v)
      change finiteRepresentationDifferential hV ρ hρ Z = _ at hρD
      change finiteRepresentationDifferential hW σ hσ Z = _ at hσD
      rw [hρD, hσD]
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub, hends, hneg', hhalf]
    have hspan : ⨆ z : ℂ, Dρ.eigenspace z = ⊤ :=
      iSup_eigenspace_finiteRepresentationDifferential_eq_top_of_period hV ρ hρ (rot j)
        (hs j) (h0 j) (hmul j) (4 * Real.pi) (by positivity) (hperiod j)
    let L := F.comp (ρ (rot j t)) - (σ (rot j t)).comp F
    have hker : (⨆ z : ℂ, Dρ.eigenspace z) ≤ LinearMap.ker L := by
      refine iSup_le fun z v hv ↦ ?_
      have hvρ : Dρ v = z • v := Module.End.mem_eigenspace_iff.mp hv
      have hvσ : Dσ (F v) = z • F v := by rw [← hD, hvρ, map_smul]
      change F (ρ (rot j t) v) - σ (rot j t) (F v) = 0
      rw [oneParameter_apply_of_eigenvector hV ρ hρ _ (hs j) (h0 j) (hmul j) v z hvρ t,
        oneParameter_apply_of_eigenvector hW σ hσ _ (hs j) (h0 j) (hmul j) (F v) z hvσ t,
        map_smul, sub_self]
    intro v
    have hv : v ∈ LinearMap.ker L := hker (by rw [hspan]; exact Submodule.mem_top)
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
  intro g
  have hg : g ∈ Subgroup.closure (Set.range fun p : J × ℝ ↦ rot p.1 p.2) := by
    rw [hgen]
    exact Subgroup.mem_top g
  refine Subgroup.closure_induction (p := fun x _ ↦ ∀ v, F (ρ x v) = σ x (F v)) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨⟨j, t⟩, rfl⟩
    exact hrot j t
  · intro v
    simp only [map_one, Module.End.one_apply]
  · intro x y _ _ hx hy v
    simp only [map_mul, Module.End.mul_apply, hx, hy]
  · intro x _ hx
    exact hinv x hx

end Langlands.RealCoveringGroups
