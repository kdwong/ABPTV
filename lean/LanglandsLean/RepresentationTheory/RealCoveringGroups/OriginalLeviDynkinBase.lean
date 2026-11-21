import LanglandsLean.RepresentationTheory.RealCoveringGroups.VanishingCorootBase
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviRankOneLieHom

/-! # The base of the actual derived Levi -/

noncomputable section

open LieAlgebra LieModule Langlands.RootData

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

variable {L J : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    [LieRing J] [LieAlgebra ℝ J] [FiniteDimensional ℝ J] [HasCentralRadical ℝ J]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (ν : a →ₗ[ℝ] ℂ)
    (d : J →ₗ⁅ℝ⁆ L) (hdi : Function.Injective d)
    (hd : d.toLinearMap.range = (imaginaryParameterCentralizer a ν).toSubmodule)
    (b : LieSubalgebra ℝ J) [b.IsCartanSubalgebra] [IsTriangularizable ℝ b J]
    (e : b ≃ₗ⁅ℝ⁆ a) (he : ∀ x : b, d (x : J) = (e x : L))

local notation "D" => derivedSeries ℝ J 1
local notation "c" => b.comap (derivedSeries ℝ J 1).incl

local instance leviDerivedCartanIsCartan : (b.comap (derivedSeries ℝ J 1).incl).IsCartanSubalgebra :=
  isCartanSubalgebra_comap_derivedSeries b

local instance leviDerivedCartanTriangularizable : IsTriangularizable ℝ c D :=
  isTriangularizable_comap_ideal b D

local instance leviDerivedLieKilling : IsKilling ℝ D := isKilling_derivedSeries

include hdi hd he in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The retained ambient simple roots form a base of the actual derived
Levi root system, and the root bijection preserves all Cartan pairings.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_derivedLevi_basedRootComparison
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : ∀ x : a, θ (x : L) = -(x : L))
    (θJ : J ≃ₗ⁅ℝ⁆ J) (hθJ : ∀ x : J, d (θJ x) = θ (d x))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ α, φ α ≠ 0)
    (hE : ∀ α, φ α sl2E ∈ weightSpace L (α.1 : a → ℝ))
    (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = θ (φ α X))
    (Δ : (IsKilling.rootSystem a).Base)
    (hdom : ∀ i ∈ Δ.support, 0 ≤ (ν (IsKilling.coroot i.1)).im) :
    ∃ (r : {α : a.root // (ν (IsKilling.coroot α.1)).im = 0} ≃ (c).root)
      (ΔJ : (IsKilling.rootSystem c).Base),
      (∀ α, r α ∈ ΔJ.support ↔ α.1 ∈ Δ.support) ∧
      (∀ α β, (IsKilling.rootSystem c).pairing (r α) (r β) =
        (IsKilling.rootSystem a).pairing α.1 β.1) ∧
      ∀ α (x : c), (r α).1 x = α.1.1 (e ⟨x.1.1, x.2⟩) := by
  classical
  let T := {α : a.root // (ν (IsKilling.coroot α.1)).im = 0}
  obtain ⟨s, hs, _⟩ := exists_rootEquiv_imaginaryParameterLevi a ν d hdi hd b e he
  obtain ⟨t, ht⟩ := exists_rootEquiv_derivedCartan b
  let r : T ≃ (c).root := s.trans t
  let i : (c).root ↪ a.root := r.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hi : Set.range i = {α | (ν (IsKilling.coroot α.1)).im = 0} := by
    ext α
    constructor
    · rintro ⟨β, rfl⟩
      exact (r.symm β).property
    · intro hα
      exact ⟨r ⟨α, hα⟩, congrArg Subtype.val (r.symm_apply_apply ⟨α, hα⟩)⟩
  let j : c →ₗ[ℝ] b :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hji : Function.Injective j := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : b ↦ (z : J)) h
  let k := e.toLinearMap.comp j
  have hki : Function.Injective k := e.injective.comp hji
  let hcompl : IsCompl (D).toSubmodule (center ℝ J).toSubmodule :=
    (LieSubmodule.isCompl_toSubmodule.mpr (isCompl_center_derivedSeries (K := ℝ) (L := J))).symm
  let p := (D).toSubmodule.projectionOnto (center ℝ J).toSubmodule hcompl
  have hpa (x : b) : (p (x : J) : J) ∈ b := by
    obtain ⟨z, hz, y, hy, hxy⟩ := exists_mem_center_add_mem_cartan_comap b D
      (center_sup_derived_toSubmodule (K := ℝ) (L := J)) x
    have hz' : p z = 0 := (Submodule.projectionOnto_apply_eq_zero_iff hcompl).mpr hz
    rw [hxy, map_add, hz', zero_add, Submodule.projectionOnto_apply_left hcompl y]
    exact hy
  let q : b →ₗ[ℝ] c :=
    { toFun := fun x ↦ ⟨p (x : J), hpa x⟩
      map_add' := fun x y ↦ Subtype.ext (p.map_add (x : J) (y : J))
      map_smul' := fun u x ↦ Subtype.ext (p.map_smul u (x : J)) }
  have hq (x : c) : q (j x) = x :=
    Subtype.ext (Submodule.projectionOnto_apply_left hcompl x.1)
  let l := (q.comp e.symm.toLinearMap).dualMap
  have hli : Function.Injective l := by
    intro u v huv
    apply LinearMap.ext
    intro x
    have hh := DFunLike.congr_fun huv (k x)
    change u (q (e.symm (e (j x)))) = v (q (e.symm (e (j x)))) at hh
    simpa only [e.symm_apply_apply, hq] using hh
  have hroot (α : T) (x : c) : (r α).1 x = α.1.1 (k x) :=
    (ht (s α) x).trans (hs α (j x))
  have hr (β : (c).root) : l ((IsKilling.rootSystem c).root β) = (IsKilling.rootSystem a).root (i β) := by
    apply LinearMap.ext
    intro X
    let x := e.symm X
    let α := r.symm β
    change β.1 (q x) = α.1.1 X
    have heX : e x = X := e.apply_symm_apply X
    rw [← heX]
    have hrα : r α = β := r.apply_symm_apply β
    rw [← hrα]
    have hh : (r α).1 (q x) = (s α).1 (j (q x)) := ht (s α) (q x)
    rw [hh]
    change (s α).1 (j (q x)) = α.1.1 (e x)
    rw [← hs α x]
    obtain ⟨z, hz, y, hy, hxy⟩ := exists_mem_center_add_mem_cartan_comap b D
      (center_sup_derived_toSubmodule (K := ℝ) (L := J)) x
    let z₀ : b := ⟨z, center_le_of_isCartanSubalgebra b hz⟩
    let y₀ : c := ⟨y, hy⟩
    have hx : x = z₀ + j y₀ := Subtype.ext hxy
    have hzq : q z₀ = 0 := Subtype.ext
      ((Submodule.projectionOnto_apply_eq_zero_iff hcompl).mpr hz)
    rw [hx, map_add, hzq, hq, zero_add]
    change (s α).1 (j y₀) = ((s α).1 : b →ₗ[ℝ] ℝ) (z₀ + j y₀)
    rw [map_add]
    change (s α).1 (j y₀) = (s α).1 z₀ + (s α).1 (j y₀)
    rw [root_apply_center_eq_zero b (s α) z₀ hz, zero_add]
  have hc (α : T) : k (IsKilling.coroot (r α).1) = IsKilling.coroot α.1.1 := by
    obtain ⟨ψ, _, _, _, _, _, γ, hγ, _, hc⟩ :=
      exists_normalizedRankOneLieHom_imaginaryParameterLevi a ν d hdi hd b e he θ hθ θJ hθJ
        α.1 α.2 (s α) (hs α) (φ α.1) (hφ α.1) (hE α.1) (hτ α.1)
    have hγ' : γ = r α := Subtype.ext (Weight.ext (fun x ↦ (hγ x).trans (ht (s α) x).symm))
    rw [← hγ']
    apply Subtype.ext
    exact (he (j (IsKilling.coroot γ.1))).symm.trans hc
  have hcor (β : (c).root) : k ((IsKilling.rootSystem c).coroot β) = (IsKilling.rootSystem a).coroot (i β) := by
    change k (IsKilling.coroot β.1) = IsKilling.coroot (r.symm β).1.1
    simpa only [r.apply_symm_apply] using hc (r.symm β)
  obtain ⟨ΔJ, hΔJ⟩ := exists_base_of_vanishing_coroots Δ ν hdom i hi l k hli hki hr hcor
  refine ⟨r, ΔJ, (fun α ↦ ?_), (fun α β ↦ ?_), hroot⟩
  · rw [hΔJ]
    change (r.symm (r α)).1 ∈ Δ.support ↔ α.1 ∈ Δ.support
    rw [r.symm_apply_apply]
  · rw [IsKilling.rootSystem_pairing_apply, IsKilling.rootSystem_pairing_apply,
      hroot, hc]

include hdi hd he in
/-- The retained ambient simple roots form a base of the derived Levi,
with the same Cartan pairings.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_derivedLevi_base_of_dominant_imaginaryPart
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : ∀ x : a, θ (x : L) = -(x : L))
    (θJ : J ≃ₗ⁅ℝ⁆ J) (hθJ : ∀ x : J, d (θJ x) = θ (d x))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ α, φ α ≠ 0)
    (hE : ∀ α, φ α sl2E ∈ weightSpace L (α.1 : a → ℝ))
    (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = θ (φ α X))
    (Δ : (IsKilling.rootSystem a).Base)
    (hdom : ∀ i ∈ Δ.support, 0 ≤ (ν (IsKilling.coroot i.1)).im) :
    ∃ (r : {α : a.root // (ν (IsKilling.coroot α.1)).im = 0} ≃ (c).root)
      (ΔJ : (IsKilling.rootSystem c).Base),
      (∀ α, r α ∈ ΔJ.support ↔ α.1 ∈ Δ.support) ∧
      ∀ α β, (IsKilling.rootSystem c).pairing (r α) (r β) =
        (IsKilling.rootSystem a).pairing α.1 β.1 := by
  obtain ⟨r, ΔJ, hb, hp, _⟩ :=
    exists_derivedLevi_basedRootComparison a ν d hdi hd b e he θ hθ θJ hθJ φ hφ hE hτ Δ hdom
  exact ⟨r, ΔJ, hb, hp⟩

end Langlands.RealCoveringGroups
