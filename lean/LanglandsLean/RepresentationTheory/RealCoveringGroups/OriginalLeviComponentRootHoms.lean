import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviCartanRoots
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviRankOneRestriction
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.DerivedCartanRootComparison
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.VanishingCorootBase
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviComponentCartanBase
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SimpleRootHomComparison

/-! # The original simple root homomorphisms on each derived Levi ideal -/

noncomputable section

open LieAlgebra LieModule Langlands.RootData

namespace Langlands.RealCoveringGroups

/-- The rank-one homomorphism for a retained ambient root has a lift
through the injective inclusion of the imaginary-parameter Levi.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_rankOneLieHom_of_imaginaryParameterCentralizer
    {L J : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    [LieRing J] [LieAlgebra ℝ J]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (ν : a →ₗ[ℝ] ℂ) (d : J →ₗ⁅ℝ⁆ L) (hdi : Function.Injective d)
    (hd : d.toLinearMap.range = (imaginaryParameterCentralizer a ν).toSubmodule)
    (α : a.root) (hα : (ν (IsKilling.coroot α.1)).im = 0)
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L) (hφ : φ ≠ 0)
    (hE : φ sl2E ∈ rootSpace a (α.1 : a → ℝ))
    (hF : φ sl2F ∈ rootSpace a (-α.1 : Weight ℝ a L)) :
    ∃ ψ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ J, (∀ X, d (ψ X) = φ X) ∧ ψ ≠ 0 := by
  have hle : φ.range ≤ d.range := by
    rintro _ ⟨X, rfl⟩
    change φ X ∈ d.toLinearMap.range
    rw [hd]
    exact sl2_image_mem_imaginaryParameterCentralizer a ν α hα φ hE hF X
  let q := d.equivRangeOfInjective hdi
  let f := (LieSubalgebra.inclusion hle).comp φ.rangeRestrict
  let ψ := q.symm.toLieHom.comp f
  have hψ (X : SpecialLinear.sl (Fin 2) ℝ) : d (ψ X) = φ X :=
    congrArg Subtype.val (q.apply_symm_apply (f X))
  refine ⟨ψ, hψ, fun h ↦ hφ (LieHom.ext fun X ↦ ?_)⟩
  rw [← hψ X, h]
  exact d.map_zero

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- The original rank-one Lie homomorphism restricts to the Levi with its
original root and Cartan equations. Its diagonal generator identifies the
intrinsic coroot in the derived Levi with the original ambient coroot.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_normalizedRankOneLieHom_imaginaryParameterLevi
    {L J : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    [LieRing J] [LieAlgebra ℝ J] [FiniteDimensional ℝ J] [HasCentralRadical ℝ J]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (ν : a →ₗ[ℝ] ℂ)
    (d : J →ₗ⁅ℝ⁆ L) (hdi : Function.Injective d)
    (hd : d.toLinearMap.range = (imaginaryParameterCentralizer a ν).toSubmodule)
    (b : LieSubalgebra ℝ J) [b.IsCartanSubalgebra] [IsTriangularizable ℝ b J]
    (e : b ≃ₗ⁅ℝ⁆ a) (he : ∀ x : b, d (x : J) = (e x : L))
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : ∀ x : a, θ (x : L) = -(x : L))
    (θJ : J ≃ₗ⁅ℝ⁆ J) (hθJ : ∀ x : J, d (θJ x) = θ (d x))
    (α : a.root) (hα : (ν (IsKilling.coroot α.1)).im = 0)
    (β : b.root) (hβ : ∀ x : b, β.1 x = α.1 (e x))
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L) (hφ : φ ≠ 0)
    (hE : φ sl2E ∈ weightSpace L (α.1 : a → ℝ))
    (hτ : ∀ X, φ (sl2NegativeTranspose X) = θ (φ X)) :
    let D := derivedSeries ℝ J 1
    let c := b.comap D.incl
    let : c.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries b
    let : IsKilling ℝ D := isKilling_derivedSeries
    ∃ ψ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ J,
      (∀ X, d (ψ X) = φ X) ∧ ψ ≠ 0 ∧ ψ sl2H ∈ b ∧
      ψ sl2E ∈ weightSpace J (β.1 : b → ℝ) ∧
      (∀ X, ψ (sl2NegativeTranspose X) = θJ (ψ X)) ∧
      ∃ γ : c.root, (∀ x : c, γ.1 x = β.1 ⟨x.1.1, x.2⟩) ∧
        ψ sl2H = ((IsKilling.coroot γ.1 : D) : J) ∧
        d ((IsKilling.coroot γ.1 : D) : J) = (IsKilling.coroot α.1 : L) := by
  intro D c _ _
  obtain ⟨ψ, hψ, hn⟩ := exists_rankOneLieHom_of_imaginaryParameterCentralizer
    a ν d hdi hd α hα φ hφ (weightSpace_le_genWeightSpace L _ hE)
    (cartan_root_hom_F_mem_rootSpace a θ hθ α φ hE hτ)
  have hH : φ sl2H = (IsKilling.coroot α.1 : L) :=
    cartan_root_hom_H_eq_coroot a θ hθ α φ hφ hE hτ
  have hHb : ψ sl2H ∈ b := by
    let x := e.symm (IsKilling.coroot α.1)
    have hx : ψ sl2H = (x : J) := by
      apply hdi
      rw [hψ, hH, he, e.apply_symm_apply]
    rw [hx]
    exact x.property
  have hEb : ψ sl2E ∈ weightSpace J (β.1 : b → ℝ) := by
    have hfun : (fun x : b ↦ α.1 (e x)) = (β.1 : b → ℝ) :=
      funext fun x ↦ (hβ x).symm
    rw [← hfun]
    exact (mem_weightSpace_iff_of_imaginaryLevi_differential a d hdi b e he
      (α.1 : a → ℝ) (ψ sl2E)).mp ((hψ sl2E).symm ▸ hE)
  have hτb (X : SpecialLinear.sl (Fin 2) ℝ) :
      ψ (sl2NegativeTranspose X) = θJ (ψ X) := by
    apply hdi
    rw [hψ, hθJ, hψ, hτ]
  have hθb (x : b) : θJ (x : J) = -(x : J) := by
    apply hdi
    rw [hθJ, map_neg, he, hθ]
  obtain ⟨γ, hγ⟩ := exists_root_comap_derivedSeries b β
  have hcor : ψ sl2H = ((IsKilling.coroot γ.1 : D) : J) :=
    ambientRootHom_H_eq_derived_coroot b θJ hθb β γ hγ ψ hn hEb hτb
  exact ⟨ψ, hψ, hn, hHb, hEb, hτb, γ, hγ, hcor, hcor ▸ (hψ sl2H).trans hH⟩

section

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

end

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

local instance leviRootHomsDerivedCartan : (c).IsCartanSubalgebra :=
  isCartanSubalgebra_comap_derivedSeries b

local instance leviRootHomsDerivedTriangularizable : IsTriangularizable ℝ c D :=
  isTriangularizable_comap_ideal b D

local instance leviRootHomsDerivedKilling : IsKilling ℝ D := isKilling_derivedSeries

include hdi hd he in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- A retained root homomorphism lifts to the derived Levi and its
positive and negative generators lie in the corresponding root spaces.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_derivedLeviRootHom
    (α : a.root) (hα : (ν (IsKilling.coroot α.1)).im = 0)
    (β : (c).root) (hβ : ∀ x : c, β.1 x = α.1 (e ⟨x.1.1, x.2⟩))
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L) (hn : φ ≠ 0)
    (hE : φ sl2E ∈ rootSpace a (α.1 : a → ℝ))
    (hF : φ sl2F ∈ rootSpace a (-α.1 : Weight ℝ a L)) :
    ∃ ψ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ D,
      (∀ X, d (ψ X : J) = φ X) ∧ ψ ≠ 0 ∧
      ψ sl2E ∈ rootSpace c (β.1 : c → ℝ) ∧
      ψ sl2F ∈ rootSpace c (-β.1 : Weight ℝ c D) := by
  obtain ⟨f, hf, hn⟩ :=
    exists_rankOneLieHom_of_imaginaryParameterCentralizer a ν d hdi hd α hα φ hn hE hF
  refine ⟨sl2HomDerived f, hf, (sl2HomDerived_ne_zero_iff f).mpr hn, ?_, ?_⟩
  · apply (mem_lieRootSpace_iff c _ _).mpr
    intro x
    apply Subtype.ext
    apply hdi
    change d ⁅(x.1 : J), f sl2E⁆ = d (β.1 x • f sl2E)
    rw [d.map_lie, map_smul, hf, hβ, he (⟨x.1.1, x.2⟩ : b)]
    exact IsKilling.lie_eq_smul_of_mem_rootSpace hE _
  · apply (mem_lieRootSpace_iff c _ _).mpr
    intro x
    apply Subtype.ext
    apply hdi
    change d ⁅(x.1 : J), f sl2F⁆ = d ((-(β.1 x)) • f sl2F)
    rw [d.map_lie, map_smul, hf, hβ, he (⟨x.1.1, x.2⟩ : b)]
    exact IsKilling.lie_eq_smul_of_mem_rootSpace hF _

include hdi hd he in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- The Cartan pairings identify a split simple Lie algebra with
the prescribed simple ideal of the derived Levi. The identification
intertwines the normalized root homomorphisms under inclusion in the
ambient Lie algebra.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_derivedLevi_simpleIdeal_lieEquiv
    {U : Type*} [LieRing U] [LieAlgebra ℝ U] [FiniteDimensional ℝ U]
    [IsKilling ℝ U] [LieAlgebra.IsSimple ℝ U]
    (aU : LieSubalgebra ℝ U) [aU.IsCartanSubalgebra] [IsTriangularizable ℝ aU U]
    (ΔU : (IsKilling.rootSystem aU).Base)
    (ψ : ΔU.support → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ U)
    (hψ : ∀ j, ψ j ≠ 0)
    (hψE : ∀ j, ψ j sl2E ∈ rootSpace aU (j.val.val : aU → ℝ))
    (hψF : ∀ j, ψ j sl2F ∈ rootSpace aU (-j.val.val : Weight ℝ aU U))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ α, φ α ≠ 0)
    (hφE : ∀ α, φ α sl2E ∈ weightSpace L (α.val : a → ℝ))
    (hφF : ∀ α, φ α sl2F ∈ rootSpace a (-α.val : Weight ℝ a L))
    (T : Set a.root) (hT : ∀ j : T, (ν (IsKilling.coroot j.val.val)).im = 0)
    (ΔJ : (IsKilling.rootSystem c).Base) (s : T ≃ ΔJ.support)
    (hpair : ∀ x y : T, (IsKilling.rootSystem c).pairing (s x) (s y) =
      (IsKilling.rootSystem a).pairing x y)
    (hev : ∀ j : T, ∀ x : c, ((s j : ΔJ.support) : (c).root).val x = j.val.val (e ⟨x.1.1, x.2⟩))
    (I : LieIdeal ℝ D) (hI : IsAtom I) (E : Set T)
    (hE : ∀ j : T, ((s j : ΔJ.support) : (c).root) ∈ I.rootSet ↔ j ∈ E)
    (sU : E ≃ ΔU.support)
    (hU : ∀ j k : E, (IsKilling.rootSystem aU).pairing (sU j) (sU k) =
      (IsKilling.rootSystem a).pairing j.val.val k.val.val) :
    ∃ u : U ≃ₗ⁅ℝ⁆ I, ∀ (j : E) (X : SpecialLinear.sl (Fin 2) ℝ),
      d (((u (ψ (sU j) X) : I) : D) : J) = φ j.val.val X := by
  classical
  let : IsKilling ℝ I := isKilling_ideal I
  let : LieAlgebra.IsSimple ℝ I := LieAlgebra.IsSemisimple.isSimple_of_isAtom I hI
  let hIJ : IsCompl I.toSubmodule Iᶜ.toSubmodule :=
    LieSubmodule.isCompl_toSubmodule.mpr (isCompl_compl (x := I))
  let aI := (c).comap I.incl
  let : aI.IsCartanSubalgebra := isCartanSubalgebra_comap_of_complementary_ideal c I Iᶜ hIJ
  let : IsTriangularizable ℝ aI I := isTriangularizable_comap_ideal c I
  obtain ⟨rI, ΔI, hrI, hbI, _, _, hpI, hevI⟩ :=
    exists_complementaryIdeal_base c ΔJ I Iᶜ hIJ
  let k : ΔI.support → T := fun j ↦ s.symm ⟨rI j.1, (hbI j.1).mp j.2⟩
  have hk (j : ΔI.support) : ((s (k j) : ΔJ.support) : (c).root) = rI j.1 :=
    congrArg Subtype.val (s.apply_symm_apply ⟨rI j.1, (hbI j.1).mp j.2⟩)
  let kE : ΔI.support → E := fun j ↦ ⟨k j, (hE (k j)).mp
    ((hk j).symm ▸ (hrI ▸ Set.mem_range_self j.1))⟩
  have hki : Function.Injective kE := fun x y h ↦ Subtype.ext (rI.injective
    ((hk x).symm.trans ((congrArg (fun j : E ↦ ((s j.1 : ΔJ.support) : (c).root)) h).trans (hk y))))
  have hks : Function.Surjective kE := by
    intro j
    obtain ⟨x, hx⟩ : ((s j.1 : ΔJ.support) : (c).root) ∈ Set.range rI :=
      hrI.symm ▸ (hE j.1).mpr j.2
    let y : ΔI.support := ⟨x, (hbI x).mpr (hx.symm ▸ (s j.1).2)⟩
    refine ⟨y, Subtype.ext (s.injective (Subtype.ext ?_))⟩
    exact (hk y).trans hx
  let v : ΔI.support ≃ E := Equiv.ofBijective kE ⟨hki, hks⟩
  have hlabel (j : ΔI.support) : rI j.1 = (s (v j).1 : (c).root) := (hk j).symm
  let u₀ : ΔU.support ≃ ΔI.support := sU.symm.trans v.symm
  have hA : ΔU.cartanMatrix.reindex u₀ u₀ = ΔI.cartanMatrix := by
    ext x y
    apply Int.cast_injective (α := ℝ)
    change ((ΔU.cartanMatrix (sU (v x)) (sU (v y)) : ℤ) : ℝ) =
      ((ΔI.cartanMatrix x y : ℤ) : ℝ)
    rw [show ((ΔU.cartanMatrix (sU (v x)) (sU (v y)) : ℤ) : ℝ) =
      (IsKilling.rootSystem aU).pairing (sU (v x)) (sU (v y))
      from RootPairing.Base.algebraMap_cartanMatrixIn_apply ℤ ΔU _ _,
      show ((ΔI.cartanMatrix x y : ℤ) : ℝ) = (IsKilling.rootSystem aI).pairing x y
      from RootPairing.Base.algebraMap_cartanMatrixIn_apply ℤ ΔI x y,
      hpI, hlabel, hlabel, hpair, hU]
  have hfam (j : ΔI.support) :
      ∃ f : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ I,
        f ≠ 0 ∧ f sl2E ∈ rootSpace aI (j.val.val : aI → ℝ) ∧
        f sl2F ∈ rootSpace aI (-j.val.val : Weight ℝ aI I) ∧
        ∀ X, d (((f X : I) : D) : J) = φ (v j).val.val X := by
    let α := (v j).val.val
    have hα : (ν (IsKilling.coroot α.1)).im = 0 := hT (v j).val
    have hroot (x : c) : (rI j.1).1 x = α.1 (e ⟨x.1.1, x.2⟩) := by
      rw [hlabel]
      exact hev (v j).val x
    obtain ⟨g, hg, hgn, hgE, hgF⟩ := exists_derivedLeviRootHom a ν d hdi hd b e he
      α hα (rI j.1) hroot (φ α) (hφ α) (weightSpace_le_genWeightSpace L _ (hφE α))
      (hφF α)
    have hgI : (rI j.1) ∈ I.rootSet := hrI ▸ Set.mem_range_self j.1
    have hgEI : g sl2E ∈ I := hgI hgE
    have hneg : (-(rI j.1).1 : Weight ℝ c D) =
        ((IsKilling.rootSystem c).reflectionPerm (rI j.1) (rI j.1)).1 := by
      apply Weight.ext
      intro x
      have h := congrArg (fun f : Module.Dual ℝ c ↦ f x)
        ((IsKilling.rootSystem c).root_reflectionPerm (rI j.1) (rI j.1))
      rw [RootPairing.reflection_apply_self] at h
      exact h.symm
    have hgFI : g sl2F ∈ I := by
      rw [hneg] at hgF
      exact ((I.reflectionPerm_mem_rootSet_iff _ _).mpr hgI) hgF
    have hgHI : g sl2H ∈ I := by
      rw [← sl2_isSl2Triple.lie_e_f, g.map_lie]
      exact I.lie_mem hgFI
    let f : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ I :=
      { toFun := fun X ↦ ⟨g X, by
          rw [sl2_eq_generator_sum X, map_add, map_add, map_smul, map_smul, map_smul]
          exact I.add_mem (I.add_mem (I.smul_mem _ hgHI) (I.smul_mem _ hgEI)) (I.smul_mem _ hgFI)⟩
        map_add' := fun X Y ↦ Subtype.ext (g.map_add X Y)
        map_smul' := fun z X ↦ Subtype.ext (g.map_smul z X)
        map_lie' := fun {X Y} ↦ Subtype.ext (g.map_lie X Y) }
    refine ⟨f, fun hz ↦ hgn ?_, ?_, ?_, hg⟩
    · apply LieHom.ext
      intro X
      exact congrArg (fun z : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ I ↦ (z X : D)) hz
    · apply (mem_lieRootSpace_iff aI _ _).mpr
      intro x
      apply Subtype.ext
      change ⁅(x.1 : D), g sl2E⁆ = j.val.val x • g sl2E
      rw [← hevI j.1 x]
      exact IsKilling.lie_eq_smul_of_mem_rootSpace hgE ⟨x.1.1, x.2⟩
    · apply (mem_lieRootSpace_iff aI _ _).mpr
      intro x
      apply Subtype.ext
      change ⁅(x.1 : D), g sl2F⁆ = -(j.val.val x) • g sl2F
      rw [← hevI j.1 x]
      exact IsKilling.lie_eq_smul_of_mem_rootSpace hgF ⟨x.1.1, x.2⟩
  choose f hfn hFE hFF hfd using hfam
  obtain ⟨u, _, hu, _⟩ :=
    exists_lieEquiv_intertwining_simpleRootHoms ΔU ΔI u₀ hA ψ hψ hψE hψF f hfn hFE hFF
  refine ⟨u, fun j X ↦ ?_⟩
  rw [hu]
  simpa only [u₀, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using hfd (v.symm j) X

end Langlands.RealCoveringGroups
