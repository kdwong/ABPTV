import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAEvenGrassmannOrthogonalTypes
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalFixedReflectionExtension
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalDisjointReflectionExtension

/-! # Comparison of even orthogonal Grassmannian types -/

noncomputable section

open Matrix Module Representation LieAlgebra.Orthogonal
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing
set_option quotPrecheck false

local notation "T[" r "]" => (Fin (r + 1) ⊕ Fin (r + 1))
local notation "K[" J "]" => typeAGeneralLinearOrthogonalSubgroup J
local notation "SO[" J "]" => ↥(Matrix.specialOrthogonalGroup J ℝ)
local notation "S[" J "]" => LieSubalgebra.toSubmodule (so J ℝ)
local notation "Iₛ[" J "]" => 𝓘(ℝ, ↥S[J])
local notation "𝔨[" J "]" => GroupLieAlgebra Iₛ[J] SO[J]
local notation "L[" op "]" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix op)
local notation "N[" J "]" => (GeneralLinearGroup.det.comp (K[J]).subtype).ker
local notation "ιₛ[" U "]" => (N[U].subtype.comp
  (typeASpecialOrthogonalToDeterminantKernel (J := U)))
local notation "op[" r "]" => (orthogonalEvenOpposite (ι := Fin (r + 1)))
local notation "ho[" r "]" => (orthogonalEvenOpposite_involutive (ι := Fin (r + 1)))

local instance {J : Type*} [Fintype J] [DecidableEq J] :
    LieGroup Iₛ[J] (minSmoothness ℝ 3) SO[J] :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
private theorem orthogonalEquiv_of_connected_inclusions
    {J V V' W : Type*} [Fintype J] [DecidableEq J]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ K[J] V) [IsIrreducible ρ]
    (σ : Representation ℂ K[J] V') [IsIrreducible σ]
    (τ : Representation ℂ SO[J] W) [IsIrreducible τ]
    (j : τ.IntertwiningMap (ρ.comp ιₛ[J])) (hj : Function.Injective j)
    (k : τ.IntertwiningMap (σ.comp ιₛ[J])) (hk : Function.Injective k)
    (b : J) (v : W) (hv : v ≠ 0) :
    let g := typeAOrthogonalReflection b
    (Function.Surjective j ∧ Function.Surjective k ∧ ρ g (j v) = j v ∧ σ g (k v) = k v) ∨
    (Disjoint (LinearMap.range j.toLinearMap) (LinearMap.range ((ρ g).comp j.toLinearMap)) ∧
      Disjoint (LinearMap.range k.toLinearMap) (LinearMap.range ((σ g).comp k.toLinearMap))) →
    Nonempty (ρ.Equiv σ) := by
  intro g hcase
  let E := typeASpecialOrthogonalEquivDeterminantKernel (J := J)
  let μ : Representation ℂ N[J] W := τ.comp E.symm.toMonoidHom
  have hE (x : N[J]) : ιₛ[J] (E.symm x) = (x : K[J]) :=
    congrArg (fun y : N[J] ↦ (y : K[J])) (E.apply_symm_apply x)
  let jN : μ.IntertwiningMap (ρ.comp N[J].subtype) :=
    ⟨j.toLinearMap, fun x ↦ LinearMap.ext fun w ↦ by
      have h := j.isIntertwining τ (ρ.comp ιₛ[J]) (E.symm x) w
      change j (τ (E.symm x) w) = ρ (ιₛ[J] (E.symm x)) (j w) at h
      change j (τ (E.symm x) w) = ρ (x : K[J]) (j w)
      rwa [hE] at h⟩
  let kN : μ.IntertwiningMap (σ.comp N[J].subtype) :=
    ⟨k.toLinearMap, fun x ↦ LinearMap.ext fun w ↦ by
      have h := k.isIntertwining τ (σ.comp ιₛ[J]) (E.symm x) w
      change k (τ (E.symm x) w) = σ (ιₛ[J] (E.symm x)) (k w) at h
      change k (τ (E.symm x) w) = σ (x : K[J]) (k w)
      rwa [hE] at h⟩
  have hcos : ∀ x : K[J], x ∈ N[J] ∨ g⁻¹ * x ∈ N[J] :=
    typeAOrthogonal_mem_kernel_or_translate b
  rcases hcase with ⟨hjs, hks, hjv, hkv⟩ | ⟨hjd, hkd⟩
  · let : IsIrreducible μ :=
      (irreducible_comp_surjective_iff E.symm.toMonoidHom E.symm.surjective τ).mpr inferInstance
    let jE := jN.ofBijective ⟨hj, hjs⟩
    let kE := kN.ofBijective ⟨hk, hks⟩
    let : IsIrreducible (ρ.comp N[J].subtype) := by
      rw [irreducible_iff_isSimpleModule_asModule]
      let e := IntertwiningMap.equivLinearMapAsModule _ _ jE.symm.toIntertwiningMap
      exact IsSimpleModule.congr (LinearEquiv.ofBijective e jE.symm.bijective)
    let u := jE.symm.trans kE
    have he : u (j v) = k v := congrArg kE (jE.symm_apply_apply v)
    have hv' : j v ≠ 0 := fun h ↦ hv (hj (h.trans (map_zero j).symm))
    obtain ⟨u', _⟩ := exists_representationEquiv_of_fixed_reflection
      N[J] g hcos ρ σ u (j v) hv' hjv (by rw [he]; exact hkv)
    exact ⟨u'⟩
  · let : Nontrivial W := ⟨⟨v, 0, hv⟩⟩
    obtain ⟨u, _⟩ := exists_representationEquiv_of_disjoint_reflected_pair
      N[J] ρ σ μ g (typeAOrthogonalReflection_mul_self b) hcos jN kN hj hk hjd hkd
    exact ⟨u⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- An irreducible connected summand determines its orthogonal
Grassmannian extension, even when the two Grassmannians differ.

Blueprint: unitary_shimura.type_a_even_grassmann_common_summand
-/
theorem exists_typeAEvenGrassmannOrthogonalEquiv_of_common_summand
    (r q q' : ℕ) (hq : q ≤ r + 1) (hq' : q' ≤ r + 1)
    {V V' W : Type*}
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [AddCommGroup V'] [Module ℂ V'] [Module ℝ V'] [IsScalarTower ℝ ℂ V']
    [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
    (hV : Module.Finite ℂ V) (hV' : Module.Finite ℂ V') (hW : Module.Finite ℂ W)
    (ρ : Representation ℂ K[T[r]] V) [IsIrreducible ρ]
    (σ : Representation ℂ K[T[r]] V') [IsIrreducible σ]
    (hρ : IsSmoothFiniteRepresentation (I := Iₛ[T[r]]) hV (ρ.comp ιₛ[T[r]]))
    (hσ : IsSmoothFiniteRepresentation (I := Iₛ[T[r]]) hV' (σ.comp ιₛ[T[r]]))
    (τ : Representation ℂ SO[T[r]] W) [IsIrreducible τ]
    (j : τ.IntertwiningMap (ρ.comp ιₛ[T[r]])) (hj : Function.Injective j)
    (k : τ.IntertwiningMap (σ.comp ιₛ[T[r]])) (hk : Function.Injective k) :
    let x : Fin (r + 1) ↪ T[r] := ⟨Sum.inl, Sum.inl_injective⟩
    let B := typeAOrthogonalBlockSubgroup (typeAGrassmannCoordinateBlock x hq)
    let B' := typeAOrthogonalBlockSubgroup (typeAGrassmannCoordinateBlock x hq')
    let P := coind B.subtype (Representation.trivial ℂ B ℂ)
    let P' := coind B'.subtype (Representation.trivial ℂ B' ℂ)
    ∀ (f : ρ.IntertwiningMap P) (f' : σ.IntertwiningMap P'), f ≠ 0 → f' ≠ 0 →
      Nonempty (ρ.Equiv σ) := by
  intro x B B' P P' f f' hf hf'
  obtain ⟨hτ, e, φ, F, _, _, he, v, m, hv, _, hvD, hvR, _, _, _, hv₀, hv₁⟩ :=
    exists_typeAEvenGrassmannRestriction_cases r q hq hV hW ρ hρ τ j hj f hf
  obtain ⟨hτ', e', φ', F', _, _, he', w, n, hw, _, hwD, hwR, _, _, _, hw₀, hw₁⟩ :=
    exists_typeAEvenGrassmannRestriction_cases r q' hq' hV' hW σ hσ τ k hk f' hf'
  let Z (i : Fin (r + 1)) := Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ[T[r]])
    (typeACompactPlaneRotation (e i)) (typeACompactPlaneRotation_zero (e i))
  have hZ (i : Fin (r + 1)) : (φ.trans F) (Z i) =
      orthogonalPairingRootVector op[r] ho[r] (.inr i) (.inr i) := (he i).2.2
  have hZ' (i : Fin (r + 1)) : (φ'.trans F') (Z i) =
      orthogonalPairingRootVector op[r] ho[r] (.inr i) (.inr i) := by
    have hu := eq_grassmann_planeGenerator_of_endpoints (e i) (e' i)
      ((he i).1.trans (he' i).1.symm) ((he i).2.1.trans (he' i).2.1.symm)
    dsimp only [Z]
    rw [hu]
    exact (he' i).2.2
  obtain ⟨hmn, hspan⟩ := typeAEvenPairedHighestWeights_agree r hW τ hτ
    (φ.trans F) (φ'.trans F') Z hZ hZ' v w hv hw m n hvD hwD hvR hwR
  let b : T[r] := .inr (Fin.last r)
  let g := typeAOrthogonalReflection b
  apply orthogonalEquiv_of_connected_inclusions ρ σ τ j hj k hk b v hv
  by_cases hlast : m (Fin.last r) = 0
  · obtain ⟨hjs, hjv⟩ := hv₀ hlast
    obtain ⟨hks, hkw⟩ := hw₀ (hmn ▸ hlast)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hspan
    have hc₀ : c ≠ 0 := fun e ↦ hw (by rw [← hc, e, zero_smul])
    have hkv : σ g (k v) = k v := by
      apply smul_right_injective V' hc₀
      change c • σ g (k v) = c • k v
      calc
        c • σ g (k v) = σ g (k (c • v)) := by rw [map_smul, map_smul]
        _ = k (c • v) := by rw [hc]; exact hkw
        _ = c • k v := map_smul k c v
    exact Or.inl ⟨hjs, hks, hjv, hkv⟩
  · exact Or.inr ⟨hv₁ hlast, hw₁ (hmn ▸ hlast)⟩

end Langlands.RealCoveringGroups
