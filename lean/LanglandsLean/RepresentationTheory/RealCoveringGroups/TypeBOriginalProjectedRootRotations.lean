import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalPrescribedRootRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalRootProjectionExp
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductRotationLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalRootWeights
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Prescribed type B rotations in the original compact projection -/

noncomputable section

open Matrix LieAlgebra LieAlgebra.Orthogonal LieModule
open Langlands.ClassicalAndExceptionalGroups
open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
  isCartanSubalgebra_typeBDiagonalCartan isTriangularizable_typeBDiagonalCartan

private theorem typeB_matched_long_planes {J V : Type*} [DecidableEq J]
    (q₀ : Fin 2 ⊕ V ≃ J) (i j : J) (hij : i ≠ j) :
    ∃ (p : Fin 2 ⊕ (Unit ⊕ V) ≃ Unit ⊕ J) (q : Fin 2 ⊕ V ≃ J),
      q (.inl 0) = i ∧ q (.inl 1) = j ∧
      (∀ k, p (.inl k) = Sum.inr (q (.inl k))) ∧
      ∀ k, p (.inr (.inr k)) = Sum.inr (q (.inr k)) := by
  let e₁ := Equiv.swap (q₀ (.inl 0)) i
  have h₁ : e₁ (q₀ (.inl 0)) = i := Equiv.swap_apply_left _ _
  have h₂ : e₁ (q₀ (.inl 1)) ≠ i := by
    intro he
    have hh := q₀.injective (e₁.injective (he.trans h₁.symm))
    exact (by decide : (1 : Fin 2) ≠ 0) (Sum.inl.inj hh)
  let e₂ := Equiv.swap (e₁ (q₀ (.inl 1))) j
  let q := (q₀.trans e₁).trans e₂
  let p := (Equiv.sumAssoc (Fin 2) Unit V).symm.trans
    ((Equiv.sumCongr (Equiv.sumComm (Fin 2) Unit) (Equiv.refl V)).trans
      ((Equiv.sumAssoc Unit (Fin 2) V).trans (Equiv.sumCongr (Equiv.refl Unit) q)))
  refine ⟨p, q, ?_, ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · change e₂ (e₁ (q₀ (.inl 0))) = i
    rw [h₁]
    exact Equiv.swap_apply_of_ne_of_ne h₂.symm hij
  · exact Equiv.swap_apply_left _ _

private theorem typeB_matched_short_plane {J V : Type*} [DecidableEq J]
    (q₀ : Fin 2 ⊕ V ≃ J) (i : J) :
    ∃ (p : Fin 2 ⊕ (Unit ⊕ V) ≃ Unit ⊕ J) (q : Unit ⊕ (Unit ⊕ V) ≃ J),
      q (.inl ()) = i ∧ p (.inl 1) = Sum.inr (q (.inl ())) ∧
      ∀ k, p (.inr k) = Sum.inr (q (.inr k)) := by
  let e := (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm.trans
    (Equiv.sumCongr finOneEquiv finOneEquiv)
  let q₁ := (Equiv.sumAssoc Unit Unit V).symm.trans
    ((Equiv.sumCongr e.symm (Equiv.refl V)).trans q₀)
  let q := q₁.trans (Equiv.swap (q₁ (.inl ())) i)
  let p := (Equiv.sumCongr e (Equiv.refl (Unit ⊕ V))).trans
    ((Equiv.sumAssoc Unit Unit (Unit ⊕ V)).trans (Equiv.sumCongr (Equiv.refl Unit) q))
  refine ⟨p, q, Equiv.swap_apply_left _ _, ?_, fun _ ↦ rfl⟩
  have he : e (1 : Fin 2) = Sum.inr () := rfl
  change (Equiv.sumCongr (Equiv.refl Unit) q)
    (Equiv.sumAssoc Unit Unit (Unit ⊕ V) (.inl (e 1))) = _
  rw [he]
  rfl

variable {E X G F Y H C Z K V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] {I : ModelWithCorners ℝ E X}
  [Group G] [TopologicalSpace G] [ChartedSpace X G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace Y]
  {I₀ : ModelWithCorners ℝ F Y}
  [Group H] [TopologicalSpace H] [ChartedSpace Y H] [LieGroup I₀ ∞ H]
  [BoundarylessManifold I₀ H] [T2Space H]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [TopologicalSpace Z]
  {IK : ModelWithCorners ℝ C Z}
  [Group K] [TopologicalSpace K] [ChartedSpace Z K] [LieGroup IK ∞ K] [CompactSpace K]
  [Fintype V] [DecidableEq V] {r : ℕ}

local notation "𝔤" => GroupLieAlgebra I G
local notation "Jᵦ" => Fin r
local notation "T" => Unit ⊕ Jᵦ
local notation "M" => Matrix (T ⊕ Jᵦ) (T ⊕ Jᵦ) ℝ
local notation "B₀" => (typeBDiagonalCartan : LieSubalgebra ℝ (typeB Jᵦ ℝ))
local notation "K₀" => Matrix.specialOrthogonalGroup T ℝ × Matrix.specialOrthogonalGroup Jᵦ ℝ

local instance typeBProjectedAmbientRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance typeBProjectedAmbientFinite : FiniteDimensional ℝ 𝔤 := by
  change FiniteDimensional ℝ E
  infer_instance

local instance (priority := 2000) typeBProjectedMatrixTopology : TopologicalSpace M :=
  let n : NormedAddCommGroup M := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

local instance typeBProjectedMatrixComplete : CompleteSpace M := FiniteDimensional.complete ℝ _

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- For the original paired type B root coordinates, every projected
normalized compact rotation is a paired or doubled plane rotation,
possibly with the parameter reversed.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem IsNormalizedRootRotation.typeB_compactCurve_eq_standard
    [IsKilling ℝ 𝔤] [IsKilling ℝ (typeB Jᵦ ℝ)]
    {i : K →* G} {φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤} {γ : ℝ → K}
    (hγ : IsNormalizedRootRotation (IG := I) (IK := IK) i φ γ)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (θ : MulAut G) (hθ : ContMDiff I I ∞ θ) (hθi : ContMDiff I I ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (α : a.root) (hφ : IsNormalizedRootHom (IG := I) (IC := IK) a i θ hθ hθi α φ)
    (D : 𝔤 ≃ₗ⁅ℝ⁆ so' T Jᵦ ℝ)
    (hDθ : ∀ X, (D (mulAutDifferential θ hθ hθi X) : M) = -(D X : M)ᵀ)
    (x : a ≃ₗ[ℝ] (Jᵦ → ℝ))
    (hx : ∀ H : a, (D (H : 𝔤) : M) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal Function.Embedding.inr (x H))
        (orthogonalProductSplitDiagonal Function.Embedding.inr (x H))ᵀ 0)
    (u : a.root ≃ (B₀).root)
    (hu : ∀ (α : a.root) (H : a), α.1 H = (u α).1 (typeBDiagonalLinearEquiv (-(x H))))
    (q₀ : Fin 2 ⊕ V ≃ Jᵦ)
    (p : H →* G) (hp : ContMDiff I₀ I ∞ p) (hpi : Function.Injective p)
    (hps : Function.Surjective (LieGroups.homLieDifferential (I := I₀) (J := I) p))
    (f : H →* Mˣ) (hf : ContMDiff I₀ 𝓘(ℝ, M) ∞ f)
    (hd : ∀ X, matrixGroupLieDifferential f hf X =
      (D (LieGroups.homLieDifferential (I := I₀) (J := I) p X) : M))
    (g : ℝ → H) (hg : ∀ t, p (g t) = i (γ t))
    (η : ℝ → K₀)
    (hη : ∀ t, (f (g t) : M) = orthogonalProductBlockMatrix (η t)) :
    (∃ (e : Fin 2 ⊕ (Unit ⊕ V) ≃ T) (q : Fin 2 ⊕ V ≃ Jᵦ) (δ : ℝ), (δ = 1 ∨ δ = -1) ∧
      ((∀ t, η t = orthogonalPairedPlaneRotation e q δ t) ∨
        (∀ t, η t = orthogonalPairedPlaneRotation e q δ (-t)))) ∨
    (∃ e : Fin 2 ⊕ (Unit ⊕ V) ≃ T,
      (∀ t, η t = orthogonalDoubledPlaneRotation (Q := Jᵦ) e t) ∨
        (∀ t, η t = orthogonalDoubledPlaneRotation (Q := Jᵦ) e (-t))) := by
  let d := (so' T Jᵦ ℝ).incl.comp D.toLieHom
  have compare (β : ℝ → K₀)
      (hβ : (∀ t, NormedSpace.exp (D (t • normalizedRootGenerator φ) : M) =
          orthogonalProductBlockMatrix (β t)) ∨
        (∀ t, NormedSpace.exp (D (t • normalizedRootGenerator φ) : M) =
          orthogonalProductBlockMatrix (β (-t)))) :
      (∀ t, η t = β t) ∨ (∀ t, η t = β (-t)) :=
    hγ.compactCurve_eq_or_reverse_of_blockExponentials hφ.1 p hp hpi hps f hf d hd g hg
      η β hη hβ
  have hroots := (typeB_pairedRootWeights_iff a x u hu (α.1 : a → ℝ)).mp
    ⟨α, fun _ ↦ rfl⟩
  rcases hroots with ⟨i₁, s, hs, hroot⟩ | ⟨i₁, i₂, hne, s, z, hs, hz, hroot⟩
  · obtain ⟨e, q, hq, he, hrest⟩ := typeB_matched_short_plane q₀ i₁
    have hα (H : a) : s * α.1 H = x H (q (.inl ())) := by
      rw [hroot H, hq]
      rcases hs with rfl | rfl <;> simp
    have hb := IsNormalizedRootHom.matrixExp_eq_orthogonalShortPlaneRotation
      a θ hθ hθi hneg α hφ D hDθ Function.Embedding.inr x hx e q
        (Function.Embedding.refl _) he hrest s hs hα
    exact Or.inr ⟨e, compare (orthogonalDoubledPlaneRotation (Q := Jᵦ) e) hb⟩
  · obtain ⟨e, q, hq₁, hq₂, he, hrest⟩ := typeB_matched_long_planes q₀ i₁ i₂ hne
    let b := decide (s = z)
    let δ : ℝ := if b then -1 else 1
    have hα (H : a) : s * α.1 H =
        if b then x H (q (.inl 0)) + x H (q (.inl 1))
        else x H (q (.inl 0)) - x H (q (.inl 1)) := by
      rw [hroot H, hq₁, hq₂]
      rcases hs with rfl | rfl <;> rcases hz with rfl | rfl <;>
        norm_num [b, mul_add, sub_eq_add_neg]
    have hb := IsNormalizedRootHom.matrixExp_eq_orthogonalLongPlaneRotations
      a θ hθ hθi hneg α hφ D hDθ Function.Embedding.inr x hx b e q
        Function.Embedding.inr he hrest s hs hα
    have hδ : δ = 1 ∨ δ = -1 := by
      by_cases hb₁ : b = true <;> simp [δ, hb₁]
    refine Or.inl ⟨e, q, δ, hδ, compare (orthogonalPairedPlaneRotation e q δ) ?_⟩
    by_cases hb₁ : b = true <;> simpa [δ, hb₁, orthogonalPairedPlaneRotation] using hb

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- The projected family of prescribed type B root rotations contains
both relative orientations on one fixed pair of long-root planes and
a doubled short-root plane, up to overall parameter reversal.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem exists_typeB_referenceCompactCurves
    [IsKilling ℝ 𝔤] [IsKilling ℝ (typeB Jᵦ ℝ)]
    (i : K →* G) (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (θ : MulAut G) (hθ : ContMDiff I I ∞ θ) (hθi : ContMDiff I I ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : ∀ α, IsNormalizedRootHom (IG := I) (IC := IK) a i θ hθ hθi α (φ α))
    (γ : a.root → ℝ → K)
    (hγ : ∀ α, IsNormalizedRootRotation (IG := I) (IK := IK) i (φ α) (γ α))
    (D : 𝔤 ≃ₗ⁅ℝ⁆ so' T Jᵦ ℝ)
    (hDθ : ∀ X, (D (mulAutDifferential θ hθ hθi X) : M) = -(D X : M)ᵀ)
    (x : a ≃ₗ[ℝ] (Jᵦ → ℝ))
    (hx : ∀ H : a, (D (H : 𝔤) : M) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal Function.Embedding.inr (x H))
        (orthogonalProductSplitDiagonal Function.Embedding.inr (x H))ᵀ 0)
    (u : a.root ≃ (B₀).root)
    (hu : ∀ (α : a.root) (H : a), α.1 H = (u α).1 (typeBDiagonalLinearEquiv (-(x H))))
    (q₀ : Fin 2 ⊕ V ≃ Jᵦ)
    (p : H →* G) (hp : ContMDiff I₀ I ∞ p) (hpi : Function.Injective p)
    (hps : Function.Surjective (LieGroups.homLieDifferential (I := I₀) (J := I) p))
    (f : H →* Mˣ) (hf : ContMDiff I₀ 𝓘(ℝ, M) ∞ f)
    (hd : ∀ X, matrixGroupLieDifferential f hf X =
      (D (LieGroups.homLieDifferential (I := I₀) (J := I) p X) : M))
    (g : a.root → ℝ → H) (hg : ∀ α t, p (g α t) = i (γ α t))
    (η : a.root → ℝ → K₀)
    (hη : ∀ α t, (f (g α t) : M) = orthogonalProductBlockMatrix (η α t)) :
    ∃ (e e' : Fin 2 ⊕ (Unit ⊕ V) ≃ T) (q : Fin 2 ⊕ V ≃ Jᵦ),
      (∀ δ : ℝ, δ = 1 ∨ δ = -1 → ∃ α,
        (∀ t, η α t = orthogonalPairedPlaneRotation e q δ t) ∨
          ∀ t, η α t = orthogonalPairedPlaneRotation e q δ (-t)) ∧
      ∃ α, (∀ t, η α t = orthogonalDoubledPlaneRotation (Q := Jᵦ) e' t) ∨
        ∀ t, η α t = orthogonalDoubledPlaneRotation (Q := Jᵦ) e' (-t) := by
  let d := (so' T Jᵦ ℝ).incl.comp D.toLieHom
  have compare (α : a.root) (β : ℝ → K₀)
      (hβ : (∀ t, NormedSpace.exp (D (t • normalizedRootGenerator (φ α)) : M) =
          orthogonalProductBlockMatrix (β t)) ∨
        (∀ t, NormedSpace.exp (D (t • normalizedRootGenerator (φ α)) : M) =
          orthogonalProductBlockMatrix (β (-t)))) :
      (∀ t, η α t = β t) ∨ (∀ t, η α t = β (-t)) :=
    (hγ α).compactCurve_eq_or_reverse_of_blockExponentials (hφ α).1 p hp hpi hps f hf d hd
      (g α) (hg α) (η α) β (hη α) hβ
  let j₀ := q₀ (.inl 0)
  let j₁ := q₀ (.inl 1)
  have hne : j₀ ≠ j₁ := fun he ↦
    (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj (q₀.injective he))
  obtain ⟨e, q, hq₀, hq₁, he, hrest⟩ := typeB_matched_long_planes q₀ j₀ j₁ hne
  obtain ⟨e', q', hq', he', hrest'⟩ := typeB_matched_short_plane q₀ j₀
  refine ⟨e, e', q, ?_, ?_⟩
  · have long (b : Bool) : ∃ α : a.root,
        (∀ t, η α t = orthogonalPairedPlaneRotation e q (if b then -1 else 1) t) ∨
          ∀ t, η α t = orthogonalPairedPlaneRotation e q (if b then -1 else 1) (-t) := by
      let s : ℝ := if b then 1 else -1
      have hs : s = 1 ∨ s = -1 := by by_cases hb : b = true <;> simp [s, hb]
      obtain ⟨α, hα⟩ := (typeB_pairedRootWeights_iff a x u hu
        (fun X ↦ x X j₀ + s * x X j₁)).mpr (Or.inr
          ⟨j₀, j₁, hne, 1, s, Or.inl rfl, hs, fun X ↦ by rw [one_mul]⟩)
      have hw (X : a) : (1 : ℝ) * α.1 X =
          if b then x X (q (.inl 0)) + x X (q (.inl 1))
          else x X (q (.inl 0)) - x X (q (.inl 1)) := by
        rw [hα X, hq₀, hq₁]
        by_cases hb : b = true <;> simp [s, hb, sub_eq_add_neg]
      have hc := IsNormalizedRootHom.matrixExp_eq_orthogonalLongPlaneRotations
        a θ hθ hθi hneg α (hφ α) D hDθ Function.Embedding.inr x hx b e q
          Function.Embedding.inr he hrest 1 (Or.inl rfl) hw
      refine ⟨α, compare α (orthogonalPairedPlaneRotation e q (if b then -1 else 1)) ?_⟩
      cases b <;> simpa [orthogonalPairedPlaneRotation] using hc
    rintro δ (rfl | rfl)
    · exact long false
    · exact long true
  · obtain ⟨α, hα⟩ := (typeB_pairedRootWeights_iff a x u hu (fun X ↦ x X j₀)).mpr
      (Or.inl ⟨j₀, 1, Or.inl rfl, fun X ↦ (one_mul (x X j₀)).symm⟩)
    have hw (X : a) : (1 : ℝ) * α.1 X = x X (q' (.inl ())) := by
      rw [one_mul, hα X, hq']
    have hc := IsNormalizedRootHom.matrixExp_eq_orthogonalShortPlaneRotation
      a θ hθ hθi hneg α (hφ α) D hDθ Function.Embedding.inr x hx e' q'
        (Function.Embedding.refl _) he' hrest' 1 (Or.inl rfl) hw
    exact ⟨α, compare α (orthogonalDoubledPlaneRotation (Q := Jᵦ) e') hc⟩


set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- The reference rotations in type B retain the signed root evaluations:
the two paired rotations correspond to signed sums, and the doubled
rotation corresponds to the prescribed first coordinate. -/
theorem exists_typeB_referenceCompactCurves_with_weights
    [IsKilling ℝ 𝔤] [IsKilling ℝ (typeB Jᵦ ℝ)]
    (i : K →* G) (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (θ : MulAut G) (hθ : ContMDiff I I ∞ θ) (hθi : ContMDiff I I ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : ∀ α, IsNormalizedRootHom (IG := I) (IC := IK) a i θ hθ hθi α (φ α))
    (γ : a.root → ℝ → K)
    (hγ : ∀ α, IsNormalizedRootRotation (IG := I) (IK := IK) i (φ α) (γ α))
    (D : 𝔤 ≃ₗ⁅ℝ⁆ so' T Jᵦ ℝ)
    (hDθ : ∀ X, (D (mulAutDifferential θ hθ hθi X) : M) = -(D X : M)ᵀ)
    (x : a ≃ₗ[ℝ] (Jᵦ → ℝ))
    (hx : ∀ H : a, (D (H : 𝔤) : M) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal Function.Embedding.inr (x H))
        (orthogonalProductSplitDiagonal Function.Embedding.inr (x H))ᵀ 0)
    (u : a.root ≃ (B₀).root)
    (hu : ∀ (α : a.root) (H : a), α.1 H = (u α).1 (typeBDiagonalLinearEquiv (-(x H))))
    (q₀ : Fin 2 ⊕ V ≃ Jᵦ)
    (p : H →* G) (hp : ContMDiff I₀ I ∞ p) (hpi : Function.Injective p)
    (hps : Function.Surjective (LieGroups.homLieDifferential (I := I₀) (J := I) p))
    (f : H →* Mˣ) (hf : ContMDiff I₀ 𝓘(ℝ, M) ∞ f)
    (hd : ∀ X, matrixGroupLieDifferential f hf X =
      (D (LieGroups.homLieDifferential (I := I₀) (J := I) p X) : M))
    (g : a.root → ℝ → H) (hg : ∀ α t, p (g α t) = i (γ α t))
    (η : a.root → ℝ → K₀)
    (hη : ∀ α t, (f (g α t) : M) = orthogonalProductBlockMatrix (η α t)) :
    ∃ (e e' : Fin 2 ⊕ (Unit ⊕ V) ≃ T) (q : Fin 2 ⊕ V ≃ Jᵦ),
      (∀ δ : ℝ, δ = 1 ∨ δ = -1 → ∃ α,
        (∃ s : ℝ, (s = 1 ∨ s = -1) ∧
          ∀ X : a, α.1 X = x X (q₀ (.inl 0)) + s * x X (q₀ (.inl 1))) ∧
        ((∀ t, η α t = orthogonalPairedPlaneRotation e q δ t) ∨
          ∀ t, η α t = orthogonalPairedPlaneRotation e q δ (-t))) ∧
      ∃ α, (∀ X : a, α.1 X = x X (q₀ (.inl 0))) ∧
        ((∀ t, η α t = orthogonalDoubledPlaneRotation (Q := Jᵦ) e' t) ∨
          ∀ t, η α t = orthogonalDoubledPlaneRotation (Q := Jᵦ) e' (-t)) := by
  let d := (so' T Jᵦ ℝ).incl.comp D.toLieHom
  have compare (α : a.root) (β : ℝ → K₀)
      (hβ : (∀ t, NormedSpace.exp (D (t • normalizedRootGenerator (φ α)) : M) =
          orthogonalProductBlockMatrix (β t)) ∨
        (∀ t, NormedSpace.exp (D (t • normalizedRootGenerator (φ α)) : M) =
          orthogonalProductBlockMatrix (β (-t)))) :
      (∀ t, η α t = β t) ∨ (∀ t, η α t = β (-t)) :=
    (hγ α).compactCurve_eq_or_reverse_of_blockExponentials (hφ α).1 p hp hpi hps f hf d hd
      (g α) (hg α) (η α) β (hη α) hβ
  let j₀ := q₀ (.inl 0)
  let j₁ := q₀ (.inl 1)
  have hne : j₀ ≠ j₁ := fun he ↦
    (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj (q₀.injective he))
  obtain ⟨e, q, hq₀, hq₁, he, hrest⟩ := typeB_matched_long_planes q₀ j₀ j₁ hne
  obtain ⟨e', q', hq', he', hrest'⟩ := typeB_matched_short_plane q₀ j₀
  refine ⟨e, e', q, ?_, ?_⟩
  · have long (b : Bool) : ∃ α : a.root,
        (∃ s : ℝ, (s = 1 ∨ s = -1) ∧
          ∀ X : a, α.1 X = x X j₀ + s * x X j₁) ∧
        ((∀ t, η α t = orthogonalPairedPlaneRotation e q (if b then -1 else 1) t) ∨
          ∀ t, η α t = orthogonalPairedPlaneRotation e q (if b then -1 else 1) (-t)) := by
      let s : ℝ := if b then 1 else -1
      have hs : s = 1 ∨ s = -1 := by by_cases hb : b = true <;> simp [s, hb]
      obtain ⟨α, hα⟩ := (typeB_pairedRootWeights_iff a x u hu
        (fun X ↦ x X j₀ + s * x X j₁)).mpr (Or.inr
          ⟨j₀, j₁, hne, 1, s, Or.inl rfl, hs, fun X ↦ by rw [one_mul]⟩)
      have hw (X : a) : (1 : ℝ) * α.1 X =
          if b then x X (q (.inl 0)) + x X (q (.inl 1))
          else x X (q (.inl 0)) - x X (q (.inl 1)) := by
        rw [hα X, hq₀, hq₁]
        by_cases hb : b = true <;> simp [s, hb, sub_eq_add_neg]
      have hc := IsNormalizedRootHom.matrixExp_eq_orthogonalLongPlaneRotations
        a θ hθ hθi hneg α (hφ α) D hDθ Function.Embedding.inr x hx b e q
          Function.Embedding.inr he hrest 1 (Or.inl rfl) hw
      refine ⟨α, ⟨s, hs, hα⟩, compare α (orthogonalPairedPlaneRotation e q (if b then -1 else 1)) ?_⟩
      cases b <;> simpa [orthogonalPairedPlaneRotation] using hc
    rintro δ (rfl | rfl)
    · exact long false
    · exact long true
  · obtain ⟨α, hα⟩ := (typeB_pairedRootWeights_iff a x u hu (fun X ↦ x X j₀)).mpr
      (Or.inl ⟨j₀, 1, Or.inl rfl, fun X ↦ (one_mul (x X j₀)).symm⟩)
    have hw (X : a) : (1 : ℝ) * α.1 X = x X (q' (.inl ())) := by
      rw [one_mul, hα X, hq']
    have hc := IsNormalizedRootHom.matrixExp_eq_orthogonalShortPlaneRotation
      a θ hθ hθi hneg α (hφ α) D hDθ Function.Embedding.inr x hx e' q'
        (Function.Embedding.refl _) he' hrest' 1 (Or.inl rfl) hw
    exact ⟨α, hα, compare α (orthogonalDoubledPlaneRotation (Q := Jᵦ) e') hc⟩


section RankOne

local notation "J₁" => Fin 1
local notation "T₁" => Unit ⊕ J₁
local notation "M₁" => Matrix (T₁ ⊕ J₁) (T₁ ⊕ J₁) ℝ
local notation "B₁" => (typeBDiagonalCartan : LieSubalgebra ℝ (typeB J₁ ℝ))
local notation "K₁" => Matrix.specialOrthogonalGroup T₁ ℝ × Matrix.specialOrthogonalGroup J₁ ℝ

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2100000 in
/-- In rank one each normalized root rotation projects to the doubled positive
plane rotation, up to reversal of its parameter. -/
theorem IsNormalizedRootRotation.typeB_rankOne_compactCurve_eq_standard
    [IsKilling ℝ 𝔤] [IsKilling ℝ (typeB J₁ ℝ)]
    {i : K →* G} {φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤} {γ : ℝ → K}
    (hγ : IsNormalizedRootRotation (IG := I) (IK := IK) i φ γ)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (θ : MulAut G) (hθ : ContMDiff I I ∞ θ) (hθi : ContMDiff I I ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (α : a.root) (hφ : IsNormalizedRootHom (IG := I) (IC := IK) a i θ hθ hθi α φ)
    (D : 𝔤 ≃ₗ⁅ℝ⁆ so' T₁ J₁ ℝ)
    (hDθ : ∀ X, (D (mulAutDifferential θ hθ hθi X) : M₁) = -(D X : M₁)ᵀ)
    (x : a ≃ₗ[ℝ] (J₁ → ℝ))
    (hx : ∀ H : a, (D (H : 𝔤) : M₁) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal Function.Embedding.inr (x H))
        (orthogonalProductSplitDiagonal Function.Embedding.inr (x H))ᵀ 0)
    (u : a.root ≃ (B₁).root)
    (hu : ∀ (α : a.root) (H : a), α.1 H = (u α).1 (typeBDiagonalLinearEquiv (-(x H))))
    (p : H →* G) (hp : ContMDiff I₀ I ∞ p) (hpi : Function.Injective p)
    (hps : Function.Surjective (LieGroups.homLieDifferential (I := I₀) (J := I) p))
    (f : H →* M₁ˣ) (hf : ContMDiff I₀ 𝓘(ℝ, M₁) ∞ f)
    (hd : ∀ X, matrixGroupLieDifferential f hf X =
      (D (LieGroups.homLieDifferential (I := I₀) (J := I) p X) : M₁))
    (g : ℝ → H) (hg : ∀ t, p (g t) = i (γ t))
    (η : ℝ → K₁)
    (hη : ∀ t, (f (g t) : M₁) = orthogonalProductBlockMatrix (η t)) :
    ∃ e : Fin 2 ⊕ Fin 0 ≃ T₁,
      (∀ t, η t = orthogonalDoubledPlaneRotation (Q := J₁) e t) ∨
        (∀ t, η t = orthogonalDoubledPlaneRotation (Q := J₁) e (-t)) := by
  let d := (so' T₁ J₁ ℝ).incl.comp D.toLieHom
  have hroots := (typeB_pairedRootWeights_iff a x u hu (α.1 : a → ℝ)).mp
    ⟨α, fun _ ↦ rfl⟩
  rcases hroots with ⟨i, s, hs, hroot⟩ | ⟨i, j, hij, _⟩
  · let q : Unit ⊕ Fin 0 ≃ J₁ := (Equiv.sumEmpty Unit (Fin 0)).trans finOneEquiv.symm
    let e : Fin 2 ⊕ Fin 0 ≃ T₁ :=
      ((Equiv.sumEmpty (Fin 2) (Fin 0)).trans
        (finSumFinEquiv (m := 1) (n := 1)).symm).trans
          (Equiv.sumCongr finOneEquiv (Equiv.refl _))
    have he : e (.inl 1) = Sum.inr (q (.inl ())) := rfl
    have hrest (k : Fin 0) : e (.inr k) = Sum.inr (q (.inr k)) :=
      (Nat.not_lt_zero _ k.isLt).elim
    have hα (H : a) : s * α.1 H = x H (q (.inl ())) := by
      rw [hroot H, Subsingleton.elim (q (.inl ())) i]
      rcases hs with rfl | rfl <;> simp
    have hb := IsNormalizedRootHom.matrixExp_eq_orthogonalShortPlaneRotation
      a θ hθ hθi hneg α hφ D hDθ Function.Embedding.inr x hx e q
        (Function.Embedding.refl _) he hrest s hs hα
    exact ⟨e, hγ.compactCurve_eq_or_reverse_of_blockExponentials hφ.1 p hp hpi hps f hf d hd g hg
      η (orthogonalDoubledPlaneRotation (Q := J₁) e) hη hb⟩
  · exact (hij (Subsingleton.elim i j)).elim

end RankOne

end Langlands.RealCoveringGroups
