import LanglandsLean.RepresentationTheory.RealCoveringGroups.ConnectedAdjointIdeals
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactAdjointConjugacy
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FundamentalCartanNormalizer

/-!
# Fundamental Cartans in an original ideal and the original compact group

Home node: unitary_shimura.compact_ideal_cartan_conjugacy.
The compact source, target group, differential, and ideal are the original
objects. No Lie group or covering for an individual ideal is introduced.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {EG HG G EK HK K A : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G] [T2Space G]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK} [IK.Boundaryless]
  [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K]
  [T2Space K] [CompactSpace K] [ConnectedSpace K]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]

local notation "L" => GroupLieAlgebra IG G

attribute [local instance] finiteDimensionalGroupLieAlgebra

/-- The adjoint action of a fixed group element commutes with the
restriction of the differential to an invariant ideal. -/
theorem commutes_of_original_ideal_adjoint
    (θ : MulAut G) (hs : ContMDiff IG IG ∞ θ) (hi : ContMDiff IG IG ∞ θ.symm)
    (Q : LieIdeal ℝ L) (θQ : Q ≃ₗ⁅ℝ⁆ Q)
    (hθincl : ∀ X : Q, (θQ X : L) = mulAutDifferential θ hs hi (X : L))
    {g : G} (hg : θ g = g) (d : Q ≃ₗ⁅ℝ⁆ Q)
    (hd : ∀ X : Q, (d X : L) = LieGroups.lieAdjoint (I := IG) g (X : L))
    (X : Q) : θQ (d X) = d (θQ X) := by
  apply Subtype.ext
  rw [hθincl, hd, hd]
  change LieGroups.homLieDifferential (I := IG) (J := IG) θ.toMonoidHom
    (LieGroups.lieAdjoint (I := IG) g (X : L)) = _
  rw [LieGroups.homLieDifferential_adjoint θ.toMonoidHom hs]
  change LieGroups.lieAdjoint (I := IG) (θ g)
      (mulAutDifferential θ hs hi (X : L)) =
    LieGroups.lieAdjoint (I := IG) g (θQ X : L)
  rw [hg, ← hθincl]

/-- The original connected compact group conjugates the given fundamental
Cartans inside the original ideal, through its original ambient adjoint action.

Blueprint: unitary_shimura.compact_ideal_cartan_conjugacy
-/
theorem exists_compact_maps_ideal_fundamentalCartan
    (p : K →* G) (hp : ContMDiff IK IG ∞ p)
    (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
    (θ : MulAut G) (hs : ContMDiff IG IG ∞ θ) (hi : ContMDiff IG IG ∞ θ.symm)
    (hpf : ∀ k, θ (p k) = p k)
    (hrange : LinearMap.range (LieGroups.homLieHom p hp).toLinearMap =
      (fixedLieSubalgebra (mulAutDifferential θ hs hi)).toSubmodule)
    (Q : LieIdeal ℝ L) [IsKilling ℝ Q]
    (θQ : Q ≃ₗ⁅ℝ⁆ Q) (hθQ : IsCartanInvolution θQ)
    (hθincl : ∀ X : Q, (θQ X : L) = mulAutDifferential θ hs hi (X : L))
    (b₁ b₂ : LieSubalgebra ℝ Q) [b₁.IsCartanSubalgebra] [b₂.IsCartanSubalgebra]
    (hc₁ : ∀ X : fixedLieSubalgebra θQ,
      (∀ Y ∈ b₁ ⊓ fixedLieSubalgebra θQ, ⁅(X : Q), Y⁆ = 0) ↔ (X : Q) ∈ b₁)
    (hc₂ : ∀ X : fixedLieSubalgebra θQ,
      (∀ Y ∈ b₂ ⊓ fixedLieSubalgebra θQ, ⁅(X : Q), Y⁆ = 0) ↔ (X : Q) ∈ b₂) :
    ∃ (k : K) (c : Q ≃ₗ⁅ℝ⁆ Q),
      (∀ X : Q, (c X : L) = LieGroups.lieAdjoint (I := IG) (p k) (X : L)) ∧
        b₁.map c.toLieHom = b₂ := by
  let : CompleteSpace EG := FiniteDimensional.complete ℝ EG
  let : CompleteSpace EK := FiniteDimensional.complete ℝ EK
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  let ϑ := mulAutDifferential θ hs hi
  let U := Q.toLieSubalgebra ⊓ fixedLieSubalgebra ϑ
  let B := -killingForm ℝ L
  let C := p.range
  let t₁ := (b₁ ⊓ fixedLieSubalgebra θQ).map Q.incl
  let t₂ := (b₂ ⊓ fixedLieSubalgebra θQ).map Q.incl
  let : Finite ρ.ker := by rw [ρ.ker_eq_bot_iff.mpr hρi]; infer_instance
  have hdi : Function.Injective (LieGroups.homLieDifferential
      (I := IG) (J := 𝓘(ℝ, A)) ρ) := injective_mfderiv_of_finite_ker ρ hρ
  have hBs : B.IsSymm := ⟨fun X Y ↦ by
    change -traceForm ℝ L L X Y = -traceForm ℝ L L Y X
    rw [traceForm_comm]⟩
  have hskew (X Y Z : L) : B ⁅X, Y⁆ Z = -B Y ⁅X, Z⁆ := by
    change -traceForm ℝ L L ⁅X, Y⁆ Z = -(-traceForm ℝ L L Y ⁅X, Z⁆)
    rw [traceForm_apply_lie_apply']
  have hpos (X : L) (hX : X ∈ U) (hne : X ≠ 0) : 0 < B X X := by
    let x : Q := ⟨X, hX.1⟩
    have hxf : x ∈ fixedLieSubalgebra θQ := by
      apply (mem_fixedLieSubalgebra θQ x).mpr
      apply Subtype.ext
      rw [hθincl]
      exact (mem_fixedLieSubalgebra ϑ X).mp hX.2
    have hn : x ≠ 0 := fun hz ↦ hne (congrArg Subtype.val hz)
    have hh := hθQ.killingForm_neg hxf hn
    rw [LieIdeal.killingForm_eq] at hh
    exact neg_pos.mpr hh
  have hC : IsCompact (C : Set G) := by
    exact isCompact_range hp.continuous
  have hexp (Z : L) (hZ : Z ∈ U) (t : ℝ) : lieGroupExp (I := IG) (t • Z) ∈ C := by
    have hZd : Z ∈ LinearMap.range (LieGroups.homLieHom p hp).toLinearMap := by
      rw [hrange]
      exact hZ.2
    obtain ⟨Y, hY⟩ := hZd
    change (LieGroups.homLieHom p hp) Y = Z at hY
    refine ⟨lieGroupExp (I := IK) (t • Y), ?_⟩
    rw [lieGroupExp_naturality p hp]
    change lieGroupExp (I := IG) ((LieGroups.homLieHom p hp) (t • Y)) = _
    rw [map_smul, hY]
  have hU (g : G) (hg : g ∈ C) (X : L) (hX : X ∈ U) :
      LieGroups.lieAdjoint (I := IG) g X ∈ U := by
    obtain ⟨k, rfl⟩ := hg
    constructor
    · have hI := lieAdjoint_map_ideal_eq_of_connected p hp ρ hρ hρi Q k
      change LieGroups.lieAdjoint (I := IG) (p k) X ∈ Q.toSubmodule
      exact hI ▸ (show LieGroups.lieAdjoint (I := IG) (p k) X ∈
        Q.toSubmodule.map (LieGroups.lieAdjointEquiv (I := IG) (p k)).toLinearMap from
          ⟨X, hX.1, rfl⟩)
    · apply (mem_fixedLieSubalgebra ϑ _).mpr
      change LieGroups.homLieDifferential (I := IG) (J := IG) θ.toMonoidHom
        (LieGroups.lieAdjoint (I := IG) (p k) X) = _
      rw [LieGroups.homLieDifferential_adjoint θ.toMonoidHom hs]
      change LieGroups.lieAdjoint (I := IG) (θ (p k)) (ϑ X) =
        LieGroups.lieAdjoint (I := IG) (p k) X
      rw [hpf k, (mem_fixedLieSubalgebra ϑ X).mp hX.2]
  have htle (b : LieSubalgebra ℝ Q) :
      ((b ⊓ fixedLieSubalgebra θQ).map Q.incl) ≤ U := by
    rintro _ ⟨X, hX, rfl⟩
    refine ⟨X.property, ?_⟩
    apply (mem_fixedLieSubalgebra ϑ (X : L)).mpr
    rw [← hθincl, (mem_fixedLieSubalgebra θQ X).mp hX.2]
  have hcentral (b : LieSubalgebra ℝ Q)
      (hc : ∀ X : fixedLieSubalgebra θQ,
        (∀ Y ∈ b ⊓ fixedLieSubalgebra θQ, ⁅(X : Q), Y⁆ = 0) ↔ (X : Q) ∈ b)
      (X : L) (hX : X ∈ U) :
      (∀ Y ∈ (b ⊓ fixedLieSubalgebra θQ).map Q.incl, ⁅X, Y⁆ = 0) ↔
        X ∈ (b ⊓ fixedLieSubalgebra θQ).map Q.incl := by
    let x : Q := ⟨X, hX.1⟩
    have hxf : x ∈ fixedLieSubalgebra θQ := by
      apply (mem_fixedLieSubalgebra θQ x).mpr
      apply Subtype.ext
      rw [hθincl]
      exact (mem_fixedLieSubalgebra ϑ X).mp hX.2
    constructor
    · intro hx
      have hb : x ∈ b := (hc ⟨x, hxf⟩).mp (by
        intro Y hY
        exact Subtype.ext (hx (Y : L) ⟨Y, hY, rfl⟩))
      exact ⟨x, ⟨hb, hxf⟩, rfl⟩
    · rintro ⟨Y, hY, hYX⟩ Z ⟨W, hW, rfl⟩
      have hxy : x = Y := Subtype.ext hYX.symm
      exact congrArg Subtype.val ((hc ⟨x, hxf⟩).mpr (hxy ▸ hY.1) W hW)
  obtain ⟨g, hg, hmap⟩ := exists_lieAdjoint_maps_selfCentralizing_subalgebras
    ρ hρ hdi B hBs hskew C hC U hpos hexp hU t₁ t₂
      (htle b₁) (htle b₂) (hcentral b₁ hc₁) (hcentral b₂ hc₂)
  obtain ⟨k, rfl⟩ := hg
  let a := LieGroups.lieAdjointEquiv (I := IG) (p k)
  have hQa : Q.toLieSubalgebra.map a.toLieHom = Q.toLieSubalgebra := by
    apply LieSubalgebra.toSubmodule_injective
    exact lieAdjoint_map_ideal_eq_of_connected p hp ρ hρ hρi Q k
  let c : Q ≃ₗ⁅ℝ⁆ Q := a.ofSubalgebras Q.toLieSubalgebra Q.toLieSubalgebra hQa
  have hcincl (X : Q) : (c X : L) = a (X : L) := rfl
  have hc₁' := centralizes_fixedPart_iff_mem_of_selfCentralizing_fixedPart θQ hθQ b₁ hc₁
  have hc₂' := centralizes_fixedPart_iff_mem_of_selfCentralizing_fixedPart θQ hθQ b₂ hc₂
  refine ⟨k, c, hcincl, le_antisymm ?_ ?_⟩
  · rintro _ ⟨X, hX, rfl⟩
    apply (hc₂' (c X)).mp
    intro Y hY
    have hYL : (Y : L) ∈ t₂ := ⟨Y, hY, rfl⟩
    have hpre : (Y : L) ∈ t₁.map a.toLieHom := hmap.symm ▸ hYL
    obtain ⟨Z, ⟨W, hW, rfl⟩, hZY⟩ := hpre
    have hcWY : c W = Y := Subtype.ext hZY
    rw [← hcWY, ← c.map_lie, (hc₁' X).mpr hX W hW, map_zero]
  · intro Y hY
    refine ⟨c.symm Y, (hc₁' (c.symm Y)).mp ?_, c.apply_symm_apply Y⟩
    intro Z hZ
    have hZL : a (Z : L) ∈ t₂ := hmap ▸
      (show a (Z : L) ∈ t₁.map a.toLieHom from ⟨Z, ⟨Z, hZ, rfl⟩, rfl⟩)
    obtain ⟨W, hW, hWZ⟩ := hZL
    have hcZW : c Z = W := Subtype.ext hWZ.symm
    apply c.injective
    change c ⁅c.symm Y, Z⁆ = c 0
    rw [c.map_lie, c.apply_symm_apply, hcZW, map_zero]
    exact (hc₂' Y).mpr hY W hW

end Langlands.RealCoveringGroups
