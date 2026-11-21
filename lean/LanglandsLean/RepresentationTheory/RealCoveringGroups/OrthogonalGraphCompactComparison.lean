import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactComparisonCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalGraphCompactImage

/-! # Compact covering projections on the orthogonal graph -/

noncomputable section

open Matrix Topology
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing

variable {T J : Type*} [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]

local notation "M" => Matrix (T ⊕ J) (T ⊕ J) ℝ
local notation "SO" X => (Matrix.specialOrthogonalGroup X ℝ : Type _)
local notation "Kₘ" => ((SO T) × (SO J))
set_option quotPrecheck false in
local notation "Vₘ" X => ↥(LieAlgebra.Orthogonal.so X ℝ).toSubmodule
set_option quotPrecheck false in
local notation "Iₘ" => ModelWithCorners.prod 𝓘(ℝ, Vₘ T) 𝓘(ℝ, Vₘ J)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- The common inverse image of the original compact subgroup has local
diffeomorphisms to it and to the standard special orthogonal product.

Blueprint: unitary_shimura.type_d_original_cartan
-/
theorem exists_orthogonalGraphCompactComparison
    {S G V : Type*} [Group S] [TopologicalSpace S] [T2Space S] [IsTopologicalGroup S]
    [Group G] [TopologicalSpace G] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (p : S →* G) (hp : IsCoveringMap p) (hps : Function.Surjective p) [Finite p.ker]
    (A K : Subgroup G) [ChartedSpace V K] [LieGroup 𝓘(ℝ, V) ∞ K] [CompactSpace K]
    [Finite ↥(A ⊓ K)] (f : S →* Mˣ) (hf : Continuous f)
    (hkerA : f.ker ≤ A.comap p) (hkerC : f.ker ≤ Subgroup.center S)
    (hImage : (K.comap p).map f = (orthogonalProductBlockUnits (T := T) (J := J)).range) :
    let L := K.comap p
    ∃ (hL : CompactSpace L) (s : ChartedSpace V L) (c : L →* Kₘ),
      let := hL
      let := s
      ∃ hLie : LieGroup 𝓘(ℝ, V) ∞ L,
        let := hLie
        IsLocalDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (p.subgroupComap K) ∧
        IsLocalDiffeomorph 𝓘(ℝ, V) Iₘ ∞ c ∧ Function.Surjective c ∧
        c.ker ≤ Subgroup.center L ∧
        ∀ x : L, (f x.val : M) = orthogonalProductBlockMatrix (c x) := by
  classical
  intro L
  let j := orthogonalProductBlockUnits (T := T) (J := J)
  let fj : L →* j.range := (f.comp L.subtype).codRestrict j.range (fun z ↦ by
    rw [← hImage]
    exact ⟨z.val, z.property, rfl⟩)
  let e : Kₘ ≃* j.range := MulEquiv.ofBijective j.rangeRestrict
    ⟨fun x y h ↦ orthogonalProductBlockUnits_injective (congrArg Subtype.val h),
      fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  let c := e.symm.toMonoidHom.comp fj
  have hc (x : L) : j (c x) = f x.val := congrArg Subtype.val (e.apply_symm_apply (fj x))
  have hMatrix (x : L) : (f x.val : M) = orthogonalProductBlockMatrix (c x) :=
    (congrArg (fun z : Mˣ ↦ (z : M)) (hc x)).symm
  have hcs : Function.Surjective c := by
    intro y
    have hy : j y ∈ L.map f := by
      rw [hImage]
      exact ⟨y, rfl⟩
    obtain ⟨z, hz, hzy⟩ := hy
    exact ⟨⟨z, hz⟩, orthogonalProductBlockUnits_injective ((hc ⟨z, hz⟩).trans hzy)⟩
  have hentry (i j : T ⊕ J) : Continuous (fun z : L ↦ (f z.val : M) i j) :=
    ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.continuous.comp
      (Units.continuous_val.comp hf)).comp continuous_subtype_val
  have hcc : Continuous c := by
    apply Continuous.prodMk
    · apply continuous_induced_rng.mpr
      apply continuous_matrix
      intro i j
      exact (hentry (.inl i) (.inl j)).congr
        (fun z ↦ congrArg (fun m : M ↦ m (.inl i) (.inl j)) (hMatrix z))
    · apply continuous_induced_rng.mpr
      apply continuous_matrix
      intro i j
      exact (hentry (.inr i) (.inr j)).congr
        (fun z ↦ congrArg (fun m : M ↦ m (.inr i) (.inr j)) (hMatrix z))
  let hL : CompactSpace L := compactSpace_comap_of_covering_finite_ker p hps hp K
  let := hL
  let p₀ := p.subgroupComap K
  have hp₀ : IsCoveringMap p₀ := hp.restrictPreimage (K : Set G)
  let s := localHomeomorphPullbackChartedSpace (V := V) hp₀.isLocalHomeomorph
  let := s
  let hLie : LieGroup 𝓘(ℝ, V) ∞ L := localHomeomorphPullback_lieGroup p₀ hp₀.isLocalHomeomorph
  let := hLie
  have hpLoc : IsLocalDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ p₀ :=
    localHomeomorphPullback_isLocalDiffeomorph hp₀.isLocalHomeomorph
  have hker (x : L) (hx : x ∈ c.ker) : x.val ∈ f.ker := by
    change f x.val = 1
    rw [← hc x, show c x = 1 from hx, map_one]
  let : Finite ↥((A ⊓ K).comap p) := finite_comap_of_finite_ker p (A ⊓ K)
  let k (x : c.ker) : (A ⊓ K).comap p := ⟨x.val.val, hkerA (hker x.val x.property), x.val.property⟩
  let : Finite c.ker := Finite.of_injective k fun x y he ↦ by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : (A ⊓ K).comap p ↦ z.val) he
  have hcQuot : IsQuotientMap c := .of_surjective_continuous hcs hcc
  have hcCov : IsCoveringMap c :=
    (hcQuot.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom (Set.toFinite _).isDiscrete).isCoveringMap
  have hcLoc : IsLocalDiffeomorph 𝓘(ℝ, V) Iₘ ∞ c :=
    isLocalDiffeomorph_of_finite_ker c (TauCeti.Lie.contMDiff_of_continuous_monoidHom c hcc) hcCov
  have hcCent : c.ker ≤ Subgroup.center L := by
    intro x hx
    apply Subgroup.mem_center_iff.mpr
    intro y
    exact Subtype.ext ((Subgroup.mem_center_iff.mp (hkerC (hker x hx))) y.val)
  exact ⟨hL, s, c, hLie, hpLoc, hcLoc, hcs, hcCent, hMatrix⟩

end Langlands.RealCoveringGroups
