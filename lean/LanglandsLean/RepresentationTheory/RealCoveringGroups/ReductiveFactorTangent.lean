import LanglandsLean.AlgebraicGroups.RootData.DynkinComponentTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveRootNormalization
import LieGroups.HomomorphismDifferential
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Logic.Equiv.Option

/-! # Tangent summands of the connected reductive factors -/

noncomputable section

open LieAlgebra LieModule
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- The centre and the inclusions of the simple ideals of the derived
algebra form a finite direct sum of commuting tangent subspaces.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem center_and_derived_simpleIdeals_direct_sum
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [HasCentralRadical ℝ L] :
    let D := derivedSeries ℝ L 1
    let J := {I : LieIdeal ℝ D // IsAtom I}
    let V (i : J) := i.1.toSubmodule.map D.incl.toLinearMap
    let T : Option J → Submodule ℝ L := fun i ↦ i.elim (center ℝ L).toSubmodule V
    Finite J ∧ iSupIndep T ∧ (⨆ i, T i) = ⊤ ∧
      Pairwise (fun i j ↦ ∀ X ∈ T i, ∀ Y ∈ T j, ⁅X, Y⁆ = 0) := by
  classical
  intro D J V T
  let : IsKilling ℝ D := isKilling_derivedSeries
  let : IsSemisimple ℝ D := inferInstance
  let Z := (center ℝ L).toSubmodule
  have hdcomp : IsCompl Z D.toSubmodule :=
    LieSubmodule.isCompl_toSubmodule.mpr isCompl_center_derivedSeries
  have hind : iSupIndep (fun i : J ↦ i.1.toSubmodule) :=
    LieSubmodule.iSupIndep_toSubmodule.mpr
      ((sSupIndep_iff {I : LieIdeal ℝ D | IsAtom I}).mp
        (IsSemisimple.sSupIndep_isAtom (R := ℝ) (L := D)))
  have hfin : Finite J := by
    have hf := Submodule.finite_ne_bot_of_iSupIndep hind
    have he : {i : J | i.1.toSubmodule ≠ ⊥} = Set.univ := by
      ext i
      exact iff_true_intro fun h ↦ i.2.ne_bot ((LieSubmodule.toSubmodule_eq_bot i.1).mp h)
    rw [he] at hf
    exact Set.finite_univ_iff.mp hf
  have hindV : iSupIndep V :=
    LinearMap.iSupIndep_map D.incl.toLinearMap Subtype.val_injective hind
  have htop : (⨆ i : J, i.1) = ⊤ :=
    (sSup_eq_iSup' {I : LieIdeal ℝ D | IsAtom I}).symm.trans
      (IsSemisimple.sSup_atoms_eq_top (R := ℝ) (L := D))
  have hspan : (⨆ i, V i) = D.toSubmodule := by
    change (⨆ i : J, i.1.toSubmodule.map D.incl.toLinearMap) = _
    rw [← Submodule.map_iSup, ← LieSubmodule.iSup_toSubmodule, htop,
      LieSubmodule.top_toSubmodule, Submodule.map_top]
    exact D.toSubmodule.range_subtype
  refine ⟨hfin, ?_, ?_, ?_⟩
  · intro i
    cases i with
    | none =>
      change Disjoint Z (⨆ (j : Option J) (_ : j ≠ none), T j)
      rw [iSup_option]
      simpa [T, hspan] using hdcomp.disjoint
    | some i =>
      change Disjoint (V i) (⨆ (j : Option J) (_ : j ≠ some i), T j)
      rw [iSup_option]
      have hle : V i ⊔ (⨆ (j : J) (_ : j ≠ i), V j) ≤ D.toSubmodule := by
        rw [← hspan]
        exact sup_le (le_iSup V i) (iSup_le fun j ↦ iSup_le fun _ ↦ le_iSup V j)
      have hs := (hindV i).disjoint_sup_right_of_disjoint_sup_left
        (hdcomp.disjoint.symm.mono_left hle)
      simpa [T, Z, sup_comm] using hs
  · rw [iSup_option]
    change Z ⊔ (⨆ i, V i) = ⊤
    rw [hspan]
    exact hdcomp.sup_eq_top
  · intro i j hij X hX Y hY
    cases i with
    | none =>
      change X ∈ center ℝ L at hX
      rw [← lie_skew X Y, (LieModule.mem_maxTrivSubmodule ℝ L L X).mp hX Y, neg_zero]
    | some i =>
      cases j with
      | none =>
        change Y ∈ center ℝ L at hY
        exact (LieModule.mem_maxTrivSubmodule ℝ L L Y).mp hY X
      | some j =>
        change X ∈ V i at hX
        change Y ∈ V j at hY
        obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hX
        obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hY
        have hd : Disjoint i.1 j.1 :=
          i.2.disjoint_of_ne j.2 (fun he ↦ hij (congrArg some (Subtype.ext he)))
        have hz : ⁅x, y⁆ ∈ i.1 ⊓ j.1 := ⟨lie_mem_left ℝ D i.1 x y hx, lie_mem_right ℝ D j.1 x y hy⟩
        rw [hd.eq_bot] at hz
        change ⁅D.incl x, D.incl y⁆ = 0
        rw [← D.incl.map_lie, (LieSubmodule.mem_bot _).mp hz, map_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The actual base ideals and centre give independent, spanning and
commuting ranges after reindexing by the chosen components and taking
inverse images under the ambient covering differential.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem factorIdeal_comap_direct_sum
    {L L' ι : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [HasCentralRadical ℝ L]
    [LieRing L'] [LieAlgebra ℝ L']
    (e : L' ≃ₗ⁅ℝ⁆ L)
    (j : ι ≃ {I : LieIdeal ℝ (derivedSeries ℝ L 1) // IsAtom I}) :
    let D := derivedSeries ℝ L 1
    let V (i : Option ι) := (i.elim (center ℝ L).toSubmodule
      (fun k ↦ (j k).val.toSubmodule.map D.incl.toLinearMap)).comap e.toLinearEquiv.toLinearMap
    iSupIndep V ∧ (⨆ i, V i) = ⊤ ∧
      Pairwise (fun i k ↦ ∀ X ∈ V i, ∀ Y ∈ V k, ⁅X, Y⁆ = 0) := by
  intro D V
  obtain ⟨_, hi, hs, hc⟩ := center_and_derived_simpleIdeals_direct_sum (L := L)
  let T : Option {I : LieIdeal ℝ D // IsAtom I} → Submodule ℝ L :=
    fun i ↦ i.elim (center ℝ L).toSubmodule (fun k ↦ k.val.toSubmodule.map D.incl.toLinearMap)
  let F := (Submodule.orderIsoMapComap e.toLinearEquiv).symm
  have hV : V = F ∘ (T ∘ j.optionCongr) := by
    funext i
    cases i <;> rfl
  rw [hV]
  refine ⟨(hi.comp j.optionCongr.injective).map_orderIso F, ?_, ?_⟩
  · change (⨆ i, F (T (j.optionCongr i))) = ⊤
    rw [← map_iSup, j.optionCongr.iSup_comp, hs, map_top]
  · intro i k hik X hX Y hY
    apply e.injective
    change e ⁅X, Y⁆ = e 0
    rw [e.map_lie, map_zero]
    exact hc (j.optionCongr.injective.ne hik) (e X) hX (e Y) hY

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- For injective factor maps with commuting ranges spanning the Levi
algebra, the factor Cartans span the abelian Levi Cartan as soon as
their images lie in it.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem iSup_map_cartans_eq_of_pairwise_commuting_ranges
    {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℝ L]
    {L' : ι → Type*} [∀ i, LieRing (L' i)] [∀ i, LieAlgebra ℝ (L' i)]
    (f : ∀ i, L' i →ₗ⁅ℝ⁆ L) (hf : ∀ i, Function.Injective (f i))
    (a : LieSubalgebra ℝ L) (b : ∀ i, LieSubalgebra ℝ (L' i))
    [∀ i, (b i).IsCartanSubalgebra]
    (ha : ∀ X ∈ a, ∀ Y ∈ a, ⁅X, Y⁆ = 0)
    (hb : ∀ i X, X ∈ b i → f i X ∈ a)
    (hspan : (⨆ i, (f i).toLinearMap.range) = ⊤)
    (hc : Pairwise fun i j ↦ ∀ X ∈ (f i).toLinearMap.range,
      ∀ Y ∈ (f j).toLinearMap.range, ⁅X, Y⁆ = 0) :
    (⨆ i, (b i).toSubmodule.map (f i).toLinearMap) = a.toSubmodule := by
  classical
  refine le_antisymm (iSup_le fun i ↦ ?_) ?_
  · rintro _ ⟨X, hX, rfl⟩
    exact hb i X hX
  · intro X hX
    have h : X ∈ ⨆ i ∈ (Finset.univ : Finset ι), (f i).toLinearMap.range := by
      simpa only [Finset.mem_univ, iSup_pos, hspan] using (Submodule.mem_top : X ∈ ⊤)
    obtain ⟨Y, hY⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ X).mp h
    have hpre (i : ι) : ∃ z : L' i, f i z = (Y i : L) := (Y i).property
    choose z hz using hpre
    have hsum : (∑ i, f i (z i)) = X := by simpa only [hz] using hY
    have hzB (i : ι) : z i ∈ b i := by
      have he : (b i).normalizer = b i := LieSubalgebra.IsCartanSubalgebra.self_normalizing
      rw [← he]
      apply ((b i).mem_normalizer_iff' (z i)).mpr
      intro t ht
      suffices he : ⁅t, z i⁆ = 0 from he ▸ (b i).zero_mem
      apply hf i
      rw [(f i).map_lie, map_zero]
      have hs : (∑ j, ⁅f i t, f j (z j)⁆) = 0 := by
        rw [← lie_sum, hsum]
        exact ha (f i t) (hb i t ht) X hX
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at hs
      · exact hs
      · intro j _ hj
        exact hc (Ne.symm hj) _ ⟨t, rfl⟩ _ ⟨z j, rfl⟩
    rw [← hsum]
    apply Submodule.sum_mem
    intro i _
    exact (le_iSup (fun j ↦ (b j).toSubmodule.map (f j).toLinearMap) i) ⟨z i, hzB i, rfl⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- In the reductive decomposition, the centre together with the
images of the simple factor Cartans is the abelian Levi Cartan
containing them.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem center_sup_iSup_map_factorCartans_eq_of_simpleIdeal_ranges
    {ι : Type*} [Fintype ι] {L : Type u} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] [HasCentralRadical ℝ L]
    {L' : ι → Type u} [∀ i, LieRing (L' i)] [∀ i, LieAlgebra ℝ (L' i)]
    (j : ι ≃ {I : LieIdeal ℝ (derivedSeries ℝ L 1) // IsAtom I})
    (f : ∀ i, L' i →ₗ⁅ℝ⁆ L) (hf : ∀ i, Function.Injective (f i))
    (a : LieSubalgebra ℝ L) (b : ∀ i, LieSubalgebra ℝ (L' i))
    [∀ i, (b i).IsCartanSubalgebra]
    (ha : ∀ X ∈ a, ∀ Y ∈ a, ⁅X, Y⁆ = 0)
    (hz : (center ℝ L).toSubmodule ≤ a.toSubmodule)
    (hb : ∀ i X, X ∈ b i → f i X ∈ a) :
    let D := derivedSeries ℝ L 1
    (∀ i, (f i).toLinearMap.range = (j i).val.toSubmodule.map D.incl.toLinearMap) →
    (center ℝ L).toSubmodule ⊔ (⨆ i, (b i).toSubmodule.map (f i).toLinearMap) = a.toSubmodule := by
  intro D hr
  let Z := center ℝ L
  let L₀ (i : Option ι) := i.elim (↥Z) L'
  let (i : Option ι) : LieRing (L₀ i) := by cases i <;> dsimp [L₀] <;> infer_instance
  let (i : Option ι) : LieAlgebra ℝ (L₀ i) := by cases i <;> dsimp [L₀] <;> infer_instance
  let f₀ (i : Option ι) : L₀ i →ₗ⁅ℝ⁆ L := Option.casesOn i Z.incl f
  let b₀ (i : Option ι) : LieSubalgebra ℝ (L₀ i) := Option.casesOn i ⊤ b
  have hCartan (i : Option ι) : (b₀ i).IsCartanSubalgebra := by
    cases i with
    | none =>
      change (⊤ : LieSubalgebra ℝ Z).IsCartanSubalgebra
      exact LieAlgebra.top_isCartanSubalgebra_of_nilpotent
    | some i => exact inferInstanceAs (b i).IsCartanSubalgebra
  have hfi (i : Option ι) : Function.Injective (f₀ i) := by
    cases i with
    | none => exact Subtype.val_injective
    | some i => exact hf i
  have hba (i : Option ι) (X : L₀ i) (hX : X ∈ b₀ i) : f₀ i X ∈ a := by
    cases i with
    | none => exact hz X.property
    | some i => exact hb i X hX
  let V (i : Option ι) := i.elim Z.toSubmodule (fun k ↦ (j k).val.toSubmodule.map D.incl.toLinearMap)
  have hR (i : Option ι) : (f₀ i).toLinearMap.range = V i := by
    cases i with
    | none => exact Z.toSubmodule.range_subtype
    | some i => exact hr i
  obtain ⟨_, hs, hc⟩ := factorIdeal_comap_direct_sum (LieEquiv.refl : L ≃ₗ⁅ℝ⁆ L) j
  change (⨆ i, (V i).comap (LinearMap.id : L →ₗ[ℝ] L)) = ⊤ at hs
  change Pairwise (fun i k ↦ ∀ X ∈ (V i).comap (LinearMap.id : L →ₗ[ℝ] L),
    ∀ Y ∈ (V k).comap (LinearMap.id : L →ₗ[ℝ] L), ⁅X, Y⁆ = 0) at hc
  simp only [Submodule.comap_id, ← hR] at hs hc
  have h := @iSup_map_cartans_eq_of_pairwise_commuting_ranges
    (Option ι) L _ _ _ L₀ _ _ f₀ hfi a b₀ hCartan ha hba hs hc
  rw [iSup_option] at h
  change (⊤ : Submodule ℝ Z).map Z.incl.toLinearMap ⊔
    (⨆ i, (b i).toSubmodule.map (f i).toLinearMap) = a.toSubmodule at h
  rw [Submodule.map_top] at h
  have hZ : Z.incl.toLinearMap.range = Z.toSubmodule := Z.toSubmodule.range_subtype
  rw [hZ] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- In a commuting square of smooth homomorphisms, a lift of an
injective factor differential is injective and has the inverse
image of the prescribed tangent range, provided the source vertical
differential is bijective and the target one is injective.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem homLieDifferential_injective_and_range_of_factor_lift
    {E E' T T' G G' H H' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup T'] [NormedSpace ℝ T']
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [Group G'] [TopologicalSpace G'] [ChartedSpace E' G'] [LieGroup 𝓘(ℝ, E') ∞ G']
    [Group H] [TopologicalSpace H] [ChartedSpace T H] [LieGroup 𝓘(ℝ, T) ∞ H]
    [Group H'] [TopologicalSpace H'] [ChartedSpace T' H'] [LieGroup 𝓘(ℝ, T') ∞ H']
    (p : G' →* G) (q : H' →* H) (f : G →* H) (g : G' →* H')
    (hp : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ p)
    (hq : ContMDiff 𝓘(ℝ, T') 𝓘(ℝ, T) ∞ q)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, T) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, T') ∞ g)
    (hcomm : q.comp g = f.comp p) :
    let dp := LieGroups.homLieDifferential (I := 𝓘(ℝ, E')) (J := 𝓘(ℝ, E)) p
    let dq := LieGroups.homLieDifferential (I := 𝓘(ℝ, T')) (J := 𝓘(ℝ, T)) q
    let df := LieGroups.homLieDifferential (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, T)) f
    let dg := LieGroups.homLieDifferential (I := 𝓘(ℝ, E')) (J := 𝓘(ℝ, T')) g
    Function.Bijective dp → Function.Injective dq → Function.Injective df →
    Function.Injective dg ∧ dg.toLinearMap.range = df.toLinearMap.range.comap dq.toLinearMap := by
  intro dp dq df dg hdp hdq hdf
  have he := LieGroups.homLieDifferential_comp g q hg hq
  rw [hcomm, LieGroups.homLieDifferential_comp p f hp hf] at he
  have h (X : GroupLieAlgebra 𝓘(ℝ, E') G') : dq (dg X) = df (dp X) :=
    (DFunLike.congr_fun he X).symm
  constructor
  · intro X Y hXY
    exact hdp.1 (hdf ((h X).symm.trans ((congrArg dq hXY).trans (h Y))))
  · ext Y
    constructor
    · rintro ⟨X, rfl⟩
      exact ⟨dp X, (h X).symm⟩
    · rintro ⟨X, hX⟩
      obtain ⟨U, rfl⟩ := hdp.2 X
      exact ⟨U, hdq ((h U).trans hX)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The ideals selected by the original component maps exhaust the
simple ideals when the ambient positive root vectors in each image
are exactly those of the component. The images may be taken under
the differential of the original Levi inclusion.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem bijective_factorIdealAssignment_of_rootVector_membership
    {D L ι M N : Type*} [LieRing D] [LieAlgebra ℝ D] [FiniteDimensional ℝ D] [IsKilling ℝ D]
    [AddCommGroup L] [Module ℝ L]
    (a : LieSubalgebra ℝ D) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a D]
    (b : (IsKilling.rootSystem a).Base)
    [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    (P : RootPairing ι ℝ M N) (T : Set ι) [Finite T] (e : T ≃ b.support)
    (he : ∀ x y : T, (IsKilling.rootSystem a).pairing (e x) (e y) = P.pairing x y)
    (d : D →ₗ[ℝ] L) (v : T → L) :
    let p := fun x y : T ↦ x ≠ y ∧ P.pairing x y ≠ 0
    let s := Relation.EqvGen.setoid p
    ∀ (rep : Quotient s → T), (∀ i, Quotient.mk s (rep i) = i) →
      ∀ (I : Quotient s → {I : LieIdeal ℝ D // IsAtom I}),
        (∀ i j, v j ∈ (I i).val.toSubmodule.map d ↔ Relation.EqvGen p (rep i) j) →
        Function.Bijective I := by
  intro p s rep hrep I hI
  obtain ⟨ψ, _⟩ := Langlands.RootData.exists_equiv_dynkinComponents_simpleIdeals_of_pairing a b P T e he
  have hIi : Function.Injective I := by
    intro i j hij
    have hv : v (rep j) ∈ (I i).val.toSubmodule.map d := by
      rw [hij]
      exact (hI j (rep j)).mpr (Relation.EqvGen.refl _)
    have hq : Quotient.mk s (rep i) = Quotient.mk s (rep j) :=
      Quotient.sound ((hI i (rep j)).mp hv)
    exact (hrep i).symm.trans (hq.trans (hrep j))
  have hs : Function.Surjective (ψ.symm ∘ I) :=
    Finite.surjective_of_injective (ψ.symm.injective.comp hIi)
  refine ⟨hIi, ?_⟩
  intro A
  obtain ⟨i, hi⟩ := hs (ψ.symm A)
  exact ⟨i, ψ.symm.injective hi⟩

end Langlands.RealCoveringGroups
