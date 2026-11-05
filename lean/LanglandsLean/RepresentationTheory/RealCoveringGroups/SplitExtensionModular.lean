import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Modular characters in split extensions

The home entry is `unitary_shimura.cocharacter_conjugation`. The measure
in multiplication coordinates is the product of left Haar measures
with the reciprocal of the conjugation Haar factor as its density.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace Langlands.RealCoveringGroups

private theorem map_withDensity_of_equiv {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (e : X ≃ᵐ X) (w : X → ℝ≥0∞) (hw : Measurable w) :
    Measure.map e (ν.withDensity w) =
      (Measure.map e ν).withDensity (w ∘ e.symm) := by
  ext S hS
  rw [Measure.map_apply e.measurable hS, withDensity_apply _ (e.measurable hS),
    withDensity_apply _ hS, setLIntegral_map hS (hw.comp e.symm.measurable) e.measurable]
  simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply]

private theorem weightedMeasure_finiteOnCompacts {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsFiniteMeasureOnCompacts ν]
    (w : X → ℝ≥0∞) (hw : Continuous w) (hwFin : ∀ x, w x ≠ ∞) :
    IsFiniteMeasureOnCompacts (ν.withDensity w) := by
  constructor
  intro S hS
  by_cases h : S.Nonempty
  · obtain ⟨x, hx, hmax⟩ := hS.exists_isMaxOn h hw.continuousOn
    rw [withDensity_apply _ hS.measurableSet]
    calc
      _ ≤ ∫⁻ _ in S, w x ∂ν :=
        lintegral_mono_ae ((ae_restrict_mem hS.measurableSet).mono fun y hy ↦ hmax hy)
      _ = w x * ν S := by rw [lintegral_const, Measure.restrict_apply_univ]
      _ < ∞ := ENNReal.mul_lt_top (hwFin x).lt_top hS.measure_lt_top
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    simp

private theorem weightedMeasure_openPos {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [ν.IsOpenPosMeasure]
    (w : X → ℝ≥0∞) (hw : Measurable w) (hwPos : ∀ x, w x ≠ 0) :
    (ν.withDensity w).IsOpenPosMeasure := by
  refine ⟨fun V hV hn hzero ↦ hV.measure_ne_zero ν hn ?_⟩
  exact (withDensity_absolutelyContinuous' hw.aemeasurable
    (Filter.Eventually.of_forall hwPos)) hzero

/-- Let multiplication identify a topological group with the product of its
normal factor and a section. The modular character on the section is the
product of the section's own modular character and the Haar character of
its action on the normal factor.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem modularCharacter_eq_mul_of_split
    {U L P : Type*} [Group U] [Group L] [Group P]
    [TopologicalSpace U] [TopologicalSpace L] [TopologicalSpace P]
    [IsTopologicalGroup U] [IsTopologicalGroup L] [IsTopologicalGroup P]
    [T2Space U] [T2Space L] [LocallyCompactSpace U] [LocallyCompactSpace L]
    [LocallyCompactSpace P] [SecondCountableTopology U] [SecondCountableTopology L]
    [MeasurableSpace U] [MeasurableSpace L] [MeasurableSpace P]
    [BorelSpace U] [BorelSpace L] [BorelSpace P]
    (i : U →* P) (s : L →* P) (e : U × L ≃ₜ P) (he : ∀ x l, e (x, l) = i x * s l)
    (a : L → U ≃ₜ* U) (ha : ∀ l x, s l * i x = i (a l x) * s l)
    (δ : L →* ℝ≥0) (hδ : Continuous δ) (hδ0 : ∀ l, δ l ≠ 0)
    (μ : Measure U) (ν : Measure L) [μ.IsHaarMeasure] [ν.IsHaarMeasure]
    (hscale : ∀ l, δ l • Measure.map (a l) μ = μ) (l : L) :
    Measure.modularCharacter (s l) = δ l * Measure.modularCharacter l := by
  let w : L → ℝ≥0∞ := fun y ↦ (δ y⁻¹ : ℝ≥0∞)
  have hw : Continuous w := ENNReal.continuous_coe.comp (hδ.comp continuous_inv)
  let β := ν.withDensity w
  let : IsFiniteMeasureOnCompacts β :=
    weightedMeasure_finiteOnCompacts ν w hw fun _ ↦ ENNReal.coe_ne_top
  let : β.IsOpenPosMeasure :=
    weightedMeasure_openPos ν w hw.measurable fun y ↦ ENNReal.coe_ne_zero.mpr (hδ0 y⁻¹)
  let π := μ.prod β
  let η := Measure.map e π
  have heM : Measurable e := e.continuous.measurable
  have hTransport (f : U → U) (g : L → L) (k : P → P)
      (hf : Measurable f) (hg : Measurable g) (hk : Measurable k)
      (h : ∀ x, k (e x) = e (Prod.map f g x)) :
      Measure.map k η = Measure.map e ((Measure.map f μ).prod (Measure.map g β)) := by
    dsimp only [η]
    rw [Measure.map_prod_map μ β hf hg, Measure.map_map hk heM,
      Measure.map_map heM (hf.prodMap hg)]
    exact congrArg (fun f ↦ Measure.map f π) (funext h)
  have hLeftL (y : L) : Measure.map (y * ·) β = δ y • β := by
    let t := (Homeomorph.mulLeft y).toMeasurableEquiv
    change Measure.map t (ν.withDensity w) = _
    rw [map_withDensity_of_equiv ν t w hw.measurable]
    change (Measure.map (y * ·) ν).withDensity (w ∘ t.symm) = _
    rw [map_mul_left_eq_self ν y]
    have ht : w ∘ t.symm = fun x ↦ (δ y : ℝ≥0∞) * w x := by
      funext x
      change (δ ((y⁻¹ * x)⁻¹) : ℝ≥0∞) = _
      rw [mul_inv_rev, inv_inv, map_mul, ENNReal.coe_mul, mul_comm]
    rw [ht]
    change ν.withDensity ((δ y : ℝ≥0∞) • w) = _
    rw [withDensity_smul _ hw.measurable]
    rfl
  have hRightL (y : L) :
      Measure.map (· * y) β = (δ y * Measure.modularCharacter y) • β := by
    let t := (Homeomorph.mulRight y).toMeasurableEquiv
    change Measure.map t (ν.withDensity w) = _
    rw [map_withDensity_of_equiv ν t w hw.measurable]
    change (Measure.map (· * y) ν).withDensity (w ∘ t.symm) = _
    rw [Measure.map_right_mul_eq_modularCharacterFun_smul ν y]
    have ht : w ∘ t.symm = fun x ↦ (δ y : ℝ≥0∞) * w x := by
      funext x
      change (δ ((x * y⁻¹)⁻¹) : ℝ≥0∞) = _
      rw [mul_inv_rev, inv_inv, map_mul, ENNReal.coe_mul]
    rw [ht]
    change (_ : Measure L).withDensity ((δ y : ℝ≥0∞) • w) = _
    rw [withDensity_smul _ hw.measurable]
    change (δ y : ℝ≥0∞) • ((↑(Measure.modularCharacter y) : ℝ≥0∞) • ν).withDensity w = _
    rw [withDensity_smul_measure, smul_smul, ← ENNReal.coe_mul]
    rfl
  have hLeft (x : U) (y : L) : Measure.map (e (x, y) * ·) η = η := by
    have hMeas : Measurable (a y : U → U) := (a y).continuous.measurable
    rw [hTransport (fun u ↦ x * a y u) (y * ·) _ ((measurable_const_mul x).comp hMeas)
      (measurable_const_mul y) (measurable_const_mul _) (by
        rintro ⟨u,v⟩
        simp only [Prod.map, he, map_mul]
        rw [mul_assoc (i x), ← mul_assoc (s y), ha]
        simp only [mul_assoc])]
    rw [hLeftL, Measure.prod_smul_right, ← Measure.prod_smul_left]
    have hμ : δ y • Measure.map (fun u ↦ x * a y u) μ = μ := by
      change δ y • Measure.map ((x * ·) ∘ a y) μ = μ
      rw [← Measure.map_map (measurable_const_mul x) hMeas, ← Measure.map_smul,
        hscale, map_mul_left_eq_self]
    rw [hμ]
  let : T2Space P := e.symm.isEmbedding.t2Space
  let : η.IsHaarMeasure :=
    { toIsMulLeftInvariant := ⟨fun g ↦ by
        obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective g
        exact hLeft x y⟩
      toIsOpenPosMeasure := e.continuous.isOpenPosMeasure_map (μ := π) e.surjective
      lt_top_of_isCompact := fun S hS ↦ by
        have hS' := e.isCompact_preimage.mpr hS
        change Measure.map e π S < ∞
        rw [Measure.map_apply heM hS.measurableSet]
        exact hS'.measure_lt_top }
  have hRight : Measure.map (· * s l) η = (δ l * Measure.modularCharacter l) • η := by
    rw [hTransport id (· * l) _ measurable_id (measurable_mul_const l)
      (measurable_mul_const _) (by
        rintro ⟨u,v⟩
        simp [Prod.map, he, mul_assoc])]
    rw [Measure.map_id, hRightL, Measure.prod_smul_right, Measure.map_smul]
  change Measure.modularCharacterFun (s l) = _
  rw [Measure.modularCharacterFun_eq_haarScalarFactor η]
  have hFactor (ζ : Measure P) [IsFiniteMeasureOnCompacts ζ] [ζ.IsMulLeftInvariant]
      (hζ : ζ = (δ l * Measure.modularCharacter l) • η) :
      Measure.haarScalarFactor ζ η = δ l * Measure.modularCharacter l := by
    subst ζ
    simp [smul_eq_mul]
  exact hFactor _ hRight

/-- The Haar factor of a family of automorphisms is continuous when
evaluation of the automorphisms and their inverses is jointly continuous.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem continuous_mulEquivHaarChar_of_family
    {T U : Type*} [TopologicalSpace T] [LocallyCompactSpace T]
    [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
    [T2Space U] [LocallyCompactSpace U] [SecondCountableTopology U]
    [MeasurableSpace U] [BorelSpace U]
    (a : T → U ≃ₜ* U)
    (ha : Continuous (fun p : T × U ↦ a p.1 p.2))
    (hb : Continuous (fun p : T × U ↦ (a p.1).symm p.2)) :
    Continuous (fun t ↦ mulEquivHaarChar (a t)) := by
  let μ : Measure U := Measure.haar
  obtain ⟨f, hf, hfp, hf₁⟩ := exists_continuous_nonneg_pos (1 : U)
  have h₀ : (∫ x, f x ∂μ) ≠ 0 :=
    (f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hf hfp hf₁).ne'
  have hmap (t : T) : Measure.map ((a t).symm : U → U) μ =
      mulEquivHaarChar (a t) • μ := by
    let e := (a t).toHomeomorph.toMeasurableEquiv
    change μ.map e.symm = _
    rw [e.map_symm]
    exact (mulEquivHaarChar_smul_eq_comap μ (a t)).symm
  have hval (t : T) : (mulEquivHaarChar (a t) : ℝ) =
      (∫ x, f ((a t).symm x) ∂μ) / (∫ x, f x ∂μ) := by
    have hmeas : Measurable ((a t).symm : U → U) := (a t).symm.continuous.measurable
    rw [← integral_map hmeas.aemeasurable f.continuous.aestronglyMeasurable, hmap,
      integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, mul_div_cancel_right₀ _ h₀]
  have hInt : Continuous (fun t ↦ ∫ x, f ((a t).symm x) ∂μ) := by
    rw [continuous_iff_continuousAt]
    intro t
    obtain ⟨K, hK, ht⟩ := exists_compact_mem_nhds t
    let C := (fun p : T × U ↦ a p.1 p.2) '' (K ×ˢ tsupport f)
    have hC : IsCompact C := (hK.prod hf).image ha
    have hs (y : T) (x : U) (hy : y ∈ K) (hx : x ∉ C) : f ((a y).symm x) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hx'
      exact hx ⟨(y, (a y).symm x), ⟨hy, hx'⟩, (a y).apply_symm_apply x⟩
    exact ((continuousOn_integral_of_compact_support (μ := μ) (f := fun y x ↦ f ((a y).symm x)) hC
      (f.continuous.comp hb).continuousOn hs) t (mem_of_mem_nhds ht)).continuousAt ht
  apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
  change Continuous (fun t ↦ (mulEquivHaarChar (a t) : ℝ))
  simp_rw [hval]
  exact hInt.div_const _


/-- In split multiplication coordinates the modular character of a point
of the section is the product of the Haar factor on the normal group and
the modular character on the section.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem modularCharacter_eq_haarChar_mul_of_split
    {U L P : Type*} [Group U] [Group L] [Group P]
    [TopologicalSpace U] [TopologicalSpace L] [TopologicalSpace P]
    [IsTopologicalGroup U] [IsTopologicalGroup L] [IsTopologicalGroup P]
    [T2Space U] [T2Space L] [LocallyCompactSpace U] [LocallyCompactSpace L]
    [LocallyCompactSpace P] [SecondCountableTopology U] [SecondCountableTopology L]
    [MeasurableSpace U] [MeasurableSpace L] [MeasurableSpace P]
    [BorelSpace U] [BorelSpace L] [BorelSpace P]
    (i : U →* P) (s : L →* P) (e : U × L ≃ₜ P)
    (he : ∀ x l, e (x, l) = i x * s l)
    (a : L → U ≃ₜ* U) (ha : ∀ l x, s l * i x = i (a l x) * s l) (l : L) :
    Measure.modularCharacter (s l) =
      mulEquivHaarChar (a l) * Measure.modularCharacter l := by
  have hi : Function.Injective i := by
    intro x y hxy
    have h : e (x, (1 : L)) = e (y, (1 : L)) := by simp [he, hxy]
    exact congrArg Prod.fst (e.injective h)
  have hConj (y : L) (x : U) : i (a y x) = s y * i x * (s y)⁻¹ := by
    rw [ha, mul_inv_cancel_right]
  have hOne : a 1 = ContinuousMulEquiv.refl U := by
    ext x
    apply hi
    simp [hConj]
  have hMul (y z : L) : a (y * z) = (a z).trans (a y) := by
    ext x
    apply hi
    change i (a (y * z) x) = i (a y (a z x))
    simp [hConj, mul_inv_rev, mul_assoc]
  have hEval (y : L) (x : U) :
      a y x = (e.symm (s y * i x * (s y)⁻¹)).1 := by
    have h : e (a y x, (1 : L)) = s y * i x * (s y)⁻¹ := by simp [he, hConj]
    rw [← h, e.symm_apply_apply]
  have hInv (y : L) (x : U) : (a y).symm x = a y⁻¹ x := by
    apply (a y).injective
    have h := congrArg (fun b : U ≃ₜ* U ↦ b x) (hMul y y⁻¹)
    simpa [hOne] using h
  have hiC : Continuous (i : U → P) := by
    have h : (fun x : U ↦ e (x, (1 : L))) = i := by funext x; simp [he]
    rw [← h]
    exact e.continuous.comp (continuous_id.prodMk continuous_const)
  have hsC : Continuous (s : L → P) := by
    have h : (fun y : L ↦ e ((1 : U), y)) = s := by funext y; simp [he]
    rw [← h]
    exact e.continuous.comp (continuous_const.prodMk continuous_id)
  have hF : Continuous (fun p : L × U ↦ a p.1 p.2) := by
    simp_rw [hEval]
    exact continuous_fst.comp (e.symm.continuous.comp
      (((hsC.comp continuous_fst).mul (hiC.comp continuous_snd)).mul
        (hsC.comp continuous_fst).inv))
  have hG : Continuous (fun p : L × U ↦ (a p.1).symm p.2) := by
    simp_rw [hInv]
    exact hF.comp ((continuous_inv.comp continuous_fst).prodMk continuous_snd)
  let δ : L →* ℝ≥0 := {
    toFun := fun y ↦ mulEquivHaarChar (a y)
    map_one' := by rw [hOne, mulEquivHaarChar_refl]
    map_mul' := fun y z ↦ by rw [hMul, mulEquivHaarChar_trans]; exact mul_comm _ _ }
  exact modularCharacter_eq_mul_of_split i s e he a ha δ
    (continuous_mulEquivHaarChar_of_family a hF hG)
    (fun y ↦ (mulEquivHaarChar_pos (a y)).ne')
    Measure.haar Measure.haar (fun y ↦ mulEquivHaarChar_smul_map _ (a y)) l


/-- The modular character is the Haar factor of inner conjugation.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem modularCharacter_eq_haarChar_of_inner
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (g : G) (a : G ≃ₜ* G) (ha : ∀ x, a x = MulAut.conj g x) :
    Measure.modularCharacter g = mulEquivHaarChar a := by
  let μ : Measure G := Measure.haar
  have hInv (x : G) : a.symm x = g⁻¹ * x * g := by
    apply a.injective
    rw [a.apply_symm_apply, ha, MulAut.conj_apply]
    simp [mul_assoc]
  have hmap : Measure.map (a.symm : G → G) μ = Measure.map (· * g) μ := by
    rw [show (a.symm : G → G) = (· * g) ∘ (g⁻¹ * ·) from funext hInv,
      ← Measure.map_map (measurable_mul_const g) (measurable_const_mul g⁻¹),
      map_mul_left_eq_self]
  have hscale : Measure.map (· * g) μ = mulEquivHaarChar a • μ := by
    rw [← hmap]
    let e := a.toHomeomorph.toMeasurableEquiv
    change μ.map e.symm = _
    rw [e.map_symm]
    exact (mulEquivHaarChar_smul_eq_comap μ a).symm
  change Measure.modularCharacterFun g = _
  rw [Measure.modularCharacterFun_eq_haarScalarFactor μ]
  have hFactor (ζ : Measure G) [IsFiniteMeasureOnCompacts ζ] [ζ.IsMulLeftInvariant]
      (hζ : ζ = mulEquivHaarChar a • μ) : Measure.haarScalarFactor ζ μ = mulEquivHaarChar a := by
    subst ζ
    simp [smul_eq_mul]
  exact hFactor _ hscale

/-- The modular character is continuous on a second-countable locally
compact Hausdorff topological group.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem continuous_modularCharacter
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] :
    Continuous (Measure.modularCharacter : G → ℝ≥0) := by
  borelize G
  let a (g : G) : G ≃ₜ* G := {
    toMulEquiv := MulAut.conj g
    continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
    continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }
  have hf : Continuous (fun p : G × G ↦ a p.1 p.2) := by
    change Continuous (fun p : G × G ↦ p.1 * p.2 * p.1⁻¹)
    fun_prop
  have hg : Continuous (fun p : G × G ↦ (a p.1).symm p.2) := by
    change Continuous (fun p : G × G ↦ p.1⁻¹ * p.2 * p.1)
    fun_prop
  have h (g : G) : Measure.modularCharacter g = mulEquivHaarChar (a g) :=
    modularCharacter_eq_haarChar_of_inner g (a g) fun _ ↦ rfl
  rw [show (Measure.modularCharacter : G → ℝ≥0) = fun g ↦ mulEquivHaarChar (a g) from funext h]
  exact continuous_mulEquivHaarChar_of_family a hf hg

/-- A point conjugate to its inverse has trivial modular character.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem modularCharacter_eq_one_of_conjugate_inv
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] (g n : G) (h : MulAut.conj n g = g⁻¹) :
    Measure.modularCharacter g = 1 := by
  let δ := Measure.modularCharacter (G := G)
  have hinv : δ g⁻¹ = δ g := by
    rw [← h, MulAut.conj_apply, map_mul, map_mul, mul_comm (δ n), mul_assoc,
      ← map_mul, mul_inv_cancel, map_one, mul_one]
  have hsq : δ g * δ g = 1 := by
    nth_rw 1 [← hinv]
    rw [← map_mul, inv_mul_cancel, map_one]
  apply (mul_self_inj (zero_le : 0 ≤ δ g) (zero_le : 0 ≤ (1 : ℝ≥0))).mp
  simpa only [one_mul] using hsq


/-- A point that commutes with every point in an open identity
neighbourhood has trivial modular character.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem modularCharacter_eq_one_of_commutes_near_one
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    (g : G) (V : Set G) (hV : IsOpen V) (h1 : 1 ∈ V)
    (h : ∀ x ∈ V, Commute g x) : Measure.modularCharacter g = 1 := by
  borelize G
  let μ : Measure G := Measure.haar
  let a : G ≃ₜ* G := {
    toMulEquiv := MulAut.conj g
    continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
    continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }
  obtain ⟨K, hK, hKm, hKV⟩ := exists_compact_subset hV h1
  have hfix (x : G) (hx : x ∈ K) : a x = x := by
    change g * x * g⁻¹ = x
    rw [(h x (hKV hx)).eq, mul_inv_cancel_right]
  have hpre : a ⁻¹' K = K := by
    ext x
    change a x ∈ K ↔ x ∈ K
    constructor
    · intro hx
      have he : a x = x := a.injective (hfix (a x) hx)
      rwa [he] at hx
    · intro hx
      rwa [hfix x hx]
  have hp : μ K ≠ 0 := (Measure.measure_pos_of_mem_nhds μ (mem_interior_iff_mem_nhds.mp hKm)).ne'
  have hfin : μ K ≠ (⊤ : ℝ≥0∞) := hK.measure_lt_top.ne
  have hscale := mulEquivHaarChar_smul_preimage μ (X := K) a
  rw [hpre] at hscale
  change (mulEquivHaarChar a : ℝ≥0∞) * μ K = μ K at hscale
  have he : (mulEquivHaarChar a : ℝ≥0∞) = 1 :=
    (ENNReal.mul_left_inj hp hfin).mp (hscale.trans (one_mul (μ K)).symm)
  rw [modularCharacter_eq_haarChar_of_inner g a (fun _ ↦ rfl)]
  exact ENNReal.coe_inj.mp (by simpa only [ENNReal.coe_one] using he)

end Langlands.RealCoveringGroups
