import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothVectorCharacterUniqueness
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The differential of the original Cartan logarithm

A factorization into a discrete Cartan factor and a positive exponential
characterizes the actual logarithm differential. A section of the base
Borel retraction identifies this differential on prescribed Cartan
vectors. Surjectivity of the covering Borel differential and injectivity
of the ambient covering differential transfer the original Borel
evaluation identity to those same real Cartan coordinates.

`Multiplicative A` denotes the additive real vector group `A` written
multiplicatively, so the logarithm is an ordinary group homomorphism.
The notation `1 ⊗ₜ[ℝ] X` is the canonical real generator of the actual
complexification of the covering Lie algebra.

Home node: `unitary_shimura.infinitesimal_character`.
-/

noncomputable section

open scoped ContDiff Manifold Topology TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance logarithmNormalizationRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual discrete-Cartan and positive-exponential factorization
identifies the logarithm differential with the differential of the torus
projection in its prescribed linear coordinates. -/
theorem logarithm_mfderiv_eq_projection_of_factorization
    {EB HB ET HT EG HG B T G M A : Type*}
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB]
    [FiniteDimensional ℝ EB] [TopologicalSpace HB]
    (IB : ModelWithCorners ℝ EB HB)
    [Group B] [TopologicalSpace B] [ChartedSpace HB B] [LieGroup IB ∞ B]
    [BoundarylessManifold IB B] [T2Space B]
    [NormedAddCommGroup ET] [NormedSpace ℝ ET] [CompleteSpace ET] [TopologicalSpace HT]
    (IT : ModelWithCorners ℝ ET HT)
    [Group T] [TopologicalSpace T] [ChartedSpace HT T] [LieGroup IT ∞ T]
    [BoundarylessManifold IT T] [T2Space T]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    (IG : ModelWithCorners ℝ EG HG)
    [Group G] [TopologicalSpace G] [ChartedSpace HG G]
    [Group M] [TopologicalSpace M] [DiscreteTopology M]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    (m : B →* M) (hm : Continuous m) (k : M →* G)
    (p : B →* T) (hp : ContMDiff IB IT ∞ p)
    (j : T →* G) (hj : ContMDiff IT IG ∞ j)
    (hji : Function.Injective (mfderiv IT IG j (1 : T)))
    (c : GroupLieAlgebra IT T ≃ₗ[ℝ] A)
    (logA : B →* Multiplicative A)
    (hlog : ContMDiff IB 𝓘(ℝ, A) ∞ (fun b : B ↦ (logA b).toAdd))
    (hfactor : ∀ b : B, k (m b) * j (lieGroupExp (I := IT) (c.symm (logA b).toAdd)) =
      j (p b)) (Y : GroupLieAlgebra IB B) :
    mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 Y =
      c (mfderiv IB IT p 1 Y) := by
  let Dlog := mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1
  let Dp := mfderiv IB IT p 1
  have hdcurve (X : GroupLieAlgebra IT T) :
      @Eq EG
        (mfderiv 𝓘(ℝ, ℝ) IG (fun t : ℝ ↦ j (lieGroupExp (I := IT) (t • X))) 0 1)
        (mfderiv IT IG j 1 X) := by
    have hc := mfderiv_comp_apply_of_eq (0 : ℝ)
      (hj.mdifferentiableAt (x := (1 : T)) (by simp))
      ((contMDiff_lieGroupExp_smul X).mdifferentiableAt (x := (0 : ℝ)) (by simp))
      (show lieGroupExp (I := IT) ((0 : ℝ) • X) = (1 : T) by
        rw [zero_smul, lieGroupExp_zero]) (1 : ℝ)
    change @Eq EG
      (mfderiv 𝓘(ℝ, ℝ) IG (fun t : ℝ ↦ j (lieGroupExp (I := IT) (t • X))) 0 1)
      (mfderiv IT IG j 1
        (mfderiv 𝓘(ℝ, ℝ) IT (fun t : ℝ ↦ lieGroupExp (I := IT) (t • X)) 0 1)) at hc
    rw [mfderiv_lieGroupExp_smul_zero] at hc
    exact hc
  have hlogexp (t : ℝ) : (logA (lieGroupExp (I := IB) (t • Y))).toAdd = t • Dlog Y := by
    rw [vectorCharacter_lieGroupExp_eq_mfderiv IB logA hlog, map_smul]
  have hmc : Continuous (fun t : ℝ ↦ m (lieGroupExp (I := IB) (t • Y))) :=
    hm.comp (contMDiff_lieGroupExp_smul Y).continuous
  have hloc : IsLocallyConstant (fun t : ℝ ↦ m (lieGroupExp (I := IB) (t • Y))) :=
    (IsLocallyConstant.iff_continuous _).mpr hmc
  have hmone : ∀ᶠ t : ℝ in 𝓝 0, m (lieGroupExp (I := IB) (t • Y)) = 1 := by
    simpa only [zero_smul, lieGroupExp_zero, map_one] using hloc.eventually_eq 0
  have hcurves : (fun t : ℝ ↦ j (lieGroupExp (I := IT) (t • c.symm (Dlog Y))))
      =ᶠ[𝓝 0] (fun t : ℝ ↦ j (lieGroupExp (I := IT) (t • Dp Y))) := by
    filter_upwards [hmone] with t ht
    have h := hfactor (lieGroupExp (I := IB) (t • Y))
    rw [ht, map_one, one_mul, hlogexp t, map_smul,
      lieGroupExp_naturality p hp, map_smul] at h
    exact h
  have hD : @Eq EG
      (mfderiv 𝓘(ℝ, ℝ) IG (fun t : ℝ ↦ j (lieGroupExp (I := IT) (t • c.symm (Dlog Y)))) 0 1)
      (mfderiv 𝓘(ℝ, ℝ) IG (fun t : ℝ ↦ j (lieGroupExp (I := IT) (t • Dp Y))) 0 1) :=
    DFunLike.congr_fun hcurves.mfderiv_eq (1 : ℝ)
  rw [hdcurve, hdcurve] at hD
  have he := congrArg c (hji hD)
  simpa only [c.apply_symm_apply] using he

set_option backward.isDefEq.respectTransparency false in
/-- A section of the base Borel retraction identifies the torus projection
of every tangent vector whose ambient image is a prescribed torus vector. -/
theorem projection_mfderiv_of_section_and_included_tangent
    {E₀ H₀ ET HT EG HG B₀ T G : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
    (I₀ : ModelWithCorners ℝ E₀ H₀)
    [Group B₀] [TopologicalSpace B₀] [ChartedSpace H₀ B₀]
    [NormedAddCommGroup ET] [NormedSpace ℝ ET] [TopologicalSpace HT]
    (IT : ModelWithCorners ℝ ET HT)
    [Group T] [TopologicalSpace T] [ChartedSpace HT T]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    (IG : ModelWithCorners ℝ EG HG)
    [Group G] [TopologicalSpace G] [ChartedSpace HG G]
    (p : B₀ →* T) (hp : ContMDiff I₀ IT ∞ p)
    (s : T →* B₀) (hs : ContMDiff IT I₀ ∞ s)
    (i : B₀ →* G) (hi : ContMDiff I₀ IG ∞ i)
    (j : T →* G) (_hj : ContMDiff IT IG ∞ j)
    (hii : Function.Injective (mfderiv I₀ IG i (1 : B₀)))
    (hsp : p.comp s = MonoidHom.id T) (hsj : i.comp s = j)
    (Y : GroupLieAlgebra I₀ B₀) (X : GroupLieAlgebra IT T)
    (hY : mfderiv I₀ IG i 1 Y = mfderiv IT IG j 1 X) :
    mfderiv I₀ IT p 1 Y = X := by
  let Ds := LieGroups.homLieDifferential (I := IT) (J := I₀) s
  let Dp := LieGroups.homLieDifferential (I := I₀) (J := IT) p
  let Di := LieGroups.homLieDifferential (I := I₀) (J := IG) i
  let Dj := LieGroups.homLieDifferential (I := IT) (J := IG) j
  have hps := LieGroups.homLieDifferential_comp s p hs hp
  rw [hsp, LieGroups.homLieDifferential_id] at hps
  have his := LieGroups.homLieDifferential_comp s i hs hi
  rw [hsj] at his
  change Di Y = Dj X at hY
  have hYX : Y = Ds X := by
    apply hii
    change Di Y = Di (Ds X)
    exact hY.trans (DFunLike.congr_fun his X)
  change Dp Y = X
  rw [hYX]
  exact (DFunLike.congr_fun hps X).symm

set_option backward.isDefEq.respectTransparency false in
/-- The original logarithm differential on a covering Borel has the
prescribed Cartan value whenever its ambient tangent image agrees with
the original torus tangent. The section is taken on the base Borel. -/
theorem logarithm_mfderiv_on_covering_cartan_of_factorization
    {EB HB ET HT EG HG E₀ H₀ B T G B₀ M A : Type*}
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB]
    [FiniteDimensional ℝ EB] [TopologicalSpace HB]
    (IB : ModelWithCorners ℝ EB HB)
    [Group B] [TopologicalSpace B] [ChartedSpace HB B] [LieGroup IB ∞ B]
    [BoundarylessManifold IB B] [T2Space B]
    [NormedAddCommGroup ET] [NormedSpace ℝ ET] [CompleteSpace ET] [TopologicalSpace HT]
    (IT : ModelWithCorners ℝ ET HT)
    [Group T] [TopologicalSpace T] [ChartedSpace HT T] [LieGroup IT ∞ T]
    [BoundarylessManifold IT T] [T2Space T]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    (IG : ModelWithCorners ℝ EG HG)
    [Group G] [TopologicalSpace G] [ChartedSpace HG G]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
    (I₀ : ModelWithCorners ℝ E₀ H₀)
    [Group B₀] [TopologicalSpace B₀] [ChartedSpace H₀ B₀]
    [Group M] [TopologicalSpace M] [DiscreteTopology M]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    (m : B →* M) (hm : Continuous m) (k : M →* G)
    (q : B →* B₀) (hq : ContMDiff IB I₀ ∞ q)
    (p : B₀ →* T) (hp : ContMDiff I₀ IT ∞ p)
    (s : T →* B₀) (hs : ContMDiff IT I₀ ∞ s)
    (i : B₀ →* G) (hi : ContMDiff I₀ IG ∞ i)
    (j : T →* G) (hj : ContMDiff IT IG ∞ j)
    (hii : Function.Injective (mfderiv I₀ IG i (1 : B₀)))
    (hji : Function.Injective (mfderiv IT IG j (1 : T)))
    (hsp : p.comp s = MonoidHom.id T) (hsj : i.comp s = j)
    (c : GroupLieAlgebra IT T ≃ₗ[ℝ] A)
    (logA : B →* Multiplicative A)
    (hlog : ContMDiff IB 𝓘(ℝ, A) ∞ (fun b : B ↦ (logA b).toAdd))
    (hfactor : ∀ b : B, k (m b) * j (lieGroupExp (I := IT) (c.symm (logA b).toAdd)) =
      j (p (q b)))
    (Y : GroupLieAlgebra IB B) (X : GroupLieAlgebra IT T)
    (hY : mfderiv IB IG (i.comp q) 1 Y = mfderiv IT IG j 1 X) :
    mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 Y = c X := by
  have hnorm := logarithm_mfderiv_eq_projection_of_factorization IB IT IG
    m hm k (p.comp q) (hp.comp hq) j hj hji c logA hlog hfactor Y
  have hY₀ : mfderiv I₀ IG i 1 (mfderiv IB I₀ q 1 Y) = mfderiv IT IG j 1 X := by
    change LieGroups.homLieDifferential (I := I₀) (J := IG) i
      (LieGroups.homLieDifferential (I := IB) (J := I₀) q Y) =
        LieGroups.homLieDifferential (I := IT) (J := IG) j X
    change LieGroups.homLieDifferential (I := IB) (J := IG) (i.comp q) Y =
      LieGroups.homLieDifferential (I := IT) (J := IG) j X at hY
    rw [LieGroups.homLieDifferential_comp q i hq hi] at hY
    exact hY
  have hbase := projection_mfderiv_of_section_and_included_tangent I₀ IT IG
    p hp s hs i hi j hj hii hsp hsj (mfderiv IB I₀ q 1 Y) X hY₀
  have hpY : mfderiv IB IT (p.comp q) 1 Y = X := by
    change LieGroups.homLieDifferential (I := IB) (J := IT) (p.comp q) Y = X
    rw [LieGroups.homLieDifferential_comp q p hq hp]
    exact hbase
  exact hnorm.trans (congrArg c hpY)

set_option backward.isDefEq.respectTransparency false in
/-- The actual Borel evaluation identity yields the prescribed real
Cartan weight identity through the covering differential and the
original positive-exponential logarithm factorization. -/
theorem cartan_evaluation_of_logarithm_factorization
    {EB HB ET HT EG HG E₀ H₀ Ehat Hhat B T G B₀ Ghat M A V W : Type*}
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB]
    [FiniteDimensional ℝ EB] [TopologicalSpace HB]
    (IB : ModelWithCorners ℝ EB HB)
    [Group B] [TopologicalSpace B] [ChartedSpace HB B] [LieGroup IB ∞ B]
    [BoundarylessManifold IB B] [T2Space B]
    [NormedAddCommGroup ET] [NormedSpace ℝ ET] [CompleteSpace ET] [TopologicalSpace HT]
    (IT : ModelWithCorners ℝ ET HT)
    [Group T] [TopologicalSpace T] [ChartedSpace HT T] [LieGroup IT ∞ T]
    [BoundarylessManifold IT T] [T2Space T]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    (IG : ModelWithCorners ℝ EG HG)
    [Group G] [TopologicalSpace G] [ChartedSpace HG G]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
    (I₀ : ModelWithCorners ℝ E₀ H₀)
    [Group B₀] [TopologicalSpace B₀] [ChartedSpace H₀ B₀]
    [NormedAddCommGroup Ehat] [NormedSpace ℝ Ehat] [CompleteSpace Ehat] [TopologicalSpace Hhat]
    (Ihat : ModelWithCorners ℝ Ehat Hhat)
    [Group Ghat] [TopologicalSpace Ghat] [ChartedSpace Hhat Ghat] [LieGroup Ihat ∞ Ghat]
    [Group M] [TopologicalSpace M] [DiscreteTopology M]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (m : B →* M) (hm : Continuous m) (k : M →* G)
    (q : B →* B₀) (hq : ContMDiff IB I₀ ∞ q)
    (hqs : Function.Surjective (mfderiv IB I₀ q (1 : B)))
    (p : B₀ →* T) (hp : ContMDiff I₀ IT ∞ p)
    (s : T →* B₀) (hs : ContMDiff IT I₀ ∞ s)
    (i : B₀ →* G) (hi : ContMDiff I₀ IG ∞ i)
    (j : T →* G) (hj : ContMDiff IT IG ∞ j)
    (hii : Function.Injective (mfderiv I₀ IG i (1 : B₀)))
    (hji : Function.Injective (mfderiv IT IG j (1 : T)))
    (hsp : p.comp s = MonoidHom.id T) (hsj : i.comp s = j)
    (r : Ghat →* G) (hr : ContMDiff Ihat IG ∞ r)
    (hri : Function.Injective (mfderiv Ihat IG r (1 : Ghat)))
    (b : B →* Ghat) (hb : ContMDiff IB Ihat ∞ b) (hcomm : r.comp b = i.comp q)
    (c : GroupLieAlgebra IT T ≃ₗ[ℝ] A)
    (logA : B →* Multiplicative A)
    (hlog : ContMDiff IB 𝓘(ℝ, A) ∞ (fun b : B ↦ (logA b).toAdd))
    (hfactor : ∀ x : B, k (m x) * j (lieGroupExp (I := IT) (c.symm (logA x).toAdd)) =
      j (p (q x)))
    (a : LieSubalgebra ℝ (GroupLieAlgebra Ihat Ghat)) (eA : a ≃ₗ[ℝ] A)
    (hcoords : ∀ X : a, mfderiv Ihat IG r 1 (X : GroupLieAlgebra Ihat Ghat) =
      mfderiv IT IG j 1 (c.symm (eA X)))
    (η : A →ₗ[ℝ] ℂ)
    (d : (ℂ ⊗[ℝ] GroupLieAlgebra Ihat Ghat) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (F : V →ₗ[ℂ] W)
    (hBorel : ∀ (Y : GroupLieAlgebra IB B) (v : V),
      F (d ((1 : ℂ) ⊗ₜ[ℝ] mfderiv IB Ihat b 1 Y) v) =
        η (mfderiv IB 𝓘(ℝ, A) (fun x : B ↦ (logA x).toAdd) 1 Y) • F v)
    (X : a) (v : V) :
    F (d ((1 : ℂ) ⊗ₜ[ℝ] (X : GroupLieAlgebra Ihat Ghat)) v) = η (eA X) • F v := by
  let Z := c.symm (eA X)
  obtain ⟨Y, hY⟩ := hqs (mfderiv IT I₀ s 1 Z)
  have hiq : LieGroups.homLieDifferential (I := IB) (J := IG) (i.comp q) Y =
      LieGroups.homLieDifferential (I := IT) (J := IG) j Z := by
    have his := LieGroups.homLieDifferential_comp s i hs hi
    rw [hsj] at his
    rw [LieGroups.homLieDifferential_comp q i hq hi]
    change LieGroups.homLieDifferential (I := I₀) (J := IG) i
      (mfderiv IB I₀ q 1 Y) = LieGroups.homLieDifferential (I := IT) (J := IG) j Z
    rw [hY]
    exact (DFunLike.congr_fun his Z).symm
  have hbY : mfderiv IB Ihat b 1 Y = (X : GroupLieAlgebra Ihat Ghat) := by
    apply hri
    change LieGroups.homLieDifferential (I := Ihat) (J := IG) r
      (LieGroups.homLieDifferential (I := IB) (J := Ihat) b Y) =
        LieGroups.homLieDifferential (I := Ihat) (J := IG) r (X : GroupLieAlgebra Ihat Ghat)
    have hbr := DFunLike.congr_fun (LieGroups.homLieDifferential_comp b r hb hr) Y
    rw [hcomm] at hbr
    exact (hbr.symm.trans hiq).trans (hcoords X).symm
  have hlogY := logarithm_mfderiv_on_covering_cartan_of_factorization
    IB IT IG I₀ m hm k q hq p hp s hs i hi j hj hii hji hsp hsj c logA hlog hfactor Y Z hiq
  have hvalue := hBorel Y v
  rw [hbY, hlogY] at hvalue
  simpa only [Z, c.apply_symm_apply] using hvalue

end Langlands.RealCoveringGroups
