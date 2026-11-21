import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponentialPower
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothVectorCharacterUniqueness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Notation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OpenSubgroupInductionRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCentralPrincipalSeries
import Mathlib.LinearAlgebra.Trace

/-! # The positive split central factor of the Levi -/

noncomputable section

open scoped ContDiff Manifold
open Representation

namespace Langlands.RealCoveringGroups

local notation "Chart" E:arg => 𝓘(ℝ, E)

/-- The self chart of the real vector space, with its additive group written
multiplicatively. -/
abbrev realVectorGroupChartedSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ChartedSpace V (Multiplicative V) :=
  inferInstanceAs (ChartedSpace V V)

attribute [local instance] realVectorGroupChartedSpace

/-- Addition and negation in the real vector space give the Lie group
operations in multiplicative notation. -/
theorem realVectorGroupLieGroup (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    LieGroup (Chart V) ∞ (Multiplicative V) :=
  { toContMDiffMul :=
      { toIsManifold := inferInstanceAs (IsManifold (Chart V) ∞ V)
        contMDiff_mul := by
          change ContMDiff ((Chart V).prod (Chart V)) (Chart V) ∞
            (fun x : V × V ↦ x.1 + x.2)
          rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
          exact (contDiff_fst.add contDiff_snd).contMDiff }
    contMDiff_inv := show ContMDiff (Chart V) (Chart V) ∞ (fun x : V ↦ -x) from
      contDiff_neg.contMDiff }

attribute [local instance] realVectorGroupLieGroup

local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
private theorem mfderiv_lieGroupExp_comp_linear_at_zero
    {E U G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace E G] [LieGroup (Chart E) ∞ G]
    (s : U →ₗ[ℝ] GroupLieAlgebra (Chart E) G) (X : U) :
    mfderiv (Chart U) (Chart E) (fun x : U ↦ lieGroupExp (I := Chart E) (s x)) 0 X = s X := by
  let f (x : U) := lieGroupExp (I := Chart E) (s x)
  let γ (t : ℝ) := t • X
  let S : U →ₗ[ℝ] E := s
  have hf : ContMDiff (Chart U) (Chart E) ∞ f :=
    (contMDiff_lieGroupExp (I := Chart E) (G := G)).comp
      S.toContinuousLinearMap.contMDiff
  have hγ : HasDerivAt γ X 0 := by simpa [γ] using (hasDerivAt_id (0 : ℝ)).smul_const X
  have hγD : mfderiv (Chart ℝ) (Chart U) γ 0 (1 : ℝ) = X := by
    rw [mfderiv_eq_fderiv, hγ.hasFDerivAt.fderiv]
    exact one_smul ℝ X
  have h := mfderiv_comp_apply_of_eq (0 : ℝ)
    (hf.mdifferentiableAt (by simp) (x := (0 : U)))
    hγ.differentiableAt.mdifferentiableAt (show γ 0 = 0 by simp [γ]) (1 : ℝ)
  have he : f ∘ γ = fun t : ℝ ↦ lieGroupExp (I := Chart E) (t • s X) := by
    funext t
    exact congrArg (lieGroupExp (I := Chart E) (G := G)) (map_smul s t X)
  rw [he, mfderiv_lieGroupExp_smul_zero, hγD] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The restriction of the positive Cartan exponential to the split
centre lifts through the Levi Borel inclusion. Its logarithm is the
inclusion of the central coordinates, and its adjoint traces vanish.

Blueprint: unitary_shimura.split_central_character_unitarity
-/
theorem exists_levi_splitCentralFactor
    {EG EB G V : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG] [CompleteSpace EG]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB] [CompleteSpace EB]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace EG G] [LieGroup (Chart EG) ∞ G]
    (B : Subgroup G) [ChartedSpace EB B] [LieGroup (Chart EB) ∞ B]
    (hB : ContMDiff (Chart EB) (Chart EG) ∞ B.subtype)
    (Z : Submodule ℝ V) (c : Z →ₗ[ℝ] GroupLieAlgebra (Chart EG) G)
    (p : Multiplicative Z →* G)
    (hp : ∀ X : Z, p (Multiplicative.ofAdd X) = lieGroupExp (I := Chart EG) (c X))
    (logA : B →* Multiplicative V)
    (hlog : ContMDiff (Chart EB) (Chart V) ∞ (fun b ↦ (logA b).toAdd)) :
    let dj := LieGroups.homLieHom B.subtype hB
    Function.Injective dj →
    c.range ≤ dj.toLinearMap.range →
    (∀ X Y : Z, ⁅c X, c Y⁆ = 0) →
    (∀ (Y : GroupLieAlgebra (Chart EB) B) (X : Z), dj Y = c X →
      mfderiv (Chart EB) (Chart V) (fun b ↦ (logA b).toAdd) 1 Y = (X : V)) →
    ∃ f : Multiplicative Z →* B,
      B.subtype.comp f = p ∧ ContMDiff (Chart Z) (Chart EB) ∞ f ∧
      ContMDiff (Chart Z) (Chart EG) ∞ p ∧
      Function.Injective p ∧
      (∀ X : GroupLieAlgebra (Chart Z) (Multiplicative Z),
        LieGroups.homLieDifferential (I := Chart Z) (J := Chart EG) p X = c X) ∧
      (∀ x : Multiplicative Z, (logA (f x)).toAdd = (x.toAdd : V)) ∧
      ∀ X : GroupLieAlgebra (Chart Z) (Multiplicative Z),
        LinearMap.trace ℝ _ (LieAlgebra.ad ℝ _ X) = 0 := by
  intro dj hji hle hc hcartan
  let s := (LinearEquiv.ofInjective dj.toLinearMap hji).symm.toLinearMap.comp
    (c.codRestrict dj.toLinearMap.range fun X ↦ hle ⟨X, rfl⟩)
  have hs (X : Z) : dj (s X) = c X := by
    exact congrArg Subtype.val ((LinearEquiv.ofInjective dj.toLinearMap hji).apply_symm_apply
      (c.codRestrict dj.toLinearMap.range (fun Y ↦ hle ⟨Y, rfl⟩) X))
  have hmem (x : Multiplicative Z) : p x ∈ B := by
    have he := lieGroupExp_naturality B.subtype hB (s x.toAdd)
    change ((lieGroupExp (I := Chart EB) (s x.toAdd) : B) : G) =
      lieGroupExp (I := Chart EG) (dj (s x.toAdd)) at he
    rw [hs, ← hp x.toAdd] at he
    exact he ▸ (lieGroupExp (I := Chart EB) (s x.toAdd) : B).property
  let f := p.codRestrict B hmem
  have hf (x : Multiplicative Z) : f x = lieGroupExp (I := Chart EB) (s x.toAdd) := by
    apply Subtype.ext
    exact (hp x.toAdd).trans ((congrArg (lieGroupExp (I := Chart EG) (G := G)) (hs x.toAdd)).symm.trans
      (lieGroupExp_naturality B.subtype hB (s x.toAdd)).symm)
  have hfs : ContMDiff (Chart Z) (Chart EB) ∞ f := by
    have he : (f : Multiplicative Z → B) = fun x ↦ lieGroupExp (I := Chart EB) (s x.toAdd) :=
      funext hf
    rw [he]
    let S : Z →ₗ[ℝ] EB := s
    exact (contMDiff_lieGroupExp (I := Chart EB) (G := B)).comp
      S.toContinuousLinearMap.contMDiff
  have hlogs (x : Multiplicative Z) : (logA (f x)).toAdd = (x.toAdd : V) := by
    rw [hf, vectorCharacter_lieGroupExp_eq_mfderiv (Chart EB) logA hlog]
    exact hcartan _ _ (hs x.toAdd)
  have hpi : Function.Injective p := by
    intro x y h
    have hxy : f x = f y := Subtype.ext h
    exact Subtype.ext ((hlogs x).symm.trans ((congrArg (fun b ↦ (logA b).toAdd) hxy).trans (hlogs y)))
  have hps : ContMDiff (Chart Z) (Chart EG) ∞ p := hB.comp hfs
  let dp := LieGroups.homLieHom p hps
  have hd (X : GroupLieAlgebra (Chart Z) (Multiplicative Z)) : dp X = c X := by
    have he : (p : Multiplicative Z → G) = fun x ↦ lieGroupExp (I := Chart EG) (c x.toAdd) :=
      funext fun x ↦ hp x.toAdd
    change mfderiv (Chart Z) (Chart EG) p 1 X = c X
    rw [he]
    exact mfderiv_lieGroupExp_comp_linear_at_zero c X
  refine ⟨f, rfl, hfs, hps, hpi, hd, hlogs, ?_⟩
  have hdi : Function.Injective dp := by
    intro x y hxy
    rw [hd, hd] at hxy
    have hh := hji ((hs x).trans (hxy.trans (hs y).symm))
    exact Subtype.ext ((hcartan _ x (hs x)).symm.trans
      ((congrArg (mfderiv (Chart EB) (Chart V) (fun b ↦ (logA b).toAdd) 1) hh).trans
        (hcartan _ y (hs y))))
  intro X
  have hzero : LieAlgebra.ad ℝ (GroupLieAlgebra (Chart Z) (Multiplicative Z)) X = 0 := by
    ext Y
    change ⁅X, Y⁆ = 0
    apply hdi
    calc
      dp ⁅X, Y⁆ = ⁅dp X, dp Y⁆ := dp.map_lie X Y
      _ = ⁅c X, c Y⁆ := by rw [hd X, hd Y]
      _ = 0 := hc X Y
      _ = dp 0 := (map_zero dp).symm
  rw [hzero, map_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The positive Cartan exponential on central coordinates factors
through the Levi by exponentiating the lifted coordinates.

Blueprint: unitary_shimura.split_central_character_unitarity
-/
theorem exists_levi_splitCentralExponential_of_positiveCartan
    {EG EL G L V : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [NormedAddCommGroup EL] [NormedSpace ℝ EL] [CompleteSpace EL]
    [AddCommGroup V] [Module ℝ V]
    [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace EG G] [LieGroup (Chart EG) ∞ G]
    [Group L] [TopologicalSpace L] [T2Space L] [ChartedSpace EL L] [LieGroup (Chart EL) ∞ L]
    (i : L →* G) (hi : ContMDiff (Chart EL) (Chart EG) ∞ i) (hii : Function.Injective i)
    (Z : Submodule ℝ V) (c : Z →ₗ[ℝ] GroupLieAlgebra (Chart EL) L)
    (v : V →ₗ[ℝ] GroupLieAlgebra (Chart EG) G)
    (positive : Multiplicative V →* G) (hposi : Function.Injective positive)
    (hpos : ∀ X : V, positive (Multiplicative.ofAdd X) = lieGroupExp (I := Chart EG) (v X))
    (hc : ∀ X : Z, LieGroups.homLieDifferential (I := Chart EL) (J := Chart EG) i (c X) =
      v (X : V)) :
    ∃ p : Multiplicative Z →* L, Function.Injective p ∧
      (∀ X : Z, p (Multiplicative.ofAdd X) = lieGroupExp (I := Chart EL) (c X)) ∧
      ∀ X : Z, i (p (Multiplicative.ofAdd X)) = positive (Multiplicative.ofAdd (X : V)) := by
  let f (x : Multiplicative Z) := lieGroupExp (I := Chart EL) (c x.toAdd)
  have hf (x : Multiplicative Z) : i (f x) = positive (Multiplicative.ofAdd (x.toAdd : V)) := by
    calc
      i (f x) = lieGroupExp (I := Chart EG)
          (LieGroups.homLieDifferential (I := Chart EL) (J := Chart EG) i (c x.toAdd)) :=
        lieGroupExp_naturality i hi (c x.toAdd)
      _ = positive (Multiplicative.ofAdd (x.toAdd : V)) := by rw [hc, hpos]
  let p : Multiplicative Z →* L :=
    { toFun := f
      map_one' := by
        change lieGroupExp (I := Chart EL) (c 0) = 1
        rw [map_zero, lieGroupExp_zero]
      map_mul' := by
        intro x y
        apply hii
        rw [map_mul, hf, hf, hf, ← map_mul]
        rfl }
  refine ⟨p, ?_, fun _ ↦ rfl, fun X ↦ hf (Multiplicative.ofAdd X)⟩
  intro x y hxy
  have h := congrArg i hxy
  change i (f x) = i (f y) at h
  rw [hf, hf] at h
  exact congrArg Multiplicative.ofAdd (Subtype.ext (congrArg Multiplicative.toAdd (hposi h)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- The positive central exponential in the Levi gives the central
coordinate of the product covering and the corresponding normalized
Borel logarithm. Its differential identifies the central coordinates
with the full centre of the Levi Lie algebra.

Blueprint: unitary_shimura.split_central_character_unitarity
-/
theorem exists_levi_splitCentral_covering_coordinate
    {EG EL EB G L V : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG] [CompleteSpace EG]
    [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [CompleteSpace EL]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB] [CompleteSpace EB]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace EG G] [LieGroup (Chart EG) ∞ G]
    [Group L] [TopologicalSpace L] [T2Space L] [ChartedSpace EL L] [LieGroup (Chart EL) ∞ L]
    (i : L →* G) (hi : ContMDiff (Chart EL) (Chart EG) ∞ i) (hii : Function.Injective i)
    (B : Subgroup G) [ChartedSpace EB B] [LieGroup (Chart EB) ∞ B]
    (hB : ContMDiff (Chart EB) (Chart EG) ∞ B.subtype)
    (Z : Submodule ℝ V) (c : Z →ₗ[ℝ] GroupLieAlgebra (Chart EL) L)
    (hci : Function.Injective c)
    (hcR : c.range = (LieAlgebra.center ℝ (GroupLieAlgebra (Chart EL) L)).toSubmodule)
    (v : V →ₗ[ℝ] GroupLieAlgebra (Chart EG) G)
    (positive : Multiplicative V →* G) (hposi : Function.Injective positive)
    (hpos : ∀ X : V, positive (Multiplicative.ofAdd X) = lieGroupExp (I := Chart EG) (v X))
    (hc : ∀ X : Z, LieGroups.homLieDifferential (I := Chart EL) (J := Chart EG) i (c X) =
      v (X : V))
    (logA : B →* Multiplicative V)
    (hlog : ContMDiff (Chart EB) (Chart V) ∞ (fun b ↦ (logA b).toAdd)) :
    let dj := LieGroups.homLieHom B.subtype hB
    let cG := v.comp Z.subtype
    Function.Injective dj →
    cG.range ≤ dj.toLinearMap.range →
    (∀ (Y : GroupLieAlgebra (Chart EB) B) (X : Z), dj Y = cG X →
      mfderiv (Chart EB) (Chart V) (fun b ↦ (logA b).toAdd) 1 Y = (X : V)) →
    ∃ (p : Multiplicative Z →* L) (hp : ContMDiff (Chart Z) (Chart EL) ∞ p),
      Function.Injective p ∧ Function.Injective (LieGroups.homLieHom p hp) ∧
      (LieGroups.homLieHom p hp).toLinearMap.range =
        (LieAlgebra.center ℝ (GroupLieAlgebra (Chart EL) L)).toSubmodule ∧
      (∀ X : Z, i (p (Multiplicative.ofAdd X)) = positive (Multiplicative.ofAdd (X : V))) ∧
      ∃ f : Multiplicative Z →* B, B.subtype.comp f = i.comp p ∧
        (∀ (z : Multiplicative Z) (y : B), (y : G) = i (p z) →
          (logA y).toAdd = (z.toAdd : V)) ∧
        ∀ X : GroupLieAlgebra (Chart Z) (Multiplicative Z),
          LinearMap.trace ℝ _ (LieAlgebra.ad ℝ _ X) = 0 := by
  intro dj cG hji hle hcartan
  obtain ⟨p, hpi, hpExp, hpG⟩ := exists_levi_splitCentralExponential_of_positiveCartan
    i hi hii Z c v positive hposi hpos hc
  have he : (p : Multiplicative Z → L) = fun x ↦ lieGroupExp (I := Chart EL) (c x.toAdd) :=
    funext fun x ↦ hpExp x.toAdd
  have hp : ContMDiff (Chart Z) (Chart EL) ∞ p := by
    rw [he]
    let C : Z →ₗ[ℝ] EL := c
    exact (contMDiff_lieGroupExp (I := Chart EL) (G := L)).comp C.toContinuousLinearMap.contMDiff
  have hd : (LieGroups.homLieHom p hp).toLinearMap = c := by
    ext X
    change mfderiv (Chart Z) (Chart EL) p 1 X = c X
    rw [he]
    exact mfderiv_lieGroupExp_comp_linear_at_zero c X
  have hdi : Function.Injective (LieGroups.homLieHom p hp) := by
    change Function.Injective (LieGroups.homLieHom p hp).toLinearMap
    rwa [hd]
  have hExp (X : Z) : (i.comp p) (Multiplicative.ofAdd X) =
      lieGroupExp (I := Chart EG) (cG X) :=
    (hpG X).trans (hpos (X : V))
  have habelian (X Y : Z) : ⁅cG X, cG Y⁆ = 0 := by
    let di := LieGroups.homLieHom i hi
    have hX : di (c X) = cG X := hc X
    have hY : di (c Y) = cG Y := hc Y
    have hcz : c Y ∈ LieAlgebra.center ℝ (GroupLieAlgebra (Chart EL) L) := by
      change c Y ∈ (LieAlgebra.center ℝ (GroupLieAlgebra (Chart EL) L)).toSubmodule
      rw [← hcR]
      exact ⟨Y, rfl⟩
    have hzero : ⁅c X, c Y⁆ = 0 :=
      (LieModule.mem_maxTrivSubmodule ℝ _ _ _).mp hcz (c X)
    rw [← hX, ← hY, ← di.map_lie, hzero, map_zero]
  obtain ⟨f, hf, _, _, _, _, hlogs, htrace⟩ :=
    exists_levi_splitCentralFactor B hB Z cG (i.comp p) hExp logA hlog hji hle habelian hcartan
  refine ⟨p, hp, hpi, hdi, hd.symm ▸ hcR, hpG, f, hf, ?_, htrace⟩
  intro z y hy
  have hyf : y = f z := Subtype.ext (hy.trans (DFunLike.congr_fun hf z).symm)
  exact hyf.symm ▸ hlogs z

set_option backward.isDefEq.respectTransparency false in
/-- The positive split central group has trivial inverse image of the
compact subgroup, since the Cartan involution inverts its exponential.
For a covering group apply this to the projection of the exponential.

Blueprint: unitary_shimura.split_central_character_unitarity
-/
theorem comap_cartanFixedSubgroup_eq_bot_of_antifixed_exponential
    {E Z G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace E G] [LieGroup (Chart E) ∞ G]
    (c : Z →ₗ[ℝ] GroupLieAlgebra (Chart E) G) (p : Multiplicative Z →* G)
    (hpi : Function.Injective p)
    (hp : ∀ X : Z, p (Multiplicative.ofAdd X) = lieGroupExp (I := Chart E) (c X))
    (θ : MulAut G) (hθ : ContMDiff (Chart E) (Chart E) ∞ θ)
    (hanti : ∀ X : Z,
      LieGroups.homLieDifferential (I := Chart E) (J := Chart E) θ.toMonoidHom (c X) = -c X) :
    (cartanFixedSubgroup θ).comap p = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  have hfix : θ (p x) = p x := hx
  have hneg : θ (p x) = p x⁻¹ := by
    rw [show p x = lieGroupExp (I := Chart E) (c x.toAdd) from hp x.toAdd]
    change θ.toMonoidHom (lieGroupExp (I := Chart E) (c x.toAdd)) =
      p (Multiplicative.ofAdd (-x.toAdd))
    rw [lieGroupExp_naturality θ.toMonoidHom hθ]
    change lieGroupExp (I := Chart E)
      (LieGroups.homLieDifferential (I := Chart E) (J := Chart E) θ.toMonoidHom (c x.toAdd)) = _
    rw [hanti x.toAdd, hp, map_neg]
  have h := congrArg Multiplicative.toAdd (hpi (hfix.symm.trans hneg))
  change x.toAdd = -x.toAdd at h
  have ha : (2 : ℝ) • x.toAdd = 0 := by
    calc
      _ = x.toAdd + x.toAdd := two_smul ℝ _
      _ = x.toAdd + -x.toAdd := congrArg (fun y ↦ x.toAdd + y) h
      _ = 0 := add_neg_cancel _
  exact (smul_eq_zero.mp ha).resolve_left (by norm_num)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- For the central vector group with the identity logarithm, the
distinguished constituent is unitary precisely when the restriction
of the full parameter to the centre is purely imaginary.

Blueprint: unitary_shimura.split_central_character_unitarity
-/
theorem splitCentralVectorGroup_distinguished_and_unitarity_iff
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (Z : Submodule ℝ V) (ν : V →ₗ[ℝ] ℂ) :
    let C := Multiplicative Z
    let B : Subgroup C := ⊤
    let K : Subgroup C := ⊥
    let m : C →* K := 1
    let logA := MonoidHom.id C
    let σ := normalizedInducingRepresentation (m.comp B.subtype) (logA.comp B.subtype)
      (Representation.trivial ℂ K ℂ) ∅
      (ν.comp Z.subtype)
    let P := smoothFiniteCoinducedSubrepresentation (Chart Z) K.subtype B.subtype σ
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    let d := differentiatedInducedAction (I := Chart Z) K.subtype B.subtype σ
    let μ := Representation.trivial ℂ K ℂ
    HasDistinguishedJointTypeSubquotient μ P.toRepresentation d ∧
      (IsUnitarizableDistinguishedConstituent P.toRepresentation d μ ↔
        ∀ X : Z, (ν (X : V)).re = 0) := by
  intro C B K m logA σ P instP d μ
  let : CompleteSpace Z := FiniteDimensional.complete ℝ Z
  let : IsTopologicalGroup C := topologicalGroup_of_lieGroup (Chart Z) ∞
  let : ChartedSpace (Fin 0 → ℝ) K := ChartedSpace.ofDiscreteTopology
  have hs : ContMDiff (Chart Z) (Chart Z) ∞ (fun x : C ↦ (logA x).toAdd) :=
    contMDiff_id (I := Chart Z) (M := Z)
  have hd : Function.Surjective (mvfderiv (Chart Z) (fun x : C ↦ (logA x).toAdd) (1 : C)) := by
    change Function.Surjective (mfderiv (Chart Z) (Chart Z) (id : Z → Z) 0)
    rw [mfderiv_id]
    exact fun X ↦ ⟨X, rfl⟩
  have hK (k : K) : K.subtype k = 1 := k.property
  have hB : Function.Surjective B.subtype := fun x ↦ ⟨⟨x, Subgroup.mem_top x⟩, rfl⟩
  exact splitCentralPrincipalSeries_distinguished_and_unitarity_iff_of_surjective
    (Chart Z) (Chart (Fin 0 → ℝ)) B.subtype hB K.subtype hK m logA hs hd (ν.comp Z.subtype)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The split central factor of the normalized Levi product has trivial
compact type and its distinguished constituent is unitary precisely when
the restricted parameter is purely imaginary.

Blueprint: unitary_shimura.split_central_character_unitarity
-/
theorem splitCentralVectorGroup_normalizedPrincipalSeries_distinguished_and_unitarity_iff
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (Z : Submodule ℝ V) (B K : Subgroup (Multiplicative Z))
    (hB : B = ⊤) (hK : K = ⊥)
    (m : B →* ↥(B ⊓ K)) (ν : V →ₗ[ℝ] ℂ) :
    let logA := (MonoidHom.id (Multiplicative Z)).comp B.subtype
    let δ := Representation.trivial ℂ ↥(B ⊓ K) ℂ
    let μ := Representation.trivial ℂ K ℂ
    let P := normalizedPrincipalSeries (Chart Z) B K m logA δ ∅ (ν.comp Z.subtype)
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    let d := normalizedPrincipalSeriesLieAction (Chart Z) B K m logA δ ∅ (ν.comp Z.subtype)
    HasDistinguishedJointTypeSubquotient μ P.toRepresentation d ∧
      (IsUnitarizableDistinguishedConstituent P.toRepresentation d μ ↔
        ∀ X : Z, (ν (X : V)).re = 0) := by
  subst B
  subst K
  let C := Multiplicative Z
  let B : Subgroup C := ⊤
  let K : Subgroup C := ⊥
  let : CompleteSpace Z := FiniteDimensional.complete ℝ Z
  let : IsTopologicalGroup C := topologicalGroup_of_lieGroup (Chart Z) ∞
  let : ChartedSpace (Fin 0 → ℝ) K := ChartedSpace.ofDiscreteTopology
  let mC : C →* ↥(B ⊓ K) := 1
  have hm : mC.comp B.subtype = m := by
    apply MonoidHom.ext
    intro b
    apply Subtype.ext
    have h1 : (mC (B.subtype b) : C) = 1 := (mC (B.subtype b)).property.2
    have h2 : (m b : C) = 1 := (m b).property.2
    exact h1.trans h2.symm
  have hs : ContMDiff (Chart Z) (Chart Z) ∞ (fun x : C ↦ ((MonoidHom.id C) x).toAdd) :=
    contMDiff_id (I := Chart Z) (M := Z)
  have hd : Function.Surjective
      (mvfderiv (Chart Z) (fun x : C ↦ ((MonoidHom.id C) x).toAdd) (1 : C)) := by
    change Function.Surjective (mfderiv (Chart Z) (Chart Z) (id : Z → Z) 0)
    rw [mfderiv_id]
    exact fun X ↦ ⟨X, rfl⟩
  have hKi (k : K) : K.subtype k = 1 := k.property
  have hBi : Function.Surjective B.subtype := fun x ↦ ⟨⟨x, Subgroup.mem_top x⟩, rfl⟩
  rw [← hm]
  exact splitCentralPrincipalSeries_distinguished_and_unitarity_iff_of_surjective
    (Chart Z) (Chart (Fin 0 → ℝ)) B.subtype hBi K.subtype hKi mC (MonoidHom.id C)
    hs hd (ν.comp Z.subtype)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The central vector factor has full Borel subgroup, trivial compact
subgroup and retraction, and the ordinary vector logarithm. Its Borel
normalization has empty root system.

Blueprint: unitary_shimura.split_central_character_unitarity
-/
theorem splitCentralVectorGroup_normalizedInducingData
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (Z : Submodule ℝ V) :
    let C := Multiplicative Z
    let B : Subgroup C := ⊤
    let K : Subgroup C := ⊥
    let : Fact (IsOpen (B : Set C)) := ⟨isOpen_univ⟩
    let : ChartedSpace Z B := openSubgroupChartedSpace B
    let : LieGroup (Chart Z) ∞ B := openSubgroupLieGroup (Chart Z) B
    let : ChartedSpace (Fin 0 → ℝ) K := ChartedSpace.ofDiscreteTopology
    let m : B →* ↥(B ⊓ K) := 1
    let ℓ : B →* C := B.subtype
    let b (x : C) : B := ⟨x, Subgroup.mem_top x⟩
    let k (_ : C) : K := 1
    (∀ X : GroupLieAlgebra (Chart Z) C,
      LinearMap.trace ℝ _ (LieAlgebra.ad ℝ _ X) = 0) →
    LieGroup (Chart (Fin 0 → ℝ)) ∞ K ∧
    CompactSpace K ∧ Finite ↥(B ⊓ K) ∧
    Continuous m ∧ (∀ z, m (Subgroup.inclusion inf_le_left z) = z) ∧
    ContMDiff (Chart Z) (Chart Z) ∞ b ∧ ContMDiff (Chart Z) (Chart (Fin 0 → ℝ)) ∞ k ∧
    (∀ x, (b x : C) * (k x : C) = x) ∧
    ContMDiff (Chart Z) (Chart Z) ∞ (fun x ↦ (ℓ x).toAdd) ∧
    ℓ.comp (Subgroup.inclusion (show B ⊓ K ≤ B from inf_le_left)) = 1 ∧
    Function.Surjective (mfderiv (Chart Z) (Chart Z) (fun x ↦ (ℓ x).toAdd) 1) ∧
    ∀ X : GroupLieAlgebra (Chart Z) B, LinearMap.trace ℝ _ (LieAlgebra.ad ℝ _ X) = 0 := by
  intro C B K hB cB lB cK m ℓ b k htrace
  let := hB
  let := cB
  let := lB
  let := cK
  let : DiscreteTopology K := Finite.instDiscreteTopology
  let : LieGroup (Chart (Fin 0 → ℝ)) ∞ K :=
    { toContMDiffMul :=
        { toIsManifold := IsManifold.of_discreteTopology ∞
          contMDiff_mul := contMDiff_of_discreteTopology }
      contMDiff_inv := contMDiff_of_discreteTopology }
  let : Subsingleton ↥(B ⊓ K) :=
    ⟨fun x y ↦ Subtype.ext (x.property.2.trans y.property.2.symm)⟩
  let O : TopologicalSpace.Opens C := ⟨(B : Set C), hB.out⟩
  have hi : ContMDiff (Chart Z) (Chart Z) ∞ B.subtype :=
    contMDiff_subtype_val (U := O)
  have hb : ContMDiff (Chart Z) (Chart Z) ∞ b :=
    (ContMDiff.subtypeVal_comp_iff O b).mp contMDiff_id
  have hd : Function.Bijective (LieGroups.homLieDifferential
      (I := Chart Z) (J := Chart Z) B.subtype) :=
    bijective_homLieDifferential_openSubgroup (Chart Z) B
  let e := LieEquiv.ofBijective (LieGroups.homLieHom B.subtype hi) hd
  refine ⟨inferInstance, inferInstance, inferInstance, continuous_const,
    fun _ ↦ Subsingleton.elim _ _, hb, contMDiff_const, ?_, hi, ?_, hd.surjective, ?_⟩
  · intro x
    change x * 1 = x
    exact mul_one x
  · apply MonoidHom.ext
    intro z
    exact z.property.2
  · intro X
    have h := htrace (e X)
    rw [← LieAlgebra.conj_ad_apply, LinearMap.trace_conj'] at h
    exact h

/-- Normalized inducing data on the actual Borel and compact inverse
images in a split central vector group.

Blueprint: unitary_shimura.split_central_character_unitarity
-/
theorem splitCentralVectorGroup_normalizedInducingData_of_eq
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (Z : Submodule ℝ V) (B K : Subgroup (Multiplicative Z))
    (hB : B = ⊤) (hK : K = ⊥) :
    let C := Multiplicative Z
    let : Fact (IsOpen (B : Set C)) := ⟨by rw [hB]; exact isOpen_univ⟩
    let : ChartedSpace Z B := openSubgroupChartedSpace B
    let : LieGroup (Chart Z) ∞ B := openSubgroupLieGroup (Chart Z) B
    let : DiscreteTopology K := by rw [hK]; infer_instance
    let : ChartedSpace (Fin 0 → ℝ) K := ChartedSpace.ofDiscreteTopology
    let m : B →* ↥(B ⊓ K) := 1
    let ℓ : B →* C := B.subtype
    let b (x : C) : B := ⟨x, hB.symm ▸ Subgroup.mem_top x⟩
    let k (_ : C) : K := 1
    (∀ X : GroupLieAlgebra (Chart Z) C,
      LinearMap.trace ℝ _ (LieAlgebra.ad ℝ _ X) = 0) →
    LieGroup (Chart (Fin 0 → ℝ)) ∞ K ∧
    CompactSpace K ∧ Finite ↥(B ⊓ K) ∧
    Continuous m ∧ (∀ z, m (Subgroup.inclusion inf_le_left z) = z) ∧
    ContMDiff (Chart Z) (Chart Z) ∞ b ∧
    ContMDiff (Chart Z) (Chart (Fin 0 → ℝ)) ∞ k ∧
    (∀ x, (b x : C) * (k x : C) = x ∧ m (b x) = 1) ∧
    ContMDiff (Chart Z) (Chart Z) ∞ (fun x ↦ (ℓ x).toAdd) ∧
    Function.Surjective (mfderiv (Chart Z) (Chart Z) (fun x ↦ (ℓ x).toAdd) 1) ∧
    ∀ X : GroupLieAlgebra (Chart Z) B, LinearMap.trace ℝ _ (LieAlgebra.ad ℝ _ X) = 0 := by
  subst B
  subst K
  intro C hO cB lB dK cK m ℓ b k htrace
  obtain ⟨hLie, hCompact, hFinite, hm, hret, hb, hk, hBK, hℓ, _, hsurj, htr⟩ :=
    splitCentralVectorGroup_normalizedInducingData Z htrace
  exact ⟨hLie, hCompact, hFinite, hm, hret, hb, hk, fun x ↦ ⟨hBK x, rfl⟩, hℓ, hsurj, htr⟩

end Langlands.RealCoveringGroups
