import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecializationGroupComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponentialPower
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OppositeSpecializationProduct
import LanglandsLean.AlgebraicGroups.Tori.SplitTorusSmooth
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Dominance of opposite multiplication and connectedness of the Levi

The home entry is `unitary_shimura.cocharacter_conjugation`.
The opposite product has surjective differential at the identity.
Dominance and universal injectivity give irreducibility of the filtration
after extending scalars to any algebraically closed field.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite TauCeti
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.AlgHomPointsPresheaf Langlands.Tori
open scoped CategoryTheory.MonObj MonoidalCategory TensorProduct ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups



local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ

local instance oppositeDominance_Over (Q : Grp (Over S)) : Q.X.left.Over S := ⟨Q.X.hom⟩
local instance oppositeDominance_GrpObj (Q : Grp (Over S)) : GrpObj (Q.X.left.asOver S) := Q.grp
local instance oppositeDominance_Topology (Q : Grp (Over S)) :
    TopologicalSpace (pt ⟶ Q.X) := realPointsTopology Q.X.left
local instance oppositeDominance_Smooth (Q : Grp (Over S)) [Smooth Q.X.hom] :
    Smooth (Q.X.left ↘ S) := inferInstanceAs (Smooth Q.X.hom)

local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
local notation "Tangent" Q:arg => GroupLieAlgebra (Chart Q) (pt ⟶ Grp.X Q)

local instance oppositeDominance_Charts (Q : Grp (Over S)) [IsAffine Q.X.left] [Smooth Q.X.hom] :
    ChartedSpace (Model Q) (pt ⟶ Q.X) := realPointsChartedSpace Q.X.left
local instance oppositeDominance_LieGroup (Q : Grp (Over S))
    [IsAffine Q.X.left] [Smooth Q.X.hom] :
    LieGroup (Chart Q) ∞ (pt ⟶ Q.X) := realPoints_lieGroup Q.X.left

local instance oppositeDominance_T2 (Q : Grp (Over S)) [IsAffine Q.X.left] :
    T2Space (pt ⟶ Q.X) := realPoints_t2Space Q.X.left
local instance oppositeDominance_MinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance oppositeDominance_FiniteDimensional (Q : Grp (Over S))
    [IsAffine Q.X.left] [Smooth Q.X.hom] : FiniteDimensional ℝ (Tangent Q) :=
  inferInstanceAs (FiniteDimensional ℝ (Model Q))

private abbrev oppositeRealMap {H G : Grp (Over S)} (f : H ⟶ G) :
    (pt ⟶ H.X) →* (pt ⟶ G.X) := ((yonedaGrp.map f).app (op pt)).hom

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeRealMap_smooth {K G : Grp (Over S)}
    [IsAffine K.X.left] [Smooth K.X.hom] [IsAffine G.X.left] [Smooth G.X.hom]
    (i : K ⟶ G) : ContMDiff (Chart K) (Chart G) ∞ (oppositeRealMap i) := by
  let f := i.hom.hom.left
  let : f.IsOver S := ⟨i.hom.hom.w⟩
  let : IsMonHom (f.asOver S) := by
    change IsMonHom i.hom.hom
    infer_instance
  exact contMDiff_realPointsMap K.X.left f


open CategoryTheory.CartesianMonoidalCategory Filter

set_option backward.isDefEq.respectTransparency false in
private theorem opposite_mfderiv_exp_zero_apply
    (Q : Grp (Over S)) [IsAffine Q.X.left] [Smooth Q.X.hom] (v : Model Q) :
    @Eq (Model Q) (mfderiv 𝓘(ℝ, Model Q) (Chart Q)
      (fun z : Model Q ↦ lieGroupExp (I := Chart Q) (G := pt ⟶ Q.X) z) 0 v) v := by
  let e : Model Q → (pt ⟶ Q.X) := fun z ↦ lieGroupExp (I := Chart Q) z
  have he : ContMDiff 𝓘(ℝ, Model Q) (Chart Q) ∞ e := contMDiff_lieGroupExp
  let l : ℝ →L[ℝ] Model Q := (1 : ℝ →L[ℝ] ℝ).smulRight v
  have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Model Q) l 0 = l :=
    l.hasFDerivAt.hasMFDerivAt.mfderiv
  have hl : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Model Q) ∞ l := l.contMDiff
  have h := mfderiv_comp_apply_of_eq (0 : ℝ) (he.mdifferentiableAt (x := 0) (by simp))
    (hl.mdifferentiableAt (x := 0) (by simp)) (map_zero l) (1 : ℝ)
  rw [hd] at h
  have hcurve : e ∘ l = fun t : ℝ ↦ lieGroupExp (I := Chart Q) (t • v) := rfl
  rw [hcurve, mfderiv_lieGroupExp_smul_zero] at h
  have h1 : l (1 : ℝ) = v := by
    change (1 : ℝ) • v = v
    exact one_smul ℝ v
  exact (congrArg (fun z : Model Q ↦ mfderiv 𝓘(ℝ, Model Q) (Chart Q) e 0 z) h1.symm).trans h.symm

set_option backward.isDefEq.respectTransparency false in
private theorem opposite_expImage_comp_differential
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U G : Grp (Over S)} [IsAffine U.X.left] [Smooth U.X.hom]
    [IsAffine G.X.left] [Smooth G.X.hom] (i : U ⟶ G) (p : P →L[ℝ] Model U) :
    let f : P → (pt ⟶ G.X) := fun v ↦ oppositeRealMap i (lieGroupExp (I := Chart U) (p v))
    ContMDiff 𝓘(ℝ, P) (Chart G) ∞ f ∧ f 0 = 1 ∧
      ∀ v, @Eq (Model G) (mfderiv 𝓘(ℝ, P) (Chart G) f 0 v)
        (LieGroups.homLieDifferential (I := Chart U) (J := Chart G) (oppositeRealMap i) (p v)) := by
  intro f
  let e : Model U → (pt ⟶ U.X) := fun x ↦ lieGroupExp (I := Chart U) x
  have he : ContMDiff 𝓘(ℝ, Model U) (Chart U) ∞ e := contMDiff_lieGroupExp
  have h₀ : e (p 0) = 1 := by rw [map_zero]; exact lieGroupExp_zero
  have hi := oppositeRealMap_smooth i
  refine ⟨hi.comp (he.comp p.contMDiff), ?_, ?_⟩
  · change oppositeRealMap i (e (p 0)) = 1
    rw [h₀, map_one]
  · intro v
    have hpSmooth : ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, Model U) ∞ p := p.contMDiff
    have hp := mfderiv_comp_apply_of_eq (0 : P) (he.mdifferentiableAt (x := 0) (by simp))
      (hpSmooth.mdifferentiableAt (x := 0) (by simp)) (map_zero p) v
    have hdp : mfderiv 𝓘(ℝ, P) 𝓘(ℝ, Model U) p 0 = p :=
      p.hasFDerivAt.hasMFDerivAt.mfderiv
    rw [hdp] at hp
    have hep : @Eq (Model U) (mfderiv 𝓘(ℝ, P) (Chart U) (e ∘ p) 0 v) (p v) :=
      hp.trans (opposite_mfderiv_exp_zero_apply U (p v))
    have hi' := mfderiv_comp_apply_of_eq (0 : P) (hi.mdifferentiableAt (x := 1) (by simp))
      ((he.comp p.contMDiff).mdifferentiableAt (x := 0) (by simp)) h₀ v
    rw [hep] at hi'
    exact hi'

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- If the differential images of two smooth affine real algebraic groups
span the tangent space of the ambient group, their multiplication morphism
is dominant after extension of scalars to any field.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem isDominant_scalarExtension_subgroupMultiplication_of_differential_sup_eq_top
    (k : Type) [Field k] [Algebra ℝ k]
    {U P G : Grp (Over S)}
    [IsAffine U.X.left] [Smooth U.X.hom] [IsAffine P.X.left] [Smooth P.X.hom]
    [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    (i : U ⟶ G) (j : P ⟶ G)
    (h : (LieGroups.homLieDifferential (I := Chart U) (J := Chart G) (oppositeRealMap i)).toLinearMap.range ⊔
      (LieGroups.homLieDifferential (I := Chart P) (J := Chart G) (oppositeRealMap j)).toLinearMap.range = ⊤) :
    let f : U.X ⊗ P.X ⟶ G.X :=
      (fst U.X P.X ≫ i.hom.hom) * (snd U.X P.X ≫ j.hom.hom)
    IsDominant (((Over.pullback (Spec.map
      (CommRingCat.ofHom (algebraMap ℝ k)))).map f).left) := by
  intro f
  let E := Model U × Model P
  let a : E →L[ℝ] Model U := ContinuousLinearMap.fst ℝ (Model U) (Model P)
  let b : E →L[ℝ] Model P := ContinuousLinearMap.snd ℝ (Model U) (Model P)
  let F : E → (pt ⟶ G.X) := fun v ↦
    oppositeRealMap i (lieGroupExp (I := Chart U) (a v)) *
      oppositeRealMap j (lieGroupExp (I := Chart P) (b v))
  obtain ⟨hi, hi₀, hdi⟩ := opposite_expImage_comp_differential i a
  obtain ⟨hj, hj₀, hdj⟩ := opposite_expImage_comp_differential j b
  have hF : ContMDiff 𝓘(ℝ, E) (Chart G) ∞ F := hi.mul hj
  have hF₀ : F 0 = 1 := by
    exact (congrArg₂ (· * ·) hi₀ hj₀).trans (one_mul _)
  have hdF : Function.Surjective (mfderiv 𝓘(ℝ, E) (Chart G) F 0) := by
    intro z
    have hz : z ∈ (⊤ : Submodule ℝ (Tangent G)) := trivial
    rw [← h] at hz
    obtain ⟨_, ⟨u, rfl⟩, _, ⟨p, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hz
    refine ⟨(u, p), ?_⟩
    change @Eq (Model G) (mfderiv 𝓘(ℝ, E) (Chart G) F 0 (u, p)) _
    rw [mfderiv_mul_at_zero_apply hi hj hi₀ hj₀, hdi, hdj]
    rfl
  obtain ⟨V, hV, ho, h1⟩ := mem_nhds_iff.mp
    (range_mem_nhds_of_surjective_mfderiv hF hF₀ hdF)
  let : IsAffineHom U.X.hom := isAffineHom_of_isAffine _
  let : IsAffineHom P.X.hom := isAffineHom_of_isAffine _
  let : IsAffine (U.X ⊗ P.X).left := by rw [Over.tensorObj_left]; infer_instance
  let : GeometricallyConnected (G.X.left ↘ S) := inferInstanceAs (GeometricallyConnected G.X.hom)
  apply isDominant_scalarExtension_of_open_realPoints_range k G.X.left f ho ⟨1, h1⟩
  intro y hy
  obtain ⟨v, rfl⟩ := hV hy
  refine ⟨lift (lieGroupExp (I := Chart U) (a v)) (lieGroupExp (I := Chart P) (b v)), ?_⟩
  change lift _ _ ≫ ((fst U.X P.X ≫ i.hom.hom) * (snd U.X P.X ≫ j.hom.hom)) = F v
  simp only [MonObj.comp_mul, ← Category.assoc, lift_fst, lift_snd]
  rfl

open LieAlgebra LieModule

private theorem imaginaryParameterElement_neg_for_opposite
    {D : Type*} [LieRing D] [LieAlgebra ℝ D] [FiniteDimensional ℝ D] [IsKilling ℝ D]
    (a : LieSubalgebra ℝ D) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a D]
    (ν : a →ₗ[ℝ] ℂ) :
    imaginaryParameterElement a (-ν) = -imaginaryParameterElement a ν := by
  simp only [imaginaryParameterElement, LinearMap.comp_neg, map_neg]

private theorem sup_negative_nonnegative_rootSpaces_eq_top
    {D : Type*} [LieRing D] [LieAlgebra ℝ D] [FiniteDimensional ℝ D]
    (a : LieSubalgebra ℝ D) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a D]
    (v : a.root → ℝ) :
    (⨆ α : {α : a.root // 0 < -v α}, (rootSpace a (α.1.1 : a → ℝ)).toSubmodule) ⊔
      (a.toSubmodule ⊔
        ⨆ α : {α : a.root // 0 ≤ v α}, (rootSpace a (α.1.1 : a → ℝ)).toSubmodule) = ⊤ := by
  apply top_unique
  rw [← LieSubmodule.top_toSubmodule (L := a), ← iSup_genWeightSpace_eq_top' ℝ a D,
    LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun α x hx ↦ ?_
  change x ∈ rootSpace a (α : a → ℝ) at hx
  by_cases hα : (α : a → ℝ) = 0
  · rw [hα, rootSpace_zero_eq] at hx
    exact Submodule.mem_sup.mpr
      ⟨0, zero_mem _, x, Submodule.mem_sup.mpr ⟨x, hx, 0, zero_mem _, add_zero x⟩, zero_add x⟩
  · let r : a.root := ⟨α, by simpa only [LieSubalgebra.root, Finset.mem_filter,
      Finset.mem_univ, true_and] using (show α.IsNonZero from hα)⟩
    rcases lt_or_ge (v r) 0 with h | h
    · exact le_sup_of_le_left
        (le_iSup (fun β : {β : a.root // 0 < -v β} ↦
          (rootSpace a (β.1.1 : a → ℝ)).toSubmodule) ⟨r, neg_pos.mpr h⟩) hx
    · exact le_sup_of_le_right (le_sup_of_le_right
        (le_iSup (fun β : {β : a.root // 0 ≤ v β} ↦
          (rootSpace a (β.1.1 : a → ℝ)).toSubmodule) ⟨r, h⟩)) hx

open LieAlgebra LieModule

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- For the two filtrations of the matched weights of an imaginary
parameter, multiplication of the opposite specialization kernel and the
nonnegative filtration subgroup is dominant after any field extension.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem isDominant_scalarExtension_oppositeSpecializationProduct
    (k : Type) [Field k] [Algebra ℝ k]
    {A G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom] [IsAffine A.X.left] [Smooth A.X.hom]
    (j : A ⟶ G) (hA : Langlands.Tori.IsSplitTorus ℝ A)
    [IsKilling ℝ (Tangent G)] (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)]
    (ha : (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
      (oppositeRealMap j)).toLinearMap.range = a.toSubmodule)
    (ν : a →ₗ[ℝ] ℂ)
    {n : ℕ} (ρ : G ⟶ GeneralLinear.groupScheme ℝ n) [IsClosedImmersion ρ.hom.hom.left]
    (m : Fin n → ℤ) (w : Fin n → ℝ) (hm : ∀ i k, m i < m k ↔ w i < w k)
    (hmat : ∀ t : ℝ, (generalLinearRealPointHom G.X.left n ρ
      (show pt ⟶ G.X from lieGroupExp (I := Chart G) (t • (imaginaryParameterElement a ν : Tangent G))) :
        Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ Real.exp (t * w i)))
    (P Q : Subobject G) (hP : IsClosedSubgroupScheme G P) (hQ : IsClosedSubgroupScheme G Q)
    (hPpts : ∀ (B : Type) [CommRing B] [Algebra ℝ B],
      subgroupSchemePoints G P (specOver ℝ B) = cocharacterFiltrationAlgebraPoints ρ m B)
    (hQpts : ∀ (B : Type) [CommRing B] [Algebra ℝ B],
      subgroupSchemePoints G Q (specOver ℝ B) = cocharacterFiltrationAlgebraPoints ρ (-m) B)
    (r : (P : Grp (Over S)) ⟶ (P : Grp (Over S)))
    (r' : (Q : Grp (Over S)) ⟶ (Q : Grp (Over S)))
    (hr : ∀ (B : Type) [CommRing B] [Algebra ℝ B]
        (x : specOver ℝ B ⟶ (P : Grp (Over S)).X) (i k : Fin n),
        (generalLinearPointHom G.X.left n B ρ (x ≫ (r ≫ P.arrow).hom.hom)) i k =
          if m i = m k then (generalLinearPointHom G.X.left n B ρ (x ≫ P.arrow.hom.hom)) i k else 0)
    (hr' : ∀ (B : Type) [CommRing B] [Algebra ℝ B]
        (x : specOver ℝ B ⟶ (Q : Grp (Over S)).X) (i k : Fin n),
        (generalLinearPointHom G.X.left n B ρ (x ≫ (r' ≫ Q.arrow).hom.hom)) i k =
          if (-m) i = (-m) k then
            (generalLinearPointHom G.X.left n B ρ (x ≫ Q.arrow.hom.hom)) i k else 0) :
    let L := algebraicRealPointCentralizer G
      (lieGroupExp (I := Chart G) (imaginaryParameterElement a ν : Tangent G))
    ∀ (s : (L : Grp (Over S)) ⟶ (P : Grp (Over S)))
      (p : (P : Grp (Over S)) ⟶ (L : Grp (Over S))),
      s ≫ P.arrow = L.arrow → p ≫ s = r → s ≫ p = 𝟙 (L : Grp (Over S)) →
      let K := (P : Grp (Over S))
      let U := equalizerSubobject r' (0 : (Q : Grp (Over S)) ⟶ (Q : Grp (Over S)))
      let N := (U : Grp (Over S))
      let f : N.X ⊗ K.X ⟶ G.X :=
        (fst N.X K.X ≫ (U.arrow ≫ Q.arrow).hom.hom) * (snd N.X K.X ≫ P.arrow.hom.hom)
      IsDominant (((Over.pullback (Spec.map
        (CommRingCat.ofHom (algebraMap ℝ k)))).map f).left) := by
  intro L s p hsi hps hsp K U N f
  let V := equalizerSubobject r (0 : K ⟶ K)
  let W := (V : Grp (Over S))
  let M := (L : Grp (Over S))
  let H : Tangent G := imaginaryParameterElement a ν
  have hH : H ∈ (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
      (oppositeRealMap j)).toLinearMap.range := by
    rw [ha]
    exact (imaginaryParameterElement a ν).property
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsClosedImmersion Q.arrow.hom.hom.left := hQ
  let : IsClosedImmersion L.arrow.hom.hom.left :=
    isClosedSubgroupScheme_algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) H)
  let : IsClosedImmersion V.arrow.hom.hom.left :=
    (cocharacterFiltrationScheme_specializationKernel ρ m P hP hPpts r hr).1
  let : IsClosedImmersion U.arrow.hom.hom.left :=
    (cocharacterFiltrationScheme_specializationKernel ρ (-m) Q hQ hQpts r' hr').1
  let : IsAffine K.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : IsAffine M.X.left := isAffine_of_isAffineHom L.arrow.hom.hom.left
  let : IsAffine W.X.left := isAffine_of_isAffineHom V.arrow.hom.hom.left
  let : IsAffine (Q : Grp (Over S)).X.left := isAffine_of_isAffineHom Q.arrow.hom.hom.left
  let : IsAffine N.X.left := isAffine_of_isAffineHom U.arrow.hom.hom.left
  let : LocallyOfFiniteType G.X.hom := inferInstance
  let : Smooth M.X.hom := algebraicRealPointCentralizer_exp_smooth_of_splitTorus j hA H hH
  let : Smooth K.X.hom :=
    cocharacterFiltration_smooth_of_exponentialCentralizerSplitting j hA H hH ρ m P hP hPpts r hr s p hps hsp
  let : Smooth W.X.hom := specializationKernel_smooth ρ m P hP hPpts r hr
  let : Smooth N.X.hom := specializationKernel_smooth ρ (-m) Q hQ hQpts r' hr'
  have hV := specializationKernel_realDifferential_range_eq_iSup_positiveRootSpace
    a ν ρ m w hm hmat P hP hPpts r hr V rfl
  have hL := subgroupSchemePoints_algebraicCentralizer_imaginaryParameter j hA a ha ν
  have hp := imaginaryParameterFiltration_realDifferential_range_eq_nonnegRoots
    a ν L rfl hL P.arrow p s hsp hsi V (by rw [hps]) hV
  have hm' (i k : Fin n) : (-m) i < (-m) k ↔ (-w) i < (-w) k := by
    simpa only [Pi.neg_apply, neg_lt_neg_iff] using hm k i
  have hmat' (t : ℝ) : (generalLinearRealPointHom G.X.left n ρ
      (show pt ⟶ G.X from lieGroupExp (I := Chart G) (t • (imaginaryParameterElement a (-ν) : Tangent G))) :
        Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ Real.exp (t * (-w) i)) := by
    have hcoe : ((-imaginaryParameterElement a ν : a) : Tangent G) =
        -(imaginaryParameterElement a ν : Tangent G) := rfl
    rw [imaginaryParameterElement_neg_for_opposite, hcoe]
    simpa only [Pi.neg_apply, smul_neg, neg_smul, mul_neg, neg_mul] using hmat (-t)
  have hn := specializationKernel_realDifferential_range_eq_iSup_positiveRootSpace
    a (-ν) ρ (-m) (-w) hm' hmat' Q hQ hQpts r' hr' U rfl
  change IsDominant (((Over.pullback (Spec.map
    (CommRingCat.ofHom (algebraMap ℝ k)))).map
      ((fst N.X K.X ≫ (U.arrow ≫ Q.arrow).hom.hom) * (snd N.X K.X ≫ P.arrow.hom.hom))).left)
  apply isDominant_scalarExtension_subgroupMultiplication_of_differential_sup_eq_top k
  rw [hn, hp]
  simpa only [LinearMap.neg_apply, Complex.neg_im] using
    sup_negative_nonnegative_rootSpaces_eq_top a (fun α ↦ (ν (IsKilling.coroot α.1)).im)


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- After extension to an algebraically closed field, the second subgroup
in a dominant universally injective product is irreducible.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem irreducibleSpace_scalarExtension_of_dominant_universallyInjective_subgroupProduct
    (k : Type) [Field k] [Algebra ℝ k] [IsAlgClosed k]
    {U P G : Grp (Over S)} (i : U ⟶ G) (j : P ⟶ G)
    [IsAffine U.X.left] [IsAffine P.X.left]
    [LocallyOfFiniteType U.X.hom] [LocallyOfFiniteType P.X.hom] :
    let b := Spec.map (CommRingCat.ofHom (algebraMap ℝ k))
    let F := Over.pullback b
    let f : U.X ⊗ P.X ⟶ G.X :=
      (fst U.X P.X ≫ i.hom.hom) * (snd U.X P.X ≫ j.hom.hom)
    IrreducibleSpace (F.obj G.X).left → IsDominant (F.map f).left →
      UniversallyInjective f.left → IrreducibleSpace (F.obj P.X).left := by
  intro b F f hG hdom hinj
  let U' := F.mapGrp.obj U
  let P' := F.mapGrp.obj P
  let G' := F.mapGrp.obj G
  let i' := F.mapGrp.map i
  let j' := F.mapGrp.map j
  let D := U.X ⊗ P.X
  let D' := U'.X ⊗ P'.X
  let E : D' ≅ F.obj D := Functor.Monoidal.μIso F U.X P.X
  let g : D' ⟶ G'.X :=
    (fst U'.X P'.X ≫ i'.hom.hom) * (snd U'.X P'.X ≫ j'.hom.hom)
  let : GrpObj (F.obj G.X) := G'.grp
  have he : E.hom ≫ F.map f = g := by
    change Functor.LaxMonoidal.μ F U.X P.X ≫ F.map
      ((fst U.X P.X ≫ i.hom.hom) * (snd U.X P.X ≫ j.hom.hom)) = _
    rw [Functor.map_mul, MonObj.comp_mul]
    simp only [Functor.map_comp, ← Category.assoc, Functor.Monoidal.μ_fst,
      Functor.Monoidal.μ_snd]
    rfl
  let : IsIso E.hom.left := Functor.map_isIso (Over.forget (Spec (.of k))) E.hom
  have he' : E.hom.left ≫ (F.map f).left = g.left :=
    congrArg (fun q : D' ⟶ G'.X ↦ q.left) he
  let : IsDominant (F.map f).left := hdom
  have hg : IsDominant g.left := he' ▸ inferInstanceAs (IsDominant (E.hom.left ≫ (F.map f).left))
  have hs : (F.map f).left ≫ pullback.snd G.X.hom b = pullback.snd D.hom b := by
    simp only [F, Over.pullback_map_left, pullback.lift_snd]
    rfl
  have hf : (F.map f).left ≫ pullback.fst G.X.hom b = pullback.fst D.hom b ≫ f.left := by
    simp only [F, Over.pullback_map_left, pullback.lift_fst]
    rfl
  have hp := IsPullback.of_right (h₁₁ := (F.map f).left) (h₂₁ := f.left) (by
    rw [hs, Over.w f]
    exact (IsPullback.of_hasPullback D.hom b).flip) hf
    (IsPullback.of_hasPullback G.X.hom b).flip
  let : UniversallyInjective (F.map f).left :=
    MorphismProperty.of_isPullback (P := @UniversallyInjective) hp.flip hinj
  have hgi : Function.Injective g.left := by
    rw [← he']
    exact (F.map f).left.injective.comp E.hom.left.homeomorph.injective
  let : IsAffineHom U.X.hom := isAffineHom_of_isAffine _
  let : IsAffineHom P.X.hom := isAffineHom_of_isAffine _
  let : IsAffine U'.X.left := inferInstanceAs (IsAffine (pullback U.X.hom b))
  let : IsAffine P'.X.left := inferInstanceAs (IsAffine (pullback P.X.hom b))
  let : IsAffineHom U'.X.hom := isAffineHom_of_isAffine _
  let : IsAffineHom P'.X.hom := isAffineHom_of_isAffine _
  let : IsAffine D'.left := by change IsAffine (U'.X ⊗ P'.X).left; rw [Over.tensorObj_left]; infer_instance
  let : LocallyOfFiniteType U'.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd U.X.hom b))
  let : LocallyOfFiniteType P'.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd P.X.hom b))
  let : LocallyOfFiniteType D'.hom := by
    change LocallyOfFiniteType (pullback.fst U'.X.hom P'.X.hom ≫ U'.X.hom)
    infer_instance
  let : IsNoetherian D'.left := { __ := LocallyOfFiniteType.isLocallyNoetherian D'.hom }
  let : IrreducibleSpace G'.X.left := hG
  let : IrreducibleSpace D'.left :=
    irreducibleSpace_of_dominant_injective_subgroup_multiplication i' j' hg hgi
  let q : D' ⟶ P'.X := snd U'.X P'.X
  let s : P'.X ⟶ D' := lift (1 : P'.X ⟶ U'.X) (𝟙 P'.X)
  have hq : Function.Surjective q.left := by
    intro z
    refine ⟨s.left z, ?_⟩
    have hsq : s ≫ q = 𝟙 P'.X := lift_snd _ _
    have hsq' : s.left ≫ q.left = 𝟙 P'.X.left := congrArg (fun p : P'.X ⟶ P'.X ↦ p.left) hsq
    rw [← Scheme.Hom.comp_apply, hsq']
    rfl
  exact hq.irreducibleSpace q.left.continuous

set_option backward.isDefEq.respectTransparency false in
/-- It suffices to test geometric connectedness over algebraically closed
field extensions of the base field.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem geometricallyConnected_of_connected_algClosed_scalarExtension
    {X : Scheme} {k : Type} [Field k] (f : X ⟶ Spec (.of k))
    (h : ∀ (B : Type) [Field B] [Algebra k B] [IsAlgClosed B],
      ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k B))))) :
    GeometricallyConnected f := by
  rw [GeometricallyConnected.eq_geometrically,
    geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro B _ _
  let b := Spec.map (CommRingCat.ofHom (algebraMap k B))
  let e := Spec.map (CommRingCat.ofHom (algebraMap B (AlgebraicClosure B)))
  have hb : e ≫ b = Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure B))) := by
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact (IsScalarTower.algebraMap_eq k B (AlgebraicClosure B)).symm
  let E := pullbackLeftPullbackSndIso f b e
  have h' : ConnectedSpace ↥(pullback f (e ≫ b)) := hb ▸ h (AlgebraicClosure B)
  let : ConnectedSpace ↥(pullback (pullback.snd f b) e) :=
    E.hom.homeomorph.connectedSpace_iff.mpr h'
  let p := pullback.fst (pullback.snd f b) e
  let : Surjective e := inferInstanceAs (Surjective
    (Spec.map (CommRingCat.ofHom (algebraMap B (AlgebraicClosure B)))))
  let : Surjective p := MorphismProperty.pullback_fst (P := @Surjective) _ _ inferInstance
  exact p.surjective.connectedSpace p.continuous

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- The algebraic Levi centralizing the imaginary-parameter exponential
of the original split Cartan is geometrically connected.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem algebraicCentralizer_imaginaryParameter_geometricallyConnected
    {A G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom] [IsAffine A.X.left] [Smooth A.X.hom]
    (j : A ⟶ G) [IsClosedImmersion j.hom.hom.left] (hA : Langlands.Tori.IsSplitTorus ℝ A)
    [IsKilling ℝ (Tangent G)] (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)]
    (ha : (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
      (oppositeRealMap j)).toLinearMap.range = a.toSubmodule)
    (ν : a →ₗ[ℝ] ℂ) :
    GeometricallyConnected (algebraicRealPointCentralizer G
      (lieGroupExp (I := Chart G) (imaginaryParameterElement a ν : Tangent G)) :
      Grp (Over S)).X.hom := by
  let H : Tangent G := imaginaryParameterElement a ν
  have hH : H ∈ (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
      (oppositeRealMap j)).toLinearMap.range := by
    rw [ha]
    exact (imaginaryParameterElement a ν).property
  obtain ⟨n, ρ, w, m, c, hρ, hm, hmat, hc, hcentral⟩ :=
    exists_ordered_diagonal_cocharacter_algebraicCentralizer_exp j hA H hH
  let : IsClosedImmersion ρ.hom.hom.left := hρ
  obtain ⟨P, hP, hPpts⟩ := exists_closedSubgroup_cocharacterFiltration ρ m
  obtain ⟨Q, hQ, hQpts⟩ := exists_closedSubgroup_cocharacterFiltration ρ (-m)
  obtain ⟨r, _, hr⟩ := exists_cocharacterFiltrationSchemeRetraction ρ m P hP hPpts (c ≫ j) hc
  let : GrpObj (multiplicativeGroup RR) := multiplicativeGroup.instGrpObj RR
  let : IsCommMonObj (multiplicativeGroup RR) :=
    (Langlands.Tori.isSplitTorus_splitTorus ℝ (FGModuleCat.of ℤ ℤ)).isCommMonObj
  let ci : 𝔾ₘ RR ⟶ 𝔾ₘ RR := Grp.ofHom ι[(multiplicativeGroup RR)]
  let c' := ci ≫ c ≫ j
  have hcinv (u : ℝˣ) : Langlands.Tori.cocharacterRealMap c' u =
      Langlands.Tori.cocharacterRealMap (c ≫ j) u⁻¹ := by
    rw [map_inv]
    simp only [cocharacterRealMap_apply, c', Grp.comp_hom_hom]
    change gmRealPoint u ≫ ι[(multiplicativeGroup RR)] ≫ (c ≫ j).hom.hom =
      (gmRealPoint u ≫ (c ≫ j).hom.hom)⁻¹
    have hi : gmRealPoint u ≫ ι[(multiplicativeGroup RR)] = (gmRealPoint u)⁻¹ :=
      (CategoryTheory.Hom.inv_def (gmRealPoint u)).symm
    calc
      _ = (gmRealPoint u ≫ ι[(multiplicativeGroup RR)]) ≫ (c ≫ j).hom.hom :=
        (Category.assoc _ _ _).symm
      _ = _ := (congrArg (fun v : pt ⟶ multiplicativeGroup RR ↦ v ≫ (c ≫ j).hom.hom) hi).trans
        (GrpObj.inv_comp (gmRealPoint u) (c ≫ j).hom.hom)
  have hc' (u : ℝˣ) : (generalLinearRealPointHom G.X.left n ρ
      (Langlands.Tori.cocharacterRealMap c' u) : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal (fun i ↦ ((u ^ (-m) i : ℝˣ) : ℝ)) := by
    rw [hcinv, hc]
    simp only [Pi.neg_apply, inv_zpow, zpow_neg]
  obtain ⟨r', _, hr'⟩ := exists_cocharacterFiltrationSchemeRetraction ρ (-m) Q hQ hQpts c' hc'
  let z : ℝˣ := Units.mk0 2 (by norm_num)
  have hz : 1 < (z : ℝ) := by norm_num [z]
  let L := algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) H)
  let M := (L : Grp (Over S))
  let K := (P : Grp (Over S))
  let U := equalizerSubobject r' (0 : (Q : Grp (Over S)) ⟶ (Q : Grp (Over S)))
  let N := (U : Grp (Over S))
  have hs := exists_cocharacterFiltrationCentralizerSplitting ρ m P hP hPpts
    (c ≫ j) z hz (hc z) r hr
  dsimp only at hs
  rw [hcentral z hz] at hs
  obtain ⟨s, p, hsi, hps, hsp, _⟩ := hs
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsClosedImmersion Q.arrow.hom.hom.left := hQ
  let : IsClosedImmersion U.arrow.hom.hom.left :=
    (cocharacterFiltrationScheme_specializationKernel ρ (-m) Q hQ hQpts r' hr').1
  let : IsAffine (Q : Grp (Over S)).X.left := isAffine_of_isAffineHom Q.arrow.hom.hom.left
  let : IsAffine K.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : IsAffine N.X.left := isAffine_of_isAffineHom U.arrow.hom.hom.left
  let : LocallyOfFiniteType K.X.hom := by rw [← P.arrow.hom.hom.w]; infer_instance
  let : LocallyOfFiniteType N.X.hom := by
    rw [← (U.arrow ≫ Q.arrow).hom.hom.w, Grp.comp_hom_hom, Over.comp_left]
    infer_instance
  have hI := universallyInjective_oppositeSpecializationKernel_mul_filtration
    ρ m P Q hPpts hQ hQpts r' hr'
  change GeometricallyConnected M.X.hom
  apply geometricallyConnected_of_connected_algClosed_scalarExtension
  intro k _ _ _
  let b := Spec.map (CommRingCat.ofHom (algebraMap ℝ k))
  let F := Over.pullback b
  have hd := isDominant_scalarExtension_oppositeSpecializationProduct k
    j hA a ha ν ρ m w hm hmat P Q hP hQ hPpts hQpts r r' hr hr' s p hsi hps hsp
  let : IrreducibleSpace (F.obj K.X).left :=
    irreducibleSpace_scalarExtension_of_dominant_universallyInjective_subgroupProduct k
      (U.arrow ≫ Q.arrow) P.arrow (irreducibleSpace_scalarExtension_of_geometricallyConnected k G) hd hI
  let q : (F.obj K.X).left ⟶ (F.obj M.X).left := (F.map p.hom.hom).left
  have hq : (F.map s.hom.hom).left ≫ q = 𝟙 (F.obj M.X).left := by
    have hsp' : s.hom.hom ≫ p.hom.hom = 𝟙 M.X :=
      congrArg (fun u : M ⟶ M ↦ u.hom.hom) hsp
    change (F.map s.hom.hom ≫ F.map p.hom.hom).left = _
    rw [← Functor.map_comp, hsp']
    exact congrArg (fun u : F.obj M.X ⟶ F.obj M.X ↦ u.left) (F.map_id M.X)
  let : Surjective ((F.map s.hom.hom).left ≫ q) := by
    rw [hq]
    infer_instance
  let : Surjective q := Surjective.of_comp (F.map s.hom.hom).left q
  change ConnectedSpace (F.obj M.X).left
  exact q.surjective.connectedSpace q.continuous

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- For a regular element of the Lie algebra of an embedded split Cartan,
the algebraic centralizer of its exponential is the original split torus.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem algebraicRealPointCentralizer_exp_eq_splitTorus_of_regular
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    [IsKilling ℝ (Tangent G)] (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over S))) :
    let T := (P : Grp (Over S))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP
    let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T.X.hom := hT.smooth
    ∀ (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (Tangent G)],
      (LieGroups.homLieDifferential (I := Chart T) (J := Chart G)
        (oppositeRealMap P.arrow)).toLinearMap.range = a.toSubmodule →
      ∀ H : a, (∀ X : Tangent G, ⁅(H : Tangent G), X⁆ = 0 ↔ X ∈ a) →
        algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) (H : Tangent G)) = P := by
  dsimp only
  let T := (P : Grp (Over S))
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth T.X.hom := hT.smooth
  intro a _ _ ha H hreg
  let ν : a →ₗ[ℝ] ℂ :=
    (Complex.I • Complex.ofRealCLM.toLinearMap).comp (IsKilling.cartanEquivDual a H)
  have him : Complex.imLm.comp ν = IsKilling.cartanEquivDual a H := by
    ext x
    change (Complex.I * ((IsKilling.cartanEquivDual a H x : ℝ) : ℂ)).im = _
    rw [mul_comm, Complex.mul_I_im, Complex.ofReal_re]
  have hν : imaginaryParameterElement a ν = H := by
    rw [imaginaryParameterElement, him, LinearEquiv.symm_apply_apply]
  let L := algebraicRealPointCentralizer G
    (lieGroupExp (I := Chart G) (imaginaryParameterElement a ν : Tangent G))
  have hL : IsClosedSubgroupScheme G L := isClosedSubgroupScheme_algebraicRealPointCentralizer G _
  let : IsClosedImmersion L.arrow.hom.hom.left := hL
  let : IsAffine (L : Grp (Over S)).X.left := isAffine_of_isAffineHom L.arrow.hom.hom.left
  let : Smooth (L : Grp (Over S)).X.hom :=
    algebraicCentralizer_imaginaryParameter_smooth P.arrow hT a ha ν
  let : GeometricallyConnected (L : Grp (Over S)).X.hom :=
    algebraicCentralizer_imaginaryParameter_geometricallyConnected P.arrow hT a ha ν
  have hcent : imaginaryParameterCentralizer a ν = a := by
    ext X
    change ⁅(imaginaryParameterElement a ν : Tangent G), X⁆ = 0 ↔ X ∈ a
    rw [hν]
    exact hreg X
  have hpts := subgroupSchemePoints_algebraicCentralizer_imaginaryParameter P.arrow hT a ha ν
  have hLie := algebraicCentralizer_realDifferential_range_eq_imaginaryParameterCentralizer
    a ν L rfl hpts
  rw [hcent] at hLie
  have hle : L ≤ P :=
    subgroupScheme_le_of_realDifferential_range_le L P hP (hLie.trans ha.symm).le
  have hge : P ≤ L := by
    have hH : (imaginaryParameterElement a ν : Tangent G) ∈
        (LieGroups.homLieDifferential (I := Chart T) (J := Chart G)
          (oppositeRealMap P.arrow)).toLinearMap.range := by
      rw [ha]
      exact (imaginaryParameterElement a ν).property
    have hc := mem_algebraicCentralizer_exp_splitTorus P.arrow hT _ hH
    rw [algebraicRealPointCentralizer, mem_subgroupSchemePoints_equalizer_iff] at hc
    apply Subobject.le_of_factors
    apply equalizerSubobject_factors
    apply Grp.hom_ext
    exact hc
  have heq := le_antisymm hle hge
  simpa only [L, hν] using heq

end Langlands.RealCoveringGroups
