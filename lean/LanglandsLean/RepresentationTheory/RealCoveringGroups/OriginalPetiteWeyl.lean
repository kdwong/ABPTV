import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexNormalizerWeylGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerWeylReflectionComparison

/-! # The Weyl group of the original split Cartan in semisimple type -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

local notation "RR" => CommRingCat.of ℝ
local notation "SR" => specOver ℝ ℝ
local notation "SC" => specOver ℝ ℂ
local notation "L" => specOver ℝ (Polynomial ℝ)
local notation "b" => specOverHom ℝ (Algebra.ofId ℝ ℂ)

local instance petiteWeylOver (X : Grp (Over (Spec RR))) : X.X.left.Over (Spec RR) :=
  ⟨X.X.hom⟩
local instance petiteWeylGrp (X : Grp (Over (Spec RR))) :
    GrpObj (X.X.left.asOver (Spec RR)) := X.grp
local instance petiteWeylSmooth (X : Grp (Over (Spec RR))) [h : Smooth X.X.hom] :
    Smooth (X.X.left ↘ Spec RR) := h
local instance petiteWeylTopology (X : Grp (Over (Spec RR))) :
    TopologicalSpace (SR ⟶ X.X) := realPointsTopology X.X.left
local instance petiteWeylCharts (X : Grp (Over (Spec RR)))
    [IsAffine X.X.left] [Smooth X.X.hom] :
    ChartedSpace (Fin (realPointsDimension X.X.left) → ℝ) (SR ⟶ X.X) :=
  realPointsChartedSpace X.X.left
local notation "Chart" X:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X X))) → ℝ)
local notation "Tangent" X:arg => GroupLieAlgebra (Chart X) (SR ⟶ Grp.X X)
local instance petiteWeylLie (X : Grp (Over (Spec RR)))
    [IsAffine X.X.left] [Smooth X.X.hom] :
    LieGroup (Chart X) ∞ (SR ⟶ X.X) := realPoints_lieGroup X.X.left
local instance petiteWeylMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance petiteWeylT2 (X : Grp (Over (Spec RR))) [IsAffine X.X.left] :
    T2Space (SR ⟶ X.X) := realPoints_t2Space X.X.left
local instance petiteWeylFiniteDimensional (X : Grp (Over (Spec RR)))
    [IsAffine X.X.left] [Smooth X.X.hom] : FiniteDimensional ℝ (Tangent X) := by
  change FiniteDimensional ℝ (Fin (realPointsDimension X.X.left) → ℝ)
  infer_instance
local instance petiteWeylAlgebraicGroup (X : Grp (Over (Spec RR)))
    [IsAffine X.X.left] [Smooth X.X.hom] : IsAlgebraicGroup X.X.left (Spec RR) := inferInstance
local instance petiteWeylComplexAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

open RootPairing

variable (G : Grp (Over (Spec RR))) (P : Subobject G)
  [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
  [IsAffine (Subobject.underlying.obj P).X.left] [Smooth (Subobject.underlying.obj P).X.hom]

local notation "T" => (P : Grp (Over (Spec RR)))
local notation "j" => P.arrow.hom.hom
local notation "TR" => subgroupSchemePoints G P SR
local notation "TC" => subgroupSchemePoints G P SC
local notation "NR" => Subgroup.normalizer (TR : Set (SR ⟶ G.X))
local notation "NN" => ((⊤ : Subgroup (SC ⟶ G.X)) ⊓ Subgroup.normalizer (TC : Set (SC ⟶ G.X)))

set_option maxHeartbeats 5200000 in
set_option synthInstance.maxHeartbeats 250000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual compact normalizer quotient identifies with the Weyl group
of the semisimple split Cartan. Every given normalized reflection
representative maps to its corresponding root reflection.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem exists_compactNormalizerQuotient_equiv_rootWeylGroup
    [IsKilling ℝ (Tangent G)] [HasCentralRadical ℝ (Tangent G)]
    (hP : IsGeometricMaximalTorus ℝ ℂ G P) (hT : IsSplitTorus ℝ T)
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (Tangent G)]
    (eA : Tangent T ≃ₗ[ℝ] a)
    (heA : let r : (SR ⟶ (T).X) →* (SR ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op SR)).hom
      ∀ v : Tangent T, (eA v : Tangent G) =
        LieGroups.homLieDifferential (I := Chart T) (J := Chart G) r v)
    (e : a.root → Tangent G) (he₀ : ∀ i, e i ≠ 0)
    (he : ∀ i, e i ∈ weightSpace (Tangent G) (i.1 : a → ℝ))
    (χ : a.root → CharacterGroup RR T)
    (hχ : let : (j).left.IsOver (Spec RR) := ⟨Over.w j⟩
      ∀ i, χ i ≠ (0 : T ⟶ 𝔾ₘ RR) ∧ IsAlgebraicAdjointWeight G.X.left
        (T).X.left (j).left (χ i) (e i))
    (hχall : let : (j).left.IsOver (Spec RR) := ⟨Over.w j⟩
      ∀ ξ : CharacterGroup RR T, ξ ≠ (0 : T ⟶ 𝔾ₘ RR) →
        (∃ X : Tangent G, X ≠ 0 ∧ IsAlgebraicAdjointWeight G.X.left (T).X.left (j).left ξ X) →
          ∃ i, χ i = ξ)
    (hdχ : ∀ (i : a.root) (v : Tangent T), characterTangentFunctional T (χ i) v = i.1 (eA v))
    (K : Subgroup (SR ⟶ G.X)) (g : a.root → (SR ⟶ G.X)) (hgK : ∀ i, g i ∈ K)
    (hg : ∀ i (x : a), LieGroups.lieAdjoint (I := Chart G) (g i) x =
      (x : Tangent G) - i.1 x • (IsKilling.coroot i.1 : Tangent G))
    (hg' : let D := derivedSeries ℝ (Tangent G) 1
      let c := a.comap D.incl
      let : c.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries a
      let : IsTriangularizable ℝ c D := Langlands.RootData.isTriangularizable_comap_ideal a D
      let : IsKilling ℝ D := isKilling_derivedSeries
      ∀ (i : a.root) (k : c.root), (∀ x : c, k.1 x = i.1 ⟨x.1.1, x.2⟩) →
        ∀ x : a, LieGroups.lieAdjoint (I := Chart G) (g i) x =
          (x : Tangent G) - i.1 x • ((IsKilling.coroot k.1 : c) : D)) :
    ∃ q : a.root → ↥(K ⊓ NR), (∀ i, (q i : SR ⟶ G.X) = g i) ∧
      ∃ w : (↥(K ⊓ NR) ⧸ (TR).subgroupOf (K ⊓ NR)) ≃* (IsKilling.rootSystem a).weylGroup,
        ∀ i, w (QuotientGroup.mk (q i)) = weylGroup.ofIdx (IsKilling.rootSystem a) i := by
  classical
  let : IsClosedImmersion (j).left := hP.1
  let : Smooth ((T).X.left ↘ Spec RR) := hT.smooth
  let : Smooth (G.X.left ↘ Spec RR) := ‹Smooth G.X.hom›
  let Q := IsKilling.rootSystem a
  let : ((TR).subgroupOf (K ⊓ NR)).Normal := normal_subgroupOf_inf_normalizer TR K
  let : ((TC).subgroupOf NN).Normal := normal_subgroupOf_inf_normalizer TC ⊤
  let D := (TR).subgroupOf (K ⊓ NR)
  let : D.Normal := inferInstanceAs (((TR).subgroupOf (K ⊓ NR)).Normal)
  let W := ↥(K ⊓ NR) ⧸ D
  let t : W →* _ := realNormalizerQuotientToComplex G P hP.1 hT K
  let act : W →* (Module.Dual ℝ (Tangent T) ≃ₗ[ℝ] Module.Dual ℝ (Tangent T)) :=
    (complexNormalizerQuotientLinearAction G P hP.1 hT).comp t
  let E := eA.dualMap
  let J : (Module.Dual ℝ (Tangent T) ≃ₗ[ℝ] Module.Dual ℝ (Tangent T)) →*
      (Module.Dual ℝ a ≃ₗ[ℝ] Module.Dual ℝ a) :=
    { toFun := fun f ↦ E.trans (f.trans E.symm)
      map_one' := by ext x v; exact DFunLike.congr_fun (E.symm_apply_apply x) v
      map_mul' := fun f h ↦ by
        apply LinearEquiv.ext
        intro x
        change E.symm (f (h (E x))) = E.symm (f (E (E.symm (h (E x)))))
        rw [E.apply_symm_apply] }
  have hJ : Function.Injective J := by
    intro f h hf
    apply LinearEquiv.ext
    intro v
    obtain ⟨x, rfl⟩ := E.surjective v
    apply E.symm.injective
    exact DFunLike.congr_fun hf x
  let ρ := J.comp act
  have hgN (i : a.root) : g i ∈ NR := by
    obtain ⟨s, hs, _⟩ := exists_torus_conjugationIso_of_ambient_reflection hT P.arrow a eA heA
      (g i) (i.1 : a →ₗ[ℝ] ℝ) (IsKilling.coroot i.1)
      (IsKilling.root_apply_coroot (a.isNonZero_coe_root i)) (hg i)
    exact mem_realNormalizer_of_torus_conjugationIso G P (g i) s hs
  let q (i : a.root) : ↥(K ⊓ NR) := ⟨g i, hgK i, hgN i⟩
  have hq (i : a.root) : ρ (QuotientGroup.mk (q i)) = Q.reflection i := by
    apply LinearEquiv.ext
    intro x
    apply E.injective
    apply LinearMap.ext
    intro v
    let n : ↥NN := ⟨b ≫ g i, Subgroup.mem_top _,
      complexPoint_mem_normalizer_of_mem_realNormalizer G P hP.1 hT (g i) (hgN i)⟩
    have hcancel : E (ρ (QuotientGroup.mk (q i)) x) = act (QuotientGroup.mk (q i)) (E x) :=
      E.apply_symm_apply _
    rw [DFunLike.congr_fun hcancel v]
    change complexNormalizerQuotientLinearAction G P hP.1 hT (QuotientGroup.mk n) (E x) v = _
    rw [complexNormalizerQuotientLinearAction_real_reflection_apply G P hP.1 hT
      a eA heA (g i) n rfl (i.1 : a →ₗ[ℝ] ℝ) (IsKilling.coroot i.1)
      (IsKilling.root_apply_coroot (a.isNonZero_coe_root i)) (hg i), RootPairing.reflection_apply]
    change x (eA v) - x (eA (eA.symm (IsKilling.coroot i.1))) * i.1 (eA v) =
      (x - x (IsKilling.coroot i.1) • (i.1 : a →ₗ[ℝ] ℝ)) (eA v)
    rw [eA.apply_symm_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rfl
  obtain ⟨S, q₀, hq₀, hgen, _⟩ := exists_generators_compactNormalizerQuotient_of_derived_coroot_reflections
    G P hP hT a eA heA e he₀ he χ hχ hχall hdχ K g hgK hg'
  have hgen' : Subgroup.closure (Set.range fun i ↦ (QuotientGroup.mk (q i) : W)) = ⊤ := by
    apply top_unique
    rw [← hgen]
    apply Subgroup.closure_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨i, congrArg QuotientGroup.mk (Subtype.ext (hq₀ i).symm)⟩
  have hLin : Function.Injective act := by
    apply (MonoidHom.ker_eq_bot_iff act).mp
    apply le_antisymm _ bot_le
    intro w hw
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
    have hL := MonoidHom.mem_ker.mp hw
    let nC : ↥NN := ⟨b ≫ n.val, Subgroup.mem_top _,
      complexPoint_mem_normalizer_of_mem_realNormalizer G P hP.1 hT n.val n.property.2⟩
    change complexNormalizerQuotientLinearAction G P hP.1 hT (QuotientGroup.mk nC) = 1 at hL
    let s := complexNormalizerTorusAction G P hP.1 hT nC
    have hfix (ξ : CharacterGroup RR T) : characterTangentFunctional T (s.inv ≫ ξ) =
        characterTangentFunctional T ξ := by
      rw [← complexNormalizerQuotientLinearAction_character G P hP.1 hT nC ξ, hL]
      rfl
    have hnonzero (i : a.root) : ∃ x : a, (i.1 : a →ₗ[ℝ] ℝ) x ≠ 0 := by
      by_contra! hz
      exact a.isNonZero_coe_root i (funext hz)
    obtain ⟨H, hreg⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
      (fun i : a.root ↦ (i.1 : a →ₗ[ℝ] ℝ)) hnonzero
    let pos := Finset.univ.toList.filter fun i : a.root ↦ decide (0 < i.1 H)
    let neg := Finset.univ.toList.filter fun i : a.root ↦ decide (i.1 H < 0)
    have hpos (i : a.root) : i ∈ pos ↔ 0 < i.1 H := by simp [pos]
    have hneg (i : a.root) : i ∈ neg ↔ i.1 H < 0 := by simp [neg]
    have hl : (neg ++ pos).Nodup :=
      (Finset.nodup_toList _).filter _ |>.append ((Finset.nodup_toList _).filter _) (by
        intro i hi hj
        exact (not_lt_of_gt ((hpos i).mp hj)) ((hneg i).mp hi))
    have hlmem (i : a.root) : i ∈ neg ++ pos := by
      rw [List.mem_append, hneg, hpos]
      exact lt_or_gt_of_ne (hreg i)
    let r : (SR ⟶ (T).X) →* (SR ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op SR)).hom
    have ha : (LieGroups.homLieDifferential (I := Chart T) (J := Chart G) r).toLinearMap.range =
        a.toSubmodule := by
      ext x
      constructor
      · rintro ⟨u, rfl⟩
        exact heA u ▸ (eA u).property
      · intro hx
        obtain ⟨u, hu⟩ := eA.surjective ⟨x, hx⟩
        exact ⟨u, (heA u).symm.trans (congrArg Subtype.val hu)⟩
    obtain ⟨m, f, hf⟩ := exists_closedImmersion_generalLinear (k := ℝ) G.X.left
    let f' : G ⟶ TauCeti.GeneralLinear.groupScheme ℝ m := f
    let : IsClosedImmersion f'.hom.hom.left := hf
    let : TopologicalSpace (points ℝ G.X.left ℝ) := realPointsTopology G.X.left
    let : ChartedSpace (Fin (realPointsDimension G.X.left) → ℝ) (points ℝ G.X.left ℝ) :=
      realPointsChartedSpace G.X.left
    let : LieGroup (Chart G) ∞ (points ℝ G.X.left ℝ) := realPoints_lieGroup G.X.left
    have hu (i : a.root) : ∃ u : L ⟶ G.X, ∀ t : ℝ,
        specOverHom ℝ (Polynomial.aeval t) ≫ u = lieGroupExp (I := Chart G) (t • e i) := by
      obtain ⟨u, hu, _⟩ := exists_algebraic_curve_of_lie_eq_smul G.X.left (I := Chart G)
        m f' (H : Tangent G) (e i) (i.1 H) (hreg i) ((mem_weightSpace _ _).mp (he i) H)
      exact ⟨u, hu⟩
    choose u hu using hu
    have hmem := mem_complexTorus_of_preserves_positive_algebraicRoots P hP hT a ha H e he₀ he
      u hu χ hχ hχall neg pos hl hlmem (fun i hi ↦ (hneg i).mp hi)
      (fun i hi ↦ (hpos i).mp hi) nC.val nC.property.2 s
      (complexNormalizerTorusAction_apply G P hP.1 hT nC) (by
        intro i k hik
        have hf := hfix (χ i)
        rw [hik] at hf
        have hk := congrArg (fun x : Module.Dual ℝ (Tangent T) ↦ x (eA.symm H)) hf
        rw [hdχ, hdχ, eA.apply_symm_apply] at hk
        rw [hpos, hpos, hk])
    have hn : n.val ∈ TR := (comap_complexPoints_subgroupSchemePoints G P hP.1).le hmem
    exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff n).mpr hn)
  obtain ⟨w, hw⟩ := exists_weylGroup_equiv_of_reflection_generators Q ρ (hJ.comp hLin)
    (fun i ↦ QuotientGroup.mk (q i)) hq hgen'
  exact ⟨q, fun _ ↦ rfl, w, hw⟩

end Langlands.RealCoveringGroups
