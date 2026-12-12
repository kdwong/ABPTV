import LanglandsLean.RepresentationTheory.RealCoveringGroups.AmbientRootNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanDecomposition
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.LinearAlgebra.Projection

/-! # Restriction of roots to the derived Cartan -/

noncomputable section

open LieAlgebra LieModule Langlands.RootData

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

namespace CartanRestriction

set_option backward.isDefEq.respectTransparency false

variable {F L : Type*} [Field F] [CharZero F] [LieRing L] [LieAlgebra F L]
  [FiniteDimensional F L] [HasCentralRadical F L]
  (a : LieSubalgebra F L) [a.IsCartanSubalgebra] [IsTriangularizable F a L]

local notation "D" => derivedSeries F L 1
local notation "b" => a.comap (derivedSeries F L 1).incl

local instance reductiveDerivedCartanIsCartan :
    (a.comap (derivedSeries F L 1).incl).IsCartanSubalgebra :=
  isCartanSubalgebra_comap_derivedSeries a

local instance reductiveDerivedCartanTriangularizable :
    IsTriangularizable F b D := isTriangularizable_comap_ideal a D

local instance reductiveDerivedCartanKilling : IsKilling F D := isKilling_derivedSeries

theorem root_restriction_equiv :
    ∃ q : a.root ≃ (a.comap (derivedSeries F L 1).incl).root,
      ∀ (i : a.root) (x : a.comap (derivedSeries F L 1).incl),
        (q i).1 x = i.1 ⟨x.1.1, x.2⟩ := by
  classical
  let Z := (center F L).toSubmodule
  have hDZ : IsCompl (D).toSubmodule Z :=
    (LieSubmodule.isCompl_toSubmodule.mpr (isCompl_center_derivedSeries (K := F) (L := L))).symm
  let p := (D).toSubmodule.projectionOnto Z hDZ
  have hpZ (z : L) (hz : z ∈ center F L) : p z = 0 :=
    (Submodule.projectionOnto_apply_eq_zero_iff hDZ).2 hz
  have hpD (d : ↥D) : p (d : L) = d := Submodule.projectionOnto_apply_left hDZ d
  have hsplit (h : a) := exists_mem_center_add_mem_cartan_comap a D
    (center_sup_derived_toSubmodule (K := F) (L := L)) h
  have hpa (h : a) : (p h : L) ∈ a := by
    obtain ⟨z, hz, d, hd, hh⟩ := hsplit h
    rw [hh, map_add, hpZ z hz, hpD d, zero_add]
    exact hd
  let π (h : a) : ↥b := ⟨p h, hpa h⟩
  have hπ (x : ↥b) : π ⟨x.1.1, x.2⟩ = x := Subtype.ext (hpD x.1)
  let q (i : a.root) := (exists_root_comap_derivedSeries a i).choose
  have hq (i : a.root) (x : ↥b) : (q i).1 x = i.1 ⟨x.1.1, x.2⟩ :=
    (exists_root_comap_derivedSeries a i).choose_spec x
  refine ⟨Equiv.ofBijective q ⟨?_, ?_⟩, hq⟩
  · intro i j hij
    apply Subtype.ext
    apply Weight.ext
    intro h
    obtain ⟨z, hz, d, hd, hh⟩ := hsplit h
    let za : a := ⟨z, center_le_of_isCartanSubalgebra a hz⟩
    let da : a := ⟨d, hd⟩
    have hzd : h = za + da := Subtype.ext hh
    have hdij : i.1 da = j.1 da :=
      (hq i ⟨d, hd⟩).symm.trans ((congrArg (fun k : (b).root ↦ k.1 ⟨d, hd⟩) hij).trans (hq j ⟨d, hd⟩))
    change (i.1 : a →ₗ[F] F) h = (j.1 : a →ₗ[F] F) h
    rw [hzd, map_add, map_add]
    simp only [Weight.toLinear_apply, root_apply_center_eq_zero a i za hz,
      root_apply_center_eq_zero a j za hz, zero_add, hdij]
  · intro j
    let : IsTriangularizable F b D := isTriangularizable_comap_ideal a D
    let ψ : a → F := fun h ↦ j.1 (π h)
    obtain ⟨x, hx, hbr⟩ := exists_forall_lie_eq_smul F b D j.1
    have hxL : (x : L) ≠ 0 := fun h ↦ hx (Subtype.ext h)
    have hxψ : (x : L) ∈ weightSpace L ψ := by
      apply (mem_weightSpace ψ (x : L)).2
      intro h
      obtain ⟨z, hz, d, hd, hh⟩ := hsplit h
      have hπh : π h = ⟨d, hd⟩ := by
        apply Subtype.ext
        change p (h : L) = d
        rw [hh, map_add, hpZ z hz, hpD d, zero_add]
      have hz' : ⁅z, (x : L)⁆ = 0 := by
        rw [← lie_skew, (mem_maxTrivSubmodule F L L z).mp hz (x : L), neg_zero]
      change ⁅(h : L), (x : L)⁆ = j.1 (π h) • (x : L)
      rw [hh, add_lie, hz', zero_add, hπh]
      exact congrArg Subtype.val (hbr ⟨d, hd⟩)
    have hψspace : genWeightSpace L ψ ≠ ⊥ := by
      intro heq
      have hx' := weightSpace_le_genWeightSpace (M := L) ψ hxψ
      exact hxL (by simpa only [heq, LieSubmodule.mem_bot] using hx')
    let w : Weight F a L := ⟨ψ, hψspace⟩
    have hw : w.IsNonZero := by
      intro hz
      apply (b).isNonZero_coe_root j
      funext y
      have hy := congrFun hz ⟨y.1.1, y.2⟩
      change j.1 (π ⟨y.1.1, y.2⟩) = 0 at hy
      change j.1 y = 0
      simpa only [hπ] using hy
    let i : a.root := ⟨w, by simpa only [LieSubalgebra.root, Finset.mem_filter,
      Finset.mem_univ, true_and] using hw⟩
    refine ⟨i, Subtype.ext (Weight.ext fun y ↦ ?_)⟩
    rw [hq i y]
    change j.1 (π ⟨y.1.1, y.2⟩) = j.1 y
    rw [hπ]

variable {V : Type*} [AddCommGroup V] [Module F V]

theorem root_span_equiv (e : V ≃ₗ[F] a)
    (S : Set (Module.Dual F V))
    (hS : S = Set.range fun i : a.root ↦ (i.1 : a →ₗ[F] F).comp e.toLinearMap) :
    ∃ E : Submodule.span F S ≃ₗ[F] Module.Dual F ↥b,
      ∀ (f : Submodule.span F S) (x : ↥b), E f x = (f : Module.Dual F V) (e.symm ⟨x.1.1, x.2⟩) := by
  classical
  let : IsTriangularizable F b D := isTriangularizable_comap_ideal a D
  let : IsKilling F D := isKilling_derivedSeries
  let U := Submodule.span F S
  let p : ↥b →ₗ[F] V :=
    { toFun x := e.symm ⟨x.1.1, x.2⟩
      map_add' x y := map_add e.symm ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩
      map_smul' c x := map_smul e.symm c ⟨x.1.1, x.2⟩ }
  let r := p.dualMap.comp U.subtype
  have hr (f : U) (x : ↥b) : r f x = (f : Module.Dual F V) (e.symm ⟨x.1.1, x.2⟩) := rfl
  have hcenter (f : U) (z : a) (hz : (z : L) ∈ center F L) :
      (f : Module.Dual F V) (e.symm z) = 0 := by
    have hle : U ≤ (Module.Dual.eval F V (e.symm z)).ker := by
      apply Submodule.span_le.mpr
      rw [hS]
      rintro _ ⟨i, rfl⟩
      change (i.1 : a →ₗ[F] F) (e (e.symm z)) = 0
      rw [e.apply_symm_apply]
      exact root_apply_center_eq_zero a i z hz
    exact hle f.property
  have hker (f : U) (hfzero : r f = 0) : f = 0 := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    obtain ⟨z, hz, d, hd, heq⟩ := exists_mem_center_add_mem_cartan_comap a D
      (center_sup_derived_toSubmodule (K := F) (L := L)) (e v)
    let za : a := ⟨z, center_le_of_isCartanSubalgebra a hz⟩
    let da : a := ⟨d, hd⟩
    have hv : v = e.symm (za + da) := by rw [← show e v = za + da from Subtype.ext heq, e.symm_apply_apply]
    have hd0 : (f : Module.Dual F V) (e.symm da) = 0 := by
      rw [← hr f ⟨d, hd⟩, hfzero]
      rfl
    change (f : Module.Dual F V) v = 0
    rw [hv, map_add, map_add, hcenter f za hz, hd0, add_zero]
  have hinj : Function.Injective r := by
    intro f g hfg
    refine sub_eq_zero.mp (hker (f - g) ?_)
    apply LinearMap.ext
    intro x
    have hx := DFunLike.congr_fun hfg x
    rw [hr f x, hr g x] at hx
    change (f : Module.Dual F V) (e.symm ⟨x.1.1, x.2⟩) -
      (g : Module.Dual F V) (e.symm ⟨x.1.1, x.2⟩) = 0
    exact sub_eq_zero.mpr hx
  have hsurj : Function.Surjective r := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← RootPairing.IsRootSystem.span_root_eq_top (P := IsKilling.rootSystem b)]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    obtain ⟨q, hq⟩ := root_restriction_equiv a
    let i := q.symm j
    let f : U := ⟨(i.1 : a →ₗ[F] F).comp e.toLinearMap, Submodule.subset_span (by rw [hS]; exact ⟨i, rfl⟩)⟩
    refine ⟨f, ?_⟩
    apply LinearMap.ext
    intro x
    rw [hr f x]
    change (i.1 : a →ₗ[F] F) (e (e.symm ⟨x.1.1, x.2⟩)) = j.1 x
    rw [e.apply_symm_apply]
    change i.1 ⟨x.1.1, x.2⟩ = j.1 x
    rw [← hq i x, q.apply_symm_apply j]
  exact ⟨LinearEquiv.ofBijective r ⟨hinj, hsurj⟩, hr⟩

theorem root_system_on_span (e : V ≃ₗ[F] a)
    (S : Set (Module.Dual F V))
    (hS : S = Set.range fun i : a.root ↦ (i.1 : a →ₗ[F] F).comp e.toLinearMap) :
    ∃ q : a.root ≃ (b).root,
      (∀ (i : a.root) (x : ↥b), (q i).1 x = i.1 ⟨x.1.1, x.2⟩) ∧
      ∃ Q : RootPairing a.root F ↥(Submodule.span F S) ↥b,
        Q.IsRootSystem ∧ Q.IsCrystallographic ∧ Q.IsReduced ∧
        (∀ i, (Q.root i : Module.Dual F V) = (i.1 : a →ₗ[F] F).comp e.toLinearMap) ∧
        (∀ i f, let H := IsKilling.coroot (q i).1
          Q.coroot' i f = (f : Module.Dual F V) (e.symm ⟨H.1.1, H.2⟩)) := by
  classical
  obtain ⟨q, hq⟩ := root_restriction_equiv a
  obtain ⟨E, hE⟩ := root_span_equiv a e S hS
  let P := IsKilling.rootSystem b
  let Q : RootPairing a.root F ↥(Submodule.span F S) ↥b :=
    P.map q.symm E.symm (LinearEquiv.refl F ↥b)
  have hroot (i : a.root) : Q.root i = E.symm (P.root (q i)) := rfl
  have hQZ : Q.IsCrystallographic := by
    constructor
    intro i j
    obtain ⟨n, hn⟩ := P.exists_value (S := ℤ) (q i) (q j)
    refine ⟨n, hn.trans ?_⟩
    change P.pairing (q i) (q j) = E (E.symm (P.root (q i))) (P.coroot (q j))
    rw [E.apply_symm_apply]
    rfl
  have hQred : Q.IsReduced := by
    constructor
    intro i j hdep
    have hp : ¬ LinearIndependent F ![P.root (q i), P.root (q j)] := by
      intro h
      have hmul := (LinearIndependent.pair_iff' (P.ne_zero (q i))).mp h
      apply hdep ((LinearIndependent.pair_iff' (Q.ne_zero i)).mpr ?_)
      intro c hc
      apply hmul c
      have hc' := congrArg E hc
      simpa only [hroot, map_smul, E.apply_symm_apply] using hc'
    rcases RootPairing.IsReduced.eq_or_eq_neg (P := P) (q i) (q j) hp with h | h
    · exact Or.inl (by rw [hroot i, hroot j, h])
    · exact Or.inr (by rw [hroot i, hroot j, h, map_neg])
  refine ⟨q, hq, Q, inferInstance, hQZ, hQred, ?_, ?_⟩
  · intro i
    let f := (i.1 : a →ₗ[F] F).comp e.toLinearMap
    let x : Submodule.span F S := ⟨f, Submodule.subset_span (by rw [hS]; exact ⟨i, rfl⟩)⟩
    have hx : E x = P.root (q i) := by
      apply LinearMap.ext
      intro y
      rw [hE x y]
      change i.1 (e (e.symm ⟨y.1.1, y.2⟩)) = (q i).1 y
      rw [e.apply_symm_apply, hq i y]
    rw [hroot i, ← hx, E.symm_apply_apply]
  · intro i f H
    change E f H = _
    exact hE f H

end CartanRestriction

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [HasCentralRadical ℝ L] (a : LieSubalgebra ℝ L)
  [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]

local notation "D" => derivedSeries ℝ L 1
local notation "b" => a.comap (derivedSeries ℝ L 1).incl

local instance derivedCartanIsCartan : (a.comap (derivedSeries ℝ L 1).incl).IsCartanSubalgebra :=
  isCartanSubalgebra_comap_derivedSeries a

omit [IsTriangularizable ℝ a L] in
set_option backward.isDefEq.respectTransparency false in
/-- If the Cartan automorphism negates the split Cartan, its fixed Lie
algebra lies in the original derived ideal.

Blueprint: unitary_shimura.ambient_cartan_root_normalization
-/
theorem fixedLieSubalgebra_le_derivedSeries_of_neg_cartan
    (ϑ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ h : a, ϑ (h : L) = -(h : L)) :
    (fixedLieSubalgebra ϑ).toSubmodule ≤ (D).toSubmodule := by
  intro X hX
  have hfix : ϑ X = X := (mem_fixedLieSubalgebra ϑ X).mp hX
  have hcompl : IsCompl (center ℝ L).toSubmodule (D).toSubmodule :=
    LieSubmodule.isCompl_toSubmodule.mpr (isCompl_center_derivedSeries (K := ℝ) (L := L))
  have hm : X ∈ (center ℝ L).toSubmodule ⊔ (D).toSubmodule := by
    rw [hcompl.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨z, hz, d, hd, rfl⟩ := Submodule.mem_sup.mp hm
  have hzneg : ϑ z = -z := ha ⟨z, center_le_of_isCartanSubalgebra a hz⟩
  have hd' : ϑ d ∈ D := (derivedLieEquiv ϑ (⟨d, hd⟩ : D)).property
  rw [map_add, hzneg] at hfix
  have he : (2 : ℝ) • z = ϑ d - d := by
    rw [two_smul]
    calc
      z + z = (z + d) - (-z + d) := by abel
      _ = ϑ d - d := by rw [← hfix]; abel
  have hzD : z ∈ D := by
    have h2 : (2 : ℝ) • z ∈ D := by rw [he]; exact (D).sub_mem hd' hd
    have h := (D).smul_mem (1 / 2 : ℝ) h2
    rwa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at h
  exact (D).add_mem hzD hd

/-- Restriction to the intersection with the derived ideal is a bijection of
the nonzero roots of a splitting Cartan with those of the derived Cartan.

Blueprint: unitary_shimura.ambient_cartan_root_normalization
-/
theorem exists_rootEquiv_derivedCartan :
    ∃ q : a.root ≃ (a.comap (derivedSeries ℝ L 1).incl).root,
      ∀ (i : a.root) (x : a.comap (derivedSeries ℝ L 1).incl),
        (q i).1 x = i.1 ⟨x.1.1, x.2⟩ := by
  exact CartanRestriction.root_restriction_equiv a

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Restriction identifies the span of the original roots with the dual of
the derived Cartan. The roots may be expressed in any identified Cartan
coordinates.

Blueprint: unitary_shimura.ambient_cartan_root_normalization
-/
theorem exists_rootSpanEquiv_dual_derivedCartan (e : V ≃ₗ[ℝ] a)
    (S : Set (Module.Dual ℝ V))
    (hS : S = Set.range fun i : a.root ↦ (i.1 : a →ₗ[ℝ] ℝ).comp e.toLinearMap) :
    ∃ E : Submodule.span ℝ S ≃ₗ[ℝ] Module.Dual ℝ ↥b,
      ∀ (f : Submodule.span ℝ S) (x : ↥b), E f x = (f : Module.Dual ℝ V) (e.symm ⟨x.1.1, x.2⟩) := by
  exact CartanRestriction.root_span_equiv a e S hS

local instance derivedCartanIsTriangularizable : IsTriangularizable ℝ b D :=
  isTriangularizable_comap_ideal a D

local instance derivedLieAlgebraIsKilling : IsKilling ℝ D := isKilling_derivedSeries

/-- The diagonal element of a normalized ambient root homomorphism is
the canonical coroot of the restricted root in the derived Cartan.

Blueprint: unitary_shimura.ambient_cartan_root_normalization
-/
theorem ambientRootHom_H_eq_derived_coroot
    (ϑ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ x : a, ϑ (x : L) = -(x : L))
    (i : a.root) (k : (b).root) (hk : ∀ x : ↥b, k.1 x = i.1 ⟨x.1.1, x.2⟩)
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L) (hφ : φ ≠ 0)
    (he : φ sl2E ∈ weightSpace L (i.1 : a → ℝ))
    (hτ : ∀ X, φ (sl2NegativeTranspose X) = ϑ (φ X)) :
    φ sl2H = ((IsKilling.coroot k.1 : D) : L) := by
  have hb (x : ↥b) : derivedLieEquiv ϑ (x : D) = -(x : D) :=
    Subtype.ext (ha ⟨x.1.1, x.2⟩)
  have heD : sl2HomDerived φ sl2E ∈ weightSpace D (k.1 : ↥b → ℝ) := by
    apply (mem_weightSpace _ _).mpr
    intro x
    apply Subtype.ext
    change ⁅x.1.1, φ sl2E⁆ = k.1 x • φ sl2E
    rw [hk x]
    exact (mem_weightSpace _ _).mp he ⟨x.1.1, x.2⟩
  have hh := cartan_root_hom_H_eq_coroot b (derivedLieEquiv ϑ) hb k (sl2HomDerived φ)
    ((sl2HomDerived_ne_zero_iff φ).2 hφ) heD ((sl2HomDerived_cartan_iff ϑ φ).2 hτ)
  exact congrArg Subtype.val hh

set_option backward.isDefEq.respectTransparency false in
/-- The canonical pairing for the derived Cartan gives a reduced
crystallographic root system on the span of the ambient roots. Its
coroots act by evaluation at the original derived coroot vectors.

Blueprint: unitary_shimura.ambient_cartan_root_normalization
-/
theorem exists_rootSystem_on_ambientRootSpan (e : V ≃ₗ[ℝ] a)
    (S : Set (Module.Dual ℝ V))
    (hS : S = Set.range fun i : a.root ↦ (i.1 : a →ₗ[ℝ] ℝ).comp e.toLinearMap) :
    ∃ q : a.root ≃ (b).root,
      (∀ (i : a.root) (x : ↥b), (q i).1 x = i.1 ⟨x.1.1, x.2⟩) ∧
      ∃ Q : RootPairing a.root ℝ ↥(Submodule.span ℝ S) ↥b,
        Q.IsRootSystem ∧ Q.IsCrystallographic ∧ Q.IsReduced ∧
        (∀ i, (Q.root i : Module.Dual ℝ V) = (i.1 : a →ₗ[ℝ] ℝ).comp e.toLinearMap) ∧
        (∀ i f, let H := IsKilling.coroot (q i).1
          Q.coroot' i f = (f : Module.Dual ℝ V) (e.symm ⟨H.1.1, H.2⟩)) := by
  exact CartanRestriction.root_system_on_span a e S hS

end Langlands.RealCoveringGroups
