import LanglandsLean.RepresentationTheory.RealCoveringGroups.DerivedCartanRootComparison

/-!
# Roots of the original reductive Cartan over characteristic zero

Home node: unitary_shimura.reductive_cartan_root_system.
The original real restriction proofs are retained there. These characteristic-zero
statements use the same actual ideal inclusions and canonical derived root system.
Draft: verification is deferred until the remaining proof sources are ready.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule Langlands.RootData

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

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

/-- Restriction to the actual derived Cartan bijects the original roots.

Blueprint: unitary_shimura.reductive_cartan_root_system
-/
theorem exists_rootEquiv_derivedCartan_of_hasCentralRadical :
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

/-- Restriction identifies the span of the original roots with the dual of
the derived Cartan. The roots may be expressed in any identified Cartan
coordinates.

Blueprint: unitary_shimura.reductive_cartan_root_system
-/
theorem exists_rootSpanEquiv_dual_derivedCartan_of_hasCentralRadical (e : V ≃ₗ[F] a)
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
    obtain ⟨q, hq⟩ := exists_rootEquiv_derivedCartan_of_hasCentralRadical a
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

/-- The roots of the prescribed Cartan span the root system of the derived algebra,
with the original root and coroot evaluations.

Blueprint: unitary_shimura.reductive_cartan_root_system
-/
theorem exists_rootSystem_on_ambientRootSpan_of_hasCentralRadical (e : V ≃ₗ[F] a)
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
  obtain ⟨q, hq⟩ := exists_rootEquiv_derivedCartan_of_hasCentralRadical a
  obtain ⟨E, hE⟩ := exists_rootSpanEquiv_dual_derivedCartan_of_hasCentralRadical a e S hS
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


end Langlands.RealCoveringGroups
