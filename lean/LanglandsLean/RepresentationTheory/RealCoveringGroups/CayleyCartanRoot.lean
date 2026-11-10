import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneCayleyConjugation
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The imaginary coroot after a rank-one Cayley transform -/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

set_option backward.isDefEq.respectTransparency false in
/-- A Lie algebra automorphism carries a Cartan subalgebra to a Cartan subalgebra.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem isCartanSubalgebra_map_lieEquiv
    (a : LieSubalgebra ℂ L) [a.IsCartanSubalgebra] (c : L ≃ₗ⁅ℂ⁆ L) :
    (a.map c.toLieHom).IsCartanSubalgebra := by
  let b := a.map c.toLieHom
  let e := a.equivMapOfInjective (f := c.toLieHom) c.injective
  refine ⟨(Equiv.lieModule_isNilpotent_iff e e.toLinearEquiv (fun x y ↦ (e.map_lie x y).symm)).mp
    (inferInstance : LieRing.IsNilpotent a), le_antisymm ?_ b.le_normalizer⟩
  intro x hx
  have hpre : c.symm x ∈ a.normalizer := by
    apply (a.mem_normalizer_iff _).mpr
    intro y hy
    have hy' : c y ∈ b := ⟨y, hy, rfl⟩
    obtain ⟨z, hz, h⟩ := (b.mem_normalizer_iff x).mp hx (c y) hy'
    change c z = ⁅x, c y⁆ at h
    have h' : c z = c ⁅c.symm x, y⁆ := by rw [c.map_lie, c.apply_symm_apply]; exact h
    exact c.injective h' ▸ hz
  rw [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at hpre
  exact ⟨c.symm x, hpre, c.apply_symm_apply _⟩

set_option backward.isDefEq.respectTransparency false in
/-- An automorphism transports a root, its canonical coroot, and its
upper root vector from a normalized triple to the image Cartan.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_transported_root_of_sl2Triple [FiniteDimensional ℂ L] [IsKilling ℂ L]
    (a : LieSubalgebra ℂ L) [a.IsCartanSubalgebra] (α : a.root) (X Y : L)
    (hX : X ∈ rootSpace a (α.1 : a → ℂ)) (hY : Y ∈ rootSpace a (-(α.1 : a → ℂ)))
    (ht : IsSl2Triple ((IsKilling.coroot α.1 : a) : L) X Y) (c : L ≃ₗ⁅ℂ⁆ L) :
    let b := a.map c.toLieHom
    letI : b.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv a c
    ∃ β : b.root,
      (∀ v : a, β.1 (a.equivMapOfInjective (f := c.toLieHom) c.injective v) = α.1 v) ∧
      ((IsKilling.coroot β.1 : b) : L) = c ((IsKilling.coroot α.1 : a) : L) ∧
      c X ∈ rootSpace b (β.1 : b → ℂ) := by
  intro b
  let hb : b.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv a c
  let h : a := IsKilling.coroot α.1
  have hα : (α.1 : a → ℂ) ≠ 0 := a.isNonZero_coe_root α
  let e := a.equivMapOfInjective (f := c.toLieHom) c.injective
  let q : b → ℂ := fun z ↦ α.1 (e.symm z)
  have hx : c X ∈ rootSpace b q := by
    apply weightSpace_le_genWeightSpace L q
    apply (mem_weightSpace q _).mpr
    intro z
    obtain ⟨v, rfl⟩ := e.surjective z
    change ⁅c (v : L), c X⁆ = α.1 (e.symm (e v)) • c X
    have hv : ⁅(v : L), X⁆ = α.1 v • X := IsKilling.lie_eq_smul_of_mem_rootSpace hX v
    rw [e.symm_apply_apply, ← c.map_lie, hv, map_smul]
  have hy : c Y ∈ rootSpace b (-q) := by
    apply weightSpace_le_genWeightSpace L (-q)
    apply (mem_weightSpace (-q) _).mpr
    intro z
    obtain ⟨v, rfl⟩ := e.surjective z
    change ⁅c (v : L), c Y⁆ = (-α.1 (e.symm (e v))) • c Y
    have hv : ⁅(v : L), Y⁆ = (-α.1 v) • Y := IsKilling.lie_eq_smul_of_mem_rootSpace hY v
    rw [e.symm_apply_apply, ← c.map_lie, hv, map_smul]
  have hxne : c X ≠ 0 := fun hz ↦ ht.e_ne_zero (c.injective (hz.trans c.map_zero.symm))
  let β₀ : Weight ℂ b L :=
    ⟨q, fun hz ↦ hxne (by simpa only [hz, LieSubmodule.mem_bot] using hx)⟩
  have hβ₀ : β₀.IsNonZero := by
    intro hz
    apply hα
    funext v
    have he := congrFun hz (e v)
    change α.1 (e.symm (e v)) = 0 at he
    rwa [e.symm_apply_apply] at he
  let β : b.root := ⟨β₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ₀⟩⟩
  have ht' : IsSl2Triple (c (h : L)) (c X) (c Y) := by
    refine ⟨fun hz ↦ ht.h_ne_zero (c.injective (hz.trans c.map_zero.symm)), ?_, ?_, ?_⟩
    · rw [← c.map_lie, ht.lie_e_f]
    · rw [← c.map_lie, ht.lie_h_e_nsmul, map_nsmul]
    · rw [← c.map_lie, ht.lie_h_f_nsmul, map_neg, map_nsmul]
  exact ⟨β, fun v ↦ congrArg (fun w : a ↦ α.1 w) (e.symm_apply_apply v),
    (ht'.h_eq_coroot hβ₀ hx hy).symm, hx⟩

set_option backward.isDefEq.respectTransparency false in
/-- A root of an invariant complex Cartan is noncompact imaginary if the
involution negates a nonzero vector in its root space.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem root_isImaginary_and_noncompact_of_neg_eigenvector
    [FiniteDimensional ℂ L] [IsKilling ℂ L]
    (b : LieSubalgebra ℂ L) [b.IsCartanSubalgebra] (β : b.root)
    (x : L) (hx : x ∈ rootSpace b (β.1 : b → ℂ)) (hxne : x ≠ 0)
    (θ : L ≃ₗ⁅ℂ⁆ L) (hθb : ∀ z : b, θ (z : L) ∈ b) (hθx : θ x = -x) :
    (∀ z : b, ∃ z' : b, θ (z : L) = (z' : L) ∧ β.1 z' = β.1 z) ∧
      (∀ z ∈ rootSpace b (β.1 : b → ℂ), θ z = -z) := by
  constructor
  · intro z
    let z' : b := ⟨θ (z : L), hθb z⟩
    have h₁ : ⁅(z : L), x⁆ = β.1 z • x := IsKilling.lie_eq_smul_of_mem_rootSpace hx z
    have h₂ : ⁅(z' : L), x⁆ = β.1 z' • x := IsKilling.lie_eq_smul_of_mem_rootSpace hx z'
    have he := congrArg θ h₁
    rw [θ.map_lie, map_smul, hθx, lie_neg, smul_neg] at he
    change -⁅(z' : L), x⁆ = -(β.1 z • x) at he
    rw [h₂, neg_inj] at he
    exact ⟨z', rfl, smul_left_injective ℂ hxne he⟩
  · intro z hz
    let v : rootSpace b (β.1 : b → ℂ) := ⟨x, hx⟩
    have hv : v ≠ 0 := fun h ↦ hxne (congrArg Subtype.val h)
    obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp
      (IsKilling.finrank_rootSpace_eq_one β.1 (b.isNonZero_coe_root β)) ⟨z, hz⟩
    have hz' : r • x = z := congrArg Subtype.val hr
    rw [← hz', map_smul, hθx, smul_neg]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- The Cayley transform at a split root takes its coroot to a noncompact
imaginary coroot of the transported Cartan. The transported root is fixed
by the Cartan involution, which negates its root space.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_noncompact_imaginaryCoroot_of_cayley
    [LieAlgebra ℚ L] [IsScalarTower ℚ ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
    (a : LieSubalgebra ℂ L) [a.IsCartanSubalgebra] (α : a.root)
    (X Y : L)
    (hX : X ∈ rootSpace a (α.1 : a → ℂ))
    (hY : Y ∈ rootSpace a (-(α.1 : a → ℂ)))
    (ht : IsSl2Triple ((IsKilling.coroot α.1 : a) : L) X Y)
    (θ : L ≃ₗ⁅ℂ⁆ L) (ha : ∀ v : a, θ (v : L) = -(v : L))
    (hθX : θ X = -Y) (hθY : θ Y = -X) :
    ∃ c : L ≃ₗ⁅ℂ⁆ L, let b := a.map c.toLieHom
      ∃ hb : b.IsCartanSubalgebra, letI := hb
        ∃ β : b.root,
          (∀ v : a, β.1 (a.equivMapOfInjective (f := c.toLieHom) c.injective v) = α.1 v) ∧
          ((IsKilling.coroot β.1 : b) : L) = Complex.I • (X - Y) ∧
          (∀ z : b, ∃ z' : b, θ (z : L) = (z' : L) ∧ β.1 z' = β.1 z) ∧
          (∀ z ∈ rootSpace b (β.1 : b → ℂ), θ z = -z) := by
  let h : a := IsKilling.coroot α.1
  have hα : (α.1 : a → ℂ) ≠ 0 := a.isNonZero_coe_root α
  obtain ⟨c, hcH, hcX, hcfix⟩ := exists_lieEquiv_cayley_of_sl2Triple X Y (h : L)
    (LieAlgebra.isNilpotent_ad_of_mem_rootSpace a hα hX)
    (LieAlgebra.isNilpotent_ad_of_mem_rootSpace a (neg_ne_zero.mpr hα) hY)
    (ht.lie_h_e_smul ℂ) (by simpa only [neg_smul] using ht.lie_lie_smul_f ℂ) ht.lie_e_f
  let b := a.map c.toLieHom
  let hb : b.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv a c
  let e := a.equivMapOfInjective (f := c.toLieHom) c.injective
  obtain ⟨β, hβ, hcoroot, hx⟩ := exists_transported_root_of_sl2Triple a α X Y hX hY ht c
  have hxne : c X ≠ 0 := fun hz ↦ ht.e_ne_zero (c.injective (hz.trans c.map_zero.symm))
  have hcH' : θ (c (h : L)) = c (h : L) := by
    rw [hcH, map_smul, map_sub, hθX, hθY, neg_sub_neg]
  have hcX' : θ (c X) = -c X := by
    rw [hcX, map_add, map_add, map_smul, ha h, hθX, hθY]
    rw [smul_neg]
    abel
  have hStable (z : b) : θ (z : L) ∈ b := by
    obtain ⟨v, rfl⟩ := e.surjective z
    have hh : α.1 h = 2 := IsKilling.root_apply_coroot hα
    let t := α.1 v / 2
    let u : a := v - t • h
    have huv : α.1 u = 0 := by
      change (α.1 : a →ₗ[ℂ] ℂ) (v - t • h) = 0
      rw [map_sub, map_smul, smul_eq_mul, show (α.1 : a →ₗ[ℂ] ℂ) h = 2 from hh]
      change α.1 v - t * 2 = 0
      dsimp only [t]
      ring
    have hfix : c (u : L) = u := by
      apply hcfix
      · have huX : ⁅(u : L), X⁆ = α.1 u • X := IsKilling.lie_eq_smul_of_mem_rootSpace hX u
        rw [← lie_skew, huX, huv, zero_smul, neg_zero]
      · have huY : ⁅(u : L), Y⁆ = (-α.1 u) • Y := IsKilling.lie_eq_smul_of_mem_rootSpace hY u
        rw [← lie_skew, huY]
        rw [huv, neg_zero, zero_smul, neg_zero]
    have hv : v = u + t • h := (sub_add_cancel _ _).symm
    have hz : θ (c (v : L)) = c ((-u + t • h : a) : L) := by
      rw [congrArg (fun w : a ↦ (w : L)) hv]
      change θ (c ((u : L) + t • (h : L))) = c (-(u : L) + t • (h : L))
      rw [map_add, map_smul, hfix, map_add, map_smul, ha u, hcH', map_add, map_neg, map_smul, hfix]
    change θ (c (v : L)) ∈ b
    rw [hz]
    exact (e (-u + t • h)).property
  obtain ⟨hImag, hNC⟩ := root_isImaginary_and_noncompact_of_neg_eigenvector
    b β (c X) hx hxne θ hStable hcX'
  exact ⟨c, hb, β, hβ, hcoroot.trans hcH, hImag, hNC⟩

set_option backward.isDefEq.respectTransparency false in
/-- For a root of maximal length, the adjoint eigenspace at its coroot for
the eigenvalue two is exactly its root space.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem eigenspace_ad_coroot_two_eq_rootSpace_of_maximal_length
    [FiniteDimensional ℂ L] [IsKilling ℂ L]
    (b : LieSubalgebra ℂ L) [b.IsCartanSubalgebra] (β : b.root)
    (B : (IsKilling.rootSystem b).RootPositiveForm ℤ)
    (hmax : ∀ δ, B.rootLength δ ≤ B.rootLength β) :
    (LieAlgebra.ad ℂ L ((IsKilling.coroot β.1 : b) : L)).eigenspace 2 =
      (rootSpace b (β.1 : b → ℂ)).toSubmodule := by
  classical
  let P := IsKilling.rootSystem b
  let H : b := IsKilling.coroot β.1
  let N : LieSubmodule ℂ b L :=
    { (LieAlgebra.ad ℂ L (H : L)).eigenspace 2 with
      lie_mem := by
        intro h x hx
        have hx' : ⁅(H : L), x⁆ = (2 : ℂ) • x := Module.End.mem_eigenspace_iff.mp hx
        apply Module.End.mem_eigenspace_iff.mpr
        change ⁅(H : L), ⁅(h : L), x⁆⁆ = (2 : ℂ) • ⁅(h : L), x⁆
        have hcomm : ⁅(H : L), (h : L)⁆ = 0 := by
          exact congrArg Subtype.val (trivial_lie_zero b b H h)
        rw [leibniz_lie, hcomm, zero_lie, zero_add, hx', lie_smul] }
  change N.toSubmodule = _
  apply le_antisymm
  · change N ≤ rootSpace b (β.1 : b → ℂ)
    rw [LieModule.eq_iSup_inf_genWeightSpace (N := N)]
    apply iSup_le
    intro χ x hx
    obtain ⟨hxN, hxχ⟩ := hx
    by_cases hx0 : x = 0
    · simp [hx0]
    have hval : χ H = 2 := smul_left_injective ℂ hx0
      ((IsKilling.lie_eq_smul_of_mem_rootSpace hxχ H).symm.trans
        (Module.End.mem_eigenspace_iff.mp hxN))
    have hχ : χ.IsNonZero := by
      intro hz
      have hzH : χ H = 0 := congrFun hz H
      rw [hzH] at hval
      norm_num at hval
    let δ : b.root := ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩⟩
    have hδα : P.pairingIn ℤ δ β = 2 := by
      have h := (P.algebraMap_pairingIn ℤ δ β).trans hval
      apply FaithfulSMul.algebraMap_injective ℤ ℂ
      simpa using h
    have hδ : P.root δ = P.root β := by
      by_contra hd
      have hn : P.root δ ≠ -P.root β := by
        intro he
        have hv : χ H = -(2 : ℂ) := by
          change P.root δ H = _
          rw [he, LinearMap.neg_apply]
          exact congrArg Neg.neg (P.pairing_same β)
        rw [hval] at hv
        norm_num at hv
      have hbad : P.pairingIn ℤ δ β ∉ ({-1, 0, 1} : Set ℤ) := by
        norm_num [hδα]
      exact (not_lt_of_ge (hmax δ)) (B.rootLength_lt_of_pairingIn_notMem hd hn hbad)
    have hδβ := P.root.injective hδ
    have hχβ : χ = β.1 := congrArg Subtype.val hδβ
    exact hχβ ▸ hxχ
  · intro x hx
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅(H : L), x⁆ = (2 : ℂ) • x
    exact (IsKilling.lie_eq_smul_of_mem_rootSpace hx H).trans (by
      dsimp only [H]
      rw [IsKilling.root_apply_coroot (b.isNonZero_coe_root β)])

section RootTransport

open RootPairing

variable [FiniteDimensional ℂ L] [IsKilling ℂ L]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- Conjugation of complex Cartans gives a root bijection preserving
coroots, root spaces, and the canonical squared lengths.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_rootEquiv_of_complexCartan_map
    (a : LieSubalgebra ℂ L) [a.IsCartanSubalgebra] (c : L ≃ₗ⁅ℂ⁆ L) :
    let b := a.map c.toLieHom
    letI : b.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv a c
    ∃ F : a.root ≃ b.root,
      (∀ i : a.root, ((IsKilling.coroot (F i).1 : b) : L) =
        c ((IsKilling.coroot i.1 : a) : L)) ∧
      (∀ i : a.root, ∀ x : L, c x ∈ rootSpace b ((F i).1 : b → ℂ) ↔
        x ∈ rootSpace a (i.1 : a → ℂ)) ∧
      ∀ i : a.root, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength i =
        ((IsKilling.rootSystem b).posRootForm ℤ).rootLength (F i) := by
  classical
  intro b
  let hb : b.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv a c
  let e := a.equivMapOfInjective (f := c.toLieHom) c.injective
  have hforward (i : a.root) :
      ∃ j : b.root, (∀ h : a, j.1 (e h) = i.1 h) ∧
        ((IsKilling.coroot j.1 : b) : L) = c ((IsKilling.coroot i.1 : a) : L) := by
    have hi := a.isNonZero_coe_root i
    obtain ⟨h, x, y, ht, hx, hy⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hi
    obtain ⟨j, hv, hcor, _⟩ := exists_transported_root_of_sl2Triple a i x y hx hy
      (ht.h_eq_coroot hi hx hy ▸ ht) c
    exact ⟨j, hv, hcor⟩
  choose f hval hcor using hforward
  have hinj : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    apply Weight.ext
    intro x
    rw [← hval i x, h, hval]
  have hsurj : Function.Surjective f := by
    intro j
    have hne := b.isNonZero_coe_root j
    obtain ⟨_, x, _, ht, hx, _⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hne
    let χ : a → ℂ := fun z ↦ j.1 (e z)
    have hpre : c.symm x ∈ rootSpace a χ := by
      apply weightSpace_le_genWeightSpace L χ
      apply (mem_weightSpace χ _).mpr
      intro z
      have h := IsKilling.lie_eq_smul_of_mem_rootSpace hx (e z)
      change ⁅c (z : L), x⁆ = χ z • x at h
      apply c.injective
      change c ⁅(z : L), c.symm x⁆ = c (χ z • c.symm x)
      rw [c.map_lie, map_smul, c.apply_symm_apply]
      exact h
    have hxne : c.symm x ≠ 0 := fun h ↦ ht.e_ne_zero (c.symm.injective (h.trans c.symm.map_zero.symm))
    let w : Weight ℂ a L := ⟨χ, fun h ↦ hxne (by simpa only [h, LieSubmodule.mem_bot] using hpre)⟩
    have hw : w.IsNonZero := by
      intro h
      apply hne
      funext z
      obtain ⟨u, rfl⟩ := e.surjective z
      exact congrFun h u
    let i : a.root := ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
    refine ⟨i, Subtype.ext (Weight.ext fun z ↦ ?_)⟩
    obtain ⟨u, rfl⟩ := e.surjective z
    exact hval i u
  let F := Equiv.ofBijective f ⟨hinj, hsurj⟩
  refine ⟨F, hcor, ?_, ?_⟩
  · intro i x
    change c x ∈ rootSpace b ((f i).1 : b → ℂ) ↔ x ∈ rootSpace a (i.1 : a → ℂ)
    constructor
    · intro hx
      apply weightSpace_le_genWeightSpace L _
      apply (mem_weightSpace (i.1 : a → ℂ) _).mpr
      intro z
      apply c.injective
      change c ⁅(z : L), x⁆ = c (i.1 z • x)
      rw [c.map_lie, map_smul, ← hval i z]
      exact IsKilling.lie_eq_smul_of_mem_rootSpace hx (e z)
    · intro hx
      apply weightSpace_le_genWeightSpace L _
      apply (mem_weightSpace ((f i).1 : b → ℂ) _).mpr
      intro z
      obtain ⟨u, rfl⟩ := e.surjective z
      change ⁅c (u : L), c x⁆ = (f i).1 (e u) • c x
      have hu : ⁅(u : L), x⁆ = i.1 u • x := IsKilling.lie_eq_smul_of_mem_rootSpace hx u
      rw [← c.map_lie, hval, hu, map_smul]
  · intro i
    let P := IsKilling.rootSystem a
    let Q := IsKilling.rootSystem b
    have hpair (u v : a.root) : P.pairingIn ℤ u v = Q.pairingIn ℤ (F u) (F v) := by
      apply Int.cast_injective (α := ℂ)
      rw [show ((P.pairingIn ℤ u v : ℤ) : ℂ) = u.1 (IsKilling.coroot v.1) from
            P.algebraMap_pairingIn ℤ u v,
          show ((Q.pairingIn ℤ (F u) (F v) : ℤ) : ℂ) = (f u).1 (IsKilling.coroot (f v).1) from
            Q.algebraMap_pairingIn ℤ (F u) (F v)]
      have h := (Subtype.ext (hcor v) : IsKilling.coroot (f v).1 = e (IsKilling.coroot v.1))
      rw [h, hval]
    change (P.posRootForm ℤ).posForm (P.rootSpanMem ℤ i) (P.rootSpanMem ℤ i) =
      (Q.posRootForm ℤ).posForm (Q.rootSpanMem ℤ (F i)) (Q.rootSpanMem ℤ (F i))
    rw [P.posRootForm_posForm_apply_apply, Q.posRootForm_posForm_apply_apply]
    simp only [RootPairing.coroot'In_rootSpanMem_eq_pairingIn]
    exact Fintype.sum_equiv F _ _ (fun j ↦ by rw [hpair])

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- A nonzero fixed eigenvector of a Cartan element pairs under the
Killing form with an opposite weight. If the eigenvector centralizes
a subspace of the Cartan, the opposite weight vanishes on that subspace.
Its root space contains a vector not negated by the involution.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_root_detected_by_compact_eigenvector
    (b : LieSubalgebra ℂ L) [b.IsCartanSubalgebra]
    (θ : L ≃ₗ⁅ℂ⁆ L) (x : L) (hx : x ≠ 0) (hθx : θ x = x)
    (H : b) (r : ℂ) (hr : r ≠ 0) (hH : ⁅(H : L), x⁆ = r • x)
    (U : Submodule ℂ b) (hU : ∀ z ∈ U, ⁅(z : L), x⁆ = 0) :
    ∃ β : b.root, β.1 H = -r ∧ (∀ z ∈ U, β.1 z = 0) ∧
      ∃ y ∈ rootSpace b (β.1 : b → ℂ), θ y ≠ -y := by
  let B := killingForm ℂ L
  have hpair : ∃ χ : Weight ℂ b L, ∃ y ∈ rootSpace b (χ : b → ℂ), B x y ≠ 0 := by
    by_contra! h
    have hn : B.Nondegenerate := IsKilling.killingForm_nondegenerate ℂ L
    apply hx
    apply hn.1
    intro y
    have hk (χ : Weight ℂ b L) : (rootSpace b (χ : b → ℂ)).toSubmodule ≤ (B x).ker :=
      fun v hv ↦ LinearMap.mem_ker.mpr (h χ v hv)
    have htop : (⊤ : Submodule ℂ L) ≤ (B x).ker := by
      rw [← LieSubmodule.top_toSubmodule (L := b), ← iSup_genWeightSpace_eq_top' ℂ b L,
        LieSubmodule.iSup_toSubmodule]
      exact iSup_le hk
    exact LinearMap.mem_ker.mp (htop Submodule.mem_top)
  obtain ⟨χ, y, hy, hxy⟩ := hpair
  have heval (z : b) (s : ℂ) (hz : ⁅(z : L), x⁆ = s • x) : χ z = -s := by
    have hyz : ⁅(z : L), y⁆ = χ z • y := IsKilling.lie_eq_smul_of_mem_rootSpace hy z
    have h := traceForm_apply_lie_apply' ℂ L L (z : L) x y
    change B ⁅(z : L), x⁆ y = -B x ⁅(z : L), y⁆ at h
    rw [hz, hyz, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul,
      ← neg_mul] at h
    have h' := mul_right_cancel₀ hxy h
    exact neg_eq_iff_eq_neg.mp h'.symm
  have hχ : χ.IsNonZero := by
    intro hz
    have hzero : χ H = 0 := congrFun hz H
    exact hr (neg_eq_zero.mp ((heval H r hH).symm.trans hzero))
  let β : b.root := ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩⟩
  refine ⟨β, heval H r hH, ?_, y, hy, ?_⟩
  · intro z hz
    exact (heval z 0 (by rw [hU z hz, zero_smul])).trans (neg_zero)
  · intro hθy
    have h := LieAlgebra.killingForm_of_equiv_apply θ x y
    change B (θ x) (θ y) = B x y at h
    rw [hθx, hθy, map_neg] at h
    apply hxy
    linear_combination -(1 / 2 : ℂ) * h

set_option backward.isDefEq.respectTransparency false in
/-- An imaginary root is compact if some vector in its root space is
not negated by the Cartan involution.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem imaginary_root_is_compact_of_ne_neg
    (b : LieSubalgebra ℂ L) [b.IsCartanSubalgebra] (β : b.root)
    (θ : L ≃ₗ⁅ℂ⁆ L) (hθ : Function.Involutive θ)
    (hImag : ∀ z : b, ∃ z' : b, θ (z : L) = (z' : L) ∧ β.1 z' = β.1 z)
    (y : L) (hy : y ∈ rootSpace b (β.1 : b → ℂ)) (hθy : θ y ≠ -y) :
    ∀ w ∈ rootSpace b (β.1 : b → ℂ), θ w = w := by
  have hy' : θ y ∈ rootSpace b (β.1 : b → ℂ) := by
    apply weightSpace_le_genWeightSpace L _
    apply (mem_weightSpace (β.1 : b → ℂ) _).mpr
    intro z
    obtain ⟨z', hz', he⟩ := hImag z
    have h := congrArg θ (show ⁅(z' : L), y⁆ = β.1 z' • y from
      IsKilling.lie_eq_smul_of_mem_rootSpace hy z')
    have hez : θ (z' : L) = z := by rw [← hz', hθ]
    rw [θ.map_lie, map_smul, hez, he] at h
    exact h
  let x := y + θ y
  have hx : x ∈ rootSpace b (β.1 : b → ℂ) := (rootSpace b _).add_mem hy hy'
  have hxne : x ≠ 0 := by
    intro h
    change y + θ y = 0 at h
    rw [add_comm] at h
    exact hθy (eq_neg_of_add_eq_zero_left h)
  have hfix : θ x = x := by
    change θ (y + θ y) = y + θ y
    rw [map_add, hθ, add_comm]
  intro w hw
  let v : rootSpace b (β.1 : b → ℂ) := ⟨x, hx⟩
  have hv : v ≠ 0 := fun h ↦ hxne (congrArg Subtype.val h)
  obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp
    (IsKilling.finrank_rootSpace_eq_one β.1 (b.isNonZero_coe_root β)) ⟨w, hw⟩
  have hw' : r • x = w := congrArg Subtype.val hr
  rw [← hw', map_smul, hfix]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- The opposite of a noncompact imaginary root is noncompact, by the
nondegenerate Killing pairing between the opposite root spaces.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem opposite_root_is_noncompact_of_imaginary_noncompact
    (b : LieSubalgebra ℂ L) [b.IsCartanSubalgebra] (β : b.root)
    (θ : L ≃ₗ⁅ℂ⁆ L) (hθ : Function.Involutive θ)
    (hImag : ∀ z : b, ∃ z' : b, θ (z : L) = (z' : L) ∧ β.1 z' = β.1 z)
    (hNC : ∀ y ∈ rootSpace b (β.1 : b → ℂ), θ y = -y) :
    ∀ y ∈ rootSpace b (-(β.1 : b → ℂ)), θ y = -y := by
  let P := IsKilling.rootSystem b
  let β' := P.reflectionPerm β β
  let B := killingForm ℂ L
  have hβ' : (β'.1 : b →ₗ[ℂ] ℂ) = -(β.1 : b →ₗ[ℂ] ℂ) := by
    change P.root (P.reflectionPerm β β) = -P.root β
    rw [P.root_reflectionPerm, P.reflection_apply_self]
  have hImag' : ∀ z : b, ∃ z' : b, θ (z : L) = (z' : L) ∧ β'.1 z' = β'.1 z := by
    intro z
    obtain ⟨z', hz', he⟩ := hImag z
    refine ⟨z', hz', ?_⟩
    change (β'.1 : b →ₗ[ℂ] ℂ) z' = (β'.1 : b →ₗ[ℂ] ℂ) z
    rw [hβ', LinearMap.neg_apply, LinearMap.neg_apply]
    exact congrArg Neg.neg he
  have hmem (y : L) (hy : y ∈ rootSpace b (-(β.1 : b → ℂ))) :
      y ∈ rootSpace b (β'.1 : b → ℂ) := by
    change y ∈ rootSpace b ((β'.1 : b →ₗ[ℂ] ℂ) : b → ℂ)
    rw [hβ', LinearMap.coe_neg]
    exact hy
  obtain ⟨H, e, f, ht, he, hf⟩ :=
    IsKilling.exists_isSl2Triple_of_weight_isNonZero (b.isNonZero_coe_root β)
  have hB : B e f ≠ 0 := by
    intro hz
    have hbr := IsKilling.lie_eq_killingForm_smul_of_mem_rootSpace_of_mem_rootSpace_neg he hf
    change ⁅e, f⁆ = B e f • _ at hbr
    rw [hz, zero_smul] at hbr
    exact ht.h_ne_zero (ht.lie_e_f.symm.trans hbr)
  intro y hy
  by_contra hny
  have hfix := imaginary_root_is_compact_of_ne_neg b β' θ hθ hImag' y (hmem y hy) hny
  have h := LieAlgebra.killingForm_of_equiv_apply θ e f
  change B (θ e) (θ f) = B e f at h
  rw [hNC e he, hfix f (hmem f hf), map_neg, LinearMap.neg_apply] at h
  apply hB
  linear_combination -(1 / 2 : ℂ) * h


set_option backward.isDefEq.respectTransparency false in
/-- A root space whose functional takes the value four on a coroot is zero.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem eq_zero_of_rootSpace_coroot_value_four
    (b : LieSubalgebra ℂ L) [b.IsCartanSubalgebra] (β : b.root)
    (χ : b →ₗ[ℂ] ℂ) (x : L) (hx : x ∈ rootSpace b (χ : b → ℂ))
    (hχ : χ (IsKilling.coroot β.1) = 4) : x = 0 := by
  by_contra hx₀
  have hW : rootSpace b (χ : b → ℂ) ≠ ⊥ := fun hz ↦ hx₀ (by simpa only
    [hz, LieSubmodule.mem_bot] using hx)
  let w : Weight ℂ b L := ⟨(χ : b → ℂ), hW⟩
  have hw : w.IsNonZero := by
    intro hz
    have hh := congrFun hz (IsKilling.coroot β.1)
    change χ (IsKilling.coroot β.1) = 0 at hh
    rw [hχ] at hh
    norm_num at hh
  let j : b.root := ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
  let P := IsKilling.rootSystem b
  have hcast : (algebraMap ℤ ℂ) (P.pairingIn ℤ j β) = χ (IsKilling.coroot β.1) :=
    P.algebraMap_pairingIn ℤ j β
  change (P.pairingIn ℤ j β : ℂ) = χ (IsKilling.coroot β.1) at hcast
  have hpair := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed j β
  have hfour : P.pairingIn ℤ j β = 4 := by
    apply Int.cast_injective (α := ℂ)
    simpa only [hχ, Int.cast_ofNat] using hcast
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hpair
  omega

set_option backward.isDefEq.respectTransparency false in
/-- The opposite of a compact imaginary root is compact.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem opposite_root_is_compact_of_imaginary_compact
    (b : LieSubalgebra ℂ L) [b.IsCartanSubalgebra] (β : b.root)
    (θ : L ≃ₗ⁅ℂ⁆ L) (hθ : Function.Involutive θ)
    (hImag : ∀ z : b, ∃ z' : b, θ (z : L) = (z' : L) ∧ β.1 z' = β.1 z)
    (hC : ∀ y ∈ rootSpace b (β.1 : b → ℂ), θ y = y) :
    ∀ y ∈ rootSpace b (-(β.1 : b → ℂ)), θ y = y := by
  let P := IsKilling.rootSystem b
  let β' := P.reflectionPerm β β
  let B := killingForm ℂ L
  have hβ' : (β'.1 : b →ₗ[ℂ] ℂ) = -(β.1 : b →ₗ[ℂ] ℂ) := by
    change P.root (P.reflectionPerm β β) = -P.root β
    rw [P.root_reflectionPerm, P.reflection_apply_self]
  have hImag' : ∀ z : b, ∃ z' : b, θ (z : L) = (z' : L) ∧ β'.1 z' = β'.1 z := by
    intro z
    obtain ⟨z', hz', he⟩ := hImag z
    refine ⟨z', hz', ?_⟩
    change (β'.1 : b →ₗ[ℂ] ℂ) z' = (β'.1 : b →ₗ[ℂ] ℂ) z
    rw [hβ', LinearMap.neg_apply, LinearMap.neg_apply]
    exact congrArg Neg.neg he
  have hmem (y : L) (hy : y ∈ rootSpace b (-(β.1 : b → ℂ))) :
      y ∈ rootSpace b (β'.1 : b → ℂ) := by
    change y ∈ rootSpace b ((β'.1 : b →ₗ[ℂ] ℂ) : b → ℂ)
    rw [hβ', LinearMap.coe_neg]
    exact hy
  obtain ⟨H, e, f, ht, he, hf⟩ :=
    IsKilling.exists_isSl2Triple_of_weight_isNonZero (b.isNonZero_coe_root β)
  have hB : B e f ≠ 0 := by
    intro hz
    have hbr := IsKilling.lie_eq_killingForm_smul_of_mem_rootSpace_of_mem_rootSpace_neg he hf
    change ⁅e, f⁆ = B e f • _ at hbr
    rw [hz, zero_smul] at hbr
    exact ht.h_ne_zero (ht.lie_e_f.symm.trans hbr)
  have hnf : θ f ≠ -f := by
    intro hn
    have h := LieAlgebra.killingForm_of_equiv_apply θ e f
    change B (θ e) (θ f) = B e f at h
    rw [hC e he, hn, map_neg] at h
    apply hB
    linear_combination -(1 / 2 : ℂ) * h
  exact fun y hy ↦ imaginary_root_is_compact_of_ne_neg b β' θ hθ hImag'
    f (hmem f hf) hnf y (hmem y hy)

set_option backward.isDefEq.respectTransparency false in
/-- If a noncompact root is the sum of a compact imaginary root and a root,
and takes the value two on the compact coroot, the remaining root is noncompact imaginary.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem noncompact_imaginary_root_of_compact_short_and_noncompact_long
    (b : LieSubalgebra ℂ L) [b.IsCartanSubalgebra]
    (θ : L ≃ₗ⁅ℂ⁆ L) (hθ : Function.Involutive θ)
    (hθb : ∀ z : b, θ (z : L) ∈ b)
    (β γ u : b.root)
    (hsum : (u.1 : b →ₗ[ℂ] ℂ) = (β.1 : b →ₗ[ℂ] ℂ) + (γ.1 : b →ₗ[ℂ] ℂ))
    (huβ : u.1 (IsKilling.coroot β.1) = 2)
    (hImag : ∀ z : b, ∃ z' : b, θ (z : L) = (z' : L) ∧ β.1 z' = β.1 z)
    (hC : ∀ y ∈ rootSpace b (β.1 : b → ℂ), θ y = y)
    (hNC : ∀ y ∈ rootSpace b (u.1 : b → ℂ), θ y = -y) :
    (∀ z : b, ∃ z' : b, θ (z : L) = (z' : L) ∧ γ.1 z' = γ.1 z) ∧
      (∀ y ∈ rootSpace b (γ.1 : b → ℂ), θ y = -y) := by
  obtain ⟨H, e, f, ht, he, hf⟩ :=
    IsKilling.exists_isSl2Triple_of_weight_isNonZero (b.isNonZero_coe_root β)
  have hH : H = ((IsKilling.coroot β.1 : b) : L) :=
    ht.h_eq_coroot (b.isNonZero_coe_root β) he hf
  obtain ⟨y, hy, hy₀⟩ := u.1.exists_ne_zero
  have hEy : ⁅e, y⁆ = 0 := by
    apply eq_zero_of_rootSpace_coroot_value_four b β
      ((β.1 : b →ₗ[ℂ] ℂ) + (u.1 : b →ₗ[ℂ] ℂ))
      ⁅e, y⁆ (lie_mem_genWeightSpace_of_mem_genWeightSpace he hy)
    rw [LinearMap.add_apply]
    change β.1 (IsKilling.coroot β.1) + u.1 (IsKilling.coroot β.1) = 4
    rw [IsKilling.root_apply_coroot (b.isNonZero_coe_root β), huβ]
    norm_num
  have hFy : ⁅f, y⁆ ∈ rootSpace b (γ.1 : b → ℂ) := by
    have h := lie_mem_genWeightSpace_of_mem_genWeightSpace hf hy
    change ⁅f, y⁆ ∈ rootSpace b
      ((-(β.1 : b →ₗ[ℂ] ℂ) + (u.1 : b →ₗ[ℂ] ℂ)) : b → ℂ) at h
    have heq : -(β.1 : b →ₗ[ℂ] ℂ) + (u.1 : b →ₗ[ℂ] ℂ) = γ.1 := by
      rw [hsum]
      abel
    have heqFun : -(β.1 : b → ℂ) + (u.1 : b → ℂ) = (γ.1 : b → ℂ) :=
      congrArg (fun p : b →ₗ[ℂ] ℂ ↦ (p : b → ℂ)) heq
    exact (congrArg (fun p : b → ℂ ↦ ⁅f, y⁆ ∈ rootSpace b p) heqFun).mp h
  have hEFy : ⁅e, ⁅f, y⁆⁆ = (2 : ℂ) • y := by
    rw [leibniz_lie, ht.lie_e_f, hEy, lie_zero, add_zero, hH]
    exact (IsKilling.lie_eq_smul_of_mem_rootSpace hy (IsKilling.coroot β.1)).trans
      (by rw [huβ])
  have hFy₀ : ⁅f, y⁆ ≠ 0 := by
    intro hz
    rw [hz, lie_zero] at hEFy
    exact hy₀ ((smul_eq_zero.mp hEFy.symm).resolve_left (by norm_num))
  have hθf : θ f = f :=
    opposite_root_is_compact_of_imaginary_compact b β θ hθ hImag hC f hf
  have hθFy : θ ⁅f, y⁆ = -⁅f, y⁆ := by
    rw [θ.map_lie, hθf, hNC y hy, lie_neg]
  exact root_isImaginary_and_noncompact_of_neg_eigenvector b γ ⁅f, y⁆ hFy hFy₀ θ hθb hθFy

end RootTransport

end Langlands.RealCoveringGroups
