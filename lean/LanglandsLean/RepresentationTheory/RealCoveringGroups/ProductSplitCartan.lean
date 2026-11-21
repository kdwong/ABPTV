import LanglandsLean.RepresentationTheory.RealCoveringGroups.ProductCartanRoots
import Mathlib.LinearAlgebra.Trace

/-! # Splitting Cartans and Killing forms of products -/

noncomputable section

open LieAlgebra LieModule Module

namespace Langlands.RealCoveringGroups

private theorem maxGenEigenspaces_prodMap_eq_top
    {L M : Type*} [AddCommGroup L] [Module ℝ L] [AddCommGroup M] [Module ℝ M]
    (f : End ℝ L) (g : End ℝ M)
    (hf : ⨆ μ, f.maxGenEigenspace μ = ⊤) (hg : ⨆ μ, g.maxGenEigenspace μ = ⊤) :
    ⨆ μ, End.maxGenEigenspace (f.prodMap g) μ = ⊤ := by
  let U := ⨆ μ, End.maxGenEigenspace (f.prodMap g) μ
  let l := LinearMap.inl ℝ L M
  let r := LinearMap.inr ℝ L M
  have hpow (μ : ℝ) (n : ℕ) :
      (f.prodMap g - μ • (1 : End ℝ (L × M))) ^ n =
        ((f - μ • (1 : End ℝ L)) ^ n).prodMap ((g - μ • (1 : End ℝ M)) ^ n) := by
    induction n with
    | zero => simp [LinearMap.prodMap_one]
    | succ n ih =>
      have he : f.prodMap g - μ • (1 : End ℝ (L × M)) =
          (f - μ • (1 : End ℝ L)).prodMap (g - μ • (1 : End ℝ M)) := rfl
      rw [pow_succ, ih, he]
      simpa only [pow_succ] using LinearMap.prodMap_mul
        (f - μ • 1) ((f - μ • 1) ^ n) (g - μ • 1) ((g - μ • 1) ^ n)
  have hl : (⊤ : Submodule ℝ L).map l ≤ U := by
    rw [← hf, Submodule.map_iSup]
    apply iSup_le
    intro μ
    rintro _ ⟨x, hx, rfl⟩
    apply (le_iSup (fun z ↦ End.maxGenEigenspace (f.prodMap g) z) μ)
    obtain ⟨n, hn⟩ := (End.mem_maxGenEigenspace f μ x).mp hx
    refine (End.mem_maxGenEigenspace (f.prodMap g) μ (l x)).mpr ⟨n, ?_⟩
    rw [hpow]
    exact Prod.ext hn (map_zero ((g - μ • 1) ^ n : End ℝ M))
  have hr : (⊤ : Submodule ℝ M).map r ≤ U := by
    rw [← hg, Submodule.map_iSup]
    apply iSup_le
    intro μ
    rintro _ ⟨x, hx, rfl⟩
    apply (le_iSup (fun z ↦ End.maxGenEigenspace (f.prodMap g) z) μ)
    obtain ⟨n, hn⟩ := (End.mem_maxGenEigenspace g μ x).mp hx
    refine (End.mem_maxGenEigenspace (f.prodMap g) μ (r x)).mpr ⟨n, ?_⟩
    rw [hpow]
    exact Prod.ext (map_zero ((f - μ • 1) ^ n : End ℝ L)) hn
  apply top_unique
  rintro ⟨x, y⟩ _
  have h := U.add_mem (hl ⟨x, Submodule.mem_top, rfl⟩) (hr ⟨y, Submodule.mem_top, rfl⟩)
  exact (Prod.ext (add_zero x) (zero_add y) : l x + r y = (x, y)) ▸ h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The two abelian splitting Cartans form an abelian splitting
Cartan in the product Lie algebra.

Blueprint: unitary_shimura.product_cartan_roots
-/
theorem isCartanSubalgebra_and_isTriangularizable_prod
    {L M : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing M] [LieAlgebra ℝ M]
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]
    (A : LieSubalgebra ℝ L) [A.IsCartanSubalgebra] [IsTriangularizable ℝ A L]
    (B : LieSubalgebra ℝ M) [B.IsCartanSubalgebra] [IsTriangularizable ℝ B M]
    (hA : ∀ x y : A, ⁅x.val, y.val⁆ = 0) (hB : ∀ x y : B, ⁅x.val, y.val⁆ = 0) :
    let S := A.comap (LieHom.fst ℝ L M) ⊓ B.comap (LieHom.snd ℝ L M)
    S.IsCartanSubalgebra ∧ IsTriangularizable ℝ S (L × M) ∧
      ∀ x y : S, ⁅x.val, y.val⁆ = 0 := by
  intro S
  have hAb (x y : S) : ⁅x.val, y.val⁆ = 0 :=
    Prod.ext (hA ⟨x.val.1, x.property.1⟩ ⟨y.val.1, y.property.1⟩)
      (hB ⟨x.val.2, x.property.2⟩ ⟨y.val.2, y.property.2⟩)
  have hn : LieRing.IsNilpotent S := by
    apply (LieAlgebra.isNilpotent_iff_forall (R := ℝ) (L := S)).mpr
    intro x
    have h : LieAlgebra.ad ℝ S x = 0 := LinearMap.ext fun y ↦ Subtype.ext (hAb x y)
    rw [h]
    exact IsNilpotent.zero
  refine ⟨⟨hn, le_antisymm ?_ S.le_normalizer⟩, ⟨?_⟩, hAb⟩
  · intro x hx
    have h := (S.mem_normalizer_iff x).mp hx
    have h₁ : x.1 ∈ A.normalizer := (A.mem_normalizer_iff x.1).mpr fun z hz ↦
      (h (z, 0) ⟨hz, B.zero_mem⟩).1
    have h₂ : x.2 ∈ B.normalizer := (B.mem_normalizer_iff x.2).mpr fun z hz ↦
      (h (0, z) ⟨A.zero_mem, hz⟩).2
    rw [LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := A)] at h₁
    rw [LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := B)] at h₂
    exact ⟨h₁, h₂⟩
  · intro x
    let a : A := ⟨x.val.1, x.property.1⟩
    let b : B := ⟨x.val.2, x.property.2⟩
    change ⨆ μ, End.maxGenEigenspace ((toEnd ℝ A L a).prodMap (toEnd ℝ B M b)) μ = ⊤
    exact maxGenEigenspaces_prodMap_eq_top _ _
      (IsTriangularizable.maxGenEigenspace_eq_top a) (IsTriangularizable.maxGenEigenspace_eq_top b)

section KillingForm

variable {L M : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing M] [LieAlgebra ℝ M]
  [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]

private theorem killingForm_prod_apply (x y : L × M) :
    killingForm ℝ (L × M) x y = killingForm ℝ L x.1 y.1 + killingForm ℝ M x.2 y.2 := by
  simp only [killingForm_apply_apply]
  change LinearMap.trace ℝ (L × M)
      ((LieAlgebra.ad ℝ L x.1 ∘ₗ LieAlgebra.ad ℝ L y.1).prodMap
        (LieAlgebra.ad ℝ M x.2 ∘ₗ LieAlgebra.ad ℝ M y.2)) = _
  rw [LinearMap.trace_prodMap']

set_option backward.isDefEq.respectTransparency false in
/-- The product of two Lie algebras with nondegenerate Killing
forms has nondegenerate Killing form.

Blueprint: unitary_shimura.product_cartan_roots
-/
theorem isKilling_prod [IsKilling ℝ L] [IsKilling ℝ M] : IsKilling ℝ (L × M) := by
  refine ⟨(LieSubmodule.toSubmodule_eq_bot _).mp ?_⟩
  change (LieIdeal.toLieSubalgebra ℝ (L × M) (LieIdeal.killingCompl ℝ (L × M) ⊤)).toSubmodule = ⊥
  rw [LieIdeal.coe_killingCompl_top]
  apply le_antisymm ?_ bot_le
  intro x hx
  have h (z : L × M) : killingForm ℝ (L × M) x z = 0 :=
    LinearMap.congr_fun (LinearMap.mem_ker.mp hx) z
  have h₁ : x.1 ∈ LinearMap.ker (killingForm ℝ L) := by
    apply LinearMap.mem_ker.mpr
    ext z
    have hz := h (z, 0)
    rw [killingForm_prod_apply] at hz
    rw [LinearMap.zero_apply]
    simpa only [map_zero, add_zero] using hz
  have h₂ : x.2 ∈ LinearMap.ker (killingForm ℝ M) := by
    apply LinearMap.mem_ker.mpr
    ext z
    have hz := h (0, z)
    rw [killingForm_prod_apply] at hz
    rw [LinearMap.zero_apply]
    simpa only [map_zero, zero_add] using hz
  rw [IsKilling.ker_killingForm_eq_bot] at h₁ h₂
  rw [Submodule.mem_bot] at h₁ h₂ ⊢
  exact Prod.ext h₁ h₂

end KillingForm

end Langlands.RealCoveringGroups
