import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanInvolutionIdeals
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanDecomposition
import LanglandsLean.AlgebraicGroups.RootData.DerivedCartan
import Mathlib.Algebra.Lie.Prod
import Mathlib.LinearAlgebra.Projection

/-!
# The prescribed Cartan and the original complementary ideals

Home node: unitary_shimura.cartan_ideal_decomposition.
The existing complementary-submodule equivalence is bracket preserving.
Its actual projections preserve the given Cartan and split its fixed part.
Draft: verification is deferred until the remaining sources are ready.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

section GeneralField

variable {F L : Type*} [Field F] [CharZero F] [LieRing L]
  [LieAlgebra F L] [FiniteDimensional F L]

private theorem lie_eq_zero_of_disjoint_ideals
    (I J : LieIdeal F L) (hIJ : Disjoint I J) (X : I) (Y : J) :
    ⁅(X : L), (Y : L)⁆ = 0 := by
  apply hIJ.le_bot
  exact ⟨lie_mem_left F L I X Y X.property,
    lie_mem_right F L J X Y Y.property⟩

/-- The existing addition equivalence for actual complementary ideals
is a Lie equivalence, with its original linear map unchanged.

Blueprint: unitary_shimura.cartan_ideal_decomposition
-/
theorem exists_lieEquiv_prod_of_isCompl_ideals
    (I J : LieIdeal F L) (hIJ : IsCompl I.toSubmodule J.toSubmodule) :
    ∃ e : (I × J) ≃ₗ⁅F⁆ L,
      e.toLinearEquiv = Submodule.prodEquivOfIsCompl I.toSubmodule J.toSubmodule hIJ ∧
      ∀ (X : I) (Y : J), e (X, Y) = (X : L) + (Y : L) := by
  let E := Submodule.prodEquivOfIsCompl I.toSubmodule J.toSubmodule hIJ
  have hd : Disjoint I J := LieSubmodule.disjoint_toSubmodule.mp hIJ.disjoint
  let e : (I × J) ≃ₗ⁅F⁆ L :=
    { E with
      map_lie' := by
        intro X Y
        change ((⁅X.1, Y.1⁆ : I) : L) + ((⁅X.2, Y.2⁆ : J) : L) =
          ⁅(X.1 : L) + (X.2 : L), (Y.1 : L) + (Y.2 : L)⁆
        simp only [add_lie, lie_add,
          lie_eq_zero_of_disjoint_ideals I J hd,
          lie_eq_zero_of_disjoint_ideals J I hd.symm, zero_add, add_zero]
        rfl }
  exact ⟨e, rfl, fun _ _ ↦ rfl⟩

variable [LieAlgebra.IsSemisimple F L]
  (b : LieSubalgebra F L) [b.IsCartanSubalgebra]

/-- The original Cartan decomposes in the original complementary ideals;
the projections land in that same Cartan.

Blueprint: unitary_shimura.cartan_ideal_decomposition
-/
theorem exists_mem_cartan_ideals_add
    (I J : LieIdeal F L) (hIJ : IsCompl I.toSubmodule J.toSubmodule)
    (H : L) (hH : H ∈ b) :
    ∃ Y : I, (Y : L) ∈ b ∧ ∃ Z : J, (Z : L) ∈ b ∧ H = (Y : L) + (Z : L) := by
  obtain ⟨e, _, he⟩ := exists_lieEquiv_prod_of_isCompl_ideals I J hIJ
  let p := (LieHom.fst F I J).comp e.symm.toLieHom
  let q := (LieHom.snd F I J).comp e.symm.toLieHom
  have hsum (X : L) : (p X : L) + (q X : L) = X := by
    change ((e.symm X).1 : L) + ((e.symm X).2 : L) = X
    rw [← he, e.apply_symm_apply]
  have hd : Disjoint I J := LieSubmodule.disjoint_toSubmodule.mp hIJ.disjoint
  have hp : (p H : L) ∈ b := by
    have hn : (p H : L) ∈ b.normalizer := by
      apply (b.mem_normalizer_iff (p H : L)).mpr
      intro Y hY
      have hHY : ⁅H, Y⁆ = 0 := congrArg Subtype.val
        (trivial_lie_zero b b (⟨H, hH⟩ : b) (⟨Y, hY⟩ : b))
      rw [← hsum Y, lie_add, lie_eq_zero_of_disjoint_ideals I J hd, add_zero]
      change ((⁅p H, p Y⁆ : I) : L) ∈ b
      rw [← p.map_lie, hHY, map_zero]
      exact b.zero_mem
    rwa [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at hn
  have hq : (q H : L) ∈ b := by
    have heq : (q H : L) = H - (p H : L) := by
      apply eq_sub_iff_add_eq.mpr
      simpa only [add_comm] using hsum H
    rw [heq]
    exact b.sub_mem hH hp
  exact ⟨p H, hp, q H, hq, (hsum H).symm⟩

/-- Each component of the prescribed Cartan is a Cartan in its actual
original ideal, without a new Cartan choice on that ideal.

Blueprint: unitary_shimura.cartan_ideal_decomposition
-/
theorem isCartanSubalgebra_comap_of_complementary_ideal
    (I J : LieIdeal F L) (hIJ : IsCompl I.toSubmodule J.toSubmodule) :
    (b.comap I.incl).IsCartanSubalgebra := by
  let bI := b.comap I.incl
  let f : bI →ₗ⁅F⁆ b :=
    { toFun := fun X ↦ ⟨X.1.1, X.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := fun {_ _} ↦ rfl }
  have hf : Function.Injective f := by
    intro X Y hXY
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun Z : b ↦ (Z : L)) hXY
  have hd : Disjoint I J := LieSubmodule.disjoint_toSubmodule.mp hIJ.disjoint
  refine ⟨hf.lieAlgebra_isNilpotent, le_antisymm ?_ bI.le_normalizer⟩
  intro X hX
  change (X : L) ∈ b
  have hn : (X : L) ∈ b.normalizer := by
    apply (b.mem_normalizer_iff (X : L)).mpr
    intro Y hY
    obtain ⟨YI, hYI, YJ, hYJ, heq⟩ := exists_mem_cartan_ideals_add b I J hIJ Y hY
    have hb := (bI.mem_normalizer_iff X).mp hX YI hYI
    change ((⁅X, YI⁆ : I) : L) ∈ b at hb
    rw [heq, lie_add, lie_eq_zero_of_disjoint_ideals I J hd, add_zero]
    exact hb
  rwa [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at hn

end GeneralField

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [LieAlgebra.IsSemisimple ℝ L] (b : LieSubalgebra ℝ L) [b.IsCartanSubalgebra]

/-- The original fixed part of the prescribed Cartan decomposes under
the same actual complementary-ideal projections.

Blueprint: unitary_shimura.cartan_ideal_decomposition
-/
theorem exists_mem_fixed_cartan_ideals_add
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution θ)
    (I J : LieIdeal ℝ L) (hIJ : IsCompl I.toSubmodule J.toSubmodule)
    (H : L) (hH : H ∈ b) (hfix : θ H = H) :
    ∃ Y : I, (Y : L) ∈ b ∧ θ (Y : L) = (Y : L) ∧
      ∃ Z : J, (Z : L) ∈ b ∧ θ (Z : L) = (Z : L) ∧
        H = (Y : L) + (Z : L) := by
  obtain ⟨Y, hY, Z, hZ, heq⟩ := exists_mem_cartan_ideals_add b I J hIJ H hH
  have hθY : θ (Y : L) ∈ I :=
    (cartanInvolution_mem_ideal_iff θ hθ I Y).mpr Y.property
  have hθZ : θ (Z : L) ∈ J :=
    (cartanInvolution_mem_ideal_iff θ hθ J Z).mpr Z.property
  have hsum : θ (Y : L) + θ (Z : L) = (Y : L) + (Z : L) := by
    rw [← map_add, ← heq, hfix]
  have he : θ (Y : L) - (Y : L) = (Z : L) - θ (Z : L) := by
    apply sub_eq_sub_iff_add_eq_add.mpr
    simpa only [add_comm] using hsum
  have hm : θ (Y : L) - (Y : L) ∈ I.toSubmodule ⊓ J.toSubmodule := by
    refine ⟨I.sub_mem hθY Y.property, ?_⟩
    rw [he]
    exact J.sub_mem Z.property hθZ
  have hYfix : θ (Y : L) = (Y : L) :=
    sub_eq_zero.mp (hIJ.disjoint.le_bot hm)
  have hZfix : θ (Z : L) = (Z : L) := by
    rw [hYfix] at hsum
    exact add_left_cancel hsum
  exact ⟨Y, hY, hYfix, Z, hZ, hZfix, heq⟩

/-- The self-centralizing fixed-part condition holds in each original
ideal with its prescribed intersected Cartan and actual restricted involution.

Blueprint: unitary_shimura.cartan_ideal_decomposition
-/
theorem fixedPart_centralizes_iff_mem_complementary_ideal
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution θ)
    (I J : LieIdeal ℝ L) (hIJ : IsCompl I.toSubmodule J.toSubmodule)
    (hcent : ∀ X : fixedLieSubalgebra θ,
      (∀ Y ∈ b ⊓ fixedLieSubalgebra θ, ⁅(X : L), Y⁆ = 0) ↔ (X : L) ∈ b)
    (X : I) (hX : θ (X : L) = (X : L)) :
    (∀ Y : I, (Y : L) ∈ b → θ (Y : L) = (Y : L) → ⁅X, Y⁆ = 0) ↔
      (X : L) ∈ b := by
  let X₀ : fixedLieSubalgebra θ := ⟨(X : L), (mem_fixedLieSubalgebra θ _).mpr hX⟩
  have hd : Disjoint I J := LieSubmodule.disjoint_toSubmodule.mp hIJ.disjoint
  constructor
  · intro hc
    apply (hcent X₀).mp
    intro Y hY
    obtain ⟨YI, hYI, hYIfix, YJ, hYJ, hYJfix, heq⟩ :=
      exists_mem_fixed_cartan_ideals_add b θ hθ I J hIJ Y hY.1
        ((mem_fixedLieSubalgebra θ Y).mp hY.2)
    have hbr := congrArg Subtype.val (hc YI hYI hYIfix)
    change ⁅(X : L), (YI : L)⁆ = 0 at hbr
    change ⁅(X : L), Y⁆ = 0
    rw [heq, lie_add, hbr, lie_eq_zero_of_disjoint_ideals I J hd, add_zero]
  · intro hx Y hY _
    apply Subtype.ext
    change ⁅(X : L), (Y : L)⁆ = 0
    exact congrArg (fun Z : b ↦ (Z : L))
      (trivial_lie_zero b b (⟨X, hx⟩ : b) (⟨Y, hY⟩ : b))

end Langlands.RealCoveringGroups
