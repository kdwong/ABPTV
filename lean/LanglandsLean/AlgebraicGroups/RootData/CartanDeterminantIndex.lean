import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.RingTheory.RootsOfUnity.Basic
import TauCeti.LinearAlgebra.RootSystem.DynkinType

/-! # The index bound from an integral pairing matrix -/

noncomputable section

namespace Langlands.RootData

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup X] [Module ℤ X]

/-- Suppose the integral pairing map is injective, and its composite with
the simple-root map has nonzero determinant. Then the quotient by the
simple roots is finite of order at most the absolute determinant.

Blueprint: root_data.cartan_determinant_index
-/
theorem finite_quotient_range_and_card_le_of_comp_eq_toLin
    (a : (ι → ℤ) →ₗ[ℤ] X) (p : X →ₗ[ℤ] (ι → ℤ))
    (hp : Function.Injective p) (M : Matrix ι ι ℤ)
    (hM : p.comp a = M.toLin') (hd : M.det ≠ 0) :
    Finite (X ⧸ LinearMap.range a) ∧
      Nat.card (X ⧸ LinearMap.range a) ≤ M.det.natAbs := by
  let f := p.comp a
  let L := LinearMap.range a
  let N := LinearMap.range f
  have hcomap : N.comap p = L := by
    ext x
    change (∃ y, p (a y) = p x) ↔ ∃ y, a y = x
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, hp hy⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, rfl⟩
  let q := L.mapQ N p hcomap.ge
  have hq : Function.Injective q := by
    intro x y he
    obtain ⟨x, rfl⟩ := L.mkQ_surjective x
    obtain ⟨y, rfl⟩ := L.mkQ_surjective y
    change (Submodule.Quotient.mk (p x) : (ι → ℤ) ⧸ N) =
      Submodule.Quotient.mk (p y) at he
    apply (Submodule.Quotient.eq (p := L)).mpr
    rw [← hcomap]
    change p (x - y) ∈ N
    rw [map_sub]
    exact (Submodule.Quotient.eq (p := N)).mp he
  have hf : Function.Injective f := by
    change Function.Injective (p.comp a)
    rw [hM]
    exact Matrix.mulVec_injective_of_det_ne_zero hd
  let e := LinearEquiv.ofInjective f hf
  have he : N.subtype.comp (AddMonoidHom.toIntLinearMap (e.toAddEquiv : (ι → ℤ) →+ N)) =
      f := by
    ext x i
    rfl
  have hc : Nat.card ((ι → ℤ) ⧸ N) = M.det.natAbs := by
    rw [← Submodule.natAbs_det_equiv N e.toAddEquiv, he, show f = M.toLin' from hM,
      LinearMap.det_toLin']
  let : Finite ((ι → ℤ) ⧸ N) :=
    Nat.finite_of_card_ne_zero (hc.symm ▸ Int.natAbs_ne_zero.mpr hd)
  exact ⟨Finite.of_injective q hq, (Nat.card_le_card_of_injective q hq).trans_eq hc⟩

/-- A family of distinct multiplicative characters trivial on a submodule
of index at most two is finite of order at most that index.

Blueprint: root_data.cartan_determinant_index
-/
theorem finite_and_card_le_of_trivial_on_range
    {k P : Type*} [Field k] (L : Submodule ℤ X) [Finite (X ⧸ L)]
    (hcard : Nat.card (X ⧸ L) ≤ 2)
    (f : P → (Multiplicative X →* kˣ)) (hf : Function.Injective f)
    (hL : ∀ x : P, ∀ m ∈ L, f x (Multiplicative.ofAdd m) = 1) :
    Finite P ∧ Nat.card P ≤ Nat.card (X ⧸ L) := by
  have hp : 0 < Nat.card (X ⧸ L) := Nat.card_pos
  have hd : Nat.card (X ⧸ L) ∣ 2 := by
    have h : Nat.card (X ⧸ L) = 1 ∨ Nat.card (X ⧸ L) = 2 := by omega
    rcases h with h | h <;> simp [h]
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : IsCyclic (Multiplicative (X ⧸ L)) := isCyclic_of_card_dvd_prime hd
  let a (x : P) : X ⧸ L →+ Additive kˣ :=
    QuotientAddGroup.lift L.toAddSubgroup (AddMonoidHom.toMultiplicativeLeft.symm (f x))
      (fun m hm ↦ hL x m hm)
  let g (x : P) := (a x).toMultiplicativeLeft
  have hg : Function.Injective g := by
    intro x y he
    apply hf
    apply MonoidHom.ext
    intro m
    exact DFunLike.congr_fun he (Multiplicative.ofAdd (L.mkQ m.toAdd))
  let n := Nat.card (X ⧸ L)
  let : NeZero n := ⟨hp.ne'⟩
  obtain ⟨e⟩ := IsCyclic.monoidHom_mulEquiv_rootsOfUnity
    (Multiplicative (X ⧸ L)) kˣ
  let u := (rootsOfUnityUnitsMulEquiv k n).toEquiv ∘ e ∘ g
  have hu : Function.Injective u :=
    (rootsOfUnityUnitsMulEquiv k n).injective.comp (e.injective.comp hg)
  exact ⟨Finite.of_injective u hu,
    (Nat.card_le_card_of_injective u hu).trans (card_rootsOfUnity k n)⟩

/-- Simultaneous relabelling of the two simple-root indices preserves the
determinant of the Cartan matrix.

Blueprint: root_data.cartan_determinant_index
-/
theorem det_cartanMatrix_eq_of_hasCartanType
    {J R U V : Type*} [CommRing R] [AddCommGroup U] [Module R U]
    [AddCommGroup V] [Module R V] (Q : RootPairing J R U V) [Q.IsCrystallographic]
    (b : Q.Base) [DecidableEq b.support] (t : TauCeti.DynkinType)
    (h : TauCeti.HasCartanType Q b t) :
    b.cartanMatrix.det = t.cartanMatrix.det := by
  obtain ⟨e, he⟩ := (TauCeti.hasCartanType_iff b t).mp h
  have hm : b.cartanMatrix = Matrix.reindex e.symm e.symm t.cartanMatrix := by
    ext i j
    simpa using he i j
  rw [hm, Matrix.det_reindex_self]

end Langlands.RootData
