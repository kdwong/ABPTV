import LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.TemperedExponents

/-! # Ordinary temperedness under changes of coordinates and conjugate-linear maps -/

noncomputable section

open RootPairing TauCeti Module

namespace Langlands.RealCoveringGroups

open HarishChandra.Jacquet

variable {ι X Y E V : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {P : RootPairing ι ℝ X Y} {J : Set ι} [Fintype J] {ρM : X}
  {H : Dual ℝ X → End ℂ E} {N : Set (End ℂ E)}
  {H' : Dual ℝ X → End ℂ V} {N' : Set (End ℂ V)}

set_option maxHeartbeats 1100000 in
/-- Transport of the cone condition by a semilinear quotient and an opposition of bases.

Blueprint: unitary_shimura.tempered_transport
-/
theorem HasTemperedExponents.transport (h : HasTemperedExponents P J ρM H N)
    (e : ℂ ≃+* ℂ) (he : ∀ z, (e z).re = z.re) (T : E →ₛₗ[e.toRingHom] V)
    (hs : Function.Surjective T) (D : Dual ℝ X → Dual ℝ X) (hD : Function.Surjective D)
    (π : _root_.Equiv.Perm J) (hr : ∀ y, D y ρM = y ρM)
    (hπ : ∀ y (i : J), D y (P.root (π i)) = y (P.root i))
    (hH : ∀ y v, T (H y v) = H' (D y) (T v))
    (hN : ∀ A ∈ N, ∀ v, T (A v) ∈ power N' 1) : HasTemperedExponents P J ρM H' N' := by
  intro η f hf h₀ hη
  let g : Dual ℂ E :=
    { toFun := fun v ↦ e.symm (f (T v))
      map_add' := fun v w ↦ by rw [map_add,map_add,map_add]
      map_smul' := fun c v ↦ by
        rw [map_smulₛₗ,map_smul,smul_eq_mul,map_mul]
        change e.symm (e c) * e.symm (f (T v)) = c * e.symm (f (T v))
        rw [e.symm_apply_apply] }
  have hg : g ≠ 0 := by
    intro hz
    apply hf
    apply LinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := hs v
    apply e.symm.injective
    change e.symm (f (T x)) = e.symm 0
    rw [map_zero]
    exact LinearMap.congr_fun hz x
  have h₁ : power N 1 ≤ LinearMap.ker g := by
    refine power_le (n := 0) fun A hA v _ ↦ ?_
    change e.symm (f (T (A v))) = 0
    rw [h₀ _ (hN A hA v),map_zero]
  have h₂ (y v) : g (H y v) = e.symm (η (D y)) • g v := by
    change e.symm (f (T (H y v))) = e.symm (η (D y)) * e.symm (f (T v))
    rw [hH,hη,smul_eq_mul,map_mul]
  obtain ⟨c,hc,hc'⟩ := h _ g hg (fun _ hv ↦ h₁ hv) h₂
  refine ⟨fun i ↦ c (π.symm i),fun i ↦ hc _,fun y ↦ ?_⟩
  obtain ⟨x,rfl⟩ := hD y
  have ht : (η (D x)).re = (e.symm (η (D x))).re := by
    simpa only [RingEquiv.apply_symm_apply] using he (e.symm (η (D x)))
  rw [ht,hc',hr]
  congr 1
  refine Fintype.sum_equiv π _ _ fun i ↦ ?_
  simp only [π.symm_apply_apply,hπ]

end Langlands.RealCoveringGroups
