import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.DetectSubmodules
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.PowerMorphism
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Admissible

/-! # A single truncation reflects the order on submodules -/

noncomputable section

open LieAlgebra Module Polynomial Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g u V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u] [AddCommGroup V] [Module ℂ V]
  {P : HarishChandraPair K g} [HasCentralRadical ℂ g]
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  {i : u →ₗ⁅ℂ⁆ g} {a : Submodule ℂ g} {H : g} {B : Finset g}
  {b c : ℝ} (hI : Osborne.IsIwasawa P i a H B)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable [Module.Finite ℂ u] [LieModule.IsNilpotent u u]
  (hb : HasBoundedExponents ρ σ i H b c)
  (h : IsGKModule P ρ σ) (ha : P.group.FiniteMultiplicities ρ)
  {d : ℕ} (hd : c < b + d)

include hI hb h ha hd

set_option maxHeartbeats 1200000 in
/-- Containment after projection to a single sufficiently high truncation
is equivalent to containment of pair submodules.

Blueprint: harish_chandra.truncation_order
-/
theorem HasBoundedExponents.truncation_le_iff (U C : Subrepresentation (joint ρ σ)) :
    U.toSubmodule.map (power (σ '' (B : Set g)) d).mkQ ≤
      C.toSubmodule.map (power (σ '' (B : Set g)) d).mkQ ↔ U ≤ C := by
  refine ⟨fun he ↦ ?_,fun hs ↦ Submodule.map_mono hs⟩
  let M := GK.quotient (X := ofActions h) C
  let q : Hom ρ σ M.compact M.differential :=
    mkHom C.toSubmodule.mkQ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hq : Function.Surjective q := C.toSubmodule.mkQ_surjective
  have hf := ha.of_surjective (h.1.semisimple P.reductive) (Hom.group q) hq
  let L : Subrepresentation (joint M.compact M.differential) :=
    ⟨U.toSubmodule.map q.toLinearMap,fun m ↦ by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨_,U.apply_mem_toSubmodule m hx,q.isIntertwining _ _ m x⟩⟩
  have hC (w : V) (hw : w ∈ C.toSubmodule) : q w = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hw
  have hz := (hb.quotient q hq).detect hI M.compatible hf hd L
    (truncated_image_le q B hC he)
  intro v hv
  have hv' : q v ∈ L := ⟨v,hv,rfl⟩
  rw [hz] at hv'
  exact (Submodule.Quotient.mk_eq_zero C.toSubmodule).mp hv'

/-- In particular a strict chain remains strict after truncation.

Blueprint: harish_chandra.truncation_order
-/
theorem HasBoundedExponents.truncation_strict :
    StrictMono (fun U : Subrepresentation (joint ρ σ) ↦
      U.toSubmodule.map (power (σ '' (B : Set g)) d).mkQ) := by
  intro U C hlt
  exact ⟨(hb.truncation_le_iff hI h ha hd U C).mpr hlt.le,
    fun h₀ ↦ hlt.not_ge ((hb.truncation_le_iff hI h ha hd C U).mp h₀)⟩

end Langlands.HarishChandra.Jacquet
