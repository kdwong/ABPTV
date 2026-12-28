import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactSpectralTest
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactEigenAverage

/-! # Finite compact spectrum from a real form -/

noncomputable section

open Langlands.RealCoveringGroups Module
open scoped Classical

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

universe v

variable {K g ι : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [Fintype ι]
variable {P : HarishChandraPair K g} {z : ι → P.group.Lie}
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Z₀" => (fun i ↦ σ (P.embedding (z i)))


variable (M : CompactRealForm P.group z)
include M in
/-- Bounded spectral intervals are finite dimensional, with no integral span assumption.

Blueprint: harish_chandra.real_finite_sublevel
-/
theorem CompactRealForm.finite_sublevel (h : IsGKModule P ρ σ)
    (ho : ∀ k : K, ∃ U : ι → ι → ℂ,
      (∀ j l, (∑ i, U i j * U i l) = if j = l then 1 else 0) ∧
      ∀ i, P.adjoint k (P.embedding (z i)) = ∑ j, U i j • P.embedding (z j))
    {E : Type*} [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E]
    (q : V →ₗ[ℂ] E) (hq : ∀ v, (∀ k, q (ρ k v) = 0) → v = 0) (b : ℝ) :
    Module.Finite ℂ (Casimir.sublevel Z₀ b) :=
  Casimir.compact_spectral_test (M.compact_form ho) h b q hq
    (Casimir.compact_eigen_average M h b)

end Langlands.HarishChandra.Jacquet
