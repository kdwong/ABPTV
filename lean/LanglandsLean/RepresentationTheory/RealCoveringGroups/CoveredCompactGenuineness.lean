import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralDoubleCover
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.QuotientRepresentationIrreducibility

/-! Genuineness under restriction to the finite Cartan. -/

noncomputable section
open Representation RealCoveringGroup
open scoped MonoidAlgebra

namespace Langlands.RealCoveringGroups

local notation "i[" A "," K "]" => Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)

set_option backward.isDefEq.respectTransparency false in
/-- If an irreducible compact type contains a genuine Cartan type, the
compact type itself is genuine. -/
theorem compact_isGenuine_of_cartan_embedding
    {G E V F : Type*} [Group G] [Group E]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup F] [Module ℂ F]
    (C : AlgebraicDoubleCover G E) (A K : Subgroup G)
    (μ : Representation ℂ (C.preimage K) V) [Representation.IsIrreducible μ]
    (δ : Representation ℂ (C.preimage (A ⊓ K)) F) [Representation.IsIrreducible δ]
    (hδ : (preimageCover C (A ⊓ K)).IsGenuine δ)
    (f : IntertwiningMap δ (μ.comp i[C.preimage A,C.preimage K])) (hf : Function.Injective f) :
    (preimageCover C K).IsGenuine μ := by
  let D := preimageCover C K
  let T : IntertwiningMap μ μ :=
    ⟨μ D.z + 1, fun g ↦ by
      have h : μ D.z * μ g = μ g * μ D.z := by
        rw [← map_mul, ← map_mul, D.z_central]
      change (μ D.z + 1) * μ g = μ g * (μ D.z + 1)
      rw [add_mul, mul_add, one_mul, mul_one, h]⟩
  letI : Nontrivial (Representation.asModule δ) :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ (C.preimage (A ⊓ K))) (Representation.asModule δ)
  letI : Nontrivial F := (Representation.asModuleEquiv δ).symm.toEquiv.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : F)
  have hz : f (δ (preimageCover C (A ⊓ K)).z x) = μ D.z (f x) :=
    f.isIntertwining δ (μ.comp i[C.preimage A,C.preimage K])
      (preimageCover C (A ⊓ K)).z x
  rw [hδ x, map_neg] at hz
  have hTx : T (f x) = 0 := by
    change μ D.z (f x) + f x = 0
    rw [← hz, neg_add_cancel]
  have hzero : T (f 0) = 0 := by rw [map_zero, map_zero]
  have hT : T = 0 := (Representation.IsIrreducible.injective_or_eq_zero T).resolve_left (fun h ↦
    hx (hf (h (hTx.trans hzero.symm))))
  intro v
  exact eq_neg_of_add_eq_zero_left (DFunLike.congr_fun hT v)

end Langlands.RealCoveringGroups
