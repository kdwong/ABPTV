import LanglandsLean.RepresentationTheory.HarishChandra.Jets.SymbolLift
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.IsCompactFamily
import LanglandsLean.RepresentationTheory.HarishChandra.Families.AffineInduction

/-! # The scalar symbol of a normalized induction on the compact space -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p l g E V : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {τ : Representation ℂ H E}
  (P : HarishChandraPair K g) (η : Module.Dual ℂ g)
  (σ : ℂ → g →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- The coordinate of the compact orbit, centered at the identity coset.

Blueprint: harish_chandra.compact_symbols
-/
def orbitCoordinate (X : g) (k : K) : ℂ := η (P.adjoint k X) - η X

/-- The centered linear term of the infinitesimal action.

Blueprint: harish_chandra.compact_symbols
-/
def affineSymbol (X : g) : Module.End ℂ V :=
  σ 1 X - σ 0 X - η X • 1

variable {P σ η} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {A : Splitting e p} {ν : ℂ → LieCharacter ℂ l} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  {q : IntertwiningMap (ρ.comp e.i) τ}
  (h : IsCompactFamily P A.j A.r ν (fun _ ↦ d) σ q)
  (hν : ∀ Y, ∃ a : Module.Dual ℂ ℂ, ∀ z, ν z Y - ν 0 Y = a z)
  (hp : ∀ Y, η (A.j Y) = ν 1 (A.r Y) - ν 0 (A.r Y)) (hk : ∀ Z, η (P.embedding Z) = 0)

include h hν hp hk

set_option maxHeartbeats 750000 in
/-- The differential at zero is the first correction to the centered symbol.

Blueprint: harish_chandra.compact_symbols
-/
theorem IsCompactFamily.symbol_lift (X : g) :
    IsSymbolLift (fun z ↦ joint ρ (σ z)) ρ q.toLinearMap (orbitCoordinate P η X)
      (affineSymbol η σ X) (fun _ ↦ σ 0 X) := by
  refine ⟨fun k v ↦ ?_,polynomialOperators.constant _,?_,?_⟩
  · obtain ⟨Y,Z,hz⟩ := A.sum (P.adjoint k X)
    have hd : σ 1 (P.embedding Z) = σ 0 (P.embedding Z) :=
      P.group.differential_unique ((h.compatible 1).2.2 Z) ((h.compatible 0).2.2 Z)
    change q (ρ k (σ 1 X v - σ 0 X v - η X • v)) =
      (η (P.adjoint k X) - η X) • q (ρ k v)
    rw [map_sub (ρ k),map_sub (ρ k),map_smul (ρ k),(h.compatible 1).2.1,
      (h.compatible 0).2.1,hz,map_add (σ 1),map_add (σ 0),hd,LinearMap.add_apply,LinearMap.add_apply,add_sub_add_right_eq_sub,
      map_sub,map_sub,map_smul,h.parabolic,h.parabolic,map_add,hp,hk,add_zero]
    change d (A.r Y) _ + (ν 1 (A.r Y) + halfTrace A.r Y) • q (ρ k v) -
      (d (A.r Y) _ + (ν 0 (A.r Y) + halfTrace A.r Y) • q (ρ k v)) -
      η X • q (ρ k v) = _
    rw [add_sub_add_left_eq_sub,← sub_smul,add_sub_add_right_eq_sub,← sub_smul]
  · exact (polynomialOperators V).add_mem (polynomialOperators.constant _)
      (polynomialOperators.variable_smul _)
  · intro t ht U v hv
    obtain ⟨f,hf⟩ := affine_induction A.j A.r ν d σ h.compatible A.sum
      q.toLinearMap h.separates h.parabolic hν X v
    have he : t • (σ t⁻¹ X v - σ 0 X v) = σ 1 X v - σ 0 X v := by
      rw [hf,hf,← map_smul,smul_eq_mul,mul_inv_cancel₀ ht]
    have heq : (affineSymbol η σ X + t • σ 0 X) v = t • σ t⁻¹ X v - η X • v := by
      change σ 1 X v - σ 0 X v - η X • v + t • σ 0 X v = _
      rw [← he,smul_sub,sub_add_eq_add_sub,sub_add_cancel]
    rw [heq]
    exact U.toSubmodule.sub_mem
      (U.toSubmodule.smul_mem _ (U.apply_mem_toSubmodule (FreeMonoid.of (.inr X)) hv))
      (U.toSubmodule.smul_mem _ hv)

end Langlands.HarishChandra.Parabolic
