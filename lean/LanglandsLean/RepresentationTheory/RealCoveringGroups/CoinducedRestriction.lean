import Mathlib.Data.Complex.Basic
import Mathlib.RepresentationTheory.Coinduced

/-!
# Restriction of induced functions to a subgroup

If `G = BK`, restriction to `K` identifies the two spaces of equivariant
functions. The inducing group on the compact side is the inverse image
`B.comap K.subtype` inside `K`, namely the intersection with `B`.
The inverse is obtained from the equivariance relation on each factorization.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  (B K : Subgroup G) (σ : Representation ℂ B V)

set_option quotPrecheck false
local notation "M" => B.comap K.subtype
local notation "σM" => σ.comp (K.subtype.subgroupComap B)
local notation "F" => Representation.coindV B.subtype σ
local notation "U" => Representation.coindV (M).subtype σM
local notation "ρ" => (Representation.coind B.subtype σ).comp K.subtype
local notation "τ" => Representation.coind (M).subtype σM

/-- Restriction of equivariant functions to the second subgroup.
The action of the second subgroup is right translation on both sides.

Blueprint: unitary_shimura.smooth_compact_realization
-/
def restrictCoinduced : Representation.IntertwiningMap ρ τ where
  toLinearMap :=
    { toFun := fun f ↦ ⟨fun k ↦ f.val (k : G), fun m k ↦ by
        exact f.property (K.subtype.subgroupComap B m) (k : G)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  isIntertwining' _ := by ext; rfl

@[simp]
theorem restrictCoinduced_apply (f : F) (k : K) :
    (restrictCoinduced B K σ f).val k = f.val (k : G) := rfl

/-- The values on the second subgroup determine the function on the product
of the two subgroups.

Blueprint: unitary_shimura.smooth_compact_realization
-/
theorem restrictCoinduced_injective
    (hBK : ∀ g : G, ∃ b : B, ∃ k : K, (b : G) * (k : G) = g) :
    Function.Injective (restrictCoinduced B K σ) := by
  intro f f' h
  apply Subtype.ext
  funext g
  obtain ⟨b, k, rfl⟩ := hBK g
  change f.val (B.subtype b * (k : G)) = f'.val (B.subtype b * (k : G))
  rw [f.property b k, f'.property b k]
  exact congrArg (σ b) (congrArg (fun a : U ↦ a.val k) h)

private theorem induced_value_eq_of_mul_eq (f : U) (b b' : B) (k k' : K)
    (he : (b : G) * (k : G) = (b' : G) * (k' : G)) :
    σ b (f.val k) = σ b' (f.val k') := by
  have hrel : ((b⁻¹ * b' : B) : G) = ((k * k'⁻¹ : K) : G) := by
    apply mul_right_cancel (b := (k' : G))
    change ((b : G)⁻¹ * (b' : G)) * (k' : G) = ((k : G) * (k' : G)⁻¹) * (k' : G)
    rw [mul_assoc ((b : G)⁻¹), ← he]
    simp [mul_assoc]
  let m : M := ⟨k * k'⁻¹, by
    change ((k * k'⁻¹ : K) : G) ∈ B
    rw [← hrel]
    exact (b⁻¹ * b').property⟩
  have hm : K.subtype.subgroupComap B m = b⁻¹ * b' := Subtype.ext hrel.symm
  have hmk : (m : K) * k' = k := by simp [m]
  calc
    _ = σ b (f.val ((m : K) * k')) := congrArg (fun z : K ↦ σ b (f.val z)) hmk.symm
    _ = σ b (σ (b⁻¹ * b') (f.val k')) := by
      have hf := f.property m k'
      change f.val ((m : K) * k') = σ (K.subtype.subgroupComap B m) (f.val k') at hf
      rw [hf, hm]
    _ = _ := by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]

variable (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)

/-- Given factor maps for the product, the extension of an equivariant
function on the second subgroup is independent of the chosen factorization.

Blueprint: unitary_shimura.smooth_compact_realization
-/
def extendCoinduced (f : U) : F :=
  ⟨fun g ↦ σ (b g) (f.val (k g)), fun p g ↦ by
    have h : (b ((p : G) * g) : G) * (k ((p : G) * g) : G) =
        ((p * b g : B) : G) * (k g : G) := by
      rw [hBK, Subgroup.coe_mul, mul_assoc, hBK]
    exact (induced_value_eq_of_mul_eq B K σ f _ _ _ _ h).trans
      (by rw [map_mul, Module.End.mul_apply])⟩

@[simp]
theorem extendCoinduced_apply (f : U) (g : G) :
    (extendCoinduced B K σ b k hBK f).val g = σ (b g) (f.val (k g)) := rfl

/-- Extension followed by restriction recovers the original function.

Blueprint: unitary_shimura.smooth_compact_realization
-/
theorem restrictCoinduced_extendCoinduced (f : U) :
    restrictCoinduced B K σ (extendCoinduced B K σ b k hBK f) = f := by
  apply Subtype.ext
  funext u
  change σ (b (u : G)) (f.val (k (u : G))) = f.val u
  have h : (b (u : G) : G) * (k (u : G) : G) = ((1 : B) : G) * (u : G) := by
    simpa using hBK (u : G)
  simpa using induced_value_eq_of_mul_eq B K σ f _ 1 _ u h

end Langlands.RealCoveringGroups
