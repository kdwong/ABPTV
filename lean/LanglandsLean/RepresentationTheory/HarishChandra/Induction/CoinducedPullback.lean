import Mathlib.Data.Complex.Basic
import Mathlib.RepresentationTheory.Coinduced

/-!
# Surjective pullback of the original equivariant functions

The actual inverse-image subgroup and the pulled-back inducing representation
give the same equivariant functions under a surjective group homomorphism.
The equivalence intertwines right translation on the original coinduced spaces.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

/-- Pullback along a surjective homomorphism identifies the existing coinduced
representation with that from the actual inverse-image inducing subgroup.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_equiv_coinduced_of_surjective
    {E G V : Type*} [Group E] [Group G] [AddCommGroup V] [Module ℂ V]
    (p : E →* G) (hp : Function.Surjective p) (B : Subgroup G)
    (σ : Representation ℂ B V) :
    ∃ e : Representation.Equiv ((Representation.coind B.subtype σ).comp p)
        (Representation.coind (B.comap p).subtype (σ.comp (p.subgroupComap B))),
      ∀ f x, (e f).val x = f.val (p x) := by
  classical
  let D := B.comap p
  let j := p.subgroupComap B
  let F := Representation.coindV B.subtype σ
  let U := Representation.coindV D.subtype (σ.comp j)
  have hu_fiber (u : U) {x y : E} (h : p x = p y) : u.val x = u.val y := by
    let z : D := ⟨x * y⁻¹, by
      change p (x * y⁻¹) ∈ B
      rw [map_mul, map_inv, h, mul_inv_cancel]
      exact B.one_mem⟩
    have hz : j z = 1 := Subtype.ext (by
      change p (x * y⁻¹) = 1
      rw [map_mul, map_inv, h, mul_inv_cancel])
    have he : (z : E) * y = x := by simp [z, mul_assoc]
    have hu := u.property z y
    change u.val ((z : E) * y) = σ (j z) (u.val y) at hu
    simpa only [he, hz, map_one, Module.End.one_apply] using hu
  let L : F →ₗ[ℂ] U :=
    { toFun := fun f ↦ ⟨fun x ↦ f.val (p x), fun b x ↦ by
        change f.val (p ((b : E) * x)) = σ (j b) (f.val (p x))
        rw [map_mul]
        exact f.property (j b) (p x)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hi : Function.Injective L := by
    intro f g h
    apply Subtype.ext
    funext y
    obtain ⟨x, rfl⟩ := hp y
    exact congrArg (fun u : U ↦ u.val x) h
  have hs : Function.Surjective L := by
    intro u
    choose s hs using hp
    let f : F := ⟨fun g ↦ u.val (s g), by
      intro b g
      let eb : D := ⟨s (b : G), by
        change p (s (b : G)) ∈ B
        rw [hs]
        exact b.property⟩
      have heb : j eb = b := Subtype.ext (hs (b : G))
      change u.val (s ((b : G) * g)) = σ b (u.val (s g))
      calc
        _ = u.val ((eb : E) * s g) := hu_fiber u (by
          rw [hs, map_mul]
          change (b : G) * g = p (s (b : G)) * p (s g)
          rw [hs, hs])
        _ = σ b (u.val (s g)) := by
          have hu := u.property eb (s g)
          change u.val ((eb : E) * s g) = σ (j eb) (u.val (s g)) at hu
          simpa only [heb] using hu⟩
    refine ⟨f, ?_⟩
    apply Subtype.ext
    funext x
    change u.val (s (p x)) = u.val x
    exact hu_fiber u (hs (p x))
  let e := LinearEquiv.ofBijective L ⟨hi, hs⟩
  refine ⟨Representation.Equiv.mk e ?_, fun _ _ ↦ rfl⟩
  intro k
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  change f.val (p x * p k) = f.val (p (x * k))
  rw [map_mul]

end Langlands.RealCoveringGroups
