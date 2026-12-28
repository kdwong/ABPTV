import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.CotangentGenerators

/-! # A tangent criterion in terms of linear coordinates -/

noncomputable section

namespace Langlands.HarishChandra.Orbit

variable {ι K V : Type*} [AddCommGroup V] [Module ℂ V]
  (R : V →ₗ[ℂ] K → ℂ) (u : coordinateRing R →ₐ[ℂ] ℂ)
  (D : ι → Module.End ℂ (coordinateRing R))

/-- It suffices to test the infinitesimal orbit on the coordinates.

Blueprint: harish_chandra.coordinate_tangent
-/
theorem coordinate_tangent
    (hd : ∀ Z x y, D Z (x*y) = D Z x * y + x * D Z y)
    (ht : ∀ X, (∀ Z, u (D Z (coordinateMap R X)) = 0) →
      centered R u X ∈ second (centered R u))
    (a : coordinateRing R) (ha : a ∈ RingHom.ker u) (h : ∀ Z, u (D Z a) = 0) :
    a ∈ RingHom.ker u ^ 2 := by
  obtain ⟨X,hX⟩ := cotangent_generators R u a ha
  have hd' (Z : ι) (f : coordinateRing R) (hf : f ∈ RingHom.ker u ^ 2) :
      u (D Z f) = 0 := by
    rw [pow_two] at hf
    refine Submodule.mul_induction_on hf (fun x hx y hy ↦ ?_) (fun x y hx hy ↦ ?_)
    · rw [hd,map_add,map_mul,map_mul,RingHom.mem_ker.mp hx,RingHom.mem_ker.mp hy,
        mul_zero,zero_mul,zero_add]
    · rw [map_add,map_add,hx,hy,zero_add]
  have hx (Z) : u (D Z (coordinateMap R X)) = 0 := by
    have ho := hd Z 1 1
    rw [one_mul,mul_one,one_mul] at ho
    have hz : D Z 1 = 0 := (add_left_cancel (ho.symm.trans (add_zero _).symm))
    have hc (z : ℂ) : D Z (algebraMap ℂ (coordinateRing R) z) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one,map_smul,hz,smul_zero]
    have he := hd' Z _ hX
    rw [map_sub (D Z),map_sub (D Z),hc,sub_zero,map_sub,h,zero_sub,neg_eq_zero] at he
    exact he
  obtain ⟨g,hg,he⟩ := second_at_point R u (ht X hx)
  have he' : g = coordinateMap R X - algebraMap ℂ (coordinateRing R)
      (u (coordinateMap R X)) := Subtype.ext he
  have hh := (RingHom.ker u ^ 2 : Ideal (coordinateRing R)).add_mem hX
    (show g ∈ RingHom.ker u ^ 2 from hg)
  rw [he',sub_add_cancel] at hh
  exact hh

end Langlands.HarishChandra.Orbit
