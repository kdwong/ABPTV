import LanglandsLean.RepresentationTheory.HarishChandra.Families.GenericFibre
import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.RegularFunctions
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Descent of regular functions on the compact group -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Orbit

variable {K : Type*} [Group K] {G : ComplexAffineGroup K}
  {A : Subalgebra ℂ (K → ℂ)} (ha : ∀ f ∈ A, G.Regular f)
  {p : Ideal A} (hp : p ∈ minimalPrimes A)

include ha hp

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
/-- A regular function constant on the fibres admits a denominator
avoiding any given minimal prime.

Blueprint: harish_chandra.orbit_denominator
-/
theorem function_denominator {f : K → ℂ} (hf : G.Regular f)
    (he : ∀ x y : K, (∀ a ∈ A, a x = a y) → f x = f y) :
    ∃ d : A, d ∉ p ∧ d.val * f ∈ A := by
  have := G.finiteType
  have : IsReduced G.Coord := ⟨fun a hn ↦ G.separates fun k ↦ by
    rw [map_zero]; exact (hn.map (G.point k)).eq_zero⟩
  let φ : G.Coord →ₐ[ℂ] (K → ℂ) :=
    { toFun := fun a k ↦ G.point k a
      map_zero' := funext fun k ↦ map_zero (G.point k)
      map_one' := funext fun k ↦ map_one (G.point k)
      map_add' := fun a b ↦ funext fun k ↦ map_add (G.point k) a b
      map_mul' := fun a b ↦ funext fun k ↦ map_mul (G.point k) a b
      commutes' := fun c ↦ funext fun k ↦ (G.point k).commutes c }
  let B := A.comap φ
  let i : B →ₐ[ℂ] A := (φ.comp B.val).codRestrict A (fun b ↦ b.property)
  have hs : Function.Surjective i.toRingHom := by
    intro a
    obtain ⟨b,hb⟩ := ha a.val a.property
    have hh : φ b = a.val := funext hb
    exact ⟨⟨b,show φ b ∈ A from hh.symm ▸ a.property⟩,Subtype.ext hh⟩
  have hi : Function.Injective i.toRingHom := by
    intro b c h
    exact Subtype.ext (G.separates fun k ↦ congrFun (congrArg Subtype.val h) k)
  let q := p.comap i.toRingHom
  have hq : q ∈ minimalPrimes B := by
    have h := Ideal.minimalPrimes_comap_of_surjective (I := ⊥) hs hp
    rw [← RingHom.ker_eq_comap_bot,(RingHom.injective_iff_ker_eq_bot _).mp hi] at h
    exact h
  have := hq.isPrime
  obtain ⟨v,hv⟩ := hf
  have hφ : φ v = f := funext hv
  have h₀ (u w : G.Coord →ₐ[ℂ] ℂ) (h : ∀ a ∈ B, u a = w a) : u v = w v := by
    obtain ⟨x,rfl⟩ := G.point.surjective u
    obtain ⟨y,rfl⟩ := G.point.surjective w
    rw [hv,hv]
    refine he x y fun a hA ↦ ?_
    obtain ⟨b,hb⟩ := ha a hA
    have hh : φ b = a := funext hb
    exact (hb x).symm.trans ((h b (show φ b ∈ A from hh.symm ▸ hA)).trans (hb y))
  obtain ⟨b,hb,hm⟩ := denominator B q hq v h₀
  refine ⟨i b,hb,?_⟩
  change φ (b.val * v) ∈ A at hm
  rw [map_mul,hφ] at hm
  exact hm

/-- Finitely many functions have a common denominator on the same component.

Blueprint: harish_chandra.orbit_denominator
-/
theorem finite_denominator (s : Finset (K → ℂ)) (h : ∀ f ∈ s, G.Regular f ∧
    ∀ x y : K, (∀ a ∈ A, a x = a y) → f x = f y) :
    ∃ d : A, d ∉ p ∧ ∀ f ∈ Submodule.span ℂ (s : Set (K → ℂ)), d.val * f ∈ A := by
  classical
  have h' : ∃ d : A, d ∉ p ∧ ∀ f ∈ s, d.val * f ∈ A := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,hp.isPrime.one_notMem,by simp⟩
    | @insert f s _ ih =>
      obtain ⟨a,ha',h₁⟩ := ih fun v hv ↦ h v (Finset.mem_insert_of_mem hv)
      obtain ⟨hr,he⟩ := h f (Finset.mem_insert_self _ _)
      obtain ⟨b,hb,h₂⟩ := function_denominator ha hp hr he
      refine ⟨a*b,fun h ↦ (hp.isPrime.mem_or_mem h).elim ha' hb,fun g hg ↦ ?_⟩
      change a.val * b.val * g ∈ A
      rcases Finset.mem_insert.mp hg with rfl|hg
      · rw [mul_assoc]
        exact A.mul_mem a.property h₂
      · rw [mul_comm a.val,mul_assoc]
        exact A.mul_mem b.property (h₁ g hg)
  obtain ⟨d,hd,h₀⟩ := h'
  refine ⟨d,hd,fun f hf ↦ ?_⟩
  induction hf using Submodule.span_induction with
  | mem g hg => exact h₀ g hg
  | zero => rw [mul_zero]; exact A.zero_mem
  | add a b _ _ ha hb => rw [mul_add]; exact A.add_mem ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact A.smul_mem ha c

end Langlands.HarishChandra.Orbit
