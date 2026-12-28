import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.DeterminantCoefficients
import LanglandsLean.RepresentationTheory.HarishChandra.Families.PolynomialSections

/-! # Compression of a generically conjugate pair to a finite summand -/

noncomputable section

open Module

namespace Langlands.HarishChandra

variable {Ω U V : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
  [AddCommGroup V] [Module ℂ V]
  {R : Subalgebra ℂ (Ω → ℂ)} {S : Set Ω} {x : Ω} {A B : Ω → End ℂ V}

/-- The generic equivalence need only commute with the projection.
Neither an equivalence at the special parameter nor a limit is required.

Blueprint: harish_chandra.compressed_transfer
-/
theorem compressed_transfer
    (hd : ∀ f : Ω → ℂ, f ∈ R → (∀ z ∈ S, f z = 0) → f x = 0)
    (ha : PreservesSections R A) (hb : PreservesSections R B)
    (j : U →ₗ[ℂ] V) (p : V →ₗ[ℂ] U) (hp : ∀ u, p (j u) = u)
    (he : ∀ z ∈ S, ∃ T : V ≃ₗ[ℂ] V, (∀ v, T (A z v) = B z (T v)) ∧
      ∀ v, T (j (p v)) = j (p (T v)))
    (hx : ∀ v, A x (j v) = j v) : Function.Surjective (p.comp ((B x).comp j)) := by
  refine specialized_surjective (A := fun z ↦ p.comp ((A z).comp j))
    (B := fun z ↦ p.comp ((B z).comp j)) hd
    (fun u f ↦ ha.coefficients (j u) (f.comp p)) (fun u f ↦ hb.coefficients (j u) (f.comp p))
    ?_ (fun u ↦ by simp only [LinearMap.comp_apply,hx,hp])
  intro z hz
  obtain ⟨T,hT,hc⟩ := he z hz
  let L := p.comp (T.toLinearMap.comp j)
  have hl (u) : j (L u) = T (j u) := (hc (j u)).symm.trans (by rw [hp])
  have hi : Function.Injective L := by
    intro v w h
    apply Function.LeftInverse.injective (show Function.LeftInverse p j from hp)
    exact T.injective ((hl v).symm.trans ((congrArg j h).trans (hl w)))
  refine ⟨LinearEquiv.ofBijective L ⟨hi,LinearMap.surjective_of_injective hi⟩,fun u ↦ ?_⟩
  change p (T (j (p (A z (j u))))) = p (B z (j (L u)))
  rw [hc,hp,hT,hl]

end Langlands.HarishChandra
