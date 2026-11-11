module

public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-! The vector-valued chain rule, obtained directly from the existing Mathlib manifold chain rule and its canonical vector-space tangent identification. -/

public section
open scoped Manifold

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners 𝕜 E H} {I' : ModelWithCorners 𝕜 E' H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N]
  {f : N → M} {g : M → F}

theorem mvfderiv_comp_apply (x : N)
    (hg : MDifferentiableAt I 𝓘(𝕜, F) g (f x))
    (hf : MDifferentiableAt I' I f x) (v : TangentSpace I' x) :
    mvfderiv I' (g ∘ f) x v =
      mvfderiv I g (f x) (mfderiv I' I f x v) := by
  have h := mfderiv_comp_apply (I := I') (I' := I) (I'' := 𝓘(𝕜, F)) x hg hf v
  change @Eq F (mfderiv I' 𝓘(𝕜, F) (g ∘ f) x v)
    (mfderiv I 𝓘(𝕜, F) g (f x) (mfderiv I' I f x v)) at h
  simp only [mvfderiv_apply_eq_mfderiv_apply]
  convert! h using 1

end TauCeti
