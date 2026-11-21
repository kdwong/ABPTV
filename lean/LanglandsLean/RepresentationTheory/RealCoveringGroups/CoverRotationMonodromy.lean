import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneRotationLift
import Mathlib.Analysis.Convex.PathConnected

/-! # Monodromy of projected rank-one rotations -/

noncomputable section

open RealCoveringGroup Topology unitInterval

namespace Langlands.RealCoveringGroups

variable {G E : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]

/-- The image of a full matrix rotation under a continuous homomorphism
from `SL(2, ℝ)`, based at the identity. -/
def rankOneRotationLoop (f : RealSL 2 →* G) (hf : Continuous f) : Path (1 : G) 1 :=
  (((Path.segment (0 : ℝ) (2 * Real.pi)).map continuous_sl2Rotation).cast
    sl2Rotation_zero.symm sl2Rotation_two_pi.symm |>.map hf).cast f.map_one.symm f.map_one.symm

/-- A lifted full rotation ends at the square of the lifted half rotation. -/
theorem liftPath_rankOneRotationLoop_eq_sq
    (C : AlgebraicDoubleCover G E) (hp : IsCoveringMap (C.proj : E → G))
    (f : RealSL 2 →* G) (hf : Continuous f)
    (r : ℝ → E) (hr : Continuous r) (hr0 : r 0 = 1)
    (hradd : ∀ s t, r (s + t) = r s * r t)
    (hproj : ∀ t, C.proj (r t) = f (sl2Rotation t)) :
    let γ := rankOneRotationLoop f hf
    hp.liftPath γ 1 (γ.source.trans C.proj.map_one.symm) 1 = (r Real.pi) ^ 2 := by
  let γ := rankOneRotationLoop f hf
  let s := Path.segment (0 : ℝ) (2 * Real.pi)
  let R : C(I, E) := ⟨r ∘ s, hr.comp s.continuous⟩
  have hR : R = hp.liftPath γ 1 (γ.source.trans C.proj.map_one.symm) := by
    apply (hp.eq_liftPath_iff' _).mpr
    refine ⟨funext fun t ↦ hproj (s t), ?_⟩
    change r (s 0) = 1
    rw [s.source, hr0]
  change hp.liftPath γ 1 (γ.source.trans C.proj.map_one.symm) 1 = (r Real.pi) ^ 2
  rw [← hR]
  change r (s 1) = (r Real.pi) ^ 2
  rw [s.target, two_mul, hradd, pow_two]

end Langlands.RealCoveringGroups
