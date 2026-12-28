import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.CompactRootAdjoint

/-! # The Killing-form identification intertwines root reflections

The parameter reflection representation and the Cartan coreflection
representation agree through the actual restricted Killing form, with
no equality of root lengths assumed. This belongs to task 11.
-/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- The restricted Killing form identifies the Cartan coreflection
with the reflection on its actual dual parameter space. -/
theorem cartanEquivDual_intertwines_reflection
    {𝕜 L : Type*} [RCLike 𝕜] [LieRing L] [LieAlgebra 𝕜 L]
    [FiniteDimensional 𝕜 L] [IsKilling 𝕜 L]
    (a : LieSubalgebra 𝕜 L) [a.IsCartanSubalgebra] [IsTriangularizable 𝕜 a L]
    (β : a.root) (H : a) :
    IsKilling.cartanEquivDual a ((IsKilling.rootSystem a).coreflection β H) =
      (IsKilling.rootSystem a).reflection β (IsKilling.cartanEquivDual a H) := by
  let E := IsKilling.cartanEquivDual a
  let C : a := IsKilling.coroot β.1
  let k : 𝕜 := 2 * (β.1 ((IsKilling.cartanEquivDual a).symm β.1))⁻¹
  have hC (X : a) : traceForm 𝕜 a L C X = k * β.1 X := by
    simpa [C, k, nsmul_eq_mul, smul_eq_mul, mul_assoc] using
      IsKilling.traceForm_coroot β.1 X
  have hsym : traceForm 𝕜 a L H C = traceForm 𝕜 a L C H := traceForm_comm 𝕜 a L H C
  rw [RootPairing.coreflection_apply, RootPairing.reflection_apply]
  change E (H - β.1 H • C) = E H - (E H) C • (β.1 : a →ₗ[𝕜] 𝕜)
  ext X
  change traceForm 𝕜 a L (H - β.1 H • C) X =
    traceForm 𝕜 a L H X - traceForm 𝕜 a L H C * β.1 X
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hsym, hC, hC]
  simp only [smul_eq_mul]
  ring

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.cartanEquivDual_intertwines_reflection
