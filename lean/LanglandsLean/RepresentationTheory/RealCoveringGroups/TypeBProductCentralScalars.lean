import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralDoubleCover
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The factor scalars forced by genuine Cartan occurrence in the compact product. -/

noncomputable section

open Module Representation RealCoveringGroup
open scoped TensorProduct MonoidAlgebra

namespace Langlands.RealCoveringGroups

set_option Elab.async false

local instance occurrenceTensorGroup (V W : Type*)
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] :
    AddCommGroup (V ⊗[ℂ] W) := TensorProduct.addCommGroup

variable {K L H V W Z : Type*} [Group K] [Group L] [Group H]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Z] [Module ℂ Z]

/-- A central element acting trivially on an occurring Cartan type acts
trivially on the irreducible left tensor factor. -/
theorem left_factor_scalar_one_of_cartan_intertwiner
    [FiniteDimensional ℂ V] (ρ : Representation ℂ K V) [IsIrreducible ρ]
    (σ : Representation ℂ L W) (δ : Representation ℂ H Z)
    (i : H →* K × L) (z : K) (hz : z ∈ Subgroup.center K)
    (m : H) (hm : i m = (z, 1)) (hδ : δ m = 1)
    (f : IntertwiningMap
      ((Representation.tprod (ρ.comp (MonoidHom.fst K L))
        (σ.comp (MonoidHom.snd K L))).comp i) δ) (hf : f ≠ 0) :
    ρ z = 1 := by
  classical
  let T : IntertwiningMap ρ ρ := IntertwiningMap.centralMul ρ z hz
  obtain ⟨a, ha⟩ :=
    Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.2 T
  have hscalar : ρ z = a • (1 : Module.End ℂ V) :=
    (congrArg Representation.IntertwiningMap.toLinearMap ha).symm
  let π : Representation ℂ (K × L) (V ⊗[ℂ] W) :=
    Representation.tprod (ρ.comp (MonoidHom.fst K L)) (σ.comp (MonoidHom.snd K L))
  have hπ : π (z, 1) = a • (1 : Module.End ℂ (V ⊗[ℂ] W)) := by
    apply TensorProduct.ext'
    intro v w
    change ρ z v ⊗ₜ[ℂ] σ 1 w = a • (v ⊗ₜ[ℂ] w)
    rw [hscalar, LinearMap.smul_apply, Module.End.one_apply, map_one, Module.End.one_apply]
    exact TensorProduct.smul_tmul' a v w
  have hne : ∃ v, f v ≠ 0 := by
    by_contra h
    push_neg at h
    apply hf
    apply IntertwiningMap.ext
    exact LinearMap.ext h
  obtain ⟨v, hv⟩ := hne
  have h := f.isIntertwining (π.comp i) δ m v
  change f (π (i m) v) = δ m (f v) at h
  rw [hm, hπ, hδ, LinearMap.smul_apply, Module.End.one_apply,
    Module.End.one_apply, map_smul] at h
  have ha1 : a = 1 := smul_left_injective ℂ hv (by simpa only [one_smul] using h)
  simpa only [ha1, one_smul] using hscalar

/-- A negative diagonal scalar and a trivial left scalar force a negative
right scalar on the actual right factor. -/
theorem right_factor_scalar_neg_one_of_diagonal [Nontrivial V]
    (ρ : Representation ℂ K V) (σ : Representation ℂ L W) (z : K) (w : L)
    (hz : ρ z = 1)
    (hdiag : (Representation.tprod (ρ.comp (MonoidHom.fst K L))
      (σ.comp (MonoidHom.snd K L))) (z, w) = -1) :
    σ w = -1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨a, ha⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  apply LinearMap.ext
  intro x
  change σ w x = -x
  have h := LinearMap.congr_fun hdiag (v ⊗ₜ[ℂ] x)
  change ρ z v ⊗ₜ[ℂ] σ w x = -(v ⊗ₜ[ℂ] x) at h
  rw [hz, Module.End.one_apply] at h
  have hc := congrArg (fun t : V ⊗[ℂ] W ↦
    TensorProduct.lid ℂ W (TensorProduct.map a (LinearMap.id : W →ₗ[ℂ] W) t)) h
  simpa only [map_neg, TensorProduct.map_tmul, LinearMap.id_apply,
    TensorProduct.lid_tmul, ha, one_smul] using hc

section Covers

variable {BL BR : Type*} [Group BL] [Group BR]

/-- In the actual covering product, a nonzero Cartan intertwiner on which
the short endpoint acts trivially forces the two required factor scalars. -/
theorem typeBCoveredProduct_factor_scalars_of_cartan_occurrence
    (CL : AlgebraicDoubleCover BL K) (CR : AlgebraicDoubleCover BR L)
    [FiniteDimensional ℂ V] (ρ : Representation ℂ K V) [IsIrreducible ρ]
    (σ : Representation ℂ L W) (δ : Representation ℂ H Z)
    (i : H →* K × L) (m : H) (hm : i m = (CL.z, 1)) (hδ : δ m = 1)
    (f : IntertwiningMap
      ((Representation.tprod (ρ.comp (MonoidHom.fst K L))
        (σ.comp (MonoidHom.snd K L))).comp i) δ) (hf : f ≠ 0)
    (hg : (Representation.tprod (ρ.comp (MonoidHom.fst K L))
      (σ.comp (MonoidHom.snd K L))) (CL.z, CR.z) = -1) :
    ρ CL.z = 1 ∧ CR.IsGenuine σ := by
  have hcentral : CL.z ∈ Subgroup.center K :=
    Subgroup.mem_center_iff.mpr (fun k ↦ (CL.z_central k).symm)
  have hz := left_factor_scalar_one_of_cartan_intertwiner ρ σ δ i CL.z hcentral m hm hδ f hf
  letI : Nontrivial ρ.asModule := IsSimpleModule.nontrivial ℂ[K] ρ.asModule
  letI : Nontrivial V := ρ.asModuleEquiv.symm.toEquiv.nontrivial
  have hr := right_factor_scalar_neg_one_of_diagonal ρ σ CL.z CR.z hz hg
  refine ⟨hz, fun v ↦ ?_⟩
  exact LinearMap.congr_fun hr v

end Covers

end Langlands.RealCoveringGroups
