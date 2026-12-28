import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactDefect
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.CompactEnlargement
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.OrthogonalCasimir
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CasimirSublevel
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualSeparation

/-! # Separating bounded compact eigenvalues by a finite subspace of the dual -/

noncomputable section

open Langlands.RealCoveringGroups Module
open scoped Classical

namespace Langlands.HarishChandra.Casimir

attribute [local instance 100] LieRing.ofAssociativeRing

universe v

variable {K g ι : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [Fintype ι]
variable {P : HarishChandraPair K g} {z : ι → P.group.Lie}
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Z₀" => (fun i ↦ σ (P.embedding (z i)))
local notation "C₀" => laplacian Z₀

set_option maxHeartbeats 2200000 in
/-- Detecting finite scalar submodules suffices for the whole bounded interval.

Blueprint: harish_chandra.finite_spectral_detection
-/
theorem finite_spectral_detection (hz : IsCompactForm.{v,_,_,_} P z)
    (h : IsGKModule P ρ σ) (b : ℝ) (T : Subrepresentation ρ.dual)
    [Module.Finite ℂ T.toSubmodule]
    (ht : ∀ (W : Subrepresentation ρ) [Module.Finite ℂ W.toSubmodule],
      ∀ c : ℝ, c ≤ b → (∀ w ∈ W, C₀ w = (c : ℂ) • w) →
        (∀ q ∈ T, ∀ w ∈ W, q w = 0) → ∀ w ∈ W, w = 0) :
    Module.Finite ℂ (sublevel Z₀ b) := by
  let F : V →ₗ[ℂ] Dual ℂ T.toSubmodule :=
    T.toSubmodule.subtype.dualMap.comp (Dual.eval ℂ V)
  have hk (k : K) : LinearMap.ker F ≤ (LinearMap.ker F).comap (ρ k) := by
    intro x hx
    change F x = 0 at hx
    change F (ρ k x) = 0
    refine LinearMap.ext fun q ↦ ?_
    have he := LinearMap.congr_fun hx
      (⟨ρ.dual k⁻¹ q.val,T.apply_mem_toSubmodule _ q.property⟩ : T.toSubmodule)
    change q.val (ρ (k⁻¹)⁻¹ x) = 0 at he
    rw [inv_inv] at he
    exact he
  let S : Subrepresentation ρ := ⟨LinearMap.ker F, fun k _ hx ↦ hk k hx⟩
  obtain ⟨u,hu⟩ := equivariant_retraction (h.1.semisimple P.reductive) S
  let p : ρ.IntertwiningMap ρ :=
    ⟨S.toSubmodule.subtype.comp u.toLinearMap, fun k ↦ LinearMap.ext fun w ↦
      congrArg Subtype.val (u.isIntertwining _ _ k w)⟩
  have hp (x) : p (C₀ x) = C₀ (p x) := by
    simp only [laplacian,LinearMap.neg_apply,LinearMap.sum_apply,End.mul_apply,
      map_neg,map_sum,compact_differential_map h h p]
  have he : sublevel Z₀ b ≤ LinearMap.ker p.toLinearMap := by
    refine iSup_le fun c ↦ iSup_le fun hc x hx ↦ ?_
    let U := LinearMap.ker F ⊓ (C₀).eigenspace (c : ℂ)
    have hs (k) : U ≤ U.comap (ρ k) := by
      intro w hw
      refine ⟨hk _ hw.1,End.mem_eigenspace_iff.mpr ?_⟩
      have hh : C₀ w = (c : ℂ) • w := End.mem_eigenspace_iff.mp hw.2
      rw [← hz.laplacian_map h,hh,map_smul]
    have hpx : p x ∈ U := by
      refine ⟨(u x).property,End.mem_eigenspace_iff.mpr ?_⟩
      rw [← hp,End.mem_eigenspace_iff.mp hx,map_smul]
    obtain ⟨W,hw,hw',hf⟩ := finite_enlargement h.1.1 hs
      (show Submodule.span ℂ {p x} ≤ U from
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hpx)) (by infer_instance)
    exact ht W c hc (fun w hw ↦ End.mem_eigenspace_iff.mp (hw' hw).2)
      (fun q hq w hw ↦ LinearMap.congr_fun (LinearMap.mem_ker.mp (hw' hw).1)
        (⟨q,hq⟩ : T.toSubmodule))
      _ (hw (Submodule.mem_span_singleton_self (p x)))
  refine Module.Finite.of_injective (F.comp (sublevel Z₀ b).subtype)
    ((injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_)
  let w : S.toSubmodule := ⟨v.val,hv⟩
  have hw : (u w.val).val = 0 := he v.property
  rw [hu] at hw
  exact Subtype.ext hw

end Langlands.HarishChandra.Casimir
