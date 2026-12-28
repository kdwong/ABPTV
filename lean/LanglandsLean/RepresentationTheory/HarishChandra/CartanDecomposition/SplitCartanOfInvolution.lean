import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CompactNegativeStability
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.AmbientCartanWeights
import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.TraceRealStructure
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberRegular
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.SplitFundamentalWeights
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.SplitNormalizer

/-! # Construction of the split Cartan from a real symmetric pair -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

universe w₀ κ γ ε

variable {ι X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y}
  {b : R.Base} {J : Set ι}
  {K : Type κ} {g : Type γ} {l : Type ε} {H p u : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}

variable {A : Splitting e p} {a : l} {i : u →ₗ⁅ℂ⁆ g} {N : Set l}

variable (C : CartanChamber.{w₀} b J A a i N)
include C

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable [Fintype ι] [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]


set_option maxHeartbeats 4200000 in
/-- The compact real form and the simple coroot normalizations are retained.

Blueprint: unitary_shimura.split_cartan_of_involution
-/
theorem CartanChamber.split_cartan_of_involution [HasCentralRadical ℂ g]
    (hc : ∃ δ : Dual ℝ X, (∀ j ∈ b.support, 0 < δ (R.root j)) ∧
      ∀ V ∈ Set.range i, V ≠ 0 → ∀ z : ℂ, ⁅e.b (C.H₀ (δ,0)),V⁆ = z • V → 0 < z.re)
    {I : Type*} [Fintype I] {Z : I → P.group.Lie} (m : CompactRealForm P.group Z)
    (hz : ∀ U, P.embedding U ∈ Submodule.span ℂ (Set.range fun j ↦ P.embedding (Z j)))
    (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hK : ∀ U, θ (P.embedding U) = P.embedding U)
    (ht : ∀ x, θ (e.b (C.H₀ (x,0))) = -e.b (C.H₀ (x,0)))
    {σ : g →ₗ⋆[ℂ] g} (hσ : Function.Involutive σ) (hb : ∀ X Y, σ ⁅X,Y⁆ = ⁅σ X,σ Y⁆)
    (had : ∀ x k, σ (P.adjoint (m.a k)⁻¹ (e.b (C.H₀ (x,0)))) =
      P.adjoint (m.a k)⁻¹ (e.b (C.H₀ (x,0)))) :
    ∃ S : SplitCartan P b Z, S.compact = m ∧ (∀ x, S.A x = -e.b (C.H₀ (x,0))) ∧
      ∀ i j : b.support, R.coroot' j (S.ω i) = if i = j then 1 else 0 := by
  have := P.finite
  obtain ⟨L,hL,ha⟩ := C.split_coordinates
  obtain ⟨hf,hs,hr⟩ := C.chamber_regular L hL ha θ hK ht hc
  obtain ⟨hd,hb',hc'⟩ := compact_negative_stability θ hi hK hf (C.negative_derived θ hK)
  obtain ⟨n,f,β,hf',_,hw⟩ := ambient_cartan_weights C.j C.hj C.t
  obtain ⟨ω,d,hω,hp,hm⟩ := C.split_fundamental_weights L hL
  let D := End.eigenspace θ.toLinearMap (-1)
  let T := Submodule.span ℂ (Set.range L)
  have ed (v) : v ∈ D ↔ θ v = -v := by
    rw [End.mem_eigenspace_iff,neg_one_smul]
    rfl
  have hσ' (x k) : σ (P.adjoint (m.a k)⁻¹ (L x)) = P.adjoint (m.a k)⁻¹ (L x) := by
    rw [hL,map_neg,map_neg,had]
  have hfix (x) : σ (L x) = L x := by simpa using hσ' x 1
  refine ⟨{
    compact := m
    p := D
    t := T
    decompose := fun x ↦ ?_
    orthogonal := fun v hv ↦ cartan_wall_compact θ hK ((ed v).mp hv)
    bracket := fun v hv w hw ↦ hb' v ((ed v).mp hv) w ((ed w).mp hw)
    span := hz
    stable := fun k v hv ↦ (ed _).mpr (hc' _ _ ((ed _).mp hv))
    sub := fun v hv ↦ (ed v).mpr (hs v hv)
    abelian := ha
    A := L
    split := fun x ↦ Submodule.subset_span ⟨x,rfl⟩
    regular := fun x hx v hv ↦ hr x hx v ((ed v).mp hv)
    n := n
    f := f
    spans := hf'
    β := fun x j ↦ -β (C.Z (x,0)) j
    weights := fun x j ↦ ?_
    d := d
    ω := ω
    dominant := hp
    metric := hm
    real := fun x y k ↦ ?_
    normalizer := fun k hk ↦ ?_
    },rfl,hL,hω⟩
  · obtain ⟨U,v,hv,hx⟩ := hd x
    exact ⟨U,v,(ed v).mpr hv,hx⟩
  · rw [hL,← C.hZ,neg_lie,hw,neg_smul]
  · apply Complex.conj_eq_iff_im.mp
    refine trace_real_structure σ hσ
      ((ad ℂ g (L y)).comp (ad ℂ g (P.adjoint (m.a k)⁻¹ (L x)))) (fun v ↦ ?_)
    rw [LinearMap.comp_apply,LinearMap.comp_apply,ad_apply,ad_apply,ad_apply,ad_apply,
      hb,hb,hfix,hσ']
  · obtain ⟨w,hw⟩ := C.split_normalizer L hL (m.a k) hk hfix (fun x ↦ hσ' x k)
    exact ⟨w,fun i x ↦ by rw [hw,hm]; rfl⟩

end Langlands.RealCoveringGroups.StandardIntegral
