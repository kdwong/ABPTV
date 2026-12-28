import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.RestrictedIwasawaBasis
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.SplitDirectionChange
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.HomogeneousCompactBasis
import LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.MinimalSpectra

/-! # Construction of all restricted coordinates from the root spaces -/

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

variable {I : Type*} [Fintype I] {Z : I → P.group.Lie} {S : SplitCartan P b Z}

universe w₁

variable {p' u' : Type*} [LieRing p'] [LieAlgebra ℂ p'] [LieRing u'] [LieAlgebra ℂ u']
  {B : Splitting e p'} {i' : u' →ₗ⁅ℂ⁆ g} {M : Set l}

variable {N' M' : Set g}

set_option maxHeartbeats 2900000 in
/-- Neither a special compact basis nor any projected coordinates need be fixed in advance.

Blueprint: unitary_shimura.restricted_iwasawa_roots
-/
theorem CartanChamber.restricted_iwasawa_of_roots
    (F : CartanChamber.{w₁} b J B (-a) i' M)
    (hA : ∀ y, S.A y = -e.b (C.H₀ (y,0)))
    (hneg : ∀ y, F.H₀ (y,0) = -C.H₀ (y,0))
    (hi : Submodule.span ℂ (Set.range i') = Submodule.span ℂ N')
    (hω : ∀ i j : b.support, R.coroot' j (S.ω i) = if i = j then 1 else 0)
    (roots : ∀ Y ∈ N', ∃ h : ι, ∃ c : ℝ, b.IsPos h ∧ 0 < c ∧
      ∀ x, ⁅S.A x,Y⁆ = ((c * x (R.root h) : ℝ) : ℂ) • Y)
    (neg : ∀ Y ∈ M', ∃ h : ι, ∃ c : ℝ, b.IsPos h ∧ 0 < c ∧
      ∀ x, ⁅S.A x,Y⁆ = -((c * x (R.root h) : ℝ) : ℂ) • Y)
    (ht : Submodule.span ℂ N' ⊔ Submodule.span ℂ M' ⊔
      (⨅ y, LinearMap.ker (ad ℂ g (S.A y))) = ⊤)
    {σ : g →ₗ⋆[ℂ] g} (hσ : Function.Involutive σ) (hb : ∀ X Y, σ ⁅X,Y⁆ = ⁅σ X,σ Y⁆)
    (hk : ∀ j, σ (P.embedding (Z j)) = P.embedding (Z j))
    (had : ∀ x k, σ (P.adjoint (S.compact.a k)⁻¹ (S.A x)) =
      P.adjoint (S.compact.a k)⁻¹ (S.A x)) :
    ∃ (n : ℕ) (D : Basis (Fin n) ℂ P.group.Lie)
      (hr : ∀ j, D j ∈ Submodule.span ℝ (Set.range Z))
      (hc : ∀ V : P.group.Lie, V ∈ Submodule.span ℂ (Set.range D))
      (M₁ : Set g), Submodule.span ℂ M₁ = Submodule.span ℂ M' ∧
        Nonempty (RestrictedIwasawa (S.changeDirections D hr hc) N' M₁) := by
  have hF (y) : S.A y = e.b (F.H₀ (y,0)) := by rw [hA,hneg,map_neg]
  have ha (x) : σ (S.A x) = S.A x := by simpa using had x 1
  obtain ⟨n,D,T,γ,hr,_,hp,hw,hl⟩ := S.homogeneous_compact_basis _ _ roots neg ht hσ hb ha hk
    (F.minimal_complement hF _ hi roots)
  have hc (V : P.group.Lie) : V ∈ Submodule.span ℂ (Set.range D) := by
    rw [D.span_eq]
    exact Submodule.mem_top
  let S₁ := S.changeDirections D hr hc
  let M₁ := Set.range fun j : {j // γ j ≠ 0} ↦ T j.val
  have hd (j) : σ (P.embedding (D j)) = P.embedding (D j) := by
    obtain ⟨c,he⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hr j)
    rw [← he]
    simp only [map_sum,← Complex.coe_smul,map_smul,map_smulₛₗ,Complex.conj_ofReal,hk]
  have hind : LinearIndependent ℂ (fun j ↦ P.embedding (D j)) :=
    D.linearIndependent.map' P.embedding.toLinearMap (LinearMap.ker_eq_bot.mpr P.injective)
  obtain ⟨W,_⟩ := C.restricted_iwasawa_of_basis (S := S₁) F hA hneg N' M₁ hi hω hind
    roots T γ hp hw rfl hl hb hd had
  refine ⟨n,D,hr,hc,M₁,?_,⟨W⟩⟩
  have hn (V) (hv : V ∈ M₁) : ∃ h : ι, ∃ c : ℝ, b.IsPos h ∧ 0 < c ∧
      ∀ x, ⁅S.A x,V⁆ = -((c * x (R.root h) : ℝ) : ℂ) • V := by
    obtain ⟨j,rfl⟩ := hv
    obtain ⟨h,c,hh,hc,hγ⟩ := (hp j.val).resolve_left j.property
    exact ⟨h,c,hh,hc,fun x ↦ by rw [hw,hγ,map_smul,smul_eq_mul]⟩
  obtain ⟨x,hx⟩ := restricted_interior b
  exact (S.minimal_spectra _ _ roots hn W.split_radicals hx).2.trans
    (S.minimal_spectra _ _ roots neg ht hx).2.symm

end Langlands.RealCoveringGroups.StandardIntegral
