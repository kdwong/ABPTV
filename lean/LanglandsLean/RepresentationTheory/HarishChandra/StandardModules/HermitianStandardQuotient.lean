import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.StandardLongOperator
import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.HermitianHead
import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.HermitianInducingSymmetry

/-! # The invariant Hermitian form on the Langlands quotient -/

noncomputable section

open scoped TensorProduct ComplexConjugate
open RootPairing TauCeti Module LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

universe w₀ w₁ v κ γ ε

variable {ι : Type} {X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y} [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]
  {b : R.Base} {J : Set ι} [Fintype J]
  {K : Type κ} {g₀ : Type γ} {l₀ : Type ε} {H p u : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l₀] [LieAlgebra ℝ l₀] [LieRing g₀] [LieAlgebra ℝ g₀]
  [LieRing u] [LieAlgebra ℂ u] [Module.Finite ℂ u] [LieModule.IsNilpotent u u]
  {P : HarishChandraPair K (ℂ ⊗[ℝ] g₀)} {Q : HarishChandraPair H (ℂ ⊗[ℝ] l₀)} {e : PairEmbedding Q P}


variable {A : Splitting e p} {a : (ℂ ⊗[ℝ] l₀)} {i : u →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] g₀)} {N : Set (ℂ ⊗[ℝ] l₀)}
  {E : Type v} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  {τ : Representation ℂ H E} {d : (ℂ ⊗[ℝ] l₀) →ₗ⁅ℂ⁆ End ℂ E}
  [HasCentralRadical ℂ (ℂ ⊗[ℝ] l₀)] [HasCentralRadical ℂ (ℂ ⊗[ℝ] g₀)]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
  [(joint τ d).IsIrreducible]

attribute [local instance] PairInduction.additive CompactInduction.additive

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


variable {p' u' : Type*} [LieRing p'] [LieAlgebra ℂ p'] [LieRing u'] [LieAlgebra ℂ u']
  [Module.Finite ℂ u'] [LieModule.IsNilpotent u' u']
  {B : Splitting e p'} {i' : u' →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] g₀)} {M : Set (ℂ ⊗[ℝ] l₀)} {ρM : X}
  (ν : LieCharacter ℂ (ℂ ⊗[ℝ] l₀))

set_option quotPrecheck false
local notation "I" => (induction A.r ν τ d P e.i A.j)
local notation "O" => (induction B.r ν τ d P e.i B.j)

variable {J₀ : Type} [Fintype J₀] {Z : J₀ → P.group.Lie}

attribute [local instance 50] complexModuleReal complexModuleScalarTower

local notation "U₀" => (Set.range fun X : g₀ ↦ (1 : ℂ) ⊗ₜ[ℝ] X)
local notation "R₀" => (Set.range fun X : l₀ ↦ (1 : ℂ) ⊗ₜ[ℝ] X)

set_option maxHeartbeats 8500000 in
/-- Under Hermitian symmetry of the inducing parameters, every nonzero long
operator defines, up to normalization, the nondegenerate invariant form on
the irreducible head of the standard module.

Blueprint: unitary_shimura.hermitian_standard_quotient
-/
theorem hermitian_standard_quotient
    (ho : Opposite A B a)
    (hs : ∀ k, P.adjoint k (e.b a) = e.b a → ∃ h, k = e.i h)
    (hν : ∀ k X, ν (Q.adjoint k X) = ν X) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (C : CartanChamber.{w₀} b J A a i N)
    (F : CartanChamber.{w₁} b J B (-a) i' M)
    (hRe : ∀ y, (ν (C.H₀ (y,0))).re =
      (killingForm ℂ (ℂ ⊗[ℝ] g₀) (e.b a) (e.b (C.H₀ (y,0)))).re)
    (hneg : ∀ y, F.H₀ (y,0) = -C.H₀ (y,0))
    (hρ : IsNilradicalHalfSum N (fun y ↦ C.H₀ (y,0)) ρM)
    {L : Type*} [Group L] {r : L →* H}
    (hd : ∀ f : Q.group.Coord, (∀ k, Q.group.point (r k) f = 0) → f = 0)
    (hZ : ∀ y, ∃ A, (1 : ℂ) ⊗ₜ[ℝ] A = C.H₀ (y,0))
    (hN : ∀ Y ∈ N, ∃ A, (1 : ℂ) ⊗ₜ[ℝ] A = Y)
    (hE : IsUnitarizableHarishChandraModule Q r τ d)
    (ht : HasTemperedExponents R J ρM (fun y ↦ d (C.H₀ (y,0))) (d '' N))
    {negRoots posRoots : Set (ℂ ⊗[ℝ] g₀)} {S : SplitCartan P b Z}
    (W : RestrictedIwasawa S negRoots posRoots) (hA : ∀ y, S.A y = -e.b (C.H₀ (y,0)))
    (hi : Submodule.span ℂ (Set.range i) = Submodule.span ℂ posRoots)
    (hi' : Submodule.span ℂ (Set.range i') = Submodule.span ℂ negRoots)
    (he : ∀ X ∈ R₀, e.b X ∈ U₀)
    (hr : ∀ h, ∃ x, S.compact.a x = e.i (r h))
    (hc : ∀ x, ∀ X ∈ U₀, P.adjoint (S.compact.a x) X ∈ U₀)
    (hz : ∀ j, P.embedding (Z j) ∈ U₀)
    {k : K} (hk : P.adjoint k (e.b a) = -e.b a)
    (α : E ≃ₗ[ℂ] E)
    (hK : ∀ h h', k * e.i h * k⁻¹ = e.i h' → ∀ v, α (τ h' v) = τ h (α v))
    (hL : ∀ X Y, P.adjoint k (e.b X) = e.b Y → ∀ v, α (d Y v) = d X (α v))
    (hw : ∀ X ∈ R₀, ∀ Y, P.adjoint k (e.b X) = e.b Y → conj (ν Y) = -ν X) :
    harishChandra P (I).head ∧ (I).head.obj.ρ.IsIrreducible ∧
    (∃ T : IntertwiningMap (I).obj.ρ (O).obj.ρ, T ≠ 0) ∧
    ∃ D : (O).obj ≃ₗ⋆[ℂ] (finitePart (I).compact.dual).toSubmodule,
      IsHermitianDuality S.compact.a U₀ (I).compact (I).differential (O).compact (O).differential D ∧
      ∀ T : IntertwiningMap (I).obj.ρ (O).obj.ρ, T ≠ 0 →
        T.ker _ _ = (I).radical ∧ T.range _ _ = (O).socle ∧
        (T.range _ _).toRepresentation.IsIrreducible ∧
          (∃ u, (D (T u)).val u ≠ 0) ∧ ∀ u, (D (T u)).val u ≠ 0 →
            ∃ H : (I).obj →ₗ⋆[ℂ] Dual ℂ (I).obj,
              (∀ v w, H v w = ((D (T u)).val u)⁻¹ * (D (T v)).val w) ∧
              IsInvariantSesquilinear S.compact.a U₀ (I).compact (I).differential H ∧ H.IsSymm ∧ H u u = 1 ∧
              (∀ v, (∀ w, H v w = 0) ↔ T v = 0) ∧
              (∀ A, IsInvariantSesquilinear S.compact.a U₀ (I).compact (I).differential A → A = A u u • H) ∧
              (∃! F : (I).head.obj →ₗ⋆[ℂ] Dual ℂ (I).head.obj,
                IsInvariantHermitianForm ((I).head.compact.comp S.compact.a) (realLieAction (I).head.differential) F ∧
                F.Nondegenerate ∧ ∀ v w, F ((GK.projection (X := I) (I).radical).hom.hom v)
                  ((GK.projection (X := I) (I).radical).hom.hom w) = H v w) ∧
              (IsUnitarizable ((I).head.compact.comp S.compact.a) (realLieAction (I).head.differential) ↔
                ∀ v, 0 ≤ (H v v).re) := by
  have hd' : Q.group.Dense r := by
    intro f g h
    apply sub_eq_zero.mp
    exact hd _ (fun x ↦ by rw [map_sub,h x,sub_self])
  have hs' : Submodule.span ℂ (Set.range Z) = ⊤ := by
    refine top_unique fun X _ ↦ ?_
    obtain ⟨c,h⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (S.span X)
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨c,P.injective ?_⟩
    rw [map_sum]
    simp only [map_smul]
    exact h
  have ha : a ∈ R₀ := by rw [← C.h₀]; exact hZ C.x
  obtain ⟨D,hD⟩ := ho.hermitian_of_symmetry hs hν hν₀ hE S.compact hd' hr hc
    ha he hs' hz hk α hK hL hw
  obtain ⟨_,_,hj,_,_,_,⟨T,hT⟩,hp⟩ :=
    standard_long_operator.{w₀,w₁,v,κ,γ,ε,_,_,_,_,_,_,_,_,max v κ γ} ν ho hs hν hν₀ C F hRe hneg hρ hd hZ hN hE ht W hA hi hi'
  refine ⟨hj,(hp T hT).2.2.2.2.1,⟨T,hT⟩,D,hD,fun t ht' ↦ ?_⟩
  obtain ⟨_,hir,hker,hrange,_,_,_,hspan,_⟩ := hp t ht'
  exact ⟨hker,hrange,hir,GK.hermitian_head I O hD S.compact.dense_points t ht' hspan hker⟩

end Langlands.RealCoveringGroups.StandardIntegral
