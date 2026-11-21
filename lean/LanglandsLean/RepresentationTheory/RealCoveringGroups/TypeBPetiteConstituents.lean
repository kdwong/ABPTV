import LanglandsLean.RepresentationTheory.RealCoveringGroups.SignedPetiteConstituents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBTableSixRowExhaustion

/-! # The constituents of Table 6 for each fixed inducing type -/

noncomputable section

open RootPairing Representation
open scoped ContDiff Manifold MonoidAlgebra

namespace Langlands.RealCoveringGroups

variable {n : ℕ}
local notation "J" => Fin (n + 1)
local notation "S" => SignedPermutation J

variable {G : Type*} [Group G] {A K : Subgroup G}
set_option quotPrecheck false
local notation "W[" A "," K "]" =>
  ↥(K ⊓ Subgroup.normalizer (A : Set _)) ⧸ Subgroup.subgroupOf A (K ⊓ Subgroup.normalizer (A : Set _))
variable {EK HK T F : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K] [CompactSpace K]
  [AddCommGroup F] [Module ℂ F] [Finite ↥(A ⊓ K)]
  (Z : T → GroupLieAlgebra IK K) (δ : Representation ℂ ↥(A ⊓ K) F) [Representation.IsIrreducible δ]
  {μ₀ : Representation ℂ K F}
  (hδ : μ₀.comp (Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)) = δ)

private local instance (V : FDRep ℂ K) : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance (V : FDRep ℂ K) : IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local notation "Fμ[" h "," μ "]" => compactMultiplicityRepresentation (μ := FDRep.ρ μ) h
local notation "R[" u "," r "]" => (TypeBSpinTableSixRow.weylRepresentation r).ρ.comp (MulEquiv.toMonoidHom u)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- For every fixed inducing label, Table 6 gives the equality of sets for
type B, including both constituents of each ordinary odd-rank exterior row. -/
theorem typeB_petiteWeylConstituents_eq_of_tableSix
    (u : W[A,K] ≃* S)
    {ι X Y : Type*} [Fintype ι] [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (P : RootPairing ι ℝ X Y) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) (e : b.support ≃ Fin (n + 1))
    (he : ∀ i j, b.cartanMatrix i j = CartanMatrix.B (n + 1) (e i) (e j))
    (q : S ≃* P.weylGroup)
    (hq : ∀ i : b.support, q (typeBStandardSimpleReflection n (e i)) = weylGroup.ofIdx P i)
    (β : TypeASpinLabel n)
    (hforward : ∀ (μ : FDRep ℂ K) (hs : IsSmoothFiniteRepresentation (I := IK) inferInstance μ.ρ),
      Representation.IsIrreducible μ.ρ → HasRepresentationLevelAtMost _ μ.ρ hs Z 2 →
      Nontrivial (CompactMultiplicity A K δ μ.ρ) →
      ∃ row : TypeBSpinTableSixRow n, row.inducingLabel = β ∧
        Nonempty (Representation.Equiv (Fμ[hδ,μ]) (R[u,row])))
    (hbackward : ∀ row : TypeBSpinTableSixRow n, row.inducingLabel = β →
      ∃ (μ : FDRep ℂ K) (hs : IsSmoothFiniteRepresentation (I := IK) inferInstance μ.ρ),
        Representation.IsIrreducible μ.ρ ∧ HasRepresentationLevelAtMost _ μ.ρ hs Z 2 ∧
          Nonempty (Representation.Equiv (Fμ[hδ,μ]) (R[u,row]))) :
    petiteWeylConstituents A K Z δ hδ = petiteIrreducibleWeylTypes A K P b (u.trans q) := by
  apply petiteWeylConstituents_eq_of_signed_multiplicities Z δ hδ u P b
    (t := .B (n+1)) (Or.inl rfl) e he q hq (isEmpty_embeddedG2_of_typeB_cartan P b e he)
  · rintro μ hs hi hp σ hσ ⟨f, hf⟩
    letI := hσ
    letI : Nontrivial (Representation.asModule σ.ρ) :=
      IsSimpleModule.nontrivial (MonoidAlgebra ℂ W[A,K]) (Representation.asModule σ.ρ)
    letI : Nontrivial σ := (Representation.asModuleEquiv σ.ρ).symm.toEquiv.nontrivial
    obtain ⟨row, _, ⟨a⟩⟩ := hforward μ hs hi hp (hf.nontrivial (f := f))
    exact typeB_table_constituent u σ.ρ row ((embedding_iff_of_equiv a).mp ⟨f, hf⟩)
  · intro d hd
    obtain ⟨row, hr, f, hf⟩ := typeB_table_subset β d hd
    obtain ⟨μ, hs, hi, hp, ⟨a⟩⟩ := hbackward row hr
    let g : IntertwiningMap ((signedSubsetRepresentation (ι := J) d).comp u.toMonoidHom) (R[u,row]) :=
      IntertwiningMap.mk f.toLinearMap (fun w ↦ f.isIntertwining' (u w))
    exact ⟨μ, hs, hi, hp, a.symm.toIntertwiningMap.comp g, a.symm.injective.comp hf⟩
  · intro k hk
    obtain ⟨row, hr, ⟨f⟩⟩ := typeB_table_specht β k hk
    obtain ⟨μ, hs, hi, hp, ⟨a⟩⟩ := hbackward row hr
    let g : IntertwiningMap ((signedTwoRow n k).comp u.toMonoidHom) (R[u,row]) :=
      IntertwiningMap.mk f.symm.toLinearEquiv.toLinearMap (fun w ↦ f.symm.isIntertwining' (u w))
    exact ⟨μ, hs, hi, hp, a.symm.toIntertwiningMap.comp g, a.symm.injective.comp f.symm.injective⟩

end Langlands.RealCoveringGroups
