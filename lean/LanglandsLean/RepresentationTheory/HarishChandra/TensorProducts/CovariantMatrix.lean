import LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.InfinitesimalTrace

/-! # Covariant matrices for a Harish-Chandra pair -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Osborne

variable {K g ι : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [Fintype ι] [DecidableEq ι]

/-- Compact and infinitesimal covariance of a matrix of Lie elements.

Blueprint: harish_chandra.covariant_matrix
-/
structure IsCovariant (P : HarishChandraPair K g) (A : Matrix ι ι g) : Prop where
  compact : ∀ k, ∃ U B : Matrix ι ι ℂ, U * B = 1 ∧ B * U = 1 ∧
    ∀ j l, P.adjoint k (A j l) = ∑ p, ∑ q, (U j p * B q l) • A p q
  lie : ∀ X : g, ∃ U : Matrix ι ι ℂ, ∀ j k,
    ⁅X,A j k⁆ = ∑ l, (U l k • A j l - U j l • A l k)

end Langlands.HarishChandra.Osborne
