import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpinCliffordDegreeSumRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDTableFour

/-! The exterior and Hodge representations on the individual Clifford summands. -/

noncomputable section

open CliffordAlgebra Matrix Module Representation

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

variable {G : Type*} {I : Type} [Monoid G] [Fintype I] [LinearOrder I]
  (Q : QuadraticForm ℂ (I → ℂ))
  (ρ : Representation ℂ G (CliffordAlgebra Q))
  (f : G → Q →qᵢ Q)
  (hρ : ∀ g x, ρ g x = CliffordAlgebra.map (f g) x)
  (p : G →* Matrix.specialOrthogonalGroup I ℝ)
  (hp : ∀ g, (f g).toLinearMap = ((algebraMap ℝ ℂ).mapMatrix (p g).val).toLin')

local notation "b" => Pi.basisFun ℂ I
local notation "ω" => normalizedCoordinateCliffordVolume Q b
local notation "N" => Fintype.card I
local notation "D" => Fin (N / 2 + 1)
local notation "E[" m "]" => (compactExteriorPowerRepresentation (ι := I) m).comp p
local notation "P[" h "," m "]" => cliffordExteriorPairSubrepresentation Q b ρ f hρ h m
local notation "V[" h "," ε "," γ "]" => cliffordVolumeHomSubrepresentation Q b ρ f hρ h ε γ
local notation "C" => cliffordEvenSubrepresentation Q ρ f hρ
local notation "phase[" m "]" => (Complex.I ^ cliffordMonomialSquareExponent N *
  (-1 : ℂ) ^ cliffordMonomialSquareExponent m)

set_option backward.isDefEq.respectTransparency false in
/-- Below middle degree, an admissible even-dimensional summand is the
smaller ordinary exterior power of the orthogonal vector representation. -/
def volumeHomExteriorPairRepresentationEquiv
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j))
    (hnorm : ∀ i, Q (b i) = -1) (heven : Even N)
    (hω : ∀ g, CliffordAlgebra.map (f g) ω = ω)
    (m : D) (hm : m.val < N - m.val)
    (ε γ : ℂ) (hε : ε * ε = 1) (hpar : (-1 : ℂ)^m.val * ε = γ) :
    Representation.Equiv E[m.val] ((P[horth,m] ⊓ V[hω,ε,γ]).toRepresentation) := by
  refine Representation.Equiv.mk
    (volumeHomExteriorPairEquiv Q b horth hnorm heven m.val hm ε γ hε hpar) ?_
  intro g
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (volumeHomExteriorPairEquiv Q b horth hnorm heven m.val hm ε γ hε hpar
    (exteriorPower.map m.val ((algebraMap ℝ ℂ).mapMatrix (p g).val).toLin' x)).val =
    ρ g (volumeHomExteriorPairEquiv Q b horth hnorm heven m.val hm ε γ hε hpar x).val
  rw [hρ, ← hp g]
  exact volumeHomExteriorPairEquiv_natural Q b horth hnorm heven m.val hm ε γ hε hpar
    (f g) (hω g) x

/-- In even dimension the complementary pair of inadmissible parity
has no simultaneous volume eigenvectors. -/
theorem volumeHomExteriorPairSubrepresentation_subsingleton
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) (heven : Even N)
    (hω : ∀ g, CliffordAlgebra.map (f g) ω = ω)
    (m : D) (ε γ : ℂ) (hpar : (-1 : ℂ)^m.val * ε ≠ γ) :
    Subsingleton (↥(P[horth,m] ⊓ V[hω,ε,γ]).toSubmodule) := by
  have hm₀ := m.isLt
  have hm : m.val ≤ N := by omega
  change Subsingleton (↥(cliffordExteriorPair Q m ⊓ volumeHomSubmodule ω ε γ))
  rw [cliffordExteriorPair,
    volumeHomExteriorPair_eq_bot_of_wrongParity Q b horth heven m.val hm ε γ hpar]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- In odd dimension the even part of every pair is equivariantly isomorphic
to the smaller ordinary exterior power. -/
def oddRankExteriorPairEvenRepresentationEquiv
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j))
    (hnorm : ∀ i, Q (b i) = -1) (hodd : Odd N)
    (hω : ∀ g, CliffordAlgebra.map (f g) ω = ω)
    (m : D) (hm : m.val < N - m.val) :
    Representation.Equiv E[m.val] ((P[horth,m] ⊓ C).toRepresentation) := by
  refine Representation.Equiv.mk (oddRankExteriorPairEvenEquiv Q b horth hnorm hodd m.val hm) ?_
  intro g
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (oddRankExteriorPairEvenEquiv Q b horth hnorm hodd m.val hm
    (exteriorPower.map m.val ((algebraMap ℝ ℂ).mapMatrix (p g).val).toLin' x)).val =
    ρ g (oddRankExteriorPairEvenEquiv Q b horth hnorm hodd m.val hm x).val
  rw [hρ, ← hp g]
  exact oddRankExteriorPairEvenEquiv_natural Q b horth hnorm hodd m.val hm (f g) (hω g) x

set_option backward.isDefEq.respectTransparency false in
/-- The middle summand is the indicated Hodge constituent of the right
exterior power, with its sign determined by the source volume eigenvalue. -/
def middleVolumeHomHodgeRepresentationEquiv
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j))
    (hnorm : ∀ i, Q (b i) = -1)
    (hω : ∀ g, CliffordAlgebra.map (f g) ω = ω)
    (m : D) (hm : 2 * m.val = N) (ε γ : ℂ) (hpar : (-1 : ℂ)^m.val * ε = γ) :
    Representation.Equiv
      ((compactMiddleExteriorEigenspace (J := I) m.val hm (ε / phase[m.val])).toRepresentation.comp p)
      ((P[horth,m] ⊓ V[hω,ε,γ]).toRepresentation) := by
  have hm' : m.val + m.val = N := by omega
  have hpair : cliffordExteriorPair Q m = cliffordExteriorDegree Q m.val := by
    unfold cliffordExteriorPair
    rw [show N - m.val = m.val by omega, sup_idem]
  let U := (compactMiddleExteriorEigenspace (J := I) m.val hm (ε / phase[m.val])).toSubmodule
  let h := middleVolumeHomHodgeEquiv Q horth hnorm m.val hm' ε γ hpar
  let E : U ≃ₗ[ℂ] (P[horth,m] ⊓ V[hω,ε,γ]).toSubmodule :=
    h.trans (LinearEquiv.ofEq _ _ (congrArg (fun S ↦ S ⊓ volumeHomSubmodule ω ε γ) hpair.symm))
  refine Representation.Equiv.mk E ?_
  intro g
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  obtain ⟨y, hy, hy'⟩ :=
    middleVolumeHomHodgeEquiv_natural Q horth hnorm m.val hm' ε γ hpar (f g) (hω g) x
  have ha : (compactMiddleExteriorEigenspace (J := I) m.val hm
      (ε / phase[m.val])).toRepresentation (p g) x = y := by
    apply Subtype.ext
    change exteriorPower.map m.val ((algebraMap ℝ ℂ).mapMatrix (p g).val).toLin' x.val = y.val
    rw [← hp g, hy]
  change (E ((compactMiddleExteriorEigenspace (J := I) m.val hm
    (ε / phase[m.val])).toRepresentation (p g) x)).val = ρ g (E x).val
  rw [ha, hρ]
  exact hy'

end Langlands.RealCoveringGroups
