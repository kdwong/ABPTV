import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightCliffordHomDegrees
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpinCliffordDegreeSummands
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RepresentationDirectSumSupport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBExteriorSummandWeyl

/-! The Weyl multiplicities for ordinary and middle left exterior types in odd rank. -/

noncomputable section

open CliffordAlgebra Matrix Module Representation
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] tensorAddCommGroup
attribute [local instance] directSumTensorAddCommGroup

set_option quotPrecheck false

private def productRepresentationEquiv {G U V X Y : Type*} [Monoid G]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {ρ : Representation ℂ G U} {σ : Representation ℂ G V}
    {α : Representation ℂ G X} {β : Representation ℂ G Y}
    (e : ρ.Equiv α) (f : σ.Equiv β) :
    (ρ.prod σ).Equiv (α.prod β) := by
  refine Representation.Equiv.mk (e.toLinearEquiv.prodCongr f.toLinearEquiv) ?_
  intro g
  apply LinearMap.ext
  intro z
  exact Prod.ext (e.toIntertwiningMap.isIntertwining ρ α g z.1)
    (f.toIntertwiningMap.isIntertwining σ β g z.2)

variable {J : Type} [Fintype J] [LinearOrder J] [Nonempty J]
  {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

local notation "I" => Unit ⊕ J
local notation "IL" => Unit ⊕ₗ J
local notation "O[" X "]" => (Matrix.specialOrthogonalGroup X ℝ : Type _)
local notation "shared" => (⟨Sum.inr, Sum.inr_injective⟩ : J ↪ I)
local notation "N" => orthogonalProductSplitNormalizer shared
local notation "M" => (orthogonalProductSplitWeylAction shared).ker
local notation "p" => ((MonoidHom.fst O[I] O[J]).comp (N).subtype)
local notation "q" => ((MonoidHom.snd O[I] O[J]).comp (N).subtype)
local notation "L[" r "]" => (compactExteriorPowerRepresentation (ι := I) r).comp p
local notation "R[" m "]" => (compactExteriorPowerRepresentation (ι := J) m).comp q
local notation "B[" d "]" =>
  (signedSubsetRepresentation (ι := J) d).comp (typeB_splitWeylEquiv (J := J)).toMonoidHom
local notation "n" => Fintype.card J
local notation "D" => Fin (n / 2 + 1)

variable (w : J → ℝ)

local notation "Qᵣ" => QuadraticMap.weightedSumSquares ℝ w
local notation "Q" => QuadraticMap.weightedSumSquares ℂ (fun i ↦ (w i : ℂ))
local notation "b" => Pi.basisFun ℂ J
local notation "ω" => normalizedCoordinateCliffordVolume Q b

variable (s : G →* spinGroup (QuadraticMap.weightedSumSquares ℝ w))

local notation "u" => (realSpinComplexUnits w).comp s
local notation "u₀" => (realSpinComplexEvenUnits w).comp s
local notation "Cl" => algebraUnitConjugation u
local notation "f" => fun g ↦ complexCoordinateSpinIsometry w (s g)
local notation "act" => fun g x ↦ algebraUnitConjugation_realSpin_eq_cliffordMap w (s g) x
local notation "P[" h "," m "]" => cliffordExteriorPairSubrepresentation Q b Cl f act h m
local notation "C" => cliffordEvenSubrepresentation Q Cl f act
local notation "β[" F "]" =>
  (F : CliffordAlgebra.even Q ≃ₐ[ℂ] Module.End ℂ V).toAlgHom.toMonoidHom.comp
    ((Units.coeHom (CliffordAlgebra.even Q)).comp u₀)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The full contravariant multiplicity for an ordinary positive-degree
left exterior power and the odd-dimensional right spin module is the
sum of the two signed exterior subset representations in Table 6. -/
def typeBSpinOddExteriorMultiplicityEquiv
    (H : Subgroup G) [H.Normal] (t : G →* N) (ht : H.map t = M)
    (horth : ∀ i j, i ≠ j → (Q).IsOrtho (b i) (b j))
    (hnorm : ∀ i, Q (b i) = -1) (hodd : Odd n)
    (hf : ∀ g, (f g).toLinearMap = ((algebraMap ℝ ℂ).mapMatrix (q (t g)).val).toLin')
    (F : CliffordAlgebra.even Q ≃ₐ[ℂ] Module.End ℂ V)
    (k : ℕ) (hk : 0 < k) (hk' : 2 * k < n) :
    let φ := QuotientGroup.map H M t ((Subgroup.map_le_iff_le_comap).mp ht.le)
    Representation.Equiv
      (normalizerMultiplicityRepresentation (k := ℂ)
        (F := (⋀[ℂ]^k (I → ℂ)) ⊗[ℂ] V) (V := V) H
        (Representation.tprod ((L[k]).comp t) β[F]) β[F])
      ((Representation.prod B[k] B[n + 1 - k]).comp φ) := by
  intro φ
  let α : Representation ℂ G (⋀[ℂ]^k (I → ℂ)) := (L[k]).comp t
  let hω g := complexCoordinateSpinIsometry_volume w horth (s g)
  let τ (m : D) := (P[horth,m] ⊓ C).toRepresentation
  let ν (m : D) := Representation.quotientToInvariants (α.dual.tprod (τ m)) H
  have hm (m : D) : 2 * m.val < n := by
    have hn := m.isLt
    obtain ⟨r, hr⟩ := hodd
    omega
  let i : D := ⟨k, by omega⟩
  let j : D := ⟨k - 1, by omega⟩
  have hi : i.val = k := rfl
  have hj : j.val + 1 = k := by change k - 1 + 1 = k; omega
  have hij : i ≠ j := fun h ↦ by have he := congrArg Fin.val h; omega
  let e (m : D) := quotientInvariantsPullbackDualTensorEquiv H M t ht (L[k])
    (τ m) (R[m.val])
    (oddRankExteriorPairEvenRepresentationEquiv Q Cl f act ((q).comp t)
      hf horth hnorm hodd hω m (by have := hm m; omega)).symm
  have hz (m : D) (hmi : m ≠ i) (hmj : m ≠ j) :
      Subsingleton ↥(invariants ((α.dual.tprod (τ m)).comp H.subtype)) := by
    have hne : ¬ (k = m.val ∨ k = m.val + 1) := by
      rintro (h | h)
      · exact hmi (Fin.ext (h.symm.trans hi.symm))
      · exact hmj (Fin.ext (by omega))
    have he := typeBExteriorDualTensor_invariants_subsingleton (J := J) k m.val (by omega)
      (Nat.le_of_lt (hm m)) hne
    exact ⟨fun x y ↦ (e m).injective (he.elim _ _)⟩
  let d := rightSpinMultiplicityDirectSumEquiv w s horth H α F
  let c := representationDirectSumPairEquiv ν i j hij hz
  have hn : n % 2 = 1 := Nat.odd_iff.mp hodd
  have hni : ¬ (i.val + false.toNat = (n + 1) / 2 ∧ i.val = n / 2) := by
    simp only [Bool.toNat_false, add_zero]
    omega
  have hnj : ¬ (j.val + true.toNat = (n + 1) / 2 ∧ j.val = n / 2) := by
    simp only [Bool.toNat_true]
    omega
  let e₁ := typeBExteriorDualTensorFixedEquiv (J := J) i.val k false
    (by simp only [Bool.toNat_false, add_zero]; omega) (Nat.le_of_lt (hm i)) hni hi.symm
  let e₂ := typeBExteriorDualTensorFixedEquiv (J := J) j.val (n + 1 - k) true
    (by simp only [Bool.toNat_true]; omega) (Nat.le_of_lt (hm j)) hnj (by simp; omega)
  have d₁ : Representation.Equiv (ν i) ((B[k]).comp φ) := by
    refine (e i).trans ?_
    refine Representation.Equiv.mk e₁.toLinearEquiv (fun g ↦ ?_)
    exact e₁.toIntertwiningMap.isIntertwining' (φ g)
  have d₂ : Representation.Equiv (ν j) ((B[n + 1 - k]).comp φ) := by
    refine (e j).trans ?_
    have he : j.val + true.toNat = k := by simpa using hj
    have e₂' : Representation.Equiv
        ((Representation.tprod (Representation.dual L[k]) (R[j.val])).quotientToInvariants M) B[n + 1 - k] := by
      let degreeEquivalence (r : ℕ) := Representation.Equiv (A := ℂ) (G := N ⧸ M)
        ((Representation.tprod (Representation.dual L[r]) (R[j.val])).quotientToInvariants M)
        B[n + 1 - k]
      exact (congrArg degreeEquivalence he).mp e₂
    exact Representation.Equiv.mk e₂'.toLinearEquiv
      (fun g ↦ e₂'.toIntertwiningMap.isIntertwining' (φ g))
  refine d.trans (c.trans (Representation.Equiv.mk
    (d₁.toLinearEquiv.prodCongr d₂.toLinearEquiv) ?_))
  intro g
  apply LinearMap.ext
  intro z
  exact Prod.ext
    (d₁.toIntertwiningMap.isIntertwining (ν i) ((B[k]).comp φ) g z.1)
    (d₂.toIntertwiningMap.isIntertwining (ν j) ((B[n + 1 - k]).comp φ) g z.2)


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- Each left middle Hodge type with the right spin representation
has a single signed subset multiplicity in the left exterior degree. -/
def typeBSpinOddMiddleMultiplicityEquiv
    (H : Subgroup G) [H.Normal] (t : G →* N) (ht : H.map t = M)
    (horth : ∀ i j, i ≠ j → (Q).IsOrtho (b i) (b j))
    (hnorm : ∀ i, Q (b i) = -1)
    (hf : ∀ g, (f g).toLinearMap = ((algebraMap ℝ ℂ).mapMatrix (q (t g)).val).toLin')
    (F : CliffordAlgebra.even Q ≃ₐ[ℂ] Module.End ℂ V)
    (m : ℕ) (hn : n = 2 * m + true.toNat) (a : ℂ)
    (ha : a * a = (-1 : ℂ) ^ (m + true.toNat)) :
    let hk : 2 * (m + 1) = Fintype.card IL := by simp at hn ⊢; omega
    let A := compactMiddleExteriorEigenspace (J := IL) (m+1) hk a
    letI : AddCommGroup A.toSubmodule := Module.addCommMonoidToAddCommGroup ℂ
    let φ := QuotientGroup.map H M t ((Subgroup.map_le_iff_le_comap).mp ht.le)
    Representation.Equiv
      (normalizerMultiplicityRepresentation (k := ℂ)
        (F := A.toSubmodule ⊗[ℂ] V) (V := V) H
        (Representation.tprod (A.toRepresentation.comp ((p).comp t)) β[F]) β[F])
      ((B[m+1]).comp φ) := by
  intro hk A
  letI : AddCommGroup A.toSubmodule := Module.addCommMonoidToAddCommGroup ℂ
  intro φ
  let α₀ : Representation ℂ N A.toSubmodule := A.toRepresentation.comp p
  let α : Representation ℂ G A.toSubmodule := α₀.comp t
  have hn' : n = 2*m+1 := hn
  have hodd : Odd n := ⟨m, by omega⟩
  let hω g := complexCoordinateSpinIsometry_volume w horth (s g)
  let τ (l : D) := (P[horth,l] ⊓ C).toRepresentation
  let ν (l : D) := Representation.quotientToInvariants (α.dual.tprod (τ l)) H
  have hb (l : D) : 2*l.val < n := by have := l.isLt; omega
  let i : D := ⟨m, by omega⟩
  have hi : i.val = m := rfl
  let e (l : D) := quotientInvariantsPullbackDualTensorEquiv H M t ht α₀ (τ l) (R[l.val])
    (oddRankExteriorPairEvenRepresentationEquiv Q Cl f act ((q).comp t)
      hf horth hnorm hodd hω l (by have := hb l; omega)).symm
  have hz (l : D) (hli : l ≠ i) :
      Subsingleton ↥(invariants ((α.dual.tprod (τ l)).comp H.subtype)) := by
    have hne : ¬ (m + 1 = l.val ∨ m + 1 = l.val + 1) :=
      fun h ↦ hli (Fin.ext (by have := hb l; omega))
    have hg := typeBExteriorLeftHodge_invariants_subsingleton (J := J) (m+1) l.val hk
      (Nat.le_of_lt (hb l)) a ha hne
    exact ⟨fun x y ↦ (e l).injective (hg.elim _ _)⟩
  let d := rightSpinMultiplicityDirectSumEquiv w s horth H α F
  refine d.trans ((representationDirectSumSingleEquiv ν i hz).trans ((e i).trans ?_))
  let j := typeBExteriorLeftMiddleFixedEquiv (J := J) m hn a ha
  exact Representation.Equiv.mk j.toLinearEquiv
    (fun g ↦ j.toIntertwiningMap.isIntertwining' (φ g))

end Langlands.RealCoveringGroups
