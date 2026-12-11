import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFinitePart
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteRepresentationLieDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalFinitePullbackDifferential

/-!
# Differentiation of smooth locally finite representations

Differentiate each orbit in a finite-dimensional smooth invariant
subspace containing the vector. Naturality of the finite differential
shows independence of the subspace and yields the differential on the
full representation.

Home entry: `unitary_shimura.smooth_locally_finite_differential`.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {E H K V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
  {ρ : Representation ℂ K V}

private theorem finiteDifferential_eq_of_mem
    (S T : Subrepresentation ρ)
    (hS : Module.Finite ℂ S.toSubmodule) (hT : Module.Finite ℂ T.toSubmodule)
    (hs : IsSmoothFiniteRepresentation (I := I) hS S.toRepresentation)
    (ht : IsSmoothFiniteRepresentation (I := I) hT T.toRepresentation)
    {v : V} (hvS : v ∈ S) (hvT : v ∈ T) (X : GroupLieAlgebra I K) :
    (finiteRepresentationDifferential hS S.toRepresentation hs X ⟨v, hvS⟩ : V) =
      (finiteRepresentationDifferential hT T.toRepresentation ht X ⟨v, hvT⟩ : V) := by
  obtain ⟨hU, hu⟩ := isSmoothFiniteRepresentation_sup S T hS hT hs ht
  let U := S ⊔ T
  let jS : S.toSubmodule →ₗ[ℂ] U.toSubmodule := Submodule.inclusion le_sup_left
  let jT : T.toSubmodule →ₗ[ℂ] U.toSubmodule := Submodule.inclusion le_sup_right
  have heS (k : K) (w : S.toSubmodule) :
      jS (S.toRepresentation k w) = U.toRepresentation k (jS w) := rfl
  have heT (k : K) (w : T.toSubmodule) :
      jT (T.toRepresentation k w) = U.toRepresentation k (jT w) := rfl
  have h₁ := finiteRepresentationDifferential_natural_of_intertwining
    hU hS U.toRepresentation S.toRepresentation hu hs jS heS X ⟨v, hvS⟩
  have h₂ := finiteRepresentationDifferential_natural_of_intertwining
    hU hT U.toRepresentation T.toRepresentation hu ht jT heT X ⟨v, hvT⟩
  have hv : jS ⟨v, hvS⟩ = jT ⟨v, hvT⟩ := rfl
  rw [hv] at h₁
  exact congrArg (fun w : U.toSubmodule ↦ (w : V)) (h₁.trans h₂.symm)

private def smoothLocallyFiniteDifferentialValue (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (X : GroupLieAlgebra I K) (v : V) : V :=
  let S := (hρ v).choose
  let h := (hρ v).choose_spec
  (finiteRepresentationDifferential h.2.choose S.toRepresentation
    (smoothFiniteRepresentation_change_realScalars h.2.choose S.toRepresentation h.2.choose_spec)
    X ⟨v, h.1⟩ : V)

private theorem smoothLocallyFiniteDifferentialValue_eq
    (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (S : Subrepresentation ρ) (hS : Module.Finite ℂ S.toSubmodule)
    (hs : IsSmoothFiniteRepresentation (I := I) hS S.toRepresentation)
    (X : GroupLieAlgebra I K) (v : S.toSubmodule) :
    smoothLocallyFiniteDifferentialValue hρ X (v : V) =
      (finiteRepresentationDifferential hS S.toRepresentation hs X v : V) :=
  finiteDifferential_eq_of_mem _ S _ hS
    (smoothFiniteRepresentation_change_realScalars _ _ (hρ v).choose_spec.2.choose_spec)
    hs (hρ v).choose_spec.1 v.property X

/-- The differential of a smooth locally finite representation is the
orbit differential on any finite-dimensional smooth invariant subspace.

Blueprint: unitary_shimura.smooth_locally_finite_differential
-/
def smoothLocallyFiniteDifferential (hρ : IsSmoothLocallyFinite (I := I) ρ) :
    GroupLieAlgebra I K →ₗ[ℝ] Module.End ℂ V where
  toFun X :=
    { toFun := smoothLocallyFiniteDifferentialValue hρ X
      map_add' v w := by
        obtain ⟨S, hv, hS, hs⟩ := hρ v
        obtain ⟨T, hw, hT, ht⟩ := hρ w
        have hs : IsSmoothFiniteRepresentation (I := I) hS S.toRepresentation :=
          smoothFiniteRepresentation_change_realScalars hS S.toRepresentation hs
        have ht : IsSmoothFiniteRepresentation (I := I) hT T.toRepresentation :=
          smoothFiniteRepresentation_change_realScalars hT T.toRepresentation ht
        obtain ⟨hU, hu⟩ := isSmoothFiniteRepresentation_sup S T hS hT hs ht
        let U := S ⊔ T
        let x : U.toSubmodule := ⟨v, (show S ≤ U from le_sup_left) hv⟩
        let y : U.toSubmodule := ⟨w, (show T ≤ U from le_sup_right) hw⟩
        change smoothLocallyFiniteDifferentialValue hρ X ((x + y : U.toSubmodule) : V) =
          smoothLocallyFiniteDifferentialValue hρ X (x : V) +
            smoothLocallyFiniteDifferentialValue hρ X (y : V)
        rw [smoothLocallyFiniteDifferentialValue_eq hρ U hU hu X (x + y),
          smoothLocallyFiniteDifferentialValue_eq hρ U hU hu X x,
          smoothLocallyFiniteDifferentialValue_eq hρ U hU hu X y, map_add]
        rfl
      map_smul' c v := by
        obtain ⟨S, hv, hS, hs⟩ := hρ v
        have hs : IsSmoothFiniteRepresentation (I := I) hS S.toRepresentation :=
          smoothFiniteRepresentation_change_realScalars hS S.toRepresentation hs
        let x : S.toSubmodule := ⟨v, hv⟩
        change smoothLocallyFiniteDifferentialValue hρ X ((c • x : S.toSubmodule) : V) =
          c • smoothLocallyFiniteDifferentialValue hρ X (x : V)
        rw [smoothLocallyFiniteDifferentialValue_eq hρ S hS hs X (c • x),
          smoothLocallyFiniteDifferentialValue_eq hρ S hS hs X x, map_smul]
        rfl }
  map_add' X Y := by
    ext v
    obtain ⟨S, hv, hS, hs⟩ := hρ v
    have hs : IsSmoothFiniteRepresentation (I := I) hS S.toRepresentation :=
      smoothFiniteRepresentation_change_realScalars hS S.toRepresentation hs
    let x : S.toSubmodule := ⟨v, hv⟩
    change smoothLocallyFiniteDifferentialValue hρ (X + Y) (x : V) =
      smoothLocallyFiniteDifferentialValue hρ X (x : V) +
        smoothLocallyFiniteDifferentialValue hρ Y (x : V)
    simp only [smoothLocallyFiniteDifferentialValue_eq hρ S hS hs, map_add,
      LinearMap.add_apply, Submodule.coe_add]
  map_smul' r X := by
    ext v
    obtain ⟨S, hv, hS, hs⟩ := hρ v
    have hs : IsSmoothFiniteRepresentation (I := I) hS S.toRepresentation :=
      smoothFiniteRepresentation_change_realScalars hS S.toRepresentation hs
    let x : S.toSubmodule := ⟨v, hv⟩
    change smoothLocallyFiniteDifferentialValue hρ (r • X) (x : V) =
      r • smoothLocallyFiniteDifferentialValue hρ X (x : V)
    simp only [smoothLocallyFiniteDifferentialValue_eq hρ S hS hs, map_smul,
      LinearMap.smul_apply, Submodule.coe_smul_of_tower]

/-- On a finite-dimensional smooth invariant subspace the differential
agrees with the finite orbit differential under inclusion.

Blueprint: unitary_shimura.smooth_locally_finite_differential
-/
theorem smoothLocallyFiniteDifferential_apply_of_mem
    (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (S : Subrepresentation ρ) (hS : Module.Finite ℂ S.toSubmodule)
    (hs : IsSmoothFiniteRepresentation (I := I) hS S.toRepresentation)
    (X : GroupLieAlgebra I K) (v : S.toSubmodule) :
    smoothLocallyFiniteDifferential hρ X (v : V) =
      (finiteRepresentationDifferential hS S.toRepresentation hs X v : V) :=
  smoothLocallyFiniteDifferentialValue_eq hρ S hS hs X v

/-- An intertwiner from a smooth finite-dimensional representation to a
smooth locally finite representation intertwines the orbit differentials.

Blueprint: unitary_shimura.smooth_locally_finite_differential
-/
theorem smoothLocallyFiniteDifferential_natural_of_finite
    {τ : Representation ℂ K W} (hV : Module.Finite ℂ V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hτ : IsSmoothLocallyFinite (I := I) τ) (f : ρ.IntertwiningMap τ)
    (X : GroupLieAlgebra I K) (v : V) :
    f (finiteRepresentationDifferential hV ρ hρ X v) =
      smoothLocallyFiniteDifferential hτ X (f v) := by
  obtain ⟨hT, ht⟩ := isSmoothFiniteRepresentation_intertwiningMap_range hV hρ f
  let T := f.range
  let j : V →ₗ[ℂ] T.toSubmodule := f.toLinearMap.codRestrict _ fun w ↦ ⟨w, rfl⟩
  have hj (k : K) (w : V) :
      j (ρ k w) = T.toRepresentation k (j w) :=
    Subtype.ext (f.isIntertwining _ _ k w)
  change f (finiteRepresentationDifferential hV ρ hρ X v) =
    smoothLocallyFiniteDifferential hτ X (j v : W)
  rw [smoothLocallyFiniteDifferential_apply_of_mem hτ T hT ht X (j v)]
  exact congrArg (fun w : T.toSubmodule ↦ (w : W))
    (finiteRepresentationDifferential_natural_of_intertwining
      hT hV T.toRepresentation ρ ht hρ j hj X v)

/-- Differentiation is natural under intertwiners of smooth locally finite
representations.

Blueprint: unitary_shimura.smooth_locally_finite_differential
-/
theorem smoothLocallyFiniteDifferential_natural
    {τ : Representation ℂ K W} (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (hτ : IsSmoothLocallyFinite (I := I) τ) (f : ρ.IntertwiningMap τ)
    (X : GroupLieAlgebra I K) (v : V) :
    f (smoothLocallyFiniteDifferential hρ X v) =
      smoothLocallyFiniteDifferential hτ X (f v) := by
  obtain ⟨S, hv, hS, hs⟩ := hρ v
  have hs : IsSmoothFiniteRepresentation (I := I) hS S.toRepresentation :=
    smoothFiniteRepresentation_change_realScalars hS S.toRepresentation hs
  let fS : S.toRepresentation.IntertwiningMap τ :=
    ⟨f.toLinearMap.comp S.toSubmodule.subtype, fun k ↦ by
      ext w
      exact f.isIntertwining ρ τ k w.val⟩
  let x : S.toSubmodule := ⟨v, hv⟩
  change f (smoothLocallyFiniteDifferential hρ X (x : V)) =
    smoothLocallyFiniteDifferential hτ X (fS x)
  rw [smoothLocallyFiniteDifferential_apply_of_mem hρ S hS hs X x]
  exact smoothLocallyFiniteDifferential_natural_of_finite hS hs hτ fS X x

section Lie

attribute [local instance] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable [FiniteDimensional ℝ E] [I.Boundaryless] [LieGroup I ∞ K] [T2Space K]

/-- The differentiated smooth locally finite representation is a
representation of the real tangent Lie algebra.

Blueprint: unitary_shimura.smooth_locally_finite_differential
-/
def smoothLocallyFiniteLieAction (hρ : IsSmoothLocallyFinite (I := I) ρ) :
    GroupLieAlgebra I K →ₗ⁅ℝ⁆ Module.End ℂ V where
  __ := smoothLocallyFiniteDifferential hρ
  map_lie' {X Y} := by
    ext v
    obtain ⟨S, hv, hS, hs⟩ := hρ v
    have hs : IsSmoothFiniteRepresentation (I := I) hS S.toRepresentation :=
      smoothFiniteRepresentation_change_realScalars hS S.toRepresentation hs
    let x : S.toSubmodule := ⟨v, hv⟩
    let d := finiteRepresentationDifferential hS S.toRepresentation hs
    let D := smoothLocallyFiniteDifferential hρ
    have he (Z : GroupLieAlgebra I K) (w : S.toSubmodule) :
        D Z (w : V) = (d Z w : V) :=
      smoothLocallyFiniteDifferential_apply_of_mem hρ S hS hs Z w
    change D ⁅X, Y⁆ (x : V) = D X (D Y (x : V)) - D Y (D X (x : V))
    rw [he, he Y x, he X x, he X (d Y x), he Y (d X x)]
    exact congrArg (fun T : Module.End ℂ S.toSubmodule ↦ (T x : V))
      (finiteRepresentationDifferential_map_lie hS S.toRepresentation hs X Y)

@[simp]
theorem smoothLocallyFiniteLieAction_apply (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (X : GroupLieAlgebra I K) :
    smoothLocallyFiniteLieAction hρ X = smoothLocallyFiniteDifferential hρ X := rfl

end Lie

section Restriction

variable [LieGroup I ∞ K]

/-- Restriction along a smooth group homomorphism differentiates by the
actual tangent map of that homomorphism.

Blueprint: unitary_shimura.smooth_locally_finite_differential
-/
theorem smoothLocallyFiniteDifferential_comp_hom
    {E' H' C : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [Group C] [TopologicalSpace C] [ChartedSpace H' C] [LieGroup J ∞ C]
    (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (p : C →* K) (hp : ContMDiff J I ∞ p) (X : GroupLieAlgebra J C) :
    smoothLocallyFiniteDifferential (hρ.comp p hp) X =
      smoothLocallyFiniteDifferential hρ (LieGroups.homLieDifferential (I := J) (J := I) p X) := by
  ext v
  obtain ⟨S, hv, hS, hs⟩ := hρ v
  have hs : IsSmoothFiniteRepresentation (I := I) hS S.toRepresentation :=
    smoothFiniteRepresentation_change_realScalars hS S.toRepresentation hs
  let T : Subrepresentation (ρ.comp p) :=
    ⟨S.toSubmodule, fun c w hw ↦ S.apply_mem_toSubmodule (p c) hw⟩
  have ht : IsSmoothFiniteRepresentation (I := J) hS T.toRepresentation := hs.comp p hp
  rw [show v = (⟨v, hv⟩ : T.toSubmodule).val from rfl]
  rw [smoothLocallyFiniteDifferential_apply_of_mem (hρ.comp p hp) T hS ht X ⟨v, hv⟩]
  rw [smoothLocallyFiniteDifferential_apply_of_mem hρ S hS hs _ ⟨v, hv⟩]
  exact congrArg (fun A : Module.End ℂ S.toSubmodule ↦ (A ⟨v, hv⟩ : V))
    (finiteRepresentationDifferential_comp_hom I J hS S.toRepresentation hs p hp X)

/-- Conjugation by a group element acts on the differential through the
actual adjoint map of the group.

Blueprint: unitary_shimura.smooth_locally_finite_differential
-/
theorem smoothLocallyFiniteDifferential_adjoint
    (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (k : K) (X : GroupLieAlgebra I K) (v : V) :
    ρ k (smoothLocallyFiniteDifferential hρ X v) =
      smoothLocallyFiniteDifferential hρ (LieGroups.lieAdjoint (I := I) k X) (ρ k v) := by
  let p := (MulAut.conj k).toMonoidHom
  have hp : ContMDiff I I ∞ p := LieGroups.contMDiff_conjugation (I := I) k
  let a : Representation.IntertwiningMap ρ (ρ.comp p) :=
    ⟨ρ k, fun c ↦ by
      ext w
      change ρ k (ρ c w) = ρ (k * c * k⁻¹) (ρ k w)
      simp only [← Module.End.mul_apply, ← map_mul]
      simp [mul_assoc]⟩
  have h := smoothLocallyFiniteDifferential_natural hρ (hρ.comp p hp) a X v
  rw [smoothLocallyFiniteDifferential_comp_hom hρ p hp X] at h
  exact h

end Restriction

end Langlands.RealCoveringGroups
