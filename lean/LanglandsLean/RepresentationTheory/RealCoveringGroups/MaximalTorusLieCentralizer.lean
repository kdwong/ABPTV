import LanglandsLean.RepresentationTheory.RealCoveringGroups.MaximalConnectedAbelian
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponentialLocal
import LieGroups.ConnectedGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanDecomposition
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringDifferential

/-!
# Self-centralization from the original torus inclusion

Home node: unitary_shimura.maximal_torus_lie_centralizer.
The Lie subalgebra is the image of the actual smooth inclusion differential.
Connected generation and maximality put the centralizing exponential curve
in the original subgroup; smooth cancellation then gives its actual tangent.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

local instance maximalTorusCentralizerRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {E H K ET HT R : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
  [ChartedSpace H K] [LieGroup I ∞ K]
  [NormedAddCommGroup ET] [NormedSpace ℝ ET] [FiniteDimensional ℝ ET]
  [TopologicalSpace HT] {IT : ModelWithCorners ℝ ET HT} [IT.Boundaryless]
  [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

local instance maximalTorusCentralizerComplete : CompleteSpace E :=
  FiniteDimensional.complete ℝ E
local instance maximalTorusCentralizerCompleteTorus : CompleteSpace ET :=
  FiniteDimensional.complete ℝ ET

omit [IsTopologicalGroup K] in
private theorem commute_exp_of_adjoint_eq (g : K) (X : GroupLieAlgebra I K)
    (hfix : LieGroups.lieAdjoint (I := I) g X = X) :
    Commute g (lieGroupExp (I := I) X) := by
  have h := lieGroupExp_naturality (MulAut.conj g).toMonoidHom
    (LieGroups.contMDiff_conjugation (I := I) g) X
  change g * lieGroupExp X * g⁻¹ = lieGroupExp (LieGroups.lieAdjoint (I := I) g X) at h
  rw [hfix] at h
  exact mul_inv_eq_iff_eq_mul.mp h

/-- The actual differential image of a maximal connected abelian Lie
subgroup contains every ambient tangent vector centralizing that image.
Maximality among closed connected abelian subgroups suffices.

Blueprint: unitary_shimura.maximal_torus_lie_centralizer
-/
theorem mem_range_torusDifferential_of_lie_eq_zero
    (ρ : K →* Rˣ) (hρ : ContMDiff I 𝓘(ℝ, R) ∞ ρ) [Finite ρ.ker]
    (T : Subgroup K) [ChartedSpace HT T] [LieGroup IT ∞ T]
    (hi : ContMDiff IT I ∞ T.subtype)
    (hconn : IsConnected (T : Set K))
    (hab : ∀ x ∈ T, ∀ y ∈ T, Commute x y)
    (hmax : ∀ S : Subgroup K, T ≤ S → IsClosed (S : Set K) →
      IsConnected (S : Set K) → (∀ x ∈ S, ∀ y ∈ S, Commute x y) → S = T) :
    let d := LieGroups.homLieHom T.subtype hi
    ∀ X : GroupLieAlgebra I K,
      (∀ Y : GroupLieAlgebra IT T, ⁅X, d Y⁆ = 0) → X ∈ d.range := by
  intro d X hcentral
  let : ConnectedSpace T := isConnected_iff_connectedSpace.mp hconn
  let : Finite T.subtype.ker := by
    rw [T.subtype.ker_eq_bot_iff.mpr Subtype.coe_injective]
    infer_instance
  have hdi := injective_mfderiv_of_finite_ker T.subtype hi
  let γ (t : ℝ) := lieGroupExp (I := I) (t • X)
  let S := Subgroup.centralizer (Set.range γ)
  have hTexp (Y : GroupLieAlgebra IT T) : lieGroupExp (I := I) (d Y) ∈ S := by
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨t, rfl⟩
    have hYX : ⁅d Y, X⁆ = 0 := by rw [← lie_skew (d Y) X, hcentral Y, neg_zero]
    have hc : ⁅d Y, ⁅d Y, ⁅d Y, X⁆⁆⁆ = -⁅d Y, X⁆ := by
      rw [hYX, lie_zero, lie_zero, neg_zero]
    have hfix : LieGroups.lieAdjoint (I := I) (lieGroupExp (I := I) (d Y)) X = X := by
      simpa only [one_smul, hYX, lie_zero, smul_zero, add_zero] using
        lieAdjoint_lieGroupExp_smul_eq_of_cubic_of_finite_ker ρ hρ (d Y) X hc 1
    exact (commute_exp_of_adjoint_eq (lieGroupExp (I := I) (d Y)) (t • X)
      (by rw [map_smul, hfix])).symm.eq
  have htop : S.comap T.subtype = ⊤ := by
    apply LieGroups.subgroup_eq_top_of_lieExp_mem (I := IT)
    intro Y
    change T.subtype (LieGroups.lieExp Y) ∈ S
    rw [← lieGroupExp_eq_lieExp, lieGroupExp_naturality T.subtype hi]
    exact hTexp Y
  have hTS : T ≤ S := by
    intro t ht
    have h : (⟨t, ht⟩ : T) ∈ S.comap T.subtype := by rw [htop]; trivial
    exact h
  have hcomm : ∀ t ∈ T, ∀ s, Commute t (γ s) := by
    intro t ht s
    exact (show Commute (γ s) t from
      (Subgroup.mem_centralizer_iff.mp (hTS ht)) (γ s) ⟨s, rfl⟩).symm
  have hγ : ∀ t, γ t ∈ T := oneParameter_mem_of_maximal_closed_connected_abelian
    T hconn hab hmax γ (contMDiff_lieGroupExp_smul (I := I) X).continuous
    (by simp only [γ, zero_smul, lieGroupExp_zero])
    (fun s t ↦ lieGroupExp_smul_add X s t) hcomm
  let η (t : ℝ) : T := ⟨γ t, hγ t⟩
  have hη0 : η 0 = 1 := by
    apply Subtype.ext
    change lieGroupExp (I := I) ((0 : ℝ) • X) = (1 : K)
    rw [zero_smul, lieGroupExp_zero]
  have hcomp : (T.subtype : T → K) ∘ η = γ := rfl
  have hηc : Continuous η := (contMDiff_lieGroupExp_smul (I := I) X).continuous.subtype_mk _
  have hηs : ContMDiffAt 𝓘(ℝ, ℝ) IT ∞ η 0 := by
    apply contMDiffAt_of_comp_of_injective_mfderiv (I := IT) (J := I)
      (K := 𝓘(ℝ, ℝ)) (f := T.subtype)
    · rw [hη0]
      exact hi.contMDiffAt
    · rw [hη0]
      exact hdi
    · exact hηc.continuousAt
    · rw [hcomp]
      exact (contMDiff_lieGroupExp_smul (I := I) X).contMDiffAt
  refine ⟨mfderiv 𝓘(ℝ, ℝ) IT η 0 (1 : ℝ), ?_⟩
  have hchain := mfderiv_comp_apply_of_eq (x := (0 : ℝ))
    (hi.mdifferentiableAt (x := (1 : T)) (by simp))
    (hηs.mdifferentiableAt (by simp)) hη0 (1 : ℝ)
  rw [hcomp, mfderiv_lieGroupExp_smul_zero] at hchain
  exact hchain.symm

/-- Identifying the actual torus differential image with the original
inverse-image Cartan derives the fundamental-Cartan centralizer hypothesis.

Blueprint: unitary_shimura.maximal_torus_lie_centralizer
-/
theorem fixedPart_centralizes_iff_mem_of_maximal_torus
    (ρ : K →* Rˣ) (hρ : ContMDiff I 𝓘(ℝ, R) ∞ ρ) [Finite ρ.ker]
    (T : Subgroup K) [ChartedSpace HT T] [LieGroup IT ∞ T]
    (hi : ContMDiff IT I ∞ T.subtype)
    (hconn : IsConnected (T : Set K))
    (hab : ∀ x ∈ T, ∀ y ∈ T, Commute x y)
    (hmax : ∀ S : Subgroup K, T ≤ S → IsClosed (S : Set K) →
      IsConnected (S : Set K) → (∀ x ∈ S, ∀ y ∈ S, Commute x y) → S = T)
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [LieAlgebra.IsSemisimple ℝ L] (θ : L ≃ₗ⁅ℝ⁆ L)
    (d : GroupLieAlgebra I K →ₗ⁅ℝ⁆ L) (hd : Function.Injective d)
    (hr : LinearMap.range d.toLinearMap = (fixedLieSubalgebra θ).toSubmodule)
    (b : LieSubalgebra ℝ L) [b.IsCartanSubalgebra]
    (hT : b.comap d = (LieGroups.homLieHom T.subtype hi).range) :
    ∀ x : fixedLieSubalgebra θ,
      (∀ y ∈ b ⊓ fixedLieSubalgebra θ, ⁅(x : L), y⁆ = 0) ↔ (x : L) ∈ b := by
  let dT := LieGroups.homLieHom T.subtype hi
  have hfixed (X : GroupLieAlgebra I K) : d X ∈ fixedLieSubalgebra θ := by
    change d X ∈ (fixedLieSubalgebra θ).toSubmodule
    rw [← hr]
    exact ⟨X, rfl⟩
  intro x
  constructor
  · intro hx
    have hxr : (x : L) ∈ LinearMap.range d.toLinearMap := by rw [hr]; exact x.property
    obtain ⟨X, hX⟩ := hxr
    change d X = (x : L) at hX
    have hc : ∀ Y : GroupLieAlgebra IT T, ⁅X, dT Y⁆ = 0 := by
      intro Y
      have hY : dT Y ∈ b.comap d := hT.symm ▸
        (show dT Y ∈ (LieGroups.homLieHom T.subtype hi).range from ⟨Y, rfl⟩)
      apply hd
      rw [d.map_lie, hX, map_zero]
      exact hx (d (dT Y)) ⟨hY, hfixed _⟩
    have hXm := mem_range_torusDifferential_of_lie_eq_zero ρ hρ T hi hconn hab hmax X hc
    have hXb : X ∈ b.comap d := hT.symm ▸ hXm
    change d X ∈ b at hXb
    rwa [hX] at hXb
  · intro hx y hy
    exact congrArg Subtype.val
      (trivial_lie_zero b b (⟨(x : L), hx⟩ : b) (⟨y, hy.1⟩ : b))

end Langlands.RealCoveringGroups
