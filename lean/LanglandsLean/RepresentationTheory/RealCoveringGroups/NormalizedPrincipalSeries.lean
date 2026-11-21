import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedInducedConstituent
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DifferentiatedInduction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraModules
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Smooth normalized principal series

The projection to the finite Cartan and the logarithm of the split torus
component are the supplied homomorphisms on the original inducing subgroup.
`Multiplicative` regards the additive Cartan Lie algebra as the codomain of
the logarithm homomorphism from the multiplicatively written Borel subgroup.
-/

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

variable {A M B V : Type*} [AddCommGroup A] [Module ℝ A]
  [Group M] [Group B] [AddCommGroup V] [Module ℂ V]

/-- The inducing action multiplies the action of the finite Cartan component
by the exponential of the parameter plus half the sum of the positive roots.

Blueprint: unitary_shimura.normalized_principal_series
-/
def normalizedInducingRepresentation (m : B →* M) (logA : B →* Multiplicative A)
    (δ : Representation ℂ M V) (positiveRoots : Finset (A →ₗ[ℝ] ℝ))
    (ν : A →ₗ[ℝ] ℂ) : Representation ℂ B V := by
  let ρ := (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ positiveRoots, α)
  exact {
    toFun := fun b ↦ Complex.exp ((ν + ρ) (logA b).toAdd) • δ (m b)
    map_one' := by simp
    map_mul' := fun b c ↦ by
      rw [m.map_mul, δ.map_mul, logA.map_mul, toAdd_mul, map_add, Complex.exp_add,
        smul_mul_smul_comm] }

/-- A continuous compact Cartan component and a smooth split component
give smooth normalized inducing orbit maps when the compact Cartan is discrete.

Blueprint: unitary_shimura.normalized_principal_series
-/
theorem contMDiff_normalizedInducingRepresentation
    {E H B A M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [Group B] [TopologicalSpace B] [ChartedSpace H B]
    (IB : ModelWithCorners ℝ E H)
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [Group M] [TopologicalSpace M] [DiscreteTopology M]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    (m : B →* M) (logA : B →* Multiplicative A) (δ : Representation ℂ M V)
    (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)
    (hm : Continuous m)
    (hlogA : ContMDiff IB 𝓘(ℝ, A) ∞ (fun b ↦ (logA b).toAdd)) (v : V) :
    ContMDiff IB 𝓘(ℝ, V) ∞ (fun b ↦ normalizedInducingRepresentation m logA δ positiveRoots ν b v) := by
  let ρ := (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ positiveRoots, α)
  let L : A →L[ℝ] ℂ := (ν + ρ).toContinuousLinearMap
  have hexp : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Complex.exp :=
    (Complex.contDiff_exp (𝕜 := ℝ)).contMDiff
  have hscalar := hexp.comp (L.contMDiff.comp hlogA)
  have hloc : IsLocallyConstant (fun b : B ↦ m b) :=
    (IsLocallyConstant.iff_continuous _).mpr hm
  intro b
  have hsmul : ContDiff ℝ ∞ (fun z : ℂ ↦ z • δ (m b) v) :=
    contDiff_smul_const _
  apply (hsmul.contMDiff.comp hscalar).contMDiffAt.congr_of_eventuallyEq
  refine (hloc.eventually_eq b).mono fun y hy ↦ ?_
  change Complex.exp (L (logA y).toAdd) • δ (m y) v =
    Complex.exp (L (logA y).toAdd) • δ (m b) v
  rw [hy]

/-- On a subgroup with trivial split torus component the inducing action is
the pullback of the prescribed finite Cartan representation.

Blueprint: unitary_shimura.normalized_principal_series
-/
theorem normalizedInducingRepresentation_comp {S : Type*} [Group S]
    (m : B →* M) (logA : B →* Multiplicative A)
    (δ : Representation ℂ M V) (positiveRoots : Finset (A →ₗ[ℝ] ℝ))
    (ν : A →ₗ[ℝ] ℂ) (i : S →* B) (hlog : logA.comp i = 1) :
    (normalizedInducingRepresentation m logA δ positiveRoots ν).comp i = δ.comp (m.comp i) := by
  ext x v
  have hlogx : logA (i x) = 1 := DFunLike.congr_fun hlog x
  simp [normalizedInducingRepresentation, hlogx]

/-- If the finite Cartan action is trivial on the image of the inducing
subgroup, restriction replaces it with the trivial action and retains the
parameter and the half-sum of positive roots.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem normalizedInducingRepresentation_comp_of_trivial_cartan {S : Type*} [Group S]
    (m : B →* M) (logA : B →* Multiplicative A) (δ : Representation ℂ M V)
    (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ) (j : S →* B)
    (hδ : ∀ x : S, δ (m (j x)) = 1) :
    (normalizedInducingRepresentation m logA δ positiveRoots ν).comp j =
      normalizedInducingRepresentation (m.comp j) (logA.comp j)
        (Representation.trivial ℂ M V) positiveRoots ν := by
  ext x v
  simp [normalizedInducingRepresentation, hδ, Representation.trivial]

section Smooth

variable {E H G W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (IG : ModelWithCorners ℝ E H)
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup IG ∞ G]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
  [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]

/-- The compact action of the normalized principal series on its smooth
compact-finite vectors in the equivariant-function realization.

Blueprint: unitary_shimura.normalized_principal_series
-/
def normalizedPrincipalSeries (B K : Subgroup G) (m : B →* M)
    (logA : B →* Multiplicative A) (δ : Representation ℂ M W)
    (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ) :=
  smoothFiniteCoinducedSubrepresentation IG K.subtype B.subtype
    (normalizedInducingRepresentation m logA δ positiveRoots ν)

attribute [local instance 100] LieRing.ofAssociativeRing

local instance (B K : Subgroup G) (m : B →* M) (logA : B →* Multiplicative A)
    (δ : Representation ℂ M W) (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ) :
    AddCommGroup (normalizedPrincipalSeries IG B K m logA δ positiveRoots ν).toSubmodule :=
  Submodule.addCommGroup (R := ℂ)
    (M := Representation.coindV B.subtype (normalizedInducingRepresentation m logA δ positiveRoots ν))
    (normalizedPrincipalSeries IG B K m logA δ positiveRoots ν).toSubmodule

/-- Evaluation at the identity bounds the multiplicity of every
finite-dimensional compact representation when the ambient group is the
product of the inducing and compact subgroups.

Blueprint: unitary_shimura.normalized_principal_series
-/
theorem finite_intertwiningMap_normalizedPrincipalSeries
    {X : Type*} [AddCommGroup X] [Module ℂ X] [Module.Finite ℂ X]
    (B K : Subgroup G)
    (m : B →* M) (logA : B →* Multiplicative A) (δ : Representation ℂ M W)
    (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)
    (hBK : ∀ g : G, ∃ (b : B) (k : K), (b : G) * (k : G) = g)
    (τ : Representation ℂ K X) :
    Module.Finite ℂ (τ.IntertwiningMap
      (normalizedPrincipalSeries IG B K m logA δ positiveRoots ν).toRepresentation) := by
  let P := normalizedPrincipalSeries IG B K m logA δ positiveRoots ν
  let S := P.toSubmodule
  let σ := normalizedInducingRepresentation m logA δ positiveRoots ν
  let L : τ.IntertwiningMap P.toRepresentation →ₗ[ℂ] (X →ₗ[ℂ] W) :=
    { toFun := fun f ↦ (LinearMap.proj (1 : G)).comp
        ((Representation.coindV B.subtype σ).subtype.comp (S.subtype.comp f.toLinearMap))
      map_add' := by intro f f'; ext v; rfl
      map_smul' := by intro c f; ext v; rfl }
  have hL : Function.Injective L := by
    intro f f' he
    ext v g
    obtain ⟨b, k, rfl⟩ := hBK g
    have heval (a : τ.IntertwiningMap P.toRepresentation) :
        (a v).val.val ((b : G) * (k : G)) = σ b ((L a) (τ k v)) := by
      have hk := congrArg (fun w : S ↦ w.val.val (1 : G))
        (a.isIntertwining τ P.toRepresentation k v)
      change (a (τ k v)).val.val 1 = (a v).val.val (1 * (k : G)) at hk
      rw [one_mul] at hk
      exact ((a v).val.property b (k : G)).trans (congrArg (σ b) hk.symm)
    exact (heval f).trans ((congrArg (fun J : X →ₗ[ℂ] W ↦ σ b (J (τ k v))) he).trans
      (heval f').symm)
  exact FiniteDimensional.of_injective L hL

/-- Evaluation at the identity gives finite compact multiplicities when
the ambient group is the product of the inducing and compact subgroups.

Blueprint: unitary_shimura.normalized_principal_series
-/
theorem isAdmissible_normalizedPrincipalSeries {EK HK : Type*}
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    (B K : Subgroup G) (IK : ModelWithCorners ℝ EK HK) [ChartedSpace HK K]
    (m : B →* M) (logA : B →* Multiplicative A) (δ : Representation ℂ M W)
    (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)
    (hBK : ∀ g : G, ∃ (b : B) (k : K), (b : G) * (k : G) = g) :
    IsAdmissible (I := IK) (normalizedPrincipalSeries IG B K m logA δ positiveRoots ν).toRepresentation := by
  intro τ _ _
  exact finite_intertwiningMap_normalizedPrincipalSeries IG B K m logA δ positiveRoots ν hBK τ.ρ

variable [CompleteSpace E] [FiniteDimensional ℝ E]

local instance principalSeriesLieGroup : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

/-- The complex Lie action on the normalized principal series is the
complexification of differentiation of its right translations.

Blueprint: unitary_shimura.normalized_principal_series
-/
def normalizedPrincipalSeriesLieAction (B K : Subgroup G) (m : B →* M)
    (logA : B →* Multiplicative A) (δ : Representation ℂ M W)
    (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ) :
    (ℂ ⊗[ℝ] GroupLieAlgebra IG G) →ₗ⁅ℂ⁆
      Module.End ℂ (normalizedPrincipalSeries IG B K m logA δ positiveRoots ν).toSubmodule :=
  differentiatedInducedAction (I := IG) K.subtype B.subtype
    (normalizedInducingRepresentation m logA δ positiveRoots ν)

set_option backward.isDefEq.respectTransparency false in
/-- A central element of the ambient group lying in the finite Cartan acts
on the normalized principal series and on every joint subquotient by the
same scalar as on the inducing type.

Blueprint: unitary_shimura.normalized_principal_series
-/
theorem normalizedPrincipalSeries_jointAction_globalCenter
    (B K M : Subgroup G) (hMB : M ≤ B) (hMK : M ≤ K) (hZ : Subgroup.center G ≤ M)
    (m : B →* M) (logA : B →* Multiplicative A) (δ : Representation ℂ M W)
    (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)
    (hret : m.comp (Subgroup.inclusion hMB) = MonoidHom.id M)
    (hlogM : logA.comp (Subgroup.inclusion hMB) = 1)
    (χ : Subgroup.center G →* ℂˣ)
    (hχ : ∀ z : Subgroup.center G, ∀ w : W,
      δ (Subgroup.inclusion hZ z) w = (χ z : ℂ) • w) :
    let P := normalizedPrincipalSeries IG B K m logA δ positiveRoots ν
    let d := normalizedPrincipalSeriesLieAction IG B K m logA δ positiveRoots ν
    let R := jointActionAlgebra P.toRepresentation d
    ∀ (U : Type*) [AddCommGroup U] [Module ℂ U] [Module R U] [IsScalarTower ℂ R U]
      (z : Subgroup.center G) (u : U),
      algebraActionRepresentation (jointActionCompactHom P.toRepresentation d) U
        (Subgroup.inclusion (hZ.trans hMK) z) u = (χ z : ℂ) • u := by
  intro P d R U _ _ _ _ z u
  let σ := normalizedInducingRepresentation m logA δ positiveRoots ν
  let zM : M := Subgroup.inclusion hZ z
  let zB : B := Subgroup.inclusion hMB zM
  let zK : K := Subgroup.inclusion (hZ.trans hMK) z
  have hs : σ.comp (Subgroup.inclusion hMB) = δ := by
    change (normalizedInducingRepresentation m logA δ positiveRoots ν).comp _ = _
    rw [normalizedInducingRepresentation_comp m logA δ positiveRoots ν _ hlogM,
      hret, MonoidHom.comp_id]
  have hscalar (w : W) : σ zB w = (χ z : ℂ) • w :=
    (DFunLike.congr_fun (DFunLike.congr_fun hs zM) w).trans (hχ z w)
  have hzR : jointActionCompactHom P.toRepresentation d zK = algebraMap ℂ R (χ z : ℂ) := by
    apply Subtype.ext
    apply LinearMap.ext
    intro w
    change P.toRepresentation zK w = (χ z : ℂ) • w
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change w.val.val (x * (z : G)) = (χ z : ℂ) • w.val.val x
    rw [Subgroup.mem_center_iff.mp z.property x]
    exact (w.val.property zB x).trans (hscalar (w.val.val x))
  change jointActionCompactHom P.toRepresentation d zK • u = (χ z : ℂ) • u
  rw [hzR, IsScalarTower.algebraMap_smul]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- For a smooth compact inclusion and a product decomposition, the
normalized principal series satisfies the Harish-Chandra conditions
if and only if its differentiated Lie action is finitely generated.

Blueprint: unitary_shimura.normalized_principal_series
-/
theorem isHarishChandraModule_normalizedPrincipalSeries_iff {EK HK : Type*}
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    [CompleteSpace EK] [FiniteDimensional ℝ EK] [T2Space G]
    (B K : Subgroup G) (IK : ModelWithCorners ℝ EK HK) [ChartedSpace HK K]
    [LieGroup IK ∞ K] [T2Space K] [CompactSpace K]
    (m : B →* M) (logA : B →* Multiplicative A) (δ : Representation ℂ M W)
    (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)
    (hi : ContMDiff IK IG ∞ (K.subtype : K → G))
    (hBK : ∀ g : G, ∃ (b : B) (k : K), (b : G) * (k : G) = g) :
    let P := normalizedPrincipalSeries IG B K m logA δ positiveRoots ν
    let d := normalizedPrincipalSeriesLieAction IG B K m logA δ positiveRoots ν
    IsHarishChandraModule (IG := IG) (IK := IK) K.subtype P.toRepresentation d ↔
      IsFinitelyGeneratedLieAction d := by
  intro P d
  constructor
  · exact fun h ↦ h.2.2.2.2.2.2
  · intro h
    let σ := normalizedInducingRepresentation m logA δ positiveRoots ν
    have hker : Finite K.subtype.ker := by
      rw [Subgroup.ker_subtype]
      infer_instance
    refine ⟨hi, hker, isSmoothLocallyFinite_smoothFiniteCoinduced IG IK K.subtype B.subtype σ hi,
      isAdmissible_normalizedPrincipalSeries IG B K IK m logA δ positiveRoots ν hBK, ?_, ?_, h⟩
    · intro k X v
      exact differentiatedInducedAction_covariant K.subtype B.subtype σ k X v
    · intro S hS hsm v X
      exact differentiatedInducedAction_eq_finiteOrbitDerivative K.subtype B.subtype σ hi S hS hsm v X

section SimpleSubquotient

set_option quotPrecheck false

variable {EK HK S Q : Type*}
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  [CompleteSpace EK] [FiniteDimensional ℝ EK] [T2Space G]
  (B K : Subgroup G) (IK : ModelWithCorners ℝ EK HK) [ChartedSpace HK K]
  [LieGroup IK ∞ K] [T2Space K] [CompactSpace K]
  (m : B →* M) (logA : B →* Multiplicative A) (δ : Representation ℂ M W)
  (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)

local notation "P₀" => normalizedPrincipalSeries IG B K m logA δ positiveRoots ν
local notation "d₀" => normalizedPrincipalSeriesLieAction IG B K m logA δ positiveRoots ν
local notation "J₀" => jointActionAlgebra (P₀).toRepresentation d₀
local notation "κ₀" => jointActionCompactHom (P₀).toRepresentation d₀

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Every simple subquotient of the normalized principal series satisfies the
Harish-Chandra conditions under smooth compact inclusion and $G=BK$.

Blueprint: unitary_shimura.normalized_principal_series
-/
theorem normalizedPrincipalSeries_simpleSubquotient_isHarishChandraModule
    (hi : ContMDiff IK IG ∞ (K.subtype : K → G))
    (hBK : ∀ g : G, ∃ (b : B) (k : K), (b : G) * (k : G) = g)
    [AddCommGroup S] [Module ℂ S] [Module ℝ S] [IsScalarTower ℝ ℂ S]
    [AddCommGroup Q] [Module ℂ Q] [Module ℝ Q] [IsScalarTower ℝ ℂ Q]
    [Module J₀ S] [IsScalarTower ℂ J₀ S] [Module J₀ Q] [IsScalarTower ℂ J₀ Q]
    [IsSimpleModule J₀ Q]
    (j : S →ₗ[J₀] (P₀).toSubmodule) (hj : Function.Injective j)
    (q : S →ₗ[J₀] Q) (hq : Function.Surjective q) :
    IsHarishChandraModule (IG := IG) (IK := IK) K.subtype
      (algebraActionRepresentation (A := J₀) κ₀ Q)
      (jointActionModuleLieHom (P₀).toRepresentation d₀ Q) := by
  let σ := normalizedInducingRepresentation m logA δ positiveRoots ν
  have hker : Finite K.subtype.ker := by
    rw [Subgroup.ker_subtype]
    infer_instance
  refine isHarishChandraModule_jointActionModuleLieHom_of_simpleSubquotient
    (P₀).toRepresentation d₀ K.subtype hi hker
    (isSmoothLocallyFinite_smoothFiniteCoinduced IG IK K.subtype B.subtype σ hi)
    (isAdmissible_normalizedPrincipalSeries IG B K IK m logA δ positiveRoots ν hBK) ?_ ?_ j hj q hq
  · intro k X
    exact LinearMap.ext fun v ↦ differentiatedInducedAction_covariant K.subtype B.subtype σ k X v
  · intro U _ _ _ _ τ hU hSm f v X
    exact differentiatedInducedAction_intertwiningMap_finiteOrbitDerivative
      K.subtype B.subtype σ hi τ hU hSm f v X

end SimpleSubquotient

/-- The normalized principal series with its differentiated complex Lie action
has a distinguished simple subquotient under the smooth Iwasawa factorization.

Blueprint: unitary_shimura.normalized_principal_series
-/
theorem exists_distinguished_normalizedPrincipalSeries {EB HB EK HK : Type*}
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    (B K : Subgroup G) (IB : ModelWithCorners ℝ EB HB) (IK : ModelWithCorners ℝ EK HK)
    [ChartedSpace HB B] [ChartedSpace HK K] [LieGroup IK ∞ K] [T2Space K] [CompactSpace K]
    (m : B →* M) (logA : B →* Multiplicative A) (δ : Representation ℂ M W)
    (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)
    (hi : ContMDiff IK IG ∞ (K.subtype : K → G))
    (b : G → B) (k : G → K) (hBK : ∀ x, (b x : G) * (k x : G) = x)
    (hb : ContMDiff IG IB ∞ b) (hk : ContMDiff IG IK ∞ k)
    (hσ : ∀ v : W, ContMDiff IB 𝓘(ℝ, W) ∞
      (fun p : B ↦ normalizedInducingRepresentation m logA δ positiveRoots ν p v))
    (μ : Representation ℂ K W) [Representation.IsIrreducible (μ.comp (B.comap K.subtype).subtype)]
    (hμ : ∀ v : W, ContMDiff IK 𝓘(ℝ, W) ∞ (fun u : K ↦ μ u v))
    (hlog : logA.comp (K.subtype.subgroupComap B) = 1)
    (hres : δ.comp (m.comp (K.subtype.subgroupComap B)) = μ.comp (B.comap K.subtype).subtype) :
    HasDistinguishedJointTypeSubquotient μ
      (normalizedPrincipalSeries IG B K m logA δ positiveRoots ν).toRepresentation
      (normalizedPrincipalSeriesLieAction IG B K m logA δ positiveRoots ν) := by
  apply exists_distinguished_smoothFiniteCoinduced IG B K IB IK _ hi b k hBK hb hk hσ μ hμ _
    (normalizedPrincipalSeriesLieAction IG B K m logA δ positiveRoots ν)
  rw [normalizedInducingRepresentation_comp m logA δ positiveRoots ν _ hlog, hres]

end Smooth

end Langlands.RealCoveringGroups
