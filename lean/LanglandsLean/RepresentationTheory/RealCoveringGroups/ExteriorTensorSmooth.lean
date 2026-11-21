import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorCompactOrbit
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactTypeLevel

/-! # Smoothness of the compact exterior tensor action

Home node: unitary_shimura.exterior_tensor_smooth.
-/

noncomputable section

open Matrix Module Set
open scoped BigOperators ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

variable {ι Γ E H : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [Group Γ] [TopologicalSpace Γ] [ChartedSpace H Γ]
  {I : ModelWithCorners ℝ E H}

local notation "SO" => (Matrix.specialOrthogonalGroup ι ℝ : Type _)
local notation "W[" j "]" => (⋀[ℂ]^j (ι → ℂ))
local notation "V[" j "]" => (W[j] ⊗[ℂ] W[j])
local notation "L[" j "," x "]" => compactExteriorTensorOrbitSpan j x

local instance exteriorTensorSmoothRealModule (j : ℕ) : Module ℝ V[j] :=
  Module.restrictScalars ℝ ℂ V[j]

local instance exteriorTensorSmoothScalarTower (j : ℕ) : IsScalarTower ℝ ℂ V[j] :=
  IsScalarTower.restrictScalars ℝ ℂ V[j]

/-- The exterior power of a complex matrix representation.

Blueprint: unitary_shimura.exterior_tensor_smooth
-/
def matrixExteriorPowerRepresentation (r : Γ →* Matrix ι ι ℂ) (j : ℕ) :
    Representation ℂ Γ W[j] where
  toFun g := exteriorPower.map j (r g).toLin'
  map_one' := by rw [map_one, Matrix.toLin'_one, exteriorPower.map_id]; rfl
  map_mul' g h := by rw [map_mul, Matrix.toLin'_mul, exteriorPower.map_comp]; rfl

/-- The tensor product of exterior powers of two complex matrix representations
in the same degree.

Blueprint: unitary_shimura.exterior_tensor_smooth
-/
def matrixExteriorTensorProductRepresentation (r s : Γ →* Matrix ι ι ℂ) (j : ℕ) :
    Representation ℂ Γ V[j] :=
  (matrixExteriorPowerRepresentation r j).tprod (matrixExteriorPowerRepresentation s j)

/-- The tensor product of exterior powers in two prescribed degrees.

Blueprint: unitary_shimura.exterior_tensor_smooth
-/
def matrixExteriorTensorOfDegrees (r s : Γ →* Matrix ι ι ℂ) (j k : ℕ) :
    Representation ℂ Γ (W[j] ⊗[ℂ] W[k]) :=
  (matrixExteriorPowerRepresentation r j).tprod (matrixExteriorPowerRepresentation s k)

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
private theorem contMDiff_exteriorPower_basisCoeff
    (d : ℕ) (f : Γ →* Matrix ι ι ℂ)
    (hf : ∀ a b, ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g : Γ ↦ f g a b))
    (S T : powersetCard ι d) :
    let e := (Pi.basisFun ℂ ι).exteriorPower d
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g : Γ ↦ e.repr (matrixExteriorPowerRepresentation f d g (e T)) S) := by
  intro e
  let : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := ⟨by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contDiff_mul.contMDiff⟩
  have hMinor (g : Γ) : e.repr (matrixExteriorPowerRepresentation f d g (e T)) S =
        (Matrix.of fun a l : Fin d ↦
          (f g (powersetCard.ofFinEmbEquiv.symm S l)
            (powersetCard.ofFinEmbEquiv.symm T a))).det := by
    dsimp only [e, matrixExteriorPowerRepresentation, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [exteriorPower.basis_repr_apply, exteriorPower.basis_apply,
      exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti,
      exteriorPower.ιMultiDual_apply_ιMulti]
    congr 1
    ext a l
    simp only [Matrix.of_apply, Function.comp_apply, Basis.coord_apply, Pi.basisFun_repr,
      Matrix.toLin'_apply, Pi.basisFun_apply, Matrix.mulVec_single_one, Matrix.col_apply]
  simp_rw [hMinor, Matrix.det_apply', Matrix.of_apply]
  apply contMDiff_finsetSum
  intro p _
  apply contMDiff_const.mul
  apply contMDiff_finsetProd
  intro a _
  exact hf _ _

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Smooth entries in both matrix representations imply smoothness of the
tensor product of their exterior powers.

Blueprint: unitary_shimura.exterior_tensor_smooth
-/
theorem isSmoothFiniteRepresentation_tprod_matrixExteriorPowers
    {κ : Type*} [Fintype κ] [DecidableEq κ] [LinearOrder κ]
    (r : Γ →* Matrix ι ι ℂ) (s : Γ →* Matrix κ κ ℂ) (j k : ℕ)
    (hV : Module.Finite ℂ (W[j] ⊗[ℂ] (⋀[ℂ]^k (κ → ℂ))))
    (hr : ∀ a b, ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g : Γ ↦ r g a b))
    (hs : ∀ a b, ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g : Γ ↦ s g a b)) :
    IsSmoothFiniteRepresentation (K := Γ) (W := W[j] ⊗[ℂ] (⋀[ℂ]^k (κ → ℂ))) (I := I) hV
      ((matrixExteriorPowerRepresentation r j).tprod (matrixExteriorPowerRepresentation s k)) := by
  let : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := ⟨by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contDiff_mul.contMDiff⟩
  let e := (Pi.basisFun ℂ ι).exteriorPower j
  let f := (Pi.basisFun ℂ κ).exteriorPower k
  let b := Basis.tensorProduct e f
  let A := matrixExteriorPowerRepresentation r j
  let B := matrixExteriorPowerRepresentation s k
  let ρ := A.tprod B
  have hTensor (S T : powersetCard ι j × powersetCard κ k) :
      ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g : Γ ↦ b.repr (ρ g (b T)) S) := by
    rcases S with ⟨S₁, S₂⟩
    rcases T with ⟨T₁, T₂⟩
    have h (g : Γ) :
        b.repr (ρ g (b (T₁, T₂))) (S₁, S₂) =
          f.repr (B g (f T₂)) S₂ * e.repr (A g (e T₁)) S₁ := by
      rw [show ρ g (b (T₁, T₂)) = A g (e T₁) ⊗ₜ[ℂ] B g (f T₂) by
        rw [show b (T₁, T₂) = e T₁ ⊗ₜ[ℂ] f T₂ from Basis.tensorProduct_apply' _ _ _]
        exact TensorProduct.map_tmul _ _ _ _]
      exact Basis.tensorProduct_repr_tmul_apply e f _ _ _ _
    simp_rw [h]
    exact (contMDiff_exteriorPower_basisCoeff k s hs S₂ T₂).mul
      (contMDiff_exteriorPower_basisCoeff j r hr S₁ T₁)
  refine (isSmoothFiniteRepresentation_iff_contMDiff
    (K := Γ) (W := W[j] ⊗[ℂ] (⋀[ℂ]^k (κ → ℂ))) (I := I)
    (F := (powersetCard ι j × powersetCard κ k) → ℂ) hV ρ b.equivFun).mpr ?_
  intro v
  apply contMDiff_pi_space.mpr
  intro S
  have hSum (g : Γ) :
      b.equivFun (ρ g v) S = ∑ T, b.repr v T * b.repr (ρ g (b T)) S := by
    let L : W[j] ⊗[ℂ] (⋀[ℂ]^k (κ → ℂ)) →ₗ[ℂ] ℂ := (b.coord S).comp (ρ g)
    change L v = _
    calc
      L v = L (∑ T, b.repr v T • b T) := congrArg L (b.sum_repr v).symm
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, L, LinearMap.comp_apply,
        Basis.coord_apply]
  simp_rw [hSum]
  exact contMDiff_finsetSum (fun T _ ↦ contMDiff_const.mul (hTensor S T))

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Smooth entries in two matrix actions on a common coordinate space imply
smoothness of the tensor product of their exterior powers.

Blueprint: unitary_shimura.exterior_tensor_smooth
-/
theorem isSmoothFiniteRepresentation_matrixExteriorTensorOfDegrees
    (r s : Γ →* Matrix ι ι ℂ) (j k : ℕ) (hV : Module.Finite ℂ (W[j] ⊗[ℂ] W[k]))
    (hr : ∀ a b, ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g : Γ ↦ r g a b))
    (hs : ∀ a b, ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g : Γ ↦ s g a b)) :
    IsSmoothFiniteRepresentation (K := Γ) (W := W[j] ⊗[ℂ] W[k]) (I := I) hV
      (matrixExteriorTensorOfDegrees r s j k) :=
  isSmoothFiniteRepresentation_tprod_matrixExteriorPowers (ι := ι) (κ := ι) (I := I)
    r s j k hV hr hs

/-- Smooth entries in both matrix representations imply smoothness of the
tensor product of their exterior powers.

Blueprint: unitary_shimura.exterior_tensor_smooth
-/
theorem isSmoothFiniteRepresentation_matrixExteriorTensorProduct
    (r s : Γ →* Matrix ι ι ℂ) (j : ℕ) (hV : Module.Finite ℂ V[j])
    (hr : ∀ a b, ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g : Γ ↦ r g a b))
    (hs : ∀ a b, ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g : Γ ↦ s g a b)) :
    IsSmoothFiniteRepresentation (K := Γ) (W := V[j]) (I := I) hV
      (matrixExteriorTensorProductRepresentation r s j) :=
  isSmoothFiniteRepresentation_matrixExteriorTensorOfDegrees r s j j hV hr hs


/-- The tensor square of the exterior power of a complex matrix representation.

Blueprint: unitary_shimura.exterior_tensor_smooth
-/
def matrixExteriorTensorRepresentation (r : Γ →* Matrix ι ι ℂ) (j : ℕ) :
    Representation ℂ Γ V[j] :=
  matrixExteriorTensorProductRepresentation r r j

/-- Smooth complex matrix entries imply smoothness of the exterior tensor square.

Blueprint: unitary_shimura.exterior_tensor_smooth
-/
theorem isSmoothFiniteRepresentation_matrixExteriorTensor
    (r : Γ →* Matrix ι ι ℂ) (j : ℕ) (hV : Module.Finite ℂ V[j])
    (hEntry : ∀ a b, ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g : Γ ↦ r g a b)) :
    IsSmoothFiniteRepresentation (K := Γ) (W := V[j]) (I := I) hV
      (matrixExteriorTensorRepresentation r j) :=
  isSmoothFiniteRepresentation_matrixExteriorTensorProduct r r j hV hEntry hEntry

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Smooth matrix entries of a homomorphism to the special orthogonal group
give a smooth pullback of the exterior tensor representation.

Blueprint: unitary_shimura.exterior_tensor_smooth
-/
theorem isSmoothFiniteRepresentation_compactExteriorTensor_comp
    (r : Γ →* SO) (j : ℕ) (hV : Module.Finite ℂ V[j])
    (hEntry : ∀ a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : Γ ↦ (r g).val a b)) :
    IsSmoothFiniteRepresentation (K := Γ) (W := V[j]) (I := I) hV
      ((compactExteriorTensorRepresentation (ι := ι) j).comp r) := by
  let C : Matrix ι ι ℝ →+* Matrix ι ι ℂ := (algebraMap ℝ ℂ).mapMatrix
  let f : Γ →* Matrix ι ι ℂ := C.toMonoidHom.comp
    ((Matrix.specialOrthogonalGroup ι ℝ).subtype.comp r)
  have hf (a b : ι) : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g : Γ ↦ f g a b) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp (hEntry a b)
  have he : matrixExteriorTensorRepresentation f j =
      (compactExteriorTensorRepresentation (ι := ι) j).comp r := by
    ext g : 1
    rfl
  rw [← he]
  exact isSmoothFiniteRepresentation_matrixExteriorTensor (I := I) f j hV hf


local instance exteriorTensorOrbitModule (j : ℕ) (x : V[j]) : Module ℂ ↥(L[j,x]).toSubmodule :=
  (L[j,x]).toSubmodule.module

local instance exteriorTensorOrbitAddCommGroup (j : ℕ) (x : V[j]) :
    AddCommGroup ↥(L[j,x]).toSubmodule :=
  Module.addCommMonoidToAddCommGroup ℂ

local instance exteriorTensorOrbitRealModule (j : ℕ) (x : V[j]) :
    Module ℝ ↥(L[j,x]).toSubmodule :=
  Module.restrictScalars ℝ ℂ _

local instance exteriorTensorOrbitScalarTower (j : ℕ) (x : V[j]) :
    IsScalarTower ℝ ℂ ↥(L[j,x]).toSubmodule :=
  IsScalarTower.restrictScalars ℝ ℂ _

set_option backward.isDefEq.respectTransparency false in
/-- The exterior tensor orbit span has smooth orbit maps under any pullback
with smooth coordinate matrix entries.

Blueprint: unitary_shimura.exterior_tensor_smooth
-/
theorem isSmoothFiniteRepresentation_compactExteriorTensorOrbit_comp
    (r : Γ →* SO) (j : ℕ) (x : V[j]) (hV : Module.Finite ℂ V[j])
    (hW : Module.Finite ℂ ↥(L[j,x]).toSubmodule)
    (hEntry : ∀ a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : Γ ↦ (r g).val a b)) :
    IsSmoothFiniteRepresentation (K := Γ) (W := ↥(L[j,x]).toSubmodule) (I := I) hW
      ((L[j,x]).toRepresentation.comp r) := by
  exact isSmoothFiniteRepresentation_of_injective_intertwining (I := I) hV hW _ _
    (isSmoothFiniteRepresentation_compactExteriorTensor_comp (I := I) r j hV hEntry)
    (L[j,x]).toSubmodule.subtype Subtype.val_injective (fun _ _ ↦ rfl)


omit [LinearOrder ι] in
set_option backward.isDefEq.respectTransparency false in
/-- The pullback of the exterior tensor orbit span inherits the level bound
of the ambient pullback along the same tangent vectors.

Blueprint: unitary_shimura.exterior_tensor_smooth
-/
theorem hasRepresentationLevelAtMost_compactExteriorTensorOrbit_comp
    {α : Type*} (r : Γ →* SO) (j : ℕ) (x : V[j])
    (hV : Module.Finite ℂ V[j]) (hW : Module.Finite ℂ ↥(L[j,x]).toSubmodule)
    (hVsm : IsSmoothFiniteRepresentation (K := Γ) (W := V[j]) (I := I) hV
      ((compactExteriorTensorRepresentation (ι := ι) j).comp r))
    (hWsm : IsSmoothFiniteRepresentation (K := Γ) (W := ↥(L[j,x]).toSubmodule) (I := I) hW
      ((L[j,x]).toRepresentation.comp r))
    (Z : α → GroupLieAlgebra I Γ) (c : ℝ)
    (h : HasRepresentationLevelAtMost hV _ hVsm Z c) :
    HasRepresentationLevelAtMost hW _ hWsm Z c := by
  let J : Representation.IntertwiningMap ((L[j,x]).toRepresentation.comp r)
      ((compactExteriorTensorRepresentation (ι := ι) j).comp r) :=
    ⟨(L[j,x]).toSubmodule.subtype, fun _ ↦ by ext v; rfl⟩
  exact h.of_injective_intertwining J Subtype.val_injective

end Langlands.RealCoveringGroups
