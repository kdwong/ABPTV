import LanglandsLean.RepresentationTheory.RealCoveringGroups.TensorProductIrreducibility
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TensorProductUnitarity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.JointSubquotientRecognition
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # Distinguished subquotients of external tensor products -/

noncomputable section

open Representation
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K H L M V W S T Q R U Z : Type*} [Group K] [Group H]
  [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup S] [Module ℂ S] [AddCommGroup T] [Module ℂ T]
  [AddCommGroup Q] [Module ℂ Q] [AddCommGroup R] [Module ℂ R]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]

local notation:70 ρ " ⊠ " π => Representation.tprod
  (MonoidHom.comp ρ (MonoidHom.fst K H)) (MonoidHom.comp π (MonoidHom.snd K H))

private def productIntertwiner
    {ρ : Representation ℂ K V} {η : Representation ℂ K S}
    {π : Representation ℂ H W} {ξ : Representation ℂ H T}
    (f : η.IntertwiningMap ρ) (g : ξ.IntertwiningMap π) :
    (η ⊠ ξ).IntertwiningMap (ρ ⊠ π) :=
  IntertwiningMap.tensor
    ⟨f.toLinearMap, fun k ↦ f.isIntertwining' k.1⟩
    ⟨g.toLinearMap, fun k ↦ g.isIntertwining' k.2⟩

private theorem productIntertwiner_lie
    {ρ : Representation ℂ K V} {η : Representation ℂ K S}
    {π : Representation ℂ H W} {ξ : Representation ℂ H T}
    (f : η.IntertwiningMap ρ) (g : ξ.IntertwiningMap π)
    {dV : L →ₗ⁅ℂ⁆ Module.End ℂ V} {dS : L →ₗ⁅ℂ⁆ Module.End ℂ S}
    {dW : M →ₗ⁅ℂ⁆ Module.End ℂ W} {dT : M →ₗ⁅ℂ⁆ Module.End ℂ T}
    (hf : ∀ X v, f (dS X v) = dV X (f v))
    (hg : ∀ X v, g (dT X v) = dW X (g v))
    (X : L × M) (v : S ⊗[ℂ] T) :
    productIntertwiner f g (tensorProductLieAction dS dT X v) =
      tensorProductLieAction dV dW X (productIntertwiner f g v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add _ _ hv hw => simp only [map_add, hv, hw]
  | tmul v w =>
    change TensorProduct.map f.toLinearMap g.toLinearMap
        (tensorProductLieAction dS dT X (v ⊗ₜ[ℂ] w)) =
      tensorProductLieAction dV dW X (f v ⊗ₜ[ℂ] g w)
    simp only [tensorProductLieAction_tmul, map_add, TensorProduct.map_tmul,
      IntertwiningMap.toLinearMap_apply, hf, hg]

private theorem pureTensor_ne_zero {q : Q} {r : R} (hq : q ≠ 0) (hr : r ≠ 0) :
    q ⊗ₜ[ℂ] r ≠ 0 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ hq
  let p := (TensorProduct.lid ℂ R).toLinearMap.comp (f.rTensor R)
  intro h
  apply hr
  simpa [p, hf] using congrArg p h

section Recognition

variable {C g E F J : Type*} [Group C] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] [AddCommGroup J] [Module ℂ J]
  (ρ : Representation ℂ C E) (d : g →ₗ⁅ℂ⁆ Module.End ℂ E)

local notation "A" => jointActionAlgebra ρ d
local notation "κ" => jointActionCompactHom ρ d

local instance tensorDistinguishedSubquotientAddCommGroup (P : Submodule A E) : AddCommGroup P :=
  Submodule.addCommGroup (R := A) (M := E) P

/-- The given pair of actions is isomorphic to a simple subquotient of
the ambient pair of actions and contains the specified compact type.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
def IsSimpleJointTypeSubquotient (μ : Representation ℂ C J) (π : Representation ℂ C F)
    (s : g →ₗ⁅ℂ⁆ Module.End ℂ F) : Prop :=
  ∃ (P : Submodule A E) (N : Submodule A P)
    (e : Representation.Equiv (algebraActionRepresentation κ (P ⧸ N)) π),
    IsSimpleModule A (P ⧸ N) ∧
    (∀ X v, e (jointActionModuleLieHom ρ d (P ⧸ N) X v) = s X (e v)) ∧
    ∃ i : μ.IntertwiningMap (algebraActionRepresentation κ (P ⧸ N)), i ≠ 0

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- An injective joint intertwiner preserves simple subquotients
containing a specified compact type.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem IsSimpleJointTypeSubquotient.of_injective_intertwiner
    {E' : Type*} [AddCommGroup E'] [Module ℂ E']
    {ρ' : Representation ℂ C E'} {d' : g →ₗ⁅ℂ⁆ Module.End ℂ E'}
    {μ : Representation ℂ C J} {π : Representation ℂ C F} {s : g →ₗ⁅ℂ⁆ Module.End ℂ F}
    (h : IsSimpleJointTypeSubquotient ρ' d' μ π s)
    (T : ρ'.IntertwiningMap ρ) (hT : Function.Injective T)
    (hTL : ∀ X v, T (d' X v) = d X (T v)) :
    IsSimpleJointTypeSubquotient ρ d μ π s := by
  obtain ⟨S, N, e, hN, he, f, hf⟩ := h
  let η := algebraActionRepresentation (jointActionCompactHom ρ' d') S
  let dS := jointActionModuleLieHom ρ' d' S
  let i : η.IntertwiningMap ρ' := ⟨S.subtype.restrictScalars ℂ, fun _ ↦ rfl⟩
  let p : η.IntertwiningMap (algebraActionRepresentation (jointActionCompactHom ρ' d') (S ⧸ N)) :=
    ⟨N.mkQ.restrictScalars ℂ, fun k ↦ LinearMap.ext fun v ↦ N.mkQ.map_smul
      (jointActionCompactHom ρ' d' k) v⟩
  have hπ : IsSimpleModule (jointActionAlgebra π s) F := by
    let : Nontrivial (S ⧸ N) := IsSimpleModule.nontrivial (jointActionAlgebra ρ' d') (S ⧸ N)
    let : Nontrivial F := e.injective.nontrivial
    apply (isSimpleModule_jointActionModule_iff π s).mpr
    intro U hUK hUL
    have hK (k : C) (v : S ⧸ N) (hv : v ∈ U.comap e.toLinearEquiv.toLinearMap) :
        algebraActionRepresentation (jointActionCompactHom ρ' d') (S ⧸ N) k v ∈
          U.comap e.toLinearEquiv.toLinearMap := by
      change e (algebraActionRepresentation (jointActionCompactHom ρ' d') (S ⧸ N) k v) ∈ U
      have hk := e.toIntertwiningMap.isIntertwining _ _ k v
      change e (algebraActionRepresentation (jointActionCompactHom ρ' d') (S ⧸ N) k v) =
        π k (e v) at hk
      rw [hk]
      exact hUK k _ hv
    have hL (X : g) (v : S ⧸ N) (hv : v ∈ U.comap e.toLinearEquiv.toLinearMap) :
        jointActionModuleLieHom ρ' d' (S ⧸ N) X v ∈ U.comap e.toLinearEquiv.toLinearMap := by
      change e (jointActionModuleLieHom ρ' d' (S ⧸ N) X v) ∈ U
      rw [he]
      exact hUL X _ hv
    rcases (isSimpleModule_jointActionModule_iff ρ' d').mp hN _ hK hL with h₀ | h₁
    · left
      apply le_antisymm ?_ bot_le
      intro u hu
      obtain ⟨v, rfl⟩ := e.surjective u
      have hv : v ∈ U.comap e.toLinearEquiv.toLinearMap := hu
      rw [h₀, Submodule.mem_bot] at hv
      simp [hv]
    · right
      apply top_unique
      intro u _
      obtain ⟨v, rfl⟩ := e.surjective u
      exact show v ∈ U.comap e.toLinearEquiv.toLinearMap from
        h₁.symm ▸ Submodule.mem_top
  obtain ⟨P, Q, E, hs, hE⟩ := exists_jointAction_simpleSubquotient_of_intertwiners ρ d
    η dS π s hπ (T.comp i) (hT.comp Subtype.val_injective)
    (fun X v ↦ hTL X (v : E')) (e.toIntertwiningMap.comp p)
    (e.surjective.comp N.mkQ_surjective) (fun X v ↦ by
      change e (N.mkQ (dS X v)) = s X (e (N.mkQ v))
      have hmap : N.mkQ (dS X v) =
          jointActionModuleLieHom ρ' d' (S ⧸ N) X (N.mkQ v) := by
        let x : jointActionAlgebra ρ' d' := ⟨d' X, Algebra.subset_adjoin (Or.inr ⟨X, rfl⟩)⟩
        change N.mkQ (x • v) = x • N.mkQ v
        exact N.mkQ.map_smul x v
      rw [hmap, he])
  let j := E.symm.toIntertwiningMap.comp (e.toIntertwiningMap.comp f)
  refine ⟨P, Q, E, hs, hE, j, ?_⟩
  intro hz
  apply hf
  apply DFunLike.ext
  intro u
  have hu := DFunLike.congr_fun hz u
  change E.symm (e (f u)) = 0 at hu
  have hv : e (f u) = 0 :=
    E.symm.injective (hu.trans (map_zero E.symm.toLinearEquiv).symm)
  exact e.injective (hv.trans (map_zero e.toLinearEquiv).symm)

end Recognition

set_option backward.isDefEq.respectTransparency false in
/-- An injective joint map from the tensor of two ambient modules carries
the tensor of their simple subquotients to a simple subquotient of the
target. The Lie algebra acts through a surjection to the product.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_jointAction_simpleSubquotient_of_externalTensorProduct_embedding
    {A E : Type*} [LieRing A] [LieAlgebra ℂ A] [AddCommGroup E] [Module ℂ E]
    (ρ : Representation ℂ K V) (π : Representation ℂ H W)
    (η : Representation ℂ K S) (ξ : Representation ℂ H T)
    (ρQ : Representation ℂ K Q) (πR : Representation ℂ H R)
    (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dW : M →ₗ⁅ℂ⁆ Module.End ℂ W)
    (dS : L →ₗ⁅ℂ⁆ Module.End ℂ S) (dT : M →ₗ⁅ℂ⁆ Module.End ℂ T)
    (dQ : L →ₗ⁅ℂ⁆ Module.End ℂ Q) (dR : M →ₗ⁅ℂ⁆ Module.End ℂ R)
    [IsSimpleModule (jointActionAlgebra ρQ dQ) Q]
    [IsSimpleModule (jointActionAlgebra πR dR) R]
    (j : η.IntertwiningMap ρ) (k : ξ.IntertwiningMap π)
    (hj : Function.Injective j) (hk : Function.Injective k)
    (q : η.IntertwiningMap ρQ) (r : ξ.IntertwiningMap πR)
    (hq : Function.Surjective q) (hr : Function.Surjective r)
    (hjL : ∀ X v, j (dS X v) = dV X (j v)) (hkL : ∀ X v, k (dT X v) = dW X (k v))
    (hqL : ∀ X v, q (dS X v) = dQ X (q v)) (hrL : ∀ X v, r (dT X v) = dR X (r v))
    (μ : Representation ℂ K U) (χ : Representation ℂ H Z)
    (f : μ.IntertwiningMap ρQ) (g : χ.IntertwiningMap πR)
    (hf : f ≠ 0) (hg : g ≠ 0) (hm : Module.finrank ℂ (μ.IntertwiningMap ρQ) = 1)
    (a : A →ₗ⁅ℂ⁆ L × M) (ha : Function.Surjective a)
    (ζ : Representation ℂ (K × H) E) (d : A →ₗ⁅ℂ⁆ Module.End ℂ E)
    (T : (ρ ⊠ π).IntertwiningMap ζ) (hT : Function.Injective T)
    (hTL : ∀ X v, T (tensorProductLieAction dV dW (a X) v) = d X (T v)) :
    IsSimpleJointTypeSubquotient ζ d (μ ⊠ χ) (ρQ ⊠ πR)
      ((tensorProductLieAction dQ dR).comp a) := by
  let p := productIntertwiner f g
  obtain ⟨u, hu⟩ : ∃ u, f u ≠ 0 := by
    by_contra! h
    exact hf (DFunLike.ext _ _ h)
  obtain ⟨z, hz⟩ : ∃ z, g z ≠ 0 := by
    by_contra! h
    exact hg (DFunLike.ext _ _ h)
  have hpv : p (u ⊗ₜ[ℂ] z) ≠ 0 := pureTensor_ne_zero hu hz
  let : Nontrivial (Q ⊗[ℂ] R) := ⟨⟨_, 0, hpv⟩⟩
  have hSimple : IsSimpleModule (jointActionAlgebra (ρQ ⊠ πR)
      ((tensorProductLieAction dQ dR).comp a)) (Q ⊗[ℂ] R) := by
    apply (isSimpleModule_jointActionModule_iff (ρQ ⊠ πR) _).mpr
    intro I hIK hIL
    rw [algebraActionRepresentation_jointActionCompactHom] at hIK
    apply eq_bot_or_eq_top_of_externalTensorProduct ρQ πR dQ dR μ f hf hm I hIK
    intro X v hv
    obtain ⟨Y, rfl⟩ := ha X
    exact hIL Y v hv
  let j' := productIntertwiner j k
  have hj' : Function.Injective j' := TensorProduct.map_injective_of_flat_flat _ _ hj hk
  obtain ⟨P, N, e, hs, he⟩ := exists_jointAction_simpleSubquotient_of_intertwiners
    ζ d (η ⊠ ξ) ((tensorProductLieAction dS dT).comp a) (ρQ ⊠ πR)
    ((tensorProductLieAction dQ dR).comp a) hSimple (T.comp j') (hT.comp hj')
    (fun X v ↦ by
      change T (j' (tensorProductLieAction dS dT (a X) v)) = d X (T (j' v))
      rw [productIntertwiner_lie j k hjL hkL]
      exact hTL X (j' v))
    (productIntertwiner q r) (TensorProduct.map_surjective hq hr)
    (fun X ↦ productIntertwiner_lie q r hqL hrL (a X))
  let i := e.symm.toIntertwiningMap.comp p
  refine ⟨P, N, e, hs, he, i, ?_⟩
  intro hi
  have hv : e.symm (p (u ⊗ₜ[ℂ] z)) = 0 := DFunLike.congr_fun hi (u ⊗ₜ[ℂ] z)
  exact hpv (e.symm.injective (hv.trans e.symm.toLinearEquiv.map_zero.symm))

set_option backward.isDefEq.respectTransparency false in
/-- The external tensor product of simple subquotients occurs as a simple
subquotient of the external tensor product of the ambient modules. The
product of the specified compact types occurs in that subquotient.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_jointAction_simpleSubquotient_externalTensorProduct
    (ρ : Representation ℂ K V) (π : Representation ℂ H W)
    (η : Representation ℂ K S) (ξ : Representation ℂ H T)
    (ρQ : Representation ℂ K Q) (πR : Representation ℂ H R)
    (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dW : M →ₗ⁅ℂ⁆ Module.End ℂ W)
    (dS : L →ₗ⁅ℂ⁆ Module.End ℂ S) (dT : M →ₗ⁅ℂ⁆ Module.End ℂ T)
    (dQ : L →ₗ⁅ℂ⁆ Module.End ℂ Q) (dR : M →ₗ⁅ℂ⁆ Module.End ℂ R)
    [IsSimpleModule (jointActionAlgebra ρQ dQ) Q]
    [IsSimpleModule (jointActionAlgebra πR dR) R]
    (j : η.IntertwiningMap ρ) (k : ξ.IntertwiningMap π)
    (hj : Function.Injective j) (hk : Function.Injective k)
    (q : η.IntertwiningMap ρQ) (r : ξ.IntertwiningMap πR)
    (hq : Function.Surjective q) (hr : Function.Surjective r)
    (hjL : ∀ X v, j (dS X v) = dV X (j v)) (hkL : ∀ X v, k (dT X v) = dW X (k v))
    (hqL : ∀ X v, q (dS X v) = dQ X (q v)) (hrL : ∀ X v, r (dT X v) = dR X (r v))
    (μ : Representation ℂ K U) (χ : Representation ℂ H Z)
    (f : μ.IntertwiningMap ρQ) (g : χ.IntertwiningMap πR)
    (hf : f ≠ 0) (hg : g ≠ 0) (hm : Module.finrank ℂ (μ.IntertwiningMap ρQ) = 1) :
    IsSimpleJointTypeSubquotient (ρ ⊠ π) (tensorProductLieAction dV dW)
      (μ ⊠ χ) (ρQ ⊠ πR) (tensorProductLieAction dQ dR) := by
  exact exists_jointAction_simpleSubquotient_of_externalTensorProduct_embedding
    ρ π η ξ ρQ πR dV dW dS dT dQ dR j k hj hk q r hq hr hjL hkL hqL hrL μ χ f g hf hg hm
    (LieHom.id : L × M →ₗ⁅ℂ⁆ L × M) Function.surjective_id
    (ρ ⊠ π) (tensorProductLieAction dV dW) (IntertwiningMap.id _) Function.injective_id
    (fun _ _ ↦ rfl)

end Langlands.RealCoveringGroups
