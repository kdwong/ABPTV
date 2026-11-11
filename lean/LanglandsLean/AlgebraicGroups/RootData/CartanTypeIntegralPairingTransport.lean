import LanglandsLean.AlgebraicGroups.RootData.IrreducibleRootClassification
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
import Mathlib.LinearAlgebra.LinearIndependent.Algebra
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

/-!
# Cartan type under integral pairing transport between coefficient fields

Home node: root_data.cartan_type_integral_pairing_transport.
The root-index bijection and its original integral Cartan pairings are retained.
The transported base is proved to be a base, rather than assumed.
Draft: verification is deferred until all remaining proofs are written.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Module Set RootPairing
open scoped Classical

namespace Langlands.RootData

private theorem mem_closure_of_common_integral_coordinates
    {U V J ι R S : Type*} [AddCommMonoid U] [AddCommMonoid V]
    [CommRing R] [CharZero R] [CommRing S] [CharZero S]
    (F : U →+ (J → R)) (G : V →+ (J → S)) (hG : Function.Injective G)
    (v : ι → U) (w : ι → V) (z : ι → (J → ℤ))
    (hv : ∀ i, F (v i) = Pi.algebraMap J ℤ R (z i))
    (hw : ∀ i, G (w i) = Pi.algebraMap J ℤ S (z i))
    (T : Set ι) (x : U) (y : V) (q : J → ℤ)
    (hx : F x = Pi.algebraMap J ℤ R q)
    (hy : G y = Pi.algebraMap J ℤ S q)
    (hmem : x ∈ AddSubmonoid.closure (v '' T)) :
    y ∈ AddSubmonoid.closure (w '' T) := by
  let jR := (Pi.algebraMap J ℤ R).toAddMonoidHom
  let jS := (Pi.algebraMap J ℤ S).toAddMonoidHom
  have hjR : Function.Injective jR := by
    intro a b hab
    funext j
    exact Int.cast_injective (congrFun hab j)
  have hvimage : F '' (v '' T) = jR '' (z '' T) := by
    rw [← Set.image_comp, ← Set.image_comp]
    congr 1
    exact funext hv
  have hwimage : G '' (w '' T) = jS '' (z '' T) := by
    rw [← Set.image_comp, ← Set.image_comp]
    congr 1
    exact funext hw
  have hR := AddSubmonoid.mem_map_of_mem F hmem
  rw [AddMonoidHom.map_mclosure, hvimage, ← AddMonoidHom.map_mclosure] at hR
  rw [hx] at hR
  obtain ⟨a, ha, haq⟩ := hR
  have hq : q ∈ AddSubmonoid.closure (z '' T) := hjR haq ▸ ha
  have hS := AddSubmonoid.mem_map_of_mem jS hq
  rw [AddMonoidHom.map_mclosure, ← hwimage, ← AddMonoidHom.map_mclosure] at hS
  change Pi.algebraMap J ℤ S q ∈ (AddSubmonoid.closure (w '' T)).map G at hS
  rw [← hy] at hS
  obtain ⟨b, hb, hby⟩ := hS
  exact hG hby ▸ hb

section PairingCoordinates

variable {ι κ R S M N M' N' : Type*}
  [Fintype ι] [Fintype κ] [Field R] [CharZero R] [Field S] [CharZero S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M'] [Module S M'] [AddCommGroup N'] [Module S N']
  (P : RootPairing ι R M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
  (Q : RootPairing κ S M' N') [Q.IsRootSystem] [Q.IsCrystallographic] [Q.IsReduced]
  (f : ι ≃ κ) (hpair : ∀ i j, P.pairingIn ℤ i j = Q.pairingIn ℤ (f i) (f j))

private theorem root_coordinates_injective :
    Function.Injective (LinearMap.pi (fun j : ι ↦
      Q.flip.toLinearMap (Q.coroot (f j)))) := by
  intro X Y hXY
  apply Q.toPerfPair.injective
  ext Z
  have hZ : Z ∈ Submodule.span S (range Q.coroot) := by simp
  induction hZ using Submodule.span_induction with
  | mem Z hZ =>
      obtain ⟨j, rfl⟩ := hZ
      have h : Q.toPerfPair X (Q.coroot (f (f.symm j))) =
          Q.toPerfPair Y (Q.coroot (f (f.symm j))) := congrFun hXY (f.symm j)
      simpa only [f.apply_symm_apply] using h
  | zero => simp
  | add X Y hX hY ihX ihY => simp only [map_add, ihX, ihY]
  | smul a X hX ih => simp only [map_smul, ih]

include hpair in
private theorem root_mem_or_neg_mem_transport
    (T : Set ι) (i : ι)
    (hmem : P.root i ∈ AddSubmonoid.closure (P.root '' T) ∨
      -P.root i ∈ AddSubmonoid.closure (P.root '' T)) :
    Q.root (f i) ∈ AddSubmonoid.closure ((Q.root ∘ f) '' T) ∨
      -Q.root (f i) ∈ AddSubmonoid.closure ((Q.root ∘ f) '' T) := by
  let F : M →ₗ[R] (ι → R) := LinearMap.pi fun j ↦ P.flip.toLinearMap (P.coroot j)
  let G : M' →ₗ[S] (ι → S) := LinearMap.pi fun j ↦ Q.flip.toLinearMap (Q.coroot (f j))
  let z (i : ι) : ι → ℤ := P.pairingIn ℤ i
  have hv (j : ι) : F (P.root j) = Pi.algebraMap ι ℤ R (z j) := by
    ext k
    exact (P.algebraMap_pairingIn ℤ j k).symm
  have hw (j : ι) : G (Q.root (f j)) = Pi.algebraMap ι ℤ S (z j) := by
    ext k
    change Q.pairing (f j) (f k) = algebraMap ℤ S (z j k)
    rw [show z j k = Q.pairingIn ℤ (f j) (f k) from hpair j k]
    exact (Q.algebraMap_pairingIn ℤ (f j) (f k)).symm
  have hG : Function.Injective G := root_coordinates_injective Q f
  rcases hmem with hmem | hmem
  · exact Or.inl (mem_closure_of_common_integral_coordinates
      F.toAddMonoidHom G.toAddMonoidHom hG P.root (Q.root ∘ f) z hv hw
        T (P.root i) (Q.root (f i)) (z i) (hv i) (hw i) hmem)
  · apply Or.inr
    apply mem_closure_of_common_integral_coordinates
      F.toAddMonoidHom G.toAddMonoidHom hG P.root (Q.root ∘ f) z hv hw
        T (-P.root i) (-Q.root (f i)) (-z i) _ _ hmem
    · change F (-P.root i) = Pi.algebraMap ι ℤ R (-z i)
      rw [map_neg, map_neg, hv i]
    · change G (-Q.root (f i)) = Pi.algebraMap ι ℤ S (-z i)
      rw [map_neg, map_neg, hw i]

include hpair in
/-- Preservation of all integral root-coroot pairings transports an
original base and its Cartan type between characteristic-zero fields.

Blueprint: root_data.cartan_type_integral_pairing_transport
-/
theorem exists_base_hasCartanType_of_pairingIn_eq
    (b : P.Base) (t : TauCeti.DynkinType) (ht : TauCeti.HasCartanType P b t) :
    ∃ d : Q.Base, d.support = b.support.map f.toEmbedding ∧
      TauCeti.HasCartanType Q d t := by
  classical
  let s := b.support.map f.toEmbedding
  let e : b.support ≃ s := Finset.equivMap f.toEmbedding b.support
  have hfEmbedding : (f.toEmbedding : ι → κ) = (f : ι → κ) := rfl
  have hdet : b.cartanMatrix.det ≠ 0 :=
    Matrix.nondegenerate_iff_det_ne_zero.mp b.cartanMatrix_nondegenerate
  have hrows : LinearIndependent ℤ (fun i j : b.support ↦ b.cartanMatrix i j) :=
    Matrix.linearIndependent_rows_of_det_ne_zero hdet
  have hcols : LinearIndependent ℤ (fun i j : b.support ↦ b.cartanMatrix j i) := by
    apply Matrix.linearIndependent_rows_of_det_ne_zero
    change b.cartanMatrix.transpose.det ≠ 0
    simpa only [Matrix.det_transpose] using hdet
  have hroot : LinearIndependent S (fun i : b.support ↦ Q.root (f i)) := by
    let T : M' →ₗ[S] (b.support → S) :=
      LinearMap.pi fun j ↦ Q.flip.toLinearMap (Q.coroot (f j))
    apply LinearIndependent.of_comp T
    have hc := (linearIndependent_algebraMap_comp_iff (S := S)).mpr hrows
    convert hc using 1
    funext i j
    change Q.pairing (f i) (f j) = algebraMap ℤ S (b.cartanMatrix i j)
    rw [← Q.algebraMap_pairingIn ℤ (f i) (f j), ← hpair i j]
    rfl
    all_goals rfl
  have hcoroot : LinearIndependent S (fun i : b.support ↦ Q.coroot (f i)) := by
    let T : N' →ₗ[S] (b.support → S) :=
      LinearMap.pi fun j ↦ Q.toLinearMap (Q.root (f j))
    apply LinearIndependent.of_comp T
    have hc := (linearIndependent_algebraMap_comp_iff (S := S)).mpr hcols
    convert hc using 1
    funext i j
    change Q.pairing (f j) (f i) = algebraMap ℤ S (b.cartanMatrix j i)
    rw [← Q.algebraMap_pairingIn ℤ (f j) (f i), ← hpair j i]
    rfl
    all_goals rfl
  let d : Q.Base :=
    { support := s
      linearIndepOn_root := by
        change LinearIndependent S (fun j : s ↦ Q.root (j : κ))
        have hfun : (fun j : s ↦ Q.root (j : κ)) =
            (fun i : b.support ↦ Q.root (f i)) ∘ e.symm := by
          funext j
          have hj : f (e.symm j) = (j : κ) :=
            congrArg (fun q : s ↦ (q : κ)) (e.apply_symm_apply j)
          exact congrArg Q.root hj.symm
        rw [hfun]
        exact hroot.comp e.symm e.symm.injective
      linearIndepOn_coroot := by
        change LinearIndependent S (fun j : s ↦ Q.coroot (j : κ))
        have hfun : (fun j : s ↦ Q.coroot (j : κ)) =
            (fun i : b.support ↦ Q.coroot (f i)) ∘ e.symm := by
          funext j
          have hj : f (e.symm j) = (j : κ) :=
            congrArg (fun q : s ↦ (q : κ)) (e.apply_symm_apply j)
          exact congrArg Q.coroot hj.symm
        rw [hfun]
        exact hcoroot.comp e.symm e.symm.injective
      root_mem_or_neg_mem := by
        intro j
        have h := root_mem_or_neg_mem_transport P Q f hpair
          (b.support : Set ι) (f.symm j) (b.root_mem_or_neg_mem (f.symm j))
        simpa only [f.apply_symm_apply, Set.image_comp,
          Finset.coe_map, s, hfEmbedding] using h
      coroot_mem_or_neg_mem := by
        intro j
        have hpair' (i k : ι) :
            P.flip.pairingIn ℤ i k = Q.flip.pairingIn ℤ (f i) (f k) := hpair k i
        have h := root_mem_or_neg_mem_transport P.flip Q.flip f hpair'
          (b.support : Set ι) (f.symm j) (b.coroot_mem_or_neg_mem (f.symm j))
        simpa only [RootPairing.flip_root, f.apply_symm_apply,
          Set.image_comp, Finset.coe_map, s, hfEmbedding] using h }
  obtain ⟨q, hq⟩ := (TauCeti.hasCartanType_iff b t).mp ht
  refine ⟨d, rfl, (TauCeti.hasCartanType_iff d t).mpr ⟨e.symm.trans q, ?_⟩⟩
  intro i j
  change Q.pairingIn ℤ i j = t.cartanMatrix (q (e.symm i)) (q (e.symm j))
  rw [← hq]
  have hi : f (e.symm i) = (i : κ) :=
    congrArg (fun q : s ↦ (q : κ)) (e.apply_symm_apply i)
  have hj : f (e.symm j) = (j : κ) :=
    congrArg (fun q : s ↦ (q : κ)) (e.apply_symm_apply j)
  change Q.pairingIn ℤ (i : κ) (j : κ) = P.pairingIn ℤ (e.symm i) (e.symm j)
  simpa only [hi, hj] using (hpair (e.symm i) (e.symm j)).symm

end PairingCoordinates

end Langlands.RootData
