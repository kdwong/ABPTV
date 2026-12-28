import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Hom

/-! # The defining relations on vectors

The relations for a Harish-Chandra pair can be tested on a spanning set.
In particular local finiteness and algebraic differentiation pass to a
quotient of an arbitrary direct sum.
-/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V}
  {τ : Representation ℂ K W} {δ : g →ₗ⁅ℂ⁆ Module.End ℂ W}
  {P : HarishChandraPair K g}

local notation "M" => FreeMonoid (K ⊕ g)
local notation "kOp" => fun k : K ↦ FreeMonoid.of (Sum.inl (β := g) k)
local notation "lOp" => fun X : g ↦ FreeMonoid.of (Sum.inr (α := K) X)

variable {R : Representation ℂ (FreeMonoid (K ⊕ g)) V}
  {S : Representation ℂ (FreeMonoid (K ⊕ g)) W} {v : V}

/-- The pointwise group, Lie, covariance, finiteness and differential relations. -/
structure Relations (P : HarishChandraPair K g) (R : Representation ℂ M V) (v : V) : Prop where
  one : R (kOp 1) v = v
  mul (k l : K) : R (kOp (k*l)) v = R (kOp k) (R (kOp l) v)
  add (X Y : g) : R (lOp (X+Y)) v = R (lOp X) v + R (lOp Y) v
  smul (a : ℂ) (X : g) : R (lOp (a • X)) v = a • R (lOp X) v
  lie (X Y : g) : R (lOp ⁅X,Y⁆) v = R (lOp X) (R (lOp Y) v) - R (lOp Y) (R (lOp X) v)
  cov (k : K) (X : g) : R (kOp k) (R (lOp X) v) = R (lOp (P.adjoint k X)) (R (kOp k) v)
  finite : ∃ U : Submodule ℂ V, Module.Finite ℂ U ∧ ∀ k, R (kOp k) v ∈ U
  diff (Y : P.group.Lie) (l : V →ₗ[ℂ] ℂ) : ∃ a : P.group.Coord,
    (∀ k, P.group.point k a = l (R (kOp k) v)) ∧ P.group.tangent Y a = l (R (lOp (P.embedding Y)) v)

theorem relations_at (v : V)
    (hc : ∀ k X, ρ k (σ X v) = σ (P.adjoint k X) (ρ k v))
    (hf : ∃ U : Submodule ℂ V, Module.Finite ℂ U ∧ ∀ k, ρ k v ∈ U)
    (hd : ∀ (Y : P.group.Lie) (l : V →ₗ[ℂ] ℂ), ∃ a : P.group.Coord,
      (∀ k, P.group.point k a = l (ρ k v)) ∧ P.group.tangent Y a = l (σ (P.embedding Y) v)) :
    Relations P (joint ρ σ) v := by
  refine ⟨?_, ?_, ?_, ?_, ?_, hc, hf, hd⟩
  · exact DFunLike.congr_fun (map_one ρ) v
  · exact fun k l ↦ DFunLike.congr_fun (map_mul ρ k l) v
  · exact fun X Y ↦ DFunLike.congr_fun (map_add σ X Y) v
  · exact fun a X ↦ DFunLike.congr_fun (map_smul σ a X) v
  · exact fun X Y ↦ DFunLike.congr_fun (σ.map_lie X Y) v

theorem relations_joint (h : IsGKModule P ρ σ) (v : V) : Relations P (joint ρ σ) v := by
  obtain ⟨U, hu, hU⟩ := h.1.1 v
  exact relations_at v (fun k X ↦ h.2.1 k X v)
    ⟨U.toSubmodule, hU, fun k ↦ U.apply_mem_toSubmodule k hu⟩ (fun Y l ↦ h.2.2 Y v l)

/-- Transfer along a linear map compatible on the orbit of the specified vector. -/
theorem Relations.map (h : Relations P R v) (f : V →ₗ[ℂ] W) (x : W)
    (e : ∀ m, f (R m v) = S m x) : Relations P S x := by
  have hx : f v = x := by simpa using e 1
  have em (m n : M) : f (R m (R n v)) = S m (S n x) := by simpa using e (m*n)
  obtain ⟨U, hU, hu⟩ := h.finite
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨U.map f, inferInstance, fun k ↦ ⟨_, hu k, e _⟩⟩, ?_⟩
  · rw [← e, h.one, hx]
  · intro k l; rw [← e, ← em, h.mul]
  · intro X Y; rw [← e, h.add, map_add, e, e]
  · intro a X; rw [← e, h.smul, map_smul, e]
  · intro X Y; rw [← e, h.lie, map_sub, em, em]
  · intro k X; rw [← em, ← em, h.cov]
  · intro Y l
    obtain ⟨a, ha, hd⟩ := h.diff Y (l.comp f)
    exact ⟨a, fun k ↦ by rw [ha, LinearMap.comp_apply, e], by rw [hd, LinearMap.comp_apply, e]⟩

/-- The vectors satisfying all the relations form a linear subspace. -/
def relationSpace (P : HarishChandraPair K g) (R : Representation ℂ M V) : Submodule ℂ V where
  carrier := {v | Relations P R v}
  zero_mem' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨⊥, inferInstance, by simp⟩,
      fun Y l ↦ ⟨0, by simp, by simp⟩⟩ <;> intros <;> simp
  add_mem' := by
    intro v w hv hw
    change Relations P R v at hv
    change Relations P R w at hw
    obtain ⟨U, hU, hu⟩ := hv.finite
    obtain ⟨T, hT, ht⟩ := hw.finite
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨U ⊔ T, inferInstance, fun k ↦ ?_⟩, ?_⟩
    · rw [map_add, hv.one, hw.one]
    · intro k l; simp only [map_add, hv.mul, hw.mul]
    · intro X Y; simp only [map_add, hv.add, hw.add]; abel
    · intro a X; simp only [map_add, hv.smul, hw.smul, smul_add]
    · intro X Y; simp only [map_add, hv.lie, hw.lie]; abel
    · intro k X; simp only [map_add, hv.cov, hw.cov]
    · rw [map_add]; exact Submodule.mem_sup.mpr ⟨_, hu k, _, ht k, rfl⟩
    · intro Y l
      obtain ⟨a, ha, ea⟩ := hv.diff Y l
      obtain ⟨b, hb, eb⟩ := hw.diff Y l
      exact ⟨a+b, fun k ↦ by rw [map_add, ha, hb, map_add, map_add], by
        rw [map_add, ea, eb, map_add, map_add]⟩
  smul_mem' := by
    intro c v hv
    exact Relations.map (P := P) (R := R) (S := R) (v := v) hv (c • LinearMap.id) (c • v)
      (by intro m; simp)

theorem exists_joint_iff (P : HarishChandraPair K g) (R : Representation ℂ M V) :
    (∃ (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V),
      IsGKModule P ρ σ ∧ R = joint ρ σ) ↔ ∀ v, Relations P R v := by
  constructor
  · rintro ⟨ρ, σ, h, rfl⟩
    exact relations_joint h
  intro h
  let π : Representation ℂ K V :=
    ⟨⟨fun k ↦ R (kOp k), LinearMap.ext fun v ↦ (h v).one⟩,
      fun k l ↦ LinearMap.ext fun v ↦ (h v).mul k l⟩
  let d : g →ₗ⁅ℂ⁆ Module.End ℂ V :=
    ⟨⟨⟨fun X ↦ R (lOp X), fun X Y ↦ LinearMap.ext fun v ↦ (h v).add X Y⟩,
      fun c X ↦ LinearMap.ext fun v ↦ (h v).smul c X⟩,
      fun {X Y} ↦ LinearMap.ext fun v ↦ (h v).lie X Y⟩
  refine ⟨π, d, ⟨⟨?_, fun v l ↦ ?_⟩, fun k X v ↦ (h v).cov k X,
    fun Y v l ↦ (h v).diff Y l⟩, FreeMonoid.hom_eq (by rintro (_|_) <;> rfl)⟩
  · exact ComplexAffineGroup.locallyFinite_of_orbits (fun v ↦ (h v).finite)
  · obtain ⟨a, ha, _⟩ := (h v).diff 0 l
    exact ⟨a, ha⟩

theorem isGKModule_of_relations (h : ∀ v, Relations P (joint ρ σ) v) : IsGKModule P ρ σ := by
  obtain ⟨π, d, hpd, e⟩ := (exists_joint_iff P _).mpr h
  have he : ρ = π := MonoidHom.ext fun k ↦ DFunLike.congr_fun e (kOp k)
  have hd : σ = d := LieHom.ext fun X ↦ DFunLike.congr_fun e (lOp X)
  rwa [he, hd]

end Langlands.HarishChandra

