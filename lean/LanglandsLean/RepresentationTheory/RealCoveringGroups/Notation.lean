import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Topology.Algebra.Group.Basic

/-!
# The subgroups in the ABPTV notation

The subgroups denoted by `K`, `A`, `M`, and `A⁰` are formed from the given
group, its actual automorphism, and its specified subgroup `B`. They use
Mathlib's existing equalizer subgroup, intersection, subgroup image, and
identity component. No replacement group or subgroup type is introduced.

The formulas make sense in the stated generality. Identifying the resulting
intersection with a split Cartan subgroup uses the algebraic and Cartan
hypotheses of the application; that structure theorem is not assumed in
these elementary definitions.

## Knowledge base

The home node is `unitary_shimura.notation`, in
`RepresentationTheory.RealCoveringGroups`.
-/

namespace Langlands.RealCoveringGroups

variable {G : Type*} [Group G]

/-- The fixed subgroup `K = G^θ` is the existing equalizer subgroup of the
given automorphism and the identity homomorphism.

Blueprint: unitary_shimura.notation
-/
def cartanFixedSubgroup (θ : MulAut G) : Subgroup G :=
  θ.toMonoidHom.eqLocus (MonoidHom.id G)

/-- The subgroup `A = B ∩ θ(B)` uses the actual image of `B` under the
specified automorphism.

Blueprint: unitary_shimura.notation
-/
def borelThetaIntersection (θ : MulAut G) (B : Subgroup G) : Subgroup G :=
  B ⊓ B.map θ.toMonoidHom

/-- The subgroup `M = A ∩ K` uses the two preceding actual subgroups.

Blueprint: unitary_shimura.notation
-/
def compactCartanIntersection (θ : MulAut G) (B : Subgroup G) : Subgroup G :=
  borelThetaIntersection θ B ⊓ cartanFixedSubgroup θ

/-- The identity component `A⁰`, regarded as a subgroup of the original
group by the existing subgroup inclusion. The topology on `A` is inherited.

Blueprint: unitary_shimura.notation
-/
def cartanIdentityComponent [TopologicalSpace G] [IsTopologicalGroup G]
    (θ : MulAut G) (B : Subgroup G) : Subgroup G :=
  (Subgroup.connectedComponentOfOne (borelThetaIntersection θ B)).map
    (borelThetaIntersection θ B).subtype

/-- Membership in `K` is precisely the fixed-point equation.

Blueprint: unitary_shimura.notation
-/
@[simp] theorem mem_cartanFixedSubgroup (θ : MulAut G) (x : G) :
    x ∈ cartanFixedSubgroup θ ↔ θ x = x := Iff.rfl

/-- Membership in `A` retains the actual image membership in `θ(B)`.

Blueprint: unitary_shimura.notation
-/
theorem mem_borelThetaIntersection (θ : MulAut G) (B : Subgroup G) (x : G) :
    x ∈ borelThetaIntersection θ B ↔
      x ∈ B ∧ ∃ y : G, y ∈ B ∧ θ y = x := Iff.rfl

/-- For an involutive automorphism, membership in `A` is membership of
both the element and its image in `B`.

Blueprint: unitary_shimura.notation
-/
theorem mem_borelThetaIntersection_iff (θ : MulAut G) (B : Subgroup G)
    (hθ : Function.Involutive θ) (x : G) :
    x ∈ borelThetaIntersection θ B ↔ x ∈ B ∧ θ x ∈ B := by
  constructor
  · rintro ⟨hxB, ⟨y, hyB, hyx⟩⟩
    change θ y = x at hyx
    refine ⟨hxB, ?_⟩
    rw [← hyx, hθ]
    exact hyB
  · rintro ⟨hxB, hθxB⟩
    exact ⟨hxB, ⟨θ x, hθxB, hθ x⟩⟩

/-- The intersection `B ∩ θ(B)` is stable under an involutive automorphism.

Blueprint: unitary_shimura.notation
-/
theorem borelThetaIntersection_map (θ : MulAut G) (B : Subgroup G)
    (hθ : Function.Involutive θ) :
    (borelThetaIntersection θ B).map θ.toMonoidHom = borelThetaIntersection θ B := by
  ext x
  constructor
  · rintro ⟨y, ⟨hyB, hyθB⟩, rfl⟩
    obtain ⟨z, hz, hzy⟩ := hyθB
    change θ z = y at hzy
    refine ⟨?_, ⟨y, hyB, rfl⟩⟩
    change θ y ∈ B
    rw [← hzy, hθ]
    exact hz
  · rintro ⟨hxB, hxθB⟩
    refine ⟨θ x, ⟨?_, ⟨x, hxB, rfl⟩⟩, hθ x⟩
    obtain ⟨y, hy, hyx⟩ := hxθB
    change θ y = x at hyx
    change θ x ∈ B
    rw [← hyx, hθ]
    exact hy

/-- Membership in `M` is membership in `A` together with the fixed-point
equation.

Blueprint: unitary_shimura.notation
-/
@[simp] theorem mem_compactCartanIntersection (θ : MulAut G) (B : Subgroup G) (x : G) :
    x ∈ compactCartanIntersection θ B ↔ x ∈ borelThetaIntersection θ B ∧ θ x = x :=
  Iff.rfl

/-- The subgroup `M = A ∩ K` also equals `B ∩ K`. This equality does not
require involutivity of the automorphism.

Blueprint: unitary_shimura.notation
-/
theorem compactCartanIntersection_eq (θ : MulAut G) (B : Subgroup G) :
    compactCartanIntersection θ B = B ⊓ cartanFixedSubgroup θ := by
  ext x
  constructor
  · rintro ⟨⟨hxB, _⟩, hxK⟩
    exact ⟨hxB, hxK⟩
  · rintro ⟨hxB, hxK⟩
    exact ⟨⟨hxB, ⟨x, hxB, hxK⟩⟩, hxK⟩

/-- Membership in `A⁰` is the image of membership in the identity component
of the actual subgroup `A` with its inherited topology.

Blueprint: unitary_shimura.notation
-/
theorem mem_cartanIdentityComponent [TopologicalSpace G] [IsTopologicalGroup G]
    (θ : MulAut G) (B : Subgroup G) (x : G) :
    x ∈ cartanIdentityComponent θ B ↔
      ∃ y : borelThetaIntersection θ B,
        y ∈ connectedComponent (1 : borelThetaIntersection θ B) ∧ (y : G) = x := Iff.rfl

/-- The identity component is contained in the subgroup whose topology is
used to form it.

Blueprint: unitary_shimura.notation
-/
theorem cartanIdentityComponent_le [TopologicalSpace G] [IsTopologicalGroup G]
    (θ : MulAut G) (B : Subgroup G) :
    cartanIdentityComponent θ B ≤ borelThetaIntersection θ B := by
  rintro x ⟨y, _, rfl⟩
  exact y.property

end Langlands.RealCoveringGroups
