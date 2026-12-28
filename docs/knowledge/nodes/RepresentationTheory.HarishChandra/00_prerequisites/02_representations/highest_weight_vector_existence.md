---
id: unitary_shimura.highest_weight_vector_existence
title: Existence of highest-weight vectors from positive weight spaces
kind: proposition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
  - RepresentationTheory.HarishChandra
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.highest_weight_vector
  - unitary_shimura.highest_weight_lowering
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.HighestWeightVector
  declarations:
    - Langlands.RealCoveringGroups.IsHighestWeightVector.sub_weight_mem_closure
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Existence of highest-weight vectors from positive weight spaces

Let \(\mathfrak l\) be a complex Lie algebra, let \(V\) be a
nonzero finite-dimensional complex \(\mathfrak l\)-module, and let
\(\mathfrak h\subseteq\mathfrak l\) be a nilpotent Lie subalgebra.
For \(\alpha\in\mathfrak h^*\), let \(\mathfrak l_\alpha\)
denote its ordinary weight space in the adjoint representation.

**Proposition.** Let \(\mathfrak n_+\subseteq\mathfrak l\) be a Lie
subalgebra. Suppose that a family
\((\alpha_j)_{j\in J}\subseteq\mathfrak h^*\) and an element
\(H_0\in\mathfrak h\) satisfy
\[
\mathfrak n_+\subseteq\sum_{j\in J}\mathfrak l_{\alpha_j},
\qquad \operatorname{Re}\alpha_j(H_0)>0\quad(j\in J).
\]
Then there exist \(\lambda\in\mathfrak h^*\) and a
[[node:unitary_shimura.highest_weight_vector|highest-weight vector]]
\(v\) of weight \(\lambda\) relative to
\((\mathfrak h,\mathfrak n_+)\).

**Proof.** The simultaneous generalized weight set for the nilpotent
algebra \(\mathfrak h\) is finite and nonempty. Each generalized
weight has an ordinary weight vector, by Engel's theorem applied
after subtracting that weight. Choose a generalized weight
\(\lambda\) maximizing \(\operatorname{Re}\lambda(H_0)\), and
choose a nonzero ordinary vector \(v\in V_\lambda\).

Let \(X\in\mathfrak l_{\alpha_j}\). The Lie module identity shows
that \(Xv\in V_{\lambda+\alpha_j}\). If \(Xv\ne0\), then
\(\lambda+\alpha_j\) is another generalized weight, whereas
\[
\operatorname{Re}(\lambda+\alpha_j)(H_0)>\operatorname{Re}\lambda(H_0),
\]
contrary to maximality. Thus \(Xv=0\). The spanning hypothesis
and linearity give \(\mathfrak n_+v=0\). Hence \(v\) satisfies
the stated highest-weight-vector conditions. \(\square\)

**Corollary.** Suppose in addition that \(V\) is irreducible. Let
\(\mathfrak n_-\) and \(\mathfrak b\) be Lie subalgebras satisfying
\[
\mathfrak l=\mathfrak n_-+\mathfrak b,\qquad
\mathfrak b=\mathfrak h+\mathfrak n_+,
\qquad
\mathfrak n_-\subseteq\sum_{j\in J}\mathfrak l_{-\alpha_j}.
\]
For any highest-weight vector of weight \(\lambda\), every ordinary
weight \(\xi\) satisfies
\[
\lambda-\xi\in\mathbb Z_{\ge0}\{\alpha_j:j\in J\},
\]
where the right-hand side denotes the additive submonoid generated
by the displayed family.

**Proof.** Apply the
[[node:unitary_shimura.highest_weight_lowering|highest-weight subtraction theorem]]
to the Cartan-weight and positive-annihilation conditions in the
definition of the given vector. \(\square\)

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/HighestWeightVector.lean#L41) includes supplementary proofs for this entry.
