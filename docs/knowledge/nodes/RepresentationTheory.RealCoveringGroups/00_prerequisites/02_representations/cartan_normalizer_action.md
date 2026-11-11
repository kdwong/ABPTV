---
id: unitary_shimura.cartan_normalizer_action
title: The actual Cartan normalizer action and dominant weight evaluations
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.cartan_weight_conjugacy
  - unitary_shimura.finite_orbit_dominance
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanNormalizerAction
  declarations:
    - Langlands.RealCoveringGroups.cartanNormalizerAdjointHom
    - Langlands.RealCoveringGroups.exists_normalizer_nonnegative_of_finite_invariant_set
    - Langlands.RealCoveringGroups.exists_dominant_direction_preserving_weight_evaluations
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The actual Cartan normalizer action and dominant weight evaluations

Let \(K\) be a finite-dimensional real Lie group, let
\(\mathfrak a\subseteq\operatorname{Lie}(K)_{\mathbb C}\) be a
complex Lie subalgebra, and let \(N\subseteq K\) be a subgroup such
that \(\operatorname{Ad}(n)\mathfrak a=\mathfrak a\) for every
\(n\in N\).

**Definition.** The adjoint representation of \(N\) on
\(\mathfrak a\) is
\[
e:N\longrightarrow\operatorname{GL}_{\mathbb C}(\mathfrak a),
\qquad e(n)=\operatorname{Ad}(n)|_{\mathfrak a}.
\]
The identity \(e(nm)=e(n)e(m)\) follows from the corresponding
identity for the actual adjoint action.

Let \(D\subseteq\mathfrak a\) be finite and invariant under this
action. Regard \(\mathfrak a\) also as a real vector space. Fix an
index set \(J\), real linear functionals \(\alpha_j\) and directions
\(r_j\in\mathfrak a\) for \(j\in J\), and a real linear functional
\(q\) such that, for every \(j\in J\),
\[
q(r_j)>0,
\qquad e(s_j)H=H-\alpha_j(H)r_j\quad(H\in D)
\]
for some \(s_j\in N\). The reflection formula is required only on
the tested directions; in the compact application these lie in
\(i\mathfrak t\).

**Proposition.** Let \(\rho\) be an original smooth
finite-dimensional complex representation of \(K\). For every
\(H\in D\), there exists \(Y\in D\) such that
\(\alpha_j(Y)\geq0\) for every \(j\), and every ordinary
\(\mathfrak a\)-weight \(\xi\) of the actual differentiated
representation has an ordinary weight \(\nu\) of that same
representation satisfying
\[
\xi(H)=\nu(Y).
\]

**Proof.** Give \(\mathfrak a\) the group action induced by the
defined adjoint representation. The finite-orbit theorem supplies
\(n\in N\) with \(Y=e(n)H\) satisfying all the nonnegative
evaluations. Invariance puts \(Y\) in \(D\). The actual weight-space
transport theorem gives the ordinary weight
\(\nu=\xi\circ e(n)^{-1}\), whose evaluation at \(Y\) is
\(\xi(H)\). \(\square\)

For the compact highest-weight criterion, take \(N\) inside the original
torus normalizer and containing the required compact-root reflection
representatives. The \(\alpha_j\) are the chosen compact root
evaluations, and the displayed reflection and positivity hypotheses
must be proved for those roots.
