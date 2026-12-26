---
id: unitary_shimura.original_ideal_compact_rotations
title: Original compact rotations and root reflections in an ideal
kind: proposition
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.connected_adjoint_ideals
  - unitary_shimura.long_root_compact_adjoint
  - unitary_shimura.normalized_generators_weyl_transport
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalIdealCompactRotations
  declarations:
    - Langlands.RealCoveringGroups.exists_compact_ideal_adjoint_of_cubic
    - Langlands.RealCoveringGroups.exists_compact_ideal_adjoint_eq_half_bracket
    - Langlands.RealCoveringGroups.exists_compact_ideal_root_reflection
verification: {}
---

# Original compact rotations and root reflections in an ideal

Let \(G,K,p,\theta,I,\theta_I\) satisfy the hypotheses of the original
compact ideal Cartan conjugacy theorem, except that compactness of \(K\)
and the Cartan-involution condition are not needed here. Thus \(K\) is
connected, \(p:K\to G\) is smooth, \(\theta p=p\), and the image of
\(dp\) is the fixed algebra of \(d\theta\). The map \(\theta_I\)
is the actual restriction to the original ideal.

**Proposition.** For every \(Z\in I\) with \(\theta_I Z=Z\), and
every \(t\in\mathbb R\), there are \(k\in K\) and an automorphism
\(c\) of \(I\) such that \(c\) is the restriction of
\(\operatorname{Ad}(p(k))\), commutes with \(\theta_I\), and satisfies
\[
cX=X+\sin(t)[Z,X]+(1-\cos(t))[Z,[Z,X]]
\]
for every \(X\in I\) with
\([Z,[Z,[Z,X]]]=-[Z,X]\).

If \([Z,[Z,X]]=-4X\), some such original compact adjoint automorphism
satisfies \(cX=\tfrac12[Z,X]\).

If \(\mathfrak a\) is a split Cartan of \(I\), negated by
\(\theta_I\), and \(\phi_\beta\) is an original normalized root
homomorphism, another such automorphism satisfies
\[
cH=H-\beta(H)\beta^\vee\quad(H\in\mathfrak a),
\qquad c(\mathfrak a)=\mathfrak a.
\]

**Proof.** Lift \(Z\) to \(Y\in\operatorname{Lie}K\) with
\(dp(Y)=Z\), and put \(k=\exp_K(tY)\). Naturality gives
\(p(k)=\exp_G(tZ)\). The cubic adjoint formula in the original
ambient group, followed by the original ideal inclusion, gives the first
identity. Connected adjoint invariance gives preservation of the ideal.
The fixed-subgroup condition \(\theta p=p\) implies commutation with
the restricted involution. Applying the first assertion to \(Z/2\)
at \(t=\pi/2\) gives the second assertion. Applying it to the
normalized compact generator divided by two at \(t=\pi\), and using
the three \(\mathfrak{sl}_2\) bracket relations, gives the root-reflection
formula. This formula is an involution on the Cartan, hence preserves
that same Cartan. \(\square\)
