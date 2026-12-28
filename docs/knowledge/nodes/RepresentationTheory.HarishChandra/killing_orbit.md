---
id: harish_chandra.killing_orbit
title: The tangent relation at arbitrary points of the Killing orbit closure
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.coadjoint_coordinates
- harish_chandra.coordinate_tangent
- harish_chandra.killing_coordinates
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.KillingOrbit
  declarations:
  - Langlands.HarishChandra.Orbit.killing_point
  - Langlands.HarishChandra.Orbit.killing_relation
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The tangent relation at arbitrary points of the Killing orbit closure

**Lemma.** Suppose $\mathfrak g$ is reductive, $a\in\mathfrak g$
has semisimple adjoint action and $R_X(k)=\kappa(a,\operatorname{Ad}(k)X)$.
Let $u$ be any complex point of $A_R$. Then $u(R_X)=\kappa(b,X)$
for some $b\in\mathfrak g$. Moreover, if $u(R_{[Y,X]})=0$ for all
$Y\in\mathfrak g$ then $R_X-u(R_X)$ lies in the square of the
centered coordinate ideal.

**Proof.** The functional $uR$ vanishes on the radical of the Killing
form by invariance, giving $b$. Put
$T(k)=\operatorname{ad}(\operatorname{Ad}(k^{-1})a)$ and
$B=\operatorname{ad}b$. The linear coordinates of $T-B$ are precisely
the centered coordinates by the trace realization of the Killing
form. The minimal polynomial of $\operatorname{ad}a$ is separable
and annihilates all $T(k)$. Invariance of the Killing form puts
$[b,X]$ in its radical, hence in the centre. Thus $B$ commutes
with $\operatorname{ad}X$. The point variation lemma with linear
form $C\mapsto\operatorname{tr}((\operatorname{ad}X)C)$ gives the
assertion. $\square$
