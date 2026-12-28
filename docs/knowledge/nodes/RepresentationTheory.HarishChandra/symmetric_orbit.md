---
id: harish_chandra.symmetric_orbit
title: Regular functions on the compact quotient of a symmetric pair
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.killing_orbit
- harish_chandra.translation_descent
- harish_chandra.coordinate_tangent
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.SymmetricOrbit
  declarations:
  - Langlands.HarishChandra.Orbit.compact_tangent
  - Langlands.HarishChandra.Orbit.symmetric_orbit
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Regular functions on the compact quotient of a symmetric pair

**Theorem.** Suppose $`\mathfrak g`$ is reductive,
$`\mathfrak g=\mathfrak k+\mathfrak s`$ and
$`[\mathfrak s,\mathfrak s]\subset\mathfrak k`$. Let $`a`$ have
semisimple adjoint action and let its Killing functional vanish
on $`\mathfrak k`$. If $`H\subset K`$ is its stabilizer, every regular
function on $`K`$ invariant under left translation by $`H`$ is a
polynomial in $`k\mapsto\kappa(a,\mathrm{Ad}(k)X)`$.

**Proof.** Write $`R_X`$ for the displayed functions. They vanish
identically for $`X\in\mathfrak k`$ by invariance of $`\mathfrak k`$.
At any complex point $`u`$ of the generated algebra suppose
$`u(D_ZR_X)=0`$ for every $`Z\in\mathfrak k`$. Replacing $`X`$ by its
$`\mathfrak s`$ component leaves $`R_X`$ unchanged. The derivative
identity gives $`u(R_{[Y,X]})=0`$ for $`Y\in\mathfrak k`$, and this
also holds for $`Y\in\mathfrak s`$ by the bracket condition.
The tangent relation for the Killing orbit therefore puts the
centered coordinate in the square of the point ideal. This is
the coordinate criterion for spanning the tangent space.

If $`R_X(k)=R_X(l)`$ for all $`X`$, replace $`X`$ by
$`\mathrm{Ad}(l^{-1})X`$ to obtain $`kl^{-1}\in H`$. Thus
the function is constant on the fibres. Apply translation
descent. $`\square`$
