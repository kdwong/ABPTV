---
id: unitary_shimura.type_a_even_grassmann_extension
title: Extension of a Grassmannian intertwiner from a reflection-fixed vector
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_orthogonal_grassmann_restriction
- unitary_shimura.type_a_grassmann_reflection_evaluation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAEvenGrassmannExtension
  declarations:
  - Langlands.RealCoveringGroups.existsUnique_typeAOrthogonalGrassmannIntertwiner_of_fixed_reflection
verification:
  alignment: pending
---

# Extension of a Grassmannian intertwiner from a reflection-fixed vector

**Proposition.** Let $K$ be the orthogonal group of a finite-dimensional real coordinate space, and let $K^+=K\cap\mathrm{SL}$ be its special orthogonal subgroup. Let $B\subset K$ be the stabilizer of a coordinate subspace and put $H=B\cap K^+$. Write $P$ and $Q$ for the right translation representations on the complex-valued functions on $B\backslash K$ and $H\backslash K^+$, respectively. Fix a reflection $g$ negating one coordinate. Let $\rho$ be a complex representation of $K$, and suppose that $v$ in its representation space satisfies $\rho(g)v=v$. If the map
$$
\operatorname{Hom}_{K^+}(\rho|_{K^+},Q)\longrightarrow\mathbb C,\qquad
u\longmapsto u(v)(1)
$$
is injective, then each injective $K^+$-equivariant map $u:\rho|_{K^+}\to Q$ is the restriction of a unique $K$-equivariant map $f:\rho\to P$. The map $f$ is injective.

**Proof.** Since $B$ contains $g$, we have $K=BK^+$. Restriction of functions defines a $K^+$-equivariant isomorphism $R:P|_{K^+}\to Q$. Put $f=R^{-1}u$. The map $f_1=P(g)f\rho(g)$ is $K^+$-equivariant because $g$ normalizes $K^+$ and $g^2=1$. Since $\rho(g)v=v$ and functions in $P$ are left $B$-invariant, one has
$$
(Rf_1(v))(1)=f(v)(g)=f(v)(1)=(Rf(v))(1).
$$
The injectivity hypothesis gives $Rf_1=Rf$, so $f_1=f$. Thus $f$ intertwines $g$ as well as $K^+$, and therefore intertwines $K$. Its injectivity and uniqueness follow from the isomorphism $R$ and the injectivity of $u$. $\square$
