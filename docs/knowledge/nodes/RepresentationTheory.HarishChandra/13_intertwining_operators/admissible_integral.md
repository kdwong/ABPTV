---
id: unitary_shimura.admissible_integral
title: Algebraic values of the weak open cell integral
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- harish_chandra.leading_form
- harish_chandra.weak_integral
- unitary_shimura.open_cell_formula
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Integrals.AdmissibleIntegral
  declarations:
  - Langlands.RealCoveringGroups.OpenCellFormula.pairing
  - Langlands.RealCoveringGroups.OpenCellFormula.pairing_group
  - Langlands.RealCoveringGroups.OpenCellFormula.represented
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Algebraic values of the weak open cell integral

**Definition.** For $`V`$ an algebraic $`(\mathfrak g,K)`$-module and
$`F=V^\vee`$, let $`L\colon V\times F\to\mathbb C`$ be the scalar integral
$`L(v,f)=\int B_{v,f}(n,1)\thinspace dn`$ of
[[node:unitary_shimura.open_cell_formula|the open cell formula]].

**Proposition.** Let $`H`$ be a complex reductive algebraic group with a
homomorphism $`i\colon H\to K`$ pulling regular functions back to regular
functions. Let $`E`$ be an admissible rational $`H`$-module, and let
$`e\colon F\to E^*`$ be $`H`$-equivariant. Assume the split direction
defining the analytic coefficients is fixed by $`i(H)`$. Assume also that
$`B_{v,f}(n,1)=0`$ almost everywhere for all $`v`$ whenever $`ef=0`$. Then
$`L`$ is bilinear and for every $`v`$ there exists $`x\in E`$ such that

$$
 L(v,f)=(ef)(x)\qquad(f\in F).
$$

**Proof.** Bilinearity follows by passage to the limit. Commutation with
$`i(H)`$ gives $`L(\pi(ik)v,f)=L(v,\pi^\vee(i(k)^{-1})f)`$. Thus both
$`v\mapsto L(v,\cdot)`$ and $`x\mapsto(f\mapsto(ef)(x))`$ are $`H`$-maps
to $`F^*`$. The first map vanishes on tests killed by the second by the
hypothesis on the integrand. Restriction preserves local finiteness and,
by the condition on $`i`$, rationality. Apply the
[[node:harish_chandra.leading_form|representation theorem for leading forms]]. $`\square`$
