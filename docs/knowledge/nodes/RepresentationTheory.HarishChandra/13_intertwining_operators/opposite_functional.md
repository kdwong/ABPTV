---
id: unitary_shimura.opposite_functional
title: Opposite parabolic covariance of the weak integral
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- harish_chandra.leading_form
- unitary_shimura.analytic_coefficients
- harish_chandra.parabolic_covariance
- unitary_shimura.open_cell_formula
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.OppositeFunctional
  declarations:
  - Langlands.RealCoveringGroups.opposite_functional
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Opposite parabolic covariance of the weak integral

**Theorem.** Let $`V`$ be a $`(\mathfrak g,K)`$-module. Use the notation of
[[node:harish_chandra.parabolic_covariance|the parabolic covariance proposition]]
and assume $`E`$ irreducible. Choose $`H\in\mathfrak q`$ as in that proposition,
commuting with $`t\mathfrak l`$ and fixed by $`K_L`$. Suppose
$`e\colon V^\vee\to E^*`$ intertwines the dual Levi actions, so that

$$
 e(\pi^\vee(i(k)^{-1})f)(x)=(ef)(\tau(k)x),\qquad
 e(-d\pi^\vee(jtZ)f)(x)=(ef)(D(tZ)x).
$$

Let $`m`$ be an analytic coefficient for $`A=d\pi(jH)`$ and the evaluation
pairing, satisfying [[node:unitary_shimura.open_cell_formula|the open cell formula]].
Assume each weak integral $`L(v,f)`$ has the form $`(ef)(x_v)`$ for some
$`x_v\in E`$, and some $`L(v,f)`$ is nonzero. Then there exists a unique
nonzero $`(\mathfrak q,K_L)`$-map $`\beta\colon V\to E`$ with

$$
 (ef)(\beta v)=L(v,f)
$$

for all $`v\in V`$ and $`f\in V^\vee`$.

**Proof.** Nonvanishing implies $`e\ne 0`$. By irreducibility $`e(V^\vee)`$
separates $`E`$. Hence $`\beta(v)=x_v`$ is unique and linear by the weak
integral proposition. The transpose of $`\pi(i k)`$ on $`V^\vee`$ is
$`\pi^\vee(i(k)^{-1})`$, and the transpose of $`d\pi(jY)`$ is $`-d\pi^\vee(jY)`$.
By [[node:unitary_shimura.analytic_coefficients|the coefficient identities]],
the limit therefore intertwines $`K_L`$ and $`\mathfrak l`$ after testing
against each $`ef`$. For each negative root vector of weight $`a<0`$, the
factor $`e^{at}`$ forces the tested limit to be zero. Apply the
[[node:harish_chandra.leading_form|theorem on algebraic leading forms]]. $`\square`$
