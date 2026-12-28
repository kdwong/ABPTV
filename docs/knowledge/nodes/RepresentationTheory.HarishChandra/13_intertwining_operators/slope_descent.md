---
id: unitary_shimura.slope_descent
title: Weyl descent by reflections changing the slope
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.split_transport
- unitary_shimura.positive_parameter
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.SlopeDescent
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.slope_descent
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Weyl descent by reflections changing the slope

**Lemma.** Suppose that $`\zeta`$ is parabolically positive for the simple Levi subsystem $`J`$. Let $`\mathcal E(c,\lambda)`$ be a property of functions $`c`$ on the complexified split summand and weights $`\lambda\in X`$. Assume that for every simple reflection $`s`$ with $`s\lambda\ne\lambda`$ the property implies $`\mathcal E(y\mapsto c(ys),s\lambda)`$. If $`w`$ inverts no positive Levi root and $`\mathcal E(c,w\zeta)`$ holds, there exists $`C`$ with $`\mathcal E(C,\zeta)`$ and $`C(yw)=c(y)`$ for every $`y`$.

**Proof.** Choose a reduced expression. In a nonempty word write $`w=s_\alpha v`$. The coroot $`v^{-1}\alpha^\vee`$ is a positive coroot outside the Levi subsystem. Thus $`\langle v\zeta,\alpha^\vee\rangle>0`$, so $`s_\alpha`$ changes the slope. The hypothesis removes the first reflection. Apply induction to the remaining word. The relation $`(ys_\alpha)s_\alpha=y`$ gives the asserted identity. $`\square`$
