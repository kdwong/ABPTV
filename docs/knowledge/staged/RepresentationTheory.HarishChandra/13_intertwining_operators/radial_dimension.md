---
id: unitary_shimura.radial_dimension
title: Restricted dimensions and the trace on the opposite radical
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.radial_multiplicity
- unitary_shimura.count_root_rays
- harish_chandra.homogeneous_coordinates
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RadialMultiplicity
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.SplitCartan.radial_count
---

# Restricted dimensions and the trace on the opposite radical

**Proposition.** Let $`\delta`$ be positive on the simple roots. Suppose that $`f_i`$ form a basis of the negative spectral subspace of $`\mathrm{ad}\thinspace A(\delta)`$, with $`f_i\in\mathfrak g^-(c_i\alpha_i)`$, $`c_i>0`$, $`\alpha_i`$ positive. Let $`D\subset\mathbb R_{>0}`$ be finite and contain every $`c_i`$. Then for every restricted root $`\beta`$ of the reduced system,

$$
\sum_{i:\alpha_i=\beta}c_i=
\begin{cases}
m_D(\beta)&\text{if }\beta>0,\\
0&\text{if }\beta<0.
\end{cases}
$$

**Proof.** For $`\beta>0`$ and $`d\in D`$, the eigenvalue $`-d\delta(\beta)`$ is negative. Thus $`\mathfrak g^-(d\beta)`$ lies in the span of the $`f_i`$. Counting simultaneous weights gives dimension $`\lvert\lbrace i\mid c_i\alpha_i=d\beta\rbrace\rvert`$. Apply the lemma on one restricted root ray. If $`\beta<0`$, no $`\alpha_i`$ equals $`\beta`$. $`\square`$
