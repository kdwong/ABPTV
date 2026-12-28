---
id: unitary_shimura.radial_multiplicity
title: Restricted root spaces and weighted multiplicities
kind: definition
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.split_cartan
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RadialMultiplicity
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.SplitCartan.oppositeWeightSpace
  - Langlands.RealCoveringGroups.StandardIntegral.SplitCartan.radialMultiplicity
---

# Restricted root spaces and weighted multiplicities

**Definition.** Write $`A`$ for the split Cartan map and $`X`$ for the real vector space containing the restricted roots. For $`\lambda\in X`$ put

$$
\mathfrak g^-(\lambda)=\bigcap_{y\in X^\vee}\ker(\mathrm{ad}\thinspace A(y)+y(\lambda)\mathrm{id}).
$$

For a finite set $`D\subset \mathbb R_{>0}`$ and a restricted root $`\alpha`$ of the reduced system put

$$
m_D(\alpha)=\sum_{d\in D}d\thinspace\dim_{\mathbb C}\mathfrak g^-(d\alpha).
$$

The sign convention agrees with the quotient by the minimal parabolic in the determinant construction.
