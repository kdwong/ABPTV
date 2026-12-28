---
id: harish_chandra.central_parameter_family
title: Extension of a family at a prescribed split central character
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.central_splitting
- harish_chandra.central_inducing_character
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.CentralParameterFamily
  declarations:
  - Langlands.HarishChandra.Parabolic.central_parameter_family
---

# Extension of a family at a prescribed split central character

**Proposition.** Consider compatible central projections of parabolics with a common enlarged Levi. Suppose that every parabolic of the smaller family has an opposite in the family. Write $`m,n`$ for the projection and section on the Levi and $`\chi`$ for a Lie character vanishing on the section. If $`\mu_o=\nu_1 n`$, there is a family $`\eta`$ through $`\nu_1`$ with

$$
 \eta_z(Y)=\nu_1(Y)+\mu_z(mY)-\nu_1(nmY).
$$

There is a single invariant Lie character $`c`$ of the enlarged ambient algebra, zero on the compact Lie algebra, whose pullback to each enlarged parabolic with Levi projection $`p_i`$ satisfies

$$
 c|_{\mathfrak p_{1,i}}=(\chi+\eta_z-\mu_z m)p_i.
$$

**Proof.** The expression defining $`\eta_z`$ vanishes on Lie brackets and gives $`\eta_o=\nu_1`$. Substitution shows that the required pullbacks are $`(\chi+\nu_1-\nu_1 nm)p_i`$, independently of $`z`$. Apply the central inducing character theorem to this fixed parameter. $`\square`$
