---
id: harish_chandra.minimal_monoform
title: Monoformness of induction from minimal Jacquet functionals
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.monoform_tests
- harish_chandra.evaluation_coinvariants
- harish_chandra.evaluation_submodule
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.MinimalMonoform
  declarations:
  - Langlands.HarishChandra.Parabolic.minimal_monoform
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Monoformness of induction from minimal Jacquet functionals

**Theorem.** Let $`D=I_P(F,\eta)`$ with $`F`$ irreducible and $`\eta`$ an invariant Lie character trivial on the compact Lie algebra of the Levi. Let $`a`$ act on $`F`$ by $`\omega`$ and put $`\chi=\eta(a)+\rho_P(a)+\omega`$. Suppose the positive radical directions of $`a`$ together with a set $`M`$ of nonzero root directions of the Levi span the image of a finite-dimensional nilpotent Lie algebra $`\mathfrak u`$. Assume $`D`$ is finitely generated over $`U(\mathfrak u)`$, $`F/MF\ne 0`$, and that for each $`\mathfrak u`$-torsion form $`f`$ in $`D^*`$ some polynomial $`p`$ nonzero on $`\chi-\mathbb R_{\ge0}`$ satisfies $`f(p(a)\ker q)=0`$, where $`q`$ denotes evaluation. Then $`D`$ is monoform.

**Proof.** The defining relations of normalized induction give $`qa=\chi q`$. The positive radical directions evaluate to zero, and the character and half trace both vanish on the indicated Levi roots, so $`q(\mathfrak uD)\subseteq MF\ne F`$. Evaluation maps every nonzero submodule onto $`F`$ by separation and irreducibility. The criterion on the minimal torsion dual now applies. $`\square`$
