---
id: harish_chandra.top_coefficient
title: The last coefficient in a finite Taylor quotient
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.quotient_actions
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Filtrations.TopCoefficient
  declarations:
  - Langlands.HarishChandra.Jacquet.parameter_power
  - Langlands.HarishChandra.Jacquet.parameter_stable
  - Langlands.HarishChandra.Jacquet.top_coefficient
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The last coefficient in a finite Taylor quotient

**Lemma.** Let $`T`$ be an injective endomorphism of $`W`$ and let $`e:W\to V`$ be onto with kernel $`TW`$. Let $`m\ge0`$, and let $`p:W\to J`$ have kernel $`T^{m+1}W`$. Then there exists a unique injective linear map $`i:V\to J`$ such that $`i(e w)=p(T^m w)`$. If $`B`$ commutes with $`T`$, it commutes with its powers and preserves $`T^rW`$. If $`e,p`$ intertwine $`B`$ with $`A,D`$, respectively, then $`i`$ intertwines $`A`$ with $`D`$.

**Proof.** Commutation with powers follows by induction and gives stability of the images. Changing $`w`$ by $`Ty`$ does not change the class of $`T^m w`$. Conversely, $`T^m w=T^{m+1} y`$ implies $`w=Ty`$ by injectivity. Thus the formula gives a well-defined injection, uniquely since $`e`$ is onto. Commuting $`B`$ with $`T^m`$ in the formula proves the last assertion. $`\square`$
