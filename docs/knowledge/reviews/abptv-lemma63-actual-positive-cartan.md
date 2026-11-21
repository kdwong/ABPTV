# Direct positive Cartan image from actual cocharacters

Date: 2026-11-12
Home: `unitary_shimura.associated_root_datum_and_cartan_image`.

## Assertions

`ActualPositiveCartanImage.lean` proves naturality of the actual cocharacter unit tangent under an algebraic torus map. If twice each member of a tangent-spanning integral cocharacter family lifts to the source, it derives surjectivity of the differential. The identity-component image theorem then follows from the existing split-torus exponential argument. The additional `two_smul_mem_range_of_even_pairing_range` derives the required twice-lattice inclusion from the exact even-pairing radical image of the lattice map.

`ActualPositiveCartanFromCoroots.lean` proves that a family whose images under a linear equivalence span the target also spans the original vector space. `actual_positiveCartan_image_of_coroot_comparison` combines this with a supplied source realized datum, an actual target cocharacter lattice map, the prescribed algebraic map on source cocharacters, and the even-pairing radical identity. The actual geometric coroot tangent equality supplies its comparison hypothesis; the existing root-system coroot-span theorem supplies its span hypothesis. No target realized root datum, target lattice saturation, assumed differential surjectivity, or assumed positive-image equality remains.

## Verification

Both modules passed focused ordinary Lean compilation without diagnostics into the repaired isolated cache. Local instances have unique names to avoid generated-name conflicts when combining imports. The first module and its cocharacter prerequisite passed a combined eight-declaration audit, using only `propext`, `Classical.choice`, and `Quot.sound` (`tmp/actual-positive-cartan-image-axioms.log`). The final two-declaration wrapper audit is recorded separately in `tmp/actual-positive-cartan-from-coroots-axioms.log`.

Design lint has 16 unrelated existing findings and none in these modules. No full build, shared catalogue registration, commit, or publication is claimed. Final original-group assembly remains with the coordinator.

Final wrapper audit completed successfully: both declarations use only propext, Classical.choice and Quot.sound. All ten principal declarations across the three new modules are now focused-checked and audited. This is a prerequisite checkpoint, not a claim of full paper completion.
