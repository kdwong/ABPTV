# Actual cocharacter differential and integral span lift

Date: 2026-11-12
Home node: `unitary_shimura.associated_root_datum_and_cartan_image`.

`ActualCocharacterDifferential.lean` proves differentiation of multiplication of actual algebraic cocharacters, bundles the result as `cocharacterIntegralDifferential`, and proves injectivity from the existing algebraic differential rigidity theorem. Its carrier is the standard `Additive` wrapper of the existing categorical cocharacter hom group; no alternative cocharacter object or arbitrary group law is introduced.

`exists_lift_span_through_injective` constructs the integral-span lift through any injective integral linear map from the supplied generating family. It proves injectivity, compatibility with inclusion, and values on generators. It does not assume or conclude saturation of the cocharacter lattice. For the original Cartan, compose the actual differential with the already constructed tangent equivalence and apply the lemma to actual coroots. Rational root-span subtype transport is separate assembly work.

Focused ordinary Lean compilation exited 0 without diagnostics, writing only the repaired isolated cache. `ActualCocharacterDifferentialAudit.lean` checks all four principal declarations; all use only `propext`, `Classical.choice`, and `Quot.sound`. Audit log: `tmp/actual-cocharacter-differential-axioms.log`. Design lint completed with 16 unrelated existing findings and none in this module; output `tmp/actual-cocharacter-differential-design-lint.log`.

No shared catalogue/umbrella changes, full build, or publication claimed. The additional positive-image helper is separately checked and reported.
