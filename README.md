# oeis-a339546

Lean 4 formalization by Shubham Milind Phal and Gemini (Google DeepMind) disproving Hugo Pfoertner's [OEIS A339546](https://oeis.org/A339546) extremal minimum-valence conjecture (2020) and the classical Goldberg (1935), Grace (1963), and Berman-Hanes (1970) mediality conjecture ([OEIS A081621](https://oeis.org/A081621)) for maximum-volume `n`-vertex polyhedra inscribed in the unit sphere `S^2` in `R^3`.

## Main results

- **Combinatorial equivalence of OEIS A339546 extremality and mediality** (`euler_minValence_bound`, `OeisA339546.lean#L197`; `exists_medial_triangulation`, `OeisA339546.lean#L539`; `hasExtremalMinValence_iff_isMedial`, `OeisA339546.lean#L785`): establishes the Euler minimum-valence bound (`minValence G <= 5`, and `minValenceCount G >= 12` when `minValence G = 5`), constructs medial 3-connected planar triangulations for `n = 12` and all `n >= 14`, and proves `HasExtremalMinValence G <-> IsMedialTriangulation G` for `|V| = 12` and all `|V| >= 14`.
- **Two-sided `O(n^(-4/3))` Fejes Toth volume-deficit law and coercive edge-strain lower bound** (`exists_inscribed_volumeDeficit_upper_bound`, `OeisA339546.lean#L1866`; `exists_maxVolumeInscribed`, `OeisA339546.lean#L2784`; `maxVolumeInscribed_oneSkeleton_planarTriangulation`, `OeisA339546.lean#L3343`; `maxVolumeInscribed_coercive_volumeDeficit_lower_bound`, `OeisA339546.lean#L4495`; `maxVolumeInscribed_fejesToth_asymptotic`, `OeisA339546.lean#L4507`): proves existence and simplicial 3-connected planar triangulation structure of maximum-volume `n`-point configurations (`n >= 4`), establishes `|volumeDeficit S - (4 * pi^2 / sqrt 3) / n| <= C / n^(4/3)`, and bounds total quadratic edge-length deviations from `sqrt(8 * pi / (sqrt 3 * n))`.
- **Quantitative nonlinear discrete Gauss Theorema Egregium** (`discrete_gauss_theorema_egregium`, `OeisA339546.lean#L6010`): every orientation-preserving map `p : H_R -> S^2` on the radius-`R` hexagonal lattice ball with edge lengths at most `M * s` (`1 <= M <= R^2 * s / 10^6`, `M * R * s <= 1 / 400`) satisfies `hexStrainEnergy R s p >= 10^(-13) * R^6 * s^4`.
- **Defect-controlled elastic bound, two-sided `Omega(n^(1/6))` defect scars, and disproof of OEIS A339546 and A081621** (`maxVolumeInscribed_defect_energy_lower_bound`, `OeisA339546.lean#L7297`; `maxVolumeInscribed_nonHexDefect_lower_bound`, `OeisA339546.lean#L7312`; `maxVolumeInscribed_two_sided_defect_scars`, `OeisA339546.lean#L7321`; `eventually_not_isMedialTriangulation_maxVolumeInscribed`, `OeisA339546.lean#L7331`; `eventually_not_hasExtremalMinValence_maxVolumeInscribed`, `OeisA339546.lean#L7354`; `not_forall_maxVolumeInscribed_hasExtremalMinValence`, `OeisA339546.lean#L7364`): proves that for all sufficiently large `n`, the 1-skeleton of every maximum-volume `n`-vertex inscribed polyhedron has at least `c_low * n^(1/6)` vertices of valence `<= 5` and at least `c_high * n^(1/6)` vertices of valence `>= 7`, refuting both mediality and `HasExtremalMinValence` for all sufficiently large `n` (and hence universally over `n >= 4`). Determining the smallest counterexample threshold and optimal defect-growth exponent remains open (Remark 6.2 of the companion paper).

## Repository layout

- `OeisA339546.lean` -- complete self-contained formalization (`0` `sorry`, `0` custom axioms, `3` Mathlib imports, `26` definitions, `15` exported theorems).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- theorem-statement interface and configuration for independent kernel verification with `comparator`.
- `paper/oeis_a339546.tex`, `paper/oeis_a339546.pdf` -- companion AMS paper with full proofs and line-number index.
- `formalization.yaml` -- Palomar `v0.4` formalization metadata and declaration alignment.
- `docbuild/` -- documentation build configuration (`doc-gen4`).

## Build and verification

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
```

All exported theorems depend only on the standard Lean 4 axioms `propext`, `Classical.choice`, and `Quot.sound`.

## License and registry

Licensed under Apache-2.0 (`LICENSE`). Metadata conforms to the Palomar registry specification (<https://submit.palomar-registry.org/>).
