# Status

Formalization of Theorem 1 (`R_d = 2 R_{d-1} + 2` for `d ≥ 2`, `R_d = 3 · 2^{d-1} - 2` for `d ≥ 1`).

## Result: complete

- [x] The whole development builds with **no `sorry`, `admit`, `native_decide`, or new `axiom`**
      outside the four required `sorry` placeholders in `Challenge.lean`.
- [x] `#print axioms` for `theorem_1`, `walsh_expansion`, `walshCoeff_unique` and
      `maxRelevant_isGreatest` reports only `[propext, Classical.choice, Quot.sound]`.
- [x] `lake comparator` accepts the solution: the Lean kernel and the external `con-ron` and
      `nanoda` kernels all verify it against `Challenge.lean`.

## Statement

- [x] `Challenge.lean`: definitions (cube, Walsh coefficients, spectrum support, degree, relevant
      variables, `R_d`) and the statements `walsh_expansion`, `walshCoeff_unique`,
      `maxRelevant_isGreatest`, `theorem_1` (all `sorry` in the challenge, as required).
- [x] `comparator.json`: theorem names, permitted axioms, and `walshCoeff` as a definition hole
      (see the note below).
- [x] README section explaining why the Lean statement matches the paper.

## Proof structure

- [x] `Solution.lean`: the four Challenge theorems proved from `Main`.
- [x] `Main.lean`: `theorem_1`/`R_add_two` reduced to `not_setting` (upper bound) and `R_succ_ge`
      (lower bound).
- [x] Lower bound `R_{d+1} ≥ 2 R_d + 2` (`Doubling.R_succ_ge`, construction `G(a, b, u, v)`).
- [x] Upper bound `not_setting` reduced to `section_data` + `NumericCore`.

## Proved lemmas (0 `sorry`)

- [x] Fourier infrastructure on finite sign cubes (`Fourier`, `Derivative`, `Boolean`, `Ternary`,
      `Square`, `Potential`, `Selector`, `Neighborhood`, `Sections`, `Maximizer`, `SupportGap`,
      `EnergyGap`, `MinSupport`, `TwoUnitGap`).
- [x] `Basic.lean`/`Boolean.lean` bridge: `R d := maxRelevant d`, `card_relSet_le_R`,
      `exists_extremizer`, `relevantSet_eq_relSet`, `degree_le_iff`, `walshCoeff_eq_fourier`.
- [x] `Cube.lean`: supports, relevant variables, influence, hull/blocks/eqCount, `card_hull_mul`,
      `IsFlat`, `Setting`.
- [x] `NumericCore.lean`: the arithmetic of Sections 6–7 (`numeric_core`, `numeric_c_zero`,
      `four_le_of_influence`).
- [x] `PartitionBound.lean`: affine partition bound `card_biUnion_eqIdx_le : |Z| ≤ 2(m-1)`.
- [x] `Lemma3.lean`: the construction (4) (level-by-level duplication + parity variable).
- [x] `BlockFlat.lean`: the degree identities (2) and (3) for functions supported on a flat.
- [x] `SideDoubling.lean`: the restrictions to `x_a = ε x_b`, (7) and (8).
- [x] `Config.lean`: the optimal configuration of Section 4.
- [x] `OddLinear.lean`: the odd-linear-form bound (Lemma 6 of [1], `odd_linear_coeffs`).
- [x] `Lemma4.lean`: `toReal_eq_mul_deriv` and the cube partition `lemma4` into `m = 2^c` flats.
- [x] `Lemma5.lean`: the doubling identity `R_d + 2 = 2^t (R_{d-t} + 2)` on a flat.
- [x] `Section4.lean`: the configuration inequalities (10) (`Config.params`).
- [x] `Lemma7.lean`: the row-count-maximizing partition (Lemma 7, `t_y = |I_y|`).
- [x] `Lemma8.lean`: the unique-common-product and `g - 2` hitting bound (Lemma 8).
- [x] `Lemma9.lean`: the bound (13) `(d+2)^2 < 2^{g-1}`.
- [x] `Section6.lean`: the row/column counting (Lemmas 6–8, inequalities (17)–(20)) producing the
      inputs of `NumericCore` (`section_data`).

## Notes on the paper

- The partition bound cited from the proof of Theorem 46 of the companion paper [1] (which is not
  available) is proved here independently (`PartitionBound.card_biUnion_eqIdx_le`): the normals of
  `m` affine pieces partitioning a nonempty affine set over `F_2` span at most `m - 1` new
  dimensions (a covering form of Rado's theorem, by strong induction on `m`), and the index set
  used by the equations has at most `2(m-1)` elements (a graph argument: every used index lies in a
  block of size ≥ 2).
- Other results cited from [1] are reproved in this repository: the support lower bound
  (Lemma 53 of [1], `card_support_ge`), the degree-`d 2^{d-1}` bound (Theorem 1 of [1],
  `card_relSet_le`), the parity `f(-x) = (-1)^d f(x)` of a maximizer (Lemma 47 of [1],
  `parity_of_maximizer`), the block spectrum (Lemma 24 of [1], `fourier_blockFlat`), the doubling
  construction (construction (2) of [1], `R_succ_ge`), and the odd-linear-form bound (Lemma 6 of
  [1]).

## Note on the `walshCoeff` definition hole

`comparator.json` lists `MaximalRelevantVariables.walshCoeff` under `definition_names`. The literal
`2` in its definition `(2 ^ n : ℝ)⁻¹ * …` makes Lean lift an `OfNat`/`AtLeastTwo` instance to a
module-private auxiliary proof whose name embeds the module it is elaborated in
(`_private.Challenge.0.…` in the challenge). No definition in any other module can reproduce that
name, so the `walshCoeff` of the self-contained `Challenge` and the identical one rebuilt for the
`Solution` can never be *structurally* equal, even though they are the same definition character for
character. A definition hole makes the comparator check that the two agree on **type** while every
other definition stays checked by **value**. This does not weaken the result: `walsh_expansion`
together with `walshCoeff_unique` force `walshCoeff` to be the unique coefficient function of the
Walsh expansion (relative to `walsh`, which is checked by value), so no alternative `walshCoeff`
could satisfy both theorems.
