module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.Ring.Units
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Lattice.Nat

public section

namespace MaximalRelevantVariables

/-- The cube `{-1, 1}ⁿ`. Signs are the units of `ℤ`, since `ℤˣ = {1, -1}`. -/
abbrev Cube (n : ℕ) : Type := Fin n → ℤˣ

/-- A Boolean function `f : {-1, 1}ⁿ → {-1, 1}`. -/
abbrev BooleanFunction (n : ℕ) : Type := Cube n → ℤˣ

/-- The Walsh function `w_T(x) = ∏_{j ∈ T} x_j`. -/
def walsh {n : ℕ} (T : Finset (Fin n)) (x : Cube n) : ℝ :=
  ∏ j ∈ T, ((x j : ℤ) : ℝ)

/-- The Walsh coefficient `f̂(T) = 𝔼[f w_T] = 2⁻ⁿ ∑_x f(x) w_T(x)`, for the uniform measure on
the cube. -/
noncomputable def walshCoeff {n : ℕ} (f : BooleanFunction n) (T : Finset (Fin n)) : ℝ :=
  (2 ^ n : ℝ)⁻¹ * ∑ x : Cube n, ((f x : ℤ) : ℝ) * walsh T x

/-- The support of the spectrum `S(f) = {T : f̂(T) ≠ 0}`. -/
noncomputable def spectrumSupport {n : ℕ} (f : BooleanFunction n) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun T => walshCoeff f T ≠ 0

/-- The degree `deg(f) = max {|T| : T ∈ S(f)}` of the Walsh expansion of `f`. -/
noncomputable def degree {n : ℕ} (f : BooleanFunction n) : ℕ :=
  (spectrumSupport f).sup Finset.card

/-- The variable `x_i` is relevant for `f` if changing the sign of `x_i` changes the value of `f`
at some point of the cube. -/
def IsRelevant {n : ℕ} (f : BooleanFunction n) (i : Fin n) : Prop :=
  ∃ x : Cube n, f (Function.update x i (-x i)) ≠ f x

open Classical in
/-- The set `R(f)` of indices of the relevant variables of `f`; its cardinality is `R(f)`. -/
noncomputable def relevantSet {n : ℕ} (f : BooleanFunction n) : Finset (Fin n) :=
  Finset.univ.filter fun i => IsRelevant f i

/-- The values of `R(f)` over all Boolean functions `f : {-1, 1}ⁿ → {-1, 1}` with `deg(f) ≤ d`
and `n ≥ 1`. -/
def relevantCounts (d : ℕ) : Set ℕ :=
  {N | ∃ n : ℕ, 1 ≤ n ∧ ∃ f : BooleanFunction n, degree f ≤ d ∧ (relevantSet f).card = N}

/-- `R_d = max {R(f) : f : {-1, 1}ⁿ → {-1, 1}, deg(f) ≤ d, n ≥ 1}`. -/
noncomputable def maxRelevant (d : ℕ) : ℕ :=
  sSup (relevantCounts d)

/-- The Walsh expansion `f = ∑_T f̂(T) w_T`. -/
theorem walsh_expansion {n : ℕ} (f : BooleanFunction n) (x : Cube n) :
    ((f x : ℤ) : ℝ) = ∑ T : Finset (Fin n), walshCoeff f T * walsh T x := by
  sorry

/-- The coefficients of the Walsh expansion are unique. -/
theorem walshCoeff_unique {n : ℕ} (f : BooleanFunction n) (c : Finset (Fin n) → ℝ)
    (hc : ∀ x : Cube n, ((f x : ℤ) : ℝ) = ∑ T : Finset (Fin n), c T * walsh T x) :
    c = walshCoeff f := by
  sorry

/-- The maximum defining `R_d` is attained. -/
theorem maxRelevant_isGreatest (d : ℕ) : IsGreatest (relevantCounts d) (maxRelevant d) := by
  sorry

/-- **Theorem 1.** For every `d ≥ 2`, `R_d = 2 R_{d-1} + 2`. Thus `R_d = 3 · 2^{d-1} - 2` for
`d ≥ 1`. -/
theorem theorem_1 :
    (∀ d : ℕ, 2 ≤ d → maxRelevant d = 2 * maxRelevant (d - 1) + 2) ∧
    (∀ d : ℕ, 1 ≤ d → maxRelevant d = 3 * 2 ^ (d - 1) - 2) := by
  sorry

end MaximalRelevantVariables
