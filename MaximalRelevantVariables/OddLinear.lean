module

public import MaximalRelevantVariables.Ternary

/-!
# Odd linear forms (Lemma 6 of the companion paper)

A ternary odd function of degree at most one is an odd linear form `P = ∑_j c_j x_j`. Each non-zero
coefficient has absolute value at least `1/2`, and the absolute values sum to at most one.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MaximalRelevantVariables

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace OddLinear

lemma eq_sum_fourier_singleton_mul_sgn {P : (ι → ℤˣ) → ℝ} (hdeg : DegLE P 1)
    (hodd : fourier P ∅ = 0) (x : ι → ℤˣ) : P x = ∑ j, fourier P {j} * sgn (x j) := by
  have hsub : univ.map ⟨singleton, singleton_injective⟩ ⊆ (univ : Finset (Finset ι)) :=
    subset_univ _
  rw [fourier_expansion P x, ← sum_subset hsub, sum_map]
  · simp [chi_singleton]
  · intro S _ hS
    rcases Nat.lt_or_ge 1 S.card with h | h
    · rw [hdeg S h, zero_mul]
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h | h
      · rw [card_eq_zero.mp h, hodd, zero_mul]
      · obtain ⟨a, rfl⟩ := card_eq_one.mp h
        exact absurd (mem_map_of_mem _ (mem_univ a)) hS

end OddLinear

open OddLinear

/-- **Lemma 6 of [1].** For a ternary odd form `P` of degree at most one, every non-zero
coefficient has absolute value at least `1/2`, and the absolute values sum to at most one. -/
theorem odd_linear_coeffs {P : (ι → ℤˣ) → ℝ} (hP : IsTernary P) (hdeg : DegLE P 1)
    (hodd : fourier P ∅ = 0) :
    (∀ j : ι, fourier P {j} ≠ 0 → 1 / 2 ≤ |fourier P {j}|) ∧
    (∑ j : ι, |fourier P {j}|) ≤ 1 := by
  refine ⟨fun j hj => ?_, ?_⟩
  · obtain ⟨z, hz⟩ := fourier_int hP.isIntValued hdeg {j}
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact hj (by simpa using hz)
    have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hz0
    rw [← hz, abs_mul, pow_one, abs_two] at h1
    linarith
  · set x : ι → ℤˣ := fun j => if 0 ≤ fourier P {j} then 1 else -1
    have hx : P x = ∑ j, |fourier P {j}| := by
      rw [eq_sum_fourier_singleton_mul_sgn hdeg hodd x]
      refine sum_congr rfl fun j _ => ?_
      by_cases h : 0 ≤ fourier P {j}
      · simp [x, h, abs_of_nonneg h]
      · simp [x, h, abs_of_neg (not_le.mp h)]
    rw [← hx]
    rcases hP x with h | h | h <;> rw [h] <;> norm_num

end MaximalRelevantVariables
