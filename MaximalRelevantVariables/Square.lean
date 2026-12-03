module

public import MaximalRelevantVariables.Boolean

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# The square of a Boolean function

A Boolean function satisfies `g² = 1`, so its Fourier coefficients satisfy
`∑_U ĝ(U) ĝ(U △ M) = [M = ∅]`. When only the two masks `S` and `T` with `S △ T = M` can pair up
to `M`, this forces `ĝ(S) ĝ(T) = 0`. This is the argument behind the disjointness and vanishing
statements of Parts III–V ("the coefficient of `S ∪ T` in the square of the Boolean section").
-/

open Finset

namespace MaximalRelevantVariables

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma fourier_mul_chi_eq (φ : (ι → ℤˣ) → ℝ) (U T : Finset ι) :
    fourier (fun x => φ x * chi U x) T = fourier φ (symmDiff T U) := by
  have : (fun x => φ x * chi U x) =
      fun x => ∑ S : Finset ι, fourier φ S * chi (symmDiff S U) x := by
    funext x
    rw [fourier_expansion φ x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [mul_assoc, chi_mul]
  rw [this, fourier_sum]
  simp_rw [fourier_const_mul, fourier_chi]
  rw [Finset.sum_eq_single (symmDiff T U)]
  · rw [symmDiff_symmDiff_cancel_right, ite_eq_left rfl, mul_one]
  · intro S _ hS
    rw [ite_eq_right, mul_zero]
    intro h
    apply hS
    rw [← h, symmDiff_symmDiff_cancel_right]
  · simp

/-- **Convolution.** `(φψ)^(M) = ∑_U φ̂(U) ψ̂(U △ M)`. -/
theorem fourier_mul (φ ψ : (ι → ℤˣ) → ℝ) (M : Finset ι) :
    fourier (fun x => φ x * ψ x) M = ∑ U, fourier φ U * fourier ψ (symmDiff U M) := by
  have : (fun x => φ x * ψ x) = fun x => ∑ U : Finset ι, fourier φ U * (chi U x * ψ x) := by
    funext x
    rw [fourier_expansion φ x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun U _ => by ring
  rw [this, fourier_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [fourier_const_mul]
  congr 1
  have e : (fun x => chi U x * ψ x) = fun x => ψ x * chi U x := funext fun x => by ring
  rw [e, fourier_mul_chi_eq, symmDiff_comm]

/-- **The Boolean square identity.** -/
theorem sum_fourier_mul_symmDiff (g : (ι → ℤˣ) → ℤˣ) (M : Finset ι) :
    ∑ U, fourier (toReal g) U * fourier (toReal g) (symmDiff U M) = if M = ∅ then 1 else 0 := by
  rw [← fourier_mul]
  have : (fun x => toReal g x * toReal g x) = fun _ => (1 : ℝ) := by
    funext x
    rw [← sq, toReal_sq]
  rw [this]
  have h1 : (fun _ : ι → ℤˣ => (1 : ℝ)) = chi ∅ := by funext x; simp
  rw [h1, fourier_chi]
  by_cases hM : M = ∅
  · subst hM; simp
  · rw [ite_eq_right (Ne.symm hM), ite_eq_right hM]

/-- **Unique pairing.** If `M ≠ ∅` and the only masks `U` with `ĝ(U) ĝ(U △ M) ≠ 0` are `S` and
`T = S △ M`, then `ĝ(S) ĝ(T) = 0`. -/
theorem fourier_mul_eq_zero_of_unique (g : (ι → ℤˣ) → ℤˣ) {S T : Finset ι}
    (hST : S ≠ T) (hM : symmDiff S T ≠ ∅)
    (huniq : ∀ U, fourier (toReal g) U ≠ 0 → fourier (toReal g) (symmDiff U (symmDiff S T)) ≠ 0 →
      U = S ∨ U = T) :
    fourier (toReal g) S * fourier (toReal g) T = 0 := by
  have hsum := sum_fourier_mul_symmDiff g (symmDiff S T)
  rw [ite_eq_right hM] at hsum
  have hS' : symmDiff S (symmDiff S T) = T := by rw [symmDiff_symmDiff_cancel_left]
  have hT' : symmDiff T (symmDiff S T) = S := by
    rw [symmDiff_comm S T, symmDiff_symmDiff_cancel_left]
  have hsplit : ∑ U, fourier (toReal g) U * fourier (toReal g) (symmDiff U (symmDiff S T)) =
      ∑ U ∈ ({S, T} : Finset (Finset ι)),
        fourier (toReal g) U * fourier (toReal g) (symmDiff U (symmDiff S T)) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro U _ hU
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hU
    by_contra hne
    rcases huniq U (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne) with h | h
    · exact hU.1 h
    · exact hU.2 h
  rw [hsplit, Finset.sum_pair hST, hS', hT'] at hsum
  linarith

end MaximalRelevantVariables
