module

public import MaximalRelevantVariables.Main

public section

namespace MaximalRelevantVariables

/-- The Walsh expansion `f = ∑_T f̂(T) w_T`. -/
theorem walsh_expansion {n : ℕ} (f : BooleanFunction n) (x : Cube n) :
    ((f x : ℤ) : ℝ) = ∑ T : Finset (Fin n), walshCoeff f T * walsh T x := by
  have h := fourier_expansion (toReal f) x
  simp only [walshCoeff_eq_fourier]
  exact h

/-- The coefficients of the Walsh expansion are unique. -/
theorem walshCoeff_unique {n : ℕ} (f : BooleanFunction n) (c : Finset (Fin n) → ℝ)
    (hc : ∀ x : Cube n, ((f x : ℤ) : ℝ) = ∑ T : Finset (Fin n), c T * walsh T x) :
    c = walshCoeff f := by
  funext T
  rw [walshCoeff_eq_fourier]
  exact (fourier_of_eq_sum (φ := toReal f) (fun x => hc x) T).symm

/-- The maximum defining `R_d` is attained. -/
theorem maxRelevant_isGreatest (d : ℕ) : IsGreatest (relevantCounts d) (maxRelevant d) :=
  ⟨maxRelevant_mem d, fun _ hN => le_maxRelevant hN⟩

/-- **Theorem 1.** For every `d ≥ 2`, `R_d = 2 R_{d-1} + 2`. Thus `R_d = 3 · 2^{d-1} - 2` for
`d ≥ 1`. -/
theorem theorem_1 :
    (∀ d : ℕ, 2 ≤ d → maxRelevant d = 2 * maxRelevant (d - 1) + 2) ∧
    (∀ d : ℕ, 1 ≤ d → maxRelevant d = 3 * 2 ^ (d - 1) - 2) := by
  refine ⟨fun d hd => ?_, fun d hd => ?_⟩
  · have h1 := R_add_two d (by omega)
    have h2 := R_add_two (d - 1) (by omega)
    have hpow : 2 ^ (d - 1) = 2 * 2 ^ (d - 1 - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [← R_eq_maxRelevant, ← R_eq_maxRelevant]
    omega
  · have h1 := R_add_two d hd
    rw [← R_eq_maxRelevant]
    omega

end MaximalRelevantVariables
