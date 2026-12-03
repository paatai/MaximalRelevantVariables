module

public import MaximalRelevantVariables.Cube
public import MaximalRelevantVariables.UpperBound

/-!
# Theorem 1

The lower bound `R_{d+1} ≥ 2 R_d + 2` is the construction of `Doubling`. The upper bound says
that the formula `R_d + 2 = 3 · 2^{d-1}` cannot fail for the first time at any degree.
-/

@[expose] public section

namespace MaximalRelevantVariables

lemma R_one : R 1 = 1 := by
  apply le_antisymm
  · exact R_le_of_forall fun n f hf => by simpa using card_relSet_le f hf
  · exact one_le_R le_rfl

/-- `R_d + 2 = 3 · 2^{d-1}` for `d ≥ 1`. -/
theorem R_add_two : ∀ d : ℕ, 1 ≤ d → R d + 2 = 3 * 2 ^ (d - 1) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [R_one]
    have hk' : R k + 2 = 3 * 2 ^ (k - 1) := ih k (by omega) hk
    have hlow := R_succ_ge hk
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    by_contra hne
    apply not_setting k
    refine ⟨hk, fun j hj1 hjk => ih j (by omega) hj1, ?_⟩
    simp only [Nat.add_sub_cancel] at hne ⊢
    omega

end MaximalRelevantVariables
