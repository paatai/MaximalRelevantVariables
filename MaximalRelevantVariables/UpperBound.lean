module

public import MaximalRelevantVariables.NumericCore
public import MaximalRelevantVariables.Section6

/-!
# The upper bound

Sections 4–7 of the paper show that the formula `R_d + 2 = 3 · 2^{d-1}` cannot fail for the first
time at any degree. All the geometric content of Sections 4–6 is packaged by `section_data`
(see `MaximalRelevantVariables.Section6`) into the two arithmetic inputs of `NumericCore`: the case
`c = 0` and the case `c > 0`.
-/

@[expose] public section

namespace MaximalRelevantVariables

open Finset

/-- **The upper bound.** The formula `R_d + 2 = 3 · 2^{d-1}` cannot fail for the first time at
degree `k + 1`. -/
theorem not_setting (k : ℕ) : ¬ Setting k := by
  intro hS
  have hk : 1 ≤ k := hS.one_le
  have hRk : (R k : ℝ) + 2 = 3 * 2 ^ (k - 1) := by
    exact_mod_cast hS.formula k hk le_rfl
  have hN : (3 : ℝ) * 2 ^ k - 1 ≤ R (k + 1) := by
    have h : (3 : ℝ) * 2 ^ k ≤ (R (k + 1) : ℝ) + 1 := by exact_mod_cast hS.bad
    linarith
  rcases section_data k hS with
    ⟨h, r, hr, hh, hinf, hc0⟩ |
    ⟨s, c, h, g, r, α, _, _, C, D, dd, t, inf, hcs, hs, hc, hr, hr2, hh, hinf, h13, hgh,
      hDC, hC, hsum, hinfy, hdd, hdt, hDt, hCt, hrem, hD, hD'⟩
  · exact numeric_c_zero k h (R (k + 1)) (R k) r hk hRk hN hr hh hinf hc0
  · exact numeric_core k s c h g (R (k + 1)) (R k) r hcs hs hc hRk hN hr hr2 hh hinf h13 hgh
      C D hDC dd t inf hC hsum hinfy hdd hdt hDt hCt hrem hD hD'

end MaximalRelevantVariables
