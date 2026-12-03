module

public import MaximalRelevantVariables.Sections

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# Ternary derivatives and the least-influential coordinate

For a Boolean function `f` of degree at most `d = k + 1` and a coordinate `i`, the derivative
`A = ∂ᵢf` takes values in `{-1, 0, 1}` and has degree at most `k`. This file proves the integer
structure of such functions (Part I, page 4): `2ᵏ Â(S) ∈ ℤ` and `∑_S (2ᵏ Â(S))²` is even, so the
normalized weight `λ = 2ᵏ Pr(A ≠ 0)` lies in `2^{1-k} ℤ`; also `λ ≥ 1`, the least-influence
estimate `N λ ≤ d 2ᵏ`, and the count `h ≤ 2kλ` of controls (Part III, pages 14–15).
-/

open Finset

namespace MaximalRelevantVariables

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `φ` takes integer values. -/
def IsIntValued (φ : (ι → ℤˣ) → ℝ) : Prop := ∀ x, ∃ z : ℤ, φ x = z

/-- `φ` takes values in `{-1, 0, 1}`. -/
def IsTernary (φ : (ι → ℤˣ) → ℝ) : Prop := ∀ x, φ x = 0 ∨ φ x = 1 ∨ φ x = -1

lemma IsTernary.isIntValued {φ : (ι → ℤˣ) → ℝ} (h : IsTernary φ) : IsIntValued φ := by
  intro x
  rcases h x with h | h | h
  · exact ⟨0, by simp [h]⟩
  · exact ⟨1, by simp [h]⟩
  · exact ⟨-1, by simp [h]⟩

lemma IsTernary.sq {φ : (ι → ℤˣ) → ℝ} (h : IsTernary φ) (x : ι → ℤˣ) :
    φ x ^ 2 = if φ x = 0 then 0 else 1 := by
  rcases h x with h | h | h <;> rw [h] <;> norm_num

lemma isTernary_deriv_toReal (f : (ι → ℤˣ) → ℤˣ) (i : ι) : IsTernary (deriv i (toReal f)) :=
  deriv_toReal_cases f i

/-- Parseval for a ternary function: `2ⁿ ∑ φ̂² = #supp φ`. -/
lemma sum_sq_fourier_ternary {φ : (ι → ℤˣ) → ℝ} (h : IsTernary φ) :
    (2 : ℝ) ^ Fintype.card ι * ∑ S, fourier φ S ^ 2 = (univ.filter fun x => φ x ≠ 0).card := by
  rw [← sum_sq_eq]
  simp_rw [h.sq]
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp_all

lemma IsIntValued.two_mul_deriv {φ : (ι → ℤˣ) → ℝ} (h : IsIntValued φ) (i : ι) :
    IsIntValued (fun x => 2 * deriv i φ x) := by
  intro x
  obtain ⟨a, ha⟩ := h (Function.update x i 1)
  obtain ⟨b, hb⟩ := h (Function.update x i (-1))
  refine ⟨a - b, ?_⟩
  show (2 : ℝ) * ((φ (Function.update x i 1) - φ (Function.update x i (-1))) / 2) = _
  rw [ha, hb]
  push_cast
  ring

/-- The value at the all-ones point is the sum of the Fourier coefficients. -/
lemma sum_fourier_eq_one (φ : (ι → ℤˣ) → ℝ) : ∑ S, fourier φ S = φ (fun _ => 1) := by
  rw [fourier_expansion φ (fun _ => 1)]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp [chi]

/-- **Integrality.** An integer-valued function of degree at most `k` has `2ᵏ φ̂(S) ∈ ℤ`. -/
theorem fourier_int {φ : (ι → ℤˣ) → ℝ} {k : ℕ} (hφ : IsIntValued φ) (hk : DegLE φ k)
    (S : Finset ι) : ∃ z : ℤ, (2 : ℝ) ^ k * fourier φ S = z := by
  induction k generalizing φ S with
  | zero =>
    by_cases hS : S = ∅
    · subst hS
      obtain ⟨z, hz⟩ := hφ (fun _ => 1)
      refine ⟨z, ?_⟩
      rw [← hz, ← sum_fourier_eq_one φ, Finset.sum_eq_single ∅]
      · simp
      · intro T _ hT
        exact hk T (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT))
      · simp
    · exact ⟨0, by rw [hk S (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS))]; simp⟩
  | succ k ih =>
    have hS' : ∀ T : Finset ι, T ≠ ∅ → ∃ z : ℤ, (2 : ℝ) ^ (k + 1) * fourier φ T = z := by
      intro T hT
      obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hT
      have hψ : DegLE (fun x => 2 * deriv j φ x) k := by
        have := (hk.deriv j).const_mul 2
        simpa using this
      obtain ⟨z, hz⟩ := ih (hφ.two_mul_deriv j) hψ (T.erase j)
      refine ⟨z, ?_⟩
      rw [← hz, fourier_const_mul, fourier_deriv, ite_eq_right (Finset.notMem_erase j T),
        Finset.insert_erase hj, pow_succ]
      ring
    by_cases hS : S = ∅
    · subst hS
      obtain ⟨z₀, hz₀⟩ := hφ (fun _ => 1)
      have hrest :
          ∃ w : ℤ, ∑ T ∈ univ.erase (∅ : Finset ι), (2 : ℝ) ^ (k + 1) * fourier φ T = w := by
        choose! g hg using hS'
        refine ⟨∑ T ∈ univ.erase (∅ : Finset ι), g T, ?_⟩
        push_cast
        refine Finset.sum_congr rfl fun T hT => hg T (Finset.ne_of_mem_erase hT)
      obtain ⟨w, hw⟩ := hrest
      refine ⟨2 ^ (k + 1) * z₀ - w, ?_⟩
      have hsum := sum_fourier_eq_one φ
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)] at hsum
      have : (2 : ℝ) ^ (k + 1) * fourier φ ∅ =
          (2 : ℝ) ^ (k + 1) * φ (fun _ => 1) -
            ∑ T ∈ univ.erase (∅ : Finset ι), (2 : ℝ) ^ (k + 1) * fourier φ T := by
        rw [← Finset.mul_sum, ← hsum]
        ring
      rw [this, hw, hz₀]
      push_cast
      ring
    · exact hS' S hS

/-- **Parity.** For `k ≥ 1` the integers `2ᵏ φ̂(S)` have an even sum of squares. -/
theorem sum_sq_fourier_int_even {φ : (ι → ℤˣ) → ℝ} {k : ℕ} (hφ : IsIntValued φ)
    (hk : DegLE φ k) (hk1 : 1 ≤ k) :
    ∃ z : ℤ, ∑ S, ((2 : ℝ) ^ k * fourier φ S) ^ 2 = 2 * z := by
  choose a ha using fourier_int hφ hk
  obtain ⟨c, hc⟩ := hφ (fun _ => 1)
  have hsum : ∑ S, (a S : ℝ) = 2 ^ k * c := by
    simp_rw [← ha]
    rw [← Finset.mul_sum, sum_fourier_eq_one, hc]
  have hsumZ : ∑ S, a S = 2 ^ k * c := by exact_mod_cast hsum
  have heven : Even (∑ S, a S) := by
    rw [hsumZ]
    exact (Int.even_pow.mpr ⟨even_two, by omega⟩).mul_right c
  have hsq : Even (∑ S, a S ^ 2) := by
    have : ∑ S, a S ^ 2 = ∑ S, a S + ∑ S, (a S ^ 2 - a S) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun S _ => by ring
    rw [this]
    refine heven.add (Finset.even_sum _ fun S _ => ?_)
    have : a S ^ 2 - a S = a S * (a S - 1) := by ring
    rw [this]
    exact Int.even_mul_pred_self (a S)
  obtain ⟨z, hz⟩ := hsq
  refine ⟨z, ?_⟩
  simp_rw [ha]
  have : ∑ S, (a S : ℝ) ^ 2 = ((∑ S, a S ^ 2 : ℤ) : ℝ) := by push_cast; rfl
  rw [this, hz]
  push_cast
  ring

/-- **The weight grid.** A ternary function of degree at most `k ≥ 1` on `n` signs has
`#supp · 2^{2k-1} ∈ 2ⁿ ℤ`, i.e. `λ = 2ᵏ Pr(φ ≠ 0) ∈ 2^{1-k} ℤ`. -/
theorem weight_grid {φ : (ι → ℤˣ) → ℝ} {k : ℕ} (hφ : IsTernary φ) (hk : DegLE φ k)
    (hk1 : 1 ≤ k) :
    ∃ z : ℕ, (univ.filter fun x => φ x ≠ 0).card * 2 ^ (2 * k - 1) = z * 2 ^ Fintype.card ι := by
  obtain ⟨z, hz⟩ := sum_sq_fourier_int_even hφ.isIntValued hk hk1
  have hP := sum_sq_fourier_ternary hφ
  have hz0 : 0 ≤ z := by
    have : (0 : ℝ) ≤ 2 * z := hz ▸ Finset.sum_nonneg fun S _ => sq_nonneg _
    exact_mod_cast (by linarith : (0 : ℝ) ≤ z)
  refine ⟨z.toNat, ?_⟩
  have h2k : (2 : ℝ) ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have key : ((univ.filter fun x => φ x ≠ 0).card : ℝ) * 2 ^ (2 * k) =
      2 * z * 2 ^ Fintype.card ι := by
    rw [← hP, ← hz]
    simp_rw [mul_pow, ← Finset.mul_sum]
    rw [← pow_mul]
    ring_nf
  rw [h2k] at key
  have : ((univ.filter fun x => φ x ≠ 0).card : ℝ) * 2 ^ (2 * k - 1) =
      (z.toNat : ℝ) * 2 ^ Fintype.card ι := by
    rw [show ((z.toNat : ℕ) : ℝ) = (z : ℝ) by exact_mod_cast Int.toNat_of_nonneg hz0]
    linarith
  exact_mod_cast this

/-- The minimum-support bound for a ternary function: `λ ≥ 1`. -/
lemma two_pow_le_card_supp {φ : (ι → ℤˣ) → ℝ} {k : ℕ} (hk : DegLE φ k) {x₀ : ι → ℤˣ}
    (hx₀ : φ x₀ ≠ 0) :
    2 ^ Fintype.card ι ≤ 2 ^ k * (univ.filter fun x => φ x ≠ 0).card :=
  card_support_ge hk hx₀

/-- The active points of the coordinate `i`. -/
noncomputable def act (f : (ι → ℤˣ) → ℤˣ) (i : ι) : Finset (ι → ℤˣ) :=
  univ.filter fun x => deriv i (toReal f) x ≠ 0

/-- The influence of `i` counts active points: `2ⁿ ∑_{T ∋ i} f̂(T)² = #act`. -/
lemma influence_eq_card_act (f : (ι → ℤˣ) → ℤˣ) (i : ι) :
    (2 : ℝ) ^ Fintype.card ι * ∑ T : Finset ι, (if i ∈ T then fourier (toReal f) T ^ 2 else 0) =
      (act f i).card := by
  rw [← sum_sq_deriv, sum_sq_deriv_toReal_eq_card]
  rfl

/-- **Least influence.** Some relevant coordinate has `N · #act ≤ d 2ⁿ`, i.e. `N p ≤ d`. -/
theorem exists_least_influence (f : (ι → ℤˣ) → ℤˣ) {d : ℕ} (hf : DegLE (toReal f) d)
    (hne : (relSet f).Nonempty) :
    ∃ i ∈ relSet f, (∀ j ∈ relSet f, (act f i).card ≤ (act f j).card) ∧
      (relSet f).card * (act f i).card ≤ d * 2 ^ Fintype.card ι := by
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (relSet f) (fun j => (act f j).card) hne
  refine ⟨i, hi, hmin, ?_⟩
  have htot := total_influence_le f hf
  have hsub : ∑ j ∈ relSet f, ∑ T : Finset ι,
      (if j ∈ T then fourier (toReal f) T ^ 2 else 0) ≤
      ∑ j, ∑ T : Finset ι, (if j ∈ T then fourier (toReal f) T ^ 2 else 0) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro j _ _
    exact Finset.sum_nonneg fun T _ => by split_ifs <;> positivity
  have hpos := two_pow_card_pos (ι := ι)
  have hsum : ∑ j ∈ relSet f, ((act f j).card : ℝ) ≤ d * 2 ^ Fintype.card ι := by
    simp_rw [← influence_eq_card_act, ← Finset.mul_sum]
    nlinarith
  have hlow : ((relSet f).card : ℝ) * (act f i).card ≤ ∑ j ∈ relSet f, ((act f j).card : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun j hj => by exact_mod_cast hmin j hj
  exact_mod_cast hlow.trans hsum

lemma fourier_deriv_erase (i : ι) (φ : (ι → ℤˣ) → ℝ) {S : Finset ι} (hi : i ∈ S) :
    fourier (deriv i φ) (S.erase i) = fourier φ S := by
  rw [fourier_deriv, ite_eq_right (Finset.notMem_erase i S), Finset.insert_erase hi]

/-- A neighbor of `i` occurs in a Fourier mask of `∂ᵢf`. -/
lemma exists_mask_deriv_of_mem_nbr {f : (ι → ℤˣ) → ℤˣ} {i j : ι} (hj : j ∈ nbr f i) :
    ∃ T, j ∈ T ∧ fourier (deriv i (toReal f)) T ≠ 0 := by
  obtain ⟨hji, S, hiS, hjS, hS⟩ := mem_nbr.mp hj
  exact ⟨S.erase i, Finset.mem_erase.mpr ⟨hji, hjS⟩, by rw [fourier_deriv_erase i _ hiS]; exact hS⟩

lemma abs_deriv_ternary_ge {φ : (ι → ℤˣ) → ℝ} (hφ : IsTernary φ) (j : ι) (x : ι → ℤˣ)
    (hx : deriv j φ x ≠ 0) : 1 / 4 ≤ deriv j φ x ^ 2 := by
  have e : deriv j φ x = (φ (Function.update x j 1) - φ (Function.update x j (-1))) / 2 := rfl
  rw [e] at hx ⊢
  rcases hφ (Function.update x j 1) with h1 | h1 | h1 <;>
    rcases hφ (Function.update x j (-1)) with h2 | h2 | h2 <;>
    rw [h1, h2] at hx ⊢ <;> revert hx <;> norm_num

/-- **Counting controls.** A ternary function of degree at most `k` with `h` relevant inputs
satisfies `h · 2ⁿ ≤ 2^{k+1} k · #supp`, i.e. `h ≤ 2kλ`. -/
theorem card_rel_ternary_le {φ : (ι → ℤˣ) → ℝ} {k : ℕ} (hφ : IsTernary φ) (hk : DegLE φ k)
    (J : Finset ι) (hJ : ∀ j ∈ J, ∃ T, j ∈ T ∧ fourier φ T ≠ 0) :
    (J.card : ℝ) * 2 ^ Fintype.card ι ≤
      2 ^ (k + 1) * k * (univ.filter fun x => φ x ≠ 0).card := by
  have hpos := two_pow_card_pos (ι := ι)
  -- each relevant input has derivative energy at least `2ⁿ⁻ᵏ⁻¹`
  have hone : ∀ j ∈ J, (2 : ℝ) ^ Fintype.card ι ≤
      2 ^ (k + 1) * ∑ x, deriv j φ x ^ 2 := by
    intro j hj
    obtain ⟨T, hjT, hT⟩ := hJ j hj
    obtain ⟨x₀, hx₀⟩ := (exists_deriv_ne_zero_iff j φ).mpr ⟨T, hjT, hT⟩
    have hsupp := card_support_ge (hk.deriv j) hx₀
    have hsupp' : ((2 : ℝ) ^ Fintype.card ι) ≤
        2 ^ (k - 1) * ((univ.filter fun x => deriv j φ x ≠ 0).card : ℝ) := by
      exact_mod_cast hsupp
    have hen : ((univ.filter fun x => deriv j φ x ≠ 0).card : ℝ) / 4 ≤ ∑ x, deriv j φ x ^ 2 := by
      rw [Finset.card_filter]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs with hx
      · linarith [abs_deriv_ternary_ge hφ j x hx]
      · rw [zero_div]
        exact sq_nonneg _
    have hk2 : (2 : ℝ) ^ (k + 1) = 4 * 2 ^ (k - 1) ∨ k = 0 := by
      rcases Nat.eq_zero_or_pos k with h | h
      · right; exact h
      · left
        rw [show k + 1 = (k - 1) + 2 by omega, pow_add]
        ring
    rcases hk2 with hk2 | hk0
    · rw [hk2]
      nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) (k - 1)]
    · subst hk0
      exfalso
      exact hT (hk T (Finset.card_pos.mpr ⟨j, hjT⟩))
  have hsum : (J.card : ℝ) * 2 ^ Fintype.card ι ≤
      2 ^ (k + 1) * ∑ j ∈ J, ∑ x, deriv j φ x ^ 2 := by
    rw [Finset.mul_sum]
    calc (J.card : ℝ) * 2 ^ Fintype.card ι = ∑ j ∈ J, (2 : ℝ) ^ Fintype.card ι := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hone
  have htot : ∑ j ∈ J, ∑ x, deriv j φ x ^ 2 ≤ k * (univ.filter fun x => φ x ≠ 0).card := by
    calc ∑ j ∈ J, ∑ x, deriv j φ x ^ 2
        ≤ ∑ j, ∑ x, deriv j φ x ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun j _ _ => Finset.sum_nonneg fun x _ => sq_nonneg _)
      _ = (2 : ℝ) ^ Fintype.card ι * ∑ T : Finset ι, (T.card : ℝ) * fourier φ T ^ 2 := by
          simp_rw [sum_sq_deriv]
          rw [← Finset.mul_sum, sum_card_mul]
      _ ≤ (2 : ℝ) ^ Fintype.card ι * ∑ T : Finset ι, (k : ℝ) * fourier φ T ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun T _ => ?_) hpos.le
          by_cases hT : fourier φ T = 0
          · simp [hT]
          · have : T.card ≤ k := by
              by_contra h
              exact hT (hk T (not_le.mp h))
            have : (T.card : ℝ) ≤ k := by exact_mod_cast this
            nlinarith [sq_nonneg (fourier φ T)]
      _ = k * (univ.filter fun x => φ x ≠ 0).card := by
          rw [← Finset.mul_sum, ← sum_sq_fourier_ternary hφ]
          ring
  have hp : (0 : ℝ) ≤ 2 ^ (k + 1) := by positivity
  nlinarith

/-- The controls of `i` satisfy `h ≤ 2kλ`: `h · 2ⁿ ≤ 2^{k+1} k · #act`. -/
theorem card_nbr_le (f : (ι → ℤˣ) → ℤˣ) {k : ℕ} (hf : DegLE (toReal f) (k + 1)) (i : ι) :
    ((nbr f i).card : ℝ) * 2 ^ Fintype.card ι ≤ 2 ^ (k + 1) * k * (act f i).card := by
  have := card_rel_ternary_le (isTernary_deriv_toReal f i) (by simpa using hf.deriv i) (nbr f i)
    (fun j hj => exists_mask_deriv_of_mem_nbr hj)
  exact this

end MaximalRelevantVariables
