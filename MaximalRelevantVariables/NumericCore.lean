module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.IntervalCases

/-!
# The arithmetic of Sections 6 and 7

The inequalities collected in Sections 4–6 are incompatible. Here `k = d - 1`, `c` is the number
of independent equations, `s = k - c`, `m = 2^c`, `r = 2^k Inf_i(f)`, `h = R(P)`, `N = R_d`,
`Rk = R_k`, and `g` is the least size of a set of indices meeting every term of degree `d`.
For the columns `y ∈ C = [N] \ Z` we use `dd y = d_y`, `t y = t_y` and `inf y = Inf_y(f)`, and
`D ⊆ C` is the union of the sets `R(D_{i_j} f) \ Z`.
-/

@[expose] public section

namespace MaximalRelevantVariables

open Finset

namespace NumericCore

lemma two_thirds_lt_log_two : (2 : ℝ) / 3 < Real.log 2 := by
  have := Real.log_two_gt_d9
  norm_num at this ⊢
  linarith

lemma one_add_le_two_rpow {t : ℝ} (ht : 0 ≤ t) : 1 + 2 * t / 3 ≤ (2 : ℝ) ^ t := by
  rw [Real.rpow_def_of_pos two_pos]
  nlinarith [Real.add_one_le_exp (Real.log 2 * t), two_thirds_lt_log_two,
    mul_le_mul_of_nonneg_right two_thirds_lt_log_two.le ht]

lemma two_rpow_tangent (A x : ℝ) :
    (2 : ℝ) ^ A * (1 + (x - A) * Real.log 2) ≤ (2 : ℝ) ^ x := by
  have h1 : (2 : ℝ) ^ x = 2 ^ A * 2 ^ (x - A) := by
    rw [← Real.rpow_add two_pos]; congr 1; ring
  rw [h1]
  gcongr
  rw [Real.rpow_def_of_pos two_pos]
  linarith [Real.add_one_le_exp (Real.log 2 * (x - A))]

lemma card_mul_two_rpow_le {ι : Type*} (J : Finset ι) (x : ι → ℝ) {A : ℝ}
    (hA : J.card * A ≤ ∑ y ∈ J, x y) : J.card * (2 : ℝ) ^ A ≤ ∑ y ∈ J, (2 : ℝ) ^ x y := by
  have h := Finset.sum_le_sum fun y (_ : y ∈ J) => two_rpow_tangent A (x y)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib] at h
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpos : 0 < (2 : ℝ) ^ A := Real.rpow_pos_of_pos two_pos A
  nlinarith [mul_nonneg hpos.le (mul_nonneg (sub_nonneg.mpr hA) hlog.le)]

lemma two_rpow_ge_shift {t₀ t : ℝ} (h : t₀ ≤ t) :
    (2 : ℝ) ^ t₀ * (1 + 2 * (t - t₀) / 3) ≤ 2 ^ t := by
  have h1 : (2 : ℝ) ^ t = 2 ^ t₀ * 2 ^ (t - t₀) := by
    rw [← Real.rpow_add two_pos]; congr 1; ring
  rw [h1]
  gcongr
  exact one_add_le_two_rpow (by linarith)

lemma lt_two_rpow (x : ℝ) : x < (2 : ℝ) ^ x := by
  rcases le_or_gt x 0 with hx | hx
  · linarith [Real.rpow_pos_of_pos two_pos x]
  · have h1 : (2 : ℝ) ^ x = 2 ^ (x / 2) * 2 ^ (x / 2) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    have h2 := one_add_le_two_rpow (t := x / 2) (by linarith)
    rw [h1]
    nlinarith [sq_nonneg (x / 3 - 1 / 2), mul_le_mul h2 h2 (by positivity) (by positivity)]

lemma two_mul_le_two_rpow {r : ℝ} (hr : 2 ≤ r) : 2 * r ≤ (2 : ℝ) ^ r := by
  have h := two_rpow_ge_shift hr
  rw [Real.rpow_two] at h
  nlinarith

lemma le_two_rpow_of_pow {c x : ℝ} {n : ℕ} (hn : n ≠ 0) (hc : 0 ≤ c)
    (h : c ^ n ≤ 2 ^ (x * n)) : c ≤ 2 ^ x := by
  rw [Real.rpow_mul_natCast (by norm_num)] at h
  exact (pow_le_pow_iff_left₀ hc (by positivity) hn).mp h

lemma mul_two_rpow_mono {x y r : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hr : 0 ≤ r) :
    x * (2 : ℝ) ^ (r * x) ≤ y * (2 : ℝ) ^ (r * y) := by
  apply mul_le_mul hxy _ (by positivity) (by linarith)
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hxy hr)

lemma lt_of_lt_two_pow {x : ℝ} {G n : ℕ} (h : x < 2 ^ G) (hx : (2 : ℝ) ^ n ≤ x) : n < G := by
  by_contra! hGn
  have : (2 : ℝ) ^ G ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hGn
  linarith

lemma final_contra {k G j : ℕ} {x : ℝ} (h13 : ((k : ℝ) + 3) ^ 2 < 2 ^ G)
    (h1 : (2 : ℝ) ^ x < 2 ^ j * (k + 1)) (h2 : (G : ℝ) + 2 * j < 2 * x) : False := by
  have e1 : ((2 : ℝ) ^ x) ^ 2 = 2 ^ (2 * x) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
  have h3 : (2 : ℝ) ^ (((G + 2 * j : ℕ) : ℝ)) < 2 ^ (2 * x) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by push_cast; linarith)
  rw [Real.rpow_natCast, pow_add, pow_mul'] at h3
  have h4 : ((2 : ℝ) ^ x) ^ 2 < (2 ^ j * (k + 1)) ^ 2 := by gcongr
  have hj : (0 : ℝ) < (2 ^ j) ^ 2 := by positivity
  have hk : ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 3) ^ 2 := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have h5 : (2 : ℝ) ^ G * (2 ^ j) ^ 2 < (2 ^ j) ^ 2 * ((k : ℝ) + 1) ^ 2 := by
    calc (2 : ℝ) ^ G * (2 ^ j) ^ 2 < 2 ^ (2 * x) := h3
      _ = ((2 : ℝ) ^ x) ^ 2 := e1.symm
      _ < (2 ^ j * (k + 1)) ^ 2 := h4
      _ = (2 ^ j) ^ 2 * ((k : ℝ) + 1) ^ 2 := by ring
  linarith [h5, mul_lt_mul_of_pos_right h13 hj, mul_le_mul_of_nonneg_right hk hj.le]

lemma sum_ge_of_inv {ι : Type*} (J : Finset ι) (d : ι → ℝ) (hd : ∀ y ∈ J, 0 < d y) (μ : ℝ) :
    2 * μ * J.card - μ ^ 2 * ∑ y ∈ J, 1 / d y ≤ ∑ y ∈ J, d y := by
  have key : ∀ y ∈ J, 2 * μ - μ ^ 2 * (1 / d y) ≤ d y := by
    intro y hy
    have hdy := hd y hy
    have e : 2 * μ - μ ^ 2 * (1 / d y) = d y - (d y - μ) ^ 2 / d y := by
      field_simp; ring
    rw [e]
    linarith [div_nonneg (sq_nonneg (d y - μ)) hdy.le]
  calc 2 * μ * J.card - μ ^ 2 * ∑ y ∈ J, 1 / d y
      = ∑ y ∈ J, (2 * μ - μ ^ 2 * (1 / d y)) := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ y ∈ J, d y := Finset.sum_le_sum key

lemma inv_sum_ge {ι : Type*} (J : Finset ι) (d : ι → ℝ) (hd : ∀ y ∈ J, 0 < d y) (ν : ℝ) :
    2 * ν * J.card - ν ^ 2 * ∑ y ∈ J, d y ≤ ∑ y ∈ J, 1 / d y := by
  have key : ∀ y ∈ J, 2 * ν - ν ^ 2 * d y ≤ 1 / d y := by
    intro y hy
    have hdy := hd y hy
    have e : 2 * ν - ν ^ 2 * d y = 1 / d y - (1 - ν * d y) ^ 2 / d y := by
      field_simp; ring
    rw [e]
    linarith [div_nonneg (sq_nonneg (1 - ν * d y)) hdy.le]
  calc 2 * ν * J.card - ν ^ 2 * ∑ y ∈ J, d y
      = ∑ y ∈ J, (2 * ν - ν ^ 2 * d y) := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ y ∈ J, 1 / d y := Finset.sum_le_sum key

lemma column_bound {α : Type*} (k c : ℕ) {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ)
    (J : Finset α) (dd t : α → ℕ) (inf : α → ℝ)
    (hinfy : ∀ y ∈ J, r ≤ 2 ^ k * inf y) (hdd : ∀ y ∈ J, 1 ≤ dd y)
    (hdt : ∀ y ∈ J, (2 : ℝ) ^ dd y * 2 ^ c ≤ 2 ^ (k + 1) * t y)
    (hJ : ∑ y ∈ J, inf y / dd y ≤ σ) :
    J.card * (2 : ℝ) ^ (r * J.card / (2 ^ k * σ)) * 2 ^ c ≤
      2 ^ (k + 1) * ∑ y ∈ J, (t y : ℝ) := by
  have hK : (0 : ℝ) < 2 ^ k := by positivity
  have hdpos : ∀ y ∈ J, (0 : ℝ) < dd y := fun y hy => Nat.cast_pos.mpr (hdd y hy)
  have h1 : r / 2 ^ k * ∑ y ∈ J, 1 / (dd y : ℝ) ≤ σ := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun y hy => ?_) hJ
    rw [mul_one_div]
    apply div_le_div_of_nonneg_right _ (hdpos y hy).le
    rw [div_le_iff₀ hK]
    linarith [hinfy y hy]
  have h2 := sum_ge_of_inv J (fun y => (dd y : ℝ)) hdpos (r * J.card / (2 ^ k * σ))
  have h3 : (r * J.card / (2 ^ k * σ)) ^ 2 * ∑ y ∈ J, 1 / (dd y : ℝ) ≤
      J.card * (r * J.card / (2 ^ k * σ)) := by
    have e : (r * J.card / (2 ^ k * σ)) ^ 2 * ∑ y ∈ J, 1 / (dd y : ℝ) =
        (J.card * (r * J.card / (2 ^ k * σ)) / σ) * (r / 2 ^ k * ∑ y ∈ J, 1 / (dd y : ℝ)) := by
      field_simp
    rw [e]
    have hnn : 0 ≤ J.card * (r * J.card / (2 ^ k * σ)) / σ := by positivity
    calc (J.card * (r * J.card / (2 ^ k * σ)) / σ) * (r / 2 ^ k * ∑ y ∈ J, 1 / (dd y : ℝ))
        ≤ (J.card * (r * J.card / (2 ^ k * σ)) / σ) * σ := mul_le_mul_of_nonneg_left h1 hnn
      _ = J.card * (r * J.card / (2 ^ k * σ)) := by field_simp
  have h4 : J.card * (r * J.card / (2 ^ k * σ)) ≤ ∑ y ∈ J, (dd y : ℝ) := by
    linarith
  have h5 := card_mul_two_rpow_le J (fun y => (dd y : ℝ)) h4
  simp only [Real.rpow_natCast] at h5
  have h6 : (∑ y ∈ J, (2 : ℝ) ^ dd y) * 2 ^ c ≤ 2 ^ (k + 1) * ∑ y ∈ J, (t y : ℝ) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum hdt
  calc J.card * (2 : ℝ) ^ (r * J.card / (2 ^ k * σ)) * 2 ^ c
      ≤ (∑ y ∈ J, (2 : ℝ) ^ dd y) * 2 ^ c := by gcongr
    _ ≤ _ := h6

lemma aux_pow_one (k : ℕ) (hk : 4 ≤ k) : 20 * k + 9 ≤ 9 * 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

lemma aux_pow_two (k : ℕ) (hk : 4 ≤ k) : 10 * k ^ 2 ≤ 9 * 2 ^ k + k + 12 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have := aux_pow_one n hn
    rw [pow_succ 2 n]; nlinarith

lemma le_two_pow_of_le {m : ℝ} {c n : ℕ} (hm : m = 2 ^ c) (hc : n ≤ c) : (2 : ℝ) ^ n ≤ m :=
  hm ▸ pow_le_pow_right₀ (by norm_num) hc

lemma case_two (k c G : ℕ) (r h m : ℝ) (hck : c + 2 = k) (hk : 4 ≤ k)
    (hm : m = 2 ^ c) (hh : h ≤ 4 * r)
    (hG : ((k : ℝ) + 3) ^ 2 < 2 ^ G)
    (h19 : 5 / 4 * (2 : ℝ) ^ (5 / 2 * r) ≤ 5 * h - 7 + 8 * c - 11 * r)
    (h20 : 21 - 3 * m + 5 * (m - 1) * G ≤ r * (8 * m + 4)) : False := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hG6 : (6 : ℝ) ≤ G := by
    exact_mod_cast lt_of_lt_two_pow hG (by norm_num; nlinarith)
  have hm4 : 4 ≤ m := by
    have := le_two_pow_of_le hm (show 2 ≤ c by omega); norm_num at this; linarith
  have hr1 : 12 / 5 < r := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m - 1) (by linarith : (0 : ℝ) ≤ G - 6)]
  have hE := two_rpow_ge_shift (t₀ := 5) (t := 5 / 2 * r) (by linarith)
  norm_num at hE
  have hck' : (c : ℝ) + 2 = k := by exact_mod_cast hck
  have hE8 : (2 : ℝ) ^ (5 / 2 * r) < 2 ^ 3 * (k + 1) := by
    norm_num; nlinarith
  have hGr : (G : ℝ) + 2 * (3 : ℕ) < 2 * (5 / 2 * r) := by
    by_contra! hcon
    push_cast at hcon
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m - 1) (by linarith : (0 : ℝ) ≤ G + 6 - 5 * r),
      mul_pos (by linarith : (0 : ℝ) < r - 12 / 5) (by linarith : (0 : ℝ) < 17 * m - 29)]
  exact final_contra hG hE8 hGr

lemma case_three (k c G : ℕ) (r h m : ℝ) (hck : c + 3 = k) (hk : 4 ≤ k)
    (hm : m = 2 ^ c) (hh : h ≤ 6 * r)
    (hinf : ((3 : ℝ) * 2 ^ k - 1) * r ≤ (k + 1) * 2 ^ k)
    (hG : ((k : ℝ) + 3) ^ 2 < 2 ^ G)
    (h19 : 11 / 8 * (2 : ℝ) ^ (11 / 4 * r) ≤ 5 * h - 7 + 8 * c - 11 * r)
    (h20 : 9 * m + 21 + 5 * (m - 1) * G ≤ r * (18 * m + 2)) : False := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hG6 : (6 : ℝ) ≤ G := by
    exact_mod_cast lt_of_lt_two_pow hG (by norm_num; nlinarith)
  have hm2 : 2 ≤ m := by
    have := le_two_pow_of_le hm (show 1 ≤ c by omega); norm_num at this; linarith
  have hr1 : 9 / 5 < r := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m - 1) (by linarith : (0 : ℝ) ≤ G - 6)]
  have hk5 : 5 ≤ k := by
    by_contra! hk5
    obtain rfl : k = 4 := by omega
    norm_num at hinf
    linarith
  have hk5' : (5 : ℝ) ≤ k := by exact_mod_cast hk5
  have hG7 : (7 : ℝ) ≤ G := by
    exact_mod_cast lt_of_lt_two_pow hG (by norm_num; nlinarith)
  have hm4 : 4 ≤ m := by
    have := le_two_pow_of_le hm (show 2 ≤ c by omega); norm_num at this; linarith
  have hr2 : 24 / 11 < r := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m - 1) (by linarith : (0 : ℝ) ≤ G - 7)]
  have h45 : (45 : ℝ) ≤ 2 ^ ((11 : ℝ) / 2) :=
    le_two_rpow_of_pow (n := 2) two_ne_zero (by norm_num) (by norm_num)
  have hE : 2 ^ ((11 : ℝ) / 2) * (1 + 2 * (11 / 4 * r - 11 / 2) / 3) ≤ (2 : ℝ) ^ (11 / 4 * r) :=
    two_rpow_ge_shift (by linarith)
  have hck' : (c : ℝ) + 3 = k := by exact_mod_cast hck
  have hE9 : (2 : ℝ) ^ (11 / 4 * r) + 9 ≤ 8 * (k + 1) := by
    nlinarith [mul_le_mul_of_nonneg_right h45
      (by linarith : (0 : ℝ) ≤ 1 + 2 * (11 / 4 * r - 11 / 2) / 3)]
  have hE64 : (2 : ℝ) ^ (6 : ℝ) < 2 ^ (11 / 4 * r) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  norm_num at hE64
  have hk9 : 9 ≤ k := by
    by_contra! hk9
    have : (k : ℝ) ≤ 8 := by exact_mod_cast (by omega : k ≤ 8)
    linarith
  have hm64 : 64 ≤ m := by
    have := le_two_pow_of_le hm (show 6 ≤ c by omega); norm_num at this; linarith
  have hr3 : 7 / 3 ≤ r := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m - 1) (by linarith : (0 : ℝ) ≤ G - 7)]
  have hGr : (G : ℝ) + 2 * (3 : ℕ) < 2 * (11 / 4 * r) := by
    by_contra! hcon
    push_cast at hcon
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m - 1)
        (by linarith : (0 : ℝ) ≤ G + 6 - 11 / 2 * r),
      mul_nonneg (by linarith : (0 : ℝ) ≤ r - 7 / 3) (by linarith : (0 : ℝ) ≤ 19 / 2 * m - 59 / 2)]
  exact final_contra hG (by norm_num; linarith) hGr

lemma case_four (k c G : ℕ) (r h m : ℝ) (hck : c + 4 = k) (hc : 1 ≤ c)
    (hm : m = 2 ^ c) (hr : 3 / 2 ≤ r) (hr2 : r ≤ 16) (hh : h ≤ 8 * r)
    (hG : ((k : ℝ) + 3) ^ 2 < 2 ^ G)
    (h19 : 23 / 16 * (2 : ℝ) ^ (23 / 8 * r) ≤ 5 * h - 7 + 8 * c - 11 * r)
    (h20 : 33 * m + 21 + 5 * (m - 1) * G ≤ r * (28 * m + 1)) : False := by
  have hk5' : (5 : ℝ) ≤ k := by exact_mod_cast (show 5 ≤ k by omega)
  have hG7 : (7 : ℝ) ≤ G := by
    exact_mod_cast lt_of_lt_two_pow hG (by norm_num; nlinarith)
  have hm2 : 2 ≤ m := by
    have := le_two_pow_of_le hm hc; norm_num at this; linarith
  have hr1 : 48 / 23 < r := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m - 1) (by linarith : (0 : ℝ) ≤ G - 7)]
  have h48 : (48 : ℝ) ≤ 2 ^ ((23 : ℝ) / 4) :=
    le_two_rpow_of_pow (n := 4) (by norm_num) (by norm_num) (by norm_num)
  have hE : 2 ^ ((23 : ℝ) / 4) * (1 + 2 * (23 / 8 * r - 23 / 4) / 3) ≤ (2 : ℝ) ^ (23 / 8 * r) :=
    two_rpow_ge_shift (by linarith)
  have hck' : (c : ℝ) + 4 = k := by exact_mod_cast hck
  have hE9 : (2 : ℝ) ^ (23 / 8 * r) + 9 ≤ 8 * (k + 1) := by
    nlinarith [mul_le_mul_of_nonneg_right h48
      (by linarith : (0 : ℝ) ≤ 1 + 2 * (23 / 8 * r - 23 / 4) / 3)]
  have hE64 : (2 : ℝ) ^ (6 : ℝ) < 2 ^ (23 / 8 * r) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  norm_num at hE64
  have hk9 : 9 ≤ k := by
    by_contra! hk9
    have : (k : ℝ) ≤ 8 := by exact_mod_cast (by omega : k ≤ 8)
    linarith
  have hm32 : 32 ≤ m := by
    have := le_two_pow_of_le hm (show 5 ≤ c by omega); norm_num at this; linarith
  have hGr : (G : ℝ) + 2 * (3 : ℕ) < 2 * (23 / 8 * r) := by
    by_contra! hcon
    push_cast at hcon
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m - 1)
        (by linarith : (0 : ℝ) ≤ G + 6 - 23 / 4 * r),
      mul_nonneg (by linarith : (0 : ℝ) ≤ r) (by linarith : (0 : ℝ) ≤ m - 32)]
  exact final_contra hG (by norm_num; linarith) hGr

lemma aux_pow_three (s : ℕ) (hs : 5 ≤ s) : 80 * s ≤ 12 * 2 ^ s + 125 := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

lemma aux_pow_four (s : ℕ) (hs : 5 ≤ s) : 5 * s ^ 2 < 3 * 2 ^ s + 10 + 5 * s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have := aux_pow_three n hn
    rw [pow_succ 2 n]; nlinarith

lemma aux_pow_five (s : ℕ) (hs : 5 ≤ s) : 40 * s ^ 2 + 205 < 12 * 2 ^ s + 165 * s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have := aux_pow_three n hn
    rw [pow_succ 2 n]; nlinarith

lemma aux_pow_six (s : ℕ) (hs : 6 ≤ s) : 40 * s ≤ 3 * 2 ^ s + 80 := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

lemma aux_pow_seven' (s : ℕ) (hs : 6 ≤ s) : 20 * s ^ 2 + 70 < 3 * 2 ^ s + 100 * s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have := aux_pow_six n hn
    rw [pow_succ 2 n]; nlinarith

lemma aux_pow_seven (s : ℕ) (hs : 5 ≤ s) : 20 * s ^ 2 + 70 < 3 * 2 ^ s + 100 * s := by
  rcases Nat.eq_or_lt_of_le hs with rfl | hs6
  · norm_num
  · exact aux_pow_seven' s hs6

lemma large_common (k c s : ℕ) (r h m P G : ℝ) (hcs : c + s = k) (hs : 5 ≤ s)
    (hm2 : 2 ≤ m) (hm : m = 2 ^ c) (hP : P = 2 ^ s) (hr : 3 / 2 ≤ r) (hh : h ≤ 2 * s * r)
    (hG6 : 6 ≤ G)
    (h19 : (3 - 2 / P) * 2 ^ ((3 - 2 / P) * r) / 2 ≤ 5 * h - 7 + 8 * c - 11 * r)
    (h20 : 3 * m * P + 12 * r * m - 15 * m + 21 - 16 * (r / P) ≤
      5 * m * h - 5 * (m - 1) * G) :
    (2 : ℝ) ^ ((3 - 2 / P) * r) < 2 ^ 3 * (k + 1) ∧ 4 * h < m := by
  have hs' : (5 : ℝ) ≤ s := by exact_mod_cast hs
  have hP32 : 32 ≤ P := by
    have := le_two_pow_of_le hP hs; norm_num at this; linarith
  have hr0 : 0 < r := by linarith
  have hrP0 : 0 ≤ r / P := by positivity
  have hrP : r / P ≤ r / 32 := div_le_div_of_nonneg_left hr0.le (by norm_num) hP32
  have hB2 : 3 * P + 10 + 12 * r - 8 * (r / P) ≤ 5 * h := by
    have h1 : m * (3 * P + 10 + 12 * r - 8 * (r / P)) ≤ m * (5 * h) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m - 1) (by linarith : (0 : ℝ) ≤ G - 6),
        mul_nonneg hrP0 (by linarith : (0 : ℝ) ≤ m - 2)]
    exact le_of_mul_le_mul_left h1 (by linarith)
  have hpoly : 5 * (s : ℝ) ^ 2 < 3 * P + 10 + 5 * s := by
    rw [hP]; exact_mod_cast aux_pow_four s hs
  have h2r : (s : ℝ) < 2 * r := by
    by_contra! hcon
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s - 2 * r) (by linarith : (0 : ℝ) ≤ s - 1)]
  have ha : 47 / 16 ≤ 3 - 2 / P := by
    have : 2 / P ≤ 2 / 32 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hP32
    linarith
  have hsq : (2 : ℝ) ^ (2 * r + 2) = 2 ^ r * 2 ^ r * 2 ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; ring_nf
  have hE1 : (2 : ℝ) ^ (2 * r + 2) ≤ 2 ^ ((3 - 2 / P) * r) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hE2 : 512 / 9 * (r - 1) ^ 2 ≤ (2 : ℝ) ^ (2 * r + 2) := by
    have h1 := two_rpow_ge_shift (t₀ := 5 / 2) (t := r) (by linarith)
    have h2 : ((2 : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 = 32 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h4 : 0 ≤ (2 : ℝ) ^ ((5 : ℝ) / 2) * (1 + 2 * (r - 5 / 2) / 3) := by
      have : 0 ≤ 1 + 2 * (r - 5 / 2) / 3 := by linarith
      positivity
    have h5 := mul_le_mul h1 h1 h4 (by positivity)
    have h6 : (2 : ℝ) ^ ((5 : ℝ) / 2) * (1 + 2 * (r - 5 / 2) / 3) *
        ((2 : ℝ) ^ ((5 : ℝ) / 2) * (1 + 2 * (r - 5 / 2) / 3)) =
        32 * (1 + 2 * (r - 5 / 2) / 3) ^ 2 := by
      rw [← h2]; ring
    rw [h6] at h5
    rw [hsq]
    nlinarith
  have hck : (c : ℝ) + s = k := by exact_mod_cast hcs
  have hE8 : (2 : ℝ) ^ ((3 - 2 / P) * r) < 2 ^ 3 * (k + 1) := by
    nlinarith [mul_le_mul_of_nonneg_right ha (by positivity : (0 : ℝ) ≤ 2 ^ ((3 - 2 / P) * r)),
      mul_lt_mul_of_pos_right h2r (by linarith : (0 : ℝ) < 10 * r - 8), sq_nonneg (r - 79 / 40)]
  have hk : 4 * r + 2 < (k : ℝ) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ r - 5 / 2)
      (by linarith : (0 : ℝ) ≤ 512 * r - 32)]
  have hc' : 2 * r + 2 < (c : ℝ) := by linarith
  have h2rr : 2 * r ≤ (2 : ℝ) ^ r := two_mul_le_two_rpow (by linarith)
  have hm' : (2 : ℝ) ^ (2 * r + 2) < m := by
    rw [hm, ← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hc'
  have hrr : 16 * r ^ 2 ≤ (2 : ℝ) ^ (2 * r + 2) := by
    rw [hsq]
    nlinarith [mul_le_mul h2rr h2rr (by linarith) (by positivity)]
  refine ⟨hE8, ?_⟩
  nlinarith [mul_lt_mul_of_pos_right h2r hr0]

lemma g_bound (r h m P G : ℝ) (hr2 : r ≤ P) (hP : 0 < P) (hGh : G ≤ h)
    (hm : 0 < m) (hhm : 4 * h < m)
    (h20 : 3 * m * P + 12 * r * m - 15 * m + 21 - 16 * (r / P) ≤
      5 * m * h - 5 * (m - 1) * G) :
    G < h - 3 * P / 5 - 12 * r / 5 + 13 / 4 := by
  have hrP : r / P ≤ 1 := (div_le_one hP).mpr hr2
  by_contra! hcon
  nlinarith [mul_le_mul_of_nonneg_left hcon hm.le]

lemma large_le (k s g : ℕ) (r h m P : ℝ) (hs : 5 ≤ s)
    (hP : P = 2 ^ s) (hrs : r ≤ s) (hr2 : r ≤ P) (hh : h ≤ 2 * s * r)
    (hgh : (g : ℝ) - 2 ≤ h) (hg : 2 ≤ g) (hm : 0 < m)
    (hG : ((k : ℝ) + 3) ^ 2 < 2 ^ (g - 1))
    (hE : (2 : ℝ) ^ ((3 - 2 / P) * r) < 2 ^ 3 * (k + 1)) (hhm : 4 * h < m)
    (h20 : 3 * m * P + 12 * r * m - 15 * m + 21 - 16 * (r / P) ≤
      5 * m * h - 5 * (m - 1) * (g - 2)) : False := by
  have hs' : (5 : ℝ) ≤ s := by exact_mod_cast hs
  have hP32 : 32 ≤ P := by
    have := le_two_pow_of_le hP hs; norm_num at this; linarith
  have hP0 : 0 < P := by linarith
  have hgb := g_bound r h m P (g - 2) hr2 hP0 hgh hm hhm h20
  have hpoly : 40 * (s : ℝ) ^ 2 + 205 < 12 * P + 165 * s := by
    rw [hP]; exact_mod_cast aux_pow_five s hs
  have hrP : r / P ≤ s / 32 :=
    (div_le_div_of_nonneg_right hrs hP0.le).trans
      (div_le_div_of_nonneg_left (by linarith) (by norm_num) hP32)
  have e : (3 - 2 / P) * r = 3 * r - 2 * (r / P) := by ring
  have hg1 : ((g - 1 : ℕ) : ℝ) = g - 1 := by rw [Nat.cast_sub (by omega)]; simp
  refine final_contra (j := 3) hG hE ?_
  rw [hg1, e]
  push_cast
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s - r) (by linarith : (0 : ℝ) ≤ 2 * s - 42 / 5)]

lemma r_lt_two_s (s : ℕ) (r h P b : ℝ) (hs : 5 ≤ s) (hP : P = 2 ^ s) (hh : h ≤ 2 * s * r)
    (hb : b * 2 ^ (r * b) ≤ 2 * h) (hbP : 3 / 5 + (12 * r / 5 - 3) / P < b) : r < 2 * s := by
  have hs' : (5 : ℝ) ≤ s := by exact_mod_cast hs
  have hP0 : 0 < P := by rw [hP]; positivity
  by_contra! h2s
  have hr0 : 0 < r := by linarith
  have hu0 : 0 < (12 * r / 5 - 3) / P := div_pos (by linarith) hP0
  have hPu : P * ((12 * r / 5 - 3) / P) = 12 * r / 5 - 3 := by field_simp
  have h1 := mul_two_rpow_mono (x := 3 / 5 + (12 * r / 5 - 3) / P) (by positivity) hbP.le hr0.le
  have h2 : (2 : ℝ) ^ (r * (3 / 5 + (12 * r / 5 - 3) / P)) =
      2 ^ (3 * r / 5) * 2 ^ (r * ((12 * r / 5 - 3) / P)) := by
    rw [← Real.rpow_add two_pos]; ring_nf
  have h3 := lt_two_rpow (r * ((12 * r / 5 - 3) / P))
  have h4 : 2 * P ≤ (2 : ℝ) ^ (3 * r / 5) := by
    have : (2 : ℝ) ^ (((s + 1 : ℕ) : ℝ)) ≤ 2 ^ (3 * r / 5) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    rw [Real.rpow_natCast, pow_succ, ← hP] at this; linarith
  have h5 : 3 / 5 * (2 * P) * (r * ((12 * r / 5 - 3) / P)) ≤
      (3 / 5 + (12 * r / 5 - 3) / P) * 2 ^ (3 * r / 5) *
        2 ^ (r * ((12 * r / 5 - 3) / P)) :=
    mul_le_mul (mul_le_mul (by linarith) h4 (by positivity) (by positivity)) h3.le
      (by positivity) (by positivity)
  have h6 : 6 / 5 * r * (12 * r / 5 - 3) ≤ 4 * s * r := by
    rw [mul_assoc _ (2 ^ (3 * r / 5) : ℝ), ← h2] at h5
    have e : 3 / 5 * (2 * P) * (r * ((12 * r / 5 - 3) / P)) =
        6 / 5 * r * (P * ((12 * r / 5 - 3) / P)) := by ring
    rw [e, hPu] at h5
    linarith
  nlinarith [mul_pos hr0 (show (0 : ℝ) < 72 / 25 * r - 18 / 5 - 4 * s by linarith)]

lemma large_gt_final (k c s g : ℕ) (r h m P : ℝ) (hcs : c + s = k) (hs : 5 ≤ s)
    (hP : P = 2 ^ s) (hrs : (s : ℝ) < r) (hr2s : r < 2 * s) (hr2 : r ≤ P)
    (hh : h ≤ 2 * s * r) (hgh : (g : ℝ) - 2 ≤ h) (hg : 2 ≤ g) (hm : 0 < m) (hhm : 4 * h < m)
    (hG : ((k : ℝ) + 3) ^ 2 < 2 ^ (g - 1))
    (hX : 19 / 16 * (2 : ℝ) ^ (19 / 5 * r) ≤ 5 * h - 7 + 8 * c - 11 * r)
    (h20 : 3 * m * P + 12 * r * m - 15 * m + 21 - 16 * (r / P) ≤
      5 * m * h - 5 * (m - 1) * (g - 2)) : False := by
  have hs' : (5 : ℝ) ≤ s := by exact_mod_cast hs
  have hP0 : 0 < P := by rw [hP]; positivity
  have hr0 : 0 < r := by linarith
  have hgb := g_bound r h m P (g - 2) hr2 hP0 hgh hm hhm h20
  have hpoly : 20 * (s : ℝ) ^ 2 + 70 < 3 * P + 100 * s := by
    rw [hP]; exact_mod_cast aux_pow_seven s hs
  have h2r : 2 * r ≤ (2 : ℝ) ^ r := two_mul_le_two_rpow (by linarith)
  have hX1 : (2 : ℝ) ^ (3 * r) ≤ 2 ^ (19 / 5 * r) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hX2 : (2 : ℝ) ^ (3 * r) = (2 ^ r) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
  have hX3 : 20 * r ^ 2 < (2 : ℝ) ^ (19 / 5 * r) := by
    have : (2 * r) ^ 3 ≤ ((2 : ℝ) ^ r) ^ 3 := pow_le_pow_left₀ (by linarith) h2r 3
    nlinarith [mul_pos (pow_pos hr0 2) (by linarith : (0 : ℝ) < 2 * r - 5)]
  have hck : (c : ℝ) + s = k := by exact_mod_cast hcs
  have hX4 : (2 : ℝ) ^ (19 / 5 * r) < 2 ^ 4 * (k + 1) := by
    norm_num
    nlinarith [mul_lt_mul_of_pos_right hrs hr0, (Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  have hg1 : ((g - 1 : ℕ) : ℝ) = g - 1 := by rw [Nat.cast_sub (by omega)]; simp
  refine final_contra (j := 4) hG hX4 ?_
  rw [hg1]
  push_cast
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s - 5) (by linarith : (0 : ℝ) ≤ 2 * s - r)]

lemma subset_columns {α : Type*} (k c : ℕ) (r h : ℝ) (hk : 4 ≤ k) (hr5 : 5 < r)
    (hh2 : h < 2 * r ^ 2) (C D : Finset α) (hDC : D ⊆ C) (dd t : α → ℕ) (inf : α → ℝ)
    (hCcard : 47 / 16 * (2 : ℝ) ^ k ≤ C.card) (hDcard : 9 / 16 * (2 : ℝ) ^ k ≤ D.card)
    (hsum : ∑ y ∈ C, inf y / dd y ≤ 1)
    (hinfy : ∀ y ∈ C, r ≤ 2 ^ k * inf y)
    (hdd : ∀ y ∈ C, 1 ≤ dd y)
    (hdt : ∀ y ∈ C, (2 : ℝ) ^ dd y * 2 ^ c ≤ 2 ^ (k + 1) * t y)
    (hDt : ∑ y ∈ D, (t y : ℝ) ≤ 2 ^ c * h) :
    19 / 16 * (2 : ℝ) ^ (19 / 5 * r) * 2 ^ c ≤ ∑ y ∈ C, (t y : ℝ) := by
  classical
  have hr0 : 0 < r := by linarith
  have hk16 : (2 : ℝ) ^ k = 16 * 2 ^ (k - 4) := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add]; congr 1; omega
  have hJn : 9 * 2 ^ (k - 4) ≤ D.card := by
    have : ((9 * 2 ^ (k - 4) : ℕ) : ℝ) ≤ D.card := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨J, hJD, hJcard⟩ := Finset.exists_subset_card_eq hJn
  have hJC : J ⊆ C := hJD.trans hDC
  have hJcard' : (J.card : ℝ) = 9 / 16 * 2 ^ k := by
    rw [hJcard, hk16]; push_cast; ring
  have htn : ∀ y, (0 : ℝ) ≤ t y := fun y => Nat.cast_nonneg _
  have hJt : ∑ y ∈ J, (t y : ℝ) ≤ 2 ^ c * h :=
    (Finset.sum_le_sum_of_subset_of_nonneg hJD (fun y _ _ => htn y)).trans hDt
  have hbig : 64 / 9 * r ^ 2 ≤ (2 : ℝ) ^ (3 / 2 * r) := by
    have h1 : (40 / 3 : ℝ) ≤ 2 ^ ((15 : ℝ) / 4) :=
      le_two_rpow_of_pow (n := 4) (by norm_num) (by norm_num) (by norm_num)
    have h2 := two_rpow_ge_shift (t₀ := 15 / 4) (t := 3 / 4 * r) (by linarith)
    have h3 : 8 / 3 * r ≤ (2 : ℝ) ^ (3 / 4 * r) := by
      nlinarith [mul_le_mul_of_nonneg_right h1
        (by linarith : (0 : ℝ) ≤ 1 + 2 * (3 / 4 * r - 15 / 4) / 3)]
    have h4 : (2 : ℝ) ^ (3 / 2 * r) = (2 ^ (3 / 4 * r)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
    rw [h4]
    nlinarith [mul_le_mul h3 h3 (by positivity) (by positivity)]
  have hJ38 : 3 / 8 ≤ ∑ y ∈ J, inf y / dd y := by
    by_contra! hlt
    have hcb := column_bound k c hr0 (by norm_num : (0 : ℝ) < 3 / 8) J dd t inf
      (fun y hy => hinfy y (hJC hy)) (fun y hy => hdd y (hJC hy))
      (fun y hy => hdt y (hJC hy)) hlt.le
    rw [hJcard'] at hcb
    have e : r * (9 / 16 * 2 ^ k) / (2 ^ k * (3 / 8)) = 3 / 2 * r := by
      field_simp; ring
    rw [e] at hcb
    have h1 : 9 / 16 * 2 ^ k * (2 : ℝ) ^ (3 / 2 * r) * 2 ^ c ≤ 2 * 2 ^ k * 2 ^ c * h := by
      calc 9 / 16 * 2 ^ k * (2 : ℝ) ^ (3 / 2 * r) * 2 ^ c
          ≤ 2 ^ (k + 1) * ∑ y ∈ J, (t y : ℝ) := hcb
        _ ≤ 2 ^ (k + 1) * (2 ^ c * h) := by gcongr
        _ = 2 * 2 ^ k * 2 ^ c * h := by ring
    have hKc : (0 : ℝ) < 2 ^ k * 2 ^ c := by positivity
    nlinarith [mul_pos hKc (show (0 : ℝ) < 9 / 16 * 2 ^ (3 / 2 * r) - 2 * h by nlinarith)]
  have hCJ : ∑ y ∈ C \ J, inf y / dd y ≤ 5 / 8 := by
    have := Finset.sum_sdiff hJC (f := fun y => inf y / dd y)
    linarith
  have hCJcard : 19 / 8 * (2 : ℝ) ^ k ≤ (C \ J).card := by
    rw [Finset.card_sdiff_of_subset hJC, Nat.cast_sub (Finset.card_le_card hJC), hJcard']
    linarith
  have hsd : ∀ y ∈ C \ J, y ∈ C := fun y hy => Finset.sdiff_subset hy
  have hcb := column_bound k c hr0 (by norm_num : (0 : ℝ) < 5 / 8) (C \ J) dd t inf
    (fun y hy => hinfy y (hsd y hy)) (fun y hy => hdd y (hsd y hy))
    (fun y hy => hdt y (hsd y hy)) hCJ
  have hmono : 19 / 8 * 2 ^ k * (2 : ℝ) ^ (19 / 5 * r) ≤
      (C \ J).card * 2 ^ (r * (C \ J).card / (2 ^ k * (5 / 8))) := by
    apply mul_le_mul hCJcard _ (by positivity) (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hCJcard hr0.le]
  have hsub : ∑ y ∈ C \ J, (t y : ℝ) ≤ ∑ y ∈ C, (t y : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun y _ _ => htn y)
  have key : (2 * 2 ^ k) * (19 / 16 * (2 : ℝ) ^ (19 / 5 * r) * 2 ^ c) ≤
      (2 * 2 ^ k) * ∑ y ∈ C, (t y : ℝ) := by
    calc (2 * 2 ^ k) * (19 / 16 * (2 : ℝ) ^ (19 / 5 * r) * 2 ^ c)
        = 19 / 8 * 2 ^ k * (2 : ℝ) ^ (19 / 5 * r) * 2 ^ c := by ring
      _ ≤ (C \ J).card * 2 ^ (r * (C \ J).card / (2 ^ k * (5 / 8))) * 2 ^ c := by gcongr
      _ ≤ 2 ^ (k + 1) * ∑ y ∈ C \ J, (t y : ℝ) := hcb
      _ ≤ 2 ^ (k + 1) * ∑ y ∈ C, (t y : ℝ) := by gcongr
      _ = (2 * 2 ^ k) * ∑ y ∈ C, (t y : ℝ) := by ring
  exact le_of_mul_le_mul_left key (by positivity)

lemma small_case (k c s g : ℕ) (r h m P : ℝ) (hcs : c + s = k) (hs : 2 ≤ s) (hs5 : s < 5)
    (hc : 1 ≤ c) (hk : 4 ≤ k) (hm : m = 2 ^ c) (hP : P = 2 ^ s) (hr : 3 / 2 ≤ r) (hr2 : r ≤ P)
    (hh : h ≤ 2 * s * r) (hinf : ((3 : ℝ) * 2 ^ k - 1) * r ≤ (k + 1) * 2 ^ k)
    (hG : ((k : ℝ) + 3) ^ 2 < 2 ^ (g - 1))
    (h19 : (3 - 2 / P) * 2 ^ ((3 - 2 / P) * r) / 2 ≤ 5 * h - 7 + 8 * c - 11 * r)
    (hstar : 3 * m * P + 12 * r * m - 15 * m + 21 - 16 * (r / P) ≤
      10 * s * r * m - 5 * (m - 1) * ((g - 1 : ℕ) : ℝ)) : False := by
  obtain rfl | rfl | rfl : s = 2 ∨ s = 3 ∨ s = 4 := by omega
  · norm_num at hP hh hstar
    subst hP
    have e : (3 : ℝ) - 2 / 4 = 5 / 2 := by norm_num
    rw [e] at h19
    exact case_two k c (g - 1) r h m hcs hk hm (by linarith) hG (by linarith) (by linarith)
  · norm_num at hP hh hstar
    subst hP
    have e : (3 : ℝ) - 2 / 8 = 11 / 4 := by norm_num
    rw [e] at h19
    exact case_three k c (g - 1) r h m hcs hk hm (by linarith) hinf hG (by linarith)
      (by linarith)
  · norm_num at hP hh hstar
    subst hP
    have e : (3 : ℝ) - 2 / 16 = 23 / 8 := by norm_num
    rw [e] at h19
    exact case_four k c (g - 1) r h m hcs hc hm hr hr2 (by linarith) hG (by linarith)
      (by linarith)

lemma large_gt {α : Type*} (k s c g : ℕ) (r h m P M N : ℝ) (hcs : c + s = k) (hs5 : 5 ≤ s)
    (hk : 4 ≤ k) (hM : M = 2 ^ k) (hm : m = 2 ^ c) (hP : P = 2 ^ s) (hMmP : M = m * P)
    (hm0 : 0 < m) (hrs : (s : ℝ) < r) (hr2 : r ≤ P) (hh : h ≤ 2 * s * r)
    (hG : ((k : ℝ) + 3) ^ 2 < 2 ^ (g - 1)) (hgh : (g : ℝ) - 2 ≤ h) (hg : 2 ≤ g)
    (hhm : 4 * h < m) (hN : 3 * M - 1 ≤ N)
    (C D : Finset α) (hDC : D ⊆ C) (dd t : α → ℕ) (inf : α → ℝ)
    (hC : N - 2 * (m - 1) ≤ C.card)
    (hsum : ∑ y ∈ C, inf y / dd y ≤ 1)
    (hnn : ∀ y ∈ C, 0 ≤ inf y / dd y)
    (hinfy : ∀ y ∈ C, r ≤ 2 ^ k * inf y)
    (hdd : ∀ y ∈ C, 1 ≤ dd y)
    (hdt : ∀ y ∈ C, (2 : ℝ) ^ dd y * 2 ^ c ≤ 2 ^ (k + 1) * t y)
    (hDt : ∑ y ∈ D, (t y : ℝ) ≤ m * h)
    (hT : ∑ y ∈ C, (t y : ℝ) ≤ m * (5 * h - 7 + 8 * c - 11 * r))
    (h20 : 3 * m * P + 12 * r * m - 15 * m + 21 - 16 * (r / P) ≤ 5 * (D.card : ℝ))
    (h20m : 3 * m * P + 12 * r * m - 15 * m + 21 - 16 * (r / P) ≤
      5 * m * h - 5 * (m - 1) * (g - 2)) : False := by
  have hs5' : (5 : ℝ) ≤ s := by exact_mod_cast hs5
  have hr0 : 0 < r := by linarith
  have hP0 : 0 < P := by rw [hP]; positivity
  have hM0 : 0 < M := by rw [hM]; positivity
  have hPne : P ≠ 0 := hP0.ne'
  have hMne : M ≠ 0 := hM0.ne'
  have hsumD : ∑ y ∈ D, inf y / dd y ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hDC (fun y hy _ => hnn y hy)).trans hsum
  have hb : (D.card / M) * (2 : ℝ) ^ (r * (D.card / M)) ≤ 2 * h := by
    have hcb := column_bound k c hr0 one_pos D dd t inf (fun y hy => hinfy y (hDC hy))
      (fun y hy => hdd y (hDC hy)) (fun y hy => hdt y (hDC hy)) hsumD
    rw [mul_one, pow_succ, ← hM, ← hm] at hcb
    have e : r * (D.card : ℝ) / M = r * (D.card / M) := by ring
    rw [e] at hcb
    have key : (D.card / M) * (2 : ℝ) ^ (r * (D.card / M)) * (M * m) ≤ 2 * h * (M * m) := by
      calc (D.card / M) * (2 : ℝ) ^ (r * (D.card / M)) * (M * m)
          = D.card * 2 ^ (r * (D.card / M)) * m := by field_simp
        _ ≤ M * 2 * ∑ y ∈ D, (t y : ℝ) := hcb
        _ ≤ M * 2 * (m * h) := by gcongr
        _ = 2 * h * (M * m) := by ring
    exact le_of_mul_le_mul_right key (mul_pos hM0 hm0)
  have hrP : r / P ≤ 1 := (div_le_one hP0).mpr hr2
  have hbP : 3 / 5 + (12 * r / 5 - 3) / P < D.card / M := by
    rw [lt_div_iff₀ hM0]
    have e : (3 / 5 + (12 * r / 5 - 3) / P) * M = 3 / 5 * M + (12 * r / 5 - 3) * m := by
      rw [hMmP]; field_simp
    rw [e]
    linarith
  have hr2s := r_lt_two_s s r h P (D.card / M) hs5 hP hh hb hbP
  have hP32 : 32 ≤ P := by
    have := le_two_pow_of_le hP hs5; norm_num at this; linarith
  have hCcard : 47 / 16 * (2 : ℝ) ^ k ≤ C.card := by
    rw [← hM]
    have : 32 * m ≤ M := by
      rw [hMmP]; nlinarith [mul_le_mul_of_nonneg_left hP32 hm0.le]
    linarith
  have hDcard : 9 / 16 * (2 : ℝ) ^ k ≤ D.card := by
    rw [← hM]
    have hu : 0 ≤ (12 * r / 5 - 3) / P := div_nonneg (by linarith) hP0.le
    have := (lt_div_iff₀ hM0).mp hbP
    nlinarith [mul_nonneg hu hM0.le]
  have hX := subset_columns k c r h hk (by linarith)
    (by nlinarith [mul_lt_mul_of_pos_right hrs hr0]) C D hDC dd t inf hCcard hDcard hsum hinfy
    hdd hdt (by rw [← hm]; exact hDt)
  rw [← hm] at hX
  have hX' : 19 / 16 * (2 : ℝ) ^ (19 / 5 * r) ≤ 5 * h - 7 + 8 * c - 11 * r := by
    have : 19 / 16 * (2 : ℝ) ^ (19 / 5 * r) * m ≤ (5 * h - 7 + 8 * c - 11 * r) * m := by
      linarith
    exact le_of_mul_le_mul_right this hm0
  exact large_gt_final k c s g r h m P hcs hs5 hP hrs hr2s hr2 hh hgh hg hm0 hhm hG hX' h20m

lemma large_case {α : Type*} (k s c g : ℕ) (r h m P M N : ℝ) (hcs : c + s = k)
    (hs5 : 5 ≤ s) (hc : 1 ≤ c) (hM : M = 2 ^ k) (hm : m = 2 ^ c) (hP : P = 2 ^ s)
    (hMmP : M = m * P) (hm2 : 2 ≤ m) (hr : 3 / 2 ≤ r) (hr2 : r ≤ P) (hh : h ≤ 2 * s * r)
    (hG : ((k : ℝ) + 3) ^ 2 < 2 ^ (g - 1)) (hgh : (g : ℝ) - 2 ≤ h) (hN : 3 * M - 1 ≤ N)
    (C D : Finset α) (hDC : D ⊆ C) (dd t : α → ℕ) (inf : α → ℝ)
    (hC : N - 2 * (m - 1) ≤ C.card)
    (hsum : ∑ y ∈ C, inf y / dd y ≤ 1)
    (hnn : ∀ y ∈ C, 0 ≤ inf y / dd y)
    (hinfy : ∀ y ∈ C, r ≤ 2 ^ k * inf y)
    (hdd : ∀ y ∈ C, 1 ≤ dd y)
    (hdt : ∀ y ∈ C, (2 : ℝ) ^ dd y * 2 ^ c ≤ 2 ^ (k + 1) * t y)
    (hDt : ∑ y ∈ D, (t y : ℝ) ≤ m * h)
    (hT : ∑ y ∈ C, (t y : ℝ) ≤ m * (5 * h - 7 + 8 * c - 11 * r))
    (h19 : (3 - 2 / P) * 2 ^ ((3 - 2 / P) * r) / 2 ≤ 5 * h - 7 + 8 * c - 11 * r)
    (h20 : 3 * m * P + 12 * r * m - 15 * m + 21 - 16 * (r / P) ≤ 5 * (D.card : ℝ))
    (hD : (D.card : ℝ) ≤ m * h - (m - 1) * (g - 2)) : False := by
  have hk6' : (6 : ℝ) ≤ k := by exact_mod_cast (show 6 ≤ k by omega)
  have hg8 : 6 < g - 1 := lt_of_lt_two_pow hG (by norm_num; nlinarith)
  have hG6 : (6 : ℝ) ≤ g - 2 := by
    have : (8 : ℝ) ≤ g := by exact_mod_cast (show 8 ≤ g by omega)
    linarith
  have hm0 : 0 < m := by linarith
  have h20m : 3 * m * P + 12 * r * m - 15 * m + 21 - 16 * (r / P) ≤
      5 * m * h - 5 * (m - 1) * (g - 2) := by linarith
  obtain ⟨hE8, hhm⟩ := large_common k c s r h m P (g - 2) hcs hs5 hm2 hm hP hr hh hG6 h19 h20m
  rcases le_or_gt r (s : ℝ) with hrs | hrs
  · exact large_le k s g r h m P hs5 hP hrs hr2 hh hgh (by omega) hm0 hG hE8 hhm h20m
  · exact large_gt k s c g r h m P M N hcs hs5 (by omega) hM hm hP hMmP hm0 hrs hr2 hh hG hgh
      (by omega) hhm hN C D hDC dd t inf hC hsum hnn hinfy hdd hdt hDt hT h20 h20m

end NumericCore

open NumericCore

/-- The influence bound (10) forces `k ≥ 4`. -/
theorem four_le_of_influence (k N : ℕ) (r : ℝ) (hN : (3 : ℝ) * 2 ^ k - 1 ≤ N) (hr : 3 / 2 ≤ r)
    (hinf : (N : ℝ) * r ≤ (k + 1) * 2 ^ k) : 4 ≤ k := by
  by_contra! hk
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : ((3 : ℝ) * 2 ^ k - 1) * (3 / 2) ≤ (k + 1) * 2 ^ k := by
    nlinarith [mul_le_mul_of_nonneg_left hr hN0]
  interval_cases k <;> norm_num at h1

/-- Section 6, the case `c = 0`. -/
theorem numeric_c_zero (k h N Rk : ℕ) (r : ℝ) (hk : 1 ≤ k)
    (hRk : (Rk : ℝ) + 2 = 3 * 2 ^ (k - 1))
    (hN : (3 : ℝ) * 2 ^ k - 1 ≤ N)
    (hr : 3 / 2 ≤ r)
    (hh : (h : ℝ) ≤ 2 * k * r)
    (hinf : (N : ℝ) * r ≤ (k + 1) * 2 ^ k)
    (hc0 : 5 * ((N : ℝ) - h - 1) ≤ 8 * Rk * (1 - r / 2 ^ k)) : False := by
  have hk4 := four_le_of_influence k N r hN hr hinf
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 2 ^ k := ⟨_, rfl⟩
  rw [← hX] at hN hinf hc0
  have hX16 : 16 ≤ X := by
    have : (2 : ℝ) ^ 4 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk4
    rw [hX]; norm_num at this ⊢; linarith
  have hXpos : 0 < X := by linarith
  have hRk2 : 2 * (Rk : ℝ) = 3 * X - 4 := by
    have : X = 2 * 2 ^ (k - 1) := by
      rw [hX, ← pow_succ']; congr 1; exact (Nat.sub_add_cancel hk).symm
    linarith
  have hpoly : (10 * (k : ℝ) - 11) * (k + 1) ≤ 9 * X + 1 := by
    have h1 : (10 * (k : ℝ) ^ 2 ≤ 9 * 2 ^ k + k + 12) := by exact_mod_cast aux_pow_two k hk4
    rw [← hX] at h1
    nlinarith
  have hc0' : 5 * ((N : ℝ) - h - 1) * X ≤ 4 * (3 * X - 4) * (X - r) := by
    have h1 := mul_le_mul_of_nonneg_right hc0 hXpos.le
    have h2 : 8 * (Rk : ℝ) * (1 - r / X) * X = 4 * (2 * Rk) * (X - r) := by
      field_simp; ring
    rw [h2, hRk2] at h1
    linarith
  have hk4' : (4 : ℝ) ≤ k := by exact_mod_cast hk4
  have hr0 : 0 < r := by linarith
  have s1 : 3 * X ^ 2 + 6 * X + 12 * X * r - 16 * r ≤ 5 * h * X := by
    nlinarith [mul_le_mul_of_nonneg_right hN hXpos.le]
  have s2 : 3 * X + 6 ≤ (10 * k - 11) * r := by
    have h1 : 5 * (h : ℝ) * X ≤ 10 * k * r * X := by nlinarith
    have h2 : 16 * r ≤ X * r := by nlinarith
    have h3 : X * (3 * X + 6) ≤ X * ((10 * k - 11) * r) := by nlinarith
    exact le_of_mul_le_mul_left h3 hXpos
  have s3 : (3 * X - 1) * r ≤ (k + 1) * X := by
    nlinarith [mul_le_mul_of_nonneg_right hN hr0.le]
  have s4 : (3 * X + 6) * (3 * X - 1) ≤ (9 * X + 1) * X := by
    have h1 : (3 * X + 6) * (3 * X - 1) ≤ (10 * k - 11) * r * (3 * X - 1) :=
      mul_le_mul_of_nonneg_right s2 (by linarith)
    have h2 : (10 * k - 11) * r * (3 * X - 1) ≤ (10 * k - 11) * ((k + 1) * X) := by
      rw [mul_assoc, mul_comm r]; exact mul_le_mul_of_nonneg_left s3 (by linarith)
    have h3 : (10 * (k : ℝ) - 11) * ((k + 1) * X) ≤ (9 * X + 1) * X := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hpoly hXpos.le
    linarith
  nlinarith

/-- Section 7: the inequalities of Sections 4–6 for `c > 0` are incompatible. -/
theorem numeric_core {α : Type*} (k s c h g N Rk : ℕ) (r : ℝ)
    (hcs : c + s = k) (hs : 2 ≤ s) (hc : 1 ≤ c)
    (hRk : (Rk : ℝ) + 2 = 3 * 2 ^ (k - 1))
    (hN : (3 : ℝ) * 2 ^ k - 1 ≤ N)
    (hr : 3 / 2 ≤ r) (hr2 : r ≤ 2 ^ s)
    (hh : (h : ℝ) ≤ 2 * s * r)
    (hinf : (N : ℝ) * r ≤ (k + 1) * 2 ^ k)
    (h13 : 5 ≤ k + 1 → ((k : ℝ) + 3) ^ 2 < 2 ^ (g - 1))
    (hgh : (g : ℝ) - 2 ≤ h)
    (C D : Finset α) (hDC : D ⊆ C) (dd t : α → ℕ) (inf : α → ℝ)
    (hC : (N : ℝ) - 2 * (2 ^ c - 1) ≤ C.card)
    (hsum : ∑ y ∈ C, inf y / dd y ≤ 1)
    (hinfy : ∀ y ∈ C, r ≤ 2 ^ k * inf y)
    (hdd : ∀ y ∈ C, 1 ≤ dd y)
    (hdt : ∀ y ∈ C, (2 : ℝ) ^ dd y * 2 ^ c ≤ 2 ^ (k + 1) * t y)
    (hDt : ∑ y ∈ D, (t y : ℝ) ≤ 2 ^ c * h)
    (hCt : ∑ y ∈ C, (t y : ℝ) ≤
      2 ^ c * (h + 1 + 4 * (2 * Rk * (1 - r / 2 ^ k) - (N - 1 - 2 * c - h))))
    (hrem : 5 * ((N : ℝ) + 2 - D.card - 3 * 2 ^ c) ≤ 8 * Rk * (1 - r / 2 ^ s))
    (hD : (D.card : ℝ) ≤ 2 ^ c * h - (2 ^ c - 1) * (g - 2))
    (hD' : s ≤ 4 → (D.card : ℝ) ≤ 2 ^ c * h - (2 ^ c - 1) * (g - 1)) : False := by
  have hk4 := four_le_of_influence k N r hN hr hinf
  have hk4' : (4 : ℝ) ≤ k := by exact_mod_cast hk4
  have hG := h13 (by omega)
  have hg6 : 5 < g - 1 := lt_of_lt_two_pow hG (by norm_num; nlinarith)
  have hg1 : ((g - 1 : ℕ) : ℝ) = g - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hr0 : 0 < r := by linarith
  have hinf0 : ((3 : ℝ) * 2 ^ k - 1) * r ≤ (k + 1) * 2 ^ k := by
    nlinarith [mul_le_mul_of_nonneg_right hN hr0.le]
  have hnn : ∀ y ∈ C, 0 ≤ inf y / dd y := fun y hy => by
    have h1 := hinfy y hy
    have h2 : (0 : ℝ) < 2 ^ k := by positivity
    have h3 : 0 ≤ inf y := by
      by_contra! h4
      nlinarith [mul_neg_of_pos_of_neg h2 h4]
    exact div_nonneg h3 (Nat.cast_nonneg _)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 ^ k := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 2 ^ c := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 2 ^ s := ⟨_, rfl⟩
  have hMmP : M = m * P := by rw [hM, hm, hP, ← pow_add, hcs]
  have hM16 : 16 ≤ M := by
    have := le_two_pow_of_le hM hk4; norm_num at this; linarith
  have hm2 : 2 ≤ m := by
    have := le_two_pow_of_le hm hc; norm_num at this; linarith
  have hP4 : 4 ≤ P := by
    have := le_two_pow_of_le hP hs; norm_num at this; linarith
  have hM0 : 0 < M := by linarith
  have hm0 : 0 < m := by linarith
  have hP0 : 0 < P := by linarith
  have hMne : M ≠ 0 := hM0.ne'
  have hPne : P ≠ 0 := hP0.ne'
  have hRk2 : 2 * (Rk : ℝ) = 3 * M - 4 := by
    have : M = 2 * 2 ^ (k - 1) := by rw [hM, ← pow_succ']; congr 1; omega
    linarith
  rw [← hM] at hN hinf
  rw [← hP] at hr2
  rw [← hm] at hC hDt hD hD'
  rw [← hm, ← hM] at hCt
  rw [← hm, ← hP] at hrem
  have hT : ∑ y ∈ C, (t y : ℝ) ≤ m * (5 * h - 7 + 8 * c - 11 * r) := by
    have e1 : 2 * (Rk : ℝ) * (1 - r / M) = 3 * M - 4 - 3 * r + 4 * (r / M) := by
      rw [hRk2]; field_simp; ring
    have e2 : r / M ≤ r / 16 := div_le_div_of_nonneg_left hr0.le (by norm_num) hM16
    refine hCt.trans (mul_le_mul_of_nonneg_left ?_ hm0.le)
    rw [e1]
    linarith
  have ha0 : 0 ≤ 3 - 2 / P := by
    have : 2 / P ≤ 2 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hP4
    linarith
  have hCa : 3 - 2 / P ≤ C.card / M := by
    rw [le_div_iff₀ hM0]
    have : 2 / P * M = 2 * m := by rw [hMmP]; field_simp
    nlinarith
  have h18 : (3 - 2 / P) * 2 ^ ((3 - 2 / P) * r) * m ≤ 2 * ∑ y ∈ C, (t y : ℝ) := by
    have hcb := column_bound k c hr0 one_pos C dd t inf hinfy hdd hdt hsum
    rw [mul_one, pow_succ, ← hM, ← hm] at hcb
    have hmono := mul_two_rpow_mono ha0 hCa hr0.le
    rw [mul_comm r (3 - 2 / P)] at hmono
    have e : r * (C.card : ℝ) / M = r * (C.card / M) := by ring
    rw [e] at hcb
    have key : (3 - 2 / P) * 2 ^ ((3 - 2 / P) * r) * m * M ≤
        2 * (∑ y ∈ C, (t y : ℝ)) * M := by
      calc (3 - 2 / P) * 2 ^ ((3 - 2 / P) * r) * m * M
          ≤ (C.card / M) * 2 ^ (r * (C.card / M)) * m * M :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmono hm0.le) hM0.le
        _ = C.card * 2 ^ (r * (C.card / M)) * m := by field_simp
        _ ≤ M * 2 * ∑ y ∈ C, (t y : ℝ) := hcb
        _ = 2 * (∑ y ∈ C, (t y : ℝ)) * M := by ring
    exact le_of_mul_le_mul_right key hM0
  have h19 : (3 - 2 / P) * 2 ^ ((3 - 2 / P) * r) / 2 ≤ 5 * h - 7 + 8 * c - 11 * r := by
    have : (3 - 2 / P) * 2 ^ ((3 - 2 / P) * r) / 2 * m ≤ (5 * h - 7 + 8 * c - 11 * r) * m := by
      linarith
    exact le_of_mul_le_mul_right this hm0
  have h20 : 3 * m * P + 12 * r * m - 15 * m + 21 - 16 * (r / P) ≤ 5 * (D.card : ℝ) := by
    have e : 8 * (Rk : ℝ) * (1 - r / P) = 12 * m * P - 16 - 12 * r * m + 16 * (r / P) := by
      have h8 : 8 * (Rk : ℝ) = 12 * (m * P) - 16 := by rw [← hMmP]; linarith
      rw [h8]; field_simp; ring
    rw [e] at hrem
    linarith
  rcases Nat.lt_or_ge s 5 with hs5 | hs5
  · exact small_case k c s g r h m P hcs hs hs5 hc hk4 hm hP hr hr2 hh hinf0 hG h19
      (by rw [hg1]; linarith [mul_le_mul_of_nonneg_left hh hm0.le, hD' (by omega)])
  · exact large_case k s c g r h m P M N hcs hs5 hc hM hm hP hMmP hm2 hr hr2 hh hG hgh hN
      C D hDC dd t inf hC hsum hnn hinfy hdd hdt hDt hT h19 h20 hD

end MaximalRelevantVariables
