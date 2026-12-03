module

public import MaximalRelevantVariables.Maximizer
public import MaximalRelevantVariables.Neighborhood

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# Sections of a coordinate and the ordinary budget

Write `f = xᵢ A(H) + B(H, Y)` with `A = ∂ᵢf` and `H` the coordinates of `A`. Fixing the controls
`H` to `a`, the section is `A(a) xᵢ` when `A(a) ≠ 0` (an active point), and otherwise a Boolean
function of the other coordinates of degree at most `k = d - 1`, because a pure degree-`d`
exterior coefficient would persist on the active points (Part III, page 14). Restriction
monotonicity and the potential bound then give the ordinary budget (page 15)

  `n ≤ 2 R_k (1 - p₀) + 4 R_{k-1} (p₀ - p)`,

where `n` counts the exterior variables, `p` is the active fraction and `p₀ ≥ p` the fraction of
sections without degree-`k` coefficients.
-/

open Finset

namespace MaximalRelevantVariables

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The section of `f` with the coordinates in `H` fixed to `a`. -/
def sect (f : (ι → ℤˣ) → ℤˣ) (H : Finset ι) (a : ι → ℤˣ) : (ι → ℤˣ) → ℤˣ :=
  fun x => f (glue H a x)

lemma toReal_sect (f : (ι → ℤˣ) → ℤˣ) (H : Finset ι) (a : ι → ℤˣ) :
    toReal (sect f H a) = fun x => toReal f (glue H a x) := rfl

lemma glue_eqOn (H : Finset ι) (a x : ι → ℤˣ) : ∀ j ∈ H, glue H a x j = a j := by
  intro j hj
  simp [glue, hj]

lemma glue_of_notMem {H : Finset ι} {j : ι} (hj : j ∉ H) (a x : ι → ℤˣ) : glue H a x j = x j := by
  simp [glue, hj]

/-- On an active point the section is `A(a) xᵢ`. -/
lemma toReal_sect_active (f : (ι → ℤˣ) → ℤˣ) (i : ι) {a : ι → ℤˣ}
    (ha : deriv i (toReal f) a ≠ 0) (x : ι → ℤˣ) :
    toReal (sect f (nbr f i) a) x = deriv i (toReal f) a * chi {i} x := by
  have hiN : i ∉ nbr f i := fun h => (mem_nbr.mp h).1 rfl
  have hder : deriv i (toReal f) (glue (nbr f i) a x) = deriv i (toReal f) a :=
    deriv_eq_of_eqOn_nbr f i (fun j hj => glue_eqOn _ a x j hj)
  have hne : deriv i (toReal f) (glue (nbr f i) a x) ≠ 0 := by rw [hder]; exact ha
  rw [toReal_sect]
  simp only
  rw [toReal_eq_of_deriv f i _ hne, hder, chi_singleton, glue_of_notMem hiN]

lemma fourier_sect_active (f : (ι → ℤˣ) → ℤˣ) (i : ι) {a : ι → ℤˣ}
    (ha : deriv i (toReal f) a ≠ 0) (U : Finset ι) :
    fourier (toReal (sect f (nbr f i) a)) U = if U = {i} then deriv i (toReal f) a else 0 := by
  have : toReal (sect f (nbr f i) a) = fun x => deriv i (toReal f) a * chi {i} x :=
    funext (toReal_sect_active f i ha)
  rw [this, fourier_const_mul, fourier_chi]
  by_cases h : U = {i}
  · subst h
    simp
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]

/-- A Fourier coefficient of a section on `|U| = d` exterior signs is constant in the controls. -/
lemma fourier_sect_top (f : (ι → ℤˣ) → ℤˣ) {d : ℕ} (hf : DegLE (toReal f) d) (H : Finset ι)
    (a : ι → ℤˣ) {U : Finset ι} (hU : U.card = d) (hUH : Disjoint U H) :
    fourier (toReal (sect f H a)) U = fourier (toReal f) U := by
  rw [toReal_sect, fourier_comp_glue, Finset.sum_eq_single U]
  · rw [Finset.disjoint_iff_inter_eq_empty.mp hUH, chi_empty, mul_one]
  · intro S hS hSU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have hsub : U ⊆ S := by
      rw [← hS]
      exact Finset.sdiff_subset
    have hlt : U.card < S.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hSU h.symm⟩)
    rw [hf S (by omega), zero_mul]
  · intro h
    exfalso
    apply h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Finset.sdiff_eq_self_iff_disjoint]
    exact hUH

/-- Every section has degree at most `k = d - 1` once some point is active. -/
lemma degLE_sect (f : (ι → ℤˣ) → ℤˣ) {k : ℕ} (hk : 1 ≤ k) (hf : DegLE (toReal f) (k + 1))
    (i : ι) {a₀ : ι → ℤˣ} (ha₀ : deriv i (toReal f) a₀ ≠ 0) (a : ι → ℤˣ) :
    DegLE (toReal (sect f (nbr f i) a)) k := by
  intro U hU
  by_cases hU' : k + 1 < U.card
  · rw [toReal_sect, fourier_comp_glue]
    refine Finset.sum_eq_zero fun S hS => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have : U.card ≤ S.card := by
      rw [← hS]
      exact Finset.card_le_card Finset.sdiff_subset
    rw [hf S (by omega), zero_mul]
  · have hUd : U.card = k + 1 := by omega
    by_cases hUH : Disjoint U (nbr f i)
    · rw [fourier_sect_top f hf _ a hUd hUH]
      have h0 := fourier_sect_active f i ha₀ U
      rw [fourier_sect_top f hf _ a₀ hUd hUH] at h0
      rw [h0, ite_eq_right]
      rintro rfl
      rw [Finset.card_singleton] at hUd
      omega
    · rw [toReal_sect, fourier_comp_glue]
      refine Finset.sum_eq_zero fun S hS => ?_
      exfalso
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      apply hUH
      rw [← hS]
      exact Finset.sdiff_disjoint

/-- On an active point an exterior coordinate does not occur in the section. -/
lemma weight_sect_active (f : (ι → ℤˣ) → ℤˣ) (i : ι) {a : ι → ℤˣ}
    (ha : deriv i (toReal f) a ≠ 0) {y : ι} (hyi : y ≠ i) :
    weight (toReal (sect f (nbr f i) a)) y = 0 := by
  apply weight_of_not_occurs
  rintro ⟨U, hyU, hU⟩
  rw [fourier_sect_active f i ha U] at hU
  split_ifs at hU with h
  · subst h
    exact hyi (Finset.mem_singleton.mp hyU)
  · exact hU rfl

/-- The sections without degree-`k` coefficients. -/
def ZeroTop (f : (ι → ℤˣ) → ℤˣ) (H : Finset ι) (k : ℕ) (a : ι → ℤˣ) : Prop :=
  ∀ U : Finset ι, U.card = k → fourier (toReal (sect f H a)) U = 0

lemma degLE_of_zeroTop {f : (ι → ℤˣ) → ℤˣ} {H : Finset ι} {k : ℕ} {a : ι → ℤˣ}
    (hdeg : DegLE (toReal (sect f H a)) k) (hz : ZeroTop f H k a) :
    DegLE (toReal (sect f H a)) (k - 1) := by
  intro U hU
  by_cases h : U.card = k
  · exact hz U h
  · exact hdeg U (by omega)

lemma zeroTop_of_active (f : (ι → ℤˣ) → ℤˣ) (i : ι) {k : ℕ} (hk : 2 ≤ k) {a : ι → ℤˣ}
    (ha : deriv i (toReal f) a ≠ 0) : ZeroTop f (nbr f i) k a := by
  intro U hU
  rw [fourier_sect_active f i ha U, ite_eq_right]
  rintro rfl
  rw [Finset.card_singleton] at hU
  omega

/-- The exterior variables: relevant variables other than `i` and its neighbors. -/
noncomputable def exterior (f : (ι → ℤˣ) → ℤˣ) (i : ι) : Finset ι := relSet f \ insert i (nbr f i)

lemma card_exterior (f : (ι → ℤˣ) → ℤˣ) {i : ι} (hi : i ∈ relSet f) :
    (exterior f i).card + (nbr f i).card + 1 = (relSet f).card := by
  have hiN : i ∉ nbr f i := fun h => (mem_nbr.mp h).1 rfl
  have hsub : insert i (nbr f i) ⊆ relSet f :=
    Finset.insert_subset hi (nbr_subset_relSet f i)
  have := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_insert_of_notMem hiN] at this
  unfold exterior
  omega

open Classical in
/-- **The ordinary budget** `n ≤ 2 R_k (1 - p₀) + 4 R_{k-1} (p₀ - p)`, in counts of control
points: `act` active points and `ztop ≥ act` zero-top points out of `2^{|ι|}`. -/
theorem ordinary_budget (f : (ι → ℤˣ) → ℤˣ) {k : ℕ} (hk : 2 ≤ k)
    (hf : DegLE (toReal f) (k + 1)) (hmax : (relSet f).card = R (k + 1)) {i : ι}
    (hi : i ∈ relSet f) :
    ((exterior f i).card : ℝ) * 2 ^ Fintype.card ι ≤
      2 * R k * ((2 : ℝ) ^ Fintype.card ι - (univ.filter (ZeroTop f (nbr f i) k)).card) +
      4 * R (k - 1) * (((univ.filter (ZeroTop f (nbr f i) k)).card : ℝ) -
        (univ.filter fun a => deriv i (toReal f) a ≠ 0).card) := by
  set H := nbr f i
  set F := toReal f
  obtain ⟨a₀, ha₀⟩ := (isRel_iff_exists_deriv f i).mp (mem_relSet.mp hi)
  set Y := exterior f i
  have hYH : ∀ y ∈ Y, y ∉ H ∧ y ≠ i ∧ y ∈ relSet f := by
    intro y hy
    simp only [Y, exterior, Finset.mem_sdiff, Finset.mem_insert, not_or] at hy
    exact ⟨hy.2.2, hy.2.1, hy.1⟩
  -- each exterior variable has weight `2^{-d}`
  have hw : ∀ y ∈ Y, weight F y = (1 / 2 : ℝ) ^ (k + 1) := by
    intro y hy
    obtain ⟨_, _, hyrel⟩ := hYH y hy
    rw [weight_of_occurs ((occurs_toReal_iff f y).mpr hyrel),
      localDeg_eq_of_maximizer hf hmax hyrel]
  -- restriction monotonicity summed over the exterior variables
  have hmono : ((Y.card : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) * 2 ^ Fintype.card ι ≤
      ∑ a : ι → ℤˣ, ∑ y ∈ Y, weight (toReal (sect f H a)) y := by
    rw [Finset.sum_comm]
    calc ((Y.card : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) * 2 ^ Fintype.card ι
        = ∑ y ∈ Y, weight F y * 2 ^ Fintype.card ι := by
          rw [Finset.sum_congr rfl fun y hy => by rw [hw y hy], Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ y ∈ Y, ∑ a : ι → ℤˣ, weight (toReal (sect f H a)) y :=
          Finset.sum_le_sum fun y hy => weight_le_avg_restrict F H (hYH y hy).1
  -- the section bounds
  have hsec : ∀ a : ι → ℤˣ, ∑ y ∈ Y, weight (toReal (sect f H a)) y ≤
      (if deriv i F a ≠ 0 then 0 else
        if ZeroTop f H k a then (R (k - 1) : ℝ) / 2 ^ (k - 1) else (R k : ℝ) / 2 ^ k) := by
    intro a
    have hdeg : DegLE (toReal (sect f H a)) k := degLE_sect f (by omega) hf i ha₀ a
    have hpot : ∑ y ∈ Y, weight (toReal (sect f H a)) y ≤ potential (toReal (sect f H a)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun y _ _ => weight_nonneg _ y)
    split_ifs with hact hz
    · rw [Finset.sum_eq_zero fun y hy => weight_sect_active f i hact (hYH y hy).2.1]
    · exact hpot.trans (potential_le_R _ (degLE_of_zeroTop hdeg hz))
    · exact hpot.trans (potential_le_R _ hdeg)
  have hsum := hmono.trans (Finset.sum_le_sum fun a _ => hsec a)
  -- count the three kinds of control points
  set act := (univ.filter fun a => deriv i F a ≠ 0)
  set zt := univ.filter (ZeroTop f H k)
  have hact_zt : act ⊆ zt := by
    intro a ha
    simp only [act, zt, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact zeroTop_of_active f i hk ha
  have hcount : ∑ a : ι → ℤˣ, (if deriv i F a ≠ 0 then (0 : ℝ) else
      if ZeroTop f H k a then (R (k - 1) : ℝ) / 2 ^ (k - 1) else (R k : ℝ) / 2 ^ k) =
      ((zt.card : ℝ) - act.card) * ((R (k - 1) : ℝ) / 2 ^ (k - 1)) +
        ((2 : ℝ) ^ Fintype.card ι - zt.card) * ((R k : ℝ) / 2 ^ k) := by
    have h1 : ∀ a : ι → ℤˣ, (if deriv i F a ≠ 0 then (0 : ℝ) else
        if ZeroTop f H k a then (R (k - 1) : ℝ) / 2 ^ (k - 1) else (R k : ℝ) / 2 ^ k) =
        (if a ∈ zt \ act then (R (k - 1) : ℝ) / 2 ^ (k - 1) else 0) +
        (if a ∈ ztᶜ then (R k : ℝ) / 2 ^ k else 0) := by
      intro a
      by_cases ha : deriv i F a ≠ 0
      · have hz : a ∈ zt := hact_zt (by simp [act, ha])
        simp [ha, act, Finset.mem_sdiff, hz]
      · by_cases hz : ZeroTop f H k a
        · simp [ha, hz, act, zt, Finset.mem_sdiff]
        · simp [ha, hz, act, zt, Finset.mem_sdiff]
    simp_rw [h1]
    have hztle : zt.card ≤ 2 ^ Fintype.card ι := by
      have := Finset.card_le_univ zt
      rwa [card_cube] at this
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.univ_inter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      Finset.card_sdiff_of_subset hact_zt, Finset.card_compl, card_cube,
      Nat.cast_sub (Finset.card_le_card hact_zt), Nat.cast_sub hztle]
    push_cast
    ring
  rw [hcount] at hsum
  have hk1 : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have hk2 : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hpk : (0 : ℝ) < 2 ^ k := by positivity
  have hpk1 : (0 : ℝ) < 2 ^ (k - 1) := by positivity
  have hhalf : (1 / 2 : ℝ) ^ (k + 1) = 1 / 2 ^ (k + 1) := by rw [one_div_pow]
  rw [hhalf] at hsum
  have hP : (0 : ℝ) < 2 ^ (k + 1) := by positivity
  have := mul_le_mul_of_nonneg_left hsum hP.le
  rw [hk1] at this
  field_simp at this
  rw [hk2] at this
  field_simp at this
  nlinarith [this]

end MaximalRelevantVariables
