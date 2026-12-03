module

public import MaximalRelevantVariables.Boolean

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# Local degrees, the potential and restriction monotonicity

The local degree `d_y` of `y` is the largest size of a nonzero Fourier mask containing `y`; its
weight is `2^{-d_y}`, and zero when `y` is absent. Restricting other coordinates uniformly can only
increase a coordinate's expected weight (Part II, page 6): if `y` survives both branches of a
single restriction its local degree does not rise, and if it survives just one branch its local
degree drops by one there.
-/

open Finset

namespace MaximalRelevantVariables

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- The local degree of `y`: the largest size of a nonzero Fourier mask containing `y`. -/
noncomputable def localDeg (φ : (ι → ℤˣ) → ℝ) (y : ι) : ℕ :=
  (univ.filter fun S : Finset ι => y ∈ S ∧ fourier φ S ≠ 0).sup Finset.card

/-- `y` occurs in a nonzero Fourier mask. -/
def Occurs (φ : (ι → ℤˣ) → ℝ) (y : ι) : Prop := ∃ S, y ∈ S ∧ fourier φ S ≠ 0

open Classical in
/-- The weight `2^{-d_y}` of an occurring coordinate, and `0` otherwise. -/
noncomputable def weight (φ : (ι → ℤˣ) → ℝ) (y : ι) : ℝ :=
  if Occurs φ y then (1 / 2 : ℝ) ^ localDeg φ y else 0

lemma le_localDeg {φ : (ι → ℤˣ) → ℝ} {y : ι} {S : Finset ι} (hy : y ∈ S)
    (hS : fourier φ S ≠ 0) : S.card ≤ localDeg φ y := by
  classical
  unfold localDeg
  exact Finset.le_sup (f := Finset.card) (by simp [hy, hS])

lemma localDeg_le {φ : (ι → ℤˣ) → ℝ} {y : ι} {m : ℕ}
    (h : ∀ S, y ∈ S → fourier φ S ≠ 0 → S.card ≤ m) : localDeg φ y ≤ m := by
  classical
  unfold localDeg
  refine Finset.sup_le fun S hS => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
  exact h S hS.1 hS.2

lemma exists_localDeg_eq {φ : (ι → ℤˣ) → ℝ} {y : ι} (hy : Occurs φ y) :
    ∃ S, y ∈ S ∧ fourier φ S ≠ 0 ∧ S.card = localDeg φ y := by
  classical
  obtain ⟨T, hyT, hT⟩ := hy
  have hne : (univ.filter fun S : Finset ι => y ∈ S ∧ fourier φ S ≠ 0).Nonempty :=
    ⟨T, by simp [hyT, hT]⟩
  obtain ⟨S, hS, hSeq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
  exact ⟨S, hS.1, hS.2, by unfold localDeg; rw [hSeq]⟩

lemma localDeg_le_of_degLE {φ : (ι → ℤˣ) → ℝ} {d : ℕ} (hφ : DegLE φ d) (y : ι) :
    localDeg φ y ≤ d :=
  localDeg_le fun S _ hS => by
    by_contra h
    exact hS (hφ S (not_le.mp h))

lemma weight_nonneg (φ : (ι → ℤˣ) → ℝ) (y : ι) : 0 ≤ weight φ y := by
  unfold weight
  split_ifs <;> positivity

lemma weight_of_occurs {φ : (ι → ℤˣ) → ℝ} {y : ι} (hy : Occurs φ y) :
    weight φ y = (1 / 2 : ℝ) ^ localDeg φ y := by
  simp [weight, hy]

lemma weight_of_not_occurs {φ : (ι → ℤˣ) → ℝ} {y : ι} (hy : ¬ Occurs φ y) : weight φ y = 0 := by
  simp [weight, hy]

lemma occurs_toReal_iff (f : (ι → ℤˣ) → ℤˣ) (y : ι) : Occurs (toReal f) y ↔ y ∈ relSet f := by
  rw [mem_relSet, isRel_iff_fourier]
  rfl

/-! ### Restricting one coordinate -/

/-- Fix the coordinate `j` to the sign `v`. -/
def fix1 (φ : (ι → ℤˣ) → ℝ) (j : ι) (v : ℤˣ) : (ι → ℤˣ) → ℝ := fun x => φ (Function.update x j v)

lemma fix1_eq_glue (φ : (ι → ℤˣ) → ℝ) (j : ι) (v : ℤˣ) :
    fix1 φ j v = fun x => φ (glue {j} (fun _ => v) x) := by
  funext x
  simp only [fix1]
  congr 1
  funext i
  by_cases h : i = j
  · subst h
    simp [glue]
  · simp [glue, h]

lemma fourier_fix1 (φ : (ι → ℤˣ) → ℝ) (j : ι) (v : ℤˣ) (S : Finset ι) :
    fourier (fix1 φ j v) S =
      if j ∈ S then 0 else fourier φ S + sgn v * fourier φ (insert j S) := by
  rw [fix1_eq_glue, fourier_comp_glue]
  by_cases hjS : j ∈ S
  · rw [ite_eq_left hjS]
    refine Finset.sum_eq_zero fun T hT => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    exfalso
    rw [← hT] at hjS
    simp at hjS
  · rw [ite_eq_right hjS]
    have hfilt : univ.filter (fun T : Finset ι => T \ {j} = S) = {S, insert j S} := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro h
        by_cases hjT : j ∈ T
        · right
          rw [← h, Finset.sdiff_singleton_eq_erase, Finset.insert_erase hjT]
        · left
          rw [← h, Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hjT]
      · rintro (rfl | rfl)
        · rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hjS]
        · rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hjS]
    rw [hfilt, Finset.sum_pair (Finset.ne_insert_of_notMem S S hjS)]
    have h1 : S ∩ {j} = ∅ := by
      ext i
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
        not_and]
      rintro hi rfl
      exact hjS hi
    have h2 : insert j S ∩ {j} = {j} := by
      ext i
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨Or.inl h, h⟩
    rw [h1, h2, chi_empty, chi_singleton]
    ring

lemma occurs_fix1_imp {φ : (ι → ℤˣ) → ℝ} {j y : ι} {v : ℤˣ} (hy : Occurs (fix1 φ j v) y) :
    Occurs φ y := by
  obtain ⟨S, hyS, hS⟩ := hy
  rw [fourier_fix1] at hS
  split_ifs at hS with hjS
  · exact absurd rfl hS
  · by_cases h0 : fourier φ S = 0
    · rw [h0, zero_add] at hS
      exact ⟨insert j S, Finset.mem_insert_of_mem hyS, fun h => hS (by rw [h, mul_zero])⟩
    · exact ⟨S, hyS, h0⟩

lemma localDeg_fix1_le (φ : (ι → ℤˣ) → ℝ) (j y : ι) (v : ℤˣ) :
    localDeg (fix1 φ j v) y ≤ localDeg φ y := by
  refine localDeg_le fun S hyS hS => ?_
  rw [fourier_fix1] at hS
  split_ifs at hS with hjS
  · exact absurd rfl hS
  · by_cases h0 : fourier φ S = 0
    · rw [h0, zero_add] at hS
      have h1 : fourier φ (insert j S) ≠ 0 := fun h => hS (by rw [h, mul_zero])
      have := le_localDeg (Finset.mem_insert_of_mem hyS) h1
      rw [Finset.card_insert_of_notMem hjS] at this
      omega
    · exact le_localDeg hyS h0

/-- **Single restriction.** The weight of `y ≠ j` is at most its average over the two
restrictions of `j`. -/
theorem weight_le_avg_fix1 (φ : (ι → ℤˣ) → ℝ) {j y : ι} (hjy : j ≠ y) :
    weight φ y ≤ (weight (fix1 φ j 1) y + weight (fix1 φ j (-1)) y) / 2 := by
  by_cases hy : Occurs φ y
  swap
  · rw [weight_of_not_occurs hy]
    have := weight_nonneg (fix1 φ j 1) y
    have := weight_nonneg (fix1 φ j (-1)) y
    linarith
  rw [weight_of_occurs hy]
  have hhalf : ∀ m n : ℕ, m ≤ n → (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ m := fun m n h =>
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  by_cases hp : Occurs (fix1 φ j 1) y <;> by_cases hm : Occurs (fix1 φ j (-1)) y
  · rw [weight_of_occurs hp, weight_of_occurs hm]
    have h1 := hhalf _ _ (localDeg_fix1_le φ j y 1)
    have h2 := hhalf _ _ (localDeg_fix1_le φ j y (-1))
    linarith
  · -- `y` survives only on `xⱼ = 1`: there its local degree drops by one
    rw [weight_of_occurs hp, weight_of_not_occurs hm]
    have hdrop : localDeg (fix1 φ j 1) y + 1 ≤ localDeg φ y := by
      obtain ⟨S, hyS, hS, hcard⟩ := exists_localDeg_eq hp
      rw [fourier_fix1] at hS
      split_ifs at hS with hjS
      · exact absurd rfl hS
      · have hmS : fourier (fix1 φ j (-1)) S = 0 := by
          by_contra h
          exact hm ⟨S, hyS, h⟩
        rw [fourier_fix1, ite_eq_right hjS, sgn_neg, sgn_one] at hmS
        have hins : fourier φ (insert j S) ≠ 0 := by
          intro h
          rw [h] at hS hmS
          simp at hS hmS
          exact hS hmS
        have := le_localDeg (Finset.mem_insert_of_mem hyS) hins
        rw [Finset.card_insert_of_notMem hjS] at this
        omega
    have h1 := hhalf _ _ hdrop
    rw [pow_succ] at h1
    linarith
  · rw [weight_of_not_occurs hp, weight_of_occurs hm]
    have hdrop : localDeg (fix1 φ j (-1)) y + 1 ≤ localDeg φ y := by
      obtain ⟨S, hyS, hS, hcard⟩ := exists_localDeg_eq hm
      rw [fourier_fix1] at hS
      split_ifs at hS with hjS
      · exact absurd rfl hS
      · have hpS : fourier (fix1 φ j 1) S = 0 := by
          by_contra h
          exact hp ⟨S, hyS, h⟩
        rw [fourier_fix1, ite_eq_right hjS, sgn_one] at hpS
        rw [sgn_neg, sgn_one] at hS
        have hins : fourier φ (insert j S) ≠ 0 := by
          intro h
          rw [h] at hS hpS
          simp at hS hpS
          exact hS hpS
        have := le_localDeg (Finset.mem_insert_of_mem hyS) hins
        rw [Finset.card_insert_of_notMem hjS] at this
        omega
    have h1 := hhalf _ _ hdrop
    rw [pow_succ] at h1
    linarith
  · exfalso
    -- `y` cannot disappear on both restrictions
    obtain ⟨S, hyS, hS⟩ := hy
    by_cases hjS : j ∈ S
    · have hS' : fourier (fix1 φ j 1) (S.erase j) ≠ 0 ∨
          fourier (fix1 φ j (-1)) (S.erase j) ≠ 0 := by
        by_contra hc
        push Not at hc
        rw [fourier_fix1, ite_eq_right (Finset.notMem_erase j S), Finset.insert_erase hjS,
          sgn_one] at hc
        rw [fourier_fix1, ite_eq_right (Finset.notMem_erase j S), Finset.insert_erase hjS, sgn_neg,
          sgn_one] at hc
        apply hS
        linarith [hc.1, hc.2]
      rcases hS' with h | h
      · exact hp ⟨S.erase j, Finset.mem_erase.mpr ⟨hjy.symm, hyS⟩, h⟩
      · exact hm ⟨S.erase j, Finset.mem_erase.mpr ⟨hjy.symm, hyS⟩, h⟩
    · have hS' : fourier (fix1 φ j 1) S ≠ 0 ∨ fourier (fix1 φ j (-1)) S ≠ 0 := by
        by_contra hc
        push Not at hc
        rw [fourier_fix1, ite_eq_right hjS, sgn_one] at hc
        rw [fourier_fix1, ite_eq_right hjS, sgn_neg, sgn_one] at hc
        apply hS
        linarith [hc.1, hc.2]
      rcases hS' with h | h
      · exact hp ⟨S, hyS, h⟩
      · exact hm ⟨S, hyS, h⟩

/-! ### Restricting a set of coordinates -/

lemma glue_insert (A : Finset ι) (j : ι) (a x : ι → ℤˣ) :
    glue (insert j A) a x = Function.update (glue A a x) j (a j) := by
  funext i
  by_cases hij : i = j
  · subst hij
    simp [glue]
  · rw [Function.update_of_ne hij]
    simp [glue, hij]

lemma glue_insert_eq (A : Finset ι) (j : ι) (a x : ι → ℤˣ) (hj : j ∉ A) :
    glue A a (Function.update x j (a j)) = glue (insert j A) a x := by
  funext i
  by_cases hij : i = j
  · subst hij
    simp [glue, hj]
  · simp [glue, hij]

lemma glue_flip_of_notMem (A : Finset ι) {j : ι} (hj : j ∉ A) (a x : ι → ℤˣ) :
    glue A (flip j a) x = glue A a x := by
  funext i
  by_cases hi : i ∈ A
  · have hij : i ≠ j := fun h => hj (h ▸ hi)
    simp [glue, hi, flip, Function.update_of_ne hij]
  · simp [glue, hi]

/-- **Restriction monotonicity.** For `y ∉ A`, the weight of `y` is at most its average weight over
the uniformly random restrictions of the coordinates in `A`. -/
theorem weight_le_avg_restrict (φ : (ι → ℤˣ) → ℝ) (A : Finset ι) {y : ι} (hy : y ∉ A) :
    weight φ y * 2 ^ Fintype.card ι ≤ ∑ a : ι → ℤˣ, weight (fun x => φ (glue A a x)) y := by
  induction A using Finset.induction_on with
  | empty =>
    have hg : ∀ a x : ι → ℤˣ, glue ∅ a x = x := fun a x => by
      funext i
      simp [glue]
    simp only [hg, Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul]
    push_cast
    rw [mul_comm]
  | insert j A hjA ih =>
    have hyA : y ∉ A := fun h => hy (Finset.mem_insert_of_mem h)
    have hjy : j ≠ y := fun h => hy (h ▸ Finset.mem_insert_self j A)
    refine (ih hyA).trans ?_
    -- each restriction of `A` splits into the two restrictions of `j`
    have hstep : ∀ a : ι → ℤˣ, weight (fun x => φ (glue A a x)) y ≤
        (weight (fun x => φ (glue (insert j A) a x)) y +
          weight (fun x => φ (glue (insert j A) (flip j a) x)) y) / 2 := by
      intro a
      have h := weight_le_avg_fix1 (fun x => φ (glue A a x)) hjy
      have e1 : fix1 (fun x => φ (glue A a x)) j (a j) =
          fun x => φ (glue (insert j A) a x) := by
        funext x
        simp only [fix1]
        rw [glue_insert_eq A j a x hjA]
      have e2 : fix1 (fun x => φ (glue A a x)) j (-a j) =
          fun x => φ (glue (insert j A) (flip j a) x) := by
        funext x
        simp only [fix1]
        rw [← glue_flip_of_notMem A hjA a, show -a j = flip j a j by simp [flip],
          glue_insert_eq A j (flip j a) x hjA]
      rcases Int.units_eq_one_or (a j) with haj | haj
      · rw [haj] at e1 e2
        rw [e1, e2] at h
        exact h
      · rw [haj] at e1 e2
        rw [neg_neg] at e2
        rw [e1, e2] at h
        linarith
    calc ∑ a : ι → ℤˣ, weight (fun x => φ (glue A a x)) y
        ≤ ∑ a : ι → ℤˣ, (weight (fun x => φ (glue (insert j A) a x)) y +
            weight (fun x => φ (glue (insert j A) (flip j a) x)) y) / 2 :=
          Finset.sum_le_sum fun a _ => hstep a
      _ = ∑ a : ι → ℤˣ, weight (fun x => φ (glue (insert j A) a x)) y := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
          have := (flipEquiv j).sum_comp (fun a => weight (fun x => φ (glue (insert j A) a x)) y)
          simp only [flipEquiv, Equiv.coe_fn_mk] at this
          rw [this]
          ring

end MaximalRelevantVariables
