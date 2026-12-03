module

public import MaximalRelevantVariables.Boolean

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# Claim 2: a small set meeting the top monomials

Join `i, j` if they occur together in a monomial. Every neighborhood of a relevant variable meets
every degree-`d` monomial, and since `∂ᵢ∂ⱼf` is half-integral, nonzero and of degree at most `d - 2`
for an edge `ij`, the degrees satisfy `2^{-d} ∑ᵢ deg(i) ≤ d(d - 1)`.
-/

open Finset

namespace MaximalRelevantVariables

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- The neighbors of `i`: the variables sharing a monomial of `f` with `i`. -/
noncomputable def nbr (f : (ι → ℤˣ) → ℤˣ) (i : ι) : Finset ι :=
  univ.filter fun j => j ≠ i ∧ ∃ S, i ∈ S ∧ j ∈ S ∧ fourier (toReal f) S ≠ 0

lemma mem_nbr {f : (ι → ℤˣ) → ℤˣ} {i j : ι} :
    j ∈ nbr f i ↔ j ≠ i ∧ ∃ S, i ∈ S ∧ j ∈ S ∧ fourier (toReal f) S ≠ 0 := by
  simp [nbr]

lemma nbr_subset_relSet (f : (ι → ℤˣ) → ℤˣ) (i : ι) : nbr f i ⊆ relSet f := by
  intro j hj
  obtain ⟨_, S, _, hjS, hS⟩ := mem_nbr.mp hj
  exact mem_relSet_of_fourier hS hjS

/-- `∂ᵢf` depends only on the neighbors of `i`. -/
lemma deriv_eq_of_eqOn_nbr (f : (ι → ℤˣ) → ℤˣ) (i : ι) {x y : ι → ℤˣ}
    (hxy : ∀ j ∈ nbr f i, x j = y j) : deriv i (toReal f) x = deriv i (toReal f) y := by
  rw [deriv_eq_sum, deriv_eq_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs with hiS
  · ring
  · by_cases hc : fourier (toReal f) (insert i S) = 0
    · rw [hc]
      ring
    · congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjN : j ∈ nbr f i := mem_nbr.mpr
        ⟨fun h => hiS (h ▸ hj), insert i S, Finset.mem_insert_self i S,
          Finset.mem_insert_of_mem hj, hc⟩
      rw [hxy j hjN]

/-- On a point where `∂ᵢf = a = ±1`, Booleanity forces `f = a xᵢ`. -/
lemma toReal_eq_of_deriv (f : (ι → ℤˣ) → ℤˣ) (i : ι) (x : ι → ℤˣ)
    (h : deriv i (toReal f) x ≠ 0) :
    toReal f x = deriv i (toReal f) x * sgn (x i) := by
  have hne := (deriv_toReal_ne_zero_iff f i x).mp h
  have hopp : sgn (f (Function.update x i (-1))) = -sgn (f (Function.update x i 1)) :=
    sgn_eq_neg_of_ne hne
  rw [deriv_toReal, hopp]
  rcases Int.units_eq_one_or (x i) with hxi | hxi
  · have hx : Function.update x i 1 = x := by rw [← hxi, Function.update_eq_self]
    have hfx : toReal f x = sgn (f (Function.update x i 1)) := by rw [hx]; rfl
    rw [hfx, hxi, sgn_one]
    ring
  · have hx : Function.update x i (-1) = x := by rw [← hxi, Function.update_eq_self]
    have hfx : toReal f x = sgn (f (Function.update x i (-1))) := by rw [hx]; rfl
    rw [hfx, hopp, hxi, sgn_neg, sgn_one]
    ring

/-- **Claim 2, first part.** For `d ≥ 2`, the neighborhood of a relevant variable meets every
degree-`d` monomial. -/
theorem nbr_inter_nonempty (f : (ι → ℤˣ) → ℤˣ) {d : ℕ} (hd : 2 ≤ d)
    (hf : DegLE (toReal f) d) {i : ι} (hi : IsRel f i) {T : Finset ι}
    (hT : fourier (toReal f) T ≠ 0) (hTd : T.card = d) : (T ∩ nbr f i).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  by_cases hiT : i ∈ T
  · obtain ⟨j, hjT, hji⟩ : ∃ j ∈ T, j ≠ i := by
      by_contra h
      push Not at h
      have : T ⊆ {i} := fun j hj => Finset.mem_singleton.mpr (h j hj)
      have := Finset.card_le_card this
      rw [Finset.card_singleton] at this
      omega
    have hjN : j ∈ nbr f i := mem_nbr.mpr ⟨hji, T, hiT, hjT, hT⟩
    have : j ∈ T ∩ nbr f i := Finset.mem_inter.mpr ⟨hjT, hjN⟩
    rw [hempty] at this
    simp at this
  · obtain ⟨x₀, hx₀⟩ := (isRel_iff_exists_deriv f i).mp hi
    have hiN : i ∉ nbr f i := fun h => (mem_nbr.mp h).1 rfl
    have hglue : ∀ y, toReal f (glue (nbr f i) x₀ y) =
        deriv i (toReal f) x₀ * chi {i} y := by
      intro y
      have hagree : ∀ j ∈ nbr f i, glue (nbr f i) x₀ y j = x₀ j := by
        intro j hj
        simp [glue, hj]
      have hder : deriv i (toReal f) (glue (nbr f i) x₀ y) = deriv i (toReal f) x₀ :=
        deriv_eq_of_eqOn_nbr f i hagree
      have hne : deriv i (toReal f) (glue (nbr f i) x₀ y) ≠ 0 := by rw [hder]; exact hx₀
      rw [toReal_eq_of_deriv f i _ hne, hder, chi_singleton]
      have hgi : glue (nbr f i) x₀ y i = y i := by simp [glue, hiN]
      rw [hgi]
    have h1 : fourier (fun y => toReal f (glue (nbr f i) x₀ y)) T = 0 := by
      have : (fun y => toReal f (glue (nbr f i) x₀ y)) =
          fun y => deriv i (toReal f) x₀ * chi {i} y := funext hglue
      rw [this, fourier_const_mul, fourier_chi, ite_eq_right, mul_zero]
      rintro rfl
      rw [Finset.card_singleton] at hTd
      omega
    have h2 : fourier (fun y => toReal f (glue (nbr f i) x₀ y)) T = fourier (toReal f) T := by
      rw [fourier_comp_glue, Finset.sum_eq_single T]
      · rw [hempty, chi_empty, mul_one]
      · intro S hS hST
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        have hsub : T ⊆ S := by
          rw [← hS]
          exact Finset.sdiff_subset
        have hlt : T.card < S.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hST h.symm⟩)
        rw [hf S (by omega), zero_mul]
      · intro h
        exfalso
        apply h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_iff_inter_eq_empty]
        exact hempty
    exact hT (h2 ▸ h1)

/-! ### Second derivatives -/

lemma fourier_deriv_deriv (i j : ι) (φ : (ι → ℤˣ) → ℝ) (S : Finset ι) :
    fourier (deriv j (deriv i φ)) S =
      if j ∈ S then 0 else if i ∈ insert j S then 0 else fourier φ (insert i (insert j S)) := by
  rw [fourier_deriv, fourier_deriv]

lemma sum_sq_deriv_deriv (f : (ι → ℤˣ) → ℤˣ) {i j : ι} (hij : i ≠ j) :
    ∑ x, deriv j (deriv i (toReal f)) x ^ 2 =
      (2 : ℝ) ^ Fintype.card ι * ∑ U : Finset ι,
        (if i ∈ U then (if j ∈ U then fourier (toReal f) U ^ 2 else 0) else 0) := by
  rw [sum_sq_deriv]
  congr 1
  rw [sum_ite_mem_eq i]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [fourier_deriv]
  by_cases hiT : i ∈ T
  · simp [hiT]
  · have hjiT : j ∈ insert i T ↔ j ∈ T := by
      rw [Finset.mem_insert]
      exact ⟨fun h => h.resolve_left (Ne.symm hij), Or.inr⟩
    by_cases hjT : j ∈ T
    · simp [hiT, hjT]
    · simp [hiT, hjT, hjiT]

lemma sq_deriv_deriv_ge (f : (ι → ℤˣ) → ℤˣ) (i j : ι) (x : ι → ℤˣ)
    (h : deriv j (deriv i (toReal f)) x ≠ 0) : 1 / 4 ≤ deriv j (deriv i (toReal f)) x ^ 2 := by
  have hdef : deriv j (deriv i (toReal f)) x =
      (deriv i (toReal f) (Function.update x j 1) -
        deriv i (toReal f) (Function.update x j (-1))) / 2 := rfl
  rw [hdef] at h ⊢
  rcases deriv_toReal_cases f i (Function.update x j 1) with ha | ha | ha <;>
    rcases deriv_toReal_cases f i (Function.update x j (-1)) with hb | hb | hb <;>
    rw [ha, hb] at h ⊢ <;> (try norm_num at h) <;> (try norm_num)

/-- For an edge `ij`, `‖∂ⱼ∂ᵢf‖² ≥ 2^{-d}`. -/
lemma edge_weight_ge (f : (ι → ℤˣ) → ℤˣ) {d : ℕ} (hd : 2 ≤ d) (hf : DegLE (toReal f) d)
    {i j : ι} (hj : j ∈ nbr f i) :
    1 ≤ (2 : ℝ) ^ d * ∑ U : Finset ι,
      (if i ∈ U then (if j ∈ U then fourier (toReal f) U ^ 2 else 0) else 0) := by
  obtain ⟨hji, S, hiS, hjS, hS⟩ := mem_nbr.mp hj
  set D := deriv j (deriv i (toReal f)) with hD
  have hdeg : DegLE D (d - 2) := ((hf.deriv i).deriv j).mono (by omega)
  have hne : ∃ x, D x ≠ 0 := by
    apply exists_ne_zero_of_fourier_ne_zero (S := (S.erase i).erase j)
    rw [hD, fourier_deriv_deriv]
    have h1 : j ∉ (S.erase i).erase j := Finset.notMem_erase j _
    have h2 : i ∉ insert j ((S.erase i).erase j) := by
      rw [Finset.mem_insert]
      rintro (h | h)
      · exact hji h.symm
      · exact Finset.notMem_erase i S (Finset.mem_of_mem_erase h)
    have h3 : insert i (insert j ((S.erase i).erase j)) = S := by
      rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hji, hjS⟩), Finset.insert_erase hiS]
    rw [ite_eq_right h1, ite_eq_right h2, h3]
    exact hS
  obtain ⟨x₀, hx₀⟩ := hne
  have hsupp := card_support_ge hdeg hx₀
  have hsum := sum_sq_deriv_deriv f (Ne.symm hji)
  have hlow : ((univ.filter fun x => D x ≠ 0).card : ℝ) / 4 ≤ ∑ x, D x ^ 2 := by
    calc ((univ.filter fun x => D x ≠ 0).card : ℝ) / 4
        = ∑ x ∈ univ.filter (fun x => D x ≠ 0), (1 / 4 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ x ∈ univ.filter (fun x => D x ≠ 0), D x ^ 2 := by
          refine Finset.sum_le_sum fun x hx => ?_
          exact sq_deriv_deriv_ge f i j x (Finset.mem_filter.mp hx).2
      _ ≤ ∑ x, D x ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun x _ _ => sq_nonneg _)
  have hsupp' : ((2 : ℝ) ^ Fintype.card ι) ≤
      (2 : ℝ) ^ (d - 2) * ((univ.filter fun x => D x ≠ 0).card : ℝ) := by
    exact_mod_cast hsupp
  rw [hsum] at hlow
  have hpow : (2 : ℝ) ^ d = 4 * 2 ^ (d - 2) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
    congr 1
    omega
  have hpos := two_pow_card_pos (ι := ι)
  have hpos2 : (0 : ℝ) < 2 ^ (d - 2) := by positivity
  rw [hpow]
  nlinarith

lemma sum_offDiag_card (g : Finset ι → ℝ) :
    ∑ i, ∑ j ∈ univ.erase i, ∑ U : Finset ι, (if i ∈ U then (if j ∈ U then g U else 0) else 0) =
      ∑ U : Finset ι, ((U.card : ℝ) * (U.card - 1)) * g U := by
  have hin : ∀ (U : Finset ι) (i : ι), ∑ j ∈ univ.erase i,
      (if i ∈ U then (if j ∈ U then g U else 0) else 0) =
        if i ∈ U then ((U.card : ℝ) - 1) * g U else 0 := by
    intro U i
    split_ifs with hi
    · rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
      have hinter : univ.erase i ∩ U = U.erase i := by
        ext j
        simp
      rw [hinter, Finset.card_erase_of_mem hi]
      have : 1 ≤ U.card := Finset.card_pos.mpr ⟨i, hi⟩
      push_cast [this]
      ring
    · simp
  calc ∑ i, ∑ j ∈ univ.erase i, ∑ U : Finset ι, (if i ∈ U then (if j ∈ U then g U else 0) else 0)
      = ∑ i, ∑ U : Finset ι, ∑ j ∈ univ.erase i,
          (if i ∈ U then (if j ∈ U then g U else 0) else 0) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ U : Finset ι, ∑ i, ∑ j ∈ univ.erase i,
          (if i ∈ U then (if j ∈ U then g U else 0) else 0) := Finset.sum_comm
    _ = ∑ U : Finset ι, ∑ i, (if i ∈ U then ((U.card : ℝ) - 1) * g U else 0) :=
        Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun i _ => hin U i
    _ = ∑ U : Finset ι, ((U.card : ℝ) * (U.card - 1)) * g U := by
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        ring

/-- **Claim 2, second part.** `2^{-d} ∑ᵢ deg(i) ≤ d(d - 1)`. -/
theorem sum_card_nbr_le (f : (ι → ℤˣ) → ℤˣ) {d : ℕ} (hd : 2 ≤ d) (hf : DegLE (toReal f) d) :
    ((∑ i, (nbr f i).card : ℕ) : ℝ) ≤ (2 : ℝ) ^ d * (d * (d - 1)) := by
  set g : Finset ι → ℝ := fun U => fourier (toReal f) U ^ 2 with hg
  set w : ι → ι → ℝ := fun i j =>
    ∑ U : Finset ι, (if i ∈ U then (if j ∈ U then g U else 0) else 0) with hw
  have hw_nonneg : ∀ i j, 0 ≤ w i j := fun i j =>
    Finset.sum_nonneg fun U _ => by
      simp only [hg]
      split_ifs <;> positivity
  have hstep : ∀ i, ((nbr f i).card : ℝ) ≤ (2 : ℝ) ^ d * ∑ j ∈ univ.erase i, w i j := by
    intro i
    calc ((nbr f i).card : ℝ) = ∑ j ∈ nbr f i, (1 : ℝ) := by simp
      _ ≤ ∑ j ∈ nbr f i, (2 : ℝ) ^ d * w i j :=
          Finset.sum_le_sum fun j hj => edge_weight_ge f hd hf hj
      _ = (2 : ℝ) ^ d * ∑ j ∈ nbr f i, w i j := by rw [Finset.mul_sum]
      _ ≤ (2 : ℝ) ^ d * ∑ j ∈ univ.erase i, w i j := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro j hj
            exact Finset.mem_erase.mpr ⟨(mem_nbr.mp hj).1, Finset.mem_univ j⟩
          · intro j _ _
            exact hw_nonneg i j
  have htotal : ∑ i, ∑ j ∈ univ.erase i, w i j ≤ d * (d - 1) := by
    simp only [hw]
    rw [sum_offDiag_card]
    calc ∑ U : Finset ι, ((U.card : ℝ) * (U.card - 1)) * g U
        ≤ ∑ U : Finset ι, ((d : ℝ) * (d - 1)) * g U := by
          refine Finset.sum_le_sum fun U _ => ?_
          by_cases hU : fourier (toReal f) U = 0
          · simp [hg, hU]
          · have hUd : U.card ≤ d := fourier_toReal_eq_zero_of_card hf hU
            have hgU : 0 ≤ g U := by simp only [hg]; positivity
            have h1 : (U.card : ℝ) ≤ d := by exact_mod_cast hUd
            have h0 : (0 : ℝ) ≤ U.card := by positivity
            have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
            have : (U.card : ℝ) * (U.card - 1) ≤ d * (d - 1) := by nlinarith
            exact mul_le_mul_of_nonneg_right this hgU
      _ = (d : ℝ) * (d - 1) := by
          rw [← Finset.mul_sum]
          simp only [hg]
          rw [sum_sq_fourier_toReal, mul_one]
  push_cast
  calc ∑ i, ((nbr f i).card : ℝ) ≤ ∑ i, (2 : ℝ) ^ d * ∑ j ∈ univ.erase i, w i j :=
        Finset.sum_le_sum fun i _ => hstep i
    _ = (2 : ℝ) ^ d * ∑ i, ∑ j ∈ univ.erase i, w i j := by rw [Finset.mul_sum]
    _ ≤ (2 : ℝ) ^ d * (d * (d - 1)) :=
        mul_le_mul_of_nonneg_left htotal (by positivity)

end MaximalRelevantVariables
