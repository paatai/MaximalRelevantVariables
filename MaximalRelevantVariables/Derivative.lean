module

public import MaximalRelevantVariables.Fourier

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# Restrictions, derivatives and the minimum-support bound

`glue A a y` keeps the coordinates of `a` on `A` and those of `y` elsewhere. The sign derivative
is `∂ᵢφ(x) = (φ(x|xᵢ=1) - φ(x|xᵢ=-1))/2`. A nonzero function of degree at most `k` is nonzero on
at least a `2⁻ᵏ` fraction of the cube (page 1 of the paper: fix everything outside a highest
monomial).
-/

open Finset

namespace MaximalRelevantVariables

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Restrictions -/

/-- The point equal to `a` on `A` and to `y` off `A`. -/
def glue (A : Finset ι) (a y : ι → ℤˣ) : ι → ℤˣ := fun j => if j ∈ A then a j else y j

lemma chi_glue (S A : Finset ι) (a y : ι → ℤˣ) :
    chi S (glue A a y) = chi (S ∩ A) a * chi (S \ A) y := by
  rw [chi_eq_prod_ite, chi_eq_prod_ite, chi_eq_prod_ite, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hS : i ∈ S <;> by_cases hA : i ∈ A <;> simp [glue, hS, hA]

/-- Fourier coefficients of a restriction. -/
theorem fourier_comp_glue (φ : (ι → ℤˣ) → ℝ) (A : Finset ι) (a : ι → ℤˣ) (U : Finset ι) :
    fourier (fun y => φ (glue A a y)) U =
      ∑ S ∈ univ.filter (fun S => S \ A = U), fourier φ S * chi (S ∩ A) a := by
  have hexp : (fun y => φ (glue A a y)) =
      fun y => ∑ S : Finset ι, (fourier φ S * chi (S ∩ A) a) * chi (S \ A) y := by
    funext y
    rw [fourier_expansion φ]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [chi_glue]
    ring
  rw [hexp, fourier_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fourier_const_mul, fourier_chi]
  split_ifs <;> ring

lemma sdiff_compl_eq_inter (S T : Finset ι) : S \ Tᶜ = S ∩ T := by
  ext i
  simp

/-! ### Derivatives -/

/-- The sign derivative `∂ᵢφ`. -/
noncomputable def deriv (i : ι) (φ : (ι → ℤˣ) → ℝ) (x : ι → ℤˣ) : ℝ :=
  (φ (Function.update x i 1) - φ (Function.update x i (-1))) / 2

/-- Sums over sets containing `i` can be reindexed by sets avoiding `i`. -/
lemma sum_ite_mem_eq (i : ι) (g : Finset ι → ℝ) :
    ∑ T : Finset ι, (if i ∈ T then g T else 0) =
      ∑ S : Finset ι, (if i ∈ S then 0 else g (insert i S)) := by
  rw [← Finset.sum_filter, Finset.sum_ite, Finset.sum_const_zero, zero_add]
  symm
  refine Finset.sum_nbij' (fun S => insert i S) (fun T => T.erase i) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp
  · intro T hT
    simp
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact Finset.erase_insert hS
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    exact Finset.insert_erase hT
  · intro S _
    rfl

theorem deriv_eq_sum (i : ι) (φ : (ι → ℤˣ) → ℝ) (x : ι → ℤˣ) :
    deriv i φ x = ∑ S : Finset ι, (if i ∈ S then 0 else fourier φ (insert i S)) * chi S x := by
  have h1 : deriv i φ x =
      ∑ T : Finset ι, (if i ∈ T then fourier φ T * chi (T.erase i) x else 0) := by
    rw [deriv, fourier_expansion φ (Function.update x i 1),
      fourier_expansion φ (Function.update x i (-1)), ← Finset.sum_sub_distrib,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun T _ => ?_
    split_ifs with hT
    · rw [chi_update_of_mem hT, chi_update_of_mem hT]
      simp only [sgn_one, sgn_neg]
      ring
    · rw [chi_update_of_notMem hT, chi_update_of_notMem hT]
      ring
  rw [h1, sum_ite_mem_eq]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs with hS
  · ring
  · rw [Finset.erase_insert hS]

theorem fourier_deriv (i : ι) (φ : (ι → ℤˣ) → ℝ) (S : Finset ι) :
    fourier (deriv i φ) S = if i ∈ S then 0 else fourier φ (insert i S) :=
  fourier_of_eq_sum (deriv_eq_sum i φ) S

lemma DegLE.deriv {φ : (ι → ℤˣ) → ℝ} {k : ℕ} (h : DegLE φ k) (i : ι) :
    DegLE (deriv i φ) (k - 1) := by
  intro S hS
  rw [fourier_deriv]
  split_ifs with hi
  · rfl
  · apply h
    rw [Finset.card_insert_of_notMem hi]
    omega

/-- Parseval for a derivative: `‖∂ᵢφ‖² = ∑_{T ∋ i} φ̂(T)²`. -/
theorem sum_sq_deriv (i : ι) (φ : (ι → ℤˣ) → ℝ) :
    ∑ x, deriv i φ x ^ 2 =
      (2 : ℝ) ^ Fintype.card ι * ∑ T : Finset ι, (if i ∈ T then fourier φ T ^ 2 else 0) := by
  rw [sum_sq_eq, sum_ite_mem_eq]
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fourier_deriv]
  split_ifs <;> ring

lemma exists_deriv_ne_zero_iff (i : ι) (φ : (ι → ℤˣ) → ℝ) :
    (∃ x, deriv i φ x ≠ 0) ↔ ∃ T, i ∈ T ∧ fourier φ T ≠ 0 := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨S, hS⟩ := exists_fourier_ne_zero hx
    rw [fourier_deriv] at hS
    split_ifs at hS with hi
    · exact absurd rfl hS
    · exact ⟨insert i S, Finset.mem_insert_self i S, hS⟩
  · rintro ⟨T, hiT, hT⟩
    apply exists_ne_zero_of_fourier_ne_zero (S := T.erase i)
    simp [fourier_deriv, Finset.insert_erase hiT, hT]

/-! ### The minimum-support bound -/

/-- A nonzero function of degree at most `k` on `n` signs is nonzero at `2ⁿ⁻ᵏ` or more points. -/
theorem card_support_ge {φ : (ι → ℤˣ) → ℝ} {k : ℕ} (hφ : DegLE φ k) {x₀ : ι → ℤˣ}
    (hx₀ : φ x₀ ≠ 0) :
    2 ^ Fintype.card ι ≤ 2 ^ k * (univ.filter fun x => φ x ≠ 0).card := by
  obtain ⟨S₀, hS₀⟩ := exists_fourier_ne_zero hx₀
  have hne : (univ.filter fun S : Finset ι => fourier φ S ≠ 0).Nonempty :=
    ⟨S₀, by simp [hS₀]⟩
  obtain ⟨T, hT, hTmax⟩ := Finset.exists_max_image _ Finset.card hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT hTmax
  have hTk : T.card ≤ k := by
    by_contra h
    exact hT (hφ T (not_le.mp h))
  have key : ∀ z : ι → ℤˣ, ∃ y, φ (glue Tᶜ z y) ≠ 0 := by
    intro z
    have hcoef : fourier (fun y => φ (glue Tᶜ z y)) T = fourier φ T := by
      rw [fourier_comp_glue, Finset.sum_eq_single T]
      · rw [Finset.inter_compl, chi_empty, mul_one]
      · intro S hS hST
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        rw [sdiff_compl_eq_inter] at hS
        have hsub : T ⊆ S := by
          rw [← hS]
          exact Finset.inter_subset_left
        have hlt : T.card < S.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hST h.symm⟩)
        by_cases hS0 : fourier φ S = 0
        · simp [hS0]
        · exact absurd (hTmax S hS0) (not_le.mpr hlt)
      · intro h
        simp at h
    exact exists_ne_zero_of_fourier_ne_zero (hcoef ▸ hT)
  choose y hy using key
  let ext : ({i // i ∉ T} → ℤˣ) → (ι → ℤˣ) := fun w i => if h : i ∈ T then 1 else w ⟨i, h⟩
  let emb : ({i // i ∉ T} → ℤˣ) → (ι → ℤˣ) := fun w => glue Tᶜ (ext w) (y (ext w))
  have hcard : (univ : Finset ({i // i ∉ T} → ℤˣ)).card ≤
      (univ.filter fun x => φ x ≠ 0).card := by
    apply Finset.card_le_card_of_injOn emb
    · intro w _
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hy _
    · intro w _ w' _ h
      funext ⟨i, hi⟩
      have := congrFun h i
      simpa [emb, glue, ext, hi] using this
  have hc : (univ : Finset ({i // i ∉ T} → ℤˣ)).card = 2 ^ (Fintype.card ι - T.card) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_units_int, Fintype.card_subtype_compl,
      Fintype.card_coe]
  have hTn : T.card ≤ Fintype.card ι := Finset.card_le_univ T
  calc 2 ^ Fintype.card ι = 2 ^ T.card * 2 ^ (Fintype.card ι - T.card) := by
        rw [← pow_add]
        congr 1
        omega
    _ ≤ 2 ^ k * (univ.filter fun x => φ x ≠ 0).card :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hTk) (hc ▸ hcard)

end MaximalRelevantVariables
