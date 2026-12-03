module

public import MaximalRelevantVariables.Ternary

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# The integer-energy gap

Part II, page 11: a nonzero integer-valued function `Q` of degree at most `r` has
`2^r 𝔼 Q² = 1` or `2^r 𝔼 Q² ≥ 3/2`. Fix a nonzero mask `T` of maximal size and split the cube
into the fibers over the coordinates outside `T`. Every fiber has the same nonzero top
coefficient `a`, and its energy is an integer congruent to `a` modulo two. When fewer than a
quarter of the fibers have energy different from one, the coefficients one level below the top
are affine signs, and comparing `Q` with the model `Q₀ = 2^{-|T|} a ∏_{j ∈ T} (x_j + L_j)` through
the minimum-support bound gives the gap.
-/

open Finset

namespace MaximalRelevantVariables

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Fibers over the coordinates outside a mask -/

/-- The points that agree with `z` outside `T`. -/
def maskFiber (T : Finset ι) (z : ι → ℤˣ) : Finset (ι → ℤˣ) :=
  Fintype.piFinset fun i => if i ∈ T then univ else {z i}

lemma mem_maskFiber {T : Finset ι} {z x : ι → ℤˣ} : x ∈ maskFiber T z ↔ ∀ i, i ∉ T → x i = z i := by
  simp only [maskFiber, Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  by_cases hi : i ∈ T
  · simp only [hi, ite_true, Finset.mem_univ, not_true_eq_false, false_implies]
  · simp only [hi, ite_false, Finset.mem_singleton, not_false_eq_true, true_implies]

lemma mem_maskFiber_comm {T : Finset ι} {z x : ι → ℤˣ} : x ∈ maskFiber T z ↔ z ∈ maskFiber T x := by
  simp only [mem_maskFiber]
  exact forall_congr' fun i => imp_congr_right fun _ => eq_comm

lemma maskFiber_eq_of_mem {T : Finset ι} {z x : ι → ℤˣ} (h : x ∈ maskFiber T z) :
    maskFiber T x = maskFiber T z := by
  ext y
  simp only [mem_maskFiber] at h ⊢
  exact forall_congr' fun i => imp_congr_right fun hi => by rw [h i hi]

lemma card_maskFiber (T : Finset ι) (z : ι → ℤˣ) : (maskFiber T z).card = 2 ^ T.card := by
  rw [maskFiber, Fintype.card_piFinset]
  have h : ∀ i, (if i ∈ T then (univ : Finset ℤˣ) else {z i}).card =
      if i ∈ T then 2 else 1 := by
    intro i
    split_ifs
    · rw [Finset.card_univ, Fintype.card_units_int]
    · rw [Finset.card_singleton]
  simp_rw [h]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- Double counting over fibers. -/
lemma sum_sum_maskFiber (T : Finset ι) (F : (ι → ℤˣ) → ℝ) :
    ∑ z, ∑ x ∈ maskFiber T z, F x = 2 ^ T.card * ∑ x, F x := by
  rw [Finset.sum_comm' (t' := univ) (s' := fun x => maskFiber T x)
    (fun z x => by simp only [Finset.mem_univ, true_and, and_true]; exact mem_maskFiber_comm)]
  simp only [Finset.sum_const, card_maskFiber, nsmul_eq_mul, Finset.mul_sum]
  push_cast
  rfl

lemma flip_mem_maskFiber {T : Finset ι} {z x : ι → ℤˣ} {i : ι} (hi : i ∈ T)
    (hx : x ∈ maskFiber T z) : flip i x ∈ maskFiber T z := by
  rw [mem_maskFiber] at hx ⊢
  intro k hk
  have hki : k ≠ i := fun h => hk (h ▸ hi)
  rw [flip, Function.update_of_ne hki]
  exact hx k hk

lemma chi_of_mem_maskFiber {T : Finset ι} {z x : ι → ℤˣ} (h : x ∈ maskFiber T z) (S : Finset ι) :
    chi S x = chi (S ∩ T) x * chi (S \ T) z := by
  rw [chi, chi, chi, ← Finset.prod_inter_mul_prod_sdiff S T]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [mem_maskFiber.mp h i (Finset.mem_sdiff.mp hi).2]

lemma sum_maskFiber_chi {T V : Finset ι} (hV : V ⊆ T) (z : ι → ℤˣ) :
    ∑ x ∈ maskFiber T z, chi V x = if V = ∅ then 2 ^ T.card else 0 := by
  split_ifs with h
  · subst h
    simp [card_maskFiber]
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr h
    have hmem : ∀ x ∈ maskFiber T z, flip i x ∈ maskFiber T z := fun x hx =>
      flip_mem_maskFiber (hV hi) hx
    have h1 : ∑ x ∈ maskFiber T z, chi V (flip i x) = ∑ x ∈ maskFiber T z, chi V x :=
      Finset.sum_nbij' (flip i) (flip i) hmem hmem (fun x _ => flip_flip i x)
        (fun x _ => flip_flip i x) (fun x _ => rfl)
    simp only [chi_flip_of_mem hi, Finset.sum_neg_distrib] at h1
    linarith

/-- Fiber sums of a function against a character supported on `T`. -/
lemma sum_maskFiber_chi_mul {T U : Finset ι} (hU : U ⊆ T) (φ : (ι → ℤˣ) → ℝ) (z : ι → ℤˣ) :
    ∑ x ∈ maskFiber T z, chi U x * φ x =
      2 ^ T.card * ∑ S, if S ∩ T = U then fourier φ S * chi (S \ T) z else 0 := by
  have h1 : ∀ x ∈ maskFiber T z, chi U x * φ x =
      ∑ S, fourier φ S * chi (S \ T) z * chi (symmDiff U (S ∩ T)) x := by
    intro x hx
    rw [fourier_expansion φ x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [chi_of_mem_maskFiber hx S, ← chi_mul]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.mul_sum, sum_maskFiber_chi (symmDiff_le_sup.trans (Finset.union_subset hU
    Finset.inter_subset_right))]
  simp only [Finset.symmDiff_eq_empty]
  by_cases h : S ∩ T = U
  · simp only [h, ite_true]
    ring
  · simp only [Ne.symm h, h, ite_false]
    ring

/-! ### Elementary facts -/

lemma one_le_sq_of_eq_intCast {y : ℝ} (hy : ∃ z : ℤ, y = z) (h : y ≠ 0) : 1 ≤ y ^ 2 := by
  obtain ⟨z, rfl⟩ := hy
  have hz : z ≠ 0 := by exact_mod_cast h
  have : (1 : ℤ) ≤ z ^ 2 := by
    rcases lt_or_gt_of_ne hz with h1 | h1 <;> nlinarith
  exact_mod_cast this

lemma eq_one_or_eq_neg_one_of_sq_eq_one {y : ℝ} (h : y ^ 2 = 1) : y = 1 ∨ y = -1 := by
  have : (y - 1) * (y + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h1 | h1
  · left; linarith
  · right; linarith

lemma sgn_eq_of_add_ne_zero {u : ℤˣ} {l : ℝ} (hl : l ^ 2 = 1) (h : sgn u + l ≠ 0) : sgn u = l := by
  rcases eq_one_or_eq_neg_one_of_sq_eq_one hl with rfl | rfl <;>
    rcases sgn_eq_one_or u with hu | hu <;> rw [hu] at h ⊢ <;> norm_num at h

lemma exists_sq_sub_eq_two_mul (q : ℤ) {c : ℝ} (hc : c = 1 ∨ c = -1) :
    ∃ m : ℤ, (q : ℝ) ^ 2 - c * q = 2 * m := by
  rcases hc with rfl | rfl
  · obtain ⟨m, hm⟩ := Int.even_mul_pred_self q
    refine ⟨m, ?_⟩
    have : ((q * (q - 1) : ℤ) : ℝ) = ((m + m : ℤ) : ℝ) := by rw [hm]
    push_cast at this
    linear_combination this
  · obtain ⟨m, hm⟩ := Int.even_mul_succ_self q
    refine ⟨m, ?_⟩
    have : ((q * (q + 1) : ℤ) : ℝ) = ((m + m : ℤ) : ℝ) := by rw [hm]
    push_cast at this
    linear_combination this

/-- An affine function equal to `±1` off a set of density below `1/4` is `±1` everywhere. -/
lemma sq_eq_one_of_degLE_one {L : (ι → ℤˣ) → ℝ} (hL : DegLE L 1)
    (hcard : 4 * ((univ.filter fun x => L x ^ 2 ≠ 1).card : ℝ) < 2 ^ Fintype.card ι)
    (x : ι → ℤˣ) : L x ^ 2 = 1 := by
  by_contra hx
  have hdeg : DegLE (fun y => L y * L y + -1) 2 :=
    ((hL.mul hL).mono (by norm_num)).add (degLE_const _ _)
  have hx' : L x * L x + -1 ≠ 0 := fun h => hx (by linear_combination h)
  have h1 := card_support_ge hdeg hx'
  have heq : (univ.filter fun y => L y * L y + -1 ≠ 0) = univ.filter fun y => L y ^ 2 ≠ 1 := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h h' => h (by linear_combination h')
    · exact fun h h' => h (by linear_combination h')
  rw [heq] at h1
  have h2 : ((2 ^ Fintype.card ι : ℕ) : ℝ) ≤
      ((2 ^ 2 * (univ.filter fun y => L y ^ 2 ≠ 1).card : ℕ) : ℝ) := by
    exact_mod_cast h1
  push_cast at h2
  linarith

/-- A product of `|s|` functions of degree at most one has degree at most `|s|`. -/
lemma DegLE.prod_card {α : Type*} [DecidableEq α] (s : Finset α) {f : α → (ι → ℤˣ) → ℝ}
    (h : ∀ j ∈ s, DegLE (f j) 1) : DegLE (fun x => ∏ j ∈ s, f j x) s.card := by
  induction s using Finset.induction_on with
  | empty => exact (degLE_const 1 0).congr fun x => by simp
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha]
    have h1 := (h a (Finset.mem_insert_self a s)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine (h1.congr fun x => ?_).mono (by omega)
    rw [Finset.prod_insert ha]

/-! ### Fibers over a maximal mask -/

section MaxMask

variable {Q : (ι → ℤˣ) → ℝ} {T : Finset ι}

lemma degLE_card_of_max (hmax : ∀ S, fourier Q S ≠ 0 → S.card ≤ T.card) : DegLE Q T.card :=
  fun S hS => by
    by_contra h
    exact absurd (hmax S h) (not_le.mpr hS)

/-- On every fiber the top coefficient is `a = 2^|T| Q̂(T)`. -/
lemma sum_maskFiber_chi_top (hmax : ∀ S, fourier Q S ≠ 0 → S.card ≤ T.card) (z : ι → ℤˣ) :
    ∑ x ∈ maskFiber T z, chi T x * Q x = 2 ^ T.card * fourier Q T := by
  rw [sum_maskFiber_chi_mul subset_rfl, Finset.sum_eq_single T]
  · simp
  · intro S _ hST
    by_cases h : S ∩ T = T
    · have hsub : T ⊆ S := h ▸ Finset.inter_subset_left
      have h0 : fourier Q S = 0 := by
        by_contra hne
        exact hST (Finset.eq_of_subset_of_card_le hsub (hmax S hne)).symm
      simp [h0]
    · simp [h]
  · simp

/-- The coefficients one level below the top are affine in the fiber. -/
lemma degLE_sum_maskFiber_erase (hmax : ∀ S, fourier Q S ≠ 0 → S.card ≤ T.card) {j : ι}
    (hj : j ∈ T) : DegLE (fun z => ∑ x ∈ maskFiber T z, chi (T.erase j) x * Q x) 1 := by
  refine DegLE.congr ?_ (fun z => (sum_maskFiber_chi_mul (Finset.erase_subset j T) Q z).symm)
  refine DegLE.const_mul (DegLE.sum fun S _ => ?_) _
  by_cases h : S ∩ T = T.erase j
  · by_cases h0 : fourier Q S = 0
    · exact (degLE_zero_fun 1).congr fun z => by simp [h0]
    · have hcard : (S \ T).card ≤ 1 := by
        have h1 := Finset.card_sdiff_add_card_inter S T
        have h2 := hmax S h0
        have h3 : 1 ≤ T.card := Finset.card_pos.mpr ⟨j, hj⟩
        rw [h, Finset.card_erase_of_mem hj] at h1
        omega
      exact (((degLE_chi (S \ T)).mono hcard).const_mul (fourier Q S)).congr fun z => by
        simp [h]
  · exact (degLE_zero_fun 1).congr fun z => by simp [h]

/-- The normalized coefficient `L_j(z) = a⁻¹ ∑_{x ∈ fiber z} χ_{T∖j}(x) Q(x)`. -/
noncomputable def fiberLin (Q : (ι → ℤˣ) → ℝ) (T : Finset ι) (j : ι) (z : ι → ℤˣ) : ℝ :=
  (2 ^ T.card * fourier Q T)⁻¹ * ∑ x ∈ maskFiber T z, chi (T.erase j) x * Q x

/-- The model `Q₀ = 2^{-|T|} a ∏_{j ∈ T} (x_j + L_j)`. -/
noncomputable def fiberModel (Q : (ι → ℤˣ) → ℝ) (T : Finset ι) (x : ι → ℤˣ) : ℝ :=
  fourier Q T * ∏ j ∈ T, (sgn (x j) + fiberLin Q T j x)

lemma fiberLin_of_mem {z x : ι → ℤˣ} (h : x ∈ maskFiber T z) (j : ι) :
    fiberLin Q T j x = fiberLin Q T j z := by
  rw [fiberLin, fiberLin, maskFiber_eq_of_mem h]

lemma degLE_fiberLin (hmax : ∀ S, fourier Q S ≠ 0 → S.card ≤ T.card) {j : ι} (hj : j ∈ T) :
    DegLE (fiberLin Q T j) 1 :=
  (degLE_sum_maskFiber_erase hmax hj).const_mul _

lemma degLE_fiberModel (hmax : ∀ S, fourier Q S ≠ 0 → S.card ≤ T.card) :
    DegLE (fiberModel Q T) T.card := by
  refine (DegLE.prod_card T fun j hj => ?_).const_mul (fourier Q T)
  have h1 : DegLE (chi {j}) 1 := by simpa using degLE_chi ({j} : Finset ι)
  exact (h1.add (degLE_fiberLin hmax hj)).congr fun x => by rw [chi_singleton]

/-- A fiber on which `Q` vanishes off one point `v`. -/
lemma sum_maskFiber_single {z v : ι → ℤˣ} (hv : v ∈ maskFiber T z)
    (h0 : ∀ x ∈ maskFiber T z, x ≠ v → Q x = 0) (g : (ι → ℤˣ) → ℝ → ℝ) (hg : ∀ x, g x 0 = 0) :
    ∑ x ∈ maskFiber T z, g x (Q x) = g v (Q v) := by
  refine Finset.sum_eq_single v (fun x hx hxv => ?_) (fun h => absurd hv h)
  rw [h0 x hx hxv, hg]

lemma fiberLin_of_single (hmax : ∀ S, fourier Q S ≠ 0 → S.card ≤ T.card) (hT : fourier Q T ≠ 0)
    {z v : ι → ℤˣ} (hv : v ∈ maskFiber T z) (h0 : ∀ x ∈ maskFiber T z, x ≠ v → Q x = 0)
    {j : ι} (hj : j ∈ T) : fiberLin Q T j z = sgn (v j) := by
  have ha := sum_maskFiber_chi_top hmax z
  rw [sum_maskFiber_single hv h0 (fun x q => chi T x * q) (fun x => mul_zero _)] at ha
  have hb := sum_maskFiber_single hv h0 (fun x q => chi (T.erase j) x * q) (fun x => mul_zero _)
  rw [fiberLin, hb, ← ha, chi_eq_mul_erase hj v]
  have hne : sgn (v j) * chi (T.erase j) v * Q v ≠ 0 := by
    rw [← chi_eq_mul_erase hj v, ha]
    exact mul_ne_zero (pow_ne_zero _ two_ne_zero) hT
  rw [inv_mul_eq_iff_eq_mul₀ hne]
  linear_combination (-(chi (T.erase j) v * Q v)) * sgn_mul_self (v j)

/-- On a fiber where `Q` vanishes off one point, `Q₀ = Q`. -/
lemma fiberModel_of_single (hmax : ∀ S, fourier Q S ≠ 0 → S.card ≤ T.card)
    (hT : fourier Q T ≠ 0) {z v : ι → ℤˣ} (hv : v ∈ maskFiber T z)
    (h0 : ∀ x ∈ maskFiber T z, x ≠ v → Q x = 0) {x : ι → ℤˣ} (hx : x ∈ maskFiber T z) :
    fiberModel Q T x = Q x := by
  have hL : ∀ j ∈ T, fiberLin Q T j x = sgn (v j) := fun j hj => by
    rw [fiberLin_of_mem hx, fiberLin_of_single hmax hT hv h0 hj]
  rw [fiberModel, Finset.prod_congr rfl fun j hj => by rw [hL j hj]]
  by_cases hxv : x = v
  · subst hxv
    have ha := sum_maskFiber_chi_top hmax z
    rw [sum_maskFiber_single hv h0 (fun x q => chi T x * q) (fun x => mul_zero _)] at ha
    have hp : ∏ j ∈ T, (sgn (x j) + sgn (x j)) = 2 ^ T.card * chi T x := by
      rw [chi, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => by ring
    rw [hp, ← mul_assoc, mul_comm (fourier Q T), ← ha]
    linear_combination (Q x) * chi_mul_self T x
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ v i := by
      by_contra hc
      push Not at hc
      exact hxv (funext hc)
    have hiT : i ∈ T := by
      by_contra hiT
      exact hi ((mem_maskFiber.mp hx i hiT).trans (mem_maskFiber.mp hv i hiT).symm)
    rw [Finset.prod_eq_zero hiT (by rw [sgn_eq_neg_of_ne hi]; ring), mul_zero,
      h0 x hx hxv]

/-- If every `L_j` is a sign on the fiber of `z`, then `Q₀` has at most one support point there. -/
lemma eq_of_fiberModel_ne_zero {z x y : ι → ℤˣ} (hL : ∀ j ∈ T, fiberLin Q T j z ^ 2 = 1)
    (hx : x ∈ maskFiber T z) (hy : y ∈ maskFiber T z) (hx0 : fiberModel Q T x ≠ 0)
    (hy0 : fiberModel Q T y ≠ 0) : x = y := by
  have key : ∀ w ∈ maskFiber T z, fiberModel Q T w ≠ 0 → ∀ j ∈ T, sgn (w j) = fiberLin Q T j z := by
    intro w hw hw0 j hj
    have hprod := right_ne_zero_of_mul hw0
    rw [Finset.prod_ne_zero_iff] at hprod
    have := hprod j hj
    rw [fiberLin_of_mem hw] at this
    exact sgn_eq_of_add_ne_zero (hL j hj) this
  funext i
  by_cases hi : i ∈ T
  · exact sgn_injective ((key x hx hx0 i hi).trans (key y hy hy0 i hi).symm)
  · exact (mem_maskFiber.mp hx i hi).trans (mem_maskFiber.mp hy i hi).symm

/-- A fiber of energy one carries a single support point. -/
lemma exists_single_of_energy_eq_one (hQ : IsIntValued Q) {z : ι → ℤˣ}
    (h : ∑ x ∈ maskFiber T z, Q x ^ 2 = 1) :
    ∃ v ∈ maskFiber T z, ∀ x ∈ maskFiber T z, x ≠ v → Q x = 0 := by
  obtain ⟨v, hv, hv0⟩ : ∃ v ∈ maskFiber T z, Q v ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [Finset.sum_eq_zero fun x hx => by rw [hc x hx]; ring] at h
    exact zero_ne_one h
  refine ⟨v, hv, fun x hx hxv => ?_⟩
  have h1 : Q x ^ 2 + Q v ^ 2 ≤ 1 := by
    rw [← h, ← Finset.sum_pair (f := fun y => Q y ^ 2) hxv]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hv)) fun y _ _ => sq_nonneg _
  have h2 := one_le_sq_of_eq_intCast (hQ v) hv0
  exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm (by linarith) (sq_nonneg _))

lemma maskFiber_energy_parity (hQ : IsIntValued Q) (T : Finset ι) (z : ι → ℤˣ) :
    ∃ m : ℤ, ∑ x ∈ maskFiber T z, Q x ^ 2 - ∑ x ∈ maskFiber T z, chi T x * Q x = 2 * m := by
  have h : ∀ x ∈ maskFiber T z, ∃ m : ℤ, Q x ^ 2 - chi T x * Q x = 2 * m := by
    intro x _
    obtain ⟨q, hq⟩ := hQ x
    rw [hq]
    exact exists_sq_sub_eq_two_mul q (chi_eq_one_or T x)
  choose! m hm using h
  refine ⟨∑ x ∈ maskFiber T z, m x, ?_⟩
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hm]
  push_cast
  rw [Finset.mul_sum]

/-- The core step: when fewer than a quarter of the fibers have energy different from one,
either the bad fibers are compensated by the support of `Q - Q₀`, or `Q = Q₀` and every fiber
has energy `a²`. -/
theorem maskFiber_energy_dichotomy (hQ : IsIntValued Q) (hT : fourier Q T ≠ 0)
    (hmax : ∀ S, fourier Q S ≠ 0 → S.card ≤ T.card)
    (hbad : 4 * ((univ.filter fun z => ∑ x ∈ maskFiber T z, Q x ^ 2 ≠ 1).card : ℝ) <
      2 ^ Fintype.card ι) :
    2 * 2 ^ Fintype.card ι ≤ ∑ z, ∑ x ∈ maskFiber T z, Q x ^ 2 +
        2 * ((univ.filter fun z => ∑ x ∈ maskFiber T z, Q x ^ 2 ≠ 1).card : ℝ) ∨
      ∀ z, ∑ x ∈ maskFiber T z, Q x ^ 2 = (2 ^ T.card * fourier Q T) ^ 2 := by
  have ha : (2 : ℝ) ^ T.card * fourier Q T ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) hT
  have hLgood : ∀ j ∈ T, ∀ z, ∑ x ∈ maskFiber T z, Q x ^ 2 = 1 → fiberLin Q T j z ^ 2 = 1 := by
    intro j hj z hz
    obtain ⟨v, hv, h0⟩ := exists_single_of_energy_eq_one hQ hz
    rw [fiberLin_of_single hmax hT hv h0 hj, sgn_sq]
  have hL : ∀ j ∈ T, ∀ z, fiberLin Q T j z ^ 2 = 1 := by
    intro j hj
    refine sq_eq_one_of_degLE_one (degLE_fiberLin hmax hj) (lt_of_le_of_lt ?_ hbad)
    have hsub : (univ.filter fun z => fiberLin Q T j z ^ 2 ≠ 1) ⊆
        univ.filter fun z => ∑ x ∈ maskFiber T z, Q x ^ 2 ≠ 1 := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact fun h => hz (hLgood j hj z h)
    have h1 : ((univ.filter fun z => fiberLin Q T j z ^ 2 ≠ 1).card : ℝ) ≤
        ((univ.filter fun z => ∑ x ∈ maskFiber T z, Q x ^ 2 ≠ 1).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    linarith
  have hD : DegLE (fun x => Q x + (-1) * fiberModel Q T x) T.card :=
    (degLE_card_of_max hmax).add ((degLE_fiberModel hmax).const_mul (-1))
  by_cases hD0 : ∃ x₀, Q x₀ + (-1) * fiberModel Q T x₀ ≠ 0
  · left
    obtain ⟨x₀, hx₀⟩ := hD0
    have hsupp := card_support_ge hD hx₀
    have hfib : ∀ z, 1 + ∑ x ∈ maskFiber T z,
        (if Q x + (-1) * fiberModel Q T x ≠ 0 then (1 : ℝ) else 0) ≤
        ∑ x ∈ maskFiber T z, Q x ^ 2 +
          2 * (if ∑ x ∈ maskFiber T z, Q x ^ 2 ≠ 1 then (1 : ℝ) else 0) := by
      intro z
      by_cases hz : ∑ x ∈ maskFiber T z, Q x ^ 2 = 1
      · obtain ⟨v, hv, h0⟩ := exists_single_of_energy_eq_one hQ hz
        have hzero : ∀ x ∈ maskFiber T z,
            (if Q x + (-1) * fiberModel Q T x ≠ 0 then (1 : ℝ) else 0) = 0 := by
          intro x hx
          rw [fiberModel_of_single hmax hT hv h0 hx]
          simp
        rw [Finset.sum_eq_zero hzero, hz]
        simp
      · rw [ite_eq_left hz]
        have h1 : ∀ x ∈ maskFiber T z, (if Q x + (-1) * fiberModel Q T x ≠ 0 then (1 : ℝ) else 0) -
            (if fiberModel Q T x ≠ 0 then 1 else 0) ≤ Q x ^ 2 := by
          intro x _
          by_cases hm : fiberModel Q T x = 0
          · have e : Q x + (-1) * fiberModel Q T x = Q x := by rw [hm]; ring
            rw [e]
            by_cases hq : Q x = 0
            · simp [hm, hq]
            · rw [ite_eq_left hq, ite_eq_right (not_not.mpr hm), sub_zero]
              exact one_le_sq_of_eq_intCast (hQ x) hq
          · have h' : (if Q x + (-1) * fiberModel Q T x ≠ 0 then (1 : ℝ) else 0) ≤ 1 := by
              split_ifs <;> norm_num
            rw [ite_eq_left hm]
            linarith [sq_nonneg (Q x)]
        have h2 : ∑ x ∈ maskFiber T z, (if fiberModel Q T x ≠ 0 then (1 : ℝ) else 0) ≤ 1 := by
          rw [Finset.sum_boole]
          have : ((maskFiber T z).filter fun x => fiberModel Q T x ≠ 0).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro x hx y hy
            simp only [Finset.mem_filter] at hx hy
            exact eq_of_fiberModel_ne_zero (fun j hj => hL j hj z) hx.1 hy.1 hx.2 hy.2
          exact_mod_cast this
        have h3 := Finset.sum_le_sum h1
        rw [Finset.sum_sub_distrib] at h3
        linarith
    have hsum := Finset.sum_le_sum fun z (_ : z ∈ (univ : Finset (ι → ℤˣ))) => hfib z
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have e1 : ∑ _z : ι → ℤˣ, (1 : ℝ) = 2 ^ Fintype.card ι := by
      rw [Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul, mul_one]
      push_cast
      ring
    have e2 : ∑ z, ∑ x ∈ maskFiber T z,
        (if Q x + (-1) * fiberModel Q T x ≠ 0 then (1 : ℝ) else 0) =
        2 ^ T.card * ((univ.filter fun x => Q x + (-1) * fiberModel Q T x ≠ 0).card : ℝ) := by
      rw [sum_sum_maskFiber, Finset.sum_boole]
    have e3 : ∑ z : ι → ℤˣ, 2 * (if ∑ x ∈ maskFiber T z, Q x ^ 2 ≠ 1 then (1 : ℝ) else 0) =
        2 * ((univ.filter fun z => ∑ x ∈ maskFiber T z, Q x ^ 2 ≠ 1).card : ℝ) := by
      rw [← Finset.mul_sum, Finset.sum_boole]
    have hsupp' : ((2 ^ Fintype.card ι : ℕ) : ℝ) ≤
        ((2 ^ T.card * (univ.filter fun x => Q x + (-1) * fiberModel Q T x ≠ 0).card : ℕ) : ℝ) := by
      exact_mod_cast hsupp
    push_cast at hsupp'
    linarith
  · right
    push Not at hD0
    intro z
    by_cases hex : ∃ v ∈ maskFiber T z, Q v ≠ 0
    · obtain ⟨v, hv, hv0⟩ := hex
      have hQ0 : ∀ x, fiberModel Q T x = Q x := fun x => by linarith [hD0 x]
      have h0 : ∀ x ∈ maskFiber T z, x ≠ v → Q x = 0 := by
        intro x hx hxv
        by_contra hx0
        exact hxv (eq_of_fiberModel_ne_zero (fun j hj => hL j hj z) hx hv
          (by rw [hQ0]; exact hx0) (by rw [hQ0]; exact hv0))
      have ha' := sum_maskFiber_chi_top hmax z
      rw [sum_maskFiber_single hv h0 (fun x q => chi T x * q) (fun x => mul_zero _)] at ha'
      rw [sum_maskFiber_single hv h0 (fun x q => q ^ 2) (fun x => by ring), ← ha']
      linear_combination (-(Q v ^ 2)) * chi_mul_self T v
    · push Not at hex
      exfalso
      apply ha
      rw [← sum_maskFiber_chi_top hmax z]
      exact Finset.sum_eq_zero fun x hx => by rw [hex x hx, mul_zero]

lemma two_le_intCast_of_even {M : ℤ} (hM : Even M) (h0 : (0 : ℝ) ≤ M) (hne : (M : ℝ) ≠ 0) :
    (2 : ℝ) ≤ M := by
  have h0' : 0 ≤ M := by exact_mod_cast h0
  have hne' : M ≠ 0 := by exact_mod_cast hne
  obtain ⟨k, rfl⟩ := hM
  have : (2 : ℤ) ≤ k + k := by omega
  exact_mod_cast this

lemma one_add_le_intCast_of_odd {M : ℤ} (hM : Odd M) (h0 : (0 : ℝ) ≤ M) :
    1 + 2 * (if (M : ℝ) ≠ 1 then (1 : ℝ) else 0) ≤ M := by
  have h0' : 0 ≤ M := by exact_mod_cast h0
  by_cases h : (M : ℝ) = 1
  · simp [h]
  · have h' : M ≠ 1 := fun h'' => h (by rw [h'']; simp)
    obtain ⟨k, rfl⟩ := hM
    have : (3 : ℤ) ≤ 2 * k + 1 := by omega
    have h3 : (3 : ℝ) ≤ ((2 * k + 1 : ℤ) : ℝ) := by exact_mod_cast this
    rw [ite_eq_left h]
    linarith

/-- The energy gap when `T` is a nonzero mask of maximal size. -/
theorem energy_gap_of_max (hQ : IsIntValued Q) (hT : fourier Q T ≠ 0)
    (hmax : ∀ S, fourier Q S ≠ 0 → S.card ≤ T.card) :
    2 ^ T.card * ∑ x, Q x ^ 2 = 2 ^ Fintype.card ι ∨
      3 * 2 ^ Fintype.card ι ≤ 2 * (2 ^ T.card * ∑ x, Q x ^ 2) := by
  rw [← sum_sum_maskFiber]
  obtain ⟨A, hA⟩ := fourier_int hQ (degLE_card_of_max hmax) T
  have hA0 : (A : ℝ) ≠ 0 := by
    rw [← hA]
    exact mul_ne_zero (pow_ne_zero _ two_ne_zero) hT
  have hpar : ∀ z, ∃ m : ℤ, ∑ x ∈ maskFiber T z, Q x ^ 2 = ((A + 2 * m : ℤ) : ℝ) := by
    intro z
    obtain ⟨m, hm⟩ := maskFiber_energy_parity hQ T z
    rw [sum_maskFiber_chi_top hmax z, hA] at hm
    exact ⟨m, by push_cast; linarith⟩
  have hnn : ∀ z, 0 ≤ ∑ x ∈ maskFiber T z, Q x ^ 2 := fun z =>
    Finset.sum_nonneg fun x _ => sq_nonneg _
  have hne : ∀ z, ∑ x ∈ maskFiber T z, Q x ^ 2 ≠ 0 := by
    intro z h
    apply hA0
    rw [← hA, ← sum_maskFiber_chi_top hmax z]
    refine Finset.sum_eq_zero fun x hx => ?_
    have : Q x ^ 2 = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => sq_nonneg (Q y)).mp h x hx
    rw [(pow_eq_zero_iff two_ne_zero).mp this, mul_zero]
  have hN : ∀ c : ℝ, ∑ _z : ι → ℤˣ, c = 2 ^ Fintype.card ι * c := fun c => by
    rw [Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul]
    push_cast
    ring
  have hpos := two_pow_card_pos (ι := ι)
  rcases Int.even_or_odd A with hAe | hAo
  · right
    have h2 : ∀ z, (2 : ℝ) ≤ ∑ x ∈ maskFiber T z, Q x ^ 2 := by
      intro z
      obtain ⟨m, hm⟩ := hpar z
      rw [hm]
      exact two_le_intCast_of_even (hAe.add (even_two_mul m)) (hm ▸ hnn z) (hm ▸ hne z)
    have hs := Finset.sum_le_sum fun z (_ : z ∈ (univ : Finset (ι → ℤˣ))) => h2 z
    rw [hN] at hs
    linarith
  · have hodd : ∀ z, 1 + 2 * (if ∑ x ∈ maskFiber T z, Q x ^ 2 ≠ 1 then (1 : ℝ) else 0) ≤
        ∑ x ∈ maskFiber T z, Q x ^ 2 := by
      intro z
      obtain ⟨m, hm⟩ := hpar z
      rw [hm]
      exact one_add_le_intCast_of_odd (hAo.add_even (even_two_mul m)) (hm ▸ hnn z)
    have hs := Finset.sum_le_sum fun z (_ : z ∈ (univ : Finset (ι → ℤˣ))) => hodd z
    rw [Finset.sum_add_distrib, hN, ← Finset.mul_sum, Finset.sum_boole] at hs
    by_cases hbad : 4 * ((univ.filter fun z => ∑ x ∈ maskFiber T z, Q x ^ 2 ≠ 1).card : ℝ) <
        2 ^ Fintype.card ι
    · rcases maskFiber_energy_dichotomy hQ hT hmax hbad with h | h
      · right
        linarith
      · have hsq : ∑ z, ∑ x ∈ maskFiber T z, Q x ^ 2 = 2 ^ Fintype.card ι * (A : ℝ) ^ 2 := by
          rw [Finset.sum_congr rfl fun z _ => h z, hA, hN]
        obtain ⟨k, hk⟩ := hAo
        rcases (by omega : A = 1 ∨ A = -1 ∨ 3 ≤ A ∨ A ≤ -3) with h1 | h1 | h1 | h1
        · left
          rw [hsq, h1]
          push_cast
          ring
        · left
          rw [hsq, h1]
          push_cast
          ring
        · right
          have h3 : (3 : ℝ) ≤ A := by exact_mod_cast h1
          have h9 : (9 : ℝ) ≤ (A : ℝ) ^ 2 := by nlinarith
          have := mul_le_mul_of_nonneg_left h9 hpos.le
          rw [hsq]
          linarith
        · right
          have h3 : (A : ℝ) ≤ -3 := by exact_mod_cast h1
          have h9 : (9 : ℝ) ≤ (A : ℝ) ^ 2 := by nlinarith
          have := mul_le_mul_of_nonneg_left h9 hpos.le
          rw [hsq]
          linarith
    · right
      push Not at hbad
      linarith

end MaxMask

/-- **Integer-energy gap.** A nonzero integer-valued function of degree at most `r` has
`2^r 𝔼 Q² = 1` or `2^r 𝔼 Q² ≥ 3/2`; here `𝔼 Q² = 2^{-n} ∑ Q²`. -/
theorem energy_gap {Q : (ι → ℤˣ) → ℝ} {r : ℕ} (hQ : IsIntValued Q) (hr : DegLE Q r)
    {x₀ : ι → ℤˣ} (hx₀ : Q x₀ ≠ 0) :
    2 ^ r * ∑ x, Q x ^ 2 = 2 ^ Fintype.card ι ∨
      3 * 2 ^ Fintype.card ι ≤ 2 * (2 ^ r * ∑ x, Q x ^ 2) := by
  obtain ⟨S₀, hS₀⟩ := exists_fourier_ne_zero hx₀
  have hne : (univ.filter fun S : Finset ι => fourier Q S ≠ 0).Nonempty := ⟨S₀, by simp [hS₀]⟩
  obtain ⟨T, hT, hTmax⟩ := Finset.exists_max_image _ Finset.card hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT hTmax
  have hTr : T.card ≤ r := by
    by_contra h
    exact hT (hr T (not_le.mp h))
  have key := energy_gap_of_max hQ hT hTmax
  rcases Nat.lt_or_ge T.card r with hlt | hge
  · right
    have hpos := two_pow_card_pos (ι := ι)
    have hge1 : 2 ^ Fintype.card ι ≤ 2 ^ T.card * ∑ x, Q x ^ 2 := by
      rcases key with h | h <;> linarith
    have hpow : (2 : ℝ) * 2 ^ T.card ≤ 2 ^ r := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ (by norm_num) hlt
    have hsum : 0 ≤ ∑ x, Q x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
    have := mul_le_mul_of_nonneg_right hpow hsum
    linarith
  · rw [← le_antisymm hTr hge]
    exact key

/-- Consequence for derivatives of a ternary function of degree at most `k`: each nonzero
derivative energy equals `e₀ = 2^{-k-1}` or is at least `3e₀/2`. -/
theorem deriv_energy_gap {φ : (ι → ℤˣ) → ℝ} {k : ℕ} (hφ : IsTernary φ) (hk : DegLE φ k)
    (j : ι) {x₀ : ι → ℤˣ} (hx₀ : deriv j φ x₀ ≠ 0) :
    2 ^ (k + 1) * ∑ x, deriv j φ x ^ 2 = 2 ^ Fintype.card ι ∨
      3 * 2 ^ Fintype.card ι ≤ 2 * (2 ^ (k + 1) * ∑ x, deriv j φ x ^ 2) := by
  have hk1 : 1 ≤ k := by
    by_contra h
    obtain ⟨T, hjT, hT⟩ := (exists_deriv_ne_zero_iff j φ).mp ⟨x₀, hx₀⟩
    exact hT (hk T (by have := Finset.card_pos.mpr ⟨j, hjT⟩; omega))
  have hψ : DegLE (fun x => 2 * deriv j φ x) (k - 1) := (hk.deriv j).const_mul 2
  have h := energy_gap (hφ.isIntValued.two_mul_deriv j) hψ (x₀ := x₀)
    (mul_ne_zero two_ne_zero hx₀)
  have hpow : (2 : ℝ) ^ (k + 1) = 2 ^ (k - 1) * 4 := by
    rw [show k + 1 = (k - 1) + 2 by omega, pow_add]
    norm_num
  have hsum : ∑ x, (2 * deriv j φ x) ^ 2 = 4 * ∑ x, deriv j φ x ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hsum] at h
  rw [hpow]
  rcases h with h | h
  · left
    linear_combination h
  · right
    linear_combination h

end MaximalRelevantVariables
