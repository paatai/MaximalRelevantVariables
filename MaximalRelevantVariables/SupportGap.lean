module

public import MaximalRelevantVariables.MinSupport

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace MaximalRelevantVariables

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-!
# The real support gap and cube sections

A nonzero real polynomial of degree at most `s` has support density `2^{-s}` or at least
`(5/4) 2^{-s}` (Part III, page 31 and Part IV, page 39 of the paper): fix a top mask `T`; when
fewer than a quarter of the fibers over the coordinates outside `T` carry two or more support
points, the normalized next-to-top coefficients are affine signs, and the model
`φ₀ = φ̂(T) ∏_{j ∈ T} (x_j + L_j)` agrees with `φ` by the minimum-support bound applied to
`φ - φ₀`. Odlyzko's bound: a linear system of rank `a` has at most `2^{m-a}` sign solutions.
-/

namespace SupportGap

/-! ### Fibers over the coordinates outside a mask -/

/-- The points that agree with `z` outside `T`. -/
def fib (T : Finset ι) (z : ι → ℤˣ) : Finset (ι → ℤˣ) :=
  Fintype.piFinset fun i => if i ∈ T then univ else {z i}

lemma mem_fib {T : Finset ι} {z x : ι → ℤˣ} : x ∈ fib T z ↔ ∀ i, i ∉ T → x i = z i := by
  simp only [fib, Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  by_cases hi : i ∈ T
  · simp only [hi, ite_true, Finset.mem_univ, not_true_eq_false, false_implies]
  · simp only [hi, ite_false, Finset.mem_singleton, not_false_eq_true, true_implies]

lemma mem_fib_comm {T : Finset ι} {z x : ι → ℤˣ} : x ∈ fib T z ↔ z ∈ fib T x := by
  simp only [mem_fib]
  exact forall_congr' fun i => imp_congr_right fun _ => eq_comm

lemma fib_eq_of_mem {T : Finset ι} {z x : ι → ℤˣ} (h : x ∈ fib T z) : fib T x = fib T z := by
  ext y
  simp only [mem_fib] at h ⊢
  exact forall_congr' fun i => imp_congr_right fun hi => by rw [h i hi]

lemma card_fib (T : Finset ι) (z : ι → ℤˣ) : (fib T z).card = 2 ^ T.card := by
  rw [fib, Fintype.card_piFinset]
  have h : ∀ i, (if i ∈ T then (univ : Finset ℤˣ) else {z i}).card =
      if i ∈ T then 2 else 1 := by
    intro i
    split_ifs
    · rw [Finset.card_univ, Fintype.card_units_int]
    · rw [Finset.card_singleton]
  simp_rw [h]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- Double counting over fibers: every point lies in `2^{|T|}` fibers. -/
lemma sum_sum_fib {M : Type*} [AddCommMonoid M] (T : Finset ι) (F : (ι → ℤˣ) → M) :
    ∑ z, ∑ x ∈ fib T z, F x = 2 ^ T.card • ∑ x, F x := by
  rw [Finset.sum_comm' (t' := univ) (s' := fun x => fib T x)
    (fun z x => by simp only [Finset.mem_univ, true_and, and_true]; exact mem_fib_comm)]
  simp only [Finset.sum_const, card_fib, Finset.smul_sum]

/-- Counting version of `sum_sum_fib`. -/
lemma sum_card_fib (T : Finset ι) (p : (ι → ℤˣ) → Prop) [DecidablePred p] :
    ∑ z, ((fib T z).filter p).card = 2 ^ T.card * (univ.filter p).card := by
  have h := sum_sum_fib T (fun x => if p x then 1 else 0)
  simp only [← Finset.card_filter, smul_eq_mul] at h
  exact h

/-- A set meeting every fiber over the coordinates outside `T` at most once has at most
`2^{n-|T|}` points. -/
lemma card_mul_le_of_fib {T : Finset ι} {s : Finset (ι → ℤˣ)}
    (h : ∀ x ∈ s, ∀ y ∈ s, (∀ i, i ∉ T → x i = y i) → x = y) :
    s.card * 2 ^ T.card ≤ 2 ^ Fintype.card ι := by
  have hfib : ∀ z, ((fib T z).filter (· ∈ s)).card ≤ 1 := by
    intro z
    rw [Finset.card_le_one]
    intro x hx y hy
    simp only [mem_filter] at hx hy
    exact h x hx.2 y hy.2 fun i hi => (mem_fib.mp hx.1 i hi).trans (mem_fib.mp hy.1 i hi).symm
  have hsum := sum_card_fib T (· ∈ s)
  rw [Finset.filter_univ_mem] at hsum
  calc s.card * 2 ^ T.card = ∑ z, ((fib T z).filter (· ∈ s)).card := by rw [hsum, mul_comm]
    _ ≤ ∑ _z : ι → ℤˣ, 1 := Finset.sum_le_sum fun z _ => hfib z
    _ = 2 ^ Fintype.card ι := by simp

lemma flip_mem_fib {T : Finset ι} {z x : ι → ℤˣ} {i : ι} (hi : i ∈ T)
    (hx : x ∈ fib T z) : flip i x ∈ fib T z := by
  rw [mem_fib] at hx ⊢
  intro k hk
  have hki : k ≠ i := fun h => hk (h ▸ hi)
  rw [flip, Function.update_of_ne hki]
  exact hx k hk

lemma chi_of_mem_fib {T : Finset ι} {z x : ι → ℤˣ} (h : x ∈ fib T z) (S : Finset ι) :
    chi S x = chi (S ∩ T) x * chi (S \ T) z := by
  rw [chi, chi, chi, ← Finset.prod_inter_mul_prod_sdiff S T]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [mem_fib.mp h i (Finset.mem_sdiff.mp hi).2]

lemma sum_fib_chi {T V : Finset ι} (hV : V ⊆ T) (z : ι → ℤˣ) :
    ∑ x ∈ fib T z, chi V x = if V = ∅ then 2 ^ T.card else 0 := by
  split_ifs with h
  · subst h
    simp [card_fib]
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr h
    have hmem : ∀ x ∈ fib T z, flip i x ∈ fib T z := fun x hx => flip_mem_fib (hV hi) hx
    have h1 : ∑ x ∈ fib T z, chi V (flip i x) = ∑ x ∈ fib T z, chi V x :=
      Finset.sum_nbij' (flip i) (flip i) hmem hmem (fun x _ => flip_flip i x)
        (fun x _ => flip_flip i x) (fun x _ => rfl)
    simp only [chi_flip_of_mem hi, Finset.sum_neg_distrib] at h1
    linarith

/-- Fiber sums of a function against a character supported on `T`. -/
lemma sum_fib_chi_mul {T U : Finset ι} (hU : U ⊆ T) (φ : (ι → ℤˣ) → ℝ) (z : ι → ℤˣ) :
    ∑ x ∈ fib T z, chi U x * φ x =
      2 ^ T.card * ∑ S, if S ∩ T = U then fourier φ S * chi (S \ T) z else 0 := by
  have h1 : ∀ x ∈ fib T z, chi U x * φ x =
      ∑ S, fourier φ S * chi (S \ T) z * chi (symmDiff U (S ∩ T)) x := by
    intro x hx
    rw [fourier_expansion φ x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [chi_of_mem_fib hx S, ← chi_mul]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.mul_sum, sum_fib_chi (symmDiff_le_sup.trans (Finset.union_subset hU
    Finset.inter_subset_right))]
  simp only [Finset.symmDiff_eq_empty]
  by_cases h : S ∩ T = U
  · simp only [h, ite_true]
    ring
  · simp only [Ne.symm h, h, ite_false]
    ring

/-! ### Elementary facts -/

lemma eq_one_or_eq_neg_one_of_sq {y : ℝ} (h : y ^ 2 = 1) : y = 1 ∨ y = -1 := by
  have : (y - 1) * (y + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h1 | h1
  · left; linarith
  · right; linarith

lemma sgn_eq_of_add_ne_zero {u : ℤˣ} {l : ℝ} (hl : l ^ 2 = 1) (h : sgn u + l ≠ 0) :
    sgn u = l := by
  rcases eq_one_or_eq_neg_one_of_sq hl with rfl | rfl <;>
    rcases sgn_eq_one_or u with hu | hu <;> rw [hu] at h ⊢ <;> norm_num at h

/-- An affine function equal to `±1` off fewer than a quarter of the points is `±1` everywhere. -/
lemma sq_eq_one_of_degLE_one {L : (ι → ℤˣ) → ℝ} (hL : DegLE L 1)
    (hcard : 4 * (univ.filter fun x => L x ^ 2 ≠ 1).card < 2 ^ Fintype.card ι)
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
  rw [heq, show (2 : ℕ) ^ 2 = 4 by norm_num] at h1
  omega

/-- A product of `|s|` functions of degree at most one has degree at most `|s|`. -/
lemma degLE_prod_card {α : Type*} [DecidableEq α] (s : Finset α) {f : α → (ι → ℤˣ) → ℝ}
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

variable {φ : (ι → ℤˣ) → ℝ} {T : Finset ι}

lemma degLE_of_max (hmax : ∀ S, fourier φ S ≠ 0 → S.card ≤ T.card) : DegLE φ T.card :=
  fun S hS => by
    by_contra h
    exact absurd (hmax S h) (not_le.mpr hS)

/-- On every fiber the top coefficient is `2^{|T|} φ̂(T)`. -/
lemma sum_fib_chi_top (hmax : ∀ S, fourier φ S ≠ 0 → S.card ≤ T.card) (z : ι → ℤˣ) :
    ∑ x ∈ fib T z, chi T x * φ x = 2 ^ T.card * fourier φ T := by
  rw [sum_fib_chi_mul subset_rfl, Finset.sum_eq_single T]
  · simp
  · intro S _ hST
    by_cases h : S ∩ T = T
    · have hsub : T ⊆ S := h ▸ Finset.inter_subset_left
      have h0 : fourier φ S = 0 := by
        by_contra hne
        exact hST (Finset.eq_of_subset_of_card_le hsub (hmax S hne)).symm
      simp [h0]
    · simp [h]
  · simp

/-- Every fiber contains a support point. -/
lemma exists_mem_fib_ne_zero (hT : fourier φ T ≠ 0)
    (hmax : ∀ S, fourier φ S ≠ 0 → S.card ≤ T.card) (z : ι → ℤˣ) :
    ∃ x ∈ fib T z, φ x ≠ 0 := by
  by_contra hc
  push Not at hc
  have h := sum_fib_chi_top hmax z
  rw [Finset.sum_eq_zero fun x hx => by rw [hc x hx, mul_zero]] at h
  exact mul_ne_zero (pow_ne_zero _ two_ne_zero) hT h.symm

/-- The coefficients one level below the top are affine in the fiber. -/
lemma degLE_sum_fib_erase (hmax : ∀ S, fourier φ S ≠ 0 → S.card ≤ T.card) {j : ι}
    (hj : j ∈ T) : DegLE (fun z => ∑ x ∈ fib T z, chi (T.erase j) x * φ x) 1 := by
  refine DegLE.congr ?_ (fun z => (sum_fib_chi_mul (Finset.erase_subset j T) φ z).symm)
  refine DegLE.const_mul (DegLE.sum fun S _ => ?_) _
  by_cases h : S ∩ T = T.erase j
  · by_cases h0 : fourier φ S = 0
    · exact (degLE_zero_fun 1).congr fun z => by simp [h0]
    · have hcard : (S \ T).card ≤ 1 := by
        have h1 := Finset.card_sdiff_add_card_inter S T
        have h2 := hmax S h0
        have h3 : 1 ≤ T.card := Finset.card_pos.mpr ⟨j, hj⟩
        rw [h, Finset.card_erase_of_mem hj] at h1
        omega
      exact (((degLE_chi (S \ T)).mono hcard).const_mul (fourier φ S)).congr fun z => by
        simp [h]
  · exact (degLE_zero_fun 1).congr fun z => by simp [h]

/-- The normalized coefficient `L_j(z) = (2^{|T|} φ̂(T))⁻¹ ∑_{x ∈ fiber z} χ_{T∖j}(x) φ(x)`. -/
noncomputable def fibLin (φ : (ι → ℤˣ) → ℝ) (T : Finset ι) (j : ι) (z : ι → ℤˣ) : ℝ :=
  (2 ^ T.card * fourier φ T)⁻¹ * ∑ x ∈ fib T z, chi (T.erase j) x * φ x

/-- The model `φ₀ = φ̂(T) ∏_{j ∈ T} (x_j + L_j)`. -/
noncomputable def fibModel (φ : (ι → ℤˣ) → ℝ) (T : Finset ι) (x : ι → ℤˣ) : ℝ :=
  fourier φ T * ∏ j ∈ T, (sgn (x j) + fibLin φ T j x)

lemma fibLin_of_mem {z x : ι → ℤˣ} (h : x ∈ fib T z) (j : ι) :
    fibLin φ T j x = fibLin φ T j z := by
  rw [fibLin, fibLin, fib_eq_of_mem h]

lemma degLE_fibLin (hmax : ∀ S, fourier φ S ≠ 0 → S.card ≤ T.card) {j : ι} (hj : j ∈ T) :
    DegLE (fibLin φ T j) 1 :=
  (degLE_sum_fib_erase hmax hj).const_mul _

lemma degLE_fibModel (hmax : ∀ S, fourier φ S ≠ 0 → S.card ≤ T.card) :
    DegLE (fibModel φ T) T.card := by
  refine (degLE_prod_card T fun j hj => ?_).const_mul (fourier φ T)
  have h1 : DegLE (chi {j}) 1 := by simpa using degLE_chi ({j} : Finset ι)
  exact (h1.add (degLE_fibLin hmax hj)).congr fun x => by rw [chi_singleton]

/-- A fiber on which `φ` vanishes off one point `v`. -/
lemma sum_fib_single {z v : ι → ℤˣ} (hv : v ∈ fib T z)
    (h0 : ∀ x ∈ fib T z, x ≠ v → φ x = 0) (g : (ι → ℤˣ) → ℝ → ℝ) (hg : ∀ x, g x 0 = 0) :
    ∑ x ∈ fib T z, g x (φ x) = g v (φ v) := by
  refine Finset.sum_eq_single v (fun x hx hxv => ?_) (fun h => absurd hv h)
  rw [h0 x hx hxv, hg]

lemma fibLin_of_single (hmax : ∀ S, fourier φ S ≠ 0 → S.card ≤ T.card) (hT : fourier φ T ≠ 0)
    {z v : ι → ℤˣ} (hv : v ∈ fib T z) (h0 : ∀ x ∈ fib T z, x ≠ v → φ x = 0)
    {j : ι} (hj : j ∈ T) : fibLin φ T j z = sgn (v j) := by
  have ha := sum_fib_chi_top hmax z
  rw [sum_fib_single hv h0 (fun x q => chi T x * q) (fun x => mul_zero _)] at ha
  have hb := sum_fib_single hv h0 (fun x q => chi (T.erase j) x * q) (fun x => mul_zero _)
  rw [fibLin, hb, ← ha, chi_eq_mul_erase hj v]
  have hne : sgn (v j) * chi (T.erase j) v * φ v ≠ 0 := by
    rw [← chi_eq_mul_erase hj v, ha]
    exact mul_ne_zero (pow_ne_zero _ two_ne_zero) hT
  rw [inv_mul_eq_iff_eq_mul₀ hne]
  linear_combination (-(chi (T.erase j) v * φ v)) * sgn_mul_self (v j)

/-- On a fiber where `φ` vanishes off one point, `φ₀ = φ`. -/
lemma fibModel_of_single (hmax : ∀ S, fourier φ S ≠ 0 → S.card ≤ T.card)
    (hT : fourier φ T ≠ 0) {z v : ι → ℤˣ} (hv : v ∈ fib T z)
    (h0 : ∀ x ∈ fib T z, x ≠ v → φ x = 0) {x : ι → ℤˣ} (hx : x ∈ fib T z) :
    fibModel φ T x = φ x := by
  have hL : ∀ j ∈ T, fibLin φ T j x = sgn (v j) := fun j hj => by
    rw [fibLin_of_mem hx, fibLin_of_single hmax hT hv h0 hj]
  rw [fibModel, Finset.prod_congr rfl fun j hj => by rw [hL j hj]]
  by_cases hxv : x = v
  · subst hxv
    have ha := sum_fib_chi_top hmax z
    rw [sum_fib_single hv h0 (fun x q => chi T x * q) (fun x => mul_zero _)] at ha
    have hp : ∏ j ∈ T, (sgn (x j) + sgn (x j)) = 2 ^ T.card * chi T x := by
      rw [chi, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => by ring
    rw [hp, ← mul_assoc, mul_comm (fourier φ T), ← ha]
    linear_combination (φ x) * chi_mul_self T x
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ v i := by
      by_contra hc
      push Not at hc
      exact hxv (funext hc)
    have hiT : i ∈ T := by
      by_contra hiT
      exact hi ((mem_fib.mp hx i hiT).trans (mem_fib.mp hv i hiT).symm)
    rw [Finset.prod_eq_zero hiT (by rw [sgn_eq_neg_of_ne hi]; ring), mul_zero,
      h0 x hx hxv]

/-- If every `L_j` is a sign on the fiber of `z`, then `φ₀` has at most one support point there. -/
lemma eq_of_fibModel_ne_zero {z x y : ι → ℤˣ} (hL : ∀ j ∈ T, fibLin φ T j z ^ 2 = 1)
    (hx : x ∈ fib T z) (hy : y ∈ fib T z) (hx0 : fibModel φ T x ≠ 0)
    (hy0 : fibModel φ T y ≠ 0) : x = y := by
  have key : ∀ w ∈ fib T z, fibModel φ T w ≠ 0 → ∀ j ∈ T, sgn (w j) = fibLin φ T j z := by
    intro w hw hw0 j hj
    have hprod := right_ne_zero_of_mul hw0
    rw [Finset.prod_ne_zero_iff] at hprod
    have := hprod j hj
    rw [fibLin_of_mem hw] at this
    exact sgn_eq_of_add_ne_zero (hL j hj) this
  funext i
  by_cases hi : i ∈ T
  · exact sgn_injective ((key x hx hx0 i hi).trans (key y hy hy0 i hi).symm)
  · exact (mem_fib.mp hx i hi).trans (mem_fib.mp hy i hi).symm

/-- A fiber with exactly one support point. -/
lemma exists_single_of_card_eq_one {z : ι → ℤˣ}
    (h : ((fib T z).filter fun x => φ x ≠ 0).card = 1) :
    ∃ v ∈ fib T z, ∀ x ∈ fib T z, x ≠ v → φ x = 0 := by
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h
  have hvmem : v ∈ (fib T z).filter fun x => φ x ≠ 0 := by
    rw [hv]
    exact Finset.mem_singleton_self v
  refine ⟨v, (Finset.mem_filter.mp hvmem).1, fun x hx hxv => ?_⟩
  by_contra hx0
  have : x ∈ (fib T z).filter fun x => φ x ≠ 0 := Finset.mem_filter.mpr ⟨hx, hx0⟩
  rw [hv, Finset.mem_singleton] at this
  exact hxv this

/-- The support gap when `T` is a nonzero mask of maximal size. Fibers with a single support
point are good; the bad fibers number `B`, and `φ - φ₀` is supported on the bad fibers. -/
theorem gap_of_max (hT : fourier φ T ≠ 0) (hmax : ∀ S, fourier φ S ≠ 0 → S.card ≤ T.card) :
    2 ^ T.card * (univ.filter fun x => φ x ≠ 0).card = 2 ^ Fintype.card ι ∨
      5 * 2 ^ Fintype.card ι ≤ 4 * (2 ^ T.card * (univ.filter fun x => φ x ≠ 0).card) := by
  set N := (univ.filter fun x => φ x ≠ 0).card with hN
  set c : (ι → ℤˣ) → ℕ := fun z => ((fib T z).filter fun x => φ x ≠ 0).card with hc
  have hsumc : ∑ z, c z = 2 ^ T.card * N := sum_card_fib T _
  have hc1 : ∀ z, 1 ≤ c z := by
    intro z
    obtain ⟨x, hx, hx0⟩ := exists_mem_fib_ne_zero hT hmax z
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hx0⟩⟩
  have hcube : ∑ _z : ι → ℤˣ, (1 : ℕ) = 2 ^ Fintype.card ι := by simp
  set B := univ.filter fun z => c z ≠ 1 with hB
  have hBsum : 2 ^ Fintype.card ι + B.card ≤ 2 ^ T.card * N := by
    rw [← hsumc, ← hcube, hB, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    have := hc1 z
    split_ifs <;> omega
  by_cases hlt : 5 * 2 ^ Fintype.card ι ≤ 4 * (2 ^ T.card * N)
  · exact Or.inr hlt
  left
  push Not at hlt
  have hB4 : 4 * B.card < 2 ^ Fintype.card ι := by omega
  have hsingle : ∀ z, z ∉ B → ∃ v ∈ fib T z, ∀ x ∈ fib T z, x ≠ v → φ x = 0 := by
    intro z hz
    refine exists_single_of_card_eq_one ?_
    simpa [hB] using hz
  have hL : ∀ j ∈ T, ∀ z, fibLin φ T j z ^ 2 = 1 := by
    intro j hj
    refine sq_eq_one_of_degLE_one (degLE_fibLin hmax hj) (lt_of_le_of_lt ?_ hB4)
    refine Nat.mul_le_mul_left _ (Finset.card_le_card fun z hz => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    by_contra hzB
    obtain ⟨v, hv, h0⟩ := hsingle z hzB
    exact hz (by rw [fibLin_of_single hmax hT hv h0 hj, sgn_sq])
  have hD : ∀ x, φ x = fibModel φ T x := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x₀, hx₀⟩ := hcon
    have hDdeg : DegLE (fun x => φ x + (-1) * fibModel φ T x) T.card :=
      (degLE_of_max hmax).add ((degLE_fibModel hmax).const_mul (-1))
    have hx₀' : φ x₀ + (-1) * fibModel φ T x₀ ≠ 0 := fun h => hx₀ (by linarith)
    have hsupp := card_support_ge hDdeg hx₀'
    set M := (univ.filter fun x => φ x + (-1) * fibModel φ T x ≠ 0).card with hM
    set d : (ι → ℤˣ) → ℕ :=
      fun z => ((fib T z).filter fun x => φ x + (-1) * fibModel φ T x ≠ 0).card with hd
    have hsumd : ∑ z, d z = 2 ^ T.card * M := sum_card_fib T _
    have hdz : ∀ z, d z + 1 ≤ c z + 2 * (if c z ≠ 1 then 1 else 0) := by
      intro z
      by_cases hz : c z = 1
      · obtain ⟨v, hv, h0⟩ := exists_single_of_card_eq_one hz
        have hdz0 : d z = 0 := by
          refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x hx => ?_)
          rw [fibModel_of_single hmax hT hv h0 hx]
          simp
        rw [hdz0, hz]
        simp
      · have hsub : ((fib T z).filter fun x => φ x + (-1) * fibModel φ T x ≠ 0) ⊆
            ((fib T z).filter fun x => φ x ≠ 0) ∪
              ((fib T z).filter fun x => fibModel φ T x ≠ 0) := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_union] at hx ⊢
          by_cases h1 : φ x = 0
          · right
            refine ⟨hx.1, fun h2 => hx.2 ?_⟩
            rw [h1, h2]
            ring
          · left
            exact ⟨hx.1, h1⟩
        have hle1 : ((fib T z).filter fun x => fibModel φ T x ≠ 0).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro x hx y hy
          simp only [Finset.mem_filter] at hx hy
          exact eq_of_fibModel_ne_zero (fun j hj => hL j hj z) hx.1 hy.1 hx.2 hy.2
        have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        rw [ite_eq_left hz]
        simp only [hd, hc] at h2 ⊢
        omega
    have h2 := Finset.sum_le_sum fun z (_ : z ∈ (univ : Finset (ι → ℤˣ))) => hdz z
    have e1 : ∑ z, (d z + 1) = 2 ^ T.card * M + 2 ^ Fintype.card ι := by
      rw [Finset.sum_add_distrib, hsumd, hcube]
    have e2 : ∑ z, (c z + 2 * (if c z ≠ 1 then 1 else 0)) = 2 ^ T.card * N + 2 * B.card := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter, hsumc]
    rw [e1, e2] at h2
    linarith
  have hc_le : ∀ z, c z ≤ 1 := by
    intro z
    rw [Finset.card_le_one]
    intro x hx y hy
    simp only [Finset.mem_filter] at hx hy
    exact eq_of_fibModel_ne_zero (fun j hj => hL j hj z) hx.1 hy.1 (by rw [← hD]; exact hx.2)
      (by rw [← hD]; exact hy.2)
  rw [← hsumc, ← hcube]
  exact Finset.sum_congr rfl fun z _ => le_antisymm (hc_le z) (hc1 z)

end MaxMask

end SupportGap

open SupportGap

/-- **Real support gap.** A nonzero real polynomial of degree at most `s` has support density
exactly `2^{-s}` or at least `(5/4) 2^{-s}`. -/
theorem support_gap {φ : (ι → ℤˣ) → ℝ} {s : ℕ} (hs : DegLE φ s) {x₀ : ι → ℤˣ} (hx₀ : φ x₀ ≠ 0) :
    2 ^ s * (univ.filter fun x => φ x ≠ 0).card = 2 ^ Fintype.card ι ∨
      5 * 2 ^ Fintype.card ι ≤ 4 * (2 ^ s * (univ.filter fun x => φ x ≠ 0).card) := by
  obtain ⟨S₀, hS₀⟩ := exists_fourier_ne_zero hx₀
  have hne : (univ.filter fun S : Finset ι => fourier φ S ≠ 0).Nonempty := ⟨S₀, by simp [hS₀]⟩
  obtain ⟨T, hT, hTmax⟩ := Finset.exists_max_image _ Finset.card hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT hTmax
  have hTs : T.card ≤ s := by
    by_contra h
    exact hT (hs T (not_le.mp h))
  rcases Nat.lt_or_ge T.card s with hlt | hge
  · right
    have h1 := card_support_ge (degLE_of_max hTmax) hx₀
    have h2 : 2 * 2 ^ T.card ≤ 2 ^ s := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) hlt
    have h3 := Nat.mul_le_mul_right (univ.filter fun x => φ x ≠ 0).card h2
    rw [mul_assoc] at h3
    omega
  · rw [← le_antisymm hTs hge]
    exact gap_of_max hT hTmax

/-- **Cube sections** (Odlyzko): a linear system of rank `a` on `m` signs has at most `2^{m-a}`
sign solutions. Here the system is `∑ⱼ xⱼ • v j = w` with `v : ι → κ → ℝ`, and the rank is the
dimension of the span of the `v j`. -/
theorem card_cube_section_le {κ : Type*} [Fintype κ] (v : ι → κ → ℝ) (w : κ → ℝ) :
    (univ.filter fun x : ι → ℤˣ => ∑ j, ((x j : ℤ) : ℝ) • v j = w).card *
        2 ^ Module.finrank ℝ (Submodule.span ℝ (Set.range v)) ≤ 2 ^ Fintype.card ι := by
  obtain ⟨κ', a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ v
  have : Finite κ' := Finite.of_injective a ha
  have : Fintype κ' := Fintype.ofFinite κ'
  have hIcard : (univ.image a).card = Module.finrank ℝ (Submodule.span ℝ (Set.range v)) := by
    rw [← hspan, finrank_span_eq_card hli, Finset.card_image_of_injective _ ha, Finset.card_univ]
  rw [← hIcard]
  refine card_mul_le_of_fib fun x hx y hy hxy => ?_
  simp only [mem_filter, mem_univ, true_and] at hx hy
  have h1 : ∑ j, (((x j : ℤ) : ℝ) - ((y j : ℤ) : ℝ)) • v j = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hx, hy, sub_self]
  rw [← Finset.sum_subset (Finset.subset_univ (univ.image a))
    (fun j _ hj => by rw [hxy j hj, sub_self, zero_smul]),
    Finset.sum_image (fun k _ k' _ h => ha h)] at h1
  have h2 := Fintype.linearIndependent_iff.mp hli _ h1
  funext i
  by_cases hi : i ∈ univ.image a
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hi
    exact Units.ext (Int.cast_injective (sub_eq_zero.mp (h2 k)))
  · exact hxy i hi

end MaximalRelevantVariables
