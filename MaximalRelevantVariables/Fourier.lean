module

public import Mathlib

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# Fourier analysis on a finite sign cube

Functions `(ι → ℤˣ) → ℝ` on the sign cube indexed by a finite type `ι`, their expansion in the
characters `χ_S(x) = ∏_{i ∈ S} xᵢ`, Parseval's identity, and degree bounds.
-/

open Finset

namespace MaximalRelevantVariables

/-- The real number `±1` represented by a sign. -/
def sgn (u : ℤˣ) : ℝ := ((u : ℤ) : ℝ)

@[simp] lemma sgn_one : sgn 1 = 1 := by simp [sgn]

@[simp] lemma sgn_neg (u : ℤˣ) : sgn (-u) = -sgn u := by simp [sgn]

lemma sgn_mul (u v : ℤˣ) : sgn (u * v) = sgn u * sgn v := by simp [sgn]

lemma sgn_eq_one_or (u : ℤˣ) : sgn u = 1 ∨ sgn u = -1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [sgn]

@[simp] lemma sgn_mul_self (u : ℤˣ) : sgn u * sgn u = 1 := by
  rcases sgn_eq_one_or u with h | h <;> rw [h] <;> norm_num

@[simp] lemma sgn_sq (u : ℤˣ) : sgn u ^ 2 = 1 := by rw [sq, sgn_mul_self]

lemma sgn_ne_zero (u : ℤˣ) : sgn u ≠ 0 := by
  rcases sgn_eq_one_or u with h | h <;> rw [h] <;> norm_num

lemma sgn_injective : Function.Injective sgn := by
  intro u v h
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
  all_goals first | rfl | (exfalso; norm_num [sgn] at h)

lemma sum_sgn : ∑ u : ℤˣ, sgn u = 0 := by
  have h := Equiv.sum_comp (Equiv.neg ℤˣ) sgn
  simp only [Equiv.neg_apply, sgn_neg, Finset.sum_neg_distrib] at h
  linarith

lemma units_ne_neg_self (u : ℤˣ) : u ≠ -u := by
  intro h
  have := congrArg sgn h
  rw [sgn_neg] at this
  exact sgn_ne_zero u (by linarith)

lemma neg_units_ne_self (u : ℤˣ) : -u ≠ u := fun h => units_ne_neg_self u h.symm

lemma sgn_eq_neg_of_ne {u v : ℤˣ} (h : u ≠ v) : sgn v = -sgn u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
  all_goals first | exact absurd rfl h | simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The character `χ_S(x) = ∏_{i ∈ S} xᵢ`. -/
def chi (S : Finset ι) (x : ι → ℤˣ) : ℝ := ∏ i ∈ S, sgn (x i)

@[simp] lemma chi_empty (x : ι → ℤˣ) : chi ∅ x = 1 := by simp [chi]

lemma chi_singleton (i : ι) (x : ι → ℤˣ) : chi {i} x = sgn (x i) := by simp [chi]

lemma chi_eq_prod_ite (S : Finset ι) (x : ι → ℤˣ) :
    chi S x = ∏ i, if i ∈ S then sgn (x i) else 1 := by
  rw [chi, Finset.prod_ite_mem univ S]
  simp

lemma chi_mul (S T : Finset ι) (x : ι → ℤˣ) : chi S x * chi T x = chi (symmDiff S T) x := by
  rw [chi_eq_prod_ite, chi_eq_prod_ite, chi_eq_prod_ite, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT, Finset.mem_symmDiff]

lemma chi_mul_self (S : Finset ι) (x : ι → ℤˣ) : chi S x * chi S x = 1 := by
  rw [chi_mul, symmDiff_self, Finset.bot_eq_empty, chi_empty]

lemma chi_eq_one_or (S : Finset ι) (x : ι → ℤˣ) : chi S x = 1 ∨ chi S x = -1 := by
  have h := chi_mul_self S x
  have : (chi S x - 1) * (chi S x + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · left; linarith
  · right; linarith

lemma chi_ne_zero (S : Finset ι) (x : ι → ℤˣ) : chi S x ≠ 0 := by
  rcases chi_eq_one_or S x with h | h <;> rw [h] <;> norm_num

lemma chi_update_of_mem {S : Finset ι} {i : ι} (hi : i ∈ S) (x : ι → ℤˣ) (v : ℤˣ) :
    chi S (Function.update x i v) = sgn v * chi (S.erase i) x := by
  rw [chi, ← Finset.mul_prod_erase S _ hi, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

lemma chi_update_of_notMem {S : Finset ι} {i : ι} (hi : i ∉ S) (x : ι → ℤˣ) (v : ℤˣ) :
    chi S (Function.update x i v) = chi S x := by
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (fun h : j = i => hi (h ▸ hj))]

lemma chi_eq_mul_erase {S : Finset ι} {i : ι} (hi : i ∈ S) (x : ι → ℤˣ) :
    chi S x = sgn (x i) * chi (S.erase i) x := by
  rw [chi, ← Finset.mul_prod_erase S _ hi]
  rfl

/-- Flip the `i`-th sign. -/
def flip (i : ι) (x : ι → ℤˣ) : ι → ℤˣ := Function.update x i (-x i)

lemma flip_flip (i : ι) (x : ι → ℤˣ) : flip i (flip i x) = x := by
  funext j
  by_cases h : j = i
  · subst h; simp [flip]
  · simp [flip, Function.update_of_ne h]

/-- Flipping a sign is an involution of the cube. -/
def flipEquiv (i : ι) : (ι → ℤˣ) ≃ (ι → ℤˣ) where
  toFun := flip i
  invFun := flip i
  left_inv := flip_flip i
  right_inv := flip_flip i

lemma chi_flip_of_mem {S : Finset ι} {i : ι} (hi : i ∈ S) (x : ι → ℤˣ) :
    chi S (flip i x) = -chi S x := by
  rw [flip, chi_update_of_mem hi, chi_eq_mul_erase hi x, sgn_neg]
  ring

lemma chi_flip_of_notMem {S : Finset ι} {i : ι} (hi : i ∉ S) (x : ι → ℤˣ) :
    chi S (flip i x) = chi S x := chi_update_of_notMem hi x _

/-- Sum of a function that changes sign under a flip vanishes. -/
lemma sum_eq_zero_of_flip_neg (i : ι) (g : (ι → ℤˣ) → ℝ) (hg : ∀ x, g (flip i x) = -g x) :
    ∑ x, g x = 0 := by
  have h := (flipEquiv i).sum_comp g
  simp only [flipEquiv, Equiv.coe_fn_mk, hg, Finset.sum_neg_distrib] at h
  linarith

lemma card_cube : Fintype.card (ι → ℤˣ) = 2 ^ Fintype.card ι := by
  rw [Fintype.card_fun, Fintype.card_units_int]

lemma sum_chi (S : Finset ι) :
    ∑ x : ι → ℤˣ, chi S x = if S = ∅ then (2 : ℝ) ^ Fintype.card ι else 0 := by
  split_ifs with h
  · subst h
    simp only [chi_empty, Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul, mul_one]
    push_cast
    ring
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr h
    exact sum_eq_zero_of_flip_neg i _ (chi_flip_of_mem hi)

/-- Orthogonality of characters. -/
lemma sum_chi_mul_chi (S T : Finset ι) :
    ∑ x : ι → ℤˣ, chi S x * chi T x = if S = T then (2 : ℝ) ^ Fintype.card ι else 0 := by
  simp_rw [chi_mul, sum_chi, Finset.symmDiff_eq_empty]

/-- Dual orthogonality of characters. -/
lemma sum_chi_mul_chi_dual (x y : ι → ℤˣ) :
    ∑ S : Finset ι, chi S x * chi S y = if x = y then (2 : ℝ) ^ Fintype.card ι else 0 := by
  have h : ∀ S : Finset ι, chi S x * chi S y = ∏ i ∈ S, (sgn (x i) * sgn (y i)) := by
    intro S
    simp [chi, Finset.prod_mul_distrib]
  simp_rw [h]
  rw [← Finset.powerset_univ, ← Finset.prod_one_add]
  split_ifs with hxy
  · subst hxy
    simp only [sgn_mul_self, Finset.prod_const, Finset.card_univ]
    norm_num
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hc
      push Not at hc
      exact hxy (funext hc)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rcases Int.units_eq_one_or (x i) with hx | hx <;>
      rcases Int.units_eq_one_or (y i) with hy | hy <;>
      simp_all [sgn]

/-- The Fourier coefficient `f̂(S) = 𝔼[f χ_S]`. -/
noncomputable def fourier (φ : (ι → ℤˣ) → ℝ) (S : Finset ι) : ℝ :=
  ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ x, φ x * chi S x

lemma two_pow_card_pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity

lemma two_pow_card_ne_zero : ((2 : ℝ) ^ Fintype.card ι) ≠ 0 := two_pow_card_pos.ne'

lemma sum_mul_chi_eq (φ : (ι → ℤˣ) → ℝ) (S : Finset ι) :
    ∑ x, φ x * chi S x = (2 : ℝ) ^ Fintype.card ι * fourier φ S := by
  rw [fourier, ← mul_assoc, mul_inv_cancel₀ two_pow_card_ne_zero, one_mul]

/-- Fourier expansion: every function is a combination of characters. -/
theorem fourier_expansion (φ : (ι → ℤˣ) → ℝ) (x : ι → ℤˣ) :
    φ x = ∑ S : Finset ι, fourier φ S * chi S x := by
  have h : ∀ S : Finset ι, fourier φ S * chi S x =
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ y, φ y * (chi S y * chi S x) := by
    intro S
    rw [fourier, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun y _ => by ring
  simp_rw [h]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_chi_mul_chi_dual, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  field_simp

/-- Uniqueness of the Fourier expansion. -/
theorem fourier_of_eq_sum {φ : (ι → ℤˣ) → ℝ} {c : Finset ι → ℝ}
    (h : ∀ x, φ x = ∑ S, c S * chi S x) (T : Finset ι) : fourier φ T = c T := by
  have h1 : ∑ x, φ x * chi T x = ∑ S, c S * ∑ x, chi S x * chi T x := by
    simp_rw [h, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [fourier, h1]
  simp_rw [sum_chi_mul_chi, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp

lemma eq_zero_of_fourier_eq_zero {φ : (ι → ℤˣ) → ℝ} (h : ∀ S, fourier φ S = 0) (x : ι → ℤˣ) :
    φ x = 0 := by
  rw [fourier_expansion φ x]
  simp [h]

lemma exists_fourier_ne_zero {φ : (ι → ℤˣ) → ℝ} {x : ι → ℤˣ} (hx : φ x ≠ 0) :
    ∃ S, fourier φ S ≠ 0 := by
  by_contra h
  push Not at h
  exact hx (eq_zero_of_fourier_eq_zero h x)

lemma exists_ne_zero_of_fourier_ne_zero {φ : (ι → ℤˣ) → ℝ} {S : Finset ι}
    (h : fourier φ S ≠ 0) : ∃ x, φ x ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  simp [fourier, hc]

/-- Parseval's identity. -/
theorem sum_mul_eq (φ ψ : (ι → ℤˣ) → ℝ) :
    ∑ x, φ x * ψ x = (2 : ℝ) ^ Fintype.card ι * ∑ S, fourier φ S * fourier ψ S := by
  have h1 : ∑ x, φ x * ψ x = ∑ S, fourier φ S * ∑ x, chi S x * ψ x := by
    conv_lhs => arg 2; ext x; rw [fourier_expansion φ x]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have : ∑ x, chi S x * ψ x = (2 : ℝ) ^ Fintype.card ι * fourier ψ S := by
    rw [← sum_mul_chi_eq]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [this]
  ring

theorem sum_sq_eq (φ : (ι → ℤˣ) → ℝ) :
    ∑ x, φ x ^ 2 = (2 : ℝ) ^ Fintype.card ι * ∑ S, fourier φ S ^ 2 := by
  simp_rw [sq]
  exact sum_mul_eq φ φ

/-! ### Linearity of the Fourier transform -/

lemma fourier_add (φ ψ : (ι → ℤˣ) → ℝ) (S : Finset ι) :
    fourier (fun x => φ x + ψ x) S = fourier φ S + fourier ψ S := by
  simp only [fourier, add_mul, Finset.sum_add_distrib, mul_add]

lemma fourier_const_mul (a : ℝ) (φ : (ι → ℤˣ) → ℝ) (S : Finset ι) :
    fourier (fun x => a * φ x) S = a * fourier φ S := by
  simp only [fourier, mul_assoc, ← Finset.mul_sum]
  ring

lemma fourier_sum {α : Type*} (s : Finset α) (φ : α → (ι → ℤˣ) → ℝ) (S : Finset ι) :
    fourier (fun x => ∑ j ∈ s, φ j x) S = ∑ j ∈ s, fourier (φ j) S := by
  simp only [fourier, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]

lemma fourier_zero (S : Finset ι) : fourier (fun _ => (0 : ℝ)) S = 0 := by simp [fourier]

lemma fourier_chi (S T : Finset ι) : fourier (chi S) T = if S = T then 1 else 0 := by
  rw [fourier, sum_chi_mul_chi]
  split_ifs
  · field_simp
  · simp

/-! ### Degree -/

/-- `φ` has real multilinear degree at most `k`. -/
def DegLE (φ : (ι → ℤˣ) → ℝ) (k : ℕ) : Prop := ∀ S : Finset ι, k < S.card → fourier φ S = 0

lemma DegLE.mono {φ : (ι → ℤˣ) → ℝ} {k k' : ℕ} (h : DegLE φ k) (hk : k ≤ k') : DegLE φ k' :=
  fun S hS => h S (lt_of_le_of_lt hk hS)

lemma DegLE.congr {φ ψ : (ι → ℤˣ) → ℝ} {k : ℕ} (h : DegLE φ k) (hφψ : ∀ x, φ x = ψ x) :
    DegLE ψ k := by
  have : φ = ψ := funext hφψ
  exact this ▸ h

lemma DegLE.add {φ ψ : (ι → ℤˣ) → ℝ} {k : ℕ} (hφ : DegLE φ k) (hψ : DegLE ψ k) :
    DegLE (fun x => φ x + ψ x) k := fun S hS => by rw [fourier_add, hφ S hS, hψ S hS, add_zero]

lemma DegLE.const_mul {φ : (ι → ℤˣ) → ℝ} {k : ℕ} (hφ : DegLE φ k) (a : ℝ) :
    DegLE (fun x => a * φ x) k := fun S hS => by rw [fourier_const_mul, hφ S hS, mul_zero]

lemma DegLE.sum {α : Type*} {s : Finset α} {φ : α → (ι → ℤˣ) → ℝ} {k : ℕ}
    (h : ∀ j ∈ s, DegLE (φ j) k) : DegLE (fun x => ∑ j ∈ s, φ j x) k := fun S hS => by
  rw [fourier_sum]
  exact Finset.sum_eq_zero fun j hj => h j hj S hS

lemma degLE_zero_fun (k : ℕ) : DegLE (fun _ : ι → ℤˣ => (0 : ℝ)) k := fun S _ => fourier_zero S

lemma degLE_chi (S : Finset ι) : DegLE (chi S) S.card := fun T hT => by
  have hST : S ≠ T := by
    rintro rfl
    exact lt_irrefl _ hT
  simp [fourier_chi, hST]

lemma degLE_const (c : ℝ) (k : ℕ) : DegLE (fun _ : ι → ℤˣ => c) k := by
  have h := (degLE_chi (∅ : Finset ι)).const_mul c
  refine (h.congr fun x => by simp).mono (by simp)

lemma degLE_iff_exists (φ : (ι → ℤˣ) → ℝ) (k : ℕ) :
    DegLE φ k ↔ ∃ c : Finset ι → ℝ, (∀ S, k < S.card → c S = 0) ∧
      ∀ x, φ x = ∑ S, c S * chi S x := by
  constructor
  · intro h
    exact ⟨fourier φ, h, fourier_expansion φ⟩
  · rintro ⟨c, hc, hφ⟩ S hS
    rw [fourier_of_eq_sum hφ S]
    exact hc S hS

lemma card_symmDiff_le (S T : Finset ι) : (symmDiff S T).card ≤ S.card + T.card := by
  calc (symmDiff S T).card ≤ (S ∪ T).card := Finset.card_le_card (by
        intro i hi
        rw [Finset.mem_symmDiff] at hi
        rw [Finset.mem_union]
        tauto)
    _ ≤ S.card + T.card := Finset.card_union_le S T

/-- The degree of a product is at most the sum of the degrees. -/
lemma DegLE.mul {φ ψ : (ι → ℤˣ) → ℝ} {a b : ℕ} (hφ : DegLE φ a) (hψ : DegLE ψ b) :
    DegLE (fun x => φ x * ψ x) (a + b) := by
  have hexp : ∀ x, φ x * ψ x =
      ∑ S : Finset ι, ∑ T : Finset ι, fourier φ S * fourier ψ T * chi (symmDiff S T) x := by
    intro x
    rw [fourier_expansion φ x, fourier_expansion ψ x, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
    rw [← chi_mul]
    ring
  refine DegLE.congr ?_ (fun x => (hexp x).symm)
  refine DegLE.sum fun S _ => DegLE.sum fun T _ => ?_
  by_cases hS : fourier φ S = 0
  · exact (degLE_zero_fun _).congr fun x => by rw [hS]; ring
  by_cases hT : fourier ψ T = 0
  · exact (degLE_zero_fun _).congr fun x => by rw [hT]; ring
  have hSa : S.card ≤ a := by
    by_contra h
    exact hS (hφ S (not_le.mp h))
  have hTb : T.card ≤ b := by
    by_contra h
    exact hT (hψ T (not_le.mp h))
  exact ((degLE_chi _).mono ((card_symmDiff_le S T).trans (Nat.add_le_add hSa hTb))).const_mul _

/-- A function depending only on the coordinates in `J` has degree at most `|J|`. -/
lemma degLE_of_dependsOn (J : Finset ι) (φ : (ι → ℤˣ) → ℝ)
    (hφ : ∀ x y, (∀ i ∈ J, x i = y i) → φ x = φ y) : DegLE φ J.card := by
  intro S hS
  obtain ⟨i, hiS, hiJ⟩ : ∃ i ∈ S, i ∉ J := by
    by_contra h
    push Not at h
    exact absurd (Finset.card_le_card h) (not_le.mpr hS)
  have hzero : ∑ x, φ x * chi S x = 0 := by
    refine sum_eq_zero_of_flip_neg i _ fun x => ?_
    rw [chi_flip_of_mem hiS]
    have : φ (flip i x) = φ x := by
      refine hφ _ _ fun j hj => ?_
      have hji : j ≠ i := fun h => hiJ (h ▸ hj)
      simp [flip, Function.update_of_ne hji]
    rw [this]
    ring
  rw [fourier, hzero, mul_zero]

/-! ### Pulling back along an injection of index types -/

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma chi_comp_embedding (e : ι ↪ κ) (S : Finset ι) (w : κ → ℤˣ) :
    chi S (fun i => w (e i)) = chi (S.map e) w := by
  rw [chi, chi, Finset.prod_map]

/-- Degree bounds are preserved when the variables are renamed injectively. -/
lemma DegLE.comp_embedding {φ : (ι → ℤˣ) → ℝ} {k : ℕ} (hφ : DegLE φ k) (e : ι ↪ κ) :
    DegLE (fun w : κ → ℤˣ => φ (fun i => w (e i))) k := by
  have hexp : ∀ w : κ → ℤˣ,
      φ (fun i => w (e i)) = ∑ S : Finset ι, fourier φ S * chi (S.map e) w := by
    intro w
    rw [fourier_expansion φ]
    simp_rw [chi_comp_embedding]
  refine DegLE.congr ?_ (fun w => (hexp w).symm)
  refine DegLE.sum fun S _ => ?_
  by_cases hS : fourier φ S = 0
  · exact (degLE_zero_fun _).congr fun x => by rw [hS]; ring
  have hSk : S.card ≤ k := by
    by_contra h
    exact hS (hφ S (not_le.mp h))
  exact ((degLE_chi _).mono (by rw [Finset.card_map]; exact hSk)).const_mul _

end MaximalRelevantVariables
