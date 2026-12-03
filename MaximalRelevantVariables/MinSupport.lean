module

public import MaximalRelevantVariables.Ternary

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace MaximalRelevantVariables

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-!
# Functions of minimum support on the sign cube

A function of degree at most `k` on `n` signs with exactly `2^{n-k}` support points is, up to a
nonzero constant, a signed indicator of a block flat (Part I, pages 4–5 of the paper). The
Fourier coefficients of such block-flat functions are computed explicitly.
-/

/-! ### Signs and constants -/

/-- A sign has absolute value one. -/
lemma abs_sgn (u : ℤˣ) : |sgn u| = 1 := by
  rcases sgn_eq_one_or u with h | h <;> simp [h]

/-- Fourier coefficients of the constant function `1`. -/
lemma fourier_one (S : Finset ι) :
    fourier (fun _ : ι → ℤˣ => (1 : ℝ)) S = if S = ∅ then 1 else 0 := by
  have h := fourier_chi (∅ : Finset ι) S
  have hf : chi (∅ : Finset ι) = fun _ => (1 : ℝ) := funext chi_empty
  rw [hf] at h
  rw [h]
  by_cases hS : S = ∅
  · simp [hS]
  · simp [hS, Ne.symm hS]

/-! ### Functions depending on a set of coordinates -/

/-- A function depending only on the coordinates in `A` has no Fourier mass outside `A`. -/
lemma fourier_eq_zero_of_dependsOn {A : Finset ι} {φ : (ι → ℤˣ) → ℝ}
    (hφ : ∀ x y, (∀ i ∈ A, x i = y i) → φ x = φ y) {S : Finset ι} (hS : ¬ S ⊆ A) :
    fourier φ S = 0 := by
  obtain ⟨i, hiS, hiA⟩ := Finset.not_subset.mp hS
  have hzero : ∑ x, φ x * chi S x = 0 := by
    refine sum_eq_zero_of_flip_neg i _ fun x => ?_
    rw [chi_flip_of_mem hiS]
    have : φ (flip i x) = φ x := by
      refine hφ _ _ fun j hj => ?_
      have hji : j ≠ i := fun h => hiA (h ▸ hj)
      simp [flip, Function.update_of_ne hji]
    rw [this]
    ring
  rw [fourier, hzero, mul_zero]

/-- Multiplying by `χ_U` moves the coefficient of `T` to `T ∆ U`. -/
lemma fourier_mul_chi (φ : (ι → ℤˣ) → ℝ) (U T : Finset ι) :
    fourier (fun x => φ x * chi U x) T = fourier φ (symmDiff T U) := by
  unfold fourier
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_assoc, chi_mul, symmDiff_comm]

/-- Independence: functions of complementary sets of coordinates are uncorrelated. -/
lemma sum_mul_of_dependsOn {A : Finset ι} {φ ψ : (ι → ℤˣ) → ℝ}
    (hφ : ∀ x y, (∀ i ∈ A, x i = y i) → φ x = φ y)
    (hψ : ∀ x y, (∀ i ∉ A, x i = y i) → ψ x = ψ y) :
    ∑ x, φ x * ψ x = (2 : ℝ) ^ Fintype.card ι * (fourier φ ∅ * fourier ψ ∅) := by
  rw [sum_mul_eq, Finset.sum_eq_single ∅]
  · intro S _ hS
    by_cases hSA : S ⊆ A
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have hψ' : ∀ x y, (∀ i ∈ Aᶜ, x i = y i) → ψ x = ψ y :=
        fun x y h => hψ x y fun i hi => h i (Finset.mem_compl.mpr hi)
      have hSA' : ¬ S ⊆ Aᶜ := fun h => Finset.mem_compl.mp (h hi) (hSA hi)
      rw [fourier_eq_zero_of_dependsOn hψ' hSA', mul_zero]
    · rw [fourier_eq_zero_of_dependsOn hφ hSA, zero_mul]
  · simp

/-- Fourier coefficients of a product of functions of complementary sets of coordinates. -/
lemma fourier_mul_of_dependsOn {A : Finset ι} {φ ψ : (ι → ℤˣ) → ℝ}
    (hφ : ∀ x y, (∀ i ∈ A, x i = y i) → φ x = φ y)
    (hψ : ∀ x y, (∀ i ∉ A, x i = y i) → ψ x = ψ y) (S : Finset ι) :
    fourier (fun x => φ x * ψ x) S = fourier φ (S ∩ A) * fourier ψ (S \ A) := by
  have hsplit : ∀ x, chi S x = chi (S ∩ A) x * chi (S \ A) x := by
    intro x
    have h := chi_glue S A x x
    have hg : glue A x x = x := funext fun i => by simp [glue]
    rwa [hg] at h
  have h1 := sum_mul_of_dependsOn (A := A) (φ := fun x => φ x * chi (S ∩ A) x)
    (ψ := fun x => ψ x * chi (S \ A) x)
    (fun x y h => by
      show φ x * chi (S ∩ A) x = φ y * chi (S ∩ A) y
      rw [hφ x y h]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [h i (Finset.mem_inter.mp hi).2])
    (fun x y h => by
      show ψ x * chi (S \ A) x = ψ y * chi (S \ A) y
      rw [hψ x y h]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [h i (Finset.mem_sdiff.mp hi).2])
  have e1 : ∀ (g : (ι → ℤˣ) → ℝ) (U : Finset ι),
      fourier (fun x => g x * chi U x) ∅ = fourier g U := by
    intro g U
    rw [fourier_mul_chi]
    congr 1
    simp
  rw [e1, e1] at h1
  have h2 : ∑ x, φ x * ψ x * chi S x = ∑ x, φ x * chi (S ∩ A) x * (ψ x * chi (S \ A) x) :=
    Finset.sum_congr rfl fun x _ => by rw [hsplit x]; ring
  rw [fourier, h2, h1, ← mul_assoc, inv_mul_cancel₀ two_pow_card_ne_zero, one_mul]

/-- Fourier coefficients of a product of functions of pairwise disjoint sets of coordinates. -/
lemma fourier_prod_of_dependsOn {α : Type*} [DecidableEq α] (s : Finset α) (D : α → Finset ι)
    (hD : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (D a) (D b))
    (g : α → (ι → ℤˣ) → ℝ) (hg : ∀ a ∈ s, ∀ x y, (∀ i ∈ D a, x i = y i) → g a x = g a y)
    (S : Finset ι) :
    fourier (fun x => ∏ a ∈ s, g a x) S =
      if S ⊆ s.biUnion D then ∏ a ∈ s, fourier (g a) (S ∩ D a) else 0 := by
  induction s using Finset.induction_on generalizing S with
  | empty =>
    simp only [Finset.prod_empty, Finset.biUnion_empty, Finset.subset_empty, fourier_one]
  | insert a s ha ih =>
    have hD' : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (D a) (D b) := fun a' ha' b hb hab =>
      hD a' (mem_insert_of_mem ha') b (mem_insert_of_mem hb) hab
    have hg' : ∀ a ∈ s, ∀ x y, (∀ i ∈ D a, x i = y i) → g a x = g a y := fun a' ha' =>
      hg a' (mem_insert_of_mem ha')
    have hdisj : ∀ b ∈ s, Disjoint (D a) (D b) := fun b hb =>
      hD a (mem_insert_self a s) b (mem_insert_of_mem hb) (by rintro rfl; exact ha hb)
    simp_rw [Finset.prod_insert ha]
    rw [fourier_mul_of_dependsOn (A := D a) (hg a (mem_insert_self a s)) ?_ S, ih hD' hg']
    · have hinter : ∀ b ∈ s, (S \ D a) ∩ D b = S ∩ D b := by
        intro b hb
        ext i
        simp only [Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩
          exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩
          exact ⟨⟨h1, Finset.disjoint_right.mp (hdisj b hb) h3⟩, h3⟩
      have hsub : S \ D a ⊆ s.biUnion D ↔ S ⊆ (insert a s).biUnion D := by
        rw [Finset.biUnion_insert]
        simp
      by_cases hS : S ⊆ (insert a s).biUnion D
      · rw [ite_eq_left (hsub.mpr hS), ite_eq_left hS]
        congr 1
        exact Finset.prod_congr rfl fun b hb => by rw [hinter b hb]
      · rw [ite_eq_right (fun h => hS (hsub.mp h)), ite_eq_right hS, mul_zero]
    · intro x y hxy
      refine Finset.prod_congr rfl fun b hb => hg' b hb x y fun i hi => hxy i ?_
      exact Finset.disjoint_right.mp (hdisj b hb) hi

/-! ### Pins and blocks -/

/-- Fourier coefficients of the pin `[x_j = u] = (1 + u x_j)/2`. -/
lemma fourier_pin (j : ι) (u : ℤˣ) (S : Finset ι) :
    fourier (fun x => if x j = u then (1 : ℝ) else 0) S =
      (if S = ∅ then 1 / 2 else 0) + (if S = {j} then sgn u / 2 else 0) := by
  have hfun : (fun x : ι → ℤˣ => if x j = u then (1 : ℝ) else 0) =
      fun x => (fun x => 1 / 2 * chi ∅ x) x + (fun x => sgn u / 2 * chi {j} x) x := by
    funext x
    simp only [chi_empty, chi_singleton]
    by_cases h : x j = u
    · rw [ite_eq_left h, h]
      have := sgn_mul_self u
      linarith
    · rw [ite_eq_right h, sgn_eq_neg_of_ne (Ne.symm h)]
      have := sgn_mul_self u
      linarith
  rw [hfun, fourier_add, fourier_const_mul, fourier_const_mul, fourier_chi, fourier_chi]
  by_cases h1 : S = ∅
  · subst h1
    have : ({j} : Finset ι) ≠ ∅ := Finset.singleton_ne_empty j
    simp [this]
  · by_cases h2 : S = {j}
    · subst h2
      simp
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- The coefficients of a pin on `∅` and on `{j}` have absolute value `1/2`. -/
lemma abs_fourier_pin_of_subset (j : ι) (u : ℤˣ) {S : Finset ι} (hS : S ⊆ {j}) :
    |fourier (fun x => if x j = u then (1 : ℝ) else 0) S| = 1 / 2 := by
  rw [fourier_pin]
  rcases Finset.subset_singleton_iff.mp hS with h | h
  · subst h
    have : (∅ : Finset ι) ≠ {j} := (Finset.singleton_ne_empty j).symm
    simp [this]
  · subst h
    have : ({j} : Finset ι) ≠ ∅ := Finset.singleton_ne_empty j
    simp [this, abs_div, abs_sgn]

/-- Toggling a member of `T` removes it. -/
lemma symmDiff_singleton_of_mem {T : Finset ι} {a : ι} (h : a ∈ T) :
    symmDiff T {a} = T.erase a := by
  ext i
  simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h2, h1⟩
    · exact absurd (h1 ▸ h) h2
  · rintro ⟨h1, h2⟩
    exact Or.inl ⟨h2, h1⟩

/-- Toggling a non-member of `T` inserts it. -/
lemma symmDiff_singleton_of_notMem {T : Finset ι} {a : ι} (h : a ∉ T) :
    symmDiff T {a} = insert a T := by
  ext i
  simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
  constructor
  · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
    · exact Or.inr h1
    · exact Or.inl h1
  · rintro (h1 | h1)
    · exact Or.inr ⟨h1, h1 ▸ h⟩
    · exact Or.inl ⟨h1, fun h' => h (h' ▸ h1)⟩

/-- The halving step in the coefficient count of a block factor. -/
lemma half_mul_ite_parity (u : ℤˣ) (a b : ℕ) (hab : (a + b) % 2 = 1) (d : ℕ) :
    |sgn u| / |(2 : ℝ)| * (if a % 2 = d % 2 then (1 / 2 : ℝ) ^ d else 0) =
      if b % 2 = (d + 1) % 2 then (1 / 2 : ℝ) ^ (d + 1) else 0 := by
  rw [abs_sgn, abs_two]
  by_cases hpar : a % 2 = d % 2
  · rw [ite_eq_left hpar, ite_eq_left (by omega)]
    ring
  · rw [ite_eq_right hpar, ite_eq_right (by omega)]
    ring

/-- The block factor `∏_{j ∈ D} (w_r + w_j)/2` has Fourier mass `2^{-|D|}` on each mask
inside `{r} ∪ D` of parity `|D|`. -/
lemma abs_fourier_prod_pair (ε : ι → ℤˣ) (r : ι) (D : Finset ι) (hr : r ∉ D) (T : Finset ι)
    (hT : T ⊆ insert r D) :
    |fourier (fun x => ∏ j ∈ D, (sgn (ε r * x r) + sgn (ε j * x j)) / 2) T| =
      if T.card % 2 = D.card % 2 then (1 / 2 : ℝ) ^ D.card else 0 := by
  induction D using Finset.induction_on generalizing T with
  | empty =>
    simp only [Finset.prod_empty, fourier_one, Finset.card_empty, Nat.zero_mod, pow_zero]
    rcases Finset.subset_singleton_iff.mp (by simpa using hT) with h' | h'
    · subst h'
      simp
    · subst h'
      have : ({r} : Finset ι) ≠ ∅ := Finset.singleton_ne_empty r
      simp [this]
  | insert j D hj ih =>
    have hrj : r ≠ j := fun h => hr (h ▸ Finset.mem_insert_self j D)
    have hrD : r ∉ D := fun h => hr (Finset.mem_insert_of_mem h)
    set F : (ι → ℤˣ) → ℝ := fun x => ∏ i ∈ D, (sgn (ε r * x r) + sgn (ε i * x i)) / 2 with hF
    have hdep : ∀ x y, (∀ i ∈ insert r D, x i = y i) → F x = F y := by
      intro x y h
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [h r (Finset.mem_insert_self r D), h i (Finset.mem_insert_of_mem hi)]
    have hfun : (fun x => ∏ i ∈ insert j D, (sgn (ε r * x r) + sgn (ε i * x i)) / 2) =
        fun x => (fun x => sgn (ε r) / 2 * (fun x => F x * chi {r} x) x) x +
          (fun x => sgn (ε j) / 2 * (fun x => F x * chi {j} x) x) x := by
      funext x
      simp only [Finset.prod_insert hj, chi_singleton, sgn_mul, hF]
      ring
    rw [hfun, fourier_add, fourier_const_mul, fourier_const_mul, fourier_mul_chi, fourier_mul_chi]
    have hjrD : j ∉ insert r D := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h => hrj h.symm, hj⟩
    rw [Finset.card_insert_of_notMem hj]
    by_cases hjT : j ∈ T
    · have h1 : fourier F (symmDiff T {r}) = 0 := by
        refine fourier_eq_zero_of_dependsOn hdep fun h => hjrD (h ?_)
        rw [Finset.mem_symmDiff]
        exact Or.inl ⟨hjT, by simpa using (fun h => hrj h.symm)⟩
      rw [h1, mul_zero, zero_add, symmDiff_singleton_of_mem hjT, abs_mul, abs_div,
        ih hrD (T.erase j) ?_]
      · have hcard := Finset.card_erase_of_mem hjT
        have hpos : 0 < T.card := Finset.card_pos.mpr ⟨j, hjT⟩
        exact half_mul_ite_parity _ _ _ (by omega) _
      · intro i hi
        obtain ⟨hij, hiT⟩ := Finset.mem_erase.mp hi
        have := hT hiT
        simp only [Finset.mem_insert] at this ⊢
        rcases this with h | h | h
        · exact Or.inl h
        · exact absurd h hij
        · exact Or.inr h
    · have h2 : fourier F (symmDiff T {j}) = 0 := by
        refine fourier_eq_zero_of_dependsOn hdep fun h => hjrD (h ?_)
        rw [symmDiff_singleton_of_notMem hjT]
        exact Finset.mem_insert_self j T
      have hT' : T ⊆ insert r D := by
        intro i hi
        have := hT hi
        simp only [Finset.mem_insert] at this ⊢
        rcases this with h | h | h
        · exact Or.inl h
        · exact absurd (h ▸ hi) hjT
        · exact Or.inr h
      rw [h2, mul_zero, add_zero, abs_mul, abs_div]
      by_cases hrT : r ∈ T
      · rw [symmDiff_singleton_of_mem hrT, ih hrD (T.erase r) ((Finset.erase_subset r T).trans hT')]
        have hcard := Finset.card_erase_of_mem hrT
        have hpos : 0 < T.card := Finset.card_pos.mpr ⟨r, hrT⟩
        exact half_mul_ite_parity _ _ _ (by omega) _
      · rw [symmDiff_singleton_of_notMem hrT,
          ih hrD (insert r T) (Finset.insert_subset (Finset.mem_insert_self r D) hT')]
        have hcard := Finset.card_insert_of_notMem hrT
        exact half_mul_ite_parity _ _ _ (by omega) _

/-! ### Block flats -/

/-- The support condition of a block flat: pinned coordinates `P` take the values `c`, and on
each block `B` the oriented signs `ε j * x j` coincide. -/
def InBlockFlat (P : Finset ι) (c : ι → ℤˣ) (Bs : Finset (Finset ι)) (ε : ι → ℤˣ)
    (x : ι → ℤˣ) : Prop :=
  (∀ j ∈ P, x j = c j) ∧ ∀ B ∈ Bs, ∀ j ∈ B, ∀ j' ∈ B, ε j * x j = ε j' * x j'

/-- Membership in a block flat is decidable. -/
instance (P : Finset ι) (c : ι → ℤˣ) (Bs : Finset (Finset ι)) (ε : ι → ℤˣ) (x : ι → ℤˣ) :
    Decidable (InBlockFlat P c Bs ε x) :=
  inferInstanceAs (Decidable ((∀ j ∈ P, x j = c j) ∧
    ∀ B ∈ Bs, ∀ j ∈ B, ∀ j' ∈ B, ε j * x j = ε j' * x j'))

/-- A block system: blocks of size at least two, pairwise disjoint, disjoint from `P`. -/
def IsBlockSystem (P : Finset ι) (Bs : Finset (Finset ι)) : Prop :=
  (∀ B ∈ Bs, 2 ≤ B.card) ∧ (∀ B ∈ Bs, ∀ B' ∈ Bs, B ≠ B' → Disjoint B B') ∧
    ∀ B ∈ Bs, Disjoint B P

/-- A block-flat function as a product of pins and block factors. -/
lemma blockFlat_eq_prod (P : Finset ι) (c : ι → ℤˣ) (Bs : Finset (Finset ι)) (ε : ι → ℤˣ)
    (rep : Finset ι → ι) (C : ℝ) (hrep : ∀ B ∈ Bs, rep B ∈ B) (x : ι → ℤˣ) :
    (if InBlockFlat P c Bs ε x then
        C * ∏ B ∈ Bs, sgn (ε (rep B) * x (rep B)) ^ (B.card - 1) else 0) =
      C * ((∏ j ∈ P, if x j = c j then (1 : ℝ) else 0) *
        ∏ B ∈ Bs, ∏ j ∈ B.erase (rep B),
          (sgn (ε (rep B) * x (rep B)) + sgn (ε j * x j)) / 2) := by
  by_cases h : InBlockFlat P c Bs ε x
  · rw [ite_eq_left h]
    obtain ⟨hP, hBs⟩ := h
    rw [Finset.prod_eq_one (fun j hj => ite_eq_left (hP j hj)), one_mul]
    congr 1
    refine Finset.prod_congr rfl fun B hB => ?_
    rw [← Finset.card_erase_of_mem (hrep B hB), ← Finset.prod_const]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [hBs B hB j (Finset.mem_of_mem_erase hj) (rep B) (hrep B hB)]
    ring
  · rw [ite_eq_right h]
    simp only [InBlockFlat, not_and_or, not_forall] at h
    rcases h with ⟨j, hj, hne⟩ | ⟨B, hB, j, hj, j', hj', hne⟩
    · rw [Finset.prod_eq_zero hj (ite_eq_right hne), zero_mul, mul_zero]
    · have key : ∃ i ∈ B.erase (rep B), ε i * x i ≠ ε (rep B) * x (rep B) := by
        by_cases h1 : ε j * x j = ε (rep B) * x (rep B)
        · refine ⟨j', Finset.mem_erase.mpr ⟨fun h => hne ?_, hj'⟩, fun h => hne ?_⟩
          · rw [h1, h]
          · rw [h1, h]
        · exact ⟨j, Finset.mem_erase.mpr ⟨fun h => h1 (by rw [h]), hj⟩, h1⟩
      obtain ⟨i, hi, hne'⟩ := key
      have h0 : (sgn (ε (rep B) * x (rep B)) + sgn (ε i * x i)) / 2 = 0 := by
        rw [sgn_eq_neg_of_ne (Ne.symm hne')]
        ring
      rw [Finset.prod_eq_zero hB (Finset.prod_eq_zero hi h0), mul_zero, mul_zero]

/-- Fourier coefficients of a block-flat function: every mask inside `P ∪ ⋃ Bs` meeting each
block `B` in a set of parity `|B| - 1` has coefficient of absolute value `|C| / 2^k`, all other
masks vanish. -/
theorem fourier_blockFlat (P : Finset ι) (c : ι → ℤˣ) (Bs : Finset (Finset ι)) (ε : ι → ℤˣ)
    (rep : Finset ι → ι) (C : ℝ) (hB : IsBlockSystem P Bs) (hrep : ∀ B ∈ Bs, rep B ∈ B)
    (S : Finset ι) :
    |fourier (fun x => if InBlockFlat P c Bs ε x then
        C * ∏ B ∈ Bs, sgn (ε (rep B) * x (rep B)) ^ (B.card - 1) else 0) S| =
      if S ⊆ P ∪ Bs.biUnion id ∧ ∀ B ∈ Bs, (S ∩ B).card % 2 = (B.card - 1) % 2 then
        |C| / 2 ^ (P.card + ∑ B ∈ Bs, (B.card - 1)) else 0 := by
  obtain ⟨-, hdisj, hdisjP⟩ := hB
  have hfun : (fun x => if InBlockFlat P c Bs ε x then
        C * ∏ B ∈ Bs, sgn (ε (rep B) * x (rep B)) ^ (B.card - 1) else 0) =
      fun x => C * ((∏ j ∈ P, if x j = c j then (1 : ℝ) else 0) *
        ∏ B ∈ Bs, ∏ j ∈ B.erase (rep B),
          (sgn (ε (rep B) * x (rep B)) + sgn (ε j * x j)) / 2) :=
    funext fun x => blockFlat_eq_prod P c Bs ε rep C hrep x
  have hpin_dep : ∀ j ∈ P, ∀ x y : ι → ℤˣ, (∀ i ∈ ({j} : Finset ι), x i = y i) →
      (if x j = c j then (1 : ℝ) else 0) = (if y j = c j then (1 : ℝ) else 0) := by
    intro j _ x y h
    rw [h j (Finset.mem_singleton_self j)]
  have hG_dep : ∀ B ∈ Bs, ∀ x y : ι → ℤˣ, (∀ i ∈ id B, x i = y i) →
      ∏ j ∈ B.erase (rep B), (sgn (ε (rep B) * x (rep B)) + sgn (ε j * x j)) / 2 =
      ∏ j ∈ B.erase (rep B), (sgn (ε (rep B) * y (rep B)) + sgn (ε j * y j)) / 2 := by
    intro B hB x y h
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [h (rep B) (hrep B hB), h j (Finset.mem_of_mem_erase hj)]
  have hsplit : fourier (fun x => (∏ j ∈ P, if x j = c j then (1 : ℝ) else 0) *
        ∏ B ∈ Bs, ∏ j ∈ B.erase (rep B),
          (sgn (ε (rep B) * x (rep B)) + sgn (ε j * x j)) / 2) S =
      fourier (fun x => ∏ j ∈ P, if x j = c j then (1 : ℝ) else 0) (S ∩ P) *
        fourier (fun x => ∏ B ∈ Bs, ∏ j ∈ B.erase (rep B),
          (sgn (ε (rep B) * x (rep B)) + sgn (ε j * x j)) / 2) (S \ P) :=
    fourier_mul_of_dependsOn (A := P)
      (fun x y h => Finset.prod_congr rfl fun j hj => hpin_dep j hj x y fun i hi => by
        rw [Finset.mem_singleton.mp hi]; exact h j hj)
      (fun x y h => Finset.prod_congr rfl fun B hB => hG_dep B hB x y fun i hi =>
        h i (Finset.disjoint_left.mp (hdisjP B hB) hi)) S
  have hPsub : S ∩ P ⊆ P.biUnion (fun j => ({j} : Finset ι)) := by
    intro i hi
    simp only [Finset.mem_biUnion, Finset.mem_singleton]
    exact ⟨i, (Finset.mem_inter.mp hi).2, rfl⟩
  have hPprod : fourier (fun x => ∏ j ∈ P, if x j = c j then (1 : ℝ) else 0) (S ∩ P) =
      ∏ j ∈ P, fourier (fun x => if x j = c j then (1 : ℝ) else 0) (S ∩ P ∩ {j}) := by
    have h := fourier_prod_of_dependsOn P (fun j => ({j} : Finset ι))
      (fun a _ b _ hab => Finset.disjoint_singleton.mpr hab)
      (fun j x => if x j = c j then (1 : ℝ) else 0) hpin_dep (S ∩ P)
    rw [ite_eq_left hPsub] at h
    exact h
  have hBprod : fourier (fun x => ∏ B ∈ Bs, ∏ j ∈ B.erase (rep B),
          (sgn (ε (rep B) * x (rep B)) + sgn (ε j * x j)) / 2) (S \ P) =
      if S \ P ⊆ Bs.biUnion id then ∏ B ∈ Bs, fourier (fun x => ∏ j ∈ B.erase (rep B),
          (sgn (ε (rep B) * x (rep B)) + sgn (ε j * x j)) / 2) (S \ P ∩ id B) else 0 :=
    fourier_prod_of_dependsOn Bs id hdisj
      (fun B x => ∏ j ∈ B.erase (rep B), (sgn (ε (rep B) * x (rep B)) + sgn (ε j * x j)) / 2)
      hG_dep (S \ P)
  have hGB : ∀ B ∈ Bs, |fourier (fun x => ∏ j ∈ B.erase (rep B),
          (sgn (ε (rep B) * x (rep B)) + sgn (ε j * x j)) / 2) (S \ P ∩ id B)| =
        if (S ∩ B).card % 2 = (B.card - 1) % 2 then (1 / 2 : ℝ) ^ (B.card - 1) else 0 := by
    intro B hB
    have hsd : S \ P ∩ id B = S ∩ B := by
      ext i
      simp only [id, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨⟨h1, Finset.disjoint_left.mp (hdisjP B hB) h3⟩, h3⟩
    rw [hsd]
    have h := abs_fourier_prod_pair ε (rep B) (B.erase (rep B)) (Finset.notMem_erase _ _) (S ∩ B)
      (by rw [Finset.insert_erase (hrep B hB)]; exact Finset.inter_subset_right)
    rw [Finset.card_erase_of_mem (hrep B hB)] at h
    exact h
  rw [hfun, fourier_const_mul, hsplit, hPprod, hBprod, abs_mul, abs_mul, Finset.abs_prod,
    Finset.prod_congr rfl (fun j _ => abs_fourier_pin_of_subset j (c j) Finset.inter_subset_right),
    Finset.prod_const]
  by_cases hsub : S ⊆ P ∪ Bs.biUnion id
  · have hsub' : S \ P ⊆ Bs.biUnion id := by simpa using hsub
    rw [ite_eq_left hsub', Finset.abs_prod, Finset.prod_congr rfl hGB, Finset.prod_ite_zero]
    by_cases hpar : ∀ B ∈ Bs, (S ∩ B).card % 2 = (B.card - 1) % 2
    · rw [ite_eq_left hpar, ite_eq_left ⟨hsub, hpar⟩, Finset.prod_pow_eq_pow_sum, pow_add,
        one_div_pow, one_div_pow, div_mul_div_comm, one_mul, mul_one_div]
    · rw [ite_eq_right hpar, ite_eq_right (fun h => hpar h.2)]
      simp
  · have hsub' : ¬ S \ P ⊆ Bs.biUnion id := by simpa using hsub
    rw [ite_eq_right hsub', ite_eq_right (fun h => hsub h.1)]
    simp

/-! ### Fibers over the coordinates outside a top mask -/

/-- On every fiber over the coordinates outside a mask `T` of maximal size, the coefficient of
`χ_T` is that of `φ`. -/
lemma fourier_glue_top {φ : (ι → ℤˣ) → ℝ} {T : Finset ι}
    (hTmax : ∀ S, fourier φ S ≠ 0 → S.card ≤ T.card) (z : ι → ℤˣ) :
    fourier (fun y => φ (glue Tᶜ z y)) T = fourier φ T := by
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

/-- If every fiber over the coordinates outside `T` meets `s` and `s` has at most `2^{n-|T|}`
points, then each fiber meets `s` exactly once. -/
lemma eq_of_fiber {T : Finset ι} {s : Finset (ι → ℤˣ)}
    (hsurj : ∀ z : ι → ℤˣ, ∃ x ∈ s, ∀ i ∉ T, x i = z i)
    (hcard : 2 ^ T.card * s.card ≤ 2 ^ Fintype.card ι)
    {x x' : ι → ℤˣ} (hx : x ∈ s) (hx' : x' ∈ s) (h : ∀ i ∉ T, x i = x' i) : x = x' := by
  have hc : (univ : Finset ({i // i ∉ T} → ℤˣ)).card = 2 ^ (Fintype.card ι - T.card) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_units_int, Fintype.card_subtype_compl,
      Fintype.card_coe]
  have hle : s.card ≤ (univ : Finset ({i // i ∉ T} → ℤˣ)).card := by
    rw [hc]
    have hTn : T.card ≤ Fintype.card ι := Finset.card_le_univ T
    have h2 : 2 ^ Fintype.card ι = 2 ^ T.card * 2 ^ (Fintype.card ι - T.card) := by
      rw [← pow_add]
      congr 1
      omega
    rw [h2] at hcard
    exact Nat.le_of_mul_le_mul_left hcard (by positivity)
  refine Finset.inj_on_of_surj_on_of_card_le (s := s) (t := univ)
    (fun x _ => fun i : {i // i ∉ T} => x i) (fun _ _ => mem_univ _) ?_ hle hx hx' ?_
  · intro w _
    obtain ⟨y, hy, hyz⟩ := hsurj (fun i => if hi : i ∈ T then 1 else w ⟨i, hi⟩)
    refine ⟨y, hy, funext fun i => ?_⟩
    rw [hyz i i.2]
    simp [i.2]
  · funext i
    exact h i i.2

/-- A sign-valued function of degree at most one is constant or a signed coordinate. -/
lemma degLE_one_units {w : (ι → ℤˣ) → ℤˣ} (hw : DegLE (fun x => sgn (w x)) 1) :
    (∃ s, ∀ x, w x = s) ∨ ∃ m s, ∀ x, w x = s * x m := by
  by_cases h : ∃ m, fourier (fun x => sgn (w x)) {m} ≠ 0
  · right
    obtain ⟨m, hm⟩ := h
    have hder : ∀ x, deriv m (fun x => sgn (w x)) x = fourier (fun x => sgn (w x)) {m} := by
      intro x
      rw [deriv_eq_sum, Finset.sum_eq_single ∅]
      · simp
      · intro S _ hS
        by_cases hmS : m ∈ S
        · simp [hmS]
        · rw [ite_eq_right hmS, hw (insert m S) ?_, zero_mul]
          rw [Finset.card_insert_of_notMem hmS]
          have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
          omega
      · simp
    have key : ∀ x, sgn (w (Function.update x m 1)) = fourier (fun x => sgn (w x)) {m} ∧
        sgn (w (Function.update x m (-1))) = -fourier (fun x => sgn (w x)) {m} := by
      intro x
      have h1 := hder x
      simp only [deriv] at h1
      rcases sgn_eq_one_or (w (Function.update x m 1)) with h2 | h2 <;>
        rcases sgn_eq_one_or (w (Function.update x m (-1))) with h3 | h3 <;>
        rw [h2, h3] at h1 ⊢
      · exact absurd (by linarith) hm
      · constructor <;> linarith
      · constructor <;> linarith
      · exact absurd (by linarith) hm
    refine ⟨m, w (Function.update (fun _ => 1) m 1), fun x => sgn_injective ?_⟩
    rw [sgn_mul, (key _).1]
    rcases Int.units_eq_one_or (x m) with hx | hx
    · have hu : Function.update x m 1 = x := by
        rw [← hx]
        exact Function.update_eq_self m x
      rw [← (key x).1, hu, hx, sgn_one, mul_one]
    · have hu : Function.update x m (-1) = x := by
        rw [← hx]
        exact Function.update_eq_self m x
      have h1 := (key x).2
      rw [hu] at h1
      rw [h1, hx, sgn_neg, sgn_one]
      ring
  · left
    push Not at h
    have hconst : ∀ x, sgn (w x) = fourier (fun x => sgn (w x)) ∅ := by
      intro x
      rw [show sgn (w x) = ∑ S, fourier (fun x => sgn (w x)) S * chi S x from
        fourier_expansion (fun x => sgn (w x)) x, Finset.sum_eq_single ∅]
      · simp
      · intro S _ hS
        rw [show fourier (fun x => sgn (w x)) S = 0 from ?_, zero_mul]
        rcases Nat.lt_or_ge 1 S.card with h1 | h1
        · exact hw S h1
        · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp
            (le_antisymm h1 (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)))
          rw [hi]
          exact h i
      · simp
    exact ⟨w (fun _ => 1), fun x => sgn_injective ((hconst x).trans (hconst _).symm)⟩

/-- On the fiber of a support point that is alone in its fiber, the restricted function is a
point mass. -/
lemma fourier_fiber {φ : (ι → ℤˣ) → ℝ} {T : Finset ι}
    (huniq : ∀ x x', φ x ≠ 0 → φ x' ≠ 0 → (∀ i ∉ T, x i = x' i) → x = x')
    {x : ι → ℤˣ} (hx : φ x ≠ 0) {U : Finset ι} (hU : U ⊆ T) :
    fourier (fun y => φ (glue Tᶜ x y)) U = φ x * chi U x / 2 ^ T.card := by
  have hfun : (fun y => φ (glue Tᶜ x y)) =
      fun y => φ x * ∏ i ∈ T, (if y i = x i then (1 : ℝ) else 0) := by
    funext y
    by_cases hy : ∀ i ∈ T, y i = x i
    · have hg : glue Tᶜ x y = x := funext fun i => by
        by_cases hi : i ∈ T
        · simp [glue, hi, hy i hi]
        · simp [glue, hi]
      rw [hg, Finset.prod_eq_one (fun i hi => ite_eq_left (hy i hi)), mul_one]
    · push Not at hy
      obtain ⟨i, hi, hne⟩ := hy
      rw [Finset.prod_eq_zero hi (ite_eq_right hne), mul_zero]
      by_contra h0
      have h1 := huniq _ _ h0 hx (fun i' hi' => by simp [glue, hi'])
      apply hne
      have h2 := congrFun h1 i
      simpa [glue, hi] using h2
  have hUsub : U ⊆ T.biUnion (fun i => ({i} : Finset ι)) := by
    intro i hi
    simp only [Finset.mem_biUnion, Finset.mem_singleton]
    exact ⟨i, hU hi, rfl⟩
  have hprod : fourier (fun y => ∏ i ∈ T, if y i = x i then (1 : ℝ) else 0) U =
      ∏ i ∈ T, fourier (fun y => if y i = x i then (1 : ℝ) else 0) (U ∩ {i}) := by
    have h := fourier_prod_of_dependsOn T (fun i => ({i} : Finset ι))
      (fun a _ b _ hab => Finset.disjoint_singleton.mpr hab)
      (fun i y => if y i = x i then (1 : ℝ) else 0)
      (fun i _ y y' h => by rw [h i (Finset.mem_singleton_self i)]) U
    rw [ite_eq_left hUsub] at h
    exact h
  have hpin : ∀ i ∈ T, fourier (fun y => if y i = x i then (1 : ℝ) else 0) (U ∩ {i}) =
      (if i ∈ U then sgn (x i) else 1) / 2 := by
    intro i _
    rw [fourier_pin]
    by_cases hiU : i ∈ U
    · have h1 : U ∩ {i} = {i} := by
        ext a
        simp only [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro rfl
          exact ⟨hiU, rfl⟩
      rw [h1, ite_eq_right (Finset.singleton_ne_empty i), ite_eq_left rfl, ite_eq_left hiU,
        zero_add]
    · have h1 : U ∩ {i} = ∅ := by
        ext a
        simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
          not_and]
        rintro ha rfl
        exact hiU ha
      rw [h1, ite_eq_left rfl, ite_eq_right (Finset.singleton_ne_empty i).symm,
        ite_eq_right hiU, add_zero]
  rw [hfun, fourier_const_mul, hprod, Finset.prod_congr rfl hpin, Finset.prod_div_distrib,
    Finset.prod_ite_mem, Finset.inter_eq_right.mpr hU, Finset.prod_const]
  simp only [chi]
  ring

/-! ### Assembling the block flat -/

/-- Each pivot `j ∈ T` is pinned to `sg j` (when `tgt j ∈ T`) or tied to the coordinate
`tgt j ∉ T` with orientation `sg j`; the pivots tied to `m` form a block with `m`. -/
lemma blockFlat_of_pivots [Nonempty ι] {φ : (ι → ℤˣ) → ℝ} (T : Finset ι) (tgt : ι → ι)
    (sg : ι → ℤˣ) (C₀ : ℝ) (hC₀ : C₀ ≠ 0)
    (hsupp : ∀ x, φ x ≠ 0 ↔ ∀ j ∈ T, x j = if tgt j ∈ T then sg j else sg j * x (tgt j))
    (hval : ∀ x, φ x ≠ 0 → φ x = C₀ * chi T x) :
    ∃ (P : Finset ι) (c : ι → ℤˣ) (Bs : Finset (Finset ι)) (ε : ι → ℤˣ) (rep : Finset ι → ι)
      (C : ℝ), C ≠ 0 ∧ IsBlockSystem P Bs ∧ (∀ B ∈ Bs, rep B ∈ B) ∧
      P.card + ∑ B ∈ Bs, (B.card - 1) = T.card ∧
      ∀ x, φ x = if InBlockFlat P c Bs ε x then
        C * ∏ B ∈ Bs, sgn (ε (rep B) * x (rep B)) ^ (B.card - 1) else 0 := by
  obtain ⟨P, hP⟩ : ∃ P : Finset ι, P = T.filter (fun j => tgt j ∈ T) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset ι, Q = T.filter (fun j => tgt j ∉ T) := ⟨_, rfl⟩
  have memP : ∀ j, j ∈ P ↔ j ∈ T ∧ tgt j ∈ T := fun j => by rw [hP, Finset.mem_filter]
  have memQ : ∀ j, j ∈ Q ↔ j ∈ T ∧ tgt j ∉ T := fun j => by rw [hQ, Finset.mem_filter]
  obtain ⟨blk, hblk⟩ : ∃ blk : ι → Finset ι,
      ∀ m, blk m = insert m (Q.filter (fun j => tgt j = m)) := ⟨_, fun m => rfl⟩
  have mem_blk : ∀ m i, i ∈ blk m ↔ i = m ∨ (i ∈ Q ∧ tgt i = m) := fun m i => by
    rw [hblk, Finset.mem_insert, Finset.mem_filter]
  have self_mem_blk : ∀ m, m ∈ blk m := fun m => (mem_blk m m).mpr (Or.inl rfl)
  have blk_notT : ∀ m, ∀ i ∈ blk m, i ∉ T → i = m := by
    intro m i hi hiT
    rcases (mem_blk m i).mp hi with h | ⟨h, _⟩
    · exact h
    · exact absurd ((memQ i).mp h).1 hiT
  have hMT : ∀ m ∈ Q.image tgt, m ∉ T := by
    intro m hm
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
    exact ((memQ j).mp hj).2
  have blk_inj : Set.InjOn blk (Q.image tgt : Finset ι) := by
    intro m hm m' hm' h
    have h1 : m ∈ blk m' := by
      rw [← h]
      exact self_mem_blk m
    exact blk_notT m' m h1 (hMT m hm)
  have hcardblk : ∀ m ∈ Q.image tgt,
      (blk m).card - 1 = (Q.filter (fun j => tgt j = m)).card := by
    intro m hm
    have hnot : m ∉ Q.filter (fun j => tgt j = m) := fun h =>
      hMT m hm ((memQ m).mp (Finset.mem_filter.mp h).1).1
    rw [hblk, Finset.card_insert_of_notMem hnot, Nat.add_sub_cancel]
  have hmaps : ∀ j ∈ Q, tgt j ∈ Q.image tgt := fun j hj => Finset.mem_image_of_mem tgt hj
  obtain ⟨ε, εT, εnT⟩ : ∃ ε : ι → ℤˣ, (∀ j ∈ T, ε j = sg j) ∧ ∀ j, j ∉ T → ε j = 1 :=
    ⟨fun j => if j ∈ T then sg j else 1, fun j hj => ite_eq_left hj, fun j hj => ite_eq_right hj⟩
  obtain ⟨rep, rep_blk⟩ : ∃ rep : Finset ι → ι, ∀ m, m ∉ T → rep (blk m) = m := by
    refine ⟨fun B => Classical.epsilon (fun m => m ∈ B ∧ m ∉ T), fun m hm => ?_⟩
    have hspec := Classical.epsilon_spec (p := fun m' => m' ∈ blk m ∧ m' ∉ T)
      ⟨m, self_mem_blk m, hm⟩
    exact blk_notT m _ hspec.1 hspec.2
  refine ⟨P, sg, (Q.image tgt).image blk, ε, rep,
    C₀ * ((∏ j ∈ P, sgn (sg j)) * ∏ j ∈ Q, sgn (sg j)), ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact mul_ne_zero hC₀ (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => sgn_ne_zero _)
      (Finset.prod_ne_zero_iff.mpr fun j _ => sgn_ne_zero _))
  · intro B hB
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨j, hj, hjm⟩ := Finset.mem_image.mp hm
    have h2 : j ∈ blk m := (mem_blk m j).mpr (Or.inr ⟨hj, hjm⟩)
    have hne : j ≠ m := fun h => hMT m hm (h ▸ ((memQ j).mp hj).1)
    exact Finset.one_lt_card.mpr ⟨j, h2, m, self_mem_blk m, hne⟩
  · intro B hB B' hB' hne
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp hB'
    have hmm : m ≠ m' := fun h => hne (by rw [h])
    refine Finset.disjoint_left.mpr fun i hi hi' => ?_
    rcases (mem_blk m i).mp hi with h1 | ⟨h1, h2⟩ <;>
      rcases (mem_blk m' i).mp hi' with h3 | ⟨h3, h4⟩
    · exact hmm (h1.symm.trans h3)
    · exact hMT m hm (h1 ▸ ((memQ i).mp h3).1)
    · exact hMT m' hm' (h3 ▸ ((memQ i).mp h1).1)
    · exact hmm (h2.symm.trans h4)
  · intro B hB
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hB
    refine Finset.disjoint_left.mpr fun i hi hiP => ?_
    rcases (mem_blk m i).mp hi with h1 | ⟨h1, _⟩
    · exact hMT m hm (h1 ▸ ((memP i).mp hiP).1)
    · exact ((memQ i).mp h1).2 ((memP i).mp hiP).2
  · intro B hB
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hB
    rw [rep_blk m (hMT m hm)]
    exact self_mem_blk m
  · have hfib : ∑ m ∈ Q.image tgt, (Q.filter (fun j => tgt j = m)).card = Q.card :=
      (Finset.card_eq_sum_card_fiberwise (fun j hj => hmaps j hj)).symm
    rw [Finset.sum_image blk_inj, Finset.sum_congr rfl hcardblk, hfib, hP, hQ]
    exact Finset.card_filter_add_card_filter_not _
  · intro x
    have hflat : InBlockFlat P sg ((Q.image tgt).image blk) ε x ↔ φ x ≠ 0 := by
      rw [hsupp x]
      constructor
      · rintro ⟨hPx, hBx⟩ j hj
        by_cases ht : tgt j ∈ T
        · rw [ite_eq_left ht]
          exact hPx j ((memP j).mpr ⟨hj, ht⟩)
        · rw [ite_eq_right ht]
          have hjQ : j ∈ Q := (memQ j).mpr ⟨hj, ht⟩
          have h1 := hBx (blk (tgt j)) (Finset.mem_image_of_mem blk (hmaps j hjQ)) j
            ((mem_blk _ j).mpr (Or.inr ⟨hjQ, rfl⟩)) (tgt j) (self_mem_blk _)
          rw [εT j hj, εnT _ ht, one_mul] at h1
          rw [← h1, ← mul_assoc, Int.units_mul_self, one_mul]
      · intro h
        refine ⟨fun j hj => ?_, fun B hB i hi i' hi' => ?_⟩
        · obtain ⟨hjT, ht⟩ := (memP j).mp hj
          have h1 := h j hjT
          rwa [ite_eq_left ht] at h1
        · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hB
          have key : ∀ i ∈ blk m, ε i * x i = x m := by
            intro i hi
            rcases (mem_blk m i).mp hi with h1 | ⟨h1, h2⟩
            · rw [h1, εnT m (hMT m hm), one_mul]
            · obtain ⟨hiT, hti⟩ := (memQ i).mp h1
              have h3 := h i hiT
              rw [ite_eq_right hti, h2] at h3
              rw [εT i hiT, h3, ← mul_assoc, Int.units_mul_self, one_mul]
          rw [key i hi, key i' hi']
    by_cases hx : φ x ≠ 0
    · rw [ite_eq_left (hflat.mpr hx), hval x hx]
      have hsx := (hsupp x).mp hx
      have hchi : chi T x = (∏ j ∈ P, sgn (sg j)) *
          ((∏ j ∈ Q, sgn (sg j)) * ∏ j ∈ Q, sgn (x (tgt j))) := by
        rw [chi, ← Finset.prod_filter_mul_prod_filter_not T (fun j => tgt j ∈ T), ← hP, ← hQ]
        congr 1
        · refine Finset.prod_congr rfl fun j hj => ?_
          obtain ⟨hjT, ht⟩ := (memP j).mp hj
          rw [hsx j hjT, ite_eq_left ht]
        · rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j hj => ?_
          obtain ⟨hjT, ht⟩ := (memQ j).mp hj
          rw [hsx j hjT, ite_eq_right ht, sgn_mul]
      have hfib : ∏ m ∈ Q.image tgt, ∏ j ∈ Q.filter (fun j => tgt j = m), sgn (x (tgt j)) =
          ∏ j ∈ Q, sgn (x (tgt j)) :=
        Finset.prod_fiberwise_of_maps_to hmaps _
      have hblkprod : ∏ B ∈ (Q.image tgt).image blk,
          sgn (ε (rep B) * x (rep B)) ^ (B.card - 1) = ∏ j ∈ Q, sgn (x (tgt j)) := by
        rw [Finset.prod_image blk_inj, ← hfib]
        refine Finset.prod_congr rfl fun m hm => ?_
        rw [rep_blk m (hMT m hm), hcardblk m hm, εnT m (hMT m hm), one_mul, ← Finset.prod_const]
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [(Finset.mem_filter.mp hj).2]
      rw [hblkprod, hchi]
      ring
    · rw [not_not] at hx
      rw [ite_eq_right (fun h => hflat.mp h hx), hx]

/-! ### Minimum support -/

/-- The minimum-support identity forces a support point. -/
lemma exists_ne_zero_of_minSupport {φ : (ι → ℤˣ) → ℝ} {k : ℕ}
    (hmin : 2 ^ k * (univ.filter fun x => φ x ≠ 0).card = 2 ^ Fintype.card ι) :
    ∃ x, φ x ≠ 0 := by
  by_contra h
  push Not at h
  have h0 : (univ.filter fun x => φ x ≠ 0) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun x _ => not_not.mpr (h x)
  rw [h0, Finset.card_empty, mul_zero] at hmin
  exact absurd hmin.symm (pow_ne_zero _ two_ne_zero)

/-- **Minimum support.** A function of degree at most `k` with exactly `2^{n-k}` support points
is, up to a nonzero constant, the indicator of a block flat of codimension `k` times the
product of the block values raised to `|B| - 1`. -/
theorem minSupport_structure [Nonempty ι] {φ : (ι → ℤˣ) → ℝ} {k : ℕ} (hk : DegLE φ k)
    (hmin : 2 ^ k * (univ.filter fun x => φ x ≠ 0).card = 2 ^ Fintype.card ι) :
    ∃ (P : Finset ι) (c : ι → ℤˣ) (Bs : Finset (Finset ι)) (ε : ι → ℤˣ) (rep : Finset ι → ι)
      (C : ℝ), C ≠ 0 ∧ IsBlockSystem P Bs ∧ (∀ B ∈ Bs, rep B ∈ B) ∧
      P.card + ∑ B ∈ Bs, (B.card - 1) = k ∧
      ∀ x, φ x = if InBlockFlat P c Bs ε x then
        C * ∏ B ∈ Bs, sgn (ε (rep B) * x (rep B)) ^ (B.card - 1) else 0 := by
  obtain ⟨x₀, hx₀⟩ := exists_ne_zero_of_minSupport hmin
  -- a top mask
  obtain ⟨S₀, hS₀⟩ := exists_fourier_ne_zero hx₀
  have hne : (univ.filter fun S : Finset ι => fourier φ S ≠ 0).Nonempty := ⟨S₀, by simp [hS₀]⟩
  obtain ⟨T, hT, hTmax⟩ := Finset.exists_max_image _ Finset.card hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT hTmax
  have hTk : T.card ≤ k := by
    by_contra h
    exact hT (hk T (not_le.mp h))
  have hdegT : DegLE φ T.card := fun S hS => by
    by_contra h
    exact absurd (hTmax S h) (not_le.mpr hS)
  have hkT : k ≤ T.card := by
    have h1 := card_support_ge hdegT hx₀
    rw [← hmin] at h1
    have hpos : 0 < (univ.filter fun x => φ x ≠ 0).card :=
      Finset.card_pos.mpr ⟨x₀, by simp [hx₀]⟩
    have h2 : 2 ^ k ≤ 2 ^ T.card := Nat.le_of_mul_le_mul_right h1 hpos
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h2
  have hTk' : T.card = k := le_antisymm hTk hkT
  -- every fiber has exactly one support point
  have hfib : ∀ z, fourier (fun y => φ (glue Tᶜ z y)) T = fourier φ T := fourier_glue_top hTmax
  have hsurj : ∀ z : ι → ℤˣ, ∃ x ∈ (univ.filter fun x => φ x ≠ 0), ∀ i ∉ T, x i = z i := by
    intro z
    have hz : fourier (fun y => φ (glue Tᶜ z y)) T ≠ 0 := by
      rw [hfib z]
      exact hT
    obtain ⟨y, hy⟩ := exists_ne_zero_of_fourier_ne_zero hz
    exact ⟨glue Tᶜ z y, by simpa using hy, fun i hi => by simp [glue, hi]⟩
  have huniq : ∀ x x', φ x ≠ 0 → φ x' ≠ 0 → (∀ i ∉ T, x i = x' i) → x = x' := by
    intro x x' hx hx' h
    exact eq_of_fiber hsurj (by rw [hTk', hmin]) (by simpa using hx) (by simpa using hx') h
  -- the value on the support
  have hval : ∀ x, φ x ≠ 0 → φ x = fourier φ T * 2 ^ k * chi T x := by
    intro x hx
    have h1 := fourier_fiber huniq hx (subset_refl T)
    rw [hfib x, hTk'] at h1
    rw [h1, div_mul_cancel₀ _ (pow_ne_zero _ two_ne_zero), mul_assoc, chi_mul_self, mul_one]
  -- the pivot values as functions of the fiber
  choose p hp_mem hp_eq using hsurj
  have hp : ∀ z, φ (p z) ≠ 0 := fun z => (Finset.mem_filter.mp (hp_mem z)).2
  have hcoef : ∀ z, ∀ j ∈ T, sgn (p z j) = (fourier φ T)⁻¹ *
      ∑ S ∈ univ.filter (fun S => S \ Tᶜ = T.erase j), fourier φ S * chi (S ∩ Tᶜ) z := by
    intro z j hj
    have h1 := fourier_fiber huniq (hp z) (Finset.erase_subset j T)
    rw [fourier_comp_glue] at h1
    have h2 : ∀ S, chi (S ∩ Tᶜ) (p z) = chi (S ∩ Tᶜ) z := fun S =>
      Finset.prod_congr rfl fun i hi => by
        rw [hp_eq z i (Finset.mem_compl.mp (Finset.mem_inter.mp hi).2)]
    simp_rw [h2] at h1
    rw [h1, hval (p z) (hp z), chi_eq_mul_erase hj (p z), hTk']
    have hchi := chi_mul_self (T.erase j) (p z)
    have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
    calc sgn (p z j) = (fourier φ T)⁻¹ * fourier φ T * (2 ^ k / 2 ^ k) * sgn (p z j) *
          (chi (T.erase j) (p z) * chi (T.erase j) (p z)) := by
          rw [inv_mul_cancel₀ hT, div_self h2k, hchi]
          ring
      _ = _ := by ring
  have hdeg : ∀ j ∈ T, DegLE (fun z => sgn (p z j)) 1 := by
    intro j hj
    refine DegLE.congr ?_ (fun z => (hcoef z j hj).symm)
    refine DegLE.const_mul (DegLE.sum fun S hS => ?_) _
    by_cases hS0 : fourier φ S = 0
    · exact (degLE_zero_fun _).congr fun x => by rw [hS0, zero_mul]
    · have hSk : S.card ≤ k := by
        by_contra h
        exact hS0 (hk S (not_le.mp h))
      have hS' : S ∩ T = T.erase j := by
        have := (Finset.mem_filter.mp hS).2
        rwa [sdiff_compl_eq_inter] at this
      have hcard : (S ∩ Tᶜ).card ≤ 1 := by
        have h1 := Finset.card_inter_add_card_sdiff S T
        have h2 : S ∩ Tᶜ = S \ T := by
          ext i
          simp
        rw [hS', Finset.card_erase_of_mem hj, hTk'] at h1
        rw [h2]
        omega
      exact ((degLE_chi _).mono hcard).const_mul _
  -- each pivot is pinned or tied to a coordinate outside `T`
  have hcases : ∀ j ∈ T, ∃ t s, (t ∈ T ∧ ∀ z, p z j = s) ∨ (t ∉ T ∧ ∀ z, p z j = s * z t) := by
    intro j hj
    rcases degLE_one_units (hdeg j hj) with ⟨s, hs⟩ | ⟨m, s, hs⟩
    · exact ⟨j, s, Or.inl ⟨hj, hs⟩⟩
    · refine ⟨m, s, Or.inr ⟨fun hm => ?_, hs⟩⟩
      have hpe : p (fun _ => 1) = p (Function.update (fun _ => 1) m (-1)) := by
        refine huniq _ _ (hp _) (hp _) fun i hi => ?_
        rw [hp_eq _ i hi, hp_eq _ i hi]
        have him : i ≠ m := fun h => hi (h ▸ hm)
        simp [Function.update_of_ne him]
      have h1 := hs (fun _ => 1)
      have h2 := hs (Function.update (fun _ => 1) m (-1))
      rw [hpe, h2, Function.update_self] at h1
      exact units_ne_neg_self 1 (mul_left_cancel h1).symm
  choose! tgt sg htgt using hcases
  have hsupp : ∀ x, φ x ≠ 0 ↔ ∀ j ∈ T, x j = if tgt j ∈ T then sg j else sg j * x (tgt j) := by
    intro x
    have key : ∀ j ∈ T, p x j = if tgt j ∈ T then sg j else sg j * x (tgt j) := by
      intro j hj
      rcases htgt j hj with ⟨ht, hs⟩ | ⟨ht, hs⟩
      · rw [ite_eq_left ht, hs]
      · rw [ite_eq_right ht, hs]
    constructor
    · intro hx j hj
      rw [← key j hj, huniq _ _ (hp x) hx (hp_eq x)]
    · intro h
      have hpx : p x = x := funext fun i => by
        by_cases hi : i ∈ T
        · rw [key i hi, h i hi]
        · exact hp_eq x i hi
      rw [← hpx]
      exact hp x
  obtain ⟨P, c, Bs, ε, rep, C, hC, hB, hrep, hcount, hφ⟩ :=
    blockFlat_of_pivots T tgt sg (fourier φ T * 2 ^ k)
      (mul_ne_zero hT (pow_ne_zero _ two_ne_zero)) hsupp hval
  exact ⟨P, c, Bs, ε, rep, C, hC, hB, hrep, hcount.trans hTk', hφ⟩

/-- With antipodal symmetry of the support there are no pinned coordinates. -/
theorem minSupport_structure_of_parity [Nonempty ι] {φ : (ι → ℤˣ) → ℝ} {k : ℕ} (hk : DegLE φ k)
    (hmin : 2 ^ k * (univ.filter fun x => φ x ≠ 0).card = 2 ^ Fintype.card ι)
    (hpar : ∀ x, φ (fun j => -x j) ≠ 0 ↔ φ x ≠ 0) :
    ∃ (c : ι → ℤˣ) (Bs : Finset (Finset ι)) (ε : ι → ℤˣ) (rep : Finset ι → ι)
      (C : ℝ), C ≠ 0 ∧ IsBlockSystem ∅ Bs ∧ (∀ B ∈ Bs, rep B ∈ B) ∧
      ∑ B ∈ Bs, (B.card - 1) = k ∧
      ∀ x, φ x = if InBlockFlat ∅ c Bs ε x then
        C * ∏ B ∈ Bs, sgn (ε (rep B) * x (rep B)) ^ (B.card - 1) else 0 := by
  obtain ⟨P, c, Bs, ε, rep, C, hC, hB, hrep, hcount, hφ⟩ := minSupport_structure hk hmin
  obtain ⟨x₀, hx₀⟩ := exists_ne_zero_of_minSupport hmin
  have hflat : ∀ x, φ x ≠ 0 → InBlockFlat P c Bs ε x := by
    intro x hx
    by_contra h
    rw [hφ x, ite_eq_right h] at hx
    exact hx rfl
  have hP : P = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj
    have h1 := (hflat x₀ hx₀).1 j hj
    have h2 := (hflat _ ((hpar x₀).mpr hx₀)).1 j hj
    exact units_ne_neg_self (x₀ j) (h1.trans h2.symm)
  subst hP
  exact ⟨c, Bs, ε, rep, C, hC, hB, hrep, by simpa using hcount, hφ⟩

end MaximalRelevantVariables
