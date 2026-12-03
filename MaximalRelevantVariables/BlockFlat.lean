module

public import MaximalRelevantVariables.Cube

/-!
# Functions supported on a set given by equations: (2) and (3)

Let `A` be a nonempty set given by equations `x_a x_b = ±1`. In each block of `A` we choose one
index. On `A` every index `a` satisfies `x_a = σ_a x_{rep a}`. The function
`u_A = ∏ (x_b + σ_b x_{rep b}) / 2`, over the indices `b` which are not chosen, satisfies
`u_A² = 1_A`. A function `φ` vanishing off `A` is `u_A` times its parameter function, a function
of the chosen variables, and `deg φ = c + deg(param φ)` where `c` is the number of independent
equations of `A`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MaximalRelevantVariables

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The block of `a` in `A`. -/
noncomputable def blockOf (A : Finset (ι → ℤˣ)) (a : ι) : Finset ι := by
  classical exact univ.filter fun b => Linked A a b

lemma mem_blockOf {A : Finset (ι → ℤˣ)} {a b : ι} : b ∈ blockOf A a ↔ Linked A a b := by
  simp [blockOf]

lemma mem_blockOf_self (A : Finset (ι → ℤˣ)) (a : ι) : a ∈ blockOf A a :=
  mem_blockOf.mpr (linked_refl A a)

/-- The chosen index of the block of `a`. -/
noncomputable def rep (A : Finset (ι → ℤˣ)) (a : ι) : ι :=
  Classical.choose (⟨a, mem_blockOf_self A a⟩ : ∃ b, b ∈ blockOf A a)

/-- The chosen indices, one in each block. -/
noncomputable def reps (A : Finset (ι → ℤˣ)) : Finset ι := univ.image (rep A)

open Classical in
/-- The sign `σ_a` with `x_a = σ_a x_{rep a}` on `A`. -/
noncomputable def relSign (A : Finset (ι → ℤˣ)) (a : ι) : ℤˣ :=
  if h : A.Nonempty then h.choose a * h.choose (rep A a) else 1

/-- The point of `A` with the chosen coordinates of `x`. -/
noncomputable def lift (A : Finset (ι → ℤˣ)) (x : ι → ℤˣ) : ι → ℤˣ := fun a => relSign A a * x (rep A a)

/-- `u_A = ∏ (x_b + σ_b x_{rep b}) / 2` over the indices which are not chosen. -/
noncomputable def uFlat (A : Finset (ι → ℤˣ)) (x : ι → ℤˣ) : ℝ :=
  ∏ b ∈ univ.filter (fun b => rep A b ≠ b), (sgn (x b) + sgn (relSign A b * x (rep A b))) / 2

/-- The parameter function: `φ = u_A · param A φ` when `φ` vanishes off `A`. -/
noncomputable def param (A : Finset (ι → ℤˣ)) (φ : (ι → ℤˣ) → ℝ) (x : ι → ℤˣ) : ℝ :=
  φ (lift A x) * uFlat A (lift A x)

lemma rep_mem_blockOf (A : Finset (ι → ℤˣ)) (a : ι) : rep A a ∈ blockOf A a :=
  Classical.choose_spec _

lemma linked_rep (A : Finset (ι → ℤˣ)) (a : ι) : Linked A a (rep A a) :=
  mem_blockOf.mp (rep_mem_blockOf A a)

lemma rep_eq_rep_iff {A : Finset (ι → ℤˣ)} {a b : ι} : rep A a = rep A b ↔ Linked A a b := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := linked_rep A a
    rw [h] at h1
    exact h1.trans (linked_rep A b).symm
  · have hab : blockOf A a = blockOf A b := by
      ext c
      rw [mem_blockOf, mem_blockOf]
      exact ⟨h.symm.trans, h.trans⟩
    have key : ∀ (s t : Finset ι) (hs : ∃ c, c ∈ s) (ht : ∃ c, c ∈ t), s = t →
        Classical.choose hs = Classical.choose ht := by
      rintro s t hs ht rfl
      rfl
    unfold rep
    exact key _ _ _ _ hab

lemma rep_rep (A : Finset (ι → ℤˣ)) (a : ι) : rep A (rep A a) = rep A a :=
  rep_eq_rep_iff.mpr (linked_rep A a).symm

lemma mem_reps {A : Finset (ι → ℤˣ)} {a : ι} : a ∈ reps A ↔ rep A a = a := by
  refine ⟨fun h => ?_, fun h => mem_image.mpr ⟨a, mem_univ a, h⟩⟩
  obtain ⟨b, -, rfl⟩ := mem_image.mp h
  exact rep_rep A b

lemma card_reps (A : Finset (ι → ℤˣ)) : (reps A).card = (blocks A).card := by
  refine card_bij (fun r _ => blockOf A r) (fun r _ => mem_blocks.mpr ⟨r, ?_⟩)
    (fun r hr r' hr' h => ?_) (fun B hB => ?_)
  · ext b
    simp only [mem_blockOf, mem_filter, mem_univ, true_and]
  · have h' : blockOf A r = blockOf A r' := h
    have h1 : r' ∈ blockOf A r := by
      rw [h']
      exact mem_blockOf_self A r'
    rw [← mem_reps.mp hr, ← mem_reps.mp hr']
    exact rep_eq_rep_iff.mpr (mem_blockOf.mp h1)
  · obtain ⟨a, rfl⟩ := mem_blocks.mp hB
    refine ⟨rep A a, mem_reps.mpr (rep_rep A a), ?_⟩
    show blockOf A (rep A a) = _
    ext b
    simp only [mem_blockOf, mem_filter, mem_univ, true_and]
    exact ⟨(linked_rep A a).trans, (linked_rep A a).symm.trans⟩

lemma eqCount_eq_card_compl_reps (A : Finset (ι → ℤˣ)) :
    eqCount A = (univ.filter fun b => rep A b ≠ b).card := by
  have h : (univ.filter fun b => rep A b ≠ b) = (reps A)ᶜ := by
    ext a
    simp [mem_reps]
  rw [h, card_compl, card_reps]
  rfl

lemma rep_eq_self_of_notMem_eqIdx {A : Finset (ι → ℤˣ)} {a : ι} (ha : a ∉ eqIdx A) :
    rep A a = a := by
  by_contra h
  exact ha (mem_eqIdx.mpr ⟨rep A a, h, linked_rep A a⟩)

lemma relSign_rep (A : Finset (ι → ℤˣ)) (a : ι) : relSign A (rep A a) = 1 := by
  unfold relSign
  split_ifs with h
  · rw [rep_rep, Int.units_mul_self]
  · rfl

lemma eq_relSign_mul {A : Finset (ι → ℤˣ)} {x : ι → ℤˣ} (hx : x ∈ A) (a : ι) :
    x a = relSign A a * x (rep A a) := by
  have hA : A.Nonempty := ⟨x, hx⟩
  rw [relSign, dite_eq_left hA, linked_rep A a _ hA.choose_spec x hx, mul_assoc,
    Int.units_mul_self, mul_one]

lemma lift_mem {A : Finset (ι → ℤˣ)} (hA : IsFlat A) (x : ι → ℤˣ) : lift A x ∈ A := by
  have key : ∀ (a b : ι) (z : ι → ℤˣ),
      relSign A a * z (rep A b) * (relSign A b * z (rep A b)) = relSign A a * relSign A b :=
    fun a b z => by rw [mul_mul_mul_comm, Int.units_mul_self, mul_one]
  have h : lift A x ∈ hull A := by
    refine mem_hull.mpr fun a b hab y hy => ?_
    have hr : rep A a = rep A b := rep_eq_rep_iff.mpr hab
    show relSign A a * x (rep A a) * (relSign A b * x (rep A b)) = y a * y b
    rw [eq_relSign_mul hy a, eq_relSign_mul hy b, hr, key a b x, key a b y]
  rwa [hA.2] at h

lemma lift_of_mem {A : Finset (ι → ℤˣ)} {x : ι → ℤˣ} (hx : x ∈ A) : lift A x = x :=
  funext fun a => (eq_relSign_mul hx a).symm

lemma lift_apply_rep (A : Finset (ι → ℤˣ)) (x : ι → ℤˣ) (a : ι) :
    lift A x (rep A a) = x (rep A a) := by
  show relSign A (rep A a) * x (rep A (rep A a)) = x (rep A a)
  rw [relSign_rep, rep_rep, one_mul]

lemma uFlat_of_mem {A : Finset (ι → ℤˣ)} {x : ι → ℤˣ} (hx : x ∈ A) :
    uFlat A x = ∏ b ∈ univ.filter (fun b => rep A b ≠ b), sgn (x b) :=
  prod_congr rfl fun b _ => by rw [← eq_relSign_mul hx b]; ring

lemma uFlat_of_notMem {A : Finset (ι → ℤˣ)} (hA : IsFlat A) {x : ι → ℤˣ} (hx : x ∉ A) :
    uFlat A x = 0 := by
  by_contra h
  have hlift : lift A x = x := by
    funext a
    show relSign A a * x (rep A a) = x a
    by_cases ha : rep A a = a
    · have h1 := relSign_rep A a
      rw [ha] at h1 ⊢
      rw [h1, one_mul]
    · by_contra hne
      refine prod_ne_zero_iff.mp h a (mem_filter.mpr ⟨mem_univ a, ha⟩) ?_
      rw [sgn_eq_neg_of_ne hne]
      ring
  exact hx (hlift ▸ lift_mem hA x)

lemma uFlat_sq {A : Finset (ι → ℤˣ)} (hA : IsFlat A) (x : ι → ℤˣ) :
    uFlat A x ^ 2 = if x ∈ A then 1 else 0 := by
  split_ifs with hx
  · rw [uFlat_of_mem hx, ← prod_pow]
    exact prod_eq_one fun b _ => sgn_sq _
  · rw [uFlat_of_notMem hA hx]
    ring

lemma dependsOn_uFlat (A : Finset (ι → ℤˣ)) : DependsOn (uFlat A) (eqIdx A) := by
  intro x y hxy
  refine prod_congr rfl fun b hb => ?_
  have hb' : rep A b ≠ b := (mem_filter.mp hb).2
  rw [hxy b (mem_eqIdx.mpr ⟨rep A b, hb', linked_rep A b⟩),
    hxy (rep A b) (mem_eqIdx.mpr ⟨b, hb'.symm, (linked_rep A b).symm⟩)]

lemma degLE_uFlat (A : Finset (ι → ℤˣ)) : DegLE (uFlat A) (eqCount A) := by
  rw [eqCount_eq_card_compl_reps]
  refine DegLE.prod_card _ fun b _ => ?_
  have h1 := degLE_chi {b}
  have h2 := degLE_chi {rep A b}
  rw [card_singleton] at h1 h2
  refine ((h1.const_mul (1 / 2)).add (h2.const_mul (sgn (relSign A b) / 2))).congr fun x => ?_
  simp only [chi_singleton, sgn_mul]
  ring

lemma dependsOn_param (A : Finset (ι → ℤˣ)) (φ : (ι → ℤˣ) → ℝ) :
    DependsOn (param A φ) (reps A) := by
  intro x y hxy
  have h : lift A x = lift A y := funext fun a => by
    show relSign A a * x (rep A a) = relSign A a * y (rep A a)
    rw [hxy (rep A a) (mem_reps.mpr (rep_rep A a))]
  simp only [param, h]

lemma eq_uFlat_mul_param {A : Finset (ι → ℤˣ)} (hA : IsFlat A) {φ : (ι → ℤˣ) → ℝ}
    (hφ : ∀ x, x ∉ A → φ x = 0) (x : ι → ℤˣ) : φ x = uFlat A x * param A φ x := by
  by_cases hx : x ∈ A
  · have h := uFlat_sq hA x
    rw [ite_eq_left hx] at h
    rw [param, lift_of_mem hx]
    linear_combination (-φ x) * h
  · rw [hφ x hx, uFlat_of_notMem hA hx, zero_mul]

lemma lift_apply_of_mem_reps (A : Finset (ι → ℤˣ)) (x : ι → ℤˣ) {r : ι} (hr : r ∈ reps A) :
    lift A x r = x r := by
  have h := lift_apply_rep A x r
  rwa [mem_reps.mp hr] at h

lemma param_uFlat_mul {A : Finset (ι → ℤˣ)} (hA : IsFlat A) {ψ : (ι → ℤˣ) → ℝ}
    (hψ : DependsOn ψ (reps A)) : param A (fun x => uFlat A x * ψ x) = ψ := by
  funext x
  have h := uFlat_sq hA (lift A x)
  rw [ite_eq_left (lift_mem hA x)] at h
  have h2 : ψ (lift A x) = ψ x := hψ _ _ fun r hr => lift_apply_of_mem_reps A x hr
  show uFlat A (lift A x) * ψ (lift A x) * uFlat A (lift A x) = ψ x
  rw [h2]
  linear_combination ψ x * h

private lemma flip_apply_self (i : ι) (x : ι → ℤˣ) : flip i x i = -x i := by
  simp [flip]

private lemma flip_apply_of_ne {i j : ι} (h : j ≠ i) (x : ι → ℤˣ) : flip i x j = x j := by
  simp [flip, Function.update_of_ne h]

private lemma chi_union_of_disjoint {S T : Finset ι} (h : Disjoint S T) (x : ι → ℤˣ) :
    chi (S ∪ T) x = chi S x * chi T x :=
  prod_union h

lemma uFlat_mul_chi (A : Finset (ι → ℤˣ)) (x : ι → ℤˣ) :
    uFlat A x * chi (univ.filter fun b => rep A b ≠ b) x =
      ∏ b ∈ univ.filter (fun b => rep A b ≠ b),
        (1 + sgn (x b) * sgn (relSign A b * x (rep A b))) / 2 := by
  rw [uFlat, chi, ← prod_mul_distrib]
  refine prod_congr rfl fun b _ => ?_
  linear_combination (1 / 2 : ℝ) * sgn_mul_self (x b)

lemma sum_prod_mul_of_flip (A : Finset (ι → ℤˣ)) {N : Finset ι} (hN : ∀ b ∈ N, rep A b ≠ b)
    {g : (ι → ℤˣ) → ℝ} (hg : ∀ b ∈ N, ∀ x, g (flip b x) = g x) :
    ∑ x, (∏ b ∈ N, (1 + sgn (x b) * sgn (relSign A b * x (rep A b))) / 2) * g x =
      (1 / 2) ^ N.card * ∑ x, g x := by
  induction N using Finset.induction_on generalizing g with
  | empty => simp
  | insert b N hb ih =>
    have hrb : rep A b ≠ b := hN b (mem_insert_self b N)
    have h0 : ∑ x, sgn (x b) * sgn (relSign A b * x (rep A b)) * g x = 0 := by
      refine sum_eq_zero_of_flip_neg b _ fun x => ?_
      show sgn (flip b x b) * sgn (relSign A b * flip b x (rep A b)) * g (flip b x) =
        -(sgn (x b) * sgn (relSign A b * x (rep A b)) * g x)
      rw [hg b (mem_insert_self b N) x, flip_apply_self, flip_apply_of_ne hrb, sgn_neg]
      ring
    have hih := ih (fun b' hb' => hN b' (mem_insert_of_mem hb'))
      (g := fun x => (1 + sgn (x b) * sgn (relSign A b * x (rep A b))) / 2 * g x)
      fun b' hb' x => by
        have h1 : b ≠ b' := fun h => hb (by rw [h]; exact hb')
        have h2 : rep A b ≠ b' := fun h => hN b' (mem_insert_of_mem hb') (by rw [← h, rep_rep])
        show (1 + sgn (flip b' x b) * sgn (relSign A b * flip b' x (rep A b))) / 2 *
            g (flip b' x) = (1 + sgn (x b) * sgn (relSign A b * x (rep A b))) / 2 * g x
        rw [flip_apply_of_ne h1, flip_apply_of_ne h2, hg b' (mem_insert_of_mem hb') x]
    have hsplit : ∀ x, (1 + sgn (x b) * sgn (relSign A b * x (rep A b))) / 2 * g x =
        1 / 2 * g x + 1 / 2 * (sgn (x b) * sgn (relSign A b * x (rep A b)) * g x) :=
      fun x => by ring
    calc ∑ x, (∏ b' ∈ insert b N, (1 + sgn (x b') * sgn (relSign A b' * x (rep A b'))) / 2) *
          g x
        = ∑ x, (∏ b' ∈ N, (1 + sgn (x b') * sgn (relSign A b' * x (rep A b'))) / 2) *
            ((1 + sgn (x b) * sgn (relSign A b * x (rep A b))) / 2 * g x) :=
          sum_congr rfl fun x _ => by rw [prod_insert hb]; ring
      _ = (1 / 2) ^ N.card *
            ∑ x, (1 + sgn (x b) * sgn (relSign A b * x (rep A b))) / 2 * g x := hih
      _ = (1 / 2) ^ (insert b N).card * ∑ x, g x := by
          rw [card_insert_of_notMem hb, pow_succ, sum_congr rfl fun x _ => hsplit x,
            sum_add_distrib, ← mul_sum, ← mul_sum, h0]
          ring

lemma fourier_uFlat_mul_union (A : Finset (ι → ℤˣ)) {ψ : (ι → ℤˣ) → ℝ}
    (hψ : DependsOn ψ (reps A)) {T : Finset ι} (hT : T ⊆ reps A) :
    fourier (fun x => uFlat A x * ψ x) (T ∪ univ.filter fun b => rep A b ≠ b) =
      (1 / 2) ^ eqCount A * fourier ψ T := by
  have hN : ∀ b ∈ univ.filter (fun b => rep A b ≠ b), b ∉ reps A :=
    fun b hb hb' => (mem_filter.mp hb).2 (mem_reps.mp hb')
  have hTN : Disjoint T (univ.filter fun b => rep A b ≠ b) :=
    disjoint_right.mpr fun b hb hbT => hN b hb (hT hbT)
  have key := sum_prod_mul_of_flip A (N := univ.filter fun b => rep A b ≠ b)
    (fun b hb => (mem_filter.mp hb).2) (g := fun x => ψ x * chi T x) fun b hb x => by
      show ψ (flip b x) * chi T (flip b x) = ψ x * chi T x
      rw [chi_flip_of_notMem fun h => hN b hb (hT h),
        hψ (flip b x) x fun j hj => flip_apply_of_ne (fun h : j = b => hN b hb (h ▸ hj)) x]
  have hsum : ∑ x, uFlat A x * ψ x * chi (T ∪ univ.filter fun b => rep A b ≠ b) x =
      ∑ x, (∏ b ∈ univ.filter (fun b => rep A b ≠ b),
        (1 + sgn (x b) * sgn (relSign A b * x (rep A b))) / 2) * (ψ x * chi T x) :=
    sum_congr rfl fun x _ => by rw [← uFlat_mul_chi, chi_union_of_disjoint hTN]; ring
  simp only [fourier]
  rw [hsum, key, eqCount_eq_card_compl_reps]
  ring

set_option linter.unusedVariables false in
/-- **(2)**: `deg(u_A u) = c + deg(u)` for a function `u` of the chosen variables. -/
theorem degLE_uFlat_mul_iff {A : Finset (ι → ℤˣ)} (hA : IsFlat A) {ψ : (ι → ℤˣ) → ℝ}
    (hψ : DependsOn ψ (reps A)) (e : ℕ) :
    DegLE (fun x => uFlat A x * ψ x) (eqCount A + e) ↔ DegLE ψ e := by
  refine ⟨fun h T hT => ?_, fun h => (degLE_uFlat A).mul h⟩
  by_cases hTr : T ⊆ reps A
  · have hTN : Disjoint T (univ.filter fun b => rep A b ≠ b) :=
      disjoint_right.mpr fun b hb hbT => (mem_filter.mp hb).2 (mem_reps.mp (hTr hbT))
    have h1 := fourier_uFlat_mul_union A hψ hTr
    rw [h _ (by rw [card_union_of_disjoint hTN, ← eqCount_eq_card_compl_reps]; omega)] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (by positivity)
  · exact fourier_eq_zero_of_dependsOn hψ hTr

/-- **(2)** for a function vanishing off `A`. -/
theorem degLE_iff_param {A : Finset (ι → ℤˣ)} (hA : IsFlat A) {φ : (ι → ℤˣ) → ℝ}
    (hφ : ∀ x, x ∉ A → φ x = 0) (e : ℕ) :
    DegLE φ (eqCount A + e) ↔ DegLE (param A φ) e := by
  rw [← degLE_uFlat_mul_iff hA (dependsOn_param A φ) e]
  exact ⟨fun h => h.congr (eq_uFlat_mul_param hA hφ),
    fun h => h.congr fun x => (eq_uFlat_mul_param hA hφ x).symm⟩

/-- The only functions of degree at most `c` with square `1_A` are `± u_A`. -/
theorem eq_uFlat_of_sq {A : Finset (ι → ℤˣ)} (hA : IsFlat A) {φ : (ι → ℤˣ) → ℝ}
    (hφ : DegLE φ (eqCount A)) (hsq : ∀ x, φ x ^ 2 = if x ∈ A then 1 else 0) :
    (∀ x, φ x = uFlat A x) ∨ (∀ x, φ x = -uFlat A x) := by
  have hφ0 : ∀ x, x ∉ A → φ x = 0 := fun x hx => by
    have h := hsq x
    rw [ite_eq_right hx] at h
    exact (pow_eq_zero_iff two_ne_zero).mp h
  have h0 : DegLE (param A φ) 0 := (degLE_iff_param hA hφ0 0).mp hφ
  have hconst : ∀ x, param A φ x = fourier (param A φ) ∅ := fun x => by
    rw [fourier_expansion (param A φ) x, sum_eq_single ∅ (fun S _ hS => by
      rw [h0 S (card_pos.mpr (nonempty_iff_ne_empty.mpr hS)), zero_mul]) (by simp), chi_empty,
      mul_one]
  obtain ⟨x₀, hx₀⟩ := hA.1
  have hκ : fourier (param A φ) ∅ ^ 2 = 1 := by
    have h1 := hsq x₀
    have h2 := uFlat_sq hA x₀
    rw [ite_eq_left hx₀] at h1 h2
    rw [eq_uFlat_mul_param hA hφ0, hconst, mul_pow, h2, one_mul] at h1
    exact h1
  rcases eq_one_or_eq_neg_one_of_sq_eq_one hκ with h | h
  · exact Or.inl fun x => by rw [eq_uFlat_mul_param hA hφ0 x, hconst, h, mul_one]
  · exact Or.inr fun x => by rw [eq_uFlat_mul_param hA hφ0 x, hconst, h, mul_neg_one]

/-! ### Expansion in the variables of a set -/

/-- The coefficient of `χ_V` in the expansion of `h` in the variables of `S`, a function of the
other variables. -/
noncomputable def coefIn (S V : Finset ι) (h : (ι → ℤˣ) → ℝ) (x : ι → ℤˣ) : ℝ :=
  ∑ W ∈ univ.filter (fun W : Finset ι => Disjoint W S), fourier h (V ∪ W) * chi W x

private lemma eq_of_fourier_eq {φ ψ : (ι → ℤˣ) → ℝ} (h : ∀ S, fourier φ S = fourier ψ S)
    (x : ι → ℤˣ) : φ x = ψ x := by
  rw [fourier_expansion φ x, fourier_expansion ψ x]
  exact sum_congr rfl fun S _ => by rw [h S]

private lemma DependsOn.mul {φ ψ : (ι → ℤˣ) → ℝ} {J : Finset ι} (hφ : DependsOn φ J)
    (hψ : DependsOn ψ J) : DependsOn (fun x => φ x * ψ x) J :=
  fun x y hxy => by simp only [hφ x y hxy, hψ x y hxy]

lemma fourier_coefIn (S V : Finset ι) (h : (ι → ℤˣ) → ℝ) (W : Finset ι) :
    fourier (coefIn S V h) W = if Disjoint W S then fourier h (V ∪ W) else 0 := by
  have e : coefIn S V h = fun x => ∑ W' ∈ univ.filter (fun W' : Finset ι => Disjoint W' S),
      fourier h (V ∪ W') * chi W' x := rfl
  rw [e, fourier_sum]
  simp_rw [fourier_const_mul, fourier_chi]
  simp [sum_ite_eq']

lemma dependsOn_coefIn (S V : Finset ι) (h : (ι → ℤˣ) → ℝ) : DependsOn (coefIn S V h) Sᶜ := by
  intro x y hxy
  refine sum_congr rfl fun W hW => ?_
  congr 1
  exact prod_congr rfl fun i hi => by
    rw [hxy i (mem_compl.mpr fun hiS => disjoint_left.mp (mem_filter.mp hW).2 hi hiS)]

lemma DependsOn.coefIn {h : (ι → ℤˣ) → ℝ} {R : Finset ι} (hh : DependsOn h R) (S V : Finset ι) :
    DependsOn (coefIn S V h) R := by
  intro x y hxy
  refine sum_congr rfl fun W _ => ?_
  by_cases hWR : W ⊆ R
  · congr 1
    exact prod_congr rfl fun i hi => by rw [hxy i (hWR hi)]
  · rw [fourier_eq_zero_of_dependsOn hh fun hsub => hWR (subset_union_right.trans hsub),
      zero_mul, zero_mul]

lemma DegLE.coefIn {h : (ι → ℤˣ) → ℝ} {k : ℕ} (hh : DegLE h k) (S : Finset ι) {V : Finset ι}
    (hV : V ⊆ S) : DegLE (coefIn S V h) (k - V.card) := by
  intro W hW
  rw [fourier_coefIn]
  split_ifs with hWS
  · refine hh _ ?_
    rw [card_union_of_disjoint (disjoint_of_subset_left hV hWS.symm)]
    omega
  · rfl

lemma coefIn_congr {S V : Finset ι} {h h' : (ι → ℤˣ) → ℝ}
    (hh : ∀ W, Disjoint W S → fourier h (V ∪ W) = fourier h' (V ∪ W)) (x : ι → ℤˣ) :
    coefIn S V h x = coefIn S V h' x :=
  sum_congr rfl fun W hW => by rw [hh W (mem_filter.mp hW).2]

lemma coefIn_congr_fun {S V : Finset ι} {h h' : (ι → ℤˣ) → ℝ} (hh : ∀ x, h x = h' x)
    (x : ι → ℤˣ) : coefIn S V h x = coefIn S V h' x := by
  rw [funext hh]

lemma coefIn_add (S V : Finset ι) (h h' : (ι → ℤˣ) → ℝ) (x : ι → ℤˣ) :
    coefIn S V (fun y => h y + h' y) x = coefIn S V h x + coefIn S V h' x := by
  simp only [coefIn, fourier_add, add_mul, sum_add_distrib]

lemma coefIn_const_mul (S V : Finset ι) (a : ℝ) (h : (ι → ℤˣ) → ℝ) (x : ι → ℤˣ) :
    coefIn S V (fun y => a * h y) x = a * coefIn S V h x := by
  simp only [coefIn, fourier_const_mul, mul_sum, mul_assoc]

lemma coefIn_eq_zero_of_dependsOn {S V : Finset ι} {h : (ι → ℤˣ) → ℝ} (hh : DependsOn h Sᶜ)
    (hV : V ⊆ S) (hV0 : V.Nonempty) (x : ι → ℤˣ) : coefIn S V h x = 0 := by
  obtain ⟨i, hi⟩ := hV0
  refine sum_eq_zero fun W _ => ?_
  rw [fourier_eq_zero_of_dependsOn hh fun hsub =>
    mem_compl.mp (hsub (mem_union_left W hi)) (hV hi), zero_mul]

lemma coefIn_expansion (S : Finset ι) (h : (ι → ℤˣ) → ℝ) (x : ι → ℤˣ) :
    h x = ∑ V ∈ S.powerset, chi V x * coefIn S V h x := by
  have hdisj : ∀ V ∈ S.powerset, ∀ W ∈ univ.filter (fun W : Finset ι => Disjoint W S),
      Disjoint V W := fun V hV W hW =>
    disjoint_of_subset_left (mem_powerset.mp hV) (mem_filter.mp hW).2.symm
  rw [fourier_expansion h x]
  calc ∑ U, fourier h U * chi U x
      = ∑ p ∈ S.powerset ×ˢ univ.filter (fun W : Finset ι => Disjoint W S),
          fourier h (p.1 ∪ p.2) * chi (p.1 ∪ p.2) x := by
        refine (sum_nbij' (fun p => p.1 ∪ p.2) (fun U => (U ∩ S, U \ S)) ?_ ?_ ?_ ?_ ?_).symm
        · exact fun _ _ => mem_univ _
        · intro U _
          simp only [mem_product, mem_powerset, mem_filter, mem_univ, true_and]
          exact ⟨inter_subset_right, Finset.sdiff_disjoint⟩
        · rintro ⟨V, W⟩ hp
          obtain ⟨hV, hW⟩ := mem_product.mp hp
          have hV' : ∀ i, i ∈ V → i ∈ S := fun i hi => mem_powerset.mp hV hi
          have hW' : ∀ i, i ∈ W → i ∉ S := fun i hi => disjoint_left.mp (mem_filter.mp hW).2 hi
          show ((V ∪ W) ∩ S, (V ∪ W) \ S) = (V, W)
          rw [Prod.mk.injEq]
          constructor <;> ext i <;> simp only [mem_inter, mem_union, mem_sdiff] <;>
            have := hV' i <;> have := hW' i <;> tauto
        · intro U _
          show U ∩ S ∪ U \ S = U
          ext i
          simp only [mem_union, mem_inter, mem_sdiff]
          tauto
        · exact fun _ _ => rfl
    _ = ∑ V ∈ S.powerset, ∑ W ∈ univ.filter (fun W : Finset ι => Disjoint W S),
          fourier h (V ∪ W) * chi (V ∪ W) x := sum_product _ _ _
    _ = ∑ V ∈ S.powerset, chi V x * coefIn S V h x := by
        refine sum_congr rfl fun V hV => ?_
        rw [coefIn, mul_sum]
        refine sum_congr rfl fun W hW => ?_
        rw [chi_union_of_disjoint (hdisj V hV W hW)]
        ring

lemma coefIn_eq_of_eq_sum {S M : Finset ι} (hM : M ⊆ S) {h : (ι → ℤˣ) → ℝ}
    {G : Finset ι → (ι → ℤˣ) → ℝ} (hG : ∀ V ∈ S.powerset, DependsOn (G V) Sᶜ)
    (hh : ∀ x, h x = ∑ V ∈ S.powerset, chi V x * G V x) (x : ι → ℤˣ) :
    coefIn S M h x = G M x := by
  have hMS : M ∈ S.powerset := mem_powerset.mpr hM
  have hchi : ∀ (V : Finset ι) (φ : (ι → ℤˣ) → ℝ) (U : Finset ι),
      fourier (fun y => chi V y * φ y) U = fourier φ (symmDiff U V) := fun V φ U => by
    rw [← fourier_mul_chi]
    congr 1
    funext y
    ring
  refine eq_of_fourier_eq (fun W => ?_) x
  rw [fourier_coefIn]
  split_ifs with hW
  · rw [funext hh, fourier_sum, sum_eq_single_of_mem M hMS, hchi]
    · congr 1
      ext i
      simp only [mem_symmDiff, mem_union]
      have := fun hiW : i ∈ W => fun hiM : i ∈ M => disjoint_left.mp hW hiW (hM hiM)
      tauto
    · intro V hV hVM
      rw [hchi]
      refine fourier_eq_zero_of_dependsOn (hG V hV) fun hsub => ?_
      obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ V ↔ i ∈ M) := by
        by_contra hc
        push Not at hc
        exact hVM (Finset.ext hc)
      have hiS : i ∈ S := by
        by_cases hiV : i ∈ V
        · exact mem_powerset.mp hV hiV
        · exact hM (by tauto)
      have hiW : i ∉ W := fun h => disjoint_left.mp hW h hiS
      refine mem_compl.mp (hsub ?_) hiS
      rw [mem_symmDiff, mem_union]
      tauto
  · exact (fourier_eq_zero_of_dependsOn (hG M hMS) fun hsub =>
      hW (disjoint_left.mpr fun i hiW hiS => mem_compl.mp (hsub hiW) hiS)).symm

lemma coefIn_empty_of_dependsOn {S : Finset ι} {h : (ι → ℤˣ) → ℝ} (hh : DependsOn h Sᶜ)
    (x : ι → ℤˣ) : coefIn S ∅ h x = h x := by
  rw [coefIn_expansion S h x, sum_eq_single_of_mem ∅ (empty_mem_powerset S) fun V hV hV0 => by
    rw [coefIn_eq_zero_of_dependsOn hh (mem_powerset.mp hV) (nonempty_iff_ne_empty.mpr hV0),
      mul_zero], chi_empty, one_mul]

private lemma fourier_eq_zero_of_flip_eq {φ : (ι → ℤˣ) → ℝ} {j : ι}
    (hφ : ∀ x, φ (flip j x) = φ x) {U : Finset ι} (hj : j ∈ U) : fourier φ U = 0 := by
  have h : ∑ x, φ x * chi U x = 0 := by
    refine sum_eq_zero_of_flip_neg j _ fun x => ?_
    show φ (flip j x) * chi U (flip j x) = -(φ x * chi U x)
    rw [hφ, chi_flip_of_mem hj]
    ring
  simp only [fourier, h, mul_zero]

lemma coefIn_mul_left {S M : Finset ι} (hM : M ⊆ S) {u : (ι → ℤˣ) → ℝ} (hu : DependsOn u Sᶜ)
    (h : (ι → ℤˣ) → ℝ) (x : ι → ℤˣ) :
    coefIn S M (fun y => u y * h y) x = u x * coefIn S M h x :=
  coefIn_eq_of_eq_sum (G := fun V y => u y * coefIn S V h y) hM
    (fun V _ => hu.mul (dependsOn_coefIn S V h))
    (fun y => by
      show u y * h y = ∑ V ∈ S.powerset, chi V y * (u y * coefIn S V h y)
      rw [coefIn_expansion S h y, mul_sum]
      exact sum_congr rfl fun V _ => by ring) x

/-- **(3)**: if the coefficient of `x^S` in `f` is a non-zero multiple of `u_F`, where `S` is a
set of `d - t > 0` indices disjoint from the equations of `F` and from `R(f (1 - 1_F))`, then
`f 1_F` has degree at most `d`. -/
theorem degLE_indicator_mul (f : (ι → ℤˣ) → ℤˣ) {d : ℕ} (hf : DegLE (toReal f) d)
    {F : Finset (ι → ℤˣ)} (hF : IsFlat F) {S : Finset ι} (hS : S.card + eqCount F = d)
    (hS0 : 0 < S.card) (hSF : Disjoint S (eqIdx F))
    (hSrel : ∀ j ∈ S, ∀ x, x ∉ F → f (flip j x) = f x)
    {lam : ℝ} (hlam : lam ≠ 0)
    (htop : ∀ U : Finset ι, Disjoint U S → fourier (toReal f) (S ∪ U) = lam * fourier (uFlat F) U) :
    DegLE (fun x => if x ∈ F then toReal f x else 0) d := by
  obtain ⟨φ, hφ⟩ : ∃ φ : (ι → ℤˣ) → ℝ, φ = fun x => if x ∈ F then toReal f x else 0 :=
    ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (ι → ℤˣ) → ℝ, ρ = fun x => if x ∈ F then 0 else toReal f x :=
    ⟨_, rfl⟩
  rw [← hφ, show d = eqCount F + S.card by omega]
  have hφ0 : ∀ x, x ∉ F → φ x = 0 := fun x hx => by simp [hφ, hx]
  have hSne : S.Nonempty := card_pos.mp hS0
  have hSc : ∀ j ∈ S, j ∉ eqIdx F := fun j hj => disjoint_left.mp hSF hj
  have huS : DependsOn (uFlat F) Sᶜ := fun x y hxy =>
    dependsOn_uFlat F x y fun j hj => hxy j (mem_compl.mpr fun hjS => hSc j hjS hj)
  have hρ0 : ∀ U : Finset ι, ¬ Disjoint U S → fourier ρ U = 0 := fun U hU => by
    obtain ⟨j, hjU, hjS⟩ := not_disjoint_iff.mp hU
    have hmem : ∀ x, flip j x ∈ F ↔ x ∈ F := fun x => by
      have h := flip_mem_hull_iff hF.1 (hSc j hjS) (x := x)
      rwa [hF.2] at h
    refine fourier_eq_zero_of_flip_eq (fun x => ?_) hjU
    by_cases hx : x ∈ F
    · simp [hρ, hx, (hmem x).mpr hx]
    · simp [hρ, hx, (hmem x).not.mpr hx, toReal, hSrel j hjS x hx]
  have hsplit : ∀ U, fourier (toReal f) U = fourier φ U + fourier ρ U := fun U => by
    rw [← fourier_add]
    congr 1
    funext x
    by_cases hx : x ∈ F <;> simp [hφ, hρ, hx]
  have hcoefφ : ∀ V, V ⊆ S → V.Nonempty → ∀ x, coefIn S V φ x = coefIn S V (toReal f) x :=
    fun V hV hV0 => coefIn_congr fun W _ => by
      obtain ⟨i, hi⟩ := hV0
      rw [hsplit, hρ0 _ (not_disjoint_iff.mpr ⟨i, mem_union_left W hi, hV hi⟩), add_zero]
  have hPdep : DependsOn (param F φ) (reps F) := dependsOn_param F φ
  have hφP : ∀ V, V ⊆ S → ∀ x, coefIn S V φ x = uFlat F x * coefIn S V (param F φ) x :=
    fun V hV x => by rw [coefIn_congr_fun (eq_uFlat_mul_param hF hφ0), coefIn_mul_left hV huS]
  have hdegV : ∀ V, V ⊆ S → V.Nonempty →
      DegLE (coefIn S V (param F φ)) (S.card - V.card) := fun V hV hV0 => by
    have hVS := card_le_card hV
    refine (degLE_uFlat_mul_iff hF (hPdep.coefIn S V) _).mp ?_
    exact ((hf.coefIn S hV).congr fun x => by rw [← hcoefφ V hV hV0, hφP V hV]).mono
      (by omega)
  have hPS : ∀ x, coefIn S S (param F φ) x = lam := fun x => by
    have h1 : coefIn S S (toReal f) (lift F x) = lam * uFlat F (lift F x) := by
      rw [← coefIn_empty_of_dependsOn huS, coefIn, coefIn, mul_sum]
      exact sum_congr rfl fun W hW => by rw [htop W (mem_filter.mp hW).2, empty_union]; ring
    have hu : uFlat F (lift F x) ≠ 0 := fun h => by
      have h2 := uFlat_sq hF (lift F x)
      rw [ite_eq_left (lift_mem hF x), h] at h2
      norm_num at h2
    rw [← hcoefφ S subset_rfl hSne, hφP S subset_rfl] at h1
    rw [← (hPdep.coefIn S S) _ _ fun r hr => lift_apply_of_mem_reps F x hr]
    exact mul_left_cancel₀ hu (h1.trans (mul_comm _ _))
  have hP2 : ∀ x, param F φ x * param F φ x = 1 := fun x => by
    have h1 := toReal_sq f (lift F x)
    have h2 := uFlat_sq hF (lift F x)
    rw [ite_eq_left (lift_mem hF x)] at h2
    have h3 : param F φ x = toReal f (lift F x) * uFlat F (lift F x) := by
      simp [param, hφ, lift_mem hF x]
    rw [h3]
    linear_combination uFlat F (lift F x) ^ 2 * h1 + h2
  obtain ⟨Q, hQ⟩ : ∃ Q : (ι → ℤˣ) → ℝ,
      ∀ x, Q x = ∑ V ∈ S.powerset.erase ∅, chi V x * coefIn S V (param F φ) x :=
    ⟨_, fun _ => rfl⟩
  have hPQ : ∀ x, param F φ x = coefIn S ∅ (param F φ) x + Q x := fun x => by
    rw [hQ, coefIn_expansion S (param F φ) x, ← add_sum_erase _ _ (empty_mem_powerset S),
      chi_empty, one_mul]
  have hQdeg : DegLE Q S.card := by
    have h : ∀ V ∈ S.powerset.erase ∅,
        DegLE (fun x => chi V x * coefIn S V (param F φ) x) S.card := fun V hV => by
      obtain ⟨hV0, hV⟩ := mem_erase.mp hV
      have hVS := mem_powerset.mp hV
      have := card_le_card hVS
      exact ((degLE_chi V).mul (hdegV V hVS (nonempty_iff_ne_empty.mpr hV0))).mono (by omega)
    exact (DegLE.sum h).congr fun x => (hQ x).symm
  have hP₀dep : DependsOn (coefIn S ∅ (param F φ)) Sᶜ := dependsOn_coefIn S ∅ _
  have hQS : ∀ x, coefIn S S Q x = lam := fun x => by
    have h := coefIn_congr_fun (S := S) (V := S) hPQ x
    rw [coefIn_add, coefIn_eq_zero_of_dependsOn hP₀dep subset_rfl hSne, zero_add, hPS] at h
    exact h.symm
  have hkey : ∀ x, coefIn S ∅ (param F φ) x * (2 * lam) +
      coefIn S S (fun y => Q y * Q y) x = 0 := fun x => by
    have h1 : ∀ y, (1 : ℝ) = coefIn S ∅ (param F φ) y * coefIn S ∅ (param F φ) y +
        coefIn S ∅ (param F φ) y * (2 * Q y) + Q y * Q y := fun y => by
      have h := hP2 y
      rw [hPQ y] at h
      linear_combination -h
    have h2 := coefIn_congr_fun (S := S) (V := S) h1 x
    rw [coefIn_add, coefIn_add, coefIn_mul_left subset_rfl hP₀dep,
      coefIn_mul_left subset_rfl hP₀dep, coefIn_const_mul, hQS,
      coefIn_eq_zero_of_dependsOn hP₀dep subset_rfl hSne,
      coefIn_eq_zero_of_dependsOn (h := fun _ => (1 : ℝ)) (fun _ _ _ => rfl) subset_rfl hSne]
      at h2
    linear_combination -h2
  have hP₀deg : DegLE (coefIn S ∅ (param F φ)) S.card := by
    have h := ((hQdeg.mul hQdeg).coefIn S subset_rfl).const_mul (-(2 * lam)⁻¹)
    rw [show S.card + S.card - S.card = S.card by omega] at h
    have h2 : (2 * lam)⁻¹ * (2 * lam) = 1 := inv_mul_cancel₀ (mul_ne_zero two_ne_zero hlam)
    exact h.congr fun x => by
      linear_combination (-(2 * lam)⁻¹) * hkey x + coefIn S ∅ (param F φ) x * h2
  exact (degLE_iff_param hF hφ0 S.card).mpr
    ((hP₀deg.add hQdeg).congr fun x => (hPQ x).symm)

end MaximalRelevantVariables
