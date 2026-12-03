module

public import MaximalRelevantVariables.Config
public import MaximalRelevantVariables.Lemma4
public import MaximalRelevantVariables.Lemma5
public import MaximalRelevantVariables.Section4
public import MaximalRelevantVariables.Lemma9
public import MaximalRelevantVariables.Gval
public import MaximalRelevantVariables.SideDoubling
public import MaximalRelevantVariables.BlockFlat
public import MaximalRelevantVariables.PartitionBound
public import MaximalRelevantVariables.Lemma8

/-!
# Section 6: counting

All the geometric content of Sections 4–6 is packaged here into the two arithmetic inputs of
`NumericCore`: the case `c = 0` and the case `c > 0`.

The proof develops, as local lemmas:

* Lemma 6 for every optimal pair: the indicator of `{D_i f ≠ 0}` has the same coefficients as
  `P(B | A) 1_A` along a set `B` given by equations outside which `D_y f` vanishes, and each
  remaining relevant variable contributes at least `5/4` in expectation to `2^d w`;
* the doubling construction (7) applied to the derivative of an optimal pair, which keeps the
  flat `A` up to the substituted equation;
* the case `c = 0`;
* the counts of Section 6 for a partition into flats of copies of `D_i f`: the rows and columns
  of the spectrum (`d_y`, `t_y`, `Inf_y`), the weight after fixing `i_j` and `R(D_{i_j} f)`, and
  the weight after fixing `Z ∪ D ∪ {i_1, …, i_m}`;
* an optimal configuration whose equations use the fewest indices, for which every derivative of
  the partition has at most `h` relevant variables outside the indices of its equations.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MaximalRelevantVariables

open Finset

namespace Sec6

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Characters on flats -/

/-- `χ_S` is constant on `X`. -/
def ConstOn (S : Finset ι) (X : Finset (ι → ℤˣ)) : Prop :=
  ∀ x ∈ X, ∀ x' ∈ X, chi S x = chi S x'

lemma ConstOn.mono {S : Finset ι} {X Y : Finset (ι → ℤˣ)} (h : ConstOn S X) (hYX : Y ⊆ X) :
    ConstOn S Y := fun x hx x' hx' => h x (hYX hx) x' (hYX hx')

lemma ConstOn.symmDiff {S T : Finset ι} {X : Finset (ι → ℤˣ)} (hS : ConstOn S X)
    (hT : ConstOn T X) : ConstOn (symmDiff S T) X := fun x hx x' hx' => by
  rw [← chi_mul, ← chi_mul, hS x hx x' hx', hT x hx x' hx']

lemma chi_pair {a b : ι} (hab : a ≠ b) (x : ι → ℤˣ) : chi {a, b} x = sgn (x a * x b) := by
  rw [chi, prod_pair hab, sgn_mul]

lemma constOn_pair_iff {a b : ι} (hab : a ≠ b) {X : Finset (ι → ℤˣ)} :
    ConstOn {a, b} X ↔ Linked X a b := by
  simp only [ConstOn, Linked, chi_pair hab]
  constructor
  · intro h x hx x' hx'
    exact sgn_injective (h x hx x' hx')
  · intro h x hx x' hx'
    rw [h x hx x' hx']

lemma chi_congr {S : Finset ι} {x y : ι → ℤˣ} (h : ∀ j ∈ S, x j = y j) : chi S x = chi S y :=
  prod_congr rfl fun j hj => by rw [h j hj]

lemma blockOf_mem_blocks (A : Finset (ι → ℤˣ)) (a : ι) : blockOf A a ∈ blocks A :=
  mem_blocks.mpr ⟨a, by ext b; simp [mem_blockOf]⟩

/-- A flat on which `χ_S` is constant contains two distinct linked indices of `S`. -/
lemma exists_linked_of_constOn {B : Finset (ι → ℤˣ)} (hB : IsFlat B) {S : Finset ι}
    (hS : ConstOn S B) (hne : S.Nonempty) : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ Linked B a b := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a, ha⟩ := hne
  obtain ⟨x, hx⟩ := hB.1
  have hx' : flipSet (blockOf B a) x ∈ B := by
    have h := flipSet_mem_hull (blockOf_mem_blocks B a) (subset_hull B hx)
    rwa [hB.2] at h
  have hchi : chi S (flipSet (blockOf B a) x) = chi S (flip a x) := by
    refine chi_congr fun j hj => ?_
    by_cases hja : j = a
    · subst hja
      simp [flipSet, flip, mem_blockOf_self]
    · have hjP : j ∉ blockOf B a := fun h => hcon a ha j hj (Ne.symm hja) (mem_blockOf.mp h)
      simp [flipSet, hjP, flip, Function.update_of_ne hja]
  have h1 := hS x hx _ hx'
  rw [hchi, chi_flip_of_mem ha] at h1
  exact chi_ne_zero S x (by linarith)

/-- Pointwise product of sign vectors. -/
def mulPt (v x : ι → ℤˣ) : ι → ℤˣ := fun j => v j * x j

/-- A character which is not constant on a flat sums to zero over it. -/
lemma sum_chi_eq_zero_of_not_constOn {B : Finset (ι → ℤˣ)} (hB : IsFlat B) {S : Finset ι}
    (hS : ¬ ConstOn S B) : ∑ x ∈ B, chi S x = 0 := by
  simp only [ConstOn, not_forall] at hS
  obtain ⟨x, hx, x', hx', hne⟩ := hS
  set v : ι → ℤˣ := fun j => x j * x' j with hv
  have hmem : ∀ z ∈ B, mulPt v z ∈ B := by
    intro z hz
    have h : mulPt v z ∈ hull B := by
      refine mem_hull.mpr fun a b hab w hw => ?_
      have h1 := hab x hx w hw
      have h2 := hab x' hx' w hw
      have h3 := hab z hz w hw
      calc mulPt v z a * mulPt v z b = (x a * x b) * (x' a * x' b) * (z a * z b) := by
            simp only [mulPt, hv]; ac_rfl
        _ = (w a * w b) * (w a * w b) * (w a * w b) := by rw [h1, h2, h3]
        _ = w a * w b := by rw [Int.units_mul_self, one_mul]
    rwa [hB.2] at h
  have hinv : ∀ z, mulPt v (mulPt v z) = z := fun z => funext fun j => by
    simp only [mulPt, hv]
    calc x j * x' j * (x j * x' j * z j) = (x j * x j) * (x' j * x' j) * z j := by ac_rfl
      _ = z j := by rw [Int.units_mul_self, Int.units_mul_self, one_mul, one_mul]
  have hxx : chi S x * chi S x' = -1 := by
    rcases chi_eq_one_or S x with h | h <;> rcases chi_eq_one_or S x' with h' | h'
    · exact absurd (h.trans h'.symm) hne
    · rw [h, h']; norm_num
    · rw [h, h']; norm_num
    · exact absurd (h.trans h'.symm) hne
  have hchi : ∀ z, chi S (mulPt v z) = -chi S z := fun z => by
    have : chi S (mulPt v z) = chi S x * chi S x' * chi S z := by
      simp only [chi, mulPt, hv, sgn_mul, prod_mul_distrib]
    rw [this, hxx]
    ring
  have hsum : ∑ z ∈ B, chi S (mulPt v z) = ∑ z ∈ B, chi S z :=
    sum_nbij' (mulPt v) (mulPt v) hmem hmem (fun z _ => hinv z) (fun z _ => hinv z)
      (fun z _ => rfl)
  simp only [hchi, sum_neg_distrib] at hsum
  linarith

/-- With no equations, two distinct indices are never linked. -/
lemma not_linked_of_eqCount_eq_zero {S : Finset (ι → ℤˣ)} (h0 : eqCount S = 0) {a b : ι}
    (hab : a ≠ b) : ¬ Linked S a b := by
  intro hl
  have h2 : 2 ≤ (blockOf S a).card := by
    have hsub : ({a, b} : Finset ι) ⊆ blockOf S a := by
      intro c hc
      rcases mem_insert.mp hc with rfl | hc
      · exact mem_blockOf_self S c
      · rw [mem_singleton.mp hc]
        exact mem_blockOf.mpr hl
    have := card_le_card hsub
    rwa [card_pair hab] at this
  have h1 := single_le_sum (f := fun B : Finset ι => B.card - 1) (fun _ _ => Nat.zero_le _)
    (blockOf_mem_blocks S a)
  rw [← eqCount_eq_sum, h0] at h1
  omega

lemma exists_side_of_not_linked {X : Finset (ι → ℤˣ)} {a b : ι} (h : ¬ Linked X a b)
    (ε : ℤˣ) : ∃ x ∈ X, x a * x b = ε := by
  by_contra hc
  push Not at hc
  apply h
  intro x hx x' hx'
  rw [Int.units_ne_iff_eq_neg.mp (hc x hx), Int.units_ne_iff_eq_neg.mp (hc x' hx')]

/-! ### Supports and sides -/

/-- The indicator of the support. -/
noncomputable def ind (φ : (ι → ℤˣ) → ℝ) : (ι → ℤˣ) → ℝ := fun x => if φ x = 0 then 0 else 1

lemma ind_dbl (a b : ι) (ε : ℤˣ) (V : Finset ι) (φ : (ι → ℤˣ) → ℝ) :
    ind (dbl a b ε V φ) = dbl a b ε V (ind φ) := by
  funext w
  by_cases h : w (Sum.inl a) * w (Sum.inl b) = ε
  · rw [dbl_of_mul_eq _ h]
    simp only [ind, dbl_of_mul_eq _ h]
  · rw [dbl_of_mul_ne _ h]
    simp only [ind, dbl_of_mul_ne _ h]

lemma card_side_add (X : Finset (ι → ℤˣ)) (a b : ι) :
    (X.filter fun x => x a * x b = 1).card + (X.filter fun x => x a * x b = -1).card =
      X.card := by
  have h : (X.filter fun x => x a * x b = -1) = X.filter fun x => ¬ (x a * x b = 1) :=
    filter_congr fun x _ => Int.units_ne_iff_eq_neg.symm
  rw [h, card_filter_add_card_filter_not]

lemma sum_sgn_side (X : Finset (ι → ℤˣ)) (a b : ι) :
    ∑ x ∈ X, sgn (x a * x b) =
      ((X.filter fun x => x a * x b = 1).card : ℝ) -
        (X.filter fun x => x a * x b = -1).card := by
  rw [← sum_filter_add_sum_filter_not X (fun x => x a * x b = 1)]
  have h1 : ∑ x ∈ X.filter (fun x => x a * x b = 1), sgn (x a * x b) =
      (X.filter fun x => x a * x b = 1).card := by
    rw [sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2, sgn_one]]
    simp
  have h2 : ∑ x ∈ X.filter (fun x => ¬ x a * x b = 1), sgn (x a * x b) =
      -((X.filter fun x => x a * x b = -1).card : ℝ) := by
    have hf : X.filter (fun x => ¬ x a * x b = 1) = X.filter (fun x => x a * x b = -1) :=
      filter_congr fun x _ => Int.units_ne_iff_eq_neg
    rw [hf, sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2, sgn_neg, sgn_one]]
    simp
  rw [h1, h2]
  ring

lemma fourier_ind_pair (φ : (ι → ℤˣ) → ℝ) {a b : ι} (hab : a ≠ b) :
    fourier (ind φ) {a, b} = ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
      (((supp φ).filter fun x => x a * x b = 1).card -
        ((supp φ).filter fun x => x a * x b = -1).card : ℝ) := by
  rw [fourier, ← sum_sgn_side]
  congr 1
  rw [supp, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  rw [chi_pair hab]
  simp only [ind]
  split_ifs <;> simp_all

/-- The support of a doubled function. -/
lemma card_supp_dbl (φ : (ι → ℤˣ) → ℝ) {a b : ι} (hab : a ≠ b) (ε : ℤˣ) {V : Finset ι}
    (haV : a ∉ V) (hbV : b ∉ V) :
    ((supp (dbl a b ε V φ)).card : ℝ) =
      2 * 2 ^ V.card * ((supp φ).filter fun x => x a * x b = ε).card := by
  set G : (ι → ℤˣ) → ℝ := fun x => if x a * x b = ε ∧ φ x ≠ 0 then 1 else 0 with hG
  set H : ℤˣ → (ι → ℤˣ) → ℝ := fun s y => if s ≠ ε ∧ φ y ≠ 0 then 1 else 0 with hH
  have hsplit : ∀ w : ι ⊕ V → ℤˣ, (if dbl a b ε V φ w ≠ 0 then (1 : ℝ) else 0) =
      G (fun j => w (Sum.inl j)) + H (w (Sum.inl a) * w (Sum.inl b)) (otherPt a V w) := by
    intro w
    by_cases h : w (Sum.inl a) * w (Sum.inl b) = ε
    · rw [dbl_of_mul_eq φ h]
      simp [hG, hH, h]
    · rw [dbl_of_mul_ne φ h]
      simp [hG, hH, h]
  have h1 : ((supp (dbl a b ε V φ)).card : ℝ) =
      ∑ w, (if dbl a b ε V φ w ≠ 0 then (1 : ℝ) else 0) := by
    rw [supp, natCast_card_filter]
  have h2 := sum_otherPt_eq hab haV hbV H
  have h3 : ∀ w : ι ⊕ V → ℤˣ, H (-(w (Sum.inl a) * w (Sum.inl b))) (fun j => w (Sum.inl j)) =
      G (fun j => w (Sum.inl j)) := by
    intro w
    have : -(w (Sum.inl a) * w (Sum.inl b)) ≠ ε ↔ w (Sum.inl a) * w (Sum.inl b) = ε := by
      rw [Int.units_ne_iff_eq_neg, neg_inj]
    simp only [hH, hG, this]
  have h4 : (((supp φ).filter fun x => x a * x b = ε).card : ℝ) = ∑ x, G x := by
    rw [hG, ← natCast_card_filter]
    congr 2
    ext x
    simp [supp, and_comm]
  rw [h1, sum_congr rfl fun w _ => hsplit w, sum_add_distrib, h2, sum_congr rfl fun w _ => h3 w,
    sum_comp_inl_eq, h4]
  ring

/-- The influence of an old index in a doubled function. -/
lemma infl_dbl (g : (ι → ℤˣ) → ℤˣ) {a b j : ι} (hab : a ≠ b) (ε : ℤˣ) {V : Finset ι}
    (haV : a ∉ V) (hbV : b ∉ V) (hja : j ≠ a) (hjb : j ≠ b) (hjV : j ∉ V) :
    infl (dbl a b ε V g) (Sum.inl j) =
      2 * ((supp (deriv j (toReal g))).filter fun x => x a * x b = ε).card /
        2 ^ Fintype.card ι := by
  unfold infl
  rw [toReal_dbl, deriv_dbl_inl _ ε V hja hjb hjV, card_supp_dbl _ hab ε haV hbV,
    Fintype.card_sum, Fintype.card_coe, pow_add]
  field_simp

/-! ### Relevance on the sides -/

lemma deriv_ne_zero_iff_flip (g : (ι → ℤˣ) → ℤˣ) (y : ι) (z : ι → ℤˣ) :
    deriv y (toReal g) z ≠ 0 ↔ g (flip y z) ≠ g z := by
  rw [deriv_toReal_ne_zero_iff]
  rcases Int.units_eq_one_or (z y) with h | h
  · have h1 : Function.update z y 1 = z := by rw [← h, Function.update_eq_self]
    have h2 : Function.update z y (-1) = flip y z := by rw [flip, h]
    rw [h1, h2]
    exact ne_comm
  · have h1 : Function.update z y (-1) = z := by rw [← h, Function.update_eq_self]
    have h2 : Function.update z y 1 = flip y z := by rw [flip, h, neg_neg]
    rw [h1, h2]

lemma mem_relSet_onSide_of_deriv (g : (ι → ℤˣ) → ℤˣ) {a b j : ι} (hab : a ≠ b) (hja : j ≠ a)
    (hjb : j ≠ b) {ε : ℤˣ} {x : ι → ℤˣ} (hx : deriv j (toReal g) x ≠ 0)
    (hxε : x a * x b = ε) : j ∈ relSet (onSide a b ε g) := by
  rw [mem_relSet, isRel_onSide_iff g hab ε hja hjb]
  exact ⟨x, hxε, (deriv_ne_zero_iff_flip g j x).mp hx⟩

/-- A variable whose derivative vanishes off a set on one side is relevant on that side only. -/
lemma mem_onlyOn_of_vanish (g : (ι → ℤˣ) → ℤˣ) {a b y : ι} (hab : a ≠ b) (hya : y ≠ a)
    (hyb : y ≠ b) (hy : y ∈ relSet g) {B : Finset (ι → ℤˣ)}
    (hyB : ∀ x, x ∉ B → deriv y (toReal g) x = 0) {ε : ℤˣ} (hBε : ∀ x ∈ B, x a * x b = ε) :
    y ∈ onlyOn g a b ε := by
  obtain ⟨x, hx⟩ := (isRel_iff_exists_deriv g y).mp (mem_relSet.mp hy)
  have hxB : x ∈ B := by
    by_contra h
    exact hx (hyB x h)
  simp only [onlyOn, mem_sdiff, mem_insert, mem_singleton, not_or]
  refine ⟨⟨mem_relSet_onSide_of_deriv g hab hya hyb hx (hBε x hxB), fun h => ?_⟩, hya, hyb⟩
  rw [mem_relSet, isRel_onSide_iff g hab (-ε) hya hyb] at h
  obtain ⟨z, hz, hzne⟩ := h
  have hzd := (deriv_ne_zero_iff_flip g y z).mpr hzne
  have hzB : z ∈ B := by
    by_contra h
    exact hzd (hyB z h)
  have := hBε z hzB
  rw [hz] at this
  exact units_ne_neg_self ε this.symm

/-! ### Relevant variables of real functions on the sides -/

lemma flip_at_self (i : ι) (x : ι → ℤˣ) : flip i x i = -x i := by
  simp [flip]

lemma flip_at_ne {i j : ι} (h : j ≠ i) (x : ι → ℤˣ) : flip i x j = x j := by
  simp [flip, Function.update_of_ne h]

lemma flip_comm (i j : ι) (x : ι → ℤˣ) : flip i (flip j x) = flip j (flip i x) := by
  funext l
  by_cases hi : l = i <;> by_cases hj : l = j
  · subst hi; subst hj; rfl
  · subst hi; simp [flip_at_self, flip_at_ne hj]
  · subst hj; simp [flip_at_self, flip_at_ne hi]
  · simp [flip_at_ne hi, flip_at_ne hj]

lemma update_flip_comm {a c : ι} (hca : c ≠ a) (x : ι → ℤˣ) (v : ℤˣ) :
    Function.update (flip c x) a v = flip c (Function.update x a v) := by
  funext l
  by_cases hl : l = a
  · subst hl
    rw [Function.update_self, flip_at_ne (Ne.symm hca), Function.update_self]
  · rw [Function.update_of_ne hl]
    by_cases hlc : l = c
    · subst hlc
      rw [flip_at_self, flip_at_self, Function.update_of_ne hca]
    · rw [flip_at_ne hlc, flip_at_ne hlc, Function.update_of_ne hl]

lemma update_flip_self (a : ι) (x : ι → ℤˣ) (v : ℤˣ) :
    Function.update (flip a x) a v = Function.update x a v := by
  rw [flip, Function.update_idem]

lemma mem_rel_of_flip {φ : (ι → ℤˣ) → ℝ} {c : ι} {x : ι → ℤˣ} (h : φ (flip c x) ≠ φ x) :
    c ∈ rel φ :=
  mem_rel.mpr ⟨x, h⟩

lemma notMem_rel_onSide_left (φ : (ι → ℤˣ) → ℝ) {a b : ι} (hab : a ≠ b) (ε : ℤˣ) :
    a ∉ rel (onSide a b ε φ) := by
  intro h
  obtain ⟨x, hx⟩ := mem_rel.mp h
  apply hx
  simp only [onSide]
  rw [update_flip_self, flip_at_ne (Ne.symm hab)]

lemma mem_rel_of_mem_rel_onSide (φ : (ι → ℤˣ) → ℝ) {a b c : ι} (ε : ℤˣ) (hca : c ≠ a)
    (hcb : c ≠ b) (h : c ∈ rel (onSide a b ε φ)) : c ∈ rel φ := by
  obtain ⟨x, hx⟩ := mem_rel.mp h
  simp only [onSide] at hx
  rw [flip_at_ne (Ne.symm hcb), update_flip_comm hca] at hx
  exact mem_rel_of_flip hx

lemma mem_rel_onSide_of_flip (φ : (ι → ℤˣ) → ℝ) {a b c : ι} {ε : ℤˣ} (hca : c ≠ a)
    (hcb : c ≠ b) {y : ι → ℤˣ} (hy : y a * y b = ε) (h : φ (flip c y) ≠ φ y) :
    c ∈ rel (onSide a b ε φ) := by
  have hy' : flip c y a * flip c y b = ε := by
    rw [flip_at_ne (Ne.symm hca), flip_at_ne (Ne.symm hcb), hy]
  refine mem_rel_of_flip (x := y) ?_
  rw [onSide_of_mul_eq φ hy', onSide_of_mul_eq φ hy]
  exact h

lemma card_rel_onSide_le (φ : (ι → ℤˣ) → ℝ) {a b : ι} (hab : a ≠ b) (ε : ℤˣ) :
    (rel (onSide a b ε φ)).card ≤ (rel φ).card := by
  have hsub : rel (onSide a b ε φ) ⊆ (rel φ).image fun c => if c = a then b else c := by
    intro c hc
    rw [mem_image]
    by_cases hca : c = a
    · exact absurd (hca ▸ hc) (notMem_rel_onSide_left φ hab ε)
    by_cases hcb : c = b
    · rw [hcb] at hc ⊢
      obtain ⟨x, hx⟩ := mem_rel.mp hc
      simp only [onSide] at hx
      set z := Function.update x a (ε * x b) with hz
      have hpt : Function.update (flip b x) a (ε * flip b x b) = flip a (flip b z) := by
        funext l
        by_cases hla : l = a
        · rw [hla, Function.update_self, flip_at_self, flip_at_self, flip_at_ne hab, hz,
            Function.update_self, mul_neg]
        · rw [Function.update_of_ne hla, flip_at_ne hla]
          by_cases hlb : l = b
          · rw [hlb, flip_at_self, flip_at_self, hz, Function.update_of_ne (Ne.symm hab)]
          · rw [flip_at_ne hlb, flip_at_ne hlb, hz, Function.update_of_ne hla]
      rw [hpt] at hx
      by_cases hb : φ (flip b z) = φ z
      · refine ⟨a, mem_rel_of_flip (x := flip b z) ?_, by simp⟩
        rw [hb]
        exact hx
      · exact ⟨b, mem_rel_of_flip hb, by simp⟩
    · exact ⟨c, mem_rel_of_mem_rel_onSide φ ε hca hcb hc, by simp [hca]⟩
  exact (card_le_card hsub).trans card_image_le

lemma deriv_onSide (φ : (ι → ℤˣ) → ℝ) {a b i : ι} (hia : i ≠ a) (hib : i ≠ b) (ε : ℤˣ) :
    onSide a b ε (deriv i φ) = deriv i (onSide a b ε φ) := by
  funext x
  simp only [onSide, deriv]
  rw [Function.update_of_ne (Ne.symm hib), Function.update_of_ne (Ne.symm hib),
    Function.update_comm hia, Function.update_comm hia]

lemma rel_deriv_subset (φ : (ι → ℤˣ) → ℝ) (i : ι) : rel (deriv i φ) ⊆ rel φ := by
  intro c hc
  obtain ⟨x, hx⟩ := mem_rel.mp hc
  by_cases hci : c = i
  · subst hci
    apply absurd _ hx
    simp only [deriv]
    rw [update_flip_self, update_flip_self]
  · simp only [deriv] at hx
    rw [update_flip_comm hci, update_flip_comm hci] at hx
    by_contra hcon
    have h1 : φ (flip c (Function.update x i 1)) = φ (Function.update x i 1) := by
      by_contra h
      exact hcon (mem_rel_of_flip h)
    have h2 : φ (flip c (Function.update x i (-1))) = φ (Function.update x i (-1)) := by
      by_contra h
      exact hcon (mem_rel_of_flip h)
    rw [h1, h2] at hx
    exact hx rfl

lemma rel_onSide_deriv_subset (g : (ι → ℤˣ) → ℤˣ) {a b i : ι} (hia : i ≠ a) (hib : i ≠ b)
    (ε : ℤˣ) : rel (onSide a b ε (deriv i (toReal g))) ⊆ relSet (onSide a b ε g) := by
  rw [deriv_onSide _ hia hib]
  refine (rel_deriv_subset _ i).trans ?_
  have : onSide a b ε (toReal g) = toReal (onSide a b ε g) := rfl
  rw [this, rel_toReal]

/-! ### Relevant variables of doubled real functions -/

lemma side_otherPt {a b : ι} (hab : a ≠ b) {ε : ℤˣ} {V : Finset ι} (haV : a ∉ V) (hbV : b ∉ V)
    {w : ι ⊕ V → ℤˣ} (h : w (Sum.inl a) * w (Sum.inl b) ≠ ε) :
    otherPt a V w a * otherPt a V w b = ε := by
  rw [otherPt_mul_otherPt hab haV hbV, Int.units_ne_iff_eq_neg.mp h, neg_neg]

lemma flip_inl_comp {V : Finset ι} (w : ι ⊕ V → ℤˣ) (c : ι) :
    (fun j => flip (Sum.inl c) w (Sum.inl j)) = flip c (fun j => w (Sum.inl j)) :=
  inl_update_inl w c _

lemma flip_inr_comp {V : Finset ι} (w : ι ⊕ V → ℤˣ) (v : V) :
    (fun j => flip (Sum.inr v) w (Sum.inl j)) = fun j => w (Sum.inl j) :=
  inl_update_inr w v _

lemma mem_rel_onSide_of_inr (φ : (ι → ℤˣ) → ℝ) {a b : ι} (hab : a ≠ b) (ε : ℤˣ)
    {V : Finset ι} (haV : a ∉ V) (hbV : b ∉ V) {v : V}
    (h : Sum.inr v ∈ rel (dbl a b ε V φ)) : (v : ι) ∈ rel (onSide a b ε φ) := by
  have hva : (v : ι) ≠ a := fun h => haV (h ▸ v.2)
  have hvb : (v : ι) ≠ b := fun h => hbV (h ▸ v.2)
  obtain ⟨w, hw⟩ := mem_rel.mp h
  rw [flip, dbl_update_inr] at hw
  by_cases he : w (Sum.inl a) * w (Sum.inl b) = ε
  · rw [ite_eq_left he, dbl_of_mul_eq φ he] at hw
    exact absurd rfl hw
  · rw [ite_eq_right he, dbl_of_mul_ne φ he] at hw
    have hz : Function.update (otherPt a V w) (v : ι) (-w (Sum.inr v)) =
        flip (v : ι) (otherPt a V w) := by
      rw [flip, otherPt_of_mem a w v.2]
    rw [hz] at hw
    exact mem_rel_onSide_of_flip φ hva hvb (side_otherPt hab haV hbV he) hw

lemma mem_rel_onSide_of_inl (φ : (ι → ℤˣ) → ℝ) {a b : ι} (hab : a ≠ b) (ε : ℤˣ)
    {V : Finset ι} (haV : a ∉ V) (hbV : b ∉ V) {c : ι} (hca : c ≠ a) (hcb : c ≠ b)
    (h : Sum.inl c ∈ rel (dbl a b ε V φ)) : c ∈ rel (onSide a b ε φ) := by
  obtain ⟨w, hw⟩ := mem_rel.mp h
  by_cases hcV : c ∈ V
  · rw [flip, dbl_update_inl_of_mem φ ε haV hbV hcV] at hw
    by_cases he : w (Sum.inl a) * w (Sum.inl b) = ε
    · rw [ite_eq_left he, dbl_of_mul_eq φ he] at hw
      exact mem_rel_onSide_of_flip φ hca hcb he hw
    · rw [ite_eq_right he, dbl_of_mul_ne φ he] at hw
      exact absurd rfl hw
  · rw [flip, dbl_update_inl_of_notMem φ ε hca hcb hcV] at hw
    by_cases he : w (Sum.inl a) * w (Sum.inl b) = ε
    · rw [dbl_of_mul_eq _ he, dbl_of_mul_eq φ he] at hw
      exact mem_rel_onSide_of_flip φ hca hcb he hw
    · rw [dbl_of_mul_ne _ he, dbl_of_mul_ne φ he] at hw
      have hz : Function.update (otherPt a V w) c (-w (Sum.inl c)) = flip c (otherPt a V w) := by
        rw [flip, otherPt_of_notMem w hcV hca]
      rw [hz] at hw
      exact mem_rel_onSide_of_flip φ hca hcb (side_otherPt hab haV hbV he) hw

lemma dbl_eq_onSide_of_disjoint (φ : (ι → ℤˣ) → ℝ) {a b : ι} (hab : a ≠ b) (ε : ℤˣ)
    {V : Finset ι} (haV : a ∉ V) (hbV : b ∉ V) (hV : Disjoint V (rel (onSide a b ε φ)))
    (w : ι ⊕ V → ℤˣ) : dbl a b ε V φ w = onSide a b ε φ (fun j => w (Sum.inl j)) := by
  by_cases he : w (Sum.inl a) * w (Sum.inl b) = ε
  · rw [dbl_of_mul_eq φ he, onSide_of_mul_eq φ he]
  · rw [dbl_of_mul_ne φ he, ← onSide_of_mul_eq φ (side_otherPt hab haV hbV he)]
    refine dependsOn_rel _ _ _ fun j hj => ?_
    have hjV : j ∉ V := fun h => disjoint_left.mp hV h hj
    have hja : j ≠ a := fun h => notMem_rel_onSide_left φ hab ε (h ▸ hj)
    exact otherPt_of_notMem w hjV hja

lemma rel_comp_inl_subset {V : Finset ι} (ψ : (ι → ℤˣ) → ℝ) :
    rel (fun w : ι ⊕ V → ℤˣ => ψ (fun j => w (Sum.inl j))) ⊆
      (rel ψ).map Function.Embedding.inl := by
  intro p hp
  obtain ⟨w, hw⟩ := mem_rel.mp hp
  rcases p with c | v
  · rw [flip_inl_comp] at hw
    exact mem_map.mpr ⟨c, mem_rel_of_flip hw, rfl⟩
  · rw [flip_inr_comp] at hw
    exact absurd rfl hw

lemma card_rel_dbl_le_of_disjoint (φ : (ι → ℤˣ) → ℝ) {a b : ι} (hab : a ≠ b) (ε : ℤˣ)
    {V : Finset ι} (haV : a ∉ V) (hbV : b ∉ V) (hV : Disjoint V (rel (onSide a b ε φ))) :
    (rel (dbl a b ε V φ)).card ≤ (rel φ).card := by
  have : dbl a b ε V φ = fun w => onSide a b ε φ (fun j => w (Sum.inl j)) :=
    funext (dbl_eq_onSide_of_disjoint φ hab ε haV hbV hV)
  rw [this]
  refine (card_le_card (rel_comp_inl_subset _)).trans ?_
  rw [card_map]
  exact card_rel_onSide_le φ hab ε

lemma card_rel_dbl_le_split (φ : (ι → ℤˣ) → ℝ) {a b : ι} (hab : a ≠ b) (ε : ℤˣ)
    {V : Finset ι} (haV : a ∉ V) (hbV : b ∉ V) :
    (rel (dbl a b ε V φ)).card ≤
      2 + (rel (onSide a b ε φ) \ {a, b}).card + (V ∩ rel (onSide a b ε φ)).card := by
  set W := rel (onSide a b ε φ)
  have hsub : rel (dbl a b ε V φ) ⊆
      ({Sum.inl a, Sum.inl b} ∪ (W \ {a, b}).map Function.Embedding.inl) ∪
        ((univ.filter fun v : V => (v : ι) ∈ W).map Function.Embedding.inr) := by
    intro p hp
    rcases p with c | v
    · by_cases hc : c = a ∨ c = b
      · rcases hc with rfl | rfl <;> simp
      · push Not at hc
        have := mem_rel_onSide_of_inl φ hab ε haV hbV hc.1 hc.2 hp
        refine mem_union_left _ (mem_union_right _ (mem_map.mpr ⟨c, ?_, rfl⟩))
        simp [W, this, hc.1, hc.2]
    · have := mem_rel_onSide_of_inr φ hab ε haV hbV hp
      refine mem_union_right _ (mem_map.mpr ⟨v, ?_, rfl⟩)
      simp [W, this]
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h3 := card_union_le ({Sum.inl a, Sum.inl b} : Finset (ι ⊕ V))
    ((W \ {a, b}).map (Function.Embedding.inl : ι ↪ ι ⊕ V))
  have h4 : ({Sum.inl a, Sum.inl b} : Finset (ι ⊕ V)).card ≤ 2 := card_le_two
  have h5 : ((univ.filter fun v : V => (v : ι) ∈ W).map
      (Function.Embedding.inr : V ↪ ι ⊕ V)).card ≤ (V ∩ W).card := by
    rw [card_map]
    have : ((univ.filter fun v : V => (v : ι) ∈ W).map (Function.Embedding.subtype _)) ⊆
        V ∩ W := by
      intro x hx
      simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype] at hx
      obtain ⟨v, hv, rfl⟩ := hx
      exact mem_inter.mpr ⟨v.2, hv⟩
    have := card_le_card this
    rwa [card_map] at this
  rw [card_map] at h3
  omega

/-- **Doubling does not increase `R(D_i f)` on average.** -/
lemma card_rel_dbl_add_le (g : (ι → ℤˣ) → ℤˣ) (φ : (ι → ℤˣ) → ℝ) {a b : ι} (hab : a ≠ b)
    (hφ : ∀ ε, rel (onSide a b ε φ) ⊆ relSet (onSide a b ε g)) :
    (rel (dbl a b 1 (onlyOn g a b 1) φ)).card +
        (rel (dbl a b (-1) (onlyOn g a b (-1)) φ)).card ≤ 2 * (rel φ).card := by
  have hK1 : ∀ ε : ℤˣ, ∀ c ∈ onlyOn g a b ε, c ∉ rel (onSide a b (-ε) φ) := fun ε c hc h =>
    disjoint_left.mp (disjoint_onlyOn g a b ε) hc (hφ (-ε) h)
  have hab' : ∀ ε : ℤˣ, ∀ c ∈ onlyOn g a b ε, c ≠ a ∧ c ≠ b := fun ε c hc =>
    ⟨fun h => notMem_onlyOn_left g a b ε (h ▸ hc), fun h => notMem_onlyOn_right g a b ε (h ▸ hc)⟩
  by_cases hboth : a ∈ rel φ ∧ b ∈ rel φ
  · -- both `a` and `b` are relevant
    set R' := rel φ \ {a, b}
    have hR' : R'.card + 2 = (rel φ).card := by
      have hsub : ({a, b} : Finset ι) ⊆ rel φ := by
        intro c hc
        rcases mem_insert.mp hc with rfl | hc
        · exact hboth.1
        · rw [mem_singleton.mp hc]; exact hboth.2
      have := card_sdiff_add_card_eq_card hsub
      rw [card_pair hab] at this
      exact this
    have hbound : ∀ ε : ℤˣ, (rel (dbl a b ε (onlyOn g a b ε) φ)).card + (R' ∩ onlyOn g a b (-ε)).card
        ≤ 2 + R'.card + (R' ∩ onlyOn g a b ε).card := by
      intro ε
      have h1 := card_rel_dbl_le_split φ hab ε (notMem_onlyOn_left g a b ε)
        (notMem_onlyOn_right g a b ε)
      have h2 : rel (onSide a b ε φ) \ {a, b} ⊆ R' \ onlyOn g a b (-ε) := by
        intro c hc
        simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hc
        simp only [R', mem_sdiff, mem_insert, mem_singleton, not_or]
        refine ⟨⟨mem_rel_of_mem_rel_onSide φ ε hc.2.1 hc.2.2 hc.1, hc.2.1, hc.2.2⟩, fun h => ?_⟩
        have := hK1 (-ε) c h
        rw [neg_neg] at this
        exact this hc.1
      have h3 : onlyOn g a b ε ∩ rel (onSide a b ε φ) ⊆ R' ∩ onlyOn g a b ε := by
        intro c hc
        rw [mem_inter] at hc
        obtain ⟨hca, hcb⟩ := hab' ε c hc.1
        simp only [R', mem_inter, mem_sdiff, mem_insert, mem_singleton, not_or]
        exact ⟨⟨mem_rel_of_mem_rel_onSide φ ε hca hcb hc.2, hca, hcb⟩, hc.1⟩
      have h4 := card_le_card h2
      have h5 := card_le_card h3
      have h6 := card_sdiff_add_card_inter R' (onlyOn g a b (-ε))
      omega
    have e1 := hbound 1
    have e2 := hbound (-1)
    rw [neg_neg] at e2
    omega
  · -- one of `a`, `b` is irrelevant: the two sides have the same relevant variables
    have hsame : ∀ ε : ℤˣ, ∀ c, c ≠ a → c ≠ b → c ∈ rel (onSide a b ε φ) →
        c ∈ rel (onSide a b (-ε) φ) := by
      intro ε c hca hcb hc
      by_cases ha : a ∈ rel φ
      · have hb : b ∉ rel φ := fun hb => hboth ⟨ha, hb⟩
        have heq : ∀ x, onSide a b ε φ x = onSide a b (-ε) φ (flip b x) := by
          intro x
          simp only [onSide]
          refine dependsOn_rel φ _ _ fun j hj => ?_
          have hjb : j ≠ b := fun h => hb (h ▸ hj)
          by_cases hja : j = a
          · rw [hja, Function.update_self, Function.update_self, flip_at_self, mul_neg, neg_mul,
              neg_neg]
          · rw [Function.update_of_ne hja, Function.update_of_ne hja, flip_at_ne hjb]
        obtain ⟨x, hx⟩ := mem_rel.mp hc
        rw [heq, heq, flip_comm] at hx
        exact mem_rel_of_flip hx
      · have heq : ∀ ε' : ℤˣ, onSide a b ε' φ = φ := by
          intro ε'
          funext x
          simp only [onSide]
          refine dependsOn_rel φ _ _ fun j hj => ?_
          have hja : j ≠ a := fun h => ha (h ▸ hj)
          rw [Function.update_of_ne hja]
        rw [heq] at hc ⊢
        exact hc
    have hdisj : ∀ ε : ℤˣ, Disjoint (onlyOn g a b ε) (rel (onSide a b ε φ)) := by
      intro ε
      rw [disjoint_left]
      intro c hc hc'
      obtain ⟨hca, hcb⟩ := hab' ε c hc
      exact hK1 ε c hc (hsame ε c hca hcb hc')
    have e1 := card_rel_dbl_le_of_disjoint φ hab 1 (notMem_onlyOn_left g a b 1)
      (notMem_onlyOn_right g a b 1) (hdisj 1)
    have e2 := card_rel_dbl_le_of_disjoint φ hab (-1) (notMem_onlyOn_left g a b (-1))
      (notMem_onlyOn_right g a b (-1)) (hdisj (-1))
    omega

/-! ### A flat read on the old coordinates of a doubled cube -/

/-- The points of the doubled cube whose old coordinates lie in `B`. -/
noncomputable def liftB (V : Finset ι) (B : Finset (ι → ℤˣ)) : Finset (ι ⊕ V → ℤˣ) :=
  univ.filter fun w => (fun j => w (Sum.inl j)) ∈ B

lemma mem_liftB {V : Finset ι} {B : Finset (ι → ℤˣ)} {w : ι ⊕ V → ℤˣ} :
    w ∈ liftB V B ↔ (fun j => w (Sum.inl j)) ∈ B := by
  simp [liftB]

lemma elim_mem_liftB {V : Finset ι} {B : Finset (ι → ℤˣ)} {x : ι → ℤˣ} (hx : x ∈ B) :
    (Sum.elim x (fun _ => 1) : ι ⊕ V → ℤˣ) ∈ liftB V B :=
  mem_liftB.mpr hx

lemma linked_liftB_inl_iff {V : Finset ι} {B : Finset (ι → ℤˣ)} {p q : ι} :
    Linked (liftB V B) (Sum.inl p) (Sum.inl q) ↔ Linked B p q := by
  constructor
  · intro h x hx x' hx'
    exact h _ (elim_mem_liftB (V := V) hx) _ (elim_mem_liftB (V := V) hx')
  · intro h w hw w' hw'
    exact h _ (mem_liftB.mp hw) _ (mem_liftB.mp hw')

lemma not_linked_liftB_inr {V : Finset ι} {B : Finset (ι → ℤˣ)} (hB : B.Nonempty) (v : V)
    {q : ι ⊕ V} (hq : q ≠ Sum.inr v) : ¬ Linked (liftB V B) (Sum.inr v) q := by
  intro h
  obtain ⟨x, hx⟩ := hB
  set w : ι ⊕ V → ℤˣ := Sum.elim x (fun _ => 1)
  have hw : w ∈ liftB V B := elim_mem_liftB hx
  have hw' : flip (Sum.inr v) w ∈ liftB V B := by
    rw [mem_liftB, flip_inr_comp]
    exact mem_liftB.mp hw
  have := h w hw _ hw'
  rw [flip_at_self, flip_at_ne hq, neg_mul] at this
  exact units_ne_neg_self _ this

lemma isFlat_liftB (V : Finset ι) {B : Finset (ι → ℤˣ)} (hB : IsFlat B) : IsFlat (liftB V B) := by
  obtain ⟨x₀, hx₀⟩ := hB.1
  refine ⟨⟨_, elim_mem_liftB hx₀⟩, Subset.antisymm (fun z hz => ?_) (subset_hull _)⟩
  rw [mem_liftB, ← hB.2, mem_hull]
  intro p q hpq x hx
  exact mem_hull.mp hz _ _ (linked_liftB_inl_iff.mpr hpq) _ (elim_mem_liftB hx)

lemma inl_notMem_eqIdx_liftB {V : Finset ι} {B : Finset (ι → ℤˣ)} (hB : B.Nonempty) {j : ι}
    (hj : j ∉ eqIdx B) : (Sum.inl j : ι ⊕ V) ∉ eqIdx (liftB V B) := by
  intro h
  obtain ⟨q, hq, hl⟩ := mem_eqIdx.mp h
  rcases q with q | v
  · exact hj (mem_eqIdx.mpr ⟨q, fun h => hq (by rw [h]), linked_liftB_inl_iff.mp hl⟩)
  · exact not_linked_liftB_inr hB v Sum.inl_ne_inr hl.symm

lemma constOn_liftB {V : Finset ι} {B : Finset (ι → ℤˣ)} {T : Finset ι} (hT : ConstOn T B) :
    ConstOn (T.map Function.Embedding.inl) (liftB V B) := by
  intro w hw w' hw'
  rw [← chi_comp_embedding, ← chi_comp_embedding]
  exact hT _ (mem_liftB.mp hw) _ (mem_liftB.mp hw')

lemma deriv_dbl_vanish (g : (ι → ℤˣ) → ℤˣ) {a b y : ι} (ε : ℤˣ) {V : Finset ι} (haV : a ∉ V)
    (hbV : b ∉ V) (hyV : y ∈ V) {B : Finset (ι → ℤˣ)}
    (hvan : ∀ x, x ∉ B → deriv y (toReal g) x = 0) :
    ∀ w, w ∉ liftB V B → deriv (Sum.inl y) (toReal (dbl a b ε V g)) w = 0 := by
  intro w hw
  rw [toReal_dbl, deriv_dbl_inl_mem _ ε haV hbV hyV]
  split_ifs
  · exact hvan _ (fun h => hw (mem_liftB.mpr h))
  · rfl

lemma sgn_ne_zero (u : ℤˣ) : sgn u ≠ 0 := by
  rcases sgn_eq_one_or u with h | h <;> rw [h] <;> norm_num

/-! ### Coefficients of sections -/

lemma rel_deriv_eq_nbr (g : (ι → ℤˣ) → ℤˣ) (i : ι) : rel (deriv i (toReal g)) = nbr g i := by
  apply Subset.antisymm
  · exact rel_subset_of_dependsOn fun x y hxy => deriv_eq_of_eqOn_nbr g i hxy
  · intro j hj
    exact mem_rel_iff_occurs.mpr (exists_mask_deriv_of_mem_nbr hj)

/-- The coefficient of `χ_V` in the section of `g` with the coordinates in `H` fixed to `a`. -/
noncomputable def secCoef (g : (ι → ℤˣ) → ℤˣ) (H V : Finset ι) (a : ι → ℤˣ) : ℝ :=
  fourier (toReal (sect g H a)) V

lemma secCoef_eq (g : (ι → ℤˣ) → ℤˣ) (H V : Finset ι) (a : ι → ℤˣ) :
    secCoef g H V a =
      ∑ S ∈ univ.filter (fun S => S \ H = V), fourier (toReal g) S * chi (S ∩ H) a := by
  rw [secCoef, toReal_sect, fourier_comp_glue]

lemma fourier_secCoef (g : (ι → ℤˣ) → ℤˣ) (H S₀ : Finset ι) :
    fourier (secCoef g H (S₀ \ H)) (S₀ ∩ H) = fourier (toReal g) S₀ := by
  rw [fourier_eq_sum_of_eq _ (fourier (toReal g)) (fun S => S ∩ H) (secCoef_eq g H (S₀ \ H)),
    sum_eq_single S₀]
  · intro S hS hne
    simp only [mem_filter, mem_univ, true_and] at hS
    exfalso
    apply hne
    rw [← sdiff_union_inter S H, ← sdiff_union_inter S₀ H, hS.1, hS.2]
  · intro h
    exfalso
    apply h
    simp

lemma degLE_secCoef (g : (ι → ℤˣ) → ℤˣ) {d : ℕ} (hg : DegLE (toReal g) d) (H V : Finset ι) :
    DegLE (secCoef g H V) (d - V.card) := by
  refine DegLE.congr ?_ (fun a => (secCoef_eq g H V a).symm)
  refine DegLE.sum fun S hS => ?_
  by_cases hS0 : fourier (toReal g) S = 0
  · exact (degLE_zero_fun _).congr fun x => by rw [hS0, zero_mul]
  · have hSd : S.card ≤ d := by
      by_contra h
      exact hS0 (hg S (not_le.mp h))
    have hSV : S \ H = V := (mem_filter.mp hS).2
    have hcard := card_sdiff_add_card_inter S H
    rw [hSV] at hcard
    exact ((degLE_chi (S ∩ H)).mono (by omega)).const_mul _

lemma chi_neg (S : Finset ι) (a : ι → ℤˣ) : chi S (fun l => -a l) = (-1) ^ S.card * chi S a := by
  simp only [chi, sgn_neg]
  exact prod_neg _

lemma secCoef_neg (g : (ι → ℤˣ) → ℤˣ) {d : ℕ} (hg : DegLE (toReal g) d)
    (hpar : ∀ S, fourier (toReal g) S ≠ 0 → S.card % 2 = d % 2) (H V : Finset ι)
    (a : ι → ℤˣ) : secCoef g H V (fun l => -a l) = (-1) ^ (d - V.card) * secCoef g H V a := by
  rw [secCoef_eq, secCoef_eq, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  by_cases hS0 : fourier (toReal g) S = 0
  · rw [hS0, zero_mul, zero_mul, mul_zero]
  · have hSd : S.card ≤ d := by
      by_contra h
      exact hS0 (hg S (not_le.mp h))
    have hSV : S \ H = V := (mem_filter.mp hS).2
    have hcard := card_sdiff_add_card_inter S H
    rw [hSV] at hcard
    have hp := hpar S hS0
    rw [chi_neg, neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := d - V.card)]
    have : (S ∩ H).card % 2 = (d - V.card) % 2 := by omega
    rw [this]
    ring

lemma secCoef_congr (g : (ι → ℤˣ) → ℤˣ) (H V : Finset ι) {a a' : ι → ℤˣ}
    (h : ∀ l ∈ H, a l = a' l) : secCoef g H V a = secCoef g H V a' := by
  have : sect g H a = sect g H a' := by
    funext x
    simp only [sect]
    congr 1
    funext l
    by_cases hl : l ∈ H
    · simp [glue, hl, h l hl]
    · simp [glue, hl]
  rw [secCoef, secCoef, this]

lemma glue_update_of_mem {H : Finset ι} {p : ι} (hp : p ∈ H) (a x : ι → ℤˣ) (v : ℤˣ) :
    glue H (Function.update a p v) x = Function.update (glue H a x) p v := by
  funext l
  by_cases hl : l = p
  · subst hl
    simp [glue, hp]
  · simp [glue, Function.update_of_ne hl]

/-- Fixing `x_p = s x_q` maps the cube two-to-one onto the side `x_p x_q = s`. -/
lemma sum_update_side (G : (ι → ℤˣ) → ℝ) {p q : ι} (hpq : p ≠ q) (s : ℤˣ) :
    ∑ a, G (Function.update a p (s * a q)) =
      2 * ∑ a ∈ univ.filter (fun a : ι → ℤˣ => a p * a q = s), G a := by
  rw [← sum_filter_add_sum_filter_not univ (fun a : ι → ℤˣ => a p * a q = s)]
  have h1 : ∑ a ∈ univ.filter (fun a : ι → ℤˣ => a p * a q = s),
      G (Function.update a p (s * a q)) =
        ∑ a ∈ univ.filter (fun a : ι → ℤˣ => a p * a q = s), G a := by
    refine sum_congr rfl fun a ha => ?_
    have := (mem_filter.mp ha).2
    rw [← units_mul_eq_iff_eq_mul.mp this, Function.update_eq_self]
  have h2 : ∑ a ∈ univ.filter (fun a : ι → ℤˣ => ¬ a p * a q = s),
      G (Function.update a p (s * a q)) =
        ∑ a ∈ univ.filter (fun a : ι → ℤˣ => a p * a q = s), G a := by
    refine sum_nbij' (flip p) (flip p) ?_ ?_ (fun a _ => flip_flip p a) (fun a _ => flip_flip p a)
      ?_
    · intro a ha
      have := (mem_filter.mp ha).2
      simp only [mem_filter, mem_univ, true_and]
      rw [flip_at_self, flip_at_ne (Ne.symm hpq), neg_mul, Int.units_ne_iff_eq_neg.mp this,
        neg_neg]
    · intro a ha
      have := (mem_filter.mp ha).2
      simp only [mem_filter, mem_univ, true_and]
      rw [flip_at_self, flip_at_ne (Ne.symm hpq), neg_mul, this]
      exact (units_ne_neg_self s).symm
    · intro a ha
      have := (mem_filter.mp ha).2
      rw [flip, units_mul_ne_iff_eq_neg_mul.mp this, neg_mul, neg_neg]
  rw [h1, h2]
  ring

/-! ### The flat of a doubled function -/

/-- The point of the old cube at which the doubled function is evaluated. -/
def dpt (a b : ι) (ε : ℤˣ) (V : Finset ι) (w : ι ⊕ V → ℤˣ) : ι → ℤˣ :=
  if w (Sum.inl a) * w (Sum.inl b) = ε then fun j => w (Sum.inl j) else otherPt a V w

lemma dbl_eq_dpt {α : Type*} (a b : ι) (ε : ℤˣ) (V : Finset ι) (φ : (ι → ℤˣ) → α)
    (w : ι ⊕ V → ℤˣ) : dbl a b ε V φ w = φ (dpt a b ε V w) := by
  by_cases h : w (Sum.inl a) * w (Sum.inl b) = ε
  · rw [dbl_of_mul_eq φ h, dpt, ite_eq_left h]
  · rw [dbl_of_mul_ne φ h, dpt, ite_eq_right h]

/-- Outside `V` the old point is read off from the new one, with `x_a = ε x_b`. -/
lemma dpt_apply_of_notMem {a b : ι} {ε : ℤˣ} {V : Finset ι} {p : ι} (hpV : p ∉ V)
    (w : ι ⊕ V → ℤˣ) :
    dpt a b ε V w p = (if p = a then ε else 1) * w (Sum.inl (if p = a then b else p)) := by
  by_cases h : w (Sum.inl a) * w (Sum.inl b) = ε
  · rw [dpt, ite_eq_left h]
    by_cases hpa : p = a
    · subst hpa
      rw [ite_eq_left rfl, ite_eq_left rfl]
      exact units_mul_eq_iff_eq_mul.mp h
    · rw [ite_eq_right hpa, ite_eq_right hpa, one_mul]
  · rw [dpt, ite_eq_right h]
    by_cases hpa : p = a
    · subst hpa
      rw [ite_eq_left rfl, ite_eq_left rfl, otherPt_self hpV,
        units_mul_eq_iff_eq_mul.mp (Int.units_ne_iff_eq_neg.mp h), neg_mul, neg_neg]
    · rw [ite_eq_right hpa, ite_eq_right hpa, one_mul, otherPt_of_notMem w hpV hpa]

lemma mem_supp_dbl_iff {φ : (ι → ℤˣ) → ℝ} {a b : ι} {ε : ℤˣ} {V : Finset ι}
    {w : ι ⊕ V → ℤˣ} : w ∈ supp (dbl a b ε V φ) ↔ dpt a b ε V w ∈ supp φ := by
  rw [mem_supp, mem_supp, dbl_eq_dpt]

/-- The indicator of a set of points. -/
noncomputable def indS (A : Finset (ι → ℤˣ)) : (ι → ℤˣ) → ℝ := fun x => if x ∈ A then 1 else 0

lemma supp_indS (A : Finset (ι → ℤˣ)) : supp (indS A) = A := by
  ext x
  simp [supp, indS]

/-- The hull of the doubled support lies in the doubled hull, when `V` avoids the equations. -/
lemma hull_supp_dbl_subset {φ : (ι → ℤˣ) → ℝ} {a b : ι} {ε : ℤˣ} {V : Finset ι}
    (hV : ∀ p ∈ eqIdx (supp φ), p ∉ V) (hne : (supp (dbl a b ε V φ)).Nonempty) :
    hull (supp (dbl a b ε V φ)) ⊆ supp (dbl a b ε V (indS (hull (supp φ)))) := by
  obtain ⟨w₁, hw₁⟩ := hne
  have hw₁X : dpt a b ε V w₁ ∈ supp φ := mem_supp_dbl_iff.mp hw₁
  intro w hw
  rw [mem_supp_dbl_iff, supp_indS]
  refine mem_hull.mpr fun p q hpq x hx => ?_
  by_cases hpq' : p = q
  · subst hpq'
    rw [Int.units_mul_self, Int.units_mul_self]
  have hpV : p ∉ V := hV p (mem_eqIdx.mpr ⟨q, Ne.symm hpq', hpq⟩)
  have hqV : q ∉ V := hV q (mem_eqIdx.mpr ⟨p, hpq', hpq.symm⟩)
  have hd : ∀ w' : ι ⊕ V → ℤˣ, dpt a b ε V w' p * dpt a b ε V w' q =
      ((if p = a then ε else 1) * (if q = a then ε else 1)) *
        (w' (Sum.inl (if p = a then b else p)) * w' (Sum.inl (if q = a then b else q))) :=
    fun w' => by
      rw [dpt_apply_of_notMem hpV, dpt_apply_of_notMem hqV]
      ac_rfl
  have hlink : Linked (supp (dbl a b ε V φ)) (Sum.inl (if p = a then b else p))
      (Sum.inl (if q = a then b else q)) := by
    intro u hu u' hu'
    have := hpq _ (mem_supp_dbl_iff.mp hu) _ (mem_supp_dbl_iff.mp hu')
    rw [hd, hd] at this
    exact mul_left_cancel this
  rw [hd w, mem_hull.mp hw _ _ hlink w₁ hw₁, ← hd w₁]
  exact hpq _ hw₁X x hx

/-- Flipping the block of `a` exchanges the two sides of `x_a x_b` in a hull. -/
lemma card_hull_side {X : Finset (ι → ℤˣ)} {a b : ι} (hnl : ¬ Linked X a b) (ε : ℤˣ) :
    ((hull X).filter fun x => x a * x b = ε).card =
      ((hull X).filter fun x => x a * x b = -ε).card := by
  have hXne : X.Nonempty := by
    by_contra h
    apply hnl
    intro x hx
    exact absurd ⟨x, hx⟩ h
  have hab : a ≠ b := fun h => hnl (h ▸ linked_refl X a)
  have hbP : b ∉ blockOf X a := fun h => hnl (mem_blockOf.mp h)
  have haP : a ∈ blockOf X a := mem_blockOf_self X a
  have hside : ∀ x : ι → ℤˣ, flipSet (blockOf X a) x a * flipSet (blockOf X a) x b =
      -(x a * x b) := fun x => by
    simp [flipSet, haP, hbP]
  have hinv : ∀ x : ι → ℤˣ, flipSet (blockOf X a) (flipSet (blockOf X a) x) = x := fun x => by
    funext l
    by_cases hl : l ∈ blockOf X a <;> simp [flipSet, hl]
  have hmem : ∀ x ∈ hull X, flipSet (blockOf X a) x ∈ hull X := fun x hx =>
    flipSet_mem_hull (blockOf_mem_blocks X a) hx
  refine card_nbij' (flipSet (blockOf X a)) (flipSet (blockOf X a)) ?_ ?_
    (fun x _ => hinv x) (fun x _ => hinv x)
  · intro x hx
    obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hmem x hx1, by rw [hside, hx2]⟩
  · intro x hx
    obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hmem x hx1, by rw [hside, hx2, neg_neg]⟩

lemma card_hull_side_mul_two {X : Finset (ι → ℤˣ)} {a b : ι} (hnl : ¬ Linked X a b) (ε : ℤˣ) :
    2 * ((hull X).filter fun x => x a * x b = ε).card = (hull X).card := by
  have h := card_filter_add_card_filter_not (s := hull X) (fun x : ι → ℤˣ => x a * x b = ε)
  have hf : ((hull X).filter fun x => ¬ x a * x b = ε) =
      (hull X).filter fun x => x a * x b = -ε :=
    filter_congr fun x _ => Int.units_ne_iff_eq_neg
  rw [hf, ← card_hull_side hnl ε] at h
  omega

/-- A character constant on one side of a flat is constant on the flat, possibly after
multiplying by `x_a x_b`. -/
lemma constOn_or_of_side {A : Finset (ι → ℤˣ)} (hA : IsFlat A) {a b : ι} (hab : a ≠ b)
    (hnl : ¬ Linked A a b) (ε : ℤˣ) {T : Finset ι} (haT : a ∉ T) (hbT : b ∉ T)
    (hT : ConstOn T (A.filter fun x => x a * x b = ε)) :
    ConstOn T A ∨ ConstOn (insert a (insert b T)) A := by
  have htrip : ∀ x ∈ A, ∀ x' ∈ A, ∀ z ∈ A, (fun l => x l * x' l * z l) ∈ A := by
    intro x hx x' hx' z hz
    have h : (fun l => x l * x' l * z l) ∈ hull A := by
      refine mem_hull.mpr fun p q hpq w hw => ?_
      have h1 := hpq x hx w hw
      have h2 := hpq x' hx' w hw
      have h3 := hpq z hz w hw
      calc x p * x' p * z p * (x q * x' q * z q) = (x p * x q) * (x' p * x' q) * (z p * z q) := by
            ac_rfl
        _ = (w p * w q) * (w p * w q) * (w p * w q) := by rw [h1, h2, h3]
        _ = w p * w q := by rw [Int.units_mul_self, one_mul]
    rwa [hA.2] at h
  have hchi3 : ∀ x x' z : ι → ℤˣ, chi T (fun l => x l * x' l * z l) =
      chi T x * chi T x' * chi T z := fun x x' z => by
    simp only [chi, sgn_mul, prod_mul_distrib]
  obtain ⟨x₀, hx₀, hx₀ε⟩ := exists_side_of_not_linked hnl ε
  obtain ⟨u₀, hu₀, hu₀ε⟩ := exists_side_of_not_linked hnl (-ε)
  have hx₀' : x₀ ∈ A.filter fun x => x a * x b = ε := mem_filter.mpr ⟨hx₀, hx₀ε⟩
  -- on the other side `χ_T` is constant as well
  have hother : ∀ u ∈ A, u a * u b = -ε → chi T u = chi T u₀ := by
    intro u hu huε
    have hz : (fun l => u l * u₀ l * x₀ l) ∈ A.filter fun x => x a * x b = ε := by
      refine mem_filter.mpr ⟨htrip u hu u₀ hu₀ x₀ hx₀, ?_⟩
      calc u a * u₀ a * x₀ a * (u b * u₀ b * x₀ b) = (u a * u b) * (u₀ a * u₀ b) * (x₀ a * x₀ b) := by
            ac_rfl
        _ = ε := by rw [huε, hu₀ε, hx₀ε, neg_mul_neg, Int.units_mul_self, one_mul]
    have h := hT _ hz _ hx₀'
    rw [hchi3] at h
    have hx0 : chi T x₀ ≠ 0 := chi_ne_zero T x₀
    have h' : chi T u * chi T u₀ = 1 := by
      have : chi T u * chi T u₀ * chi T x₀ = 1 * chi T x₀ := by rw [h, one_mul]
      exact mul_right_cancel₀ hx0 this
    calc chi T u = chi T u * (chi T u₀ * chi T u₀) := by rw [chi_mul_self, mul_one]
      _ = (chi T u * chi T u₀) * chi T u₀ := by ring
      _ = chi T u₀ := by rw [h', one_mul]
  have hside : ∀ x ∈ A, x a * x b = ε ∨ x a * x b = -ε := fun x _ => by
    by_cases h : x a * x b = ε
    · exact Or.inl h
    · exact Or.inr (Int.units_ne_iff_eq_neg.mp h)
  have hchiS : ∀ x : ι → ℤˣ, chi (insert a (insert b T)) x = sgn (x a * x b) * chi T x := by
    intro x
    rw [chi, prod_insert (by simp [hab, haT]), prod_insert hbT, ← mul_assoc, ← sgn_mul]
    rfl
  by_cases hcase : chi T u₀ = chi T x₀
  · left
    have hall : ∀ x ∈ A, chi T x = chi T x₀ := by
      intro x hx
      rcases hside x hx with h | h
      · exact hT _ (mem_filter.mpr ⟨hx, h⟩) _ hx₀'
      · rw [hother x hx h, hcase]
    intro x hx x' hx'
    rw [hall x hx, hall x' hx']
  · right
    have hneg : chi T u₀ = -chi T x₀ := by
      have hsq : chi T u₀ * chi T u₀ = chi T x₀ * chi T x₀ := by
        rw [chi_mul_self, chi_mul_self]
      have h0 : (chi T u₀ - chi T x₀) * (chi T u₀ + chi T x₀) = 0 := by
        linear_combination hsq
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd (sub_eq_zero.mp h) hcase
      · linarith
    have hall : ∀ x ∈ A, chi (insert a (insert b T)) x = sgn ε * chi T x₀ := by
      intro x hx
      rw [hchiS]
      rcases hside x hx with h | h
      · rw [h, hT _ (mem_filter.mpr ⟨hx, h⟩) _ hx₀']
      · rw [h, hother x hx h, hneg, sgn_neg]
        ring
    intro x hx x' hx'
    rw [hall x hx, hall x' hx']

/-- If `χ_T` is constant on the support of `φ`, multiplying by `χ_T` rescales the coefficients of
its indicator. -/
lemma fourier_ind_symmDiff (φ : (ι → ℤˣ) → ℝ) (T U : Finset ι) (τ : ℝ)
    (hτ : ∀ x, φ x ≠ 0 → chi T x = τ) :
    fourier (ind φ) (symmDiff T U) = τ * fourier (ind φ) U := by
  have hsum : ∑ x, ind φ x * chi (symmDiff T U) x = τ * ∑ x, ind φ x * chi U x := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← chi_mul]
    by_cases hx : φ x = 0
    · simp [ind, hx]
    · rw [hτ x hx]
      ring
  rw [fourier, fourier, hsum]
  ring

/-! ### The indices of the equations -/

/-- The equations of a set use at most twice as many indices as there are independent
equations. -/
lemma card_eqIdx_le (S : Finset (ι → ℤˣ)) : (eqIdx S).card ≤ 2 * eqCount S := by
  classical
  set N := (blocks S).filter fun B => 2 ≤ B.card with hN
  have hsub : eqIdx S ⊆ N.biUnion id := by
    intro a ha
    obtain ⟨b, hba, hab⟩ := mem_eqIdx.mp ha
    have hB : (univ.filter fun c => Linked S a c) ∈ blocks S := mem_blocks.mpr ⟨a, rfl⟩
    refine mem_biUnion.mpr ⟨univ.filter fun c => Linked S a c, mem_filter.mpr ⟨hB, ?_⟩,
      mem_filter.mpr ⟨mem_univ _, linked_refl S a⟩⟩
    have h2 : ({a, b} : Finset ι) ⊆ univ.filter fun c => Linked S a c := by
      intro c hc
      rcases mem_insert.mp hc with hc | hc
      · rw [hc]
        exact mem_filter.mpr ⟨mem_univ _, linked_refl S _⟩
      · rw [mem_singleton.mp hc]
        exact mem_filter.mpr ⟨mem_univ _, hab⟩
    have := card_le_card h2
    rwa [card_pair hba.symm] at this
  calc (eqIdx S).card ≤ (N.biUnion id).card := card_le_card hsub
    _ ≤ ∑ B ∈ N, (id B).card := card_biUnion_le
    _ ≤ ∑ B ∈ N, 2 * (B.card - 1) := sum_le_sum fun B hB => by
        have := (mem_filter.mp hB).2
        simp only [id]
        omega
    _ ≤ ∑ B ∈ blocks S, 2 * (B.card - 1) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
    _ = 2 * eqCount S := by rw [← mul_sum, eqCount_eq_sum]

/-- The indices of the equations on a nonempty support are relevant. -/
lemma eqIdx_subset_rel {φ : (ι → ℤˣ) → ℝ} (hne : (supp φ).Nonempty) :
    eqIdx (supp φ) ⊆ rel φ := by
  intro a ha
  obtain ⟨b, hba, hab⟩ := mem_eqIdx.mp ha
  obtain ⟨x, hx⟩ := hne
  refine mem_rel.mpr ⟨x, fun h => ?_⟩
  have hx' : flip a x ∈ supp φ := mem_supp.mpr (by rw [h]; exact mem_supp.mp hx)
  have := hab _ hx' x hx
  rw [flip, Function.update_self, Function.update_of_ne hba, neg_mul] at this
  exact neg_units_ne_self _ this

lemma lift_flip_of_notMem {A : Finset (ι → ℤˣ)} {y : ι} (hy : y ∉ eqIdx A) (x : ι → ℤˣ) :
    lift A (flip y x) = flip y (lift A x) := by
  have hry : rep A y = y := rep_eq_self_of_notMem_eqIdx hy
  funext a
  by_cases hay : a = y
  · subst hay
    simp only [lift, flip, hry, Function.update_self, mul_neg]
  · have hra : rep A a ≠ y := by
      intro h
      apply hay
      by_contra hne
      exact hy (mem_eqIdx.mpr ⟨a, hne, by rw [← h]; exact (linked_rep A a).symm⟩)
    simp only [lift, flip, Function.update_of_ne hra, Function.update_of_ne hay]

/-- A relevant index outside the equations of `A` is relevant for the parameter function. -/
lemma rel_sdiff_eqIdx_subset_rel_param {A : Finset (ι → ℤˣ)} (hA : IsFlat A)
    {φ : (ι → ℤˣ) → ℝ} (hφ : ∀ x, x ∉ A → φ x = 0) : rel φ \ eqIdx A ⊆ rel (param A φ) := by
  intro y hy
  obtain ⟨hyr, hyE⟩ := mem_sdiff.mp hy
  obtain ⟨z, hz⟩ := mem_rel.mp hyr
  have hzA : z ∈ A := by
    by_contra hzA
    have hfz : flip y z ∉ A := by
      intro h
      have h' : flip y z ∈ hull A := by
        rw [hA.2]
        exact h
      rw [flip_mem_hull_iff hA.1 hyE, hA.2] at h'
      exact hzA h'
    exact hz (by rw [hφ z hzA, hφ _ hfz])
  refine mem_rel.mpr ⟨z, fun h => hz ?_⟩
  have hu := uFlat_sq hA z
  rw [ite_eq_left hzA] at hu
  simp only [param, lift_flip_of_notMem hyE, lift_of_mem hzA] at h
  have hu' : uFlat A (flip y z) = uFlat A z := dependsOn_uFlat A _ _ fun a ha => by
    rw [flip, Function.update_of_ne (fun (h : a = y) => hyE (h ▸ ha))]
  rw [hu'] at h
  calc φ (flip y z) = φ (flip y z) * uFlat A z * uFlat A z := by
        rw [mul_assoc, ← sq, hu, mul_one]
    _ = φ z * uFlat A z * uFlat A z := by rw [h]
    _ = φ z := by rw [mul_assoc, ← sq, hu, mul_one]

end Generic

section Rename

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

lemma linked_supp_comp_equiv (e : α ≃ β) (φ : (α → ℤˣ) → ℝ) (a b : β) :
    Linked (supp fun w : β → ℤˣ => φ (fun j => w (e j))) a b ↔
      Linked (supp φ) (e.symm a) (e.symm b) := by
  constructor
  · intro h x hx y hy
    have key : ∀ z : α → ℤˣ, z ∈ supp φ →
        (fun l => z (e.symm l)) ∈ supp fun w : β → ℤˣ => φ (fun j => w (e j)) := by
      intro z hz
      rw [mem_supp]
      simpa using mem_supp.mp hz
    exact h _ (key x hx) _ (key y hy)
  · intro h w hw w' hw'
    have h1 := mem_supp.mp hw
    have h2 := mem_supp.mp hw'
    have h1' : (fun j => w (e j)) ∈ supp φ := mem_supp.mpr h1
    have h2' : (fun j => w' (e j)) ∈ supp φ := mem_supp.mpr h2
    have := h _ h1' _ h2'
    simpa using this

/-- Renaming the variables does not change the number of indices of the equations. -/
lemma card_eqIdx_supp_comp_equiv (e : α ≃ β) (φ : (α → ℤˣ) → ℝ) :
    (eqIdx (supp fun w : β → ℤˣ => φ (fun j => w (e j)))).card = (eqIdx (supp φ)).card := by
  refine card_bij' (fun a _ => e.symm a) (fun a _ => e a) (fun a ha => ?_) (fun a ha => ?_)
    (fun a _ => by simp) (fun a _ => by simp)
  · obtain ⟨b, hba, hab⟩ := mem_eqIdx.mp ha
    exact mem_eqIdx.mpr ⟨e.symm b, fun h => hba (e.symm.injective h),
      (linked_supp_comp_equiv e φ a b).mp hab⟩
  · obtain ⟨b, hba, hab⟩ := mem_eqIdx.mp ha
    refine mem_eqIdx.mpr ⟨e b, fun h => hba (e.injective h), ?_⟩
    rw [linked_supp_comp_equiv]
    simpa using hab

end Rename

/-! ### Optimal pairs -/

section Opt

variable {k : ℕ}

/-- `(g, j)` is optimal for the order of (9): a maximizer with a relevant index `j` of least
influence and least `R(D_j g)`. -/
def IsOpt (cfg : Config k) {κ : Type} [Fintype κ] [DecidableEq κ] (g : (κ → ℤˣ) → ℤˣ)
    (j : κ) : Prop :=
  DegLE (toReal g) (k + 1) ∧ (relSet g).card = R (k + 1) ∧ j ∈ relSet g ∧
    infl g j ≤ infl cfg.f cfg.i ∧
    (rel (deriv j (toReal g))).card ≤ (rel (deriv cfg.i (toReal cfg.f))).card

variable {cfg : Config k} {κ : Type} [Fintype κ] [DecidableEq κ] {g : (κ → ℤˣ) → ℤˣ} {j : κ}

lemma IsOpt.infl_eq (h : IsOpt cfg g j) : infl g j = infl cfg.f cfg.i :=
  le_antisymm h.2.2.2.1 (cfg.min_infl g j h.1 h.2.1 h.2.2.1)

lemma IsOpt.card_rel_eq (h : IsOpt cfg g j) :
    (rel (deriv j (toReal g))).card = (rel (deriv cfg.i (toReal cfg.f))).card :=
  le_antisymm h.2.2.2.2 (cfg.min_relDeriv g j h.1 h.2.1 h.2.2.1 h.2.2.2.1)

lemma IsOpt.eqCount_le (h : IsOpt cfg g j) :
    eqCount (supp (deriv j (toReal g))) ≤ cfg.cval :=
  cfg.max_c g j h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

lemma isOpt_self (cfg : Config k) : IsOpt cfg cfg.f cfg.i :=
  ⟨cfg.deg, cfg.card_rel, cfg.irel, le_rfl, le_rfl⟩

lemma notMem_onlyOn_of_not_linked {a b : κ} (hab : a ≠ b) (hja : j ≠ a) (hjb : j ≠ b)
    (hnl : ¬ Linked (supp (deriv j (toReal g))) a b) (ε : ℤˣ) : j ∉ onlyOn g a b ε := by
  obtain ⟨x, hx, hxε⟩ := exists_side_of_not_linked hnl (-ε)
  have := mem_relSet_onSide_of_deriv g hab hja hjb (mem_supp.mp hx) hxε
  simp only [onlyOn, mem_sdiff]
  exact fun h => h.1.2 this

/-- **The doubling step.** If `a, b` are not linked on `{D_j g ≠ 0}` and some variable is relevant
on one side only, both doublings are optimal, and `𝔼 I χ_{ab} = 0`. -/
theorem dbl_setup (hg : IsOpt cfg g j) {a b : κ} (hab : a ≠ b) (hja : j ≠ a) (hjb : j ≠ b)
    (hnl : ¬ Linked (supp (deriv j (toReal g))) a b)
    (hne : (onlyOn g a b 1).Nonempty ∨ (onlyOn g a b (-1)).Nonempty) :
    fourier (ind (deriv j (toReal g))) {a, b} = 0 ∧
      ∀ ε : ℤˣ, IsOpt cfg (dbl a b ε (onlyOn g a b ε) g) (Sum.inl j) := by
  have hmax : IsMax (k + 1) g := ⟨hg.1, hg.2.1⟩
  have hcardV := card_onlyOn_eq g hmax hab
  have hne' : ∀ ε : ℤˣ, (onlyOn g a b ε).Nonempty := by
    have h1 : (onlyOn g a b 1).Nonempty := by
      rcases hne with h | h
      · exact h
      · rw [← card_pos, hcardV, card_pos]; exact h
    have h2 : (onlyOn g a b (-1)).Nonempty := by
      rw [← card_pos, ← hcardV, card_pos]; exact h1
    intro ε
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact h1
    · exact h2
  have hjV := notMem_onlyOn_of_not_linked hab hja hjb hnl
  have hjside : ∀ ε : ℤˣ, j ∈ relSet (onSide a b ε g) := fun ε => by
    obtain ⟨x, hx, hxε⟩ := exists_side_of_not_linked hnl ε
    exact mem_relSet_onSide_of_deriv g hab hja hjb (mem_supp.mp hx) hxε
  have hGmax : ∀ ε : ℤˣ, IsMax (k + 1) (dbl a b ε (onlyOn g a b ε) g) := fun ε =>
    isMax_dbl g hmax hab ε (hne' ε)
  have hGj : ∀ ε : ℤˣ, Sum.inl j ∈ relSet (dbl a b ε (onlyOn g a b ε) g) := fun ε =>
    (inl_mem_relSet_dbl_of_ne g hab ε (notMem_onlyOn_left g a b ε) (notMem_onlyOn_right g a b ε)
      hja hjb).mpr (hjside ε)
  set c : ℤˣ → ℕ := fun ε => ((supp (deriv j (toReal g))).filter fun x => x a * x b = ε).card
    with hc
  have hinfl : ∀ ε : ℤˣ, infl (dbl a b ε (onlyOn g a b ε) g) (Sum.inl j) =
      2 * (c ε : ℝ) / 2 ^ Fintype.card κ := fun ε =>
    infl_dbl g hab ε (notMem_onlyOn_left g a b ε) (notMem_onlyOn_right g a b ε) hja hjb (hjV ε)
  have hsum : c 1 + c (-1) = (supp (deriv j (toReal g))).card := card_side_add _ a b
  have hge : ∀ ε : ℤˣ, ((supp (deriv j (toReal g))).card : ℝ) ≤ 2 * c ε := by
    intro ε
    have h1 := cfg.min_infl _ _ (hGmax ε).1 (hGmax ε).2 (hGj ε)
    rw [hinfl, ← hg.infl_eq, infl] at h1
    exact (div_le_div_iff_of_pos_right two_pow_card_pos).mp h1
  have h1 := hge 1
  have h2 := hge (-1)
  have hsum' : (c 1 : ℝ) + c (-1) = (supp (deriv j (toReal g))).card := by exact_mod_cast hsum
  have heq : (c 1 : ℝ) = c (-1) := by linarith
  refine ⟨?_, fun ε => ?_⟩
  · rw [fourier_ind_pair _ hab]
    simp only [hc] at heq
    rw [heq, sub_self, mul_zero]
  have hinfl_eq : infl (dbl a b ε (onlyOn g a b ε) g) (Sum.inl j) = infl g j := by
    rw [hinfl, infl]
    congr 1
    rcases Int.units_eq_one_or ε with rfl | rfl <;> linarith
  have hderiv : ∀ ε' : ℤˣ, deriv (Sum.inl j) (toReal (dbl a b ε' (onlyOn g a b ε') g)) =
      dbl a b ε' (onlyOn g a b ε') (deriv j (toReal g)) := fun ε' => by
    rw [toReal_dbl, deriv_dbl_inl _ ε' _ hja hjb (hjV ε')]
  have hadd := card_rel_dbl_add_le g (deriv j (toReal g)) hab
    (fun ε' => rel_onSide_deriv_subset g hja hjb ε')
  have hlow : ∀ ε' : ℤˣ, (rel (deriv cfg.i (toReal cfg.f))).card ≤
      (rel (dbl a b ε' (onlyOn g a b ε') (deriv j (toReal g)))).card := by
    intro ε'
    have h := cfg.min_relDeriv _ _ (hGmax ε').1 (hGmax ε').2 (hGj ε')
      (by
        have : infl (dbl a b ε' (onlyOn g a b ε') g) (Sum.inl j) = infl g j := by
          rw [hinfl, infl]
          congr 1
          rcases Int.units_eq_one_or ε' with rfl | rfl <;> linarith
        rw [this]
        exact hg.2.2.2.1)
    rwa [hderiv] at h
  refine ⟨(hGmax ε).1, (hGmax ε).2, hGj ε, hinfl_eq.trans_le hg.2.2.2.1, ?_⟩
  rw [hderiv]
  have e1 := hlow 1
  have e2 := hlow (-1)
  have e3 := hg.card_rel_eq
  rcases Int.units_eq_one_or ε with rfl | rfl <;> omega

/-- **Lemma 6, first assertion, for `c = 0`.** If `D_y g` vanishes off a flat `B` not using `j, y`,
then every nonempty mask whose character is constant on `B` has `𝔼 I χ_S = 0`, where `I` is the
indicator of `{D_j g ≠ 0}`. -/
theorem fourier_ind_eq_zero_c0 (hc : cfg.cval = 0) (n : ℕ) :
    ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (g : (κ → ℤˣ) → ℤˣ) (j y : κ)
      (B : Finset (κ → ℤˣ)) (S : Finset κ), S.card = n → IsOpt cfg g j → y ∈ relSet g →
      y ∉ rel (deriv j (toReal g)) → IsFlat B → j ∉ eqIdx B → y ∉ eqIdx B →
      (∀ x, x ∉ B → deriv y (toReal g) x = 0) → S.Nonempty → ConstOn S B →
      fourier (ind (deriv j (toReal g))) S = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro κ _ _ g j y B S hSn hg hy hyj hB hjB hyB hvan hSne hconst
  obtain ⟨a, haS, b, hbS, hab, hlink⟩ := exists_linked_of_constOn hB hconst hSne
  have haE : a ∈ eqIdx B := mem_eqIdx.mpr ⟨b, Ne.symm hab, hlink⟩
  have hbE : b ∈ eqIdx B := mem_eqIdx.mpr ⟨a, hab, hlink.symm⟩
  have hja : j ≠ a := fun h => hjB (h ▸ haE)
  have hjb : j ≠ b := fun h => hjB (h ▸ hbE)
  have hya : y ≠ a := fun h => hyB (h ▸ haE)
  have hyb : y ≠ b := fun h => hyB (h ▸ hbE)
  obtain ⟨x₀, hx₀⟩ := hB.1
  set ε := x₀ a * x₀ b with hε
  have hBε : ∀ x ∈ B, x a * x b = ε := fun x hx => hlink x hx x₀ hx₀
  have hyV : y ∈ onlyOn g a b ε := mem_onlyOn_of_vanish g hab hya hyb hy hvan hBε
  have hc0 : eqCount (supp (deriv j (toReal g))) = 0 := Nat.le_zero.mp (hc ▸ hg.eqCount_le)
  have hnl := not_linked_of_eqCount_eq_zero hc0 hab
  have hneV : (onlyOn g a b 1).Nonempty ∨ (onlyOn g a b (-1)).Nonempty := by
    rcases Int.units_eq_one_or ε with h | h
    · exact Or.inl ⟨y, h ▸ hyV⟩
    · exact Or.inr ⟨y, h ▸ hyV⟩
  obtain ⟨hpair, hGopt⟩ := dbl_setup hg hab hja hjb hnl hneV
  set T := S \ {a, b} with hT
  have hTa : a ∉ T := by simp [hT]
  have hTb : b ∉ T := by simp [hT]
  have hS_eq : S = insert a (insert b T) := by
    ext c
    simp only [hT, mem_insert, mem_sdiff, mem_singleton, not_or]
    constructor
    · intro hc
      by_cases hca : c = a
      · exact Or.inl hca
      · by_cases hcb : c = b
        · exact Or.inr (Or.inl hcb)
        · exact Or.inr (Or.inr ⟨hc, hca, hcb⟩)
    · rintro (rfl | rfl | ⟨hc, -⟩)
      · exact haS
      · exact hbS
      · exact hc
  by_cases hTe : T = ∅
  · have : S = {a, b} := by rw [hS_eq, hTe]; simp
    rw [this]
    exact hpair
  have hTne : T.Nonempty := nonempty_iff_ne_empty.mpr hTe
  have hTcard : T.card < n := by
    have h1 : S.card = T.card + 2 := by
      rw [hS_eq, card_insert_of_notMem (by simp [hab, hTa]), card_insert_of_notMem hTb]
    omega
  have hTconst : ConstOn T B := by
    have hsd : symmDiff S {a, b} = T := by
      ext c
      simp only [mem_symmDiff, hT, mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2⟩
        · rcases h1 with rfl | rfl
          · exact absurd haS h2
          · exact absurd hbS h2
      · rintro ⟨h1, h2⟩
        exact Or.inl ⟨h1, h2⟩
    rw [← hsd]
    exact hconst.symmDiff ((constOn_pair_iff hab).mpr hlink)
  have h1 : fourier (ind (deriv j (toReal g))) T = 0 :=
    ih T.card hTcard g j y B T rfl hg hy hyj hB hjB hyB hvan hTne hTconst
  set V := onlyOn g a b ε with hV
  have haV : a ∉ V := notMem_onlyOn_left g a b ε
  have hbV : b ∉ V := notMem_onlyOn_right g a b ε
  have hjV : j ∉ V := notMem_onlyOn_of_not_linked hab hja hjb hnl ε
  have hG := hGopt ε
  have hyG : (Sum.inl y : κ ⊕ V) ∈ relSet (dbl a b ε V g) :=
    (inl_mem_relSet_dbl_of_ne g hab ε haV hbV hya hyb).mpr (onlyOn_subset g a b ε hyV)
  have hderiv : deriv (Sum.inl j) (toReal (dbl a b ε V g)) = dbl a b ε V (deriv j (toReal g)) := by
    rw [toReal_dbl, deriv_dbl_inl _ ε _ hja hjb hjV]
  have hyjG : (Sum.inl y : κ ⊕ V) ∉ rel (deriv (Sum.inl j) (toReal (dbl a b ε V g))) := by
    rw [hderiv]
    intro h
    exact hyj (mem_rel_of_mem_rel_onSide _ ε hya hyb
      (mem_rel_onSide_of_inl _ hab ε haV hbV hya hyb h))
  have h2 := ih T.card hTcard (dbl a b ε V g) (Sum.inl j) (Sum.inl y) (liftB V B)
    (T.map Function.Embedding.inl) (card_map _) hG hyG hyjG (isFlat_liftB V hB)
    (inl_notMem_eqIdx_liftB hB.1 hjB) (inl_notMem_eqIdx_liftB hB.1 hyB)
    (deriv_dbl_vanish g ε haV hbV hyV hvan) (hTne.map) (constOn_liftB hTconst)
  rw [hderiv, ind_dbl] at h2
  rw [hS_eq]
  by_cases hTV : Disjoint T V
  · rw [fourier_dbl_of_disjoint _ hab ε haV hbV hTa hTb hTV, h1, zero_add] at h2
    exact (mul_eq_zero.mp h2).resolve_left (sgn_ne_zero ε)
  · rw [fourier_dbl_of_not_disjoint _ hab ε haV hbV hTa hTb hTV, h1, zero_add] at h2
    have h3 : sgn ε * fourier (ind (deriv j (toReal g))) (insert a (insert b T)) = 0 := by
      linarith
    exact (mul_eq_zero.mp h3).resolve_left (sgn_ne_zero ε)

/-- **Lemma 6, first assertion, consequence for `c = 0`.** If `D_y g` vanishes off a flat `B`
not using `j, y`, then `B` meets `{D_j g ≠ 0}`. -/
theorem exists_mem_supp_c0 (hc : cfg.cval = 0) (hg : IsOpt cfg g j) {y : κ} (hy : y ∈ relSet g)
    (hyj : y ∉ rel (deriv j (toReal g))) {B : Finset (κ → ℤˣ)} (hB : IsFlat B)
    (hjB : j ∉ eqIdx B) (hyB : y ∉ eqIdx B) (hvan : ∀ x, x ∉ B → deriv y (toReal g) x = 0) :
    ∃ x ∈ B, deriv j (toReal g) x ≠ 0 := by
  by_contra hcon
  push Not at hcon
  set φ := ind (deriv j (toReal g)) with hφ
  set ψ : (κ → ℤˣ) → ℝ := fun x => if x ∈ B then 1 else 0 with hψ
  have hlhs : ∑ x, φ x * ψ x = 0 := sum_eq_zero fun x _ => by
    by_cases hx : x ∈ B
    · simp [hφ, ind, hcon x hx]
    · simp [hψ, hx]
  have hrhs : ∑ S, fourier φ S * fourier ψ S = fourier φ ∅ * fourier ψ ∅ := by
    refine sum_eq_single ∅ (fun S _ hS => ?_) (fun h => absurd (mem_univ _) h)
    by_cases hcS : ConstOn S B
    · rw [hφ, fourier_ind_eq_zero_c0 hc S.card g j y B S rfl hg hy hyj hB hjB hyB hvan
        (nonempty_iff_ne_empty.mpr hS) hcS, zero_mul]
    · have hsum : ∑ x, ψ x * chi S x = ∑ x ∈ B, chi S x := by
        simp only [hψ, ite_mul, one_mul, zero_mul]
        rw [sum_ite_mem, univ_inter]
      have hψS : fourier ψ S = 0 := by
        rw [fourier, hsum, sum_chi_eq_zero_of_not_constOn hB hcS, mul_zero]
      rw [hψS, mul_zero]
  have h := sum_mul_eq φ ψ
  rw [hlhs, hrhs] at h
  obtain ⟨x₁, hx₁⟩ := (isRel_iff_exists_deriv g j).mp (mem_relSet.mp hg.2.2.1)
  obtain ⟨x₀, hx₀⟩ := hB.1
  have hφ0 : 0 < fourier φ ∅ := by
    rw [fourier]
    refine mul_pos (inv_pos.mpr two_pow_card_pos) ?_
    have hnn : ∀ x ∈ (univ : Finset (κ → ℤˣ)), 0 ≤ φ x * chi ∅ x := fun x _ => by
      simp only [hφ, ind, chi_empty, mul_one]
      split_ifs <;> norm_num
    refine lt_of_lt_of_le ?_ (single_le_sum hnn (mem_univ x₁))
    simp [hφ, ind, hx₁]
  have hψ0 : 0 < fourier ψ ∅ := by
    rw [fourier]
    refine mul_pos (inv_pos.mpr two_pow_card_pos) ?_
    have hnn : ∀ x ∈ (univ : Finset (κ → ℤˣ)), 0 ≤ ψ x * chi ∅ x := fun x _ => by
      simp only [hψ, chi_empty, mul_one]
      split_ifs <;> norm_num
    refine lt_of_lt_of_le ?_ (single_le_sum hnn (mem_univ x₀))
    simp [hψ, hx₀]
  have := mul_pos (two_pow_card_pos (ι := κ)) (mul_pos hφ0 hψ0)
  rw [← h] at this
  exact lt_irrefl 0 this

/-- The indices of the equations of `A` are relevant on both sides of `x_a x_b`. -/
lemma notMem_onlyOn_of_mem_eqIdx {a b : κ} (hja : j ≠ a) (hjb : j ≠ b)
    (hnl : ¬ Linked (supp (deriv j (toReal g))) a b) (ε : ℤˣ) {p : κ}
    (hp : p ∈ eqIdx (supp (deriv j (toReal g)))) : p ∉ onlyOn g a b ε := by
  by_cases hpa : p = a
  · rw [hpa]
    exact notMem_onlyOn_left g a b ε
  by_cases hpb : p = b
  · rw [hpb]
    exact notMem_onlyOn_right g a b ε
  obtain ⟨q, hqp, hl⟩ := mem_eqIdx.mp hp
  obtain ⟨x, hx, hxε⟩ := exists_side_of_not_linked hnl (-ε)
  have hfl : deriv j (toReal g) (flip p x) = 0 := by
    by_contra h
    have := hl _ (mem_supp.mpr h) _ hx
    rw [flip_at_self, flip_at_ne hqp, neg_mul] at this
    exact units_ne_neg_self _ this.symm
  have hne : deriv j (toReal g) (flip p x) ≠ deriv j (toReal g) x := by
    rw [hfl]
    exact (mem_supp.mp hx).symm
  have hrel : p ∈ relSet (onSide a b (-ε) g) :=
    rel_onSide_deriv_subset g hja hjb (-ε) (mem_rel_onSide_of_flip _ hpa hpb hxε hne)
  simp only [onlyOn, mem_sdiff]
  exact fun h => h.1.2 hrel

/-- **The doubled flat.** For an optimal pair with `c` equations and `a, b` not linked, the
doubled derivative again has `c` equations, and a character of old indices avoiding `a, b` which
is constant on the new flat gives `w_T` or `w_T x_a x_b` constant on `A`. -/
theorem dbl_flat (heq : eqCount (supp (deriv j (toReal g))) = cfg.cval) {a b : κ} (hab : a ≠ b)
    (hja : j ≠ a) (hjb : j ≠ b) (hnl : ¬ Linked (supp (deriv j (toReal g))) a b) (ε : ℤˣ)
    (hG : IsOpt cfg (dbl a b ε (onlyOn g a b ε) g) (Sum.inl j)) :
    eqCount (supp (deriv (Sum.inl j) (toReal (dbl a b ε (onlyOn g a b ε) g)))) = cfg.cval ∧
    ∀ T : Finset κ, a ∉ T → b ∉ T →
      ConstOn (T.map Function.Embedding.inl)
        (hull (supp (deriv (Sum.inl j) (toReal (dbl a b ε (onlyOn g a b ε) g))))) →
      ConstOn T (hull (supp (deriv j (toReal g)))) ∨
        ConstOn (insert a (insert b T)) (hull (supp (deriv j (toReal g)))) := by
  have haV : a ∉ onlyOn g a b ε := notMem_onlyOn_left g a b ε
  have hbV : b ∉ onlyOn g a b ε := notMem_onlyOn_right g a b ε
  have hjV : j ∉ onlyOn g a b ε := notMem_onlyOn_of_not_linked hab hja hjb hnl ε
  have hderiv : deriv (Sum.inl j) (toReal (dbl a b ε (onlyOn g a b ε) g)) =
      dbl a b ε (onlyOn g a b ε) (deriv j (toReal g)) := by
    rw [toReal_dbl, deriv_dbl_inl _ ε _ hja hjb hjV]
  have hle : eqCount (supp (dbl a b ε (onlyOn g a b ε) (deriv j (toReal g)))) ≤ cfg.cval := by
    have := hG.eqCount_le
    rwa [hderiv] at this
  rw [hderiv]
  set V := onlyOn g a b ε with hV
  set φ := deriv j (toReal g) with hφ
  have hXne : (supp φ).Nonempty := by
    obtain ⟨x, hx, -⟩ := exists_side_of_not_linked hnl ε
    exact ⟨x, hx⟩
  have hlift : ∀ z ∈ (hull (supp φ)).filter (fun x => x a * x b = ε),
      (Sum.elim z (fun _ => (1 : ℤˣ)) : κ ⊕ V → ℤˣ) ∈ supp (dbl a b ε V (indS (hull (supp φ)))) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := mem_filter.mp hz
    refine mem_supp_dbl_iff.mpr ?_
    rw [supp_indS, dpt, ite_eq_left (by simpa using hz2)]
    simpa using hz1
  have hX'ne : (supp (dbl a b ε V φ)).Nonempty := by
    obtain ⟨x, hx, hxε⟩ := exists_side_of_not_linked hnl ε
    refine ⟨Sum.elim x (fun _ => (1 : ℤˣ)), mem_supp_dbl_iff.mpr ?_⟩
    rw [dpt, ite_eq_left (by simpa using hxε)]
    simpa using hx
  have hsub := hull_supp_dbl_subset
    (fun p hp => notMem_onlyOn_of_mem_eqIdx (g := g) hja hjb hnl ε hp) hX'ne
  set L := supp (dbl a b ε V (indS (hull (supp φ)))) with hL
  have hLcard : L.card * 2 ^ cfg.cval = 2 ^ Fintype.card (κ ⊕ V) := by
    have h1 := card_supp_dbl (indS (hull (supp φ))) hab ε haV hbV
    rw [supp_indS] at h1
    have h2 := card_hull_side_mul_two hnl ε
    have h3 := card_hull_mul hXne
    rw [heq] at h3
    have h1' : L.card = 2 ^ V.card * (hull (supp φ)).card := by
      have : (L.card : ℝ) = 2 ^ V.card * (hull (supp φ)).card := by
        rw [h1, ← h2]
        push_cast
        ring
      exact_mod_cast this
    rw [h1', mul_assoc, h3, Fintype.card_sum, Fintype.card_coe, pow_add, mul_comm]
  have hX'card := card_hull_mul hX'ne
  have hcard_le : L.card ≤ (hull (supp (dbl a b ε V φ))).card := by
    have : L.card * 2 ^ eqCount (supp (dbl a b ε V φ)) ≤
        (hull (supp (dbl a b ε V φ))).card * 2 ^ eqCount (supp (dbl a b ε V φ)) := by
      rw [hX'card, ← hLcard]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hle)
    exact Nat.le_of_mul_le_mul_right this (by positivity)
  have hEq : hull (supp (dbl a b ε V φ)) = L := eq_of_subset_of_card_le hsub hcard_le
  refine ⟨?_, fun T haT hbT hT => ?_⟩
  · have h1 : L.card * 2 ^ eqCount (supp (dbl a b ε V φ)) = L.card * 2 ^ cfg.cval := by
      rw [← hEq] at hLcard ⊢
      rw [hX'card, hLcard]
    have hLpos : 0 < L.card := by
      rw [← hEq]
      exact card_pos.mpr (hX'ne.mono (subset_hull _))
    exact Nat.pow_right_injective le_rfl (Nat.eq_of_mul_eq_mul_left hLpos h1)
  · refine constOn_or_of_side (isFlat_hull hXne) hab (by rwa [linked_hull_iff hXne]) ε haT hbT ?_
    have hchi : ∀ z : κ → ℤˣ, chi (T.map Function.Embedding.inl)
        (Sum.elim z (fun _ => (1 : ℤˣ)) : κ ⊕ V → ℤˣ) = chi T z := by
      intro z
      simp [chi, prod_map]
    intro x hx x' hx'
    have := hT _ (hEq ▸ hlift x hx) _ (hEq ▸ hlift x' hx')
    rwa [hchi, hchi] at this

/-- **Lemma 6, first assertion.** If `D_y g` vanishes off a flat `B` not using `j, y`, then
`𝔼 I χ_S = 0` for every mask whose character is constant on `B` but not on `A`, where `I` is the
indicator of `{D_j g ≠ 0}` and `A` its hull. -/
theorem fourier_ind_eq_zero (n : ℕ) :
    ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (g : (κ → ℤˣ) → ℤˣ) (j y : κ)
      (B : Finset (κ → ℤˣ)) (S : Finset κ), S.card = n → IsOpt cfg g j →
      eqCount (supp (deriv j (toReal g))) = cfg.cval → y ∈ relSet g →
      y ∉ rel (deriv j (toReal g)) → IsFlat B → j ∉ eqIdx B → y ∉ eqIdx B →
      (∀ x, x ∉ B → deriv y (toReal g) x = 0) → ConstOn S B →
      ¬ ConstOn S (hull (supp (deriv j (toReal g)))) →
      fourier (ind (deriv j (toReal g))) S = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro κ _ _ g j y B S hSn hg heq hy hyj hB hjB hyB hvan hconst hnA
  have hSne : S.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    exact hnA fun x _ x' _ => by rw [chi_empty, chi_empty]
  obtain ⟨a, haS, b, hbS, hab, hlink⟩ := exists_linked_of_constOn hB hconst hSne
  have haE : a ∈ eqIdx B := mem_eqIdx.mpr ⟨b, Ne.symm hab, hlink⟩
  have hbE : b ∈ eqIdx B := mem_eqIdx.mpr ⟨a, hab, hlink.symm⟩
  have hja : j ≠ a := fun h => hjB (h ▸ haE)
  have hjb : j ≠ b := fun h => hjB (h ▸ hbE)
  have hya : y ≠ a := fun h => hyB (h ▸ haE)
  have hyb : y ≠ b := fun h => hyB (h ▸ hbE)
  obtain ⟨x₀, hx₀⟩ := hB.1
  set ε := x₀ a * x₀ b with hε
  have hBε : ∀ x ∈ B, x a * x b = ε := fun x hx => hlink x hx x₀ hx₀
  have hyV : y ∈ onlyOn g a b ε := mem_onlyOn_of_vanish g hab hya hyb hy hvan hBε
  set T := S \ {a, b} with hT
  have hTa : a ∉ T := by simp [hT]
  have hTb : b ∉ T := by simp [hT]
  have hS_eq : S = insert a (insert b T) := by
    ext c
    simp only [hT, mem_insert, mem_sdiff, mem_singleton, not_or]
    constructor
    · intro hc
      by_cases hca : c = a
      · exact Or.inl hca
      · by_cases hcb : c = b
        · exact Or.inr (Or.inl hcb)
        · exact Or.inr (Or.inr ⟨hc, hca, hcb⟩)
    · rintro (rfl | rfl | ⟨hc, -⟩)
      · exact haS
      · exact hbS
      · exact hc
  have hTcard : T.card < n := by
    have h1 : S.card = T.card + 2 := by
      rw [hS_eq, card_insert_of_notMem (by simp [hab, hTa]), card_insert_of_notMem hTb]
    omega
  have hsd : symmDiff S {a, b} = T := by
    ext c
    simp only [mem_symmDiff, hT, mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2⟩
      · rcases h1 with rfl | rfl
        · exact absurd haS h2
        · exact absurd hbS h2
    · rintro ⟨h1, h2⟩
      exact Or.inl ⟨h1, h2⟩
  have hSsd : symmDiff T {a, b} = S := by
    rw [← hsd, symmDiff_symmDiff_cancel_right]
  have hTconst : ConstOn T B := by
    rw [← hsd]
    exact hconst.symmDiff ((constOn_pair_iff hab).mpr hlink)
  have hXne : (supp (deriv j (toReal g))).Nonempty := by
    obtain ⟨x, hx⟩ := (isRel_iff_exists_deriv g j).mp (mem_relSet.mp hg.2.2.1)
    exact ⟨x, mem_supp.mpr hx⟩
  by_cases hlX : Linked (supp (deriv j (toReal g))) a b
  · -- the product `x_a x_b` is constant on `A`
    have hpairA : ConstOn {a, b} (hull (supp (deriv j (toReal g)))) :=
      (constOn_pair_iff hab).mpr ((linked_hull_iff hXne).mpr hlX)
    have hTnA : ¬ ConstOn T (hull (supp (deriv j (toReal g)))) := by
      intro h
      apply hnA
      rw [← hSsd]
      exact h.symmDiff hpairA
    have h1 := ih T.card hTcard g j y B T rfl hg heq hy hyj hB hjB hyB hvan hTconst hTnA
    obtain ⟨x₁, hx₁⟩ := hXne
    have hτ : ∀ x, deriv j (toReal g) x ≠ 0 → chi {a, b} x = sgn (x₁ a * x₁ b) := fun x hx => by
      rw [chi_pair hab, hlX x (mem_supp.mpr hx) x₁ hx₁]
    rw [← hSsd, symmDiff_comm, fourier_ind_symmDiff _ {a, b} T _ hτ, h1, mul_zero]
  have hneV : (onlyOn g a b 1).Nonempty ∨ (onlyOn g a b (-1)).Nonempty := by
    rcases Int.units_eq_one_or ε with h | h
    · exact Or.inl ⟨y, h ▸ hyV⟩
    · exact Or.inr ⟨y, h ▸ hyV⟩
  obtain ⟨hpair, hGopt⟩ := dbl_setup hg hab hja hjb hlX hneV
  by_cases hTA : ConstOn T (hull (supp (deriv j (toReal g))))
  · -- `w_T` is constant on `A`: use `𝔼 I χ_{ab} = 0`
    obtain ⟨x₁, hx₁⟩ := hXne
    have hτ : ∀ x, deriv j (toReal g) x ≠ 0 → chi T x = chi T x₁ := fun x hx =>
      hTA x (subset_hull _ (mem_supp.mpr hx)) x₁ (subset_hull _ hx₁)
    rw [← hSsd, fourier_ind_symmDiff _ T {a, b} _ hτ, hpair, mul_zero]
  have h1 : fourier (ind (deriv j (toReal g))) T = 0 :=
    ih T.card hTcard g j y B T rfl hg heq hy hyj hB hjB hyB hvan hTconst hTA
  have hG := hGopt ε
  obtain ⟨heq', hflat⟩ := dbl_flat heq hab hja hjb hlX ε hG
  set V := onlyOn g a b ε with hV
  have haV : a ∉ V := notMem_onlyOn_left g a b ε
  have hbV : b ∉ V := notMem_onlyOn_right g a b ε
  have hjV : j ∉ V := notMem_onlyOn_of_not_linked hab hja hjb hlX ε
  have hyG : (Sum.inl y : κ ⊕ V) ∈ relSet (dbl a b ε V g) :=
    (inl_mem_relSet_dbl_of_ne g hab ε haV hbV hya hyb).mpr (onlyOn_subset g a b ε hyV)
  have hderiv : deriv (Sum.inl j) (toReal (dbl a b ε V g)) = dbl a b ε V (deriv j (toReal g)) := by
    rw [toReal_dbl, deriv_dbl_inl _ ε _ hja hjb hjV]
  have hyjG : (Sum.inl y : κ ⊕ V) ∉ rel (deriv (Sum.inl j) (toReal (dbl a b ε V g))) := by
    rw [hderiv]
    intro h
    exact hyj (mem_rel_of_mem_rel_onSide _ ε hya hyb
      (mem_rel_onSide_of_inl _ hab ε haV hbV hya hyb h))
  have hT'nA : ¬ ConstOn (T.map Function.Embedding.inl)
      (hull (supp (deriv (Sum.inl j) (toReal (dbl a b ε V g))))) := by
    intro h
    rcases hflat T hTa hTb h with h' | h'
    · exact hTA h'
    · apply hnA
      rw [hS_eq]
      exact h'
  have h2 := ih T.card hTcard (dbl a b ε V g) (Sum.inl j) (Sum.inl y) (liftB V B)
    (T.map Function.Embedding.inl) (card_map _) hG heq' hyG hyjG (isFlat_liftB V hB)
    (inl_notMem_eqIdx_liftB hB.1 hjB) (inl_notMem_eqIdx_liftB hB.1 hyB)
    (deriv_dbl_vanish g ε haV hbV hyV hvan) (constOn_liftB hTconst) hT'nA
  rw [hderiv, ind_dbl] at h2
  rw [hS_eq]
  by_cases hTV : Disjoint T V
  · rw [fourier_dbl_of_disjoint _ hab ε haV hbV hTa hTb hTV, h1, zero_add] at h2
    exact (mul_eq_zero.mp h2).resolve_left (sgn_ne_zero ε)
  · rw [fourier_dbl_of_not_disjoint _ hab ε haV hbV hTa hTb hTV, h1, zero_add] at h2
    have h3 : sgn ε * fourier (ind (deriv j (toReal g))) (insert a (insert b T)) = 0 := by
      linarith
    exact (mul_eq_zero.mp h3).resolve_left (sgn_ne_zero ε)

lemma fourier_indS_empty_pos {A : Finset (κ → ℤˣ)} (hA : A.Nonempty) : 0 < fourier (indS A) ∅ := by
  rw [fourier]
  refine mul_pos (inv_pos.mpr two_pow_card_pos) ?_
  obtain ⟨x₀, hx₀⟩ := hA
  have hnn : ∀ x ∈ (univ : Finset (κ → ℤˣ)), 0 ≤ indS A x * chi ∅ x := fun x _ => by
    simp only [indS, chi_empty, mul_one]
    split_ifs <;> norm_num
  refine lt_of_lt_of_le ?_ (single_le_sum hnn (mem_univ x₀))
  simp [indS, hx₀]

lemma fourier_indS_of_not_constOn {A : Finset (κ → ℤˣ)} (hA : IsFlat A) {S : Finset κ}
    (hS : ¬ ConstOn S A) : fourier (indS A) S = 0 := by
  have hsum : ∑ x, indS A x * chi S x = ∑ x ∈ A, chi S x := by
    simp only [indS, ite_mul, one_mul, zero_mul]
    rw [sum_ite_mem, univ_inter]
  rw [fourier, hsum, sum_chi_eq_zero_of_not_constOn hA hS, mul_zero]

lemma symmDiff_empty' (S : Finset κ) : symmDiff S (∅ : Finset κ) = S := by
  ext c
  simp [mem_symmDiff]

/-- **Lemma 6, first assertion, consequence.** If `D_y g` vanishes off a flat `B` not using
`j, y` and `B` meets `A`, then `B` meets `{D_j g ≠ 0}`: indeed `𝔼(I 1_B) = (𝔼 I) P(B | A)`. -/
theorem exists_mem_supp (hg : IsOpt cfg g j)
    (heq : eqCount (supp (deriv j (toReal g))) = cfg.cval) {y : κ} (hy : y ∈ relSet g)
    (hyj : y ∉ rel (deriv j (toReal g))) {B : Finset (κ → ℤˣ)} (hB : IsFlat B)
    (hjB : j ∉ eqIdx B) (hyB : y ∉ eqIdx B) (hvan : ∀ x, x ∉ B → deriv y (toReal g) x = 0)
    (hAB : ∃ x ∈ B, x ∈ hull (supp (deriv j (toReal g)))) :
    ∃ x ∈ B, deriv j (toReal g) x ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hXne : (supp (deriv j (toReal g))).Nonempty := by
    obtain ⟨x, hx⟩ := (isRel_iff_exists_deriv g j).mp (mem_relSet.mp hg.2.2.1)
    exact ⟨x, mem_supp.mpr hx⟩
  have hAflat := isFlat_hull hXne
  set A := hull (supp (deriv j (toReal g))) with hA
  set φ := ind (deriv j (toReal g)) with hφ
  have hlhs : ∑ x, φ x * indS B x = 0 := sum_eq_zero fun x _ => by
    by_cases hx : x ∈ B
    · simp [hφ, ind, hcon x hx]
    · simp [indS, hx]
  obtain ⟨x₁, hx₁⟩ := hXne
  have hα0 := fourier_indS_empty_pos hAflat.1
  have hφ0 : 0 < fourier φ ∅ := by
    rw [fourier]
    refine mul_pos (inv_pos.mpr two_pow_card_pos) ?_
    have hnn : ∀ x ∈ (univ : Finset (κ → ℤˣ)), 0 ≤ φ x * chi ∅ x := fun x _ => by
      simp only [hφ, ind, chi_empty, mul_one]
      split_ifs <;> norm_num
    refine lt_of_lt_of_le ?_ (single_le_sum hnn (mem_univ x₁))
    simp [hφ, ind, mem_supp.mp hx₁]
  have hindA : ind (indS A) = indS A := funext fun x => by
    by_cases hx : x ∈ A <;> simp [ind, indS, hx]
  have hkey : ∀ S, fourier φ S * fourier (indS B) S =
      (fourier φ ∅ / fourier (indS A) ∅) * (fourier (indS A) S * fourier (indS B) S) := by
    intro S
    by_cases hSA : ConstOn S A
    · have h1 := fourier_ind_symmDiff (deriv j (toReal g)) S ∅ (chi S x₁) fun x hx =>
        hSA x (subset_hull _ (mem_supp.mpr hx)) x₁ (subset_hull _ hx₁)
      have h2 := fourier_ind_symmDiff (indS A) S ∅ (chi S x₁) fun x hx =>
        hSA x (by by_contra h; simp [indS, h] at hx) x₁ (subset_hull _ hx₁)
      rw [symmDiff_empty'] at h1 h2
      rw [hindA] at h2
      rw [hφ, h1, h2]
      field_simp
    · rw [fourier_indS_of_not_constOn hAflat hSA, zero_mul, mul_zero]
      by_cases hSB : ConstOn S B
      · rw [hφ, fourier_ind_eq_zero S.card g j y B S rfl hg heq hy hyj hB hjB hyB hvan hSB hSA,
          zero_mul]
      · rw [fourier_indS_of_not_constOn hB hSB, mul_zero]
  have h := sum_mul_eq φ (indS B)
  have h' := sum_mul_eq (indS A) (indS B)
  rw [sum_congr rfl fun S _ => hkey S, ← mul_sum] at h
  have hαψ : 0 < ∑ x, indS A x * indS B x := by
    obtain ⟨x₂, hx₂B, hx₂A⟩ := hAB
    have hnn : ∀ x ∈ (univ : Finset (κ → ℤˣ)), 0 ≤ indS A x * indS B x := fun x _ => by
      simp only [indS]
      split_ifs <;> norm_num
    refine lt_of_lt_of_le ?_ (single_le_sum hnn (mem_univ x₂))
    simp [indS, hx₂A, hx₂B]
  have hpos : 0 < ∑ x, φ x * indS B x := by
    rw [h, mul_left_comm, ← h']
    exact mul_pos (div_pos hφ0 hα0) hαψ
  linarith

/-- **Lemma 6, second assertion, from the first.** A relevant variable outside `{j} ∪ R(D_j g)`
contributes at least `5/4` in expectation to `2^d w_y` of the sections over `R(D_j g)`, provided
every flat `B` not using `j, y` off which `D_y g` vanishes meets `{D_j g ≠ 0}`. -/
theorem weight_bound_of_key (hS : Setting k) (hg : IsOpt cfg g j) {y : κ}
    (hy : y ∈ exterior g j)
    (hkey : ∀ B : Finset (κ → ℤˣ), IsFlat B → j ∉ eqIdx B → y ∉ eqIdx B →
      (∀ x, x ∉ B → deriv y (toReal g) x = 0) → ∃ x ∈ B, deriv j (toReal g) x ≠ 0) :
    5 * (2 : ℝ) ^ Fintype.card κ ≤
      4 * ∑ a : κ → ℤˣ, 2 ^ (k + 1) * weight (toReal (sect g (nbr g j) a)) y := by
  have hyrel : y ∈ relSet g := by
    simp only [exterior, mem_sdiff] at hy
    exact hy.1
  have hyj : y ≠ j := by
    simp only [exterior, mem_sdiff, mem_insert, not_or] at hy
    exact hy.2.1
  have hyH : y ∉ nbr g j := by
    simp only [exterior, mem_sdiff, mem_insert, not_or] at hy
    exact hy.2.2
  have hjH : j ∉ nbr g j := fun h => (mem_nbr.mp h).1 rfl
  obtain ⟨a₀, ha₀⟩ := (isRel_iff_exists_deriv g j).mp (mem_relSet.mp hg.2.2.1)
  have hdegS : ∀ a, DegLE (toReal (sect g (nbr g j) a)) k :=
    degLE_sect g hS.one_le hg.1 j ha₀
  have hpos : (0 : ℝ) < 2 ^ Fintype.card κ := two_pow_card_pos
  have hw0 : ∀ a, 0 ≤ (2 : ℝ) ^ (k + 1) * weight (toReal (sect g (nbr g j) a)) y := fun a =>
    mul_nonneg (by positivity) (weight_nonneg _ y)
  have hsub : ∀ X : Finset (κ → ℤˣ), ∑ a ∈ X, (2 : ℝ) ^ (k + 1) *
      weight (toReal (sect g (nbr g j) a)) y ≤
        ∑ a, 2 ^ (k + 1) * weight (toReal (sect g (nbr g j) a)) y := fun X =>
    sum_le_sum_of_subset_of_nonneg (subset_univ X) fun a _ _ => hw0 a
  -- a mask of maximal size containing `y` with a nonzero section coefficient
  set 𝒱 := univ.filter fun V : Finset κ => y ∈ V ∧ ∃ a, secCoef g (nbr g j) V a ≠ 0 with h𝒱
  have h𝒱ne : 𝒱.Nonempty := by
    obtain ⟨S₀, hyS₀, hS₀⟩ := (isRel_iff_fourier g y).mp (mem_relSet.mp hyrel)
    refine ⟨S₀ \ nbr g j, mem_filter.mpr ⟨mem_univ _, mem_sdiff.mpr ⟨hyS₀, hyH⟩, ?_⟩⟩
    rw [← fourier_secCoef g (nbr g j) S₀] at hS₀
    exact exists_ne_zero_of_fourier_ne_zero hS₀
  obtain ⟨V, hV, hVmax⟩ := exists_max_image 𝒱 card h𝒱ne
  obtain ⟨hyV, a₁, ha₁⟩ := (mem_filter.mp hV).2
  have hloc_le : ∀ a, localDeg (toReal (sect g (nbr g j) a)) y ≤ V.card := fun a =>
    localDeg_le fun W hyW hW => hVmax W (mem_filter.mpr ⟨mem_univ _, hyW, a, hW⟩)
  have hw_eq : ∀ a, secCoef g (nbr g j) V a ≠ 0 →
      weight (toReal (sect g (nbr g j) a)) y = (1 / 2 : ℝ) ^ V.card := by
    intro a ha
    have hocc : Occurs (toReal (sect g (nbr g j) a)) y := ⟨V, hyV, ha⟩
    rw [weight_of_occurs hocc, le_antisymm (hloc_le a) (le_localDeg hyV ha)]
  have hmk : V.card ≤ k := (le_localDeg hyV ha₁).trans (localDeg_le_of_degLE (hdegS a₁) y)
  have hdegV : DegLE (secCoef g (nbr g j) V) (k + 1 - V.card) := degLE_secCoef g hg.1 _ V
  have h2u : (2 : ℝ) ^ (k + 1) * (1 / 2) ^ V.card = 2 ^ (k + 1 - V.card) := by
    have : k + 1 = (k + 1 - V.card) + V.card := by omega
    rw [this, pow_add, one_div_pow, mul_assoc, mul_one_div_cancel (pow_ne_zero _ two_ne_zero),
      mul_one, Nat.add_sub_cancel]
  set Bset := univ.filter fun a => secCoef g (nbr g j) V a ≠ 0 with hBset
  have ha₁B : a₁ ∈ Bset := mem_filter.mpr ⟨mem_univ _, ha₁⟩
  have hsumB : ∑ a ∈ Bset, (2 : ℝ) ^ (k + 1) * weight (toReal (sect g (nbr g j) a)) y =
      (Bset.card : ℝ) * 2 ^ (k + 1 - V.card) := by
    rw [sum_congr rfl fun a ha => by rw [hw_eq a (mem_filter.mp ha).2, h2u], sum_const,
      nsmul_eq_mul]
  rcases support_gap hdegV ha₁ with hmin | hgap
  swap
  · have hgap' : (5 : ℝ) * 2 ^ Fintype.card κ ≤ 4 * (2 ^ (k + 1 - V.card) * Bset.card) := by
      exact_mod_cast hgap
    have := hsub Bset
    rw [hsumB] at this
    linarith
  -- the extremal case: the support of the coefficient is a flat
  have hmin' : (2 : ℝ) ^ (k + 1 - V.card) * Bset.card = 2 ^ Fintype.card κ := by
    exact_mod_cast hmin
  have : Nonempty κ := ⟨j⟩
  have hparV : ∀ a, secCoef g (nbr g j) V (fun l => -a l) ≠ 0 ↔ secCoef g (nbr g j) V a ≠ 0 := by
    intro a
    rw [secCoef_neg g hg.1 (fun S hS => parity_of_maximizer hg.1 hg.2.1 hS)]
    constructor
    · intro h h'
      apply h
      rw [h', mul_zero]
    · intro h
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) h
  obtain ⟨c, Bs, ε, rep, C, hC, -, -, -, hφ⟩ := minSupport_structure_of_parity hdegV hmin hparV
  have hmemB : ∀ a, a ∈ Bset ↔ InBlockFlat ∅ c Bs ε a := by
    intro a
    rw [mem_filter, hφ a]
    simp only [mem_univ, true_and]
    constructor
    · intro h
      by_contra h'
      rw [ite_eq_right h'] at h
      exact h rfl
    · intro h
      rw [ite_eq_left h]
      exact mul_ne_zero hC (prod_ne_zero_iff.mpr fun B _ => pow_ne_zero _ (sgn_ne_zero _))
  have hBflat : IsFlat Bset := by
    refine ⟨⟨a₁, ha₁B⟩, Subset.antisymm (fun z hz => ?_) (subset_hull _)⟩
    rw [hmemB]
    refine ⟨fun l hl => absurd hl (notMem_empty l), fun B hB l hl l' hl' => ?_⟩
    have hlink : Linked Bset l l' := by
      intro x hx x' hx'
      have h1 := ((hmemB x).mp hx).2 B hB l hl l' hl'
      have h2 := ((hmemB x').mp hx').2 B hB l hl l' hl'
      rw [units_mul_eq_mul_iff] at h1 h2
      rw [← h1, ← h2]
    have h1 := ((hmemB a₁).mp ha₁B).2 B hB l hl l' hl'
    rw [units_mul_eq_mul_iff] at h1 ⊢
    rw [h1]
    exact (mem_hull.mp hz l l' hlink a₁ ha₁B).symm
  have hE : ∀ p, p ∈ eqIdx Bset → p ∈ nbr g j := by
    intro p hp
    by_contra hpH
    obtain ⟨q, hqp, hl⟩ := mem_eqIdx.mp hp
    have hfl : flip p a₁ ∈ Bset := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [secCoef_congr g _ V (a' := a₁) (fun l hl => flip_at_ne (fun h : l = p => hpH (h ▸ hl)) a₁)]
      exact ha₁
    have := hl _ hfl _ ha₁B
    rw [flip_at_self, flip_at_ne hqp, neg_mul] at this
    exact units_ne_neg_self _ this.symm
  have hjE : j ∉ eqIdx Bset := fun h => hjH (hE j h)
  have hyE : y ∉ eqIdx Bset := fun h => hyH (hE y h)
  by_cases hcase : ∀ x, x ∉ Bset → deriv y (toReal g) x = 0
  · exfalso
    obtain ⟨x, hxB, hx⟩ := hkey Bset hBflat hjE hyE hcase
    have h0 : secCoef g (nbr g j) V x = 0 := by
      rw [secCoef, fourier_sect_active g j hx V, ite_eq_right]
      intro hVj
      rw [hVj, mem_singleton] at hyV
      exact hyj hyV
    exact (mem_filter.mp hxB).2 h0
  push Not at hcase
  obtain ⟨x₀, hx₀B, hx₀⟩ := hcase
  -- a violated equation
  have hx₀hull : x₀ ∉ hull Bset := by
    rw [hBflat.2]
    exact hx₀B
  rw [mem_hull] at hx₀hull
  push Not at hx₀hull
  obtain ⟨p, q, hpq, x₁, hx₁, hne⟩ := hx₀hull
  have hpq' : p ≠ q := by
    intro h
    apply hne
    rw [h, Int.units_mul_self, Int.units_mul_self]
  have hpH : p ∈ nbr g j := hE p (mem_eqIdx.mpr ⟨q, Ne.symm hpq', hpq⟩)
  have hqH : q ∈ nbr g j := hE q (mem_eqIdx.mpr ⟨p, hpq', hpq.symm⟩)
  have hyp : y ≠ p := fun h => hyH (h ▸ hpH)
  have hyq : y ≠ q := fun h => hyH (h ▸ hqH)
  set σ := x₁ p * x₁ q with hσ
  have hσB : ∀ x ∈ Bset, x p * x q = σ := fun x hx => hpq x hx x₁ hx₁
  have hx₀σ : x₀ p * x₀ q = -σ := Int.units_ne_iff_eq_neg.mp hne
  -- the restriction to the side `x_p x_q = -σ`
  set g' := onSide p q (-σ) (toReal g) with hg'
  have hdeg' : DegLE g' (k + 1) := hg.1.comp_of_degLE_chi _ (degLE_chi_update p q (-σ))
  have hyrel' : y ∈ rel g' := by
    have h1 := (deriv_ne_zero_iff_flip g y x₀).mp hx₀
    have hside : flip y x₀ p * flip y x₀ q = -σ := by
      rw [flip_at_ne (Ne.symm hyp), flip_at_ne (Ne.symm hyq), hx₀σ]
    refine mem_rel_of_flip (x := x₀) ?_
    rw [hg', onSide_of_mul_eq _ hside, onSide_of_mul_eq _ hx₀σ]
    intro h
    exact h1 (sgn_injective h)
  have hwy : (1 / 2 : ℝ) ^ (k + 1) ≤ weight g' y := by
    rw [weight_of_occurs (mem_rel_iff_occurs.mp hyrel')]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (localDeg_le_of_degLE hdeg' y)
  have hres := weight_le_avg_restrict g' (nbr g j) hyH
  have hsect : ∀ a, (fun x => g' (glue (nbr g j) a x)) =
      toReal (sect g (nbr g j) (Function.update a p (-σ * a q))) := by
    intro a
    funext x
    rw [hg', toReal_sect]
    simp only [onSide]
    rw [glue_eqOn _ a x q hqH, glue_update_of_mem hpH]
  simp only [hsect] at hres
  have hτ : ∑ a, weight (toReal (sect g (nbr g j) (Function.update a p (-σ * a q)))) y =
      2 * ∑ a ∈ univ.filter (fun a : κ → ℤˣ => a p * a q = -σ),
        weight (toReal (sect g (nbr g j) a)) y :=
    sum_update_side (fun a => weight (toReal (sect g (nbr g j) a)) y) hpq' (-σ)
  rw [hτ] at hres
  have hdisj : Disjoint Bset (univ.filter fun a : κ → ℤˣ => a p * a q = -σ) := by
    rw [disjoint_left]
    intro a ha ha'
    have h1 := hσB a ha
    rw [(mem_filter.mp ha').2] at h1
    exact units_ne_neg_self σ h1.symm
  have hunion := hsub (Bset ∪ univ.filter fun a : κ → ℤˣ => a p * a q = -σ)
  rw [sum_union hdisj, hsumB, ← mul_sum] at hunion
  have hkey : (1 / 2 : ℝ) ^ (k + 1) * 2 ^ Fintype.card κ ≤
      2 * ∑ a ∈ univ.filter (fun a : κ → ℤˣ => a p * a q = -σ),
        weight (toReal (sect g (nbr g j) a)) y :=
    (mul_le_mul_of_nonneg_right hwy hpos.le).trans hres
  have h2d : (2 : ℝ) ^ (k + 1) * (1 / 2) ^ (k + 1) = 1 := by
    rw [← mul_pow]
    norm_num
  have h3 : (2 : ℝ) ^ Fintype.card κ ≤ 2 * (2 ^ (k + 1) *
      ∑ a ∈ univ.filter (fun a : κ → ℤˣ => a p * a q = -σ),
        weight (toReal (sect g (nbr g j) a)) y) := by
    have := mul_le_mul_of_nonneg_left hkey (by positivity : (0 : ℝ) ≤ 2 ^ (k + 1))
    rw [← mul_assoc, h2d, one_mul] at this
    linarith
  rw [mul_comm (Bset.card : ℝ), hmin'] at hunion
  linarith

lemma notMem_rel_deriv_of_exterior {y : κ} (hy : y ∈ exterior g j) :
    y ∈ relSet g ∧ y ∉ rel (deriv j (toReal g)) := by
  simp only [exterior, mem_sdiff, mem_insert, not_or] at hy
  refine ⟨hy.1, ?_⟩
  rw [rel_deriv_eq_nbr]
  exact hy.2.2

/-- **Lemma 6, second assertion, for `c = 0`.** -/
theorem weight_bound_c0 (hS : Setting k) (hc : cfg.cval = 0) (hg : IsOpt cfg g j) {y : κ}
    (hy : y ∈ exterior g j) :
    5 * (2 : ℝ) ^ Fintype.card κ ≤
      4 * ∑ a : κ → ℤˣ, 2 ^ (k + 1) * weight (toReal (sect g (nbr g j) a)) y := by
  obtain ⟨hyrel, hyj⟩ := notMem_rel_deriv_of_exterior hy
  exact weight_bound_of_key hS hg hy fun B hB hjB hyB hvan =>
    exists_mem_supp_c0 hc hg hyrel hyj hB hjB hyB hvan

/-- **Lemma 6, second assertion.** If `y ∉ {j} ∪ R(D_j g)` is relevant for the restriction of `g`
to `A`, fixing `R(D_j g)` gives an expectation of at least `5/4` for `2^d w_y`. -/
theorem weight_bound (hS : Setting k) (hg : IsOpt cfg g j)
    (heq : eqCount (supp (deriv j (toReal g))) = cfg.cval) {y : κ} (hy : y ∈ exterior g j)
    (hyA : ∃ x ∈ hull (supp (deriv j (toReal g))), deriv y (toReal g) x ≠ 0) :
    5 * (2 : ℝ) ^ Fintype.card κ ≤
      4 * ∑ a : κ → ℤˣ, 2 ^ (k + 1) * weight (toReal (sect g (nbr g j) a)) y := by
  obtain ⟨hyrel, hyj⟩ := notMem_rel_deriv_of_exterior hy
  refine weight_bound_of_key hS hg hy fun B hB hjB hyB hvan =>
    exists_mem_supp hg heq hyrel hyj hB hjB hyB hvan ?_
  obtain ⟨x, hxA, hx⟩ := hyA
  refine ⟨x, ?_, hxA⟩
  by_contra hxB
  exact hx (hvan x hxB)

/-- **The count for `c = 0`.** `5 (N - h - 1) ≤ 8 R_k (1 - r / 2^k)` with `h = |R(D_i f)|`. -/
theorem count_c0 (hS : Setting k) (hc : cfg.cval = 0) :
    5 * ((R (k + 1) : ℝ) - (nbr cfg.f cfg.i).card - 1) ≤ 8 * R k * (1 - cfg.rval / 2 ^ k) := by
  have hg := isOpt_self cfg
  set n := Fintype.card (Fin cfg.n) with hn
  have hpos : (0 : ℝ) < 2 ^ n := two_pow_card_pos
  have hY : ((exterior cfg.f cfg.i).card : ℝ) + (nbr cfg.f cfg.i).card + 1 = R (k + 1) := by
    have := card_exterior cfg.f cfg.irel
    rw [cfg.card_rel] at this
    exact_mod_cast this
  obtain ⟨a₀, ha₀⟩ := (isRel_iff_exists_deriv cfg.f cfg.i).mp (mem_relSet.mp cfg.irel)
  -- the upper bound on each section
  have hup : ∀ a : Fin cfg.n → ℤˣ, ∑ y ∈ exterior cfg.f cfg.i,
      weight (toReal (sect cfg.f (nbr cfg.f cfg.i) a)) y ≤
        (R k : ℝ) / 2 ^ k - (R k : ℝ) / 2 ^ k *
          (if deriv cfg.i (toReal cfg.f) a ≠ 0 then 1 else 0) := by
    intro a
    by_cases ha : deriv cfg.i (toReal cfg.f) a ≠ 0
    · rw [ite_eq_left ha, mul_one, sub_self]
      refine le_of_eq (sum_eq_zero fun y hy => weight_sect_active cfg.f cfg.i ha ?_)
      simp only [exterior, mem_sdiff, mem_insert, not_or] at hy
      exact hy.2.1
    · rw [ite_eq_right ha, mul_zero, sub_zero]
      refine le_trans ?_ (potential_le_R _ (degLE_sect cfg.f hS.one_le cfg.deg cfg.i ha₀ a))
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => weight_nonneg _ y
  have hact : ∑ a : Fin cfg.n → ℤˣ, (if deriv cfg.i (toReal cfg.f) a ≠ 0 then (1 : ℝ) else 0) =
      cfg.rval / 2 ^ k * 2 ^ n := by
    rw [← natCast_card_filter, Config.rval]
    have : (univ.filter fun a => deriv cfg.i (toReal cfg.f) a ≠ 0) =
        supp (deriv cfg.i (toReal cfg.f)) := rfl
    rw [this, infl]
    field_simp
    rfl
  have hsum : ∑ y ∈ exterior cfg.f cfg.i, ∑ a : Fin cfg.n → ℤˣ,
      (2 : ℝ) ^ (k + 1) * weight (toReal (sect cfg.f (nbr cfg.f cfg.i) a)) y ≤
        2 ^ (k + 1) * ((R k : ℝ) / 2 ^ k * 2 ^ n - (R k : ℝ) / 2 ^ k * (cfg.rval / 2 ^ k * 2 ^ n)) := by
    rw [sum_comm]
    simp_rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (sum_le_sum fun a _ => hup a).trans (le_of_eq ?_)
    rw [sum_sub_distrib, ← mul_sum, hact, sum_const, card_univ, card_cube, nsmul_eq_mul]
    push_cast
    ring
  have hlow : ((exterior cfg.f cfg.i).card : ℝ) * (5 * 2 ^ n) ≤
      4 * ∑ y ∈ exterior cfg.f cfg.i, ∑ a : Fin cfg.n → ℤˣ,
        (2 : ℝ) ^ (k + 1) * weight (toReal (sect cfg.f (nbr cfg.f cfg.i) a)) y := by
    rw [mul_sum, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun y hy => weight_bound_c0 hS hc hg hy
  have hk : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have hpk : (0 : ℝ) < 2 ^ k := by positivity
  have hmain : ((exterior cfg.f cfg.i).card : ℝ) * (5 * 2 ^ n) ≤
      8 * R k * (1 - cfg.rval / 2 ^ k) * 2 ^ n := by
    refine hlow.trans ((mul_le_mul_of_nonneg_left hsum (by norm_num)).trans (le_of_eq ?_))
    rw [hk]
    field_simp
    ring
  have h5 : ((exterior cfg.f cfg.i).card : ℝ) * 5 ≤ 8 * R k * (1 - cfg.rval / 2 ^ k) := by
    have := (mul_le_mul_iff_of_pos_right hpos).mp (by linarith [hmain] :
      ((exterior cfg.f cfg.i).card : ℝ) * 5 * 2 ^ n ≤ 8 * R k * (1 - cfg.rval / 2 ^ k) * 2 ^ n)
    exact this
  linarith

/-- With no equations the parameter function is `D_i f` itself. -/
lemma hval_eq_of_cval_eq_zero (hc : cfg.cval = 0) :
    cfg.hval = (nbr cfg.f cfg.i).card := by
  have hE : ∀ a, a ∉ eqIdx cfg.Aset := by
    intro a ha
    rw [Config.Aset, eqIdx_hull cfg.derivSupp_nonempty] at ha
    obtain ⟨b, hba, hl⟩ := mem_eqIdx.mp ha
    exact not_linked_of_eqCount_eq_zero hc (Ne.symm hba) hl
  have hrep : ∀ a, rep cfg.Aset a = a := fun a => rep_eq_self_of_notMem_eqIdx (hE a)
  have hsign : ∀ a, relSign cfg.Aset a = 1 := by
    intro a
    unfold relSign
    split_ifs with h
    · rw [hrep a, Int.units_mul_self]
    · rfl
  have hlift : ∀ x, lift cfg.Aset x = x := fun x => funext fun a => by
    simp only [lift, hsign a, hrep a, one_mul]
  have hu : ∀ x, uFlat cfg.Aset x = 1 := by
    intro x
    unfold uFlat
    have : (univ.filter fun b => rep cfg.Aset b ≠ b) = ∅ :=
      filter_eq_empty_iff.mpr fun b _ => by rw [hrep b]; exact fun h => h rfl
    rw [this, prod_empty]
  have hP : cfg.Pfun = deriv cfg.i (toReal cfg.f) := by
    funext x
    simp only [Config.Pfun, param, hlift, hu, mul_one, Config.deriv1]
  rw [Config.hval, hP, rel_deriv_eq_nbr]

/-- The configuration uses the fewest indices in its equations among all optimal pairs with the
same number of equations. -/
def MinEq (cfg : Config k) : Prop :=
  ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (g : (κ → ℤˣ) → ℤˣ) (j : κ), IsOpt cfg g j →
    eqCount (supp (deriv j (toReal g))) = cfg.cval →
    (eqIdx cfg.derivSupp).card ≤ (eqIdx (supp (deriv j (toReal g)))).card

/-- Among the optimal configurations there is one whose equations use the fewest indices. -/
theorem exists_config_minEq (k : ℕ) : ∃ cfg : Config k, MinEq cfg := by
  classical
  obtain ⟨cfg₀⟩ := nonempty_config k
  let Q : ℕ → Prop := fun m => ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
    (g : (κ → ℤˣ) → ℤˣ) (j : κ), IsOpt cfg₀ g j ∧
      eqCount (supp (deriv j (toReal g))) = cfg₀.cval ∧
      (eqIdx (supp (deriv j (toReal g)))).card = m
  have hQ : ∃ m, Q m := ⟨_, Fin cfg₀.n, inferInstance, inferInstance, cfg₀.f, cfg₀.i,
    isOpt_self cfg₀, rfl, rfl⟩
  obtain ⟨κ, _, _, g, j, hopt, hc, hm⟩ := Nat.find_spec hQ
  have hinfl := hopt.infl_eq
  have hrel := hopt.card_rel_eq
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  let cfg : Config k :=
    { n := Fintype.card κ
      f := comap e g
      i := e j
      deg := hopt.1.comap e
      card_rel := (card_relSet_comap e g).trans hopt.2.1
      irel := mem_relSet.mpr ((isRel_comap e g j).mpr (mem_relSet.mp hopt.2.2.1))
      min_infl := by
        intro κ' _ _ g' j' hg' hcard' hj'
        rw [infl_comap, hinfl]
        exact cfg₀.min_infl g' j' hg' hcard' hj'
      min_relDeriv := by
        intro κ' _ _ g' j' hg' hcard' hj' hle
        rw [infl_comap, hinfl] at hle
        rw [card_rel_deriv_comap, hrel]
        exact cfg₀.min_relDeriv g' j' hg' hcard' hj' hle
      max_c := by
        intro κ' _ _ g' j' hg' hcard' hj' hle hle'
        rw [infl_comap, hinfl] at hle
        rw [card_rel_deriv_comap, hrel] at hle'
        rw [eqCount_supp_deriv_comap, hc]
        exact cfg₀.max_c g' j' hg' hcard' hj' hle hle' }
  have hinfl' : infl cfg.f cfg.i = infl cfg₀.f cfg₀.i := (infl_comap e g j).trans hinfl
  have hrel' : (rel (deriv cfg.i (toReal cfg.f))).card =
      (rel (deriv cfg₀.i (toReal cfg₀.f))).card :=
    (card_rel_deriv_comap e g j).trans hrel
  have hc' : cfg.cval = cfg₀.cval := (eqCount_supp_deriv_comap e g j).trans hc
  refine ⟨cfg, ?_⟩
  intro κ' _ _ g' j' hopt' hc''
  have h1 : (eqIdx cfg.derivSupp).card = Nat.find hQ := by
    rw [← hm]
    show (eqIdx (supp (deriv (e j) (toReal (comap e g))))).card = _
    rw [deriv_toReal_comap]
    exact card_eqIdx_supp_comp_equiv e _
  rw [h1]
  refine Nat.find_min' hQ ⟨κ', inferInstance, inferInstance, g', j', ?_, hc''.trans hc', rfl⟩
  exact ⟨hopt'.1, hopt'.2.1, hopt'.2.2.1, hopt'.2.2.2.1.trans hinfl'.le,
    hopt'.2.2.2.2.trans hrel'.le⟩

/-- **The derivatives are copies.** For a configuration whose equations use the fewest indices,
every optimal pair with the same number of equations has at most `h` relevant variables of its
derivative outside the indices of its equations. -/
lemma card_rel_sdiff_eqIdx_le (hmin : MinEq cfg) (hg : IsOpt cfg g j)
    (heq : eqCount (supp (deriv j (toReal g))) = cfg.cval) :
    (rel (deriv j (toReal g)) \ eqIdx (supp (deriv j (toReal g)))).card ≤ cfg.hval := by
  have hne : (supp (deriv j (toReal g))).Nonempty := by
    obtain ⟨x, hx⟩ := (isRel_iff_exists_deriv g j).mp (mem_relSet.mp hg.2.2.1)
    exact ⟨x, mem_supp.mpr hx⟩
  have h1 := card_sdiff_add_card_eq_card (eqIdx_subset_rel hne)
  have h2 := hmin g j hg heq
  have h3 := hg.card_rel_eq
  have h4 : (rel cfg.deriv1).card ≤
      (rel cfg.deriv1 \ eqIdx cfg.Aset).card + (eqIdx cfg.Aset).card := by
    calc (rel cfg.deriv1).card ≤ (rel cfg.deriv1 \ eqIdx cfg.Aset ∪ eqIdx cfg.Aset).card := by
          refine card_le_card fun y hy => ?_
          by_cases hyE : y ∈ eqIdx cfg.Aset
          · exact mem_union_right _ hyE
          · exact mem_union_left _ (mem_sdiff.mpr ⟨hy, hyE⟩)
      _ ≤ _ := card_union_le _ _
  have h4' : (eqIdx cfg.Aset).card = (eqIdx cfg.derivSupp).card := by
    rw [Config.Aset, eqIdx_hull cfg.derivSupp_nonempty]
  have h5 : (rel cfg.deriv1 \ eqIdx cfg.Aset).card ≤ cfg.hval := by
    refine card_le_card (rel_sdiff_eqIdx_subset_rel_param cfg.isFlat_Aset fun x hx => ?_)
    by_contra hne'
    exact hx (cfg.derivSupp_subset_Aset (mem_supp.mpr hne'))
  have h6 : (rel cfg.deriv1).card = (rel (deriv cfg.i (toReal cfg.f))).card := rfl
  omega

end Opt

section Part

variable {κ : Type} [Fintype κ] [DecidableEq κ]

lemma mem_flat_of_agree {A : Finset (κ → ℤˣ)} (hA : IsFlat A) {x x' : κ → ℤˣ} (hx : x ∈ A)
    (h : ∀ l ∈ eqIdx A, x' l = x l) : x' ∈ A := by
  rw [← hA.2, mem_hull]
  intro p q hpq z hz
  by_cases hpq' : p = q
  · subst hpq'
    rw [Int.units_mul_self, Int.units_mul_self]
  · rw [h p (mem_eqIdx.mpr ⟨q, Ne.symm hpq', hpq⟩), h q (mem_eqIdx.mpr ⟨p, hpq', hpq.symm⟩)]
    exact hpq x hx z hz

lemma glue_update_of_notMem {H : Finset κ} {y : κ} (hy : y ∉ H) (a x : κ → ℤˣ) (v : ℤˣ) :
    glue H a (Function.update x y v) = Function.update (glue H a x) y v := by
  funext l
  by_cases hl : l = y
  · subst hl
    simp [glue, hy]
  · simp [glue, Function.update_of_ne hl]

/-- A coefficient of a monomial containing `y` vanishes on a flat (with equations in the fixed
coordinates) on which `D_y f` vanishes. -/
lemma secCoef_eq_zero_of_vanish (g : (κ → ℤˣ) → ℤˣ) {H : Finset κ} {A : Finset (κ → ℤˣ)}
    (hA : IsFlat A) (hAH : eqIdx A ⊆ H) {y : κ} (hyH : y ∉ H)
    (hvan : ∀ x ∈ A, deriv y (toReal g) x = 0) {T : Finset κ} (hyT : y ∈ T) {a : κ → ℤˣ}
    (ha : a ∈ A) : secCoef g H T a = 0 := by
  have hD : deriv y (toReal (sect g H a)) = fun _ => 0 := by
    funext z
    have hz : glue H a z ∈ A := mem_flat_of_agree hA ha fun l hl => glue_eqOn H a z l (hAH hl)
    have := hvan _ hz
    simp only [deriv, toReal_sect, glue_update_of_notMem hyH] at this ⊢
    exact this
  rw [secCoef, ← fourier_deriv_erase y _ hyT, hD, fourier_zero]

variable {f : (κ → ℤˣ) → ℤˣ} {c m : ℕ}

/-- The column degree `d_y = max |F \ Z|` over the rows `F ∋ y` of the spectrum support. -/
noncomputable def colDeg (f : (κ → ℤˣ) → ℤˣ) (Z : Finset κ) (y : κ) : ℕ :=
  (univ.filter fun F : Finset κ => y ∈ F ∧ fourier (toReal f) F ≠ 0).sup fun F => (F \ Z).card

/-- The number `t_y` of sets of the partition on which `f` depends on `y`. -/
noncomputable def depCount (P : Partition f c m) (y : κ) : ℕ :=
  (univ.filter fun j => ∃ x ∈ P.A j, deriv y (toReal f) x ≠ 0).card

lemma exists_row (f : (κ → ℤˣ) → ℤˣ) (Z : Finset κ) {y : κ} (hy : y ∈ relSet f) :
    ∃ F, y ∈ F ∧ fourier (toReal f) F ≠ 0 ∧ colDeg f Z y = (F \ Z).card := by
  set 𝓕 := univ.filter fun F : Finset κ => y ∈ F ∧ fourier (toReal f) F ≠ 0 with h𝓕
  have hne : 𝓕.Nonempty := by
    obtain ⟨F, hyF, hF⟩ := (isRel_iff_fourier f y).mp (mem_relSet.mp hy)
    exact ⟨F, mem_filter.mpr ⟨mem_univ _, hyF, hF⟩⟩
  obtain ⟨F, hF, hFmax⟩ := exists_max_image 𝓕 (fun F => (F \ Z).card) hne
  obtain ⟨-, hyF, hfF⟩ := mem_filter.mp hF
  exact ⟨F, hyF, hfF, le_antisymm (Finset.sup_le fun G hG => hFmax G hG)
    (le_sup (f := fun F => (F \ Z).card) hF)⟩

lemma le_colDeg {Z F : Finset κ} {y : κ} (hyF : y ∈ F) (hF : fourier (toReal f) F ≠ 0) :
    (F \ Z).card ≤ colDeg f Z y :=
  le_sup (f := fun F => (F \ Z).card) (mem_filter.mpr ⟨mem_univ _, hyF, hF⟩)

lemma one_le_colDeg {Z : Finset κ} {y : κ} (hy : y ∈ relSet f) (hyZ : y ∉ Z) :
    1 ≤ colDeg f Z y := by
  obtain ⟨F, hyF, hF, -⟩ := exists_row f Z hy
  exact (card_pos.mpr ⟨y, mem_sdiff.mpr ⟨hyF, hyZ⟩⟩).trans_le (le_colDeg hyF hF)

/-- Counting the ones of the columns by rows: `∑_{y ∈ C} Inf_y / d_y ≤ 1`. -/
lemma sum_infl_div_colDeg_le (Z C : Finset κ) (hC : ∀ y ∈ C, y ∉ Z) :
    ∑ y ∈ C, infl f y / (colDeg f Z y : ℝ) ≤ 1 := by
  calc ∑ y ∈ C, infl f y / (colDeg f Z y : ℝ)
      = ∑ y ∈ C, ∑ F, (if y ∈ F then fourier (toReal f) F ^ 2 / (colDeg f Z y : ℝ) else 0) := by
        refine sum_congr rfl fun y _ => ?_
        rw [infl_eq_sum_fourier, sum_div, sum_filter]
    _ = ∑ F, ∑ y ∈ C, (if y ∈ F then fourier (toReal f) F ^ 2 / (colDeg f Z y : ℝ) else 0) :=
        sum_comm
    _ ≤ ∑ F, fourier (toReal f) F ^ 2 := sum_le_sum fun F _ => ?_
    _ = 1 := sum_sq_fourier_toReal f
  rw [← sum_filter]
  by_cases hF : fourier (toReal f) F = 0
  · rw [hF]
    simp
  set Q := C.filter fun y => y ∈ F with hQ
  have hQF : Q ⊆ F \ Z := fun y hy => by
    obtain ⟨hyC, hyF⟩ := mem_filter.mp hy
    exact mem_sdiff.mpr ⟨hyF, hC y hyC⟩
  rcases Q.eq_empty_or_nonempty with hQe | hQne
  · rw [hQe, sum_empty]
    positivity
  have hQpos : (0 : ℝ) < Q.card := by exact_mod_cast card_pos.mpr hQne
  calc ∑ y ∈ Q, fourier (toReal f) F ^ 2 / (colDeg f Z y : ℝ)
      ≤ ∑ y ∈ Q, fourier (toReal f) F ^ 2 / (Q.card : ℝ) := by
        refine sum_le_sum fun y hy => ?_
        refine div_le_div_of_nonneg_left (sq_nonneg _) hQpos ?_
        exact_mod_cast (card_le_card hQF).trans (le_colDeg (mem_filter.mp hy).2 hF)
    _ = fourier (toReal f) F ^ 2 := by
        rw [sum_const, nsmul_eq_mul]
        field_simp

lemma card_A_mul (P : Partition f c m) (j : Fin m) :
    (P.A j).card * 2 ^ c = 2 ^ Fintype.card κ := by
  have hne : (supp (deriv (P.idx j) (toReal f))).Nonempty := by
    obtain ⟨x, hx⟩ := (isRel_iff_exists_deriv f (P.idx j)).mp (mem_relSet.mp (P.idx_rel j))
    exact ⟨x, mem_supp.mpr hx⟩
  have h := card_hull_mul hne
  rw [← eqCount_hull hne, ← P.eq_hull j, P.eqCount_eq j] at h
  exact h

lemma eqIdx_subset_Z (P : Partition f c m) (j : Fin m) : eqIdx (P.A j) ⊆ P.Z :=
  subset_biUnion_of_mem (fun j => eqIdx (P.A j)) (mem_univ j)

/-- **The column bound** `2^{d_y - d} ≤ t_y / m`, from Lemma 2 applied to the coefficient of a
row realizing `d_y`. -/
lemma colDeg_bound (P : Partition f c m) {d : ℕ} (hdeg : DegLE (toReal f) d) {y : κ}
    (hy : y ∈ relSet f) (hyZ : y ∉ P.Z) :
    2 ^ colDeg f P.Z y * 2 ^ c ≤ 2 ^ d * depCount P y := by
  obtain ⟨F, hyF, hfF, hdd⟩ := exists_row f P.Z hy
  set T := F \ P.Z with hT
  have hyT : y ∈ T := mem_sdiff.mpr ⟨hyF, hyZ⟩
  have hTd : T.card ≤ d :=
    (card_le_card sdiff_subset).trans (not_lt.mp fun h => hfF (hdeg F h))
  have hcoef : fourier (secCoef f P.Z T) (F ∩ P.Z) ≠ 0 := by
    rw [hT, fourier_secCoef]
    exact hfF
  obtain ⟨x₀, hx₀⟩ := exists_ne_zero_of_fourier_ne_zero hcoef
  have h1 := card_support_ge (degLE_secCoef f hdeg P.Z T) hx₀
  set J := univ.filter fun j => ∃ x ∈ P.A j, deriv y (toReal f) x ≠ 0 with hJ
  have hsub : (univ.filter fun x => secCoef f P.Z T x ≠ 0) ⊆ J.biUnion P.A := by
    intro x hx
    obtain ⟨j, hj⟩ := P.cover x
    refine mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, ?_⟩, hj⟩
    by_contra hcon
    push Not at hcon
    exact (mem_filter.mp hx).2
      (secCoef_eq_zero_of_vanish f (P.flat j) (eqIdx_subset_Z P j) hyZ hcon hyT hj)
  have h2 := (card_le_card hsub).trans card_biUnion_le
  have h3 : (∑ j ∈ J, (P.A j).card) * 2 ^ c = depCount P y * 2 ^ Fintype.card κ := by
    rw [sum_mul, sum_congr rfl fun j _ => card_A_mul P j, sum_const, smul_eq_mul]
    rfl
  have h4 : 2 ^ c * 2 ^ Fintype.card κ ≤ 2 ^ (d - T.card) * depCount P y * 2 ^ Fintype.card κ := by
    calc 2 ^ c * 2 ^ Fintype.card κ = 2 ^ Fintype.card κ * 2 ^ c := mul_comm _ _
      _ ≤ 2 ^ (d - T.card) * (univ.filter fun x => secCoef f P.Z T x ≠ 0).card * 2 ^ c :=
          Nat.mul_le_mul_right _ h1
      _ ≤ 2 ^ (d - T.card) * (∑ j ∈ J, (P.A j).card) * 2 ^ c := by gcongr
      _ = 2 ^ (d - T.card) * depCount P y * 2 ^ Fintype.card κ := by rw [mul_assoc, h3, mul_assoc]
  have h5 : 2 ^ c ≤ 2 ^ (d - T.card) * depCount P y :=
    Nat.le_of_mul_le_mul_right h4 (by positivity)
  rw [hdd]
  calc 2 ^ T.card * 2 ^ c ≤ 2 ^ T.card * (2 ^ (d - T.card) * depCount P y) :=
        Nat.mul_le_mul_left _ h5
    _ = 2 ^ d * depCount P y := by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hTd]

/-! ### Fixing a larger set of coordinates -/

lemma glue_glue_of_subset {H J : Finset κ} (hHJ : H ⊆ J) (a b x : κ → ℤˣ) :
    glue H a (glue J b x) = glue J (glue H a b) x := by
  funext l
  by_cases hlH : l ∈ H
  · simp [glue, hlH, hHJ hlH]
  · by_cases hlJ : l ∈ J
    · simp [glue, hlH, hlJ]
    · simp [glue, hlH, hlJ]

lemma sum_glue_pair (H : Finset κ) (W : (κ → ℤˣ) → ℝ) :
    ∑ a, ∑ b, W (glue H a b) = 2 ^ Fintype.card κ * ∑ a, W a := by
  have hinv1 : ∀ a b : κ → ℤˣ, glue H (glue H a b) (glue H b a) = a := fun a b => by
    funext l
    by_cases hl : l ∈ H <;> simp [glue, hl]
  have hinv2 : ∀ a b : κ → ℤˣ, glue H (glue H b a) (glue H a b) = b := fun a b => by
    funext l
    by_cases hl : l ∈ H <;> simp [glue, hl]
  let e : (κ → ℤˣ) × (κ → ℤˣ) ≃ (κ → ℤˣ) × (κ → ℤˣ) :=
    { toFun := fun p => (glue H p.1 p.2, glue H p.2 p.1)
      invFun := fun p => (glue H p.1 p.2, glue H p.2 p.1)
      left_inv := fun p => Prod.ext (hinv1 p.1 p.2) (hinv2 p.1 p.2)
      right_inv := fun p => Prod.ext (hinv1 p.1 p.2) (hinv2 p.1 p.2) }
  have h : ∑ p : (κ → ℤˣ) × (κ → ℤˣ), W (glue H p.1 p.2) =
      ∑ p : (κ → ℤˣ) × (κ → ℤˣ), W p.1 :=
    Fintype.sum_equiv e _ _ fun p => rfl
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only at h
  rw [h, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_const, card_univ, card_cube, nsmul_eq_mul]
  push_cast
  ring

/-- **Restriction monotonicity (6)** for nested sets of fixed coordinates. -/
theorem sum_weight_sect_mono (f : (κ → ℤˣ) → ℤˣ) {H J : Finset κ} (hHJ : H ⊆ J) {y : κ}
    (hyJ : y ∉ J) :
    ∑ a, weight (toReal (sect f H a)) y ≤ ∑ a, weight (toReal (sect f J a)) y := by
  have h1 : ∀ a, weight (toReal (sect f H a)) y * 2 ^ Fintype.card κ ≤
      ∑ b, weight (toReal (sect f J (glue H a b))) y := by
    intro a
    have he : ∀ b, (fun x => toReal (sect f H a) (glue J b x)) =
        toReal (sect f J (glue H a b)) := fun b => by
      funext x
      rw [toReal_sect, toReal_sect]
      simp only
      rw [glue_glue_of_subset hHJ]
    have := weight_le_avg_restrict (toReal (sect f H a)) J hyJ
    simp only [he] at this
    exact this
  have h2 := sum_le_sum fun a (_ : a ∈ (univ : Finset (κ → ℤˣ))) => h1 a
  rw [← sum_mul, sum_glue_pair H (fun z => weight (toReal (sect f J z)) y), mul_comm] at h2
  exact le_of_mul_le_mul_left h2 two_pow_card_pos

lemma fourier_const_of_nonempty (c : ℝ) {U : Finset κ} (hU : U.Nonempty) :
    fourier (fun _ : κ → ℤˣ => c) U = 0 := by
  have : (fun _ : κ → ℤˣ => c) = fun x => c * chi ∅ x := funext fun x => by
    rw [chi_empty, mul_one]
  rw [this, fourier_const_mul, fourier_chi, ite_eq_right, mul_zero]
  intro h
  rw [← h] at hU
  exact not_nonempty_empty hU

lemma weight_const (c : ℝ) (y : κ) : weight (fun _ : κ → ℤˣ => c) y = 0 := by
  apply weight_of_not_occurs
  rintro ⟨U, hyU, hU⟩
  exact hU (fourier_const_of_nonempty c ⟨y, hyU⟩)

/-- On an active point, a section fixing `{i} ∪ R(D_i f)` is constant. -/
lemma toReal_sect_const {f : (κ → ℤˣ) → ℤˣ} {i : κ} {J : Finset κ}
    (hJ : insert i (nbr f i) ⊆ J) {a : κ → ℤˣ} (ha : deriv i (toReal f) a ≠ 0) (x : κ → ℤˣ) :
    toReal (sect f J a) x = toReal f a := by
  have hiJ : i ∈ J := hJ (mem_insert_self i _)
  have hder : deriv i (toReal f) (glue J a x) = deriv i (toReal f) a :=
    deriv_eq_of_eqOn_nbr f i (fun l hl => glue_eqOn J a x l (hJ (mem_insert_of_mem hl)))
  have hne : deriv i (toReal f) (glue J a x) ≠ 0 := by
    rw [hder]
    exact ha
  rw [toReal_sect]
  simp only
  rw [toReal_eq_of_deriv f i _ hne, hder, glue_eqOn J a x i hiJ, toReal_eq_of_deriv f i a ha]

/-- Every section fixing `{i} ∪ R(D_i f)` has degree at most `k = d - 1`. -/
lemma degLE_sect_of_subset (f : (κ → ℤˣ) → ℤˣ) {k : ℕ} (hf : DegLE (toReal f) (k + 1))
    {i : κ} {J : Finset κ} (hJ : insert i (nbr f i) ⊆ J) {a₀ : κ → ℤˣ}
    (ha₀ : deriv i (toReal f) a₀ ≠ 0) (a : κ → ℤˣ) : DegLE (toReal (sect f J a)) k := by
  intro U hU
  by_cases hU' : k + 1 < U.card
  · rw [toReal_sect, fourier_comp_glue]
    refine sum_eq_zero fun S hS => ?_
    simp only [mem_filter, mem_univ, true_and] at hS
    have : U.card ≤ S.card := by
      rw [← hS]
      exact card_le_card sdiff_subset
    rw [hf S (by omega), zero_mul]
  · have hUd : U.card = k + 1 := by omega
    by_cases hUJ : Disjoint U J
    · rw [fourier_sect_top f hf J a hUd hUJ]
      have h0 := fourier_sect_top f hf J a₀ hUd hUJ
      have hconst : toReal (sect f J a₀) = fun _ => toReal f a₀ :=
        funext (toReal_sect_const hJ ha₀)
      rw [hconst, fourier_const_of_nonempty _ (card_pos.mp (by omega))] at h0
      exact h0.symm
    · rw [toReal_sect, fourier_comp_glue]
      refine sum_eq_zero fun S hS => ?_
      exfalso
      simp only [mem_filter, mem_univ, true_and] at hS
      apply hUJ
      rw [← hS]
      exact sdiff_disjoint

end Part

section Count

variable {k : ℕ} {cfg : Config k} {κ : Type} [Fintype κ] [DecidableEq κ] {f : (κ → ℤˣ) → ℤˣ}

/-- **The weight after fixing `Z ∪ D ∪ {i_1, …, i_m}`.** Each remaining variable gives at least
`5/4` by Lemma 6 and (6), while on the `m` disjoint sets `{D_{i_j} f ≠ 0}` of total measure
`2^{-s} r` the restriction is constant. -/
theorem count_D (hS : Setting k) (P : Partition f cfg.cval (2 ^ cfg.cval))
    (hfdeg : DegLE (toReal f) (k + 1)) (hfcard : (relSet f).card = R (k + 1))
    (hinfl : ∀ j, infl f (P.idx j) = infl cfg.f cfg.i)
    (hrel : ∀ j, (rel (deriv (P.idx j) (toReal f))).card =
      (rel (deriv cfg.i (toReal cfg.f))).card) :
    5 * ((R (k + 1) : ℝ) + 2 -
        ((univ.biUnion fun j => rel (deriv (P.idx j) (toReal f))) \ P.Z).card -
        3 * 2 ^ cfg.cval) ≤ 8 * R k * (1 - cfg.rval / 2 ^ cfg.sval) := by
  set D := (univ.biUnion fun j => rel (deriv (P.idx j) (toReal f))) \ P.Z with hD
  set J := P.Z ∪ D ∪ univ.image P.idx with hJ
  set Y := relSet f \ J with hY
  have hpos : (0 : ℝ) < 2 ^ Fintype.card κ := two_pow_card_pos
  have hopt : ∀ l, IsOpt cfg f (P.idx l) := fun l =>
    ⟨hfdeg, hfcard, P.idx_rel l, (hinfl l).le, (hrel l).le⟩
  have hsuppne : ∀ l, (supp (deriv (P.idx l) (toReal f))).Nonempty := fun l => by
    obtain ⟨x, hx⟩ := (isRel_iff_exists_deriv f (P.idx l)).mp (mem_relSet.mp (P.idx_rel l))
    exact ⟨x, mem_supp.mpr hx⟩
  have heq : ∀ l, eqCount (supp (deriv (P.idx l) (toReal f))) = cfg.cval := fun l => by
    rw [← eqCount_hull (hsuppne l), ← P.eq_hull l, P.eqCount_eq l]
  have hnbrJ : ∀ l, insert (P.idx l) (nbr f (P.idx l)) ⊆ J := by
    intro l y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact mem_union_right _ (mem_image_of_mem _ (mem_univ l))
    · rw [← rel_deriv_eq_nbr] at hy
      by_cases hyZ : y ∈ P.Z
      · exact mem_union_left _ (mem_union_left _ hyZ)
      · exact mem_union_left _ (mem_union_right _
          (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨l, mem_univ _, hy⟩, hyZ⟩))
  -- every remaining variable gives at least `5/4`
  have hlow : ∀ y ∈ Y, 5 * (2 : ℝ) ^ Fintype.card κ ≤
      4 * ∑ a : κ → ℤˣ, 2 ^ (k + 1) * weight (toReal (sect f J a)) y := by
    intro y hy
    obtain ⟨hyrel, hyJ⟩ := mem_sdiff.mp hy
    obtain ⟨x, hx⟩ := (isRel_iff_exists_deriv f y).mp (mem_relSet.mp hyrel)
    obtain ⟨l, hxl⟩ := P.cover x
    have hyext : y ∈ exterior f (P.idx l) := mem_sdiff.mpr ⟨hyrel, fun h => hyJ (hnbrJ l h)⟩
    have hyA : ∃ x ∈ hull (supp (deriv (P.idx l) (toReal f))), deriv y (toReal f) x ≠ 0 :=
      ⟨x, P.eq_hull l ▸ hxl, hx⟩
    have h1 := weight_bound hS (hopt l) (heq l) hyext hyA
    have h2 := sum_weight_sect_mono f ((subset_insert _ _).trans (hnbrJ l)) hyJ
    rw [← mul_sum] at h1 ⊢
    have h3 : (0 : ℝ) ≤ 2 ^ (k + 1) := by positivity
    linarith [mul_le_mul_of_nonneg_left h2 h3]
  -- every point gives at most `R_k / 2^k`, and nothing on the active points
  set U := univ.biUnion fun l => supp (deriv (P.idx l) (toReal f)) with hU
  have l₀ : Fin (2 ^ cfg.cval) := ⟨0, by positivity⟩
  obtain ⟨a₀, ha₀⟩ := hsuppne l₀
  have hup : ∀ a : κ → ℤˣ, ∑ y ∈ Y, weight (toReal (sect f J a)) y ≤
      (R k : ℝ) / 2 ^ k - (R k : ℝ) / 2 ^ k * (if a ∈ U then 1 else 0) := by
    intro a
    by_cases ha : a ∈ U
    · rw [ite_eq_left ha, mul_one, sub_self]
      obtain ⟨l, -, hal⟩ := mem_biUnion.mp ha
      have hc : toReal (sect f J a) = fun _ => toReal f a :=
        funext (toReal_sect_const (hnbrJ l) (mem_supp.mp hal))
      refine le_of_eq (sum_eq_zero fun y _ => ?_)
      rw [hc, weight_const]
    · rw [ite_eq_right ha, mul_zero, sub_zero]
      refine le_trans ?_
        (potential_le_R _ (degLE_sect_of_subset f hfdeg (hnbrJ l₀) (mem_supp.mp ha₀) a))
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => weight_nonneg _ y
  have hUcard : (U.card : ℝ) = cfg.rval / 2 ^ cfg.sval * 2 ^ Fintype.card κ := by
    have hdisj : ∀ l ∈ (univ : Finset (Fin (2 ^ cfg.cval))), ∀ l' ∈ univ, l ≠ l' →
        Disjoint (supp (deriv (P.idx l) (toReal f))) (supp (deriv (P.idx l') (toReal f))) := by
      intro l _ l' _ hll'
      refine (P.pairwiseDisjoint l l' hll').mono ?_ ?_
      · rw [P.eq_hull l]
        exact subset_hull _
      · rw [P.eq_hull l']
        exact subset_hull _
    have hl : ∀ l, ((supp (deriv (P.idx l) (toReal f))).card : ℝ) =
        infl cfg.f cfg.i * 2 ^ Fintype.card κ := by
      intro l
      rw [← hinfl l, infl]
      field_simp
    rw [hU, card_biUnion hdisj]
    push_cast
    rw [sum_congr rfl fun l _ => hl l, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Config.rval]
    have hks : (2 : ℝ) ^ k = 2 ^ cfg.cval * 2 ^ cfg.sval := by
      rw [← pow_add, cfg.cval_add_sval]
    rw [hks]
    push_cast
    field_simp
  have hsumY : (Y.card : ℝ) * (5 * 2 ^ Fintype.card κ) ≤
      4 * ∑ y ∈ Y, ∑ a : κ → ℤˣ, 2 ^ (k + 1) * weight (toReal (sect f J a)) y := by
    rw [mul_sum, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun y hy => hlow y hy
  have hsumA : ∑ y ∈ Y, ∑ a : κ → ℤˣ, (2 : ℝ) ^ (k + 1) * weight (toReal (sect f J a)) y ≤
      2 ^ (k + 1) * ((R k : ℝ) / 2 ^ k * 2 ^ Fintype.card κ - (R k : ℝ) / 2 ^ k * U.card) := by
    rw [sum_comm]
    simp_rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (sum_le_sum fun a _ => hup a).trans (le_of_eq ?_)
    rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, card_cube, nsmul_eq_mul, sum_ite_mem,
      univ_inter, sum_const, nsmul_eq_mul, mul_one]
    push_cast
    ring
  have hk2 : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by
    rw [pow_succ]
    ring
  have hpk : (0 : ℝ) < 2 ^ k := by positivity
  have hmain : (Y.card : ℝ) * (5 * 2 ^ Fintype.card κ) ≤
      8 * R k * (1 - cfg.rval / 2 ^ cfg.sval) * 2 ^ Fintype.card κ := by
    refine hsumY.trans ((mul_le_mul_of_nonneg_left hsumA (by norm_num)).trans (le_of_eq ?_))
    rw [hUcard, hk2]
    field_simp
    ring
  have h5 : (Y.card : ℝ) * 5 ≤ 8 * R k * (1 - cfg.rval / 2 ^ cfg.sval) := by
    have : (Y.card : ℝ) * 5 * 2 ^ Fintype.card κ ≤
        8 * R k * (1 - cfg.rval / 2 ^ cfg.sval) * 2 ^ Fintype.card κ := by
      linarith [hmain]
    exact le_of_mul_le_mul_right this hpos
  -- the number of remaining variables
  have hYcard : (R (k + 1) : ℝ) + 2 - D.card - 3 * 2 ^ cfg.cval ≤ Y.card := by
    have hZ : P.Z.card ≤ 2 * (2 ^ cfg.cval - 1) := P.card_Z_le
    have hJc : J.card ≤ P.Z.card + D.card + 2 ^ cfg.cval := by
      have h1 := card_union_le P.Z D
      have h2 : (univ.image P.idx).card ≤ 2 ^ cfg.cval :=
        card_image_le.trans (by simp)
      have h3 : J.card ≤ (P.Z ∪ D).card + (univ.image P.idx).card :=
        card_union_le (P.Z ∪ D) (univ.image P.idx)
      omega
    have hYc : (relSet f).card ≤ Y.card + J.card := by
      calc (relSet f).card ≤ (relSet f \ J ∪ J).card := by
            refine card_le_card fun y hy => ?_
            by_cases hyJ : y ∈ J
            · exact mem_union_right _ hyJ
            · exact mem_union_left _ (mem_sdiff.mpr ⟨hy, hyJ⟩)
        _ ≤ Y.card + J.card := card_union_le _ _
    rw [hfcard] at hYc
    have h1 : 1 ≤ 2 ^ cfg.cval := Nat.one_le_two_pow
    have h2 : R (k + 1) + 2 + 2 ≤ Y.card + D.card + 3 * 2 ^ cfg.cval + 2 := by omega
    have h3 : ((R (k + 1) + 2 + 2 : ℕ) : ℝ) ≤ (Y.card + D.card + 3 * 2 ^ cfg.cval + 2 : ℕ) := by
      exact_mod_cast h2
    push_cast at h3
    linarith
  linarith

/-- **(6)**: a relevant variable of a function of degree at most `d` has weight at least
`2^{-d}`. -/
lemma weight_ge_of_mem_relSet {g : (κ → ℤˣ) → ℤˣ} {d : ℕ} (hg : DegLE (toReal g) d) {a : κ}
    (ha : a ∈ relSet g) : (1 / 2 : ℝ) ^ d ≤ weight (toReal g) a := by
  rw [weight_of_occurs ((occurs_toReal_iff g a).mpr ha)]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (localDeg_le_of_degLE hg a)

/-- **The weight after fixing `i_j` and `R(D_{i_j} f)`.** Every remaining variable gives at least
`1` by (6), and each one on which `f` depends in `A_j` gives at least `5/4` by Lemma 6. -/
theorem count_one (hS : Setting k) (P : Partition f cfg.cval (2 ^ cfg.cval))
    (hfdeg : DegLE (toReal f) (k + 1)) (hfcard : (relSet f).card = R (k + 1))
    (hinfl : ∀ j, infl f (P.idx j) = infl cfg.f cfg.i)
    (hrel : ∀ j, (rel (deriv (P.idx j) (toReal f))).card =
      (rel (deriv cfg.i (toReal cfg.f))).card) (l : Fin (2 ^ cfg.cval)) :
    (((exterior f (P.idx l)).filter fun y => ∃ x ∈ P.A l, deriv y (toReal f) x ≠ 0).card : ℝ) ≤
      4 * (2 * R k * (1 - cfg.rval / 2 ^ k) -
        (R (k + 1) - 1 - (rel (deriv cfg.i (toReal cfg.f))).card)) := by
  set H := insert (P.idx l) (nbr f (P.idx l)) with hH
  set E := (exterior f (P.idx l)).filter fun y => ∃ x ∈ P.A l, deriv y (toReal f) x ≠ 0
    with hE
  set F := (exterior f (P.idx l)).filter fun y => ¬ ∃ x ∈ P.A l, deriv y (toReal f) x ≠ 0
    with hF
  have hpos : (0 : ℝ) < 2 ^ Fintype.card κ := two_pow_card_pos
  have hopt : IsOpt cfg f (P.idx l) := ⟨hfdeg, hfcard, P.idx_rel l, (hinfl l).le, (hrel l).le⟩
  have hsuppne : (supp (deriv (P.idx l) (toReal f))).Nonempty := by
    obtain ⟨x, hx⟩ := (isRel_iff_exists_deriv f (P.idx l)).mp (mem_relSet.mp (P.idx_rel l))
    exact ⟨x, mem_supp.mpr hx⟩
  have heq : eqCount (supp (deriv (P.idx l) (toReal f))) = cfg.cval := by
    rw [← eqCount_hull hsuppne, ← P.eq_hull l, P.eqCount_eq l]
  obtain ⟨a₀, ha₀⟩ := hsuppne
  have hext : ((exterior f (P.idx l)).card : ℝ) =
      R (k + 1) - 1 - (rel (deriv cfg.i (toReal cfg.f))).card := by
    have := card_exterior f (P.idx_rel l)
    rw [hfcard, ← rel_deriv_eq_nbr, hrel l] at this
    have h' : ((exterior f (P.idx l)).card : ℝ) + (rel (deriv cfg.i (toReal cfg.f))).card + 1 =
        R (k + 1) := by
      exact_mod_cast this
    linarith
  -- every remaining variable gives at least `1`
  have hlow1 : ∀ y ∈ exterior f (P.idx l), (2 : ℝ) ^ Fintype.card κ ≤
      ∑ a : κ → ℤˣ, 2 ^ (k + 1) * weight (toReal (sect f H a)) y := by
    intro y hy
    have hyH : y ∉ H := (mem_sdiff.mp hy).2
    have h1 := weight_le_avg_restrict (toReal f) H hyH
    have h2 := weight_ge_of_mem_relSet hfdeg (mem_sdiff.mp hy).1
    have h3 : (1 / 2 : ℝ) ^ (k + 1) * 2 ^ Fintype.card κ ≤
        ∑ a, weight (toReal (sect f H a)) y :=
      le_trans (mul_le_mul_of_nonneg_right h2 hpos.le) h1
    have h4 : (2 : ℝ) ^ (k + 1) * (1 / 2) ^ (k + 1) = 1 := by
      rw [← mul_pow]
      norm_num
    rw [← mul_sum]
    have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 ^ (k + 1))
    calc (2 : ℝ) ^ Fintype.card κ
        = 2 ^ (k + 1) * ((1 / 2) ^ (k + 1) * 2 ^ Fintype.card κ) := by
          rw [← mul_assoc, h4, one_mul]
      _ ≤ _ := h5
  -- and those on which `f` depends in `A_j` give at least `5/4`
  have hlow2 : ∀ y ∈ E, 5 * (2 : ℝ) ^ Fintype.card κ ≤
      4 * ∑ a : κ → ℤˣ, 2 ^ (k + 1) * weight (toReal (sect f H a)) y := by
    intro y hy
    obtain ⟨hyext, x, hxA, hx⟩ := mem_filter.mp hy
    have h1 := weight_bound hS hopt heq hyext ⟨x, P.eq_hull l ▸ hxA, hx⟩
    have h2 := sum_weight_sect_mono f (subset_insert (P.idx l) (nbr f (P.idx l)))
      (mem_sdiff.mp hyext).2
    rw [← mul_sum] at h1 ⊢
    have h3 : (0 : ℝ) ≤ 2 ^ (k + 1) := by positivity
    linarith [mul_le_mul_of_nonneg_left h2 h3]
  -- every point gives at most `R_k / 2^k`, and nothing on `{D_{i_j} f ≠ 0}`
  have hup : ∀ a : κ → ℤˣ, ∑ y ∈ exterior f (P.idx l), weight (toReal (sect f H a)) y ≤
      (R k : ℝ) / 2 ^ k - (R k : ℝ) / 2 ^ k *
        (if deriv (P.idx l) (toReal f) a ≠ 0 then 1 else 0) := by
    intro a
    by_cases ha : deriv (P.idx l) (toReal f) a ≠ 0
    · rw [ite_eq_left ha, mul_one, sub_self]
      have hc : toReal (sect f H a) = fun _ => toReal f a :=
        funext (toReal_sect_const subset_rfl ha)
      refine le_of_eq (sum_eq_zero fun y _ => ?_)
      rw [hc, weight_const]
    · rw [ite_eq_right ha, mul_zero, sub_zero]
      refine le_trans ?_
        (potential_le_R _ (degLE_sect_of_subset f hfdeg subset_rfl (mem_supp.mp ha₀) a))
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => weight_nonneg _ y
  have hact : ∑ a : κ → ℤˣ, (if deriv (P.idx l) (toReal f) a ≠ 0 then (1 : ℝ) else 0) =
      cfg.rval / 2 ^ k * 2 ^ Fintype.card κ := by
    rw [← natCast_card_filter, Config.rval]
    have : (univ.filter fun a => deriv (P.idx l) (toReal f) a ≠ 0) =
        supp (deriv (P.idx l) (toReal f)) := rfl
    rw [this, ← hinfl l, infl]
    field_simp
  have hsum : ∑ y ∈ exterior f (P.idx l), ∑ a : κ → ℤˣ,
      (2 : ℝ) ^ (k + 1) * weight (toReal (sect f H a)) y ≤
      2 ^ (k + 1) * ((R k : ℝ) / 2 ^ k * 2 ^ Fintype.card κ -
        (R k : ℝ) / 2 ^ k * (cfg.rval / 2 ^ k * 2 ^ Fintype.card κ)) := by
    rw [sum_comm]
    simp_rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (sum_le_sum fun a _ => hup a).trans (le_of_eq ?_)
    rw [sum_sub_distrib, ← mul_sum, hact, sum_const, card_univ, card_cube, nsmul_eq_mul]
    push_cast
    ring
  have hlow : (((exterior f (P.idx l)).card : ℝ) + E.card / 4) * 2 ^ Fintype.card κ ≤
      ∑ y ∈ exterior f (P.idx l), ∑ a : κ → ℤˣ,
        (2 : ℝ) ^ (k + 1) * weight (toReal (sect f H a)) y := by
    rw [← sum_filter_add_sum_filter_not (exterior f (P.idx l))
      (fun y => ∃ x ∈ P.A l, deriv y (toReal f) x ≠ 0)]
    have h1 := card_nsmul_le_sum E
      (fun y => ∑ a : κ → ℤˣ, (2 : ℝ) ^ (k + 1) * weight (toReal (sect f H a)) y)
      (5 / 4 * 2 ^ Fintype.card κ) fun y hy => by
        have := hlow2 y hy
        linarith
    have h2 := card_nsmul_le_sum F
      (fun y => ∑ a : κ → ℤˣ, (2 : ℝ) ^ (k + 1) * weight (toReal (sect f H a)) y)
      (2 ^ Fintype.card κ) fun y hy => hlow1 y (mem_filter.mp hy).1
    rw [nsmul_eq_mul] at h1 h2
    have hc := card_filter_add_card_filter_not (s := exterior f (P.idx l))
      (fun y => ∃ x ∈ P.A l, deriv y (toReal f) x ≠ 0)
    have hc' : (E.card : ℝ) * 2 ^ Fintype.card κ + F.card * 2 ^ Fintype.card κ =
        (exterior f (P.idx l)).card * 2 ^ Fintype.card κ := by
      rw [← add_mul]
      congr 1
      exact_mod_cast hc
    linarith
  have hk2 : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by
    rw [pow_succ]
    ring
  have hpk : (0 : ℝ) < 2 ^ k := by positivity
  have hmain : (((exterior f (P.idx l)).card : ℝ) + E.card / 4) * 2 ^ Fintype.card κ ≤
      (2 * R k * (1 - cfg.rval / 2 ^ k)) * 2 ^ Fintype.card κ := by
    refine hlow.trans (hsum.trans (le_of_eq ?_))
    rw [hk2]
    field_simp
  have h := le_of_mul_le_mul_right hmain hpos
  rw [hext] at h
  linarith

/-- **The columns.** Summing over the sets of the partition the number of variables on which
`f` depends there. -/
theorem count_C (hS : Setting k) (P : Partition f cfg.cval (2 ^ cfg.cval))
    (hfdeg : DegLE (toReal f) (k + 1)) (hfcard : (relSet f).card = R (k + 1))
    (hinfl : ∀ j, infl f (P.idx j) = infl cfg.f cfg.i)
    (hrel : ∀ j, (rel (deriv (P.idx j) (toReal f))).card =
      (rel (deriv cfg.i (toReal cfg.f))).card)
    (hcopy : ∀ j, (rel (deriv (P.idx j) (toReal f)) \
      eqIdx (supp (deriv (P.idx j) (toReal f)))).card ≤ cfg.hval) :
    ∑ y ∈ relSet f \ P.Z, (depCount P y : ℝ) ≤
      2 ^ cfg.cval * (cfg.hval + 1 + 4 * (2 * R k * (1 - cfg.rval / 2 ^ k) -
        (R (k + 1) - 1 - 2 * cfg.cval - cfg.hval))) := by
  set C := relSet f \ P.Z with hC
  have hswap : ∑ y ∈ C, (depCount P y : ℝ) = ∑ l : Fin (2 ^ cfg.cval),
      ((C.filter fun y => ∃ x ∈ P.A l, deriv y (toReal f) x ≠ 0).card : ℝ) := by
    simp only [depCount, natCast_card_filter]
    exact sum_comm
  rw [hswap]
  have hbound : ∀ l : Fin (2 ^ cfg.cval),
      ((C.filter fun y => ∃ x ∈ P.A l, deriv y (toReal f) x ≠ 0).card : ℝ) ≤
        cfg.hval + 1 + 4 * (2 * R k * (1 - cfg.rval / 2 ^ k) -
          (R (k + 1) - 1 - 2 * cfg.cval - cfg.hval)) := by
    intro l
    have hsuppne : (supp (deriv (P.idx l) (toReal f))).Nonempty := by
      obtain ⟨x, hx⟩ := (isRel_iff_exists_deriv f (P.idx l)).mp (mem_relSet.mp (P.idx_rel l))
      exact ⟨x, mem_supp.mpr hx⟩
    have heq : eqCount (supp (deriv (P.idx l) (toReal f))) = cfg.cval := by
      rw [← eqCount_hull hsuppne, ← P.eq_hull l, P.eqCount_eq l]
    have hEl : eqIdx (P.A l) = eqIdx (supp (deriv (P.idx l) (toReal f))) := by
      rw [P.eq_hull l, eqIdx_hull hsuppne]
    set K := rel (deriv (P.idx l) (toReal f)) \ eqIdx (supp (deriv (P.idx l) (toReal f)))
      with hK
    set E := (exterior f (P.idx l)).filter fun y => ∃ x ∈ P.A l, deriv y (toReal f) x ≠ 0
      with hE
    have hsub : (C.filter fun y => ∃ x ∈ P.A l, deriv y (toReal f) x ≠ 0) ⊆
        insert (P.idx l) K ∪ E := by
      intro y hy
      obtain ⟨hyC, hdep⟩ := mem_filter.mp hy
      obtain ⟨hyrel, hyZ⟩ := mem_sdiff.mp hyC
      by_cases hyH : y ∈ insert (P.idx l) (nbr f (P.idx l))
      · refine mem_union_left _ ?_
        rcases mem_insert.mp hyH with h | h
        · rw [h]
          exact mem_insert_self _ _
        · refine mem_insert_of_mem (mem_sdiff.mpr ⟨?_, fun hy' => hyZ ?_⟩)
          · rw [rel_deriv_eq_nbr]
            exact h
          · rw [← hEl] at hy'
            exact eqIdx_subset_Z P l hy'
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyrel, hyH⟩, hdep⟩)
    have h1 := card_le_card hsub
    have h2 := card_union_le (insert (P.idx l) K) E
    have h3 := card_insert_le (P.idx l) K
    have h4 : K.card ≤ cfg.hval := hcopy l
    have h5 := count_one hS P hfdeg hfcard hinfl hrel l
    have h6 : (rel (deriv cfg.i (toReal cfg.f))).card ≤ 2 * cfg.cval + cfg.hval := by
      have e1 : K.card + (eqIdx (supp (deriv (P.idx l) (toReal f)))).card =
          (rel (deriv (P.idx l) (toReal f))).card :=
        card_sdiff_add_card_eq_card (eqIdx_subset_rel hsuppne)
      have e2 := card_eqIdx_le (supp (deriv (P.idx l) (toReal f)))
      rw [heq] at e2
      have e3 := hrel l
      omega
    have h7 : ((C.filter fun y => ∃ x ∈ P.A l, deriv y (toReal f) x ≠ 0).card : ℝ) ≤
        cfg.hval + 1 + E.card := by
      have : (C.filter fun y => ∃ x ∈ P.A l, deriv y (toReal f) x ≠ 0).card ≤
          cfg.hval + 1 + E.card := by
        omega
      exact_mod_cast this
    have h6' : ((rel (deriv cfg.i (toReal cfg.f))).card : ℝ) ≤ 2 * cfg.cval + cfg.hval := by
      exact_mod_cast h6
    linarith
  calc ∑ l : Fin (2 ^ cfg.cval),
        ((C.filter fun y => ∃ x ∈ P.A l, deriv y (toReal f) x ≠ 0).card : ℝ)
      ≤ ∑ _l : Fin (2 ^ cfg.cval), ((cfg.hval : ℝ) + 1 + 4 * (2 * R k *
          (1 - cfg.rval / 2 ^ k) - (R (k + 1) - 1 - 2 * cfg.cval - cfg.hval))) :=
        sum_le_sum fun l _ => hbound l
    _ = 2 ^ cfg.cval * (cfg.hval + 1 + 4 * (2 * R k * (1 - cfg.rval / 2 ^ k) -
          (R (k + 1) - 1 - 2 * cfg.cval - cfg.hval))) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end Count

section Final

variable {κ : Type} [Fintype κ] [DecidableEq κ] {f : (κ → ℤˣ) → ℤˣ} {c m : ℕ}

/-- The sets of the partition whose derivative depends on `y`. -/
noncomputable def idxSet (P : Partition f c m) (y : κ) : Finset (Fin m) :=
  univ.filter fun j => y ∈ rel (deriv (P.idx j) (toReal f))

lemma filter_mem_rel_eq (P : Partition f c m) (j : Fin m) :
    ((univ.biUnion fun l => rel (deriv (P.idx l) (toReal f))) \ P.Z).filter
      (fun y => y ∈ rel (deriv (P.idx j) (toReal f))) =
      rel (deriv (P.idx j) (toReal f)) \ P.Z := by
  ext y
  simp only [mem_filter, mem_sdiff, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨⟨-, hyZ⟩, hy⟩
    exact ⟨hy, hyZ⟩
  · rintro ⟨hy, hyZ⟩
    exact ⟨⟨⟨j, hy⟩, hyZ⟩, hy⟩

/-- `|D| = ∑_j ∑_{y ∈ R(D_j) \ Z} 1 / |I_y|`. -/
lemma card_eq_sum_inv (P : Partition f c m) :
    (((univ.biUnion fun j => rel (deriv (P.idx j) (toReal f))) \ P.Z).card : ℝ) =
      ∑ j, ∑ y ∈ rel (deriv (P.idx j) (toReal f)) \ P.Z, 1 / ((idxSet P y).card : ℝ) := by
  set D := (univ.biUnion fun j => rel (deriv (P.idx j) (toReal f))) \ P.Z with hD
  have h1 : ∀ y ∈ D, ∑ j ∈ idxSet P y, 1 / ((idxSet P y).card : ℝ) = 1 := by
    intro y hy
    obtain ⟨j, -, hj⟩ := mem_biUnion.mp (mem_sdiff.mp hy).1
    have hpos : (0 : ℝ) < (idxSet P y).card := by
      exact_mod_cast card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
    rw [sum_const, nsmul_eq_mul]
    field_simp
  calc (D.card : ℝ) = ∑ y ∈ D, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
    _ = ∑ y ∈ D, ∑ j ∈ idxSet P y, 1 / ((idxSet P y).card : ℝ) :=
        sum_congr rfl fun y hy => (h1 y hy).symm
    _ = ∑ y ∈ D, ∑ j, if y ∈ rel (deriv (P.idx j) (toReal f)) then
          1 / ((idxSet P y).card : ℝ) else 0 := by
        refine sum_congr rfl fun y _ => ?_
        rw [idxSet, sum_filter]
    _ = ∑ j, ∑ y ∈ D, if y ∈ rel (deriv (P.idx j) (toReal f)) then
          1 / ((idxSet P y).card : ℝ) else 0 := sum_comm
    _ = _ := by
        refine sum_congr rfl fun j _ => ?_
        rw [← sum_filter, hD, filter_mem_rel_eq]

/-- `∑_{y ∈ D} |I_y| = ∑_j |R(D_j) \ Z|`. -/
lemma sum_card_idxSet (P : Partition f c m) :
    ∑ y ∈ (univ.biUnion fun j => rel (deriv (P.idx j) (toReal f))) \ P.Z, (idxSet P y).card =
      ∑ j, (rel (deriv (P.idx j) (toReal f)) \ P.Z).card := by
  simp_rw [idxSet, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← card_filter, filter_mem_rel_eq]

/-- The contribution of one set: `∑_{y ∈ R(D_j) \ Z} 1/|I_y| ≤ R(P_j) - (1 - 1/m) G_j`. -/
lemma sum_inv_le (P : Partition f c m) (hm : 1 ≤ m) (j : Fin m)
    (hsub : rel (deriv (P.idx j) (toReal f)) \ P.Z ⊆ rel (P.par j)) :
    ∑ y ∈ rel (deriv (P.idx j) (toReal f)) \ P.Z, 1 / ((idxSet P y).card : ℝ) ≤
      (rel (P.par j)).card - (1 - 1 / (m : ℝ)) * P.G j := by
  set Q := rel (deriv (P.idx j) (toReal f)) \ P.Z with hQ
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsplit := sum_filter_add_sum_filter_not Q (fun y => y ∈ P.U)
    (fun y => 1 / ((idxSet P y).card : ℝ))
  have hU : ∀ y ∈ Q.filter (fun y => y ∈ P.U), 1 / ((idxSet P y).card : ℝ) = 1 / m := by
    intro y hy
    have hyU := (mem_filter.mp hy).2
    have : idxSet P y = univ := by
      refine eq_univ_of_forall fun l => mem_filter.mpr ⟨mem_univ _, ?_⟩
      exact (mem_filter.mp hyU).2 l
    rw [this, card_univ, Fintype.card_fin]
  have hnU : ∀ y ∈ Q.filter (fun y => y ∉ P.U), 1 / ((idxSet P y).card : ℝ) ≤ 1 := by
    intro y hy
    have hyQ := (mem_filter.mp hy).1
    have hpos : (1 : ℝ) ≤ (idxSet P y).card := by
      exact_mod_cast card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, (mem_sdiff.mp hyQ).1⟩⟩
    rw [div_le_one (by linarith)]
    exact hpos
  have hfU : Q.filter (fun y => y ∉ P.U) = Q \ P.U := by
    ext y
    simp [mem_filter, mem_sdiff]
  have hcard1 : (Q \ P.U).card + P.G j = (rel (P.par j)).card := by
    rw [Partition.G, ← hQ, add_comm]
    exact card_sdiff_add_card_eq_card (sdiff_subset.trans hsub)
  have hcard2 : (Q.filter (fun y => y ∈ P.U)).card ≤ P.G j := by
    rw [Partition.G, ← hQ]
    refine card_le_card fun y hy => ?_
    obtain ⟨hyQ, hyU⟩ := mem_filter.mp hy
    refine mem_sdiff.mpr ⟨hsub hyQ, fun h => (mem_sdiff.mp h).2 hyU⟩
  have hcard1' : ((Q \ P.U).card : ℝ) + P.G j = (rel (P.par j)).card := by
    exact_mod_cast hcard1
  have hcard2' : ((Q.filter (fun y => y ∈ P.U)).card : ℝ) ≤ P.G j := by exact_mod_cast hcard2
  have hs1 : ∑ y ∈ Q.filter (fun y => y ∈ P.U), 1 / ((idxSet P y).card : ℝ) =
      (Q.filter (fun y => y ∈ P.U)).card * (1 / m) := by
    rw [sum_congr rfl hU, sum_const, nsmul_eq_mul]
  have hs2 : ∑ y ∈ Q.filter (fun y => y ∉ P.U), 1 / ((idxSet P y).card : ℝ) ≤ (Q \ P.U).card := by
    calc _ ≤ ∑ y ∈ Q.filter (fun y => y ∉ P.U), (1 : ℝ) := sum_le_sum hnU
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one, hfU]
  have hinv : 0 ≤ 1 / (m : ℝ) := by positivity
  rw [← hsplit, hs1]
  nlinarith

/-- Summing the contributions of the sets, with `g - 2 ≤ G_j` and `R(P_j) ≤ h`. -/
lemma sum_le_of_forall {m : ℕ} (hm : 1 ≤ m) (X Rj Gj : Fin m → ℝ) (h g : ℝ)
    (hX : ∀ j, X j ≤ Rj j - (1 - 1 / (m : ℝ)) * Gj j) (hR : ∀ j, Rj j ≤ h)
    (hG : ∀ j, g - 2 ≤ Gj j) :
    ∑ j, X j ≤ m * h - (m - 1) * (g - 2) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hcoef : (0 : ℝ) ≤ 1 - 1 / (m : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    exact hmR
  have hj : ∀ j, X j ≤ h - (1 - 1 / (m : ℝ)) * (g - 2) := by
    intro j
    have := mul_le_mul_of_nonneg_left (hG j) hcoef
    linarith [hX j, hR j]
  calc ∑ j, X j ≤ ∑ _j : Fin m, (h - (1 - 1 / (m : ℝ)) * (g - 2)) := sum_le_sum fun j _ => hj j
    _ = m * h - (m - 1) * (g - 2) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- Summing the contributions of the sets, with `g - 1 ≤ G_j`, or `g - 2 ≤ G_j` and
`R(P_j) + 1 ≤ h`. -/
lemma sum_le_of_forall' {m : ℕ} (hm : 1 ≤ m) (X Rj Gj : Fin m → ℝ) (h g : ℝ)
    (hX : ∀ j, X j ≤ Rj j - (1 - 1 / (m : ℝ)) * Gj j) (hR : ∀ j, Rj j ≤ h)
    (hG : ∀ j, g - 1 ≤ Gj j ∨ (g - 2 ≤ Gj j ∧ Rj j + 1 ≤ h)) :
    ∑ j, X j ≤ m * h - (m - 1) * (g - 1) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hcoef : (0 : ℝ) ≤ 1 - 1 / (m : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    exact hmR
  have hcoef1 : 1 - 1 / (m : ℝ) ≤ 1 := by
    have : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
    linarith
  have hj : ∀ j, X j ≤ h - (1 - 1 / (m : ℝ)) * (g - 1) := by
    intro j
    rcases hG j with hG1 | ⟨hG2, hR1⟩
    · have := mul_le_mul_of_nonneg_left hG1 hcoef
      linarith [hX j, hR j]
    · have := mul_le_mul_of_nonneg_left hG2 hcoef
      linarith [hX j]
  calc ∑ j, X j ≤ ∑ _j : Fin m, (h - (1 - 1 / (m : ℝ)) * (g - 1)) := sum_le_sum fun j _ => hj j
    _ = m * h - (m - 1) * (g - 1) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- `k ≥ 4` from `R_{k+1} ≥ 3 · 2^k - 1`, `r ≥ 3/2` and `R_{k+1} r ≤ (k+1) 2^k`. -/
lemma four_le_k {k N : ℕ} {r : ℝ} (hN : (3 : ℝ) * 2 ^ k - 1 ≤ N) (hr : 3 / 2 ≤ r)
    (hinf : (N : ℝ) * r ≤ (k + 1) * 2 ^ k) : 4 ≤ k := by
  by_contra! hk
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : ((3 : ℝ) * 2 ^ k - 1) * (3 / 2) ≤ (k + 1) * 2 ^ k := by
    nlinarith [mul_le_mul_of_nonneg_left hr hN0]
  interval_cases k <;> norm_num at h1

/-- `g ≥ 4` from `(k + 3)² < 2^{g-1}` and `k ≥ 4`. -/
lemma four_le_g {k g : ℕ} (hk : 4 ≤ k) (hg : ((k : ℝ) + 3) ^ 2 < 2 ^ (g - 1)) : 4 ≤ g := by
  by_contra! hlt
  have hpow : (2 : ℝ) ^ (g - 1) ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

end Final

end Sec6

open Sec6

/-- **The geometric content of Sections 4–6.** At the first degree `d = k + 1` where the formula
fails, the optimal configuration of Section 4 produces either the `c = 0` inequality or, in the
case `c > 0`, the full column data required by `numeric_core`. -/
theorem section_data (k : ℕ) (hS : Setting k) :
    (∃ (h : ℕ) (r : ℝ), 3 / 2 ≤ r ∧ (h : ℝ) ≤ 2 * k * r ∧
        (R (k + 1) : ℝ) * r ≤ (k + 1) * 2 ^ k ∧
        5 * ((R (k + 1) : ℝ) - h - 1) ≤ 8 * R k * (1 - r / 2 ^ k)) ∨
    (∃ (s c h g : ℕ) (r : ℝ) (α : Type) (_ : Fintype α) (_ : DecidableEq α)
        (C D : Finset α) (dd t : α → ℕ) (inf : α → ℝ),
        c + s = k ∧ 2 ≤ s ∧ 1 ≤ c ∧
        3 / 2 ≤ r ∧ r ≤ 2 ^ s ∧ (h : ℝ) ≤ 2 * s * r ∧
        (R (k + 1) : ℝ) * r ≤ (k + 1) * 2 ^ k ∧
        (5 ≤ k + 1 → ((k : ℝ) + 3) ^ 2 < 2 ^ (g - 1)) ∧ (g : ℝ) - 2 ≤ h ∧
        D ⊆ C ∧ (R (k + 1) : ℝ) - 2 * (2 ^ c - 1) ≤ C.card ∧
        (∑ y ∈ C, inf y / dd y ≤ 1) ∧ (∀ y ∈ C, r ≤ 2 ^ k * inf y) ∧
        (∀ y ∈ C, 1 ≤ dd y) ∧ (∀ y ∈ C, (2 : ℝ) ^ dd y * 2 ^ c ≤ 2 ^ (k + 1) * t y) ∧
        (∑ y ∈ D, (t y : ℝ) ≤ 2 ^ c * h) ∧
        (∑ y ∈ C, (t y : ℝ) ≤
          2 ^ c * (h + 1 + 4 * (2 * R k * (1 - r / 2 ^ k) - (R (k + 1) - 1 - 2 * c - h)))) ∧
        5 * ((R (k + 1) : ℝ) + 2 - D.card - 3 * 2 ^ c) ≤ 8 * R k * (1 - r / 2 ^ s) ∧
        (D.card : ℝ) ≤ 2 ^ c * h - (2 ^ c - 1) * (g - 2) ∧
        (s ≤ 4 → (D.card : ℝ) ≤ 2 ^ c * h - (2 ^ c - 1) * (g - 1))) := by
  obtain ⟨cfg, hmin⟩ := exists_config_minEq k
  have hp := cfg.params hS
  by_cases hc : cfg.cval = 0
  · left
    have hsk : cfg.sval = k := by
      have := cfg.cval_add_sval
      omega
    refine ⟨cfg.hval, cfg.rval, hp.2.1, ?_, hp.2.2.2.2, ?_⟩
    · have := hp.2.2.2.1
      rw [hsk] at this
      exact this
    · rw [hval_eq_of_cval_eq_zero hc]
      exact count_c0 hS hc
  · right
    have hc1 : 1 ≤ cfg.cval := Nat.one_le_iff_ne_zero.mpr hc
    -- Lemma 4 for the optimal pair, with the partition of Lemma 7, and the conclusions of
    -- Lemma 8 for this partition
    obtain ⟨κ, _, _, f, P, lab, hfdeg, hfcard, hinfl, hrel, hlab1, hlab2, hconst⟩ :=
      lemma7 cfg.deg cfg.card_rel cfg.irel
    change Partition f cfg.cval (2 ^ cfg.cval) at P
    have h8 := fun j => lemma8 cfg hS P lab hfdeg hfcard hinfl hrel hlab1 hlab2 hconst j
    set C := relSet f \ P.Z with hC
    set D := (univ.biUnion fun j => rel (deriv (P.idx j) (toReal f))) \ P.Z with hD
    have hCZ : ∀ y ∈ C, y ∉ P.Z := fun y hy => (mem_sdiff.mp hy).2
    have hDC : D ⊆ C := by
      intro y hy
      obtain ⟨hy1, hyZ⟩ := mem_sdiff.mp hy
      obtain ⟨j, -, hj⟩ := mem_biUnion.mp hy1
      refine mem_sdiff.mpr ⟨?_, hyZ⟩
      rw [← rel_toReal]
      exact rel_deriv_subset _ _ hj
    have hCcard : (R (k + 1) : ℝ) - 2 * (2 ^ cfg.cval - 1) ≤ C.card := by
      have h1 : P.Z.card ≤ 2 * (2 ^ cfg.cval - 1) := P.card_Z_le
      have h2 : (relSet f).card ≤ C.card + P.Z.card := by
        calc (relSet f).card ≤ (relSet f \ P.Z ∪ P.Z).card := by
              refine card_le_card fun y hy => ?_
              by_cases hyZ : y ∈ P.Z
              · exact mem_union_right _ hyZ
              · exact mem_union_left _ (mem_sdiff.mpr ⟨hy, hyZ⟩)
          _ ≤ C.card + P.Z.card := card_union_le _ _
      rw [hfcard] at h2
      have h3 : 1 ≤ 2 ^ cfg.cval := Nat.one_le_two_pow
      have h1' : (P.Z.card : ℝ) ≤ 2 * ((2 : ℝ) ^ cfg.cval - 1) := by
        have : (P.Z.card : ℝ) ≤ ((2 * (2 ^ cfg.cval - 1) : ℕ) : ℝ) := by exact_mod_cast h1
        rw [Nat.cast_mul, Nat.cast_sub h3] at this
        push_cast at this
        exact this
      have h2' : (R (k + 1) : ℝ) ≤ C.card + P.Z.card := by exact_mod_cast h2
      linarith
    have hcopy : ∀ j, (rel (deriv (P.idx j) (toReal f)) \
        eqIdx (supp (deriv (P.idx j) (toReal f)))).card ≤ cfg.hval := by
      intro j
      have hsuppne : (supp (deriv (P.idx j) (toReal f))).Nonempty := by
        obtain ⟨x, hx⟩ :=
          (isRel_iff_exists_deriv f (P.idx j)).mp (mem_relSet.mp (P.idx_rel j))
        exact ⟨x, mem_supp.mpr hx⟩
      have heq : eqCount (supp (deriv (P.idx j) (toReal f))) = cfg.cval := by
        rw [← eqCount_hull hsuppne, ← P.eq_hull j, P.eqCount_eq j]
      exact card_rel_sdiff_eqIdx_le hmin
        ⟨hfdeg, hfcard, P.idx_rel j, (hinfl j).le, (hrel j).le⟩ heq
    have hCt := count_C hS P hfdeg hfcard hinfl hrel hcopy
    have h5 := count_D hS P hfdeg hfcard hinfl hrel
    -- the value `h = ⌊2 s r⌋` bounds `h` of the optimal configuration and every `R(P_j)`
    set h₀ := ⌊2 * (cfg.sval : ℝ) * cfg.rval⌋₊ with hh₀
    have hr0 : (0 : ℝ) ≤ cfg.rval := by linarith [hp.2.1]
    have hh₀le : (h₀ : ℝ) ≤ 2 * cfg.sval * cfg.rval := Nat.floor_le (by positivity)
    have hvh : (cfg.hval : ℝ) ≤ h₀ := by
      have h : cfg.hval ≤ h₀ := Nat.le_floor hp.2.2.2.1
      exact_mod_cast h
    have hRh : ∀ j, ((rel (P.par j)).card : ℝ) ≤ h₀ := fun j => by
      have h : (rel (P.par j)).card ≤ h₀ := Nat.le_floor (h8 j).2.2
      exact_mod_cast h
    have hm1 : 1 ≤ 2 ^ cfg.cval := Nat.one_le_two_pow
    have hmR : ((2 ^ cfg.cval : ℕ) : ℝ) = (2 : ℝ) ^ cfg.cval := by push_cast; ring
    have hgG : ∀ j, (gval (k + 1) : ℝ) - 2 ≤ P.G j := fun j => by
      have := (h8 j).1
      have h' : (gval (k + 1) : ℝ) ≤ 2 + P.G j := by exact_mod_cast this
      linarith
    have hsub : ∀ j, rel (deriv (P.idx j) (toReal f)) \ P.Z ⊆ rel (P.par j) := by
      intro j y hy
      obtain ⟨hyr, hyZ⟩ := mem_sdiff.mp hy
      refine rel_sdiff_eqIdx_subset_rel_param (P.flat j) (fun x hx => ?_) (mem_sdiff.mpr ⟨hyr, ?_⟩)
      · by_contra hne
        exact hx (by rw [P.eq_hull j]; exact subset_hull _ (mem_supp.mpr hne))
      · exact fun h => hyZ (mem_biUnion.mpr ⟨j, mem_univ _, h⟩)
    have hGle : ∀ j, (P.G j : ℝ) ≤ (rel (P.par j)).card := fun j => by
      exact_mod_cast card_le_card (sdiff_subset : rel (P.par j) \ _ ⊆ _)
    have hsum := card_eq_sum_inv P
    rw [← hD] at hsum
    have hper := fun j => sum_inv_le P hm1 j (hsub j)
    have hcoef : (0 : ℝ) ≤ 1 - 1 / ((2 ^ cfg.cval : ℕ) : ℝ) := by
      rw [sub_nonneg, div_le_one (by positivity)]
      exact_mod_cast hm1
    have hg2 : (gval (k + 1) : ℝ) - 2 ≤ h₀ :=
      ((hgG 0).trans (hGle 0)).trans (hRh 0)
    have hDt : ∑ y ∈ D, (depCount P y : ℝ) ≤ 2 ^ cfg.cval * h₀ := by
      have hle : ∀ y ∈ D, depCount P y ≤ (idxSet P y).card := by
        intro y hy
        refine card_le_card fun l hl => ?_
        obtain ⟨x, hxA, hx⟩ := (mem_filter.mp hl).2
        obtain ⟨j', -, hj'⟩ := mem_biUnion.mp (mem_sdiff.mp hy).1
        obtain ⟨j'', hyj'', hxj''⟩ := P.exists_of_deriv_ne_zero hconst hx ⟨j', hj'⟩
        have hl' : l = j'' := by
          by_contra hne
          exact Finset.disjoint_left.mp (P.pairwiseDisjoint l j'' hne) hxA hxj''
        exact mem_filter.mpr ⟨mem_univ _, hl' ▸ hyj''⟩
      have h1 : ∑ y ∈ D, depCount P y ≤ ∑ j, (rel (deriv (P.idx j) (toReal f)) \ P.Z).card := by
        rw [← sum_card_idxSet]
        exact sum_le_sum hle
      have h2 : ∀ j, (rel (deriv (P.idx j) (toReal f)) \ P.Z).card ≤ cfg.hval := by
        intro j
        refine le_trans (card_le_card fun y hy => ?_) (hcopy j)
        obtain ⟨hyr, hyZ⟩ := mem_sdiff.mp hy
        refine mem_sdiff.mpr ⟨hyr, fun h => hyZ (mem_biUnion.mpr ⟨j, mem_univ _, ?_⟩)⟩
        have hne : (supp (deriv (P.idx j) (toReal f))).Nonempty := by
          obtain ⟨x, hx⟩ :=
            (isRel_iff_exists_deriv f (P.idx j)).mp (mem_relSet.mp (P.idx_rel j))
          exact ⟨x, mem_supp.mpr hx⟩
        rw [P.eq_hull j, eqIdx_hull hne]
        exact h
      have h3 : ∑ y ∈ D, depCount P y ≤ 2 ^ cfg.cval * cfg.hval := by
        refine h1.trans ?_
        calc ∑ j, (rel (deriv (P.idx j) (toReal f)) \ P.Z).card ≤ ∑ _j : Fin (2 ^ cfg.cval),
              cfg.hval := sum_le_sum fun j _ => h2 j
          _ = 2 ^ cfg.cval * cfg.hval := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      have h3' : ∑ y ∈ D, (depCount P y : ℝ) ≤ 2 ^ cfg.cval * cfg.hval := by exact_mod_cast h3
      calc ∑ y ∈ D, (depCount P y : ℝ) ≤ 2 ^ cfg.cval * cfg.hval := h3'
        _ ≤ 2 ^ cfg.cval * h₀ := mul_le_mul_of_nonneg_left hvh (by positivity)
    have hl : (D.card : ℝ) ≤ 2 ^ cfg.cval * h₀ - (2 ^ cfg.cval - 1) * (gval (k + 1) - 2) := by
      rw [hsum, ← hmR]
      exact sum_le_of_forall hm1 _ (fun j => ((rel (P.par j)).card : ℝ)) (fun j => (P.G j : ℝ))
        _ _ hper hRh hgG
    have hm : cfg.sval ≤ 4 →
        (D.card : ℝ) ≤ 2 ^ cfg.cval * h₀ - (2 ^ cfg.cval - 1) * (gval (k + 1) - 1) := by
      intro _
      have hk4 : 4 ≤ k := by
        refine four_le_k (N := R (k + 1)) (r := cfg.rval) ?_ hp.2.1 hp.2.2.2.2
        have := hS.bad
        have h' : (3 : ℝ) * 2 ^ k ≤ R (k + 1) + 1 := by exact_mod_cast this
        linarith
      have hg4 : (4 : ℝ) ≤ gval (k + 1) := by
        exact_mod_cast four_le_g hk4 (lemma9 hS (by omega))
      rw [hsum, ← hmR]
      refine sum_le_of_forall' hm1 _ (fun j => ((rel (P.par j)).card : ℝ))
        (fun j => (P.G j : ℝ)) _ _ hper hRh fun j => ?_
      by_cases hG : P.G j + 2 ≤ gval (k + 1)
      · -- equality in the hitting bound: the refined energy bound applies
        right
        refine ⟨hgG j, ?_⟩
        have href := (h8 j).2.1 hG
        have h1 : (1 : ℝ) ≤ (cfg.rval - 1) * ((gval (k + 1) : ℝ) - 2) := by
          nlinarith [hp.2.1]
        have h2 : (((rel (P.par j)).card + 1 : ℕ) : ℝ) ≤ 2 * cfg.sval * cfg.rval := by
          push_cast
          linarith
        have h3 : (rel (P.par j)).card + 1 ≤ h₀ := Nat.le_floor h2
        exact_mod_cast h3
      · left
        push Not at hG
        have : gval (k + 1) ≤ P.G j + 1 := by omega
        have : (gval (k + 1) : ℝ) ≤ P.G j + 1 := by exact_mod_cast this
        linarith
    have hCt' : ∑ y ∈ C, (depCount P y : ℝ) ≤
        2 ^ cfg.cval * (h₀ + 1 + 4 * (2 * R k * (1 - cfg.rval / 2 ^ k) -
          (R (k + 1) - 1 - 2 * cfg.cval - h₀))) := by
      refine hCt.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      linarith
    refine ⟨cfg.sval, cfg.cval, h₀, gval (k + 1), cfg.rval, κ, inferInstance, inferInstance,
      C, D, colDeg f P.Z, depCount P, fun y => infl f y,
      cfg.cval_add_sval, hp.1, hc1, hp.2.1, hp.2.2.1, hh₀le, hp.2.2.2.2, lemma9 hS, hg2,
      hDC, hCcard, sum_infl_div_colDeg_le P.Z C hCZ, ?_, ?_, ?_, hDt, hCt', h5, hl, hm⟩
    · intro y hy
      exact mul_le_mul_of_nonneg_left (cfg.min_infl f y hfdeg hfcard (mem_sdiff.mp hy).1)
        (by positivity)
    · intro y hy
      exact one_le_colDeg (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2
    · intro y hy
      have := colDeg_bound P hfdeg (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2
      exact_mod_cast this

end MaximalRelevantVariables
