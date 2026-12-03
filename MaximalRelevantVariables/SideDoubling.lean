module

public import MaximalRelevantVariables.Cube

/-!
# Restrictions to `x_a = ε x_b` used twice: (7) and (8)

For distinct indices `a, b`, the function `f_ε` is `f` on `x_a = ε x_b`, written with `x_b`.
The construction of (7) uses the side `x_a x_b = ε` on both sides, with new indices in place of a
set `V` of indices on the other side, and with `x_a` replaced by `-x_a` there.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MaximalRelevantVariables

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*}

/-- `f_ε`: the function `f` on `x_a = ε x_b`, written with `x_b`. -/
def onSide (a b : ι) (ε : ℤˣ) (φ : (ι → ℤˣ) → α) : (ι → ℤˣ) → α :=
  fun x => φ (Function.update x a (ε * x b))

/-- `V_ε`: the indices different from `a, b` which are relevant on `x_a x_b = ε` only. -/
noncomputable def onlyOn (f : (ι → ℤˣ) → ℤˣ) (a b : ι) (ε : ℤˣ) : Finset ι :=
  (relSet (onSide a b ε f) \ relSet (onSide a b (-ε) f)) \ {a, b}

/-- The indices different from `a, b` which are relevant on both sides. -/
noncomputable def onBoth (f : (ι → ℤˣ) → ℤˣ) (a b : ι) : Finset ι :=
  (relSet (onSide a b 1 f) ∩ relSet (onSide a b (-1) f)) \ {a, b}

/-- The point read on the side `x_a x_b = -ε`: new indices in place of `V`, and `-x_a`. -/
def otherPt (a : ι) (V : Finset ι) (w : ι ⊕ V → ℤˣ) : ι → ℤˣ :=
  fun j => if h : j ∈ V then w (Sum.inr ⟨j, h⟩) else if j = a then -w (Sum.inl a) else w (Sum.inl j)

/-- The construction of (7): the side `x_a x_b = ε` is used on both sides, with new indices in
place of `V` on the other side. -/
def dbl (a b : ι) (ε : ℤˣ) (V : Finset ι) (φ : (ι → ℤˣ) → α) (w : ι ⊕ V → ℤˣ) : α :=
  if w (Sum.inl a) * w (Sum.inl b) = ε then φ (fun j => w (Sum.inl j)) else φ (otherPt a V w)

/-! ### Signs, sides and relevant variables -/

lemma units_mul_eq_iff_eq_mul {u v e : ℤˣ} : u * v = e ↔ u = e * v := by
  constructor <;> rintro rfl <;> rw [mul_assoc, Int.units_mul_self, mul_one]

lemma units_mul_ne_iff_eq_neg_mul {u v e : ℤˣ} : u * v ≠ e ↔ u = -e * v := by
  rw [Int.units_ne_iff_eq_neg, units_mul_eq_iff_eq_mul]

lemma onSide_of_mul_eq (φ : (ι → ℤˣ) → α) {a b : ι} {ε : ℤˣ} {x : ι → ℤˣ}
    (hx : x a * x b = ε) : onSide a b ε φ x = φ x := by
  rw [onSide, ← units_mul_eq_iff_eq_mul.mp hx, Function.update_eq_self]

lemma isRel_onSide_iff (f : (ι → ℤˣ) → ℤˣ) {a b : ι} (hab : a ≠ b) (ε : ℤˣ) {j : ι}
    (hja : j ≠ a) (hjb : j ≠ b) :
    IsRel (onSide a b ε f) j ↔ ∃ x : ι → ℤˣ, x a * x b = ε ∧ f (flip j x) ≠ f x := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨Function.update z a (ε * z b), ?_, ?_⟩
    · rw [Function.update_self, Function.update_of_ne hab.symm, mul_assoc, Int.units_mul_self,
        mul_one]
    · have h : Function.update (Function.update z j (-z j)) a
          (ε * Function.update z j (-z j) b) = flip j (Function.update z a (ε * z b)) := by
        rw [Function.update_of_ne hjb.symm, flip, Function.update_of_ne hja,
          Function.update_comm hja]
      simp only [onSide] at hz
      rwa [h] at hz
  · rintro ⟨x, hx, hne⟩
    refine ⟨x, ?_⟩
    have hfx : flip j x a * flip j x b = ε := by
      rwa [flip, Function.update_of_ne hja.symm, Function.update_of_ne hjb.symm]
    rw [onSide_of_mul_eq f hx]
    exact (onSide_of_mul_eq f hfx).trans_ne hne

lemma apply_eq_of_disjoint_relSet {g : (ι → ℤˣ) → ℤˣ} {D : Finset ι}
    (hD : Disjoint D (relSet g)) {x y : ι → ℤˣ} (hxy : ∀ k ∉ D, x k = y k) : g x = g y := by
  induction D using Finset.induction_on generalizing x with
  | empty => exact congrArg g (funext fun k => hxy k (notMem_empty k))
  | insert j D hjD ih =>
    obtain ⟨hj, hD⟩ := disjoint_insert_left.mp hD
    rw [mem_relSet, IsRel, not_exists] at hj
    have h1 : g (Function.update x j (y j)) = g y := by
      refine ih hD fun k hk => ?_
      by_cases hkj : k = j
      · rw [hkj, Function.update_self]
      · rw [Function.update_of_ne hkj]
        exact hxy k (by simp [hkj, hk])
    rw [← h1]
    rcases eq_or_ne (y j) (x j) with h | h
    · rw [h, Function.update_eq_self]
    · rw [Int.units_ne_iff_eq_neg.mp h]
      exact (not_not.mp (hj x)).symm

/-! ### Evaluating the construction -/

lemma dbl_of_mul_eq (φ : (ι → ℤˣ) → α) {a b : ι} {ε : ℤˣ} {V : Finset ι} {w : ι ⊕ V → ℤˣ}
    (h : w (Sum.inl a) * w (Sum.inl b) = ε) : dbl a b ε V φ w = φ (fun j => w (Sum.inl j)) :=
  ite_eq_left h

lemma dbl_of_mul_ne (φ : (ι → ℤˣ) → α) {a b : ι} {ε : ℤˣ} {V : Finset ι} {w : ι ⊕ V → ℤˣ}
    (h : w (Sum.inl a) * w (Sum.inl b) ≠ ε) : dbl a b ε V φ w = φ (otherPt a V w) :=
  ite_eq_right h

lemma otherPt_of_mem (a : ι) {V : Finset ι} (w : ι ⊕ V → ℤˣ) {j : ι} (hj : j ∈ V) :
    otherPt a V w j = w (Sum.inr ⟨j, hj⟩) :=
  dite_eq_left hj

lemma otherPt_self {a : ι} {V : Finset ι} (haV : a ∉ V) (w : ι ⊕ V → ℤˣ) :
    otherPt a V w a = -w (Sum.inl a) := by
  simp [otherPt, haV]

lemma otherPt_of_notMem {a : ι} {V : Finset ι} (w : ι ⊕ V → ℤˣ) {j : ι} (hj : j ∉ V)
    (hja : j ≠ a) : otherPt a V w j = w (Sum.inl j) := by
  simp only [otherPt, dite_eq_right hj, ite_eq_right hja]

lemma otherPt_mul_otherPt {a b : ι} (hab : a ≠ b) {V : Finset ι} (haV : a ∉ V) (hbV : b ∉ V)
    (w : ι ⊕ V → ℤˣ) :
    otherPt a V w a * otherPt a V w b = -(w (Sum.inl a) * w (Sum.inl b)) := by
  rw [otherPt_self haV, otherPt_of_notMem w hbV hab.symm, neg_mul]

lemma inl_update_inl {V : Finset ι} (w : ι ⊕ V → ℤˣ) (j : ι) (v : ℤˣ) :
    (fun k => Function.update w (Sum.inl j) v (Sum.inl k)) =
      Function.update (fun k => w (Sum.inl k)) j v :=
  Function.update_comp_eq_of_injective w Sum.inl_injective j v

lemma inl_update_inr {V : Finset ι} (w : ι ⊕ V → ℤˣ) (j : V) (v : ℤˣ) :
    (fun k => Function.update w (Sum.inr j) v (Sum.inl k)) = fun k => w (Sum.inl k) :=
  funext fun _ => Function.update_of_ne Sum.inl_ne_inr _ _

lemma side_update_inl {a b : ι} {V : Finset ι} (w : ι ⊕ V → ℤˣ) {j : ι} (hja : j ≠ a)
    (hjb : j ≠ b) (v : ℤˣ) :
    Function.update w (Sum.inl j) v (Sum.inl a) * Function.update w (Sum.inl j) v (Sum.inl b) =
      w (Sum.inl a) * w (Sum.inl b) := by
  rw [Function.update_of_ne (by simpa using hja.symm),
    Function.update_of_ne (by simpa using hjb.symm)]

lemma side_update_inr {a b : ι} {V : Finset ι} (w : ι ⊕ V → ℤˣ) (j : V) (v : ℤˣ) :
    Function.update w (Sum.inr j) v (Sum.inl a) * Function.update w (Sum.inr j) v (Sum.inl b) =
      w (Sum.inl a) * w (Sum.inl b) := by
  rw [Function.update_of_ne Sum.inl_ne_inr, Function.update_of_ne Sum.inl_ne_inr]

lemma otherPt_update_inl_of_mem (a : ι) {V : Finset ι} (w : ι ⊕ V → ℤˣ) {j : ι} (hj : j ∈ V)
    (v : ℤˣ) : otherPt a V (Function.update w (Sum.inl j) v) = otherPt a V w := by
  funext k
  by_cases hk : k ∈ V
  · rw [otherPt_of_mem a _ hk, otherPt_of_mem a _ hk, Function.update_of_ne Sum.inr_ne_inl]
  · have hne : ∀ l, l ∉ V → (Sum.inl l : ι ⊕ V) ≠ Sum.inl j :=
      fun l hl h => hl (Sum.inl_injective h ▸ hj)
    simp only [otherPt, dite_eq_right hk]
    split_ifs with hka
    · rw [Function.update_of_ne (hne a (hka ▸ hk))]
    · rw [Function.update_of_ne (hne k hk)]

lemma otherPt_update_inl_of_notMem {a : ι} {V : Finset ι} (w : ι ⊕ V → ℤˣ) {j : ι}
    (hj : j ∉ V) (hja : j ≠ a) (v : ℤˣ) :
    otherPt a V (Function.update w (Sum.inl j) v) = Function.update (otherPt a V w) j v := by
  funext k
  by_cases hkj : k = j
  · rw [hkj, Function.update_self, otherPt_of_notMem _ hj hja, Function.update_self]
  · have hkj' : (Sum.inl k : ι ⊕ V) ≠ Sum.inl j := by simpa using hkj
    rw [Function.update_of_ne hkj]
    by_cases hk : k ∈ V
    · rw [otherPt_of_mem a _ hk, otherPt_of_mem a _ hk, Function.update_of_ne Sum.inr_ne_inl]
    · by_cases hka : k = a
      · rw [hka] at hk hkj' ⊢
        rw [otherPt_self hk, otherPt_self hk, Function.update_of_ne hkj']
      · rw [otherPt_of_notMem _ hk hka, otherPt_of_notMem _ hk hka, Function.update_of_ne hkj']

lemma otherPt_update_inr (a : ι) {V : Finset ι} (w : ι ⊕ V → ℤˣ) (j : V) (v : ℤˣ) :
    otherPt a V (Function.update w (Sum.inr j) v) = Function.update (otherPt a V w) j v := by
  funext k
  by_cases hkj : k = j
  · rw [hkj, Function.update_self, otherPt_of_mem a _ j.2, Function.update_self]
  · rw [Function.update_of_ne hkj]
    by_cases hk : k ∈ V
    · have hne : (Sum.inr ⟨k, hk⟩ : ι ⊕ V) ≠ Sum.inr j :=
        fun h => hkj (congrArg Subtype.val (Sum.inr_injective h))
      rw [otherPt_of_mem a _ hk, otherPt_of_mem a _ hk, Function.update_of_ne hne]
    · by_cases hka : k = a
      · rw [hka] at hk ⊢
        rw [otherPt_self hk, otherPt_self hk, Function.update_of_ne Sum.inl_ne_inr]
      · rw [otherPt_of_notMem _ hk hka, otherPt_of_notMem _ hk hka,
          Function.update_of_ne Sum.inl_ne_inr]

lemma dbl_update_inl_of_notMem (φ : (ι → ℤˣ) → α) {a b : ι} (ε : ℤˣ) {V : Finset ι} {j : ι}
    (hja : j ≠ a) (hjb : j ≠ b) (hjV : j ∉ V) (w : ι ⊕ V → ℤˣ) (v : ℤˣ) :
    dbl a b ε V φ (Function.update w (Sum.inl j) v) =
      dbl a b ε V (fun y => φ (Function.update y j v)) w := by
  simp only [dbl, side_update_inl w hja hjb, inl_update_inl,
    otherPt_update_inl_of_notMem w hjV hja]

lemma dbl_update_inl_of_mem (φ : (ι → ℤˣ) → α) {a b : ι} (ε : ℤˣ) {V : Finset ι}
    (haV : a ∉ V) (hbV : b ∉ V) {j : ι} (hjV : j ∈ V) (w : ι ⊕ V → ℤˣ) (v : ℤˣ) :
    dbl a b ε V φ (Function.update w (Sum.inl j) v) =
      if w (Sum.inl a) * w (Sum.inl b) = ε then φ (Function.update (fun k => w (Sum.inl k)) j v)
      else φ (otherPt a V w) := by
  have hja : j ≠ a := fun h => haV (h ▸ hjV)
  have hjb : j ≠ b := fun h => hbV (h ▸ hjV)
  simp only [dbl, side_update_inl w hja hjb, inl_update_inl, otherPt_update_inl_of_mem a w hjV]

lemma dbl_update_inr (φ : (ι → ℤˣ) → α) (a b : ι) (ε : ℤˣ) {V : Finset ι} (w : ι ⊕ V → ℤˣ)
    (j : V) (v : ℤˣ) :
    dbl a b ε V φ (Function.update w (Sum.inr j) v) =
      if w (Sum.inl a) * w (Sum.inl b) = ε then φ (fun k => w (Sum.inl k))
      else φ (Function.update (otherPt a V w) j v) := by
  simp only [dbl, side_update_inr, inl_update_inr, otherPt_update_inr]

lemma otherPt_elim {a : ι} {V : Finset ι} (haV : a ∉ V) (x : ι → ℤˣ) :
    otherPt a V (Sum.elim (Function.update x a (-x a)) fun k => x k) = x := by
  funext k
  by_cases hk : k ∈ V
  · rw [otherPt_of_mem a _ hk]
    rfl
  · by_cases hka : k = a
    · rw [hka, otherPt_self haV, Sum.elim_inl, Function.update_self, neg_neg]
    · rw [otherPt_of_notMem _ hk hka, Sum.elim_inl, Function.update_of_ne hka]

/-! ### Degree of the construction -/

lemma DegLE.comp_of_degLE_chi {κ : Type*} [Fintype κ] [DecidableEq κ] {ψ : (κ → ℤˣ) → ℝ}
    {k : ℕ} (hψ : DegLE ψ k) (g : (ι → ℤˣ) → κ → ℤˣ)
    (hg : ∀ S : Finset κ, DegLE (fun x => chi S (g x)) S.card) :
    DegLE (fun x => ψ (g x)) k := by
  refine DegLE.congr ?_ (fun x => (fourier_expansion ψ (g x)).symm)
  refine DegLE.sum fun S _ => ?_
  by_cases hS : fourier ψ S = 0
  · exact (degLE_zero_fun _).congr fun x => by rw [hS, zero_mul]
  · exact ((hg S).mono (not_lt.mp fun h => hS (hψ S h))).const_mul _

lemma degLE_chi_flip (i : ι) (S : Finset ι) : DegLE (fun x => chi S (flip i x)) S.card := by
  by_cases hi : i ∈ S
  · exact ((degLE_chi S).const_mul (-1)).congr fun x => by rw [chi_flip_of_mem hi]; ring
  · exact (degLE_chi S).congr fun x => (chi_flip_of_notMem hi x).symm

lemma degLE_chi_glue (V : Finset ι) (z : ι → ℤˣ) (S : Finset ι) :
    DegLE (fun x => chi S (glue V z x)) S.card :=
  (((degLE_chi (S \ V)).const_mul (chi (S ∩ V) z)).congr fun x => (chi_glue S V z x).symm).mono
    (card_le_card sdiff_subset)

lemma degLE_chi_update (a b : ι) (ε : ℤˣ) (S : Finset ι) :
    DegLE (fun x => chi S (Function.update x a (ε * x b))) S.card := by
  by_cases ha : a ∈ S
  · have h := ((degLE_chi {b}).mul (degLE_chi (S.erase a))).const_mul (sgn ε)
    refine (h.congr fun x => ?_).mono ?_
    · rw [chi_update_of_mem ha, sgn_mul, chi_singleton]
      ring
    · rw [card_singleton, card_erase_of_mem ha]
      have := card_pos.mpr ⟨a, ha⟩
      omega
  · exact (degLE_chi S).congr fun x => (chi_update_of_notMem ha x _).symm

noncomputable def avgOff (V : Finset ι) (φ : (ι → ℤˣ) → ℝ) (x : ι → ℤˣ) : ℝ :=
  ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ z, φ (glue V z x)

lemma degLE_avgOff {φ : (ι → ℤˣ) → ℝ} {k : ℕ} (hφ : DegLE φ k) (V : Finset ι) :
    DegLE (avgOff V φ) k :=
  (DegLE.sum fun z _ => hφ.comp_of_degLE_chi (glue V z) (degLE_chi_glue V z)).const_mul _

lemma avgOff_congr (V : Finset ι) (φ : (ι → ℤˣ) → ℝ) {x y : ι → ℤˣ}
    (hxy : ∀ k ∉ V, x k = y k) : avgOff V φ x = avgOff V φ y := by
  unfold avgOff
  congr 1
  refine sum_congr rfl fun z _ => congrArg φ (funext fun k => ?_)
  unfold glue
  split_ifs with hk
  · rfl
  · exact hxy k hk

lemma avgOff_eq_self (V : Finset ι) (φ : (ι → ℤˣ) → ℝ) {x : ι → ℤˣ}
    (hx : ∀ z, φ (glue V z x) = φ x) : avgOff V φ x = φ x := by
  rw [avgOff, sum_congr rfl fun z _ => hx z, sum_const, card_univ, card_cube, nsmul_eq_mul]
  push_cast
  field_simp

def dblIdx (V : Finset ι) : ι ↪ ι ⊕ V where
  toFun j := if h : j ∈ V then Sum.inr ⟨j, h⟩ else Sum.inl j
  inj' j k hjk := by
    by_cases hj : j ∈ V <;> by_cases hk : k ∈ V <;> simp_all

lemma dblIdx_apply (V : Finset ι) (j : ι) :
    dblIdx V j = if h : j ∈ V then Sum.inr ⟨j, h⟩ else Sum.inl j :=
  rfl

lemma otherPt_eq_flip_dblIdx {a : ι} {V : Finset ι} (haV : a ∉ V) (w : ι ⊕ V → ℤˣ) :
    otherPt a V w = flip a (fun j => w (dblIdx V j)) := by
  funext k
  by_cases hka : k = a
  · rw [hka, otherPt_self haV, flip, Function.update_self, dblIdx_apply, dite_eq_right haV]
  · rw [flip, Function.update_of_ne hka, dblIdx_apply]
    by_cases hk : k ∈ V
    · rw [otherPt_of_mem a w hk, dite_eq_left hk]
    · rw [otherPt_of_notMem w hk hka, dite_eq_right hk]

lemma toReal_dbl (a b : ι) (ε : ℤˣ) (V : Finset ι) (f : (ι → ℤˣ) → ℤˣ) :
    toReal (dbl a b ε V f) = dbl a b ε V (toReal f) := by
  funext w
  simp only [toReal, dbl]
  split_ifs <;> rfl

/-- The construction of (7) keeps the degree. -/
theorem degLE_dbl (f : (ι → ℤˣ) → ℤˣ) {d : ℕ} (hf : DegLE (toReal f) d) {a b : ι} (hab : a ≠ b)
    (ε : ℤˣ) {V : Finset ι} (haV : a ∉ V) (hbV : b ∉ V)
    (hV : Disjoint V (relSet (onSide a b (-ε) f))) :
    DegLE (toReal (dbl a b ε V f)) d := by
  have hE := degLE_avgOff hf V
  have hu : DegLE (fun x => toReal f x - avgOff V (toReal f) x) d :=
    (hf.add (hE.const_mul (-1))).congr fun x => by ring
  have hEside : ∀ x : ι → ℤˣ, x a * x b ≠ ε → avgOff V (toReal f) x = toReal f x := by
    intro x hx
    have hx' : x a * x b = -ε := Int.units_ne_iff_eq_neg.mp hx
    refine avgOff_eq_self V _ fun z => ?_
    have hg : glue V z x a * glue V z x b = -ε := by
      simpa only [glue, ite_eq_right haV, ite_eq_right hbV] using hx'
    simp only [toReal]
    rw [← onSide_of_mul_eq f hg, ← onSide_of_mul_eq f hx']
    exact congrArg sgn (apply_eq_of_disjoint_relSet hV fun k hk => ite_eq_right hk)
  have h1 : DegLE (fun w : ι ⊕ V → ℤˣ =>
      avgOff V (toReal f) (Function.update (fun j => w (Sum.inl j)) a (ε * w (Sum.inl b)))) d :=
    (hE.comp_of_degLE_chi (fun x => Function.update x a (ε * x b))
      (degLE_chi_update a b ε)).comp_embedding Function.Embedding.inl
  have h2 : DegLE (fun w : ι ⊕ V → ℤˣ => toReal f (fun j => w (Sum.inl j)) -
      avgOff V (toReal f) (fun j => w (Sum.inl j))) d :=
    hu.comp_embedding Function.Embedding.inl
  have h3 : DegLE (fun w : ι ⊕ V → ℤˣ =>
      toReal f (otherPt a V w) - avgOff V (toReal f) (otherPt a V w)) d :=
    ((hu.comp_of_degLE_chi (flip a) (degLE_chi_flip a)).comp_embedding (dblIdx V)).congr
      fun w => by simp only [otherPt_eq_flip_dblIdx haV]
  refine ((h1.add h2).add h3).congr fun w => ?_
  rw [toReal_dbl]
  by_cases h : w (Sum.inl a) * w (Sum.inl b) = ε
  · have hx : Function.update (fun j => w (Sum.inl j)) a (ε * w (Sum.inl b)) =
        fun j => w (Sum.inl j) := by
      rw [← units_mul_eq_iff_eq_mul.mp h]
      exact Function.update_eq_self _ _
    have hy : otherPt a V w a * otherPt a V w b ≠ ε := by
      rw [otherPt_mul_otherPt hab haV hbV, h]
      exact neg_units_ne_self ε
    rw [dbl_of_mul_eq _ h, hx, hEside (otherPt a V w) hy]
    ring
  · have hxy : ∀ k ∉ V, Function.update (fun j => w (Sum.inl j)) a (ε * w (Sum.inl b)) k =
        otherPt a V w k := by
      intro k hk
      by_cases hka : k = a
      · rw [hka, Function.update_self, otherPt_self haV, units_mul_ne_iff_eq_neg_mul.mp h,
          neg_mul, neg_neg]
      · rw [Function.update_of_ne hka, otherPt_of_notMem w hk hka]
    rw [dbl_of_mul_ne _ h, hEside (fun j => w (Sum.inl j)) h, avgOff_congr V _ hxy]
    ring

/-! ### Relevant variables of the construction -/

lemma inl_mem_relSet_dbl_of_ne (f : (ι → ℤˣ) → ℤˣ) {a b : ι} (hab : a ≠ b) (ε : ℤˣ)
    {V : Finset ι} (haV : a ∉ V) (hbV : b ∉ V) {j : ι} (hja : j ≠ a) (hjb : j ≠ b) :
    Sum.inl j ∈ relSet (dbl a b ε V f) ↔ j ∈ relSet (onSide a b ε f) := by
  rw [mem_relSet, mem_relSet, isRel_onSide_iff f hab ε hja hjb]
  constructor
  · rintro ⟨w, hw⟩
    by_cases hjV : j ∈ V
    · rw [dbl_update_inl_of_mem f ε haV hbV hjV] at hw
      by_cases h : w (Sum.inl a) * w (Sum.inl b) = ε
      · rw [ite_eq_left h, dbl_of_mul_eq f h] at hw
        exact ⟨_, h, hw⟩
      · rw [ite_eq_right h, dbl_of_mul_ne f h] at hw
        exact absurd rfl hw
    · rw [dbl_update_inl_of_notMem f ε hja hjb hjV] at hw
      by_cases h : w (Sum.inl a) * w (Sum.inl b) = ε
      · rw [dbl_of_mul_eq _ h, dbl_of_mul_eq _ h] at hw
        exact ⟨_, h, hw⟩
      · rw [dbl_of_mul_ne _ h, dbl_of_mul_ne _ h] at hw
        refine ⟨otherPt a V w, ?_, ?_⟩
        · rw [otherPt_mul_otherPt hab haV hbV, Int.units_ne_iff_eq_neg.mp h, neg_neg]
        · rwa [flip, otherPt_of_notMem w hjV hja]
  · rintro ⟨x, hx, hne⟩
    refine ⟨Sum.elim x fun _ => 1, ?_⟩
    have hw : (Sum.elim x fun _ => 1 : ι ⊕ V → ℤˣ) (Sum.inl a) *
        (Sum.elim x fun _ => 1 : ι ⊕ V → ℤˣ) (Sum.inl b) = ε := hx
    rw [dbl_of_mul_eq f ((side_update_inl _ hja hjb _).trans hw), dbl_of_mul_eq f hw,
      inl_update_inl]
    exact hne

lemma inr_mem_relSet_dbl_of_ne (f : (ι → ℤˣ) → ℤˣ) {a b : ι} (hab : a ≠ b) (ε : ℤˣ)
    {V : Finset ι} (haV : a ∉ V) (hbV : b ∉ V) (j : V) :
    Sum.inr j ∈ relSet (dbl a b ε V f) ↔ (j : ι) ∈ relSet (onSide a b ε f) := by
  have hja : (j : ι) ≠ a := fun h => haV (h ▸ j.2)
  have hjb : (j : ι) ≠ b := fun h => hbV (h ▸ j.2)
  rw [mem_relSet, mem_relSet, isRel_onSide_iff f hab ε hja hjb]
  constructor
  · rintro ⟨w, hw⟩
    rw [dbl_update_inr] at hw
    by_cases h : w (Sum.inl a) * w (Sum.inl b) = ε
    · rw [ite_eq_left h, dbl_of_mul_eq f h] at hw
      exact absurd rfl hw
    · rw [ite_eq_right h, dbl_of_mul_ne f h] at hw
      refine ⟨otherPt a V w, ?_, ?_⟩
      · rw [otherPt_mul_otherPt hab haV hbV, Int.units_ne_iff_eq_neg.mp h, neg_neg]
      · rwa [flip, otherPt_of_mem a w j.2]
  · rintro ⟨x, hx, hne⟩
    refine ⟨Sum.elim (Function.update x a (-x a)) fun k => x k, ?_⟩
    have hw : (Sum.elim (Function.update x a (-x a)) fun k => x k : ι ⊕ V → ℤˣ) (Sum.inl a) *
        (Sum.elim (Function.update x a (-x a)) fun k => x k : ι ⊕ V → ℤˣ) (Sum.inl b) ≠ ε := by
      rw [Sum.elim_inl, Sum.elim_inl, Function.update_self, Function.update_of_ne hab.symm,
        neg_mul, hx]
      exact neg_units_ne_self ε
    rw [dbl_update_inr, ite_eq_right hw, dbl_of_mul_ne f hw, otherPt_elim haV]
    exact hne

lemma inl_a_mem_relSet_dbl (f : (ι → ℤˣ) → ℤˣ) {a b : ι} (hab : a ≠ b) (ε : ℤˣ) {V : Finset ι}
    (haV : a ∉ V) (hbV : b ∉ V) (hV : (V ∩ relSet (onSide a b ε f)).Nonempty) :
    Sum.inl a ∈ relSet (dbl a b ε V f) ∧ Sum.inl b ∈ relSet (dbl a b ε V f) := by
  obtain ⟨j, hj⟩ := hV
  rw [mem_inter] at hj
  have hja : j ≠ a := fun h => haV (h ▸ hj.1)
  have hjb : j ≠ b := fun h => hbV (h ▸ hj.1)
  obtain ⟨x, hx, hne⟩ := (isRel_onSide_iff f hab ε hja hjb).mp (mem_relSet.mp hj.2)
  obtain ⟨w, rfl⟩ : ∃ w : ι ⊕ V → ℤˣ, (fun k => w (Sum.inl k)) = x :=
    ⟨Sum.elim x fun _ => 1, rfl⟩
  have key : ∀ c, (c = a ∨ c = b) → Sum.inl c ∈ relSet (dbl a b ε V f) := by
    intro c hc
    have hcj : (Sum.inl c : ι ⊕ V) ≠ Sum.inl j := by
      rcases hc with rfl | rfl
      · simpa using hja.symm
      · simpa using hjb.symm
    have hflip : ∀ u : ι ⊕ V → ℤˣ,
        Function.update u (Sum.inl c) (-u (Sum.inl c)) (Sum.inl a) *
          Function.update u (Sum.inl c) (-u (Sum.inl c)) (Sum.inl b) =
          -(u (Sum.inl a) * u (Sum.inl b)) := by
      intro u
      rcases hc with rfl | rfl
      · rw [Function.update_self, Function.update_of_ne (by simpa using hab.symm), neg_mul]
      · rw [Function.update_self, Function.update_of_ne (by simpa using hab), mul_neg]
    rw [mem_relSet]
    by_contra hcon
    simp only [IsRel, not_exists, not_not] at hcon
    have hs₁ : Function.update w (Sum.inl c) (-w (Sum.inl c)) (Sum.inl a) *
        Function.update w (Sum.inl c) (-w (Sum.inl c)) (Sum.inl b) ≠ ε := by
      rw [hflip, hx]
      exact neg_units_ne_self ε
    have e1 := hcon w
    rw [dbl_of_mul_ne f hs₁, dbl_of_mul_eq f hx] at e1
    have e2 := hcon (Function.update w (Sum.inl j) (-w (Sum.inl j)))
    rw [dbl_update_inl_of_mem f ε haV hbV hj.1, ite_eq_left hx,
      Function.update_of_ne hcj, Function.update_comm hcj.symm,
      dbl_update_inl_of_mem f ε haV hbV hj.1, ite_eq_right hs₁, e1] at e2
    exact hne e2.symm
  exact ⟨key a (Or.inl rfl), key b (Or.inr rfl)⟩

/-- The relevant variables of `f` other than `a, b` are relevant on one of the two sides. -/
lemma card_relSet_le_sides (f : (ι → ℤˣ) → ℤˣ) {a b : ι} (hab : a ≠ b) :
    (relSet f).card ≤
      2 + (onBoth f a b).card + (onlyOn f a b 1).card + (onlyOn f a b (-1)).card := by
  have hsub : relSet f ⊆ ({a, b} ∪ onBoth f a b) ∪ onlyOn f a b 1 ∪ onlyOn f a b (-1) := by
    intro j hj
    by_cases hjab : j = a ∨ j = b
    · simp only [mem_union, mem_insert, mem_singleton]
      tauto
    push Not at hjab
    obtain ⟨x, hx⟩ := mem_relSet.mp hj
    have hside : ∀ ε : ℤˣ, x a * x b = ε → j ∈ relSet (onSide a b ε f) := fun ε hε =>
      mem_relSet.mpr ((isRel_onSide_iff f hab ε hjab.1 hjab.2).mpr ⟨x, hε, hx⟩)
    have h1 : j ∈ relSet (onSide a b 1 f) ∨ j ∈ relSet (onSide a b (-1) f) := by
      rcases Int.units_eq_one_or (x a * x b) with h | h
      · exact Or.inl (hside 1 h)
      · exact Or.inr (hside (-1) h)
    simp only [onBoth, onlyOn, neg_neg, mem_union, mem_sdiff, mem_inter, mem_insert,
      mem_singleton]
    tauto
  calc (relSet f).card
      ≤ (({a, b} ∪ onBoth f a b) ∪ onlyOn f a b 1 ∪ onlyOn f a b (-1)).card := card_le_card hsub
    _ ≤ ({a, b} ∪ onBoth f a b ∪ onlyOn f a b 1).card + (onlyOn f a b (-1)).card :=
        card_union_le _ _
    _ ≤ ({a, b} ∪ onBoth f a b).card + (onlyOn f a b 1).card + (onlyOn f a b (-1)).card := by
        gcongr
        exact card_union_le _ _
    _ ≤ ({a, b} : Finset ι).card + (onBoth f a b).card + (onlyOn f a b 1).card +
          (onlyOn f a b (-1)).card := by
        gcongr
        exact card_union_le _ _
    _ ≤ 2 + (onBoth f a b).card + (onlyOn f a b 1).card + (onlyOn f a b (-1)).card := by
        gcongr
        exact card_le_two

lemma notMem_onlyOn_left (f : (ι → ℤˣ) → ℤˣ) (a b : ι) (ε : ℤˣ) : a ∉ onlyOn f a b ε := by
  simp [onlyOn]

lemma notMem_onlyOn_right (f : (ι → ℤˣ) → ℤˣ) (a b : ι) (ε : ℤˣ) : b ∉ onlyOn f a b ε := by
  simp [onlyOn]

lemma onlyOn_subset (f : (ι → ℤˣ) → ℤˣ) (a b : ι) (ε : ℤˣ) :
    onlyOn f a b ε ⊆ relSet (onSide a b ε f) := fun j hj => by
  simp only [onlyOn, mem_sdiff] at hj
  exact hj.1.1

lemma disjoint_onlyOn (f : (ι → ℤˣ) → ℤˣ) (a b : ι) (ε : ℤˣ) :
    Disjoint (onlyOn f a b ε) (relSet (onSide a b (-ε) f)) := by
  rw [disjoint_left]
  intro j hj
  simp only [onlyOn, mem_sdiff] at hj
  exact hj.1.2

/-- The count of (7): `2 + n' + 2 |V_ε|` relevant variables. -/
theorem card_relSet_dbl (f : (ι → ℤˣ) → ℤˣ) {a b : ι} (hab : a ≠ b) (ε : ℤˣ)
    (hne : (onlyOn f a b ε).Nonempty) :
    (relSet (dbl a b ε (onlyOn f a b ε) f)).card =
      2 + (onBoth f a b).card + 2 * (onlyOn f a b ε).card := by
  have haV := notMem_onlyOn_left f a b ε
  have hbV := notMem_onlyOn_right f a b ε
  have hsub := onlyOn_subset f a b ε
  have hab' := inl_a_mem_relSet_dbl f hab ε haV hbV (by rwa [inter_eq_left.mpr hsub])
  have hrel : relSet (dbl a b ε (onlyOn f a b ε) f) =
      (insert a (insert b (relSet (onSide a b ε f) \ {a, b}))).disjSum univ := by
    ext i
    rcases i with k | k
    · rw [inl_mem_disjSum]
      by_cases hka : k = a
      · rw [hka]
        simp [hab'.1]
      by_cases hkb : k = b
      · rw [hkb]
        simp [hab'.2]
      rw [inl_mem_relSet_dbl_of_ne f hab ε haV hbV hka hkb]
      simp [hka, hkb]
    · rw [inr_mem_disjSum, inr_mem_relSet_dbl_of_ne f hab ε haV hbV]
      simp [hsub k.2]
  have hsplit : (relSet (onSide a b ε f) \ {a, b}).card =
      (onBoth f a b).card + (onlyOn f a b ε).card := by
    rw [← card_inter_add_card_sdiff (relSet (onSide a b ε f) \ {a, b})
      (relSet (onSide a b (-ε) f))]
    congr 2
    · ext k
      rcases Int.units_eq_one_or ε with rfl | rfl <;>
        simp only [onBoth, neg_neg, mem_inter, mem_sdiff] <;> tauto
    · ext k
      simp only [onlyOn, mem_sdiff]
      tauto
  rw [hrel, card_disjSum, card_univ, Fintype.card_coe, card_insert_of_notMem,
    card_insert_of_notMem, hsplit]
  · ring
  · simp
  · simp [hab]

lemma card_onlyOn_le (f : (ι → ℤˣ) → ℤˣ) {d : ℕ} (hf : IsMax d f) {a b : ι} (hab : a ≠ b)
    (ε : ℤˣ) : (onlyOn f a b ε).card ≤ (onlyOn f a b (-ε)).card := by
  rcases (onlyOn f a b ε).eq_empty_or_nonempty with h | hne
  · simp [h]
  have h1 := card_relSet_le_R _ (degLE_dbl f hf.1 hab ε (notMem_onlyOn_left f a b ε)
    (notMem_onlyOn_right f a b ε) (disjoint_onlyOn f a b ε))
  rw [card_relSet_dbl f hab ε hne] at h1
  have h2 := card_relSet_le_sides f hab
  rw [hf.2] at h2
  rcases Int.units_eq_one_or ε with rfl | rfl
  · omega
  · rw [neg_neg]
    omega

/-- (7): `|V_1| = |V_{-1}|` for a maximizer. -/
theorem card_onlyOn_eq (f : (ι → ℤˣ) → ℤˣ) {d : ℕ} (hf : IsMax d f) {a b : ι} (hab : a ≠ b) :
    (onlyOn f a b 1).card = (onlyOn f a b (-1)).card :=
  le_antisymm (card_onlyOn_le f hf hab 1) (by simpa using card_onlyOn_le f hf hab (-1))

/-- (7): if `V_ε ≠ ∅`, the side `x_a x_b = ε` used twice gives a maximizer. -/
theorem isMax_dbl (f : (ι → ℤˣ) → ℤˣ) {d : ℕ} (hf : IsMax d f) {a b : ι} (hab : a ≠ b) (ε : ℤˣ)
    (hne : (onlyOn f a b ε).Nonempty) :
    IsMax d (dbl a b ε (onlyOn f a b ε) f) := by
  have hdeg := degLE_dbl f hf.1 hab ε (notMem_onlyOn_left f a b ε)
    (notMem_onlyOn_right f a b ε) (disjoint_onlyOn f a b ε)
  refine ⟨hdeg, le_antisymm (card_relSet_le_R _ hdeg) ?_⟩
  rw [card_relSet_dbl f hab ε hne, ← hf.2]
  have h2 := card_relSet_le_sides f hab
  have h3 := card_onlyOn_eq f hf hab
  rcases Int.units_eq_one_or ε with rfl | rfl <;> omega

/-! ### Fourier coefficients of the construction -/

/-- (8): `E(φ w_T | w_e = ε) = φ̂(T) + ε φ̂(T ∪ e)`. -/
theorem sum_side_mul_chi (φ : (ι → ℤˣ) → ℝ) {a b : ι} (hab : a ≠ b) (ε : ℤˣ) {T : Finset ι}
    (hTa : a ∉ T) (hTb : b ∉ T) :
    (2 : ℝ) / 2 ^ Fintype.card ι * ∑ x ∈ univ.filter (fun x : ι → ℤˣ => x a * x b = ε),
      φ x * chi T x = fourier φ T + sgn ε * fourier φ (insert a (insert b T)) := by
  have hchi : ∀ x : ι → ℤˣ, chi (insert a (insert b T)) x = sgn (x a) * sgn (x b) * chi T x := by
    intro x
    rw [chi, prod_insert (by simp [hab, hTa]), prod_insert hTb, ← mul_assoc]
    rfl
  have key : ∀ x : ι → ℤˣ, (if x a * x b = ε then φ x * chi T x else 0) =
      (φ x * chi T x + sgn ε * (φ x * chi (insert a (insert b T)) x)) / 2 := by
    intro x
    have ha := sgn_mul_self (x a)
    have hb := sgn_mul_self (x b)
    rw [hchi]
    split_ifs with h
    · rw [← h, sgn_mul]
      linear_combination (-(φ x * chi T x) / 2 * sgn (x b) ^ 2) * ha +
        (-(φ x * chi T x) / 2) * hb
    · rw [sgn_eq_neg_of_ne h, sgn_mul]
      linear_combination (φ x * chi T x / 2 * sgn (x b) ^ 2) * ha + (φ x * chi T x / 2) * hb
  rw [sum_filter, sum_congr rfl fun x _ => key x, ← sum_div, sum_add_distrib, ← mul_sum,
    sum_mul_chi_eq, sum_mul_chi_eq]
  field_simp

lemma sum_comp_inl_eq (V : Finset ι) (G : (ι → ℤˣ) → ℝ) :
    ∑ w : ι ⊕ V → ℤˣ, G (fun j => w (Sum.inl j)) = 2 ^ V.card * ∑ x, G x := by
  rw [← (Equiv.sumArrowEquivProdArrow ι V ℤˣ).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.sumArrowEquivProdArrow_symm_apply_inl, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_units_int, Fintype.card_coe, nsmul_eq_mul, ← mul_sum]
  push_cast
  ring

def dblSwap (a : ι) (V : Finset ι) (w : ι ⊕ V → ℤˣ) : ι ⊕ V → ℤˣ :=
  Sum.elim (otherPt a V w) fun j : V => w (Sum.inl (j : ι))

lemma dblSwap_involutive {a : ι} {V : Finset ι} (haV : a ∉ V) :
    Function.Involutive (dblSwap a V) := by
  intro w
  funext i
  rcases i with k | k
  · simp only [dblSwap, Sum.elim_inl]
    by_cases hk : k ∈ V
    · rw [otherPt_of_mem a _ hk]
      rfl
    · by_cases hka : k = a
      · rw [hka, otherPt_self haV, Sum.elim_inl, otherPt_self haV, neg_neg]
      · rw [otherPt_of_notMem _ hk hka, Sum.elim_inl, otherPt_of_notMem _ hk hka]
  · simp only [dblSwap, Sum.elim_inr]
    exact otherPt_of_mem a w k.2

lemma sum_otherPt_eq {a b : ι} (hab : a ≠ b) {V : Finset ι} (haV : a ∉ V) (hbV : b ∉ V)
    (H : ℤˣ → (ι → ℤˣ) → ℝ) :
    ∑ w : ι ⊕ V → ℤˣ, H (w (Sum.inl a) * w (Sum.inl b)) (otherPt a V w) =
      ∑ w : ι ⊕ V → ℤˣ, H (-(w (Sum.inl a) * w (Sum.inl b))) (fun j => w (Sum.inl j)) := by
  refine Fintype.sum_equiv ((dblSwap_involutive haV).toPerm _) _ _ fun w => ?_
  show _ = H (-(otherPt a V w a * otherPt a V w b)) (otherPt a V w)
  rw [otherPt_mul_otherPt hab haV hbV, neg_neg]

lemma sum_dbl_mul_chi (φ : (ι → ℤˣ) → ℝ) (a b : ι) (ε : ℤˣ) (V : Finset ι) (T : Finset ι) :
    ∑ w, dbl a b ε V φ w * chi (T.map Function.Embedding.inl) w =
      2 ^ V.card * ∑ x : ι → ℤˣ, (if x a * x b = ε then φ x * chi T x else 0) +
      ∑ w : ι ⊕ V → ℤˣ, (if w (Sum.inl a) * w (Sum.inl b) = ε then 0
        else φ (otherPt a V w) * chi T (fun j => w (Sum.inl j))) := by
  have hsplit : ∀ w : ι ⊕ V → ℤˣ, dbl a b ε V φ w * chi (T.map Function.Embedding.inl) w =
      (if w (Sum.inl a) * w (Sum.inl b) = ε then
        φ (fun j => w (Sum.inl j)) * chi T (fun j => w (Sum.inl j)) else 0) +
      (if w (Sum.inl a) * w (Sum.inl b) = ε then 0
        else φ (otherPt a V w) * chi T (fun j => w (Sum.inl j))) := by
    intro w
    have h1 : chi (T.map Function.Embedding.inl) w = chi T (fun j => w (Sum.inl j)) :=
      (chi_comp_embedding _ T w).symm
    rw [h1]
    by_cases h : w (Sum.inl a) * w (Sum.inl b) = ε
    · rw [dbl_of_mul_eq φ h, ite_eq_left h, ite_eq_left h, add_zero]
    · rw [dbl_of_mul_ne φ h, ite_eq_right h, ite_eq_right h, zero_add]
  rw [sum_congr rfl fun w _ => hsplit w, sum_add_distrib,
    ← sum_comp_inl_eq V fun x => if x a * x b = ε then φ x * chi T x else 0]

/-- (8) for a set `T` with the same indices on both sides. -/
theorem fourier_dbl_of_disjoint (φ : (ι → ℤˣ) → ℝ) {a b : ι} (hab : a ≠ b) (ε : ℤˣ)
    {V : Finset ι} (haV : a ∉ V) (hbV : b ∉ V) {T : Finset ι} (hTa : a ∉ T) (hTb : b ∉ T)
    (hTV : Disjoint T V) :
    fourier (dbl a b ε V φ) (T.map Function.Embedding.inl) =
      fourier φ T + sgn ε * fourier φ (insert a (insert b T)) := by
  have hchi : ∀ w : ι ⊕ V → ℤˣ, chi T (fun j => w (Sum.inl j)) = chi T (otherPt a V w) := by
    intro w
    refine prod_congr rfl fun k hk => ?_
    have hka : k ≠ a := fun h => hTa (h ▸ hk)
    rw [otherPt_of_notMem w (disjoint_left.mp hTV hk) hka]
  have hswap : ∑ w : ι ⊕ V → ℤˣ, (if w (Sum.inl a) * w (Sum.inl b) = ε then 0
        else φ (otherPt a V w) * chi T (fun j => w (Sum.inl j))) =
      2 ^ V.card * ∑ x : ι → ℤˣ, (if x a * x b = ε then φ x * chi T x else 0) := by
    calc ∑ w : ι ⊕ V → ℤˣ, (if w (Sum.inl a) * w (Sum.inl b) = ε then 0
          else φ (otherPt a V w) * chi T (fun j => w (Sum.inl j)))
        = ∑ w : ι ⊕ V → ℤˣ, (fun s y => if s = ε then (0 : ℝ) else φ y * chi T y)
            (w (Sum.inl a) * w (Sum.inl b)) (otherPt a V w) :=
          sum_congr rfl fun w _ => by rw [hchi]
      _ = ∑ w : ι ⊕ V → ℤˣ, (fun s y => if s = ε then (0 : ℝ) else φ y * chi T y)
            (-(w (Sum.inl a) * w (Sum.inl b))) (fun j => w (Sum.inl j)) :=
          sum_otherPt_eq hab haV hbV fun s y => if s = ε then (0 : ℝ) else φ y * chi T y
      _ = ∑ w : ι ⊕ V → ℤˣ, (fun x => if x a * x b = ε then φ x * chi T x else 0)
            (fun j => w (Sum.inl j)) := by
          refine sum_congr rfl fun w _ => ?_
          by_cases h : w (Sum.inl a) * w (Sum.inl b) = ε
          · simp [h]
          · simp [Int.units_ne_iff_eq_neg.mp h]
      _ = 2 ^ V.card * ∑ x : ι → ℤˣ, (if x a * x b = ε then φ x * chi T x else 0) :=
          sum_comp_inl_eq V fun x => if x a * x b = ε then φ x * chi T x else 0
  rw [← sum_side_mul_chi φ hab ε hTa hTb, fourier, sum_dbl_mul_chi, hswap, sum_filter,
    Fintype.card_sum, Fintype.card_coe]
  field_simp
  ring

/-- (8) for a set `T` using an index of `V`: the value is halved. -/
theorem fourier_dbl_of_not_disjoint (φ : (ι → ℤˣ) → ℝ) {a b : ι} (hab : a ≠ b) (ε : ℤˣ)
    {V : Finset ι} (haV : a ∉ V) (hbV : b ∉ V) {T : Finset ι} (hTa : a ∉ T) (hTb : b ∉ T)
    (hTV : ¬ Disjoint T V) :
    fourier (dbl a b ε V φ) (T.map Function.Embedding.inl) =
      (fourier φ T + sgn ε * fourier φ (insert a (insert b T))) / 2 := by
  obtain ⟨j, hjT, hjV⟩ := not_disjoint_iff.mp hTV
  have hja : j ≠ a := fun h => haV (h ▸ hjV)
  have hjb : j ≠ b := fun h => hbV (h ▸ hjV)
  have hzero : ∑ w : ι ⊕ V → ℤˣ, (if w (Sum.inl a) * w (Sum.inl b) = ε then 0
      else φ (otherPt a V w) * chi T (fun k => w (Sum.inl k))) = 0 := by
    refine sum_eq_zero_of_flip_neg (Sum.inl j) _ fun w => ?_
    have hs : flip (Sum.inl j) w (Sum.inl a) * flip (Sum.inl j) w (Sum.inl b) =
        w (Sum.inl a) * w (Sum.inl b) := side_update_inl w hja hjb _
    have ho : otherPt a V (flip (Sum.inl j) w) = otherPt a V w :=
      otherPt_update_inl_of_mem a w hjV _
    have hc : chi T (fun k => flip (Sum.inl j) w (Sum.inl k)) =
        -chi T (fun k => w (Sum.inl k)) := by
      rw [show (fun k => flip (Sum.inl j) w (Sum.inl k)) = flip j (fun k => w (Sum.inl k)) from
        inl_update_inl w j _, chi_flip_of_mem hjT]
    simp only [hs, ho, hc]
    split_ifs <;> ring
  rw [← sum_side_mul_chi φ hab ε hTa hTb, fourier, sum_dbl_mul_chi, hzero, add_zero, sum_filter,
    Fintype.card_sum, Fintype.card_coe]
  field_simp
  ring

/-! ### Derivatives of the construction -/

/-- The derivative at an index outside `V ∪ {a, b}` is the construction applied to the
derivative. -/
lemma deriv_dbl_inl (φ : (ι → ℤˣ) → ℝ) {a b : ι} (ε : ℤˣ) (V : Finset ι) {j : ι} (hja : j ≠ a)
    (hjb : j ≠ b) (hjV : j ∉ V) :
    deriv (Sum.inl j) (dbl a b ε V φ) = dbl a b ε V (deriv j φ) := by
  funext w
  rw [deriv, dbl_update_inl_of_notMem φ ε hja hjb hjV, dbl_update_inl_of_notMem φ ε hja hjb hjV]
  unfold dbl deriv
  split_ifs <;> rfl

/-- The derivative at an old index of `V` lives on the side `x_a x_b = ε`. -/
lemma deriv_dbl_inl_mem (φ : (ι → ℤˣ) → ℝ) {a b : ι} (ε : ℤˣ) {V : Finset ι} (haV : a ∉ V)
    (hbV : b ∉ V) {j : ι} (hjV : j ∈ V) (w : ι ⊕ V → ℤˣ) :
    deriv (Sum.inl j) (dbl a b ε V φ) w =
      if w (Sum.inl a) * w (Sum.inl b) = ε then deriv j φ (fun l => w (Sum.inl l)) else 0 := by
  rw [deriv, dbl_update_inl_of_mem φ ε haV hbV hjV, dbl_update_inl_of_mem φ ε haV hbV hjV]
  split_ifs
  · rfl
  · ring

set_option linter.unusedVariables false in
/-- The derivative at a new index lives on the side `x_a x_b = -ε`. -/
lemma deriv_dbl_inr (φ : (ι → ℤˣ) → ℝ) {a b : ι} (ε : ℤˣ) {V : Finset ι} (haV : a ∉ V)
    (hbV : b ∉ V) (j : V) (w : ι ⊕ V → ℤˣ) :
    deriv (Sum.inr j) (dbl a b ε V φ) w =
      if w (Sum.inl a) * w (Sum.inl b) = ε then 0 else deriv (j : ι) φ (otherPt a V w) := by
  rw [deriv, dbl_update_inr, dbl_update_inr]
  split_ifs
  · ring
  · rfl

end MaximalRelevantVariables
