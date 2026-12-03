module

public import MaximalRelevantVariables.Lemma4

/-!
# Lemma 7

Among the partitions of Lemma 4 (with labels), choose one maximizing the potential
`∑_y |I_y|²`, where `I_y` is the set of sets of the partition whose derivative depends on `y`.
Then for every `y` and every `S` with `1̂_{B_y}(S) ≠ 0`, where `B_y = ⋃_{j ∈ I_y} A_j`, the
character `w_S` is constant on `B_y` and on `{D_y f ≠ 0}`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MaximalRelevantVariables

open Finset

section Bind

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {f : (κ → ℤˣ) → ℤˣ} {c m : ℕ}

open Classical in
/-- The indicator of the union `B_y` of the sets of a partition whose derivative depends on
`y`. -/
noncomputable def Partition.bind (P : Partition f c m) (y : κ) (x : κ → ℤˣ) : ℝ :=
  if ∃ j, y ∈ rel (deriv (P.idx j) (toReal f)) ∧ x ∈ P.A j then 1 else 0

end Bind

namespace L7

section Maps

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma inl_mem_map_swapInl {a b : κ} {R V : Finset κ} {y : κ} :
    (Sum.inl y : κ ⊕ V) ∈ R.map (swapInl a b V) ↔ Equiv.swap a b y ∈ R := by
  have h : (Sum.inl y : κ ⊕ V) = swapInl a b V (Equiv.swap a b y) := by
    rw [swapInl_apply, Equiv.swap_apply_self]
  rw [h, Finset.mem_map']

lemma inr_notMem_map_swapInl {a b : κ} {R V : Finset κ} (u : V) :
    (Sum.inr u : κ ⊕ V) ∉ R.map (swapInl a b V) := by
  rw [Finset.mem_map]
  rintro ⟨k, -, hk⟩
  rw [swapInl_apply] at hk
  exact Sum.inl_ne_inr hk

lemma inr_notMem_map_inl {R V : Finset κ} (u : V) :
    (Sum.inr u : κ ⊕ V) ∉ R.map Function.Embedding.inl := by
  rw [Finset.mem_map]
  rintro ⟨k, -, hk⟩
  exact Sum.inl_ne_inr hk

lemma inl_mem_map_inl {R V : Finset κ} {y : κ} :
    (Sum.inl y : κ ⊕ V) ∈ R.map Function.Embedding.inl ↔ y ∈ R := by
  have h : (Sum.inl y : κ ⊕ V) = Function.Embedding.inl y := rfl
  rw [h, Finset.mem_map']

lemma inl_mem_map_dblIdx {R V : Finset κ} {y : κ} :
    (Sum.inl y : κ ⊕ V) ∈ R.map (dblIdx V) ↔ y ∈ R ∧ y ∉ V := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨k, hk, hky⟩
    rw [dblIdx_apply] at hky
    by_cases hkV : k ∈ V
    · rw [dite_eq_left hkV] at hky
      exact absurd hky Sum.inr_ne_inl
    · rw [dite_eq_right hkV] at hky
      obtain rfl := Sum.inl_injective hky
      exact ⟨hk, hkV⟩
  · rintro ⟨hy, hyV⟩
    exact ⟨y, hy, by rw [dblIdx_apply, dite_eq_right hyV]⟩

lemma inr_mem_map_dblIdx {R V : Finset κ} (u : V) :
    (Sum.inr u : κ ⊕ V) ∈ R.map (dblIdx V) ↔ u.1 ∈ R := by
  have h : (Sum.inr u : κ ⊕ V) = dblIdx V u.1 := by rw [dblIdx_apply, dite_eq_left u.2]
  rw [h, Finset.mem_map']

end Maps

section Setup

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {L : Type*} {I₀ : ℝ} {r₀ c d : ℕ}
  {f : (κ → ℤˣ) → ℤˣ} {J : Finset κ} {lab : κ → L} {a b : κ}

/-- The family of (7): the old indices off `V'`, and new copies of the indices of `V`. -/
def dblFam (J V V' : Finset κ) : Finset (κ ⊕ V) :=
  (J.filter (· ∉ V')).disjSum (J.subtype (· ∈ V))

lemma inl_mem_dblFam {J V V' : Finset κ} {l : κ} :
    (Sum.inl l : κ ⊕ V) ∈ dblFam J V V' ↔ l ∈ J ∧ l ∉ V' := by
  rw [dblFam, Finset.inl_mem_disjSum, Finset.mem_filter]

lemma inr_mem_dblFam {J V V' : Finset κ} {v : V} :
    (Sum.inr v : κ ⊕ V) ∈ dblFam J V V' ↔ v.1 ∈ J := by
  rw [dblFam, Finset.inr_mem_disjSum, Finset.mem_subtype]

/-- A maximizer with a good family, and two distinct indices linked in one of its flats. -/
structure Setup (d : ℕ) (I₀ : ℝ) (r₀ c : ℕ) (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ)
    (lab : κ → L) (a b : κ) : Prop where
  hf : IsMax d f
  hJ : Good I₀ r₀ c f J lab
  hI : 0 < I₀
  hab : a ≠ b
  link : ∃ j₀ ∈ J, Linked (supp (deriv j₀ (toReal f))) a b

namespace Setup

variable (H : Setup d I₀ r₀ c f J lab a b)
include H

lemma hne {l : κ} (hl : l ∈ J) : (supp (deriv l (toReal f))).Nonempty :=
  H.hJ.supp_nonempty H.hI hl

lemma haJ : a ∉ J := by
  obtain ⟨j₀, hj₀, hlink⟩ := H.link
  exact fun h => H.hJ.notMem_rel a h j₀ hj₀ (mem_rel_of_linked H.hab hlink (H.hne hj₀))

lemma hbJ : b ∉ J := by
  obtain ⟨j₀, hj₀, hlink⟩ := H.link
  exact fun h =>
    H.hJ.notMem_rel b h j₀ hj₀ (mem_rel_of_linked H.hab.symm hlink.symm (H.hne hj₀))

lemma hla {l : κ} (hl : l ∈ J) : l ≠ a := fun h => H.haJ (h ▸ hl)

lemma hlb {l : κ} (hl : l ∈ J) : l ≠ b := fun h => H.hbJ (h ▸ hl)

lemma hlabab : lab a = lab b := by
  obtain ⟨j₀, hj₀, hlink⟩ := H.link
  exact H.hJ.lab_of_linked j₀ hj₀ a b H.hab hlink

lemma side {ε : ℤˣ} {l : κ} (hl : l ∈ onlyOn f a b ε) {x : κ → ℤˣ}
    (hx : x ∈ supp (deriv l (toReal f))) : x a * x b = ε :=
  side_of_mem_onlyOn H.hab hl hx

lemma ab_mem {ε : ℤˣ} {l : κ} (hl : l ∈ J) (hlV : l ∈ onlyOn f a b ε) :
    a ∈ rel (deriv l (toReal f)) ∧ b ∈ rel (deriv l (toReal f)) := by
  have hlk : Linked (supp (deriv l (toReal f))) a b := fun x hx z hz =>
    (H.side hlV hx).trans (H.side hlV hz).symm
  exact ⟨mem_rel_of_linked H.hab hlk (H.hne hl),
    mem_rel_of_linked H.hab.symm hlk.symm (H.hne hl)⟩

/-- An index of `J` on neither side does not see both `a` and `b`. -/
lemma other {ε : ℤˣ} {l : κ} (hl : l ∈ J) (h1 : l ∉ onlyOn f a b ε)
    (h2 : l ∉ onlyOn f a b (-ε)) :
    a ∉ rel (deriv l (toReal f)) ∨ b ∉ rel (deriv l (toReal f)) := by
  by_contra hcon
  push Not at hcon
  have hlk := H.hJ.linked_of_lab l hl a hcon.1 b hcon.2 H.hlabab
  obtain ⟨x₀, hx₀⟩ := H.hne hl
  have hmem := mem_onlyOn_of_side H.hab (x₀ a * x₀ b) (H.hla hl) (H.hlb hl) (H.hne hl)
    fun x hx => hlk x hx x₀ hx₀
  rcases eq_or_ne (x₀ a * x₀ b) ε with h | h
  · rw [h] at hmem
    exact h1 hmem
  · rw [Int.units_ne_iff_eq_neg.mp h] at hmem
    exact h2 hmem

/-- A variable relevant on one side only is relevant only for derivatives on that side. -/
lemma onSide_of_rel {ε : ℤˣ} {y l : κ} (hy : y ∈ onlyOn f a b ε) (hl : l ∈ J)
    (hyl : y ∈ rel (deriv l (toReal f))) : l ∈ onlyOn f a b ε := by
  have hya : y ≠ a := fun h => notMem_onlyOn_left f a b ε (h ▸ hy)
  have hyb : y ≠ b := fun h => notMem_onlyOn_right f a b ε (h ▸ hy)
  have hyl' : y ≠ l := fun h => notMem_rel_deriv l _ (h ▸ hyl)
  have hnot : y ∉ relSet (onSide a b (-ε) f) := fun h =>
    Finset.disjoint_left.mp (disjoint_onlyOn f a b ε) hy h
  by_contra hlV
  by_cases hlV' : l ∈ onlyOn f a b (-ε)
  · obtain ⟨x, hx⟩ := mem_rel.mp hyl
    apply hnot
    by_cases h0 : deriv l (toReal f) x = 0
    · have hx' : flip y x ∈ supp (deriv l (toReal f)) :=
        mem_supp.mpr fun h => hx (h.trans h0.symm)
      have hs := H.side hlV' hx'
      rw [flip, Function.update_of_ne hya.symm, Function.update_of_ne hyb.symm] at hs
      exact mem_relSet_onSide_of_deriv H.hab (H.hla hl) (H.hlb hl) hya hyb hyl' hs hx
    · exact mem_relSet_onSide_of_deriv H.hab (H.hla hl) (H.hlb hl) hya hyb hyl'
        (H.side hlV' (mem_supp.mpr h0)) hx
  · exact hnot (mem_relSet_onSide_of_rel H.hab (H.hla hl) (H.hlb hl) hya hyb hyl' hyl
      (H.other hl hlV hlV') (-ε))

/-- The construction of (7) at the linked indices `a, b`: a maximizer with a good family, the
sums of indicators of its flats with weights, and the relevant variables of its derivatives. -/
lemma dbl_ex (ε : ℤˣ) {V : Finset κ} (hV : V = onlyOn f a b ε) :
    IsMax d (dbl a b ε V f) ∧
      Good I₀ r₀ c (dbl a b ε V f) (dblFam J V (onlyOn f a b (-ε)))
        (Sum.elim lab fun v => lab v.1) ∧
      (∀ (wt : κ → ℝ) (w : κ ⊕ V → ℤˣ), ∑ l' ∈ dblFam J V (onlyOn f a b (-ε)),
          Sum.elim wt (fun v => wt v.1) l' *
            (if w ∈ hull (supp (deriv l' (toReal (dbl a b ε V f)))) then 1 else 0) =
        ∑ l ∈ J, wt l *
          (if dblPt a b ε V w ∈ hull (supp (deriv l (toReal f))) then 1 else 0)) ∧
      (∀ l ∈ J, l ∉ onlyOn f a b (-ε) → (l ∈ V ∨ a ∉ rel (deriv l (toReal f))) →
        rel (deriv (Sum.inl l) (toReal (dbl a b ε V f))) =
          (rel (deriv l (toReal f))).map Function.Embedding.inl) ∧
      (∀ l ∈ J, l ∉ onlyOn f a b (-ε) → l ∉ V → a ∈ rel (deriv l (toReal f)) →
        rel (deriv (Sum.inl l) (toReal (dbl a b ε V f))) =
          (rel (deriv l (toReal f))).map (swapInl a b V)) ∧
      (∀ v : V, rel (deriv (Sum.inr v) (toReal (dbl a b ε V f))) =
          (rel (deriv v.1 (toReal f))).map (dblIdx V)) := by
  obtain ⟨V', hV'⟩ : ∃ V', V' = onlyOn f a b (-ε) := ⟨_, rfl⟩
  rw [← hV']
  obtain ⟨j₀, hj₀, hlink⟩ := H.link
  have hab := H.hab
  have hne : ∀ l ∈ J, (supp (deriv l (toReal f))).Nonempty := fun l hl => H.hne hl
  have haJ := H.haJ
  have hbJ := H.hbJ
  have hla : ∀ l ∈ J, l ≠ a := fun l hl => H.hla hl
  have hlb : ∀ l ∈ J, l ≠ b := fun l hl => H.hlb hl
  have hlabab := H.hlabab
  have haV : a ∉ V := by
    rw [hV]
    exact notMem_onlyOn_left f a b ε
  have hbV : b ∉ V := by
    rw [hV]
    exact notMem_onlyOn_right f a b ε
  have hVV' : ∀ l ∈ V, l ∉ V' := by
    intro l hlV hlV'
    rw [hV] at hlV
    rw [hV'] at hlV'
    exact Finset.disjoint_left.mp (disjoint_onlyOn f a b ε) hlV (onlyOn_subset f a b (-ε) hlV')
  have hsideV : ∀ l ∈ V, ∀ x ∈ supp (deriv l (toReal f)), x a * x b = ε := by
    intro l hl x hx
    rw [hV] at hl
    exact side_of_mem_onlyOn hab hl hx
  have hsideV' : ∀ l ∈ V', ∀ x ∈ supp (deriv l (toReal f)), x a * x b = -ε := by
    intro l hl x hx
    rw [hV'] at hl
    exact side_of_mem_onlyOn hab hl hx
  have hVne : V.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne j₀ hj₀
    have hmem : j₀ ∈ onlyOn f a b (x₀ a * x₀ b) :=
      mem_onlyOn_of_side hab _ (hla j₀ hj₀) (hlb j₀ hj₀) (hne j₀ hj₀)
        fun x hx => hlink x hx x₀ hx₀
    have hc := card_onlyOn_eq f H.hf hab
    have hpos : 0 < (onlyOn f a b (x₀ a * x₀ b)).card := Finset.card_pos.mpr ⟨j₀, hmem⟩
    rw [← Finset.card_pos, hV]
    rcases Int.units_eq_one_or ε with h | h <;>
      rcases Int.units_eq_one_or (x₀ a * x₀ b) with h' | h' <;>
      rw [h] <;> rw [h'] at hpos <;> omega
  have hother : ∀ l ∈ J, l ∉ V → l ∉ V' →
      a ∉ rel (deriv l (toReal f)) ∨ b ∉ rel (deriv l (toReal f)) := by
    intro l hl hlV hlV'
    rw [hV] at hlV
    rw [hV'] at hlV'
    exact H.other hl hlV hlV'
  have hotherV : ∀ l ∈ J, l ∉ V → l ∉ V' → ∀ k ∈ rel (deriv l (toReal f)), k ∉ V := by
    intro l hl hlV hlV' k hk hkV
    have hkl : k ≠ l := fun h => notMem_rel_deriv l _ (h ▸ hk)
    have hka : k ≠ a := fun h => haV (h ▸ hkV)
    have hkb : k ≠ b := fun h => hbV (h ▸ hkV)
    have h := mem_relSet_onSide_of_rel hab (hla l hl) (hlb l hl) hka hkb hkl hk
      (hother l hl hlV hlV') (-ε)
    rw [hV] at hkV
    exact Finset.disjoint_left.mp (disjoint_onlyOn f a b ε) hkV h
  have hR1 : ∀ l ∈ V, deriv (Sum.inl l) (toReal (dbl a b ε V f)) =
      fun w => deriv l (toReal f) (sEmb Function.Embedding.inl 1 w) := by
    intro l hlV
    funext w
    rw [toReal_dbl, deriv_dbl_inl_mem (toReal f) ε haV hbV hlV w, sEmb_inl_one]
    split_ifs with h
    · rfl
    · by_contra hne'
      exact h (hsideV l hlV _ (mem_supp.mpr (Ne.symm hne')))
  have hR4 : ∀ v : V, deriv (Sum.inr v) (toReal (dbl a b ε V f)) =
      fun w => deriv (v : κ) (toReal f) (sEmb (dblIdx V) (Function.update 1 a (-1)) w) := by
    intro v
    funext w
    rw [toReal_dbl, deriv_dbl_inr (toReal f) ε haV hbV v w, sEmb_dblIdx haV]
    split_ifs with h
    · by_contra hne'
      have h' := hsideV v.1 v.2 _ (mem_supp.mpr (Ne.symm hne'))
      rw [otherPt_mul_otherPt hab haV hbV, h] at h'
      exact neg_units_ne_self ε h'
    · rfl
  have hR23 : ∀ l ∈ J, l ∉ V → ∀ (ρ : κ ↪ κ ⊕ V) (s : κ → ℤˣ),
      (∀ w, ∀ k ∈ rel (deriv l (toReal f)), sEmb ρ s w k = dblPt a b ε V w k) →
      deriv (Sum.inl l) (toReal (dbl a b ε V f)) =
        fun w => deriv l (toReal f) (sEmb ρ s w) := by
    intro l hl hlV ρ s hag
    funext w
    rw [toReal_dbl, deriv_dbl_inl (toReal f) ε V (hla l hl) (hlb l hl) hlV, dbl_eq_dblPt]
    exact dependsOn_rel _ _ _ fun k hk => (hag w k hk).symm
  have hA2 : ∀ l ∈ J, l ∉ V → l ∉ V' → a ∉ rel (deriv l (toReal f)) → ∀ w : κ ⊕ V → ℤˣ,
      ∀ k ∈ rel (deriv l (toReal f)),
        sEmb Function.Embedding.inl 1 w k = dblPt a b ε V w k := by
    intro l hl hlV hlV' ha w k hk
    have hkV : k ∉ V := hotherV l hl hlV hlV' k hk
    have hka : k ≠ a := fun h => ha (h ▸ hk)
    rw [sEmb_inl_one]
    by_cases h : w (Sum.inl a) * w (Sum.inl b) = ε
    · rw [dblPt_of_eq h]
    · rw [dblPt_of_ne h, otherPt_of_notMem w hkV hka]
  have hA3 : ∀ l ∈ J, l ∉ V → l ∉ V' → b ∉ rel (deriv l (toReal f)) → ∀ w : κ ⊕ V → ℤˣ,
      ∀ k ∈ rel (deriv l (toReal f)),
        sEmb (swapInl a b V) (Function.update 1 a ε) w k = dblPt a b ε V w k := by
    intro l hl hlV hlV' hb w k hk
    have hkV : k ∉ V := hotherV l hl hlV hlV' k hk
    have hkb : k ≠ b := fun h => hb (h ▸ hk)
    simp only [sEmb, swapInl_apply]
    by_cases hka : k = a
    · rw [hka, Equiv.swap_apply_left, Function.update_self]
      by_cases h : w (Sum.inl a) * w (Sum.inl b) = ε
      · rw [dblPt_of_eq h]
        exact (units_mul_eq_iff_eq_mul.mp h).symm
      · rw [dblPt_of_ne h, otherPt_self haV, units_mul_ne_iff_eq_neg_mul.mp h, neg_mul, neg_neg]
    · rw [Equiv.swap_apply_of_ne_of_ne hka hkb, Function.update_of_ne hka, Pi.one_apply, one_mul]
      by_cases h : w (Sum.inl a) * w (Sum.inl b) = ε
      · rw [dblPt_of_eq h]
      · rw [dblPt_of_ne h, otherPt_of_notMem w hkV hka]
  have hinl : ∀ k, (Sum.inl k : κ ⊕ V) ∈ dblFam J V V' → k ∈ J := fun k hk =>
    (inl_mem_dblFam.mp hk).1
  have hterm : ∀ w : κ ⊕ V → ℤˣ, ∀ l ∈ J,
      ((if l ∉ V' then
          (if w ∈ hull (supp (deriv (Sum.inl l) (toReal (dbl a b ε V f)))) then (1 : ℝ)
            else 0)
        else 0) +
        (if l ∈ V then (if otherPt a V w ∈ hull (supp (deriv l (toReal f))) then 1 else 0)
          else 0)) =
      if dblPt a b ε V w ∈ hull (supp (deriv l (toReal f))) then 1 else 0 := by
    intro w l hl
    by_cases hlV : l ∈ V
    · have hlV' := hVV' l hlV
      have hA := hull_side (hne l hl) (hsideV l hlV)
      have e1 : w ∈ hull (supp (deriv (Sum.inl l) (toReal (dbl a b ε V f)))) ↔
          (fun k => w (Sum.inl k)) ∈ hull (supp (deriv l (toReal f))) := by
        rw [mem_hull_supp_of_eq (hR1 l hlV) w, sEmb_inl_one]
      rw [ite_eq_left hlV', ite_eq_left hlV]
      by_cases h : w (Sum.inl a) * w (Sum.inl b) = ε
      · have hout : otherPt a V w ∉ hull (supp (deriv l (toReal f))) := fun hmem => by
          have h' := hA _ hmem
          rw [otherPt_mul_otherPt hab haV hbV, h] at h'
          exact neg_units_ne_self ε h'
        rw [ite_eq_right hout, add_zero, dblPt_of_eq h]
        exact if_congr e1 rfl rfl
      · have hout : (fun k => w (Sum.inl k)) ∉ hull (supp (deriv l (toReal f))) :=
          fun hmem => h (hA _ hmem)
        rw [ite_eq_right (mt e1.mp hout), zero_add, dblPt_of_ne h]
    · rw [ite_eq_right hlV, add_zero]
      by_cases hlV' : l ∈ V'
      · have hout : dblPt a b ε V w ∉ hull (supp (deriv l (toReal f))) := fun hmem => by
          have h' := hull_side (hne l hl) (hsideV' l hlV') _ hmem
          rw [dblPt_side hab ε haV hbV] at h'
          exact neg_units_ne_self ε h'.symm
        rw [ite_eq_right (not_not.mpr hlV'), ite_eq_right hout]
      · rw [ite_eq_left hlV']
        rcases hother l hl hlV hlV' with ha | hb
        · exact if_congr
            ((mem_hull_supp_of_eq (hR23 l hl hlV _ _ (hA2 l hl hlV hlV' ha)) w).trans
              (mem_hull_congr (hne l hl) (hA2 l hl hlV hlV' ha w))) rfl rfl
        · exact if_congr
            ((mem_hull_supp_of_eq (hR23 l hl hlV _ _ (hA3 l hl hlV hlV' hb)) w).trans
              (mem_hull_congr (hne l hl) (hA3 l hl hlV hlV' hb w))) rfl rfl
  have hFw : ∀ (wt : κ → ℝ) (w : κ ⊕ V → ℤˣ), ∑ l' ∈ dblFam J V V',
      Sum.elim wt (fun v => wt v.1) l' *
        (if w ∈ hull (supp (deriv l' (toReal (dbl a b ε V f)))) then 1 else 0) =
      ∑ l ∈ J, wt l *
        (if dblPt a b ε V w ∈ hull (supp (deriv l (toReal f))) then 1 else 0) := by
    intro wt w
    rw [dblFam, Finset.sum_disjSum]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h2 : ∑ v ∈ J.subtype (· ∈ V), wt v.1 *
        (if w ∈ hull (supp (deriv (Sum.inr v) (toReal (dbl a b ε V f)))) then (1 : ℝ)
          else 0) =
        ∑ l ∈ J.filter (· ∈ V),
          wt l * (if otherPt a V w ∈ hull (supp (deriv l (toReal f))) then 1 else 0) := by
      rw [← Finset.sum_subtype_eq_sum_filter
        (fun l => wt l *
          (if otherPt a V w ∈ hull (supp (deriv l (toReal f))) then (1 : ℝ) else 0))]
      refine Finset.sum_congr rfl fun v _ => ?_
      congr 1
      exact if_congr (by rw [mem_hull_supp_of_eq (hR4 v) w, sEmb_dblIdx haV]) rfl rfl
    rw [h2, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [← hterm w l hl]
    split_ifs <;> ring
  have hF : ∀ w, indF (dbl a b ε V f) (dblFam J V V') w = dbl a b ε V (indF f J) w := by
    intro w
    have h := hFw (fun _ => 1) w
    simp only [Sum.elim_lam_const_lam_const, one_mul] at h
    rw [dbl_eq_dblPt]
    exact h
  have hgood : Good I₀ r₀ c (dbl a b ε V f) (dblFam J V V') (Sum.elim lab fun v => lab v.1) := by
    refine good_of_rep H.hJ H.hI ?_ ?_
    · intro l' hl'
      rcases l' with l | v
      · obtain ⟨hl, hlV'⟩ := inl_mem_dblFam.mp hl'
        by_cases hlV : l ∈ V
        · exact ⟨l, hl, Function.Embedding.inl, 1, hR1 l hlV, fun k _ => rfl, hinl⟩
        · rcases hother l hl hlV hlV' with ha | hb
          · exact ⟨l, hl, Function.Embedding.inl, 1, hR23 l hl hlV _ _ (hA2 l hl hlV hlV' ha),
              fun k _ => rfl, hinl⟩
          · refine ⟨l, hl, swapInl a b V, Function.update 1 a ε,
              hR23 l hl hlV _ _ (hA3 l hl hlV hlV' hb), fun k hk => ?_, fun k hk => ?_⟩
            · have hkb : k ≠ b := fun h => hb (h ▸ hk)
              rw [swapInl_apply, Sum.elim_inl]
              by_cases hka : k = a
              · rw [hka, Equiv.swap_apply_left, hlabab]
              · rw [Equiv.swap_apply_of_ne_of_ne hka hkb]
            · rw [swapInl_apply] at hk
              have hk' := hinl _ hk
              have h1 : Equiv.swap a b k ≠ a := fun h => haJ (h ▸ hk')
              have h2 : Equiv.swap a b k ≠ b := fun h => hbJ (h ▸ hk')
              have hka : k ≠ a := fun h => h2 (by rw [h, Equiv.swap_apply_left])
              have hkb : k ≠ b := fun h => h1 (by rw [h, Equiv.swap_apply_right])
              rwa [Equiv.swap_apply_of_ne_of_ne hka hkb] at hk'
      · have hl'' := inr_mem_dblFam.mp hl'
        refine ⟨v.1, hl'', dblIdx V, Function.update 1 a (-1), hR4 v, fun k _ => ?_,
          fun k hk => ?_⟩
        · rw [dblIdx_apply]
          split_ifs <;> rfl
        · rw [dblIdx_apply] at hk
          split_ifs at hk with hkV
          · exact inr_mem_dblFam.mp hk
          · exact hinl k hk
    · intro w
      rw [hF w, dbl_eq_dblPt]
      exact H.hJ.le_one _
  refine ⟨by subst hV; exact isMax_dbl f H.hf hab ε hVne, hgood, hFw, ?_, ?_, ?_⟩
  · intro l hl hlV' h
    by_cases hlV : l ∈ V
    · rw [hR1 l hlV, rel_comp_sEmb]
    · have ha := h.resolve_left hlV
      rw [hR23 l hl hlV _ _ (hA2 l hl hlV hlV' ha), rel_comp_sEmb]
  · intro l hl hlV' hlV ha
    have hb : b ∉ rel (deriv l (toReal f)) :=
      (hother l hl hlV hlV').resolve_left (not_not.mpr ha)
    rw [hR23 l hl hlV _ _ (hA3 l hl hlV hlV' hb), rel_comp_sEmb]
  · intro v
    rw [hR4 v, rel_comp_sEmb]

/-- The new derivatives at old indices see the old variables other than `a, b` as before. -/
lemma rel_inl_of_ne (ε : ℤˣ) {l : κ} (hl : l ∈ J) (hlV' : l ∉ onlyOn f a b (-ε)) {y : κ}
    (hya : y ≠ a) (hyb : y ≠ b) :
    (Sum.inl y : κ ⊕ onlyOn f a b ε) ∈
        rel (deriv (Sum.inl l) (toReal (dbl a b ε (onlyOn f a b ε) f))) ↔
      y ∈ rel (deriv l (toReal f)) := by
  obtain ⟨-, -, -, h3a, h3b, -⟩ := H.dbl_ex ε rfl
  by_cases h : l ∈ onlyOn f a b ε ∨ a ∉ rel (deriv l (toReal f))
  · rw [h3a l hl hlV' h, inl_mem_map_inl]
  · push Not at h
    rw [h3b l hl hlV' h.1 h.2, inl_mem_map_swapInl, Equiv.swap_apply_of_ne_of_ne hya hyb]

lemma rel_inl_a (ε : ℤˣ) {l : κ} (hl : l ∈ J) (hlV' : l ∉ onlyOn f a b (-ε)) :
    (Sum.inl a : κ ⊕ onlyOn f a b ε) ∈
        rel (deriv (Sum.inl l) (toReal (dbl a b ε (onlyOn f a b ε) f))) ↔
      l ∈ onlyOn f a b ε := by
  obtain ⟨-, -, -, h3a, h3b, -⟩ := H.dbl_ex ε rfl
  by_cases hlV : l ∈ onlyOn f a b ε
  · rw [h3a l hl hlV' (Or.inl hlV), inl_mem_map_inl]
    exact iff_of_true (H.ab_mem hl hlV).1 hlV
  · by_cases ha : a ∈ rel (deriv l (toReal f))
    · rw [h3b l hl hlV' hlV ha, inl_mem_map_swapInl, Equiv.swap_apply_left]
      exact iff_of_false ((H.other hl hlV hlV').resolve_left (not_not.mpr ha)) hlV
    · rw [h3a l hl hlV' (Or.inr ha), inl_mem_map_inl]
      exact iff_of_false ha hlV

lemma rel_inl_b (ε : ℤˣ) {l : κ} (hl : l ∈ J) (hlV' : l ∉ onlyOn f a b (-ε)) :
    (Sum.inl b : κ ⊕ onlyOn f a b ε) ∈
        rel (deriv (Sum.inl l) (toReal (dbl a b ε (onlyOn f a b ε) f))) ↔
      l ∈ onlyOn f a b ε ∨ a ∈ rel (deriv l (toReal f)) ∨ b ∈ rel (deriv l (toReal f)) := by
  obtain ⟨-, -, -, h3a, h3b, -⟩ := H.dbl_ex ε rfl
  by_cases hlV : l ∈ onlyOn f a b ε
  · rw [h3a l hl hlV' (Or.inl hlV), inl_mem_map_inl]
    exact iff_of_true (H.ab_mem hl hlV).2 (Or.inl hlV)
  · by_cases ha : a ∈ rel (deriv l (toReal f))
    · rw [h3b l hl hlV' hlV ha, inl_mem_map_swapInl, Equiv.swap_apply_right]
      exact iff_of_true ha (Or.inr (Or.inl ha))
    · rw [h3a l hl hlV' (Or.inr ha), inl_mem_map_inl]
      simp [hlV, ha]

lemma rel_inl_inr (ε : ℤˣ) {l : κ} (hl : l ∈ J) (hlV' : l ∉ onlyOn f a b (-ε))
    (u : onlyOn f a b ε) :
    (Sum.inr u : κ ⊕ onlyOn f a b ε) ∉
      rel (deriv (Sum.inl l) (toReal (dbl a b ε (onlyOn f a b ε) f))) := by
  obtain ⟨-, -, -, h3a, h3b, -⟩ := H.dbl_ex ε rfl
  by_cases h : l ∈ onlyOn f a b ε ∨ a ∉ rel (deriv l (toReal f))
  · rw [h3a l hl hlV' h]
    exact inr_notMem_map_inl u
  · push Not at h
    rw [h3b l hl hlV' h.1 h.2]
    exact inr_notMem_map_swapInl u

end Setup

end Setup

/-! ### The potential `∑_y |I_y|²` -/

section Counts

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `|I_y|`: the number of indices of `J` whose derivative depends on `y`. -/
noncomputable def cnt (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) (y : κ) : ℕ :=
  ∑ l ∈ J, if y ∈ rel (deriv l (toReal f)) then 1 else 0

/-- The potential `∑_y |I_y|²`. -/
noncomputable def pot (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) : ℕ :=
  ∑ y, cnt f J y ^ 2

/-- The number of indices of `J ∩ V` whose derivative depends on `y`. -/
noncomputable def cntIn (f : (κ → ℤˣ) → ℤˣ) (J V : Finset κ) (y : κ) : ℕ :=
  ∑ l ∈ J, if l ∈ V ∧ y ∈ rel (deriv l (toReal f)) then 1 else 0

/-- The number of indices of `J \ (V ∪ V')` whose derivative depends on `y`. -/
noncomputable def cntOut (f : (κ → ℤˣ) → ℤˣ) (J V V' : Finset κ) (y : κ) : ℕ :=
  ∑ l ∈ J, if l ∉ V ∧ l ∉ V' ∧ y ∈ rel (deriv l (toReal f)) then 1 else 0

lemma cntOut_comm (f : (κ → ℤˣ) → ℤˣ) (J V V' : Finset κ) (y : κ) :
    cntOut f J V V' y = cntOut f J V' V y :=
  Finset.sum_congr rfl fun _ _ => if_congr (by tauto) rfl rfl

lemma notMem_onlyOn_neg_of_mem {f : (κ → ℤˣ) → ℤˣ} {a b l : κ} {ε : ℤˣ}
    (h : l ∈ onlyOn f a b ε) : l ∉ onlyOn f a b (-ε) := fun h2 =>
  Finset.disjoint_left.mp (disjoint_onlyOn f a b ε) h (onlyOn_subset f a b (-ε) h2)

lemma cnt_eq (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) (a b : κ) (ε : ℤˣ) (y : κ) :
    cnt f J y = cntIn f J (onlyOn f a b ε) y + cntIn f J (onlyOn f a b (-ε)) y +
      cntOut f J (onlyOn f a b ε) (onlyOn f a b (-ε)) y := by
  rw [cnt, cntIn, cntIn, cntOut, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h1 : l ∈ onlyOn f a b ε
  · have h2 := notMem_onlyOn_neg_of_mem h1
    simp [h1, h2]
  · by_cases h2 : l ∈ onlyOn f a b (-ε)
    · simp [h1, h2]
    · simp [h1, h2]

lemma cnt_le_card (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) (y : κ) : cnt f J y ≤ J.card := by
  unfold cnt
  calc ∑ l ∈ J, (if y ∈ rel (deriv l (toReal f)) then 1 else 0)
      ≤ ∑ _l ∈ J, 1 := Finset.sum_le_sum fun l _ => by split_ifs <;> omega
    _ = J.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]

lemma pot_le {L : Type*} {I₀ : ℝ} {r₀ c : ℕ} {f : (κ → ℤˣ) → ℤˣ} {J : Finset κ} {lab : κ → L}
    (hJ : Good I₀ r₀ c f J lab) (hI : 0 < I₀) : pot f J ≤ 2 ^ c * (2 ^ c * r₀) := by
  have h2 : ∑ y, cnt f J y = J.card * r₀ := by
    unfold cnt
    rw [Finset.sum_comm]
    have : ∀ l ∈ J, ∑ y, (if y ∈ rel (deriv l (toReal f)) then 1 else 0) = r₀ := by
      intro l hl
      rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter,
        hJ.card_rel l hl]
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
  have hJc := hJ.card_le hI
  calc pot f J = ∑ y, cnt f J y * cnt f J y := by
        rw [pot]
        exact Finset.sum_congr rfl fun y _ => sq _
    _ ≤ ∑ y, cnt f J y * J.card :=
        Finset.sum_le_sum fun y _ => Nat.mul_le_mul_left _ (cnt_le_card f J y)
    _ = J.card * (J.card * r₀) := by rw [← Finset.sum_mul, h2]; ring
    _ ≤ 2 ^ c * (2 ^ c * r₀) := Nat.mul_le_mul hJc (Nat.mul_le_mul_right _ hJc)

lemma sum_mem_eq_sum_ite {M : Type*} [AddCommMonoid M] (V : Finset κ) (F : κ → M) :
    ∑ y ∈ V, F y = ∑ y, if y ∈ V then F y else 0 := by
  rw [Finset.sum_ite_mem, Finset.univ_inter]

end Counts

section DblCounts

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {L : Type*} {I₀ : ℝ} {r₀ c d : ℕ}
  {f : (κ → ℤˣ) → ℤˣ} {J : Finset κ} {lab : κ → L} {a b : κ}

namespace Setup

variable (H : Setup d I₀ r₀ c f J lab a b)
include H

lemma cnt_dbl (ε : ℤˣ) (y' : κ ⊕ onlyOn f a b ε) :
    cnt (dbl a b ε (onlyOn f a b ε) f) (dblFam J (onlyOn f a b ε) (onlyOn f a b (-ε))) y' =
      ∑ l ∈ J, ((if l ∉ onlyOn f a b (-ε) then
          (if y' ∈ rel (deriv (Sum.inl l) (toReal (dbl a b ε (onlyOn f a b ε) f))) then 1
            else 0) else 0) +
        (if l ∈ onlyOn f a b ε then
          (if y' ∈ (rel (deriv l (toReal f))).map (dblIdx (onlyOn f a b ε)) then 1 else 0)
          else 0)) := by
  obtain ⟨-, -, -, -, -, h4⟩ := H.dbl_ex ε rfl
  unfold cnt
  rw [dblFam, Finset.sum_disjSum, Finset.sum_add_distrib]
  have e1 : ∑ l ∈ J.filter (· ∉ onlyOn f a b (-ε)),
      (if y' ∈ rel (deriv (Sum.inl l) (toReal (dbl a b ε (onlyOn f a b ε) f))) then 1
        else 0) =
      ∑ l ∈ J, (if l ∉ onlyOn f a b (-ε) then
        (if y' ∈ rel (deriv (Sum.inl l) (toReal (dbl a b ε (onlyOn f a b ε) f))) then 1
          else 0) else 0) := Finset.sum_filter _ _
  have e2 : ∑ v ∈ J.subtype (· ∈ onlyOn f a b ε),
      (if y' ∈ rel (deriv (Sum.inr v) (toReal (dbl a b ε (onlyOn f a b ε) f))) then 1
        else 0) =
      ∑ l ∈ J, (if l ∈ onlyOn f a b ε then
        (if y' ∈ (rel (deriv l (toReal f))).map (dblIdx (onlyOn f a b ε)) then 1 else 0)
        else 0) := by
    calc _ = ∑ l ∈ J.filter (· ∈ onlyOn f a b ε),
          (if y' ∈ (rel (deriv l (toReal f))).map (dblIdx (onlyOn f a b ε)) then 1 else 0) := by
          rw [← Finset.sum_subtype_eq_sum_filter]
          exact Finset.sum_congr rfl fun v _ => by rw [h4 v]
      _ = _ := Finset.sum_filter _ _
  rw [e1, e2]

lemma cnt_dbl_inl (ε : ℤˣ) {y : κ} (hya : y ≠ a) (hyb : y ≠ b) :
    cnt (dbl a b ε (onlyOn f a b ε) f) (dblFam J (onlyOn f a b ε) (onlyOn f a b (-ε)))
        (Sum.inl y) =
      cntIn f J (onlyOn f a b ε) y + cntOut f J (onlyOn f a b ε) (onlyOn f a b (-ε)) y +
        (if y ∈ onlyOn f a b ε then 0 else cntIn f J (onlyOn f a b ε) y) := by
  rw [H.cnt_dbl ε]
  by_cases hyV : y ∈ onlyOn f a b ε
  · rw [ite_eq_left hyV, add_zero, cntIn, cntOut, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    simp only [inl_mem_map_dblIdx]
    by_cases h1 : l ∈ onlyOn f a b ε
    · have h2 := notMem_onlyOn_neg_of_mem h1
      rw [ite_eq_left h2]
      simp only [H.rel_inl_of_ne ε hl h2 hya hyb]
      simp [h1, hyV]
    · by_cases h2 : l ∈ onlyOn f a b (-ε)
      · simp [h1, h2]
      · rw [ite_eq_left h2]
        simp only [H.rel_inl_of_ne ε hl h2 hya hyb]
        simp [h1, h2]
  · rw [ite_eq_right hyV, cntIn, cntOut, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    simp only [inl_mem_map_dblIdx]
    by_cases h1 : l ∈ onlyOn f a b ε
    · have h2 := notMem_onlyOn_neg_of_mem h1
      rw [ite_eq_left h2]
      simp only [H.rel_inl_of_ne ε hl h2 hya hyb]
      simp [h1, hyV]
    · by_cases h2 : l ∈ onlyOn f a b (-ε)
      · simp [h1, h2]
      · rw [ite_eq_left h2]
        simp only [H.rel_inl_of_ne ε hl h2 hya hyb]
        simp [h1, h2]

lemma cnt_dbl_inr (ε : ℤˣ) (u : onlyOn f a b ε) :
    cnt (dbl a b ε (onlyOn f a b ε) f) (dblFam J (onlyOn f a b ε) (onlyOn f a b (-ε)))
        (Sum.inr u) = cntIn f J (onlyOn f a b ε) u.1 := by
  rw [H.cnt_dbl ε, cntIn]
  refine Finset.sum_congr rfl fun l hl => ?_
  simp only [inr_mem_map_dblIdx]
  by_cases h2 : l ∈ onlyOn f a b (-ε)
  · have h1 : l ∉ onlyOn f a b ε := fun h1 => notMem_onlyOn_neg_of_mem h1 h2
    simp [h1, h2]
  · rw [ite_eq_left h2, ite_eq_right (H.rel_inl_inr ε hl h2 u)]
    by_cases h1 : l ∈ onlyOn f a b ε
    · simp [h1]
    · simp [h1]

lemma cnt_dbl_a (ε : ℤˣ) :
    cnt (dbl a b ε (onlyOn f a b ε) f) (dblFam J (onlyOn f a b ε) (onlyOn f a b (-ε)))
        (Sum.inl a) = 2 * cntIn f J (onlyOn f a b ε) a := by
  rw [H.cnt_dbl ε, cntIn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  simp only [inl_mem_map_dblIdx]
  have haV := notMem_onlyOn_left f a b ε
  by_cases h1 : l ∈ onlyOn f a b ε
  · have h2 := notMem_onlyOn_neg_of_mem h1
    have ha := (H.ab_mem hl h1).1
    rw [ite_eq_left h2]
    simp only [H.rel_inl_a ε hl h2]
    simp [h1, ha, haV]
  · by_cases h2 : l ∈ onlyOn f a b (-ε)
    · simp [h1, h2]
    · rw [ite_eq_left h2]
      simp only [H.rel_inl_a ε hl h2]
      simp [h1]

lemma cnt_dbl_b (ε : ℤˣ) :
    cnt (dbl a b ε (onlyOn f a b ε) f) (dblFam J (onlyOn f a b ε) (onlyOn f a b (-ε)))
        (Sum.inl b) = 2 * cntIn f J (onlyOn f a b ε) b +
      cntOut f J (onlyOn f a b ε) (onlyOn f a b (-ε)) a +
      cntOut f J (onlyOn f a b ε) (onlyOn f a b (-ε)) b := by
  rw [H.cnt_dbl ε, cntIn, cntOut, cntOut, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l hl => ?_
  simp only [inl_mem_map_dblIdx]
  have hbV := notMem_onlyOn_right f a b ε
  by_cases h1 : l ∈ onlyOn f a b ε
  · have h2 := notMem_onlyOn_neg_of_mem h1
    have hb := (H.ab_mem hl h1).2
    rw [ite_eq_left h2]
    simp only [H.rel_inl_b ε hl h2]
    simp [h1, hb, hbV]
  · by_cases h2 : l ∈ onlyOn f a b (-ε)
    · simp [h1, h2]
    · rw [ite_eq_left h2]
      simp only [H.rel_inl_b ε hl h2]
      by_cases ha : a ∈ rel (deriv l (toReal f))
      · have hb : b ∉ rel (deriv l (toReal f)) :=
          (H.other hl h1 h2).resolve_left (not_not.mpr ha)
        simp [h1, h2, ha, hb]
      · simp [h1, h2, ha]

lemma cntIn_a_eq_b (ε : ℤˣ) :
    cntIn f J (onlyOn f a b ε) a = cntIn f J (onlyOn f a b ε) b := by
  unfold cntIn
  refine Finset.sum_congr rfl fun l hl => ?_
  by_cases h1 : l ∈ onlyOn f a b ε
  · simp [h1, (H.ab_mem hl h1).1, (H.ab_mem hl h1).2]
  · simp [h1]

lemma cnt_zero_of_mem {ε : ℤˣ} {y : κ} (hy : y ∈ onlyOn f a b ε) :
    cntIn f J (onlyOn f a b (-ε)) y = 0 ∧
      cntOut f J (onlyOn f a b ε) (onlyOn f a b (-ε)) y = 0 := by
  constructor
  · refine Finset.sum_eq_zero fun l hl => ite_eq_right ?_
    rintro ⟨h2, hyl⟩
    exact notMem_onlyOn_neg_of_mem (H.onSide_of_rel hy hl hyl) h2
  · refine Finset.sum_eq_zero fun l hl => ite_eq_right ?_
    rintro ⟨h1, -, hyl⟩
    exact h1 (H.onSide_of_rel hy hl hyl)

lemma pot_dbl (ε : ℤˣ) :
    pot (dbl a b ε (onlyOn f a b ε) f) (dblFam J (onlyOn f a b ε) (onlyOn f a b (-ε))) =
      ∑ y, cnt (dbl a b ε (onlyOn f a b ε) f)
          (dblFam J (onlyOn f a b ε) (onlyOn f a b (-ε))) (Sum.inl y) ^ 2 +
        ∑ y ∈ onlyOn f a b ε, cntIn f J (onlyOn f a b ε) y ^ 2 := by
  rw [pot, Fintype.sum_sum_type]
  congr 1
  rw [← Finset.sum_coe_sort (onlyOn f a b ε)]
  exact Finset.sum_congr rfl fun u _ => by rw [H.cnt_dbl_inr ε u]

/-- The sum of the potentials of the two constructions of (7): with `u_ε(y)` the number of sets
on the side `ε` whose derivative depends on `y`, it exceeds twice the potential by
`2 (u_+ - u_-)²` at every `y ∉ e` relevant on both sides, and by `4 (u_+ - u_-)² + 4 n_a n_b`
at `e = {a, b}`. -/
lemma pot_dbl_sum :
    ((pot (dbl a b 1 (onlyOn f a b 1) f) (dblFam J (onlyOn f a b 1) (onlyOn f a b (-1))) : ℤ) +
        pot (dbl a b (-1) (onlyOn f a b (-1)) f)
          (dblFam J (onlyOn f a b (-1)) (onlyOn f a b (-(-1))))) =
      2 * pot f J +
        (4 * ((cntIn f J (onlyOn f a b 1) a : ℤ) - cntIn f J (onlyOn f a b (-1)) a) ^ 2 +
          4 * (cntOut f J (onlyOn f a b 1) (onlyOn f a b (-1)) a : ℤ) *
            cntOut f J (onlyOn f a b 1) (onlyOn f a b (-1)) b) +
        ∑ y ∈ (univ.erase a).erase b,
          (if y ∈ onlyOn f a b 1 ∨ y ∈ onlyOn f a b (-1) then 0 else
            2 * ((cntIn f J (onlyOn f a b 1) y : ℤ) - cntIn f J (onlyOn f a b (-1)) y) ^ 2) := by
  obtain ⟨X, hX⟩ : ∃ X : κ → ℤ, ∀ y, X y =
      ((cnt (dbl a b 1 (onlyOn f a b 1) f) (dblFam J (onlyOn f a b 1) (onlyOn f a b (-1)))
          (Sum.inl y) : ℤ) ^ 2 +
        (if y ∈ onlyOn f a b 1 then (cntIn f J (onlyOn f a b 1) y : ℤ) ^ 2 else 0)) +
      ((cnt (dbl a b (-1) (onlyOn f a b (-1)) f)
          (dblFam J (onlyOn f a b (-1)) (onlyOn f a b (-(-1)))) (Sum.inl y) : ℤ) ^ 2 +
        (if y ∈ onlyOn f a b (-1) then (cntIn f J (onlyOn f a b (-1)) y : ℤ) ^ 2 else 0)) :=
    ⟨_, fun _ => rfl⟩
  have e1 : ((pot (dbl a b 1 (onlyOn f a b 1) f)
      (dblFam J (onlyOn f a b 1) (onlyOn f a b (-1))) : ℤ) +
        pot (dbl a b (-1) (onlyOn f a b (-1)) f)
          (dblFam J (onlyOn f a b (-1)) (onlyOn f a b (-(-1))))) = ∑ y, X y := by
    rw [H.pot_dbl 1, H.pot_dbl (-1)]
    push_cast
    rw [sum_mem_eq_sum_ite (onlyOn f a b 1), sum_mem_eq_sum_ite (onlyOn f a b (-1)),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => (hX y).symm
  have e2 : (pot f J : ℤ) = ∑ y, (cnt f J y : ℤ) ^ 2 := by
    rw [pot]
    push_cast
    rfl
  have hsplit : ∀ F : κ → ℤ, ∑ y, F y = F a + F b + ∑ y ∈ (univ.erase a).erase b, F y := by
    intro F
    rw [← Finset.add_sum_erase _ F (Finset.mem_univ a),
      ← Finset.add_sum_erase _ F (Finset.mem_erase.mpr ⟨H.hab.symm, Finset.mem_univ b⟩)]
    ring
  have hrest : ∀ y ∈ (univ.erase a).erase b, X y = 2 * (cnt f J y : ℤ) ^ 2 +
      (if y ∈ onlyOn f a b 1 ∨ y ∈ onlyOn f a b (-1) then 0 else
        2 * ((cntIn f J (onlyOn f a b 1) y : ℤ) - cntIn f J (onlyOn f a b (-1)) y) ^ 2) := by
    intro y hy
    have hyb : y ≠ b := Finset.ne_of_mem_erase hy
    have hya : y ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy)
    rw [hX y, H.cnt_dbl_inl 1 hya hyb, H.cnt_dbl_inl (-1) hya hyb, cnt_eq f J a b 1 y]
    simp only [neg_neg]
    rw [cntOut_comm f J (onlyOn f a b (-1)) (onlyOn f a b 1)]
    by_cases h1 : y ∈ onlyOn f a b 1
    · have h2 : y ∉ onlyOn f a b (-1) := notMem_onlyOn_neg_of_mem h1
      obtain ⟨hq, ht⟩ := H.cnt_zero_of_mem h1
      rw [hq, ht]
      simp only [h1, h2, ↓reduceIte, true_or]
      push_cast
      ring
    · by_cases h2 : y ∈ onlyOn f a b (-1)
      · obtain ⟨hq, ht⟩ := H.cnt_zero_of_mem h2
        simp only [neg_neg] at hq ht
        rw [cntOut_comm] at ht
        rw [hq, ht]
        simp only [h1, h2, ↓reduceIte, or_true]
        push_cast
        ring
      · simp only [h1, h2, ↓reduceIte, or_self]
        push_cast
        ring
  have hab' : X a + X b = 2 * (cnt f J a : ℤ) ^ 2 + 2 * (cnt f J b : ℤ) ^ 2 +
      (4 * ((cntIn f J (onlyOn f a b 1) a : ℤ) - cntIn f J (onlyOn f a b (-1)) a) ^ 2 +
        4 * (cntOut f J (onlyOn f a b 1) (onlyOn f a b (-1)) a : ℤ) *
          cntOut f J (onlyOn f a b 1) (onlyOn f a b (-1)) b) := by
    have haV1 := notMem_onlyOn_left f a b 1
    have haV2 := notMem_onlyOn_left f a b (-1)
    have hbV1 := notMem_onlyOn_right f a b 1
    have hbV2 := notMem_onlyOn_right f a b (-1)
    rw [hX a, hX b, H.cnt_dbl_a 1, H.cnt_dbl_a (-1), H.cnt_dbl_b 1, H.cnt_dbl_b (-1),
      cnt_eq f J a b 1 a, cnt_eq f J a b 1 b]
    simp only [neg_neg]
    rw [cntOut_comm f J (onlyOn f a b (-1)) (onlyOn f a b 1) a,
      cntOut_comm f J (onlyOn f a b (-1)) (onlyOn f a b 1) b,
      ← H.cntIn_a_eq_b 1, ← H.cntIn_a_eq_b (-1)]
    simp only [haV1, haV2, hbV1, hbV2, ↓reduceIte]
    push_cast
    ring
  have s2 : ∑ y, (cnt f J y : ℤ) ^ 2 = (cnt f J a : ℤ) ^ 2 + (cnt f J b : ℤ) ^ 2 +
      ∑ y ∈ (univ.erase a).erase b, (cnt f J y : ℤ) ^ 2 := hsplit _
  have s3 : ∑ y ∈ (univ.erase a).erase b, X y =
      2 * ∑ y ∈ (univ.erase a).erase b, (cnt f J y : ℤ) ^ 2 +
        ∑ y ∈ (univ.erase a).erase b,
          (if y ∈ onlyOn f a b 1 ∨ y ∈ onlyOn f a b (-1) then 0 else
            2 * ((cntIn f J (onlyOn f a b 1) y : ℤ) - cntIn f J (onlyOn f a b (-1)) y) ^ 2) := by
    rw [Finset.sum_congr rfl hrest, Finset.sum_add_distrib, Finset.mul_sum]
  rw [e1, e2, hsplit X, s2, s3]
  linear_combination hab'

lemma pot_dbl_ge :
    2 * (pot f J : ℤ) ≤
        (pot (dbl a b 1 (onlyOn f a b 1) f) (dblFam J (onlyOn f a b 1) (onlyOn f a b (-1))) : ℤ) +
          pot (dbl a b (-1) (onlyOn f a b (-1)) f)
            (dblFam J (onlyOn f a b (-1)) (onlyOn f a b (-(-1)))) ∧
      ∀ y, y ≠ a → y ≠ b → y ∉ onlyOn f a b 1 → y ∉ onlyOn f a b (-1) →
        2 * (pot f J : ℤ) +
            2 * ((cntIn f J (onlyOn f a b 1) y : ℤ) - cntIn f J (onlyOn f a b (-1)) y) ^ 2 ≤
          (pot (dbl a b 1 (onlyOn f a b 1) f)
              (dblFam J (onlyOn f a b 1) (onlyOn f a b (-1))) : ℤ) +
            pot (dbl a b (-1) (onlyOn f a b (-1)) f)
              (dblFam J (onlyOn f a b (-1)) (onlyOn f a b (-(-1)))) := by
  rw [H.pot_dbl_sum]
  have hE : 0 ≤ 4 * ((cntIn f J (onlyOn f a b 1) a : ℤ) - cntIn f J (onlyOn f a b (-1)) a) ^ 2 +
      4 * (cntOut f J (onlyOn f a b 1) (onlyOn f a b (-1)) a : ℤ) *
        cntOut f J (onlyOn f a b 1) (onlyOn f a b (-1)) b := by positivity
  have hS : ∀ y ∈ (univ.erase a).erase b, (0 : ℤ) ≤
      (if y ∈ onlyOn f a b 1 ∨ y ∈ onlyOn f a b (-1) then 0 else
        2 * ((cntIn f J (onlyOn f a b 1) y : ℤ) - cntIn f J (onlyOn f a b (-1)) y) ^ 2) :=
    fun y _ => by split_ifs <;> positivity
  refine ⟨by linarith [Finset.sum_nonneg hS], fun y hya hyb h1 h2 => ?_⟩
  have hy : y ∈ (univ.erase a).erase b :=
    Finset.mem_erase.mpr ⟨hyb, Finset.mem_erase.mpr ⟨hya, Finset.mem_univ y⟩⟩
  have h := Finset.single_le_sum hS hy
  rw [ite_eq_right (by tauto : ¬ (y ∈ onlyOn f a b 1 ∨ y ∈ onlyOn f a b (-1)))] at h
  linarith

/-- The construction of (7) applied to a covering family covers the new cube. -/
lemma full_dbl (ε : ℤˣ) (hcov : ∀ x, indF f J x = 1)
    (w : κ ⊕ onlyOn f a b ε → ℤˣ) :
    indF (dbl a b ε (onlyOn f a b ε) f) (dblFam J (onlyOn f a b ε) (onlyOn f a b (-ε))) w =
      1 := by
  obtain ⟨-, -, hFw, -, -, -⟩ := H.dbl_ex ε rfl
  have h := hFw (fun _ => 1) w
  simp only [Sum.elim_lam_const_lam_const, one_mul] at h
  unfold indF
  rw [h]
  exact hcov _

end Setup

end DblCounts

/-! ### The union `B_y` -/

section BindF

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {L : Type*} {I₀ : ℝ} {r₀ c : ℕ}
  {f : (κ → ℤˣ) → ℤˣ} {J : Finset κ} {lab : κ → L}

/-- `1_{B_y} = ∑_{j ∈ I_y} 1_{A_j}`. -/
noncomputable def bindF (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) (y : κ) (x : κ → ℤˣ) : ℝ :=
  ∑ l ∈ J, (if y ∈ rel (deriv l (toReal f)) then (1 : ℝ) else 0) *
    (if x ∈ hull (supp (deriv l (toReal f))) then 1 else 0)

lemma sum_bindF_mul (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) (y : κ) (G : (κ → ℤˣ) → ℝ) :
    ∑ x, bindF f J y x * G x = ∑ l ∈ J, (if y ∈ rel (deriv l (toReal f)) then (1 : ℝ) else 0) *
      ∑ x ∈ hull (supp (deriv l (toReal f))), G x := by
  unfold bindF
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  have h : ∀ x, (if y ∈ rel (deriv l (toReal f)) then (1 : ℝ) else 0) *
      (if x ∈ hull (supp (deriv l (toReal f))) then 1 else 0) * G x =
      if x ∈ hull (supp (deriv l (toReal f))) then
        (if y ∈ rel (deriv l (toReal f)) then (1 : ℝ) else 0) * G x else 0 := by
    intro x
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun x _ => h x, Finset.sum_ite_mem, Finset.univ_inter]

lemma exists_of_bindF_ne_zero {y : κ} {x : κ → ℤˣ} (h : bindF f J y x ≠ 0) :
    ∃ l ∈ J, y ∈ rel (deriv l (toReal f)) ∧ x ∈ hull (supp (deriv l (toReal f))) := by
  obtain ⟨l, hl, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨l, hl, ?_, ?_⟩
  · by_contra h'
    rw [ite_eq_right h', zero_mul] at hne
    exact hne rfl
  · by_contra h'
    rw [ite_eq_right h', mul_zero] at hne
    exact hne rfl

lemma flat_unique (hle : ∀ x, indF f J x ≤ 1) {x : κ → ℤˣ} {l l' : κ} (hl : l ∈ J)
    (hl' : l' ∈ J) (hx : x ∈ hull (supp (deriv l (toReal f))))
    (hx' : x ∈ hull (supp (deriv l' (toReal f)))) : l = l' := by
  by_contra hne
  have h2 : (2 : ℝ) ≤ indF f J x := by
    unfold indF
    calc (2 : ℝ) = ∑ k ∈ {l, l'},
          if x ∈ hull (supp (deriv k (toReal f))) then (1 : ℝ) else 0 := by
          rw [Finset.sum_pair hne, ite_eq_left hx, ite_eq_left hx']
          norm_num
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => by
            split_ifs <;> norm_num
          intro k hk
          rcases Finset.mem_insert.mp hk with rfl | hk
          · exact hl
          · rw [Finset.mem_singleton.mp hk]
            exact hl'
  linarith [hle x]

lemma exists_flat (hcov : ∀ x, indF f J x = 1) (x : κ → ℤˣ) :
    ∃ l ∈ J, x ∈ hull (supp (deriv l (toReal f))) := by
  have h : indF f J x ≠ 0 := by
    rw [hcov x]
    exact one_ne_zero
  obtain ⟨l, hl, hxl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨l, hl, by_contra fun hx => hxl (ite_eq_right hx)⟩

lemma bindF_eq (hle : ∀ x, indF f J x ≤ 1) (y : κ) {x : κ → ℤˣ} {l : κ} (hl : l ∈ J)
    (hx : x ∈ hull (supp (deriv l (toReal f)))) :
    bindF f J y x = if y ∈ rel (deriv l (toReal f)) then 1 else 0 := by
  unfold bindF
  rw [Finset.sum_eq_single l]
  · rw [ite_eq_left hx, mul_one]
  · intro l' hl' hne
    have : x ∉ hull (supp (deriv l' (toReal f))) := fun h => hne (flat_unique hle hl' hl h hx)
    rw [ite_eq_right this, mul_zero]
  · intro h
    exact absurd hl h

/-- `1_{B_y}` does not depend on `x_y`. -/
lemma bindF_flip (hJ : Good I₀ r₀ c f J lab) (hI : 0 < I₀) (hcov : ∀ x, indF f J x = 1)
    (y : κ) (x : κ → ℤˣ) : bindF f J y (flip y x) = bindF f J y x := by
  obtain ⟨l₁, hl₁, hx₁⟩ := exists_flat hcov x
  obtain ⟨l₂, hl₂, hx₂⟩ := exists_flat hcov (flip y x)
  rw [bindF_eq hJ.le_one y hl₂ hx₂, bindF_eq hJ.le_one y hl₁ hx₁]
  have key : ∀ {l l' : κ} {z : κ → ℤˣ}, l ∈ J → l' ∈ J →
      z ∈ hull (supp (deriv l (toReal f))) → flip y z ∈ hull (supp (deriv l' (toReal f))) →
      y ∉ rel (deriv l (toReal f)) → l = l' := by
    intro l l' z hl hl' hz hz' hy
    have hyE : y ∉ eqIdx (supp (deriv l (toReal f))) := by
      intro hmem
      rw [mem_eqIdx] at hmem
      obtain ⟨β, hβ, hlk⟩ := hmem
      exact hy (mem_rel_of_linked (Ne.symm hβ) hlk (hJ.supp_nonempty hI hl))
    have hz'' : flip y z ∈ hull (supp (deriv l (toReal f))) :=
      (flip_mem_hull_iff (hJ.supp_nonempty hI hl) hyE).mpr hz
    exact flat_unique hJ.le_one hl hl' hz'' hz'
  by_cases h1 : y ∈ rel (deriv l₁ (toReal f))
  · by_cases h2 : y ∈ rel (deriv l₂ (toReal f))
    · rw [ite_eq_left h1, ite_eq_left h2]
    · have h := key hl₂ hl₁ hx₂ (by rwa [flip_flip]) h2
      rw [h] at h2
      exact absurd h1 h2
  · have h := key hl₁ hl₂ hx₁ hx₂ h1
    rw [h]

lemma fourier_bindF_eq_zero (hJ : Good I₀ r₀ c f J lab) (hI : 0 < I₀)
    (hcov : ∀ x, indF f J x = 1) {y : κ} {S : Finset κ} (hy : y ∈ S) :
    fourier (bindF f J y) S = 0 := by
  rw [fourier]
  have h := sum_eq_zero_of_flip_neg y (fun x => bindF f J y x * chi S x) fun x => by
    rw [bindF_flip hJ hI hcov, chi_flip_of_mem hy, mul_neg]
  rw [h, mul_zero]

end BindF

section BindDbl

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {L : Type*} {I₀ : ℝ} {r₀ c d : ℕ}
  {f : (κ → ℤˣ) → ℤˣ} {J : Finset κ} {lab : κ → L} {a b : κ}

namespace Setup

variable (H : Setup d I₀ r₀ c f J lab a b)
include H

/-- For `y ∉ V_ε ∪ e`, the new union at `y` is the construction applied to the old one. -/
lemma bindF_dbl (ε : ℤˣ) {y : κ} (hya : y ≠ a) (hyb : y ≠ b) (hyV : y ∉ onlyOn f a b ε)
    (w : κ ⊕ onlyOn f a b ε → ℤˣ) :
    bindF (dbl a b ε (onlyOn f a b ε) f) (dblFam J (onlyOn f a b ε) (onlyOn f a b (-ε)))
        (Sum.inl y) w = dbl a b ε (onlyOn f a b ε) (bindF f J y) w := by
  obtain ⟨-, -, hFw, -, -, h4⟩ := H.dbl_ex ε rfl
  rw [dbl_eq_dblPt]
  have h := hFw (fun l => if y ∈ rel (deriv l (toReal f)) then 1 else 0) w
  unfold bindF
  rw [← h]
  refine Finset.sum_congr rfl fun l' hl' => ?_
  congr 1
  rcases l' with l | v
  · obtain ⟨hl, hlV'⟩ := inl_mem_dblFam.mp hl'
    simp only [Sum.elim_inl]
    exact if_congr (H.rel_inl_of_ne ε hl hlV' hya hyb) rfl rfl
  · simp only [Sum.elim_inr]
    rw [h4 v]
    exact if_congr (by rw [inl_mem_map_dblIdx]; exact and_iff_left hyV) rfl rfl

lemma sum_hull_pair {l : κ} (hl : l ∈ J) :
    ∑ x ∈ hull (supp (deriv l (toReal f))), chi {a, b} x =
      ((if l ∈ onlyOn f a b 1 then (1 : ℝ) else 0) -
          (if l ∈ onlyOn f a b (-1) then 1 else 0)) *
        (hull (supp (deriv l (toReal f)))).card := by
  have hchi : ∀ x : κ → ℤˣ, chi {a, b} x = sgn (x a * x b) := fun x => by
    rw [chi, Finset.prod_pair H.hab, sgn_mul]
  by_cases h1 : l ∈ onlyOn f a b 1
  · have h2 : l ∉ onlyOn f a b (-1) := notMem_onlyOn_neg_of_mem h1
    rw [ite_eq_left h1, ite_eq_right h2, sub_zero, one_mul, Finset.card_eq_sum_ones,
      Nat.cast_sum, Nat.cast_one]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hchi, hull_side (H.hne hl) (fun z hz => H.side h1 hz) x hx, sgn_one]
  · by_cases h2 : l ∈ onlyOn f a b (-1)
    · rw [ite_eq_right h1, ite_eq_left h2, zero_sub, neg_one_mul, Finset.card_eq_sum_ones,
        Nat.cast_sum, Nat.cast_one, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hchi, hull_side (H.hne hl) (fun z hz => H.side h2 hz) x hx, sgn_neg, sgn_one]
    · rw [ite_eq_right h1, ite_eq_right h2, sub_zero, zero_mul]
      by_contra hne
      obtain ⟨a', ha', b', hb', hab', hlk⟩ :=
        exists_linked_of_sum_chi ⟨a, Finset.mem_insert_self a {b}⟩ hne
      have hlk' : Linked (supp (deriv l (toReal f))) a b := by
        rw [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
        rcases ha' with e1 | e1 <;> rcases hb' with e2 | e2 <;> rw [e1, e2] at hlk hab'
        · exact absurd rfl hab'
        · exact hlk
        · exact hlk.symm
        · exact absurd rfl hab'
      obtain ⟨x₀, hx₀⟩ := H.hne hl
      have hmem := mem_onlyOn_of_side H.hab (x₀ a * x₀ b) (H.hla hl) (H.hlb hl) (H.hne hl)
        fun x hx => hlk' x hx x₀ hx₀
      rcases Int.units_eq_one_or (x₀ a * x₀ b) with h | h
      · rw [h] at hmem
        exact h1 hmem
      · rw [h] at hmem
        exact h2 hmem

/-- If the sets on the two sides of `e` are equally many in `I_y`, then `1̂_{B_y}(e) = 0`. -/
lemma fourier_pair_eq_zero {y : κ}
    (h : cntIn f J (onlyOn f a b 1) y = cntIn f J (onlyOn f a b (-1)) y) :
    fourier (bindF f J y) {a, b} = 0 := by
  rw [fourier, sum_bindF_mul]
  have hcard : ∀ l ∈ J, ((hull (supp (deriv l (toReal f)))).card : ℝ) =
      2 ^ Fintype.card κ / 2 ^ c := by
    intro l hl
    have h' := card_hull_mul (H.hne hl)
    rw [H.hJ.eqCount_eq l hl] at h'
    rw [eq_div_iff (by positivity)]
    exact_mod_cast h'
  have e : ∑ l ∈ J, (if y ∈ rel (deriv l (toReal f)) then (1 : ℝ) else 0) *
      ∑ x ∈ hull (supp (deriv l (toReal f))), chi {a, b} x =
      ((cntIn f J (onlyOn f a b 1) y : ℝ) - cntIn f J (onlyOn f a b (-1)) y) *
        (2 ^ Fintype.card κ / 2 ^ c) := by
    rw [cntIn, cntIn, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [H.sum_hull_pair hl, hcard l hl]
    by_cases hy : y ∈ rel (deriv l (toReal f)) <;>
      by_cases h1 : l ∈ onlyOn f a b 1 <;> by_cases h2 : l ∈ onlyOn f a b (-1) <;>
      simp [hy, h1, h2]
  rw [e, h, sub_self, zero_mul, mul_zero]

end Setup

end BindDbl

/-! ### Families of maximal potential -/

section Optimal

variable {κ : Type} [Fintype κ] [DecidableEq κ] {L : Type} {I₀ : ℝ} {r₀ c d Q : ℕ}
  {f : (κ → ℤˣ) → ℤˣ} {J : Finset κ} {lab : κ → L} {a b : κ}

/-- A maximizer with a good family of flats covering the cube, of potential `Q`. -/
def Opt (d : ℕ) (I₀ : ℝ) (r₀ c Q : ℕ) (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) (lab : κ → L) :
    Prop :=
  IsMax d f ∧ Good I₀ r₀ c f J lab ∧ (∀ x, indF f J x = 1) ∧ pot f J = Q

/-- `Q` bounds the potential of every covering good family of a maximizer. -/
def PotBound (d : ℕ) (I₀ : ℝ) (r₀ c Q : ℕ) (L : Type) : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) (lab : κ → L),
    IsMax d f → Good I₀ r₀ c f J lab → (∀ x, indF f J x = 1) → pot f J ≤ Q

/-- `w_S` is constant on `B_y` and on `{D_y f ≠ 0}`. -/
def Const (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) (y : κ) (S : Finset κ) : Prop :=
  ∃ σ : ℝ, (∀ x, bindF f J y x ≠ 0 → chi S x = σ) ∧
    (∀ x, deriv y (toReal f) x ≠ 0 → chi S x = σ)

/-- The claim of Lemma 7 for the sets of size `< s`, over all families of potential `Q`. -/
def IHyp (d : ℕ) (I₀ : ℝ) (r₀ c Q : ℕ) (L : Type) (s : ℕ) : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) (lab : κ → L),
    Opt d I₀ r₀ c Q f J lab → ∀ (y : κ) (T : Finset κ), T.card < s →
      fourier (bindF f J y) T ≠ 0 → Const f J y T

/-- For `e = {a, b} ⊆ S`: `S = e ∪ (S \ e)` and `w_S = w_e w_{S \ e}`. -/
lemma exists_erase_pair (hab : a ≠ b) {S : Finset κ} (ha : a ∈ S) (hb : b ∈ S) :
    ∃ T : Finset κ, a ∉ T ∧ b ∉ T ∧ insert a (insert b T) = S ∧ T.card < S.card ∧
      ∀ x : κ → ℤˣ, chi S x = sgn (x a * x b) * chi T x := by
  have hbS : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have haT : a ∉ (S.erase a).erase b := fun h =>
    Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h) rfl
  have hbT : b ∉ (S.erase a).erase b := fun h => Finset.ne_of_mem_erase h rfl
  have hins : insert a (insert b ((S.erase a).erase b)) = S := by
    rw [Finset.insert_erase hbS, Finset.insert_erase ha]
  refine ⟨(S.erase a).erase b, haT, hbT, hins,
    (Finset.card_erase_lt_of_mem hbS).trans (Finset.card_erase_lt_of_mem ha), fun x => ?_⟩
  have haT' : a ∉ insert b ((S.erase a).erase b) := by
    rw [Finset.mem_insert, not_or]
    exact ⟨hab, haT⟩
  conv_lhs => rw [← hins]
  rw [sgn_mul, chi, chi, Finset.prod_insert haT', Finset.prod_insert hbT, mul_assoc]

namespace Setup

variable (H : Setup d I₀ r₀ c f J lab a b)
include H

/-- For a family of maximal potential, both constructions of (7) have maximal potential, and
`u_+ = u_-` at every `y ∉ e` relevant on both sides. -/
lemma opt_dbl (hO : Opt d I₀ r₀ c Q f J lab) (hQ : PotBound d I₀ r₀ c Q L) :
    (∀ ε : ℤˣ, Opt d I₀ r₀ c Q (dbl a b ε (onlyOn f a b ε) f)
      (dblFam J (onlyOn f a b ε) (onlyOn f a b (-ε))) (Sum.elim lab fun v => lab v.1)) ∧
    ∀ {y : κ}, y ≠ a → y ≠ b → y ∉ onlyOn f a b 1 → y ∉ onlyOn f a b (-1) →
      cntIn f J (onlyOn f a b 1) y = cntIn f J (onlyOn f a b (-1)) y := by
  have hfull : ∀ ε : ℤˣ, IsMax d (dbl a b ε (onlyOn f a b ε) f) ∧
      Good I₀ r₀ c (dbl a b ε (onlyOn f a b ε) f)
        (dblFam J (onlyOn f a b ε) (onlyOn f a b (-ε))) (Sum.elim lab fun v => lab v.1) ∧
      ∀ w, indF (dbl a b ε (onlyOn f a b ε) f)
        (dblFam J (onlyOn f a b ε) (onlyOn f a b (-ε))) w = 1 := fun ε => by
    obtain ⟨h1, h2, -⟩ := H.dbl_ex ε rfl
    exact ⟨h1, h2, H.full_dbl ε hO.2.2.1⟩
  have hle : ∀ ε : ℤˣ, pot (dbl a b ε (onlyOn f a b ε) f)
      (dblFam J (onlyOn f a b ε) (onlyOn f a b (-ε))) ≤ Q := fun ε => by
    obtain ⟨h1, h2, h3⟩ := hfull ε
    exact hQ _ _ _ _ h1 h2 h3
  obtain ⟨hge, hge'⟩ := H.pot_dbl_ge
  have hp := hO.2.2.2
  have h1 := hle 1
  have h2 := hle (-1)
  refine ⟨fun ε => ?_, fun {y} hya hyb hy1 hy2 => ?_⟩
  · have hε : pot (dbl a b ε (onlyOn f a b ε) f)
        (dblFam J (onlyOn f a b ε) (onlyOn f a b (-ε))) = Q := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> omega
    exact ⟨(hfull ε).1, (hfull ε).2.1, (hfull ε).2.2, hε⟩
  · have h := hge' y hya hyb hy1 hy2
    have h1' : (pot (dbl a b 1 (onlyOn f a b 1) f)
        (dblFam J (onlyOn f a b 1) (onlyOn f a b (-1))) : ℤ) ≤ Q := by exact_mod_cast h1
    have h2' : (pot (dbl a b (-1) (onlyOn f a b (-1)) f)
        (dblFam J (onlyOn f a b (-1)) (onlyOn f a b (-(-1)))) : ℤ) ≤ Q := by
      exact_mod_cast h2
    have hp' : (pot f J : ℤ) = Q := by exact_mod_cast hp
    have hsq : ((cntIn f J (onlyOn f a b 1) y : ℤ) - cntIn f J (onlyOn f a b (-1)) y) ^ 2 ≤ 0 := by
      linarith
    have h0 : (cntIn f J (onlyOn f a b 1) y : ℤ) - cntIn f J (onlyOn f a b (-1)) y = 0 :=
      (pow_eq_zero_iff two_ne_zero).mp (le_antisymm hsq (sq_nonneg _))
    omega

/-- The case `y ∈ V_ε`: all the sets of `I_y` lie on the side `ε`, so `1̂_{B_y}(S \ e)` and
`1̂_{B_y}(S)` agree up to sign. -/
lemma step_side {y : κ} {S : Finset κ} (ha : a ∈ S) (hb : b ∈ S)
    {ε : ℤˣ} (hy : y ∈ onlyOn f a b ε) (hS : fourier (bindF f J y) S ≠ 0)
    (IH : ∀ T : Finset κ, T.card < S.card → fourier (bindF f J y) T ≠ 0 → Const f J y T) :
    Const f J y S := by
  obtain ⟨T, -, -, -, hTlt, hchi⟩ := exists_erase_pair H.hab ha hb
  have hBside : ∀ x, bindF f J y x ≠ 0 → x a * x b = ε := by
    intro x hx
    obtain ⟨l, hl, hyl, hxl⟩ := exists_of_bindF_ne_zero hx
    exact hull_side (H.hne hl) (fun z hz => H.side (H.onSide_of_rel hy hl hyl) hz) x hxl
  have hsum : ∑ x, bindF f J y x * chi T x = sgn ε * ∑ x, bindF f J y x * chi S x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : bindF f J y x = 0
    · rw [hx, zero_mul, zero_mul, mul_zero]
    · rw [hchi x, hBside x hx]
      linear_combination (-(bindF f J y x * chi T x)) * sgn_mul_self ε
  have hT0 : fourier (bindF f J y) T = sgn ε * fourier (bindF f J y) S := by
    rw [fourier, fourier, hsum]
    ring
  have hTne : fourier (bindF f J y) T ≠ 0 := by
    rw [hT0]
    exact mul_ne_zero (sgn_ne_zero ε) hS
  obtain ⟨σ, hσ1, hσ2⟩ := IH T hTlt hTne
  refine ⟨sgn ε * σ, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hchi x, hBside x hx, hσ1 x hx]
  · rw [hchi x, H.side hy (mem_supp.mpr hx), hσ2 x hx]

/-- The main case `y ∉ e ∪ V_+ ∪ V_-`: `1̂_{B_y}(e) = 0`, hence `1̂_{B_y}(S \ e) = 0`, and on each
side the induction hypothesis for the construction of (7) gives the sign of `w_{S \ e}`. -/
lemma step_main (hO : Opt d I₀ r₀ c Q f J lab) (hQ : PotBound d I₀ r₀ c Q L) {y : κ}
    {S : Finset κ} (ha : a ∈ S) (hb : b ∈ S) (hya : y ≠ a) (hyb : y ≠ b)
    (hy1 : y ∉ onlyOn f a b 1) (hy2 : y ∉ onlyOn f a b (-1))
    (hS : fourier (bindF f J y) S ≠ 0) (IH : IHyp d I₀ r₀ c Q L S.card) :
    Const f J y S := by
  obtain ⟨T, haT, hbT, hins, hTlt, hchi⟩ := exists_erase_pair H.hab ha hb
  have he : fourier (bindF f J y) {a, b} = 0 :=
    H.fourier_pair_eq_zero ((H.opt_dbl hO hQ).2 hya hyb hy1 hy2)
  have hα : ∀ ε : ℤˣ, (2 : ℝ) / 2 ^ Fintype.card κ *
      ∑ x ∈ univ.filter (fun x : κ → ℤˣ => x a * x b = ε), bindF f J y x =
        fourier (bindF f J y) ∅ := by
    intro ε
    have h := sum_side_mul_chi (bindF f J y) H.hab ε (T := ∅) (Finset.notMem_empty a)
      (Finset.notMem_empty b)
    rw [Finset.insert_empty, he, mul_zero, add_zero] at h
    simpa only [chi_empty, mul_one] using h
  have hβ : ∀ ε : ℤˣ, (2 : ℝ) / 2 ^ Fintype.card κ *
      ∑ x ∈ univ.filter (fun x : κ → ℤˣ => x a * x b = ε), bindF f J y x * chi T x =
        fourier (bindF f J y) T + sgn ε * fourier (bindF f J y) S := by
    intro ε
    have h := sum_side_mul_chi (bindF f J y) H.hab ε haT hbT
    rwa [hins] at h
  have hprop : ∀ (ε : ℤˣ) (σ : ℝ), (∀ x, x a * x b = ε → bindF f J y x ≠ 0 → chi T x = σ) →
      ∑ x ∈ univ.filter (fun x : κ → ℤˣ => x a * x b = ε), bindF f J y x * chi T x =
        σ * ∑ x ∈ univ.filter (fun x : κ → ℤˣ => x a * x b = ε), bindF f J y x := by
    intro ε σ h
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_filter] at hx
    by_cases hBx : bindF f J y x = 0
    · rw [hBx]
      ring
    · rw [h x hx.2 hBx]
      ring
  have hT0 : fourier (bindF f J y) T = 0 := by
    by_contra hT0
    obtain ⟨σ, hσ, -⟩ := IH κ f J lab hO y T hTlt hT0
    have e1 := hβ 1
    have e2 := hβ (-1)
    rw [hprop 1 σ (fun x _ hx => hσ x hx), mul_left_comm, hα 1, sgn_one, one_mul] at e1
    rw [hprop (-1) σ (fun x _ hx => hσ x hx), mul_left_comm, hα (-1), sgn_neg, sgn_one] at e2
    exact hS (by linarith)
  have hside : ∀ ε : ℤˣ, ∃ σ : ℝ, ∀ x : κ → ℤˣ, x a * x b = ε →
      (bindF f J y x ≠ 0 → chi T x = σ) ∧ (deriv y (toReal f) x ≠ 0 → chi T x = σ) := by
    intro ε
    have hyV : y ∉ onlyOn f a b ε := by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact hy1
      · exact hy2
    have hO' := (H.opt_dbl hO hQ).1 ε
    have hB' : bindF (dbl a b ε (onlyOn f a b ε) f)
        (dblFam J (onlyOn f a b ε) (onlyOn f a b (-ε))) (Sum.inl y) =
          dbl a b ε (onlyOn f a b ε) (bindF f J y) :=
      funext fun w => H.bindF_dbl ε hya hyb hyV w
    have hD' : deriv (Sum.inl y) (toReal (dbl a b ε (onlyOn f a b ε) f)) =
        dbl a b ε (onlyOn f a b ε) (deriv y (toReal f)) := by
      rw [toReal_dbl, deriv_dbl_inl (toReal f) ε _ hya hyb hyV]
    have hF' : fourier (bindF (dbl a b ε (onlyOn f a b ε) f)
        (dblFam J (onlyOn f a b ε) (onlyOn f a b (-ε))) (Sum.inl y))
          (T.map Function.Embedding.inl) ≠ 0 := by
      rw [hB']
      have hval : fourier (bindF f J y) T +
          sgn ε * fourier (bindF f J y) (insert a (insert b T)) ≠ 0 := by
        rw [hins, hT0, zero_add]
        exact mul_ne_zero (sgn_ne_zero ε) hS
      by_cases hTV : Disjoint T (onlyOn f a b ε)
      · rw [fourier_dbl_of_disjoint (bindF f J y) H.hab ε (notMem_onlyOn_left f a b ε)
          (notMem_onlyOn_right f a b ε) haT hbT hTV]
        exact hval
      · rw [fourier_dbl_of_not_disjoint (bindF f J y) H.hab ε (notMem_onlyOn_left f a b ε)
          (notMem_onlyOn_right f a b ε) haT hbT hTV]
        exact div_ne_zero hval two_ne_zero
    obtain ⟨σ, hσ1, hσ2⟩ := IH _ _ _ _ hO' (Sum.inl y) (T.map Function.Embedding.inl)
      (by rw [Finset.card_map]; exact hTlt) hF'
    refine ⟨σ, fun x hx => ?_⟩
    have hws : (Sum.elim x fun _ => 1 : κ ⊕ onlyOn f a b ε → ℤˣ) (Sum.inl a) *
        (Sum.elim x fun _ => 1 : κ ⊕ onlyOn f a b ε → ℤˣ) (Sum.inl b) = ε := hx
    have hchiw : chi (T.map Function.Embedding.inl)
        (Sum.elim x fun _ => 1 : κ ⊕ onlyOn f a b ε → ℤˣ) = chi T x := by
      rw [← chi_comp_embedding]
      rfl
    constructor
    · intro hBx
      have h := hσ1 (Sum.elim x fun _ => 1) (by rw [hB', dbl_of_mul_eq _ hws]; exact hBx)
      rwa [hchiw] at h
    · intro hDx
      have h := hσ2 (Sum.elim x fun _ => 1) (by rw [hD', dbl_of_mul_eq _ hws]; exact hDx)
      rwa [hchiw] at h
  obtain ⟨σ₁, h₁⟩ := hside 1
  obtain ⟨σ₂, h₂⟩ := hside (-1)
  have e1 := hβ 1
  have e2 := hβ (-1)
  rw [hprop 1 σ₁ (fun x hx hBx => (h₁ x hx).1 hBx), mul_left_comm, hα 1, hT0, sgn_one, one_mul,
    zero_add] at e1
  rw [hprop (-1) σ₂ (fun x hx hBx => (h₂ x hx).1 hBx), mul_left_comm, hα (-1), hT0, sgn_neg,
    sgn_one, zero_add] at e2
  have h0 : fourier (bindF f J y) ∅ ≠ 0 := fun h => hS (by rw [h, mul_zero] at e1; exact e1.symm)
  have hσ : σ₂ = -σ₁ := by
    have h' : (σ₂ + σ₁) * fourier (bindF f J y) ∅ = 0 := by linear_combination e2 + e1
    have h'' := (mul_eq_zero.mp h').resolve_right h0
    linarith
  refine ⟨σ₁, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hchi x]
    rcases Int.units_eq_one_or (x a * x b) with h | h
    · rw [h, sgn_one, one_mul, (h₁ x h).1 hx]
    · rw [h, sgn_neg, sgn_one, (h₂ x h).1 hx, hσ]
      ring
  · rw [hchi x]
    rcases Int.units_eq_one_or (x a * x b) with h | h
    · rw [h, sgn_one, one_mul, (h₁ x h).2 hx]
    · rw [h, sgn_neg, sgn_one, (h₂ x h).2 hx, hσ]
      ring

end Setup

/-- The induction step on `|S|`. -/
lemma step (hO : Opt d I₀ r₀ c Q f J lab) (hI : 0 < I₀) (hQ : PotBound d I₀ r₀ c Q L)
    {y : κ} {S : Finset κ} (hS : fourier (bindF f J y) S ≠ 0)
    (IH : IHyp d I₀ r₀ c Q L S.card) : Const f J y S := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨1, fun x _ => chi_empty x, fun x _ => chi_empty x⟩
  have hsum : ∑ l ∈ J, (if y ∈ rel (deriv l (toReal f)) then (1 : ℝ) else 0) *
      ∑ x ∈ hull (supp (deriv l (toReal f))), chi S x ≠ 0 := by
    rw [← sum_bindF_mul]
    intro h0
    apply hS
    rw [fourier, h0, mul_zero]
  obtain ⟨j₀, hj₀, hj₀S⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hsumS : ∑ x ∈ hull (supp (deriv j₀ (toReal f))), chi S x ≠ 0 := by
    intro h
    rw [h, mul_zero] at hj₀S
    exact hj₀S rfl
  obtain ⟨a, ha, b, hb, hab, hlink⟩ := exists_linked_of_sum_chi hSne hsumS
  have H : Setup d I₀ r₀ c f J lab a b := ⟨hO.1, hO.2.1, hI, hab, ⟨j₀, hj₀, hlink⟩⟩
  have hyS : y ∉ S := fun hy => hS (fourier_bindF_eq_zero hO.2.1 hI hO.2.2.1 hy)
  have hya : y ≠ a := fun h => hyS (by rw [h]; exact ha)
  have hyb : y ≠ b := fun h => hyS (by rw [h]; exact hb)
  have IH' : ∀ T : Finset κ, T.card < S.card → fourier (bindF f J y) T ≠ 0 → Const f J y T :=
    fun T hT hT0 => IH κ f J lab hO y T hT hT0
  by_cases hy1 : y ∈ onlyOn f a b 1
  · exact H.step_side ha hb hy1 hS IH'
  by_cases hy2 : y ∈ onlyOn f a b (-1)
  · exact H.step_side ha hb hy2 hS IH'
  exact H.step_main hO hQ ha hb hya hyb hy1 hy2 hS IH

/-- The claim of Lemma 7, by induction on `|S|` over all families of maximal potential. -/
theorem claim (hI : 0 < I₀) (hQ : PotBound d I₀ r₀ c Q L) (s : ℕ) :
    IHyp d I₀ r₀ c Q L s := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro κ _ _ f J lab hO y T hT hT0
    exact step hO hI hQ hT0 fun κ' _ _ g J' lab' hO' y' T' hT' hT'0 =>
      ih T.card hT κ' g J' lab' hO' y' T' hT' hT'0

end Optimal

/-- The family of Lemma 4 before its partition is formed: some maximizer carries a good family
of copies of `D_{i₀} f₀` whose flats cover the cube. -/
lemma exists_full {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} {f₀ : (ι → ℤˣ) → ℤˣ}
    (hf₀ : DegLE (toReal f₀) d) (hN₀ : (relSet f₀).card = R d) {i₀ : ι}
    (hi₀ : i₀ ∈ relSet f₀) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ)
      (lab : κ → Finset (Fin (Fintype.card ι))),
      IsMax d f ∧ Good (infl f₀ i₀) (rel (deriv i₀ (toReal f₀))).card
        (eqCount (supp (deriv i₀ (toReal f₀)))) f J lab ∧ ∀ x, indF f J x = 1 := by
  classical
  set c := eqCount (supp (deriv i₀ (toReal f₀))) with hc
  set I₀ := infl f₀ i₀ with hI₀
  set r₀ := (rel (deriv i₀ (toReal f₀))).card with hr₀
  have hI : 0 < I₀ := (infl_pos_iff f₀ i₀).mpr hi₀
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let P : ℕ → Prop := fun m => ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
    (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) (lab : κ → Finset (Fin (Fintype.card ι))),
    IsMax d f ∧ Good I₀ r₀ c f J lab ∧ J.card = m
  have hP1 : P 1 := by
    have h := good_base (comap e f₀) (e i₀)
    rw [infl_comap, card_rel_deriv_comap, eqCount_supp_deriv_comap] at h
    exact ⟨Fin (Fintype.card ι), inferInstance, inferInstance, comap e f₀, {e i₀}, _,
      ⟨hf₀.comap e, (card_relSet_comap e f₀).trans hN₀⟩, h, Finset.card_singleton _⟩
  have hPle : ∀ m, P m → m ≤ 2 ^ c := by
    rintro m ⟨κ, _, _, f, J, lab, -, hJ, rfl⟩
    exact hJ.card_le hI
  obtain ⟨M, hM⟩ : ∃ M, M = Nat.findGreatest P (2 ^ c) := ⟨_, rfl⟩
  have hMmax : ∀ m, P m → m ≤ M := fun m hm => by
    rw [hM]
    exact Nat.le_findGreatest (hPle m hm) hm
  have hPM : P M := by
    rw [hM]
    exact Nat.findGreatest_spec (hPle 1 hP1) hP1
  have hmax : ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (g : (κ' → ℤˣ) → ℤˣ)
      (J' : Finset κ'), IsMax d g → ∀ lab' : κ' → Finset (Fin (Fintype.card ι)),
      Good I₀ r₀ c g J' lab' → J'.card ≤ M :=
    fun κ' _ _ g J' hg lab' hJ' =>
      hMmax _ ⟨κ', inferInstance, inferInstance, g, J', lab', hg, hJ', rfl⟩
  have hQ : ∀ s : ℕ, ¬ ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
      (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) (lab : κ → Finset (Fin (Fintype.card ι))),
      IsMax d f ∧ Good I₀ r₀ c f J lab ∧ J.card = M ∧
      ∃ S : Finset κ, S.Nonempty ∧ S.card = s ∧ fourier (indF f J) S ≠ 0 := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      rintro ⟨κ, _, _, f, J, lab, hf, hJ, hJM, S, hSne, rfl, hS⟩
      obtain ⟨κ', _, _, g, J', lab', hg, hJ', hJ'M, T, hTne, hTlt, hT⟩ :=
        descent hf hJ hI hJM hmax hSne hS
      exact ih T.card hTlt ⟨κ', _, _, g, J', lab', hg, hJ', hJ'M, T, hTne, rfl, hT⟩
  obtain ⟨κ, _, _, f, J, lab, hf, hJ, hJM⟩ := hPM
  have hJne : J.Nonempty := by
    rw [← Finset.card_pos, hJM]
    exact lt_of_lt_of_le Nat.one_pos (hMmax 1 hP1)
  refine ⟨κ, inferInstance, inferInstance, f, J, lab, hf, hJ,
    hJ.one_of_fourier hI hJne fun S hS => ?_⟩
  by_contra hS0
  exact hQ S.card ⟨κ, _, _, f, J, lab, hf, hJ, hJM, S, hS, rfl, hS0⟩

end L7

open L7 in
/-- **Lemma 7.** Some maximizer `f` admits a partition of Lemma 4, with labels giving the blocks
of the flats, such that for every `y` and every `S` with `1̂_{B_y}(S) ≠ 0`, the character `w_S`
takes one value on `B_y` and on `{D_y f ≠ 0}`: take a covering family of maximal potential. -/
theorem lemma7 {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} {f₀ : (ι → ℤˣ) → ℤˣ}
    (hf₀ : DegLE (toReal f₀) d) (hN₀ : (relSet f₀).card = R d) {i₀ : ι}
    (hi₀ : i₀ ∈ relSet f₀) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (f : (κ → ℤˣ) → ℤˣ)
      (P : Partition f (eqCount (supp (deriv i₀ (toReal f₀))))
        (2 ^ eqCount (supp (deriv i₀ (toReal f₀)))))
      (lab : κ → Finset (Fin (Fintype.card ι))),
      DegLE (toReal f) d ∧ (relSet f).card = R d ∧
      (∀ j, infl f (P.idx j) = infl f₀ i₀) ∧
      (∀ j, (rel (deriv (P.idx j) (toReal f))).card = (rel (deriv i₀ (toReal f₀))).card) ∧
      (∀ j α β, α ≠ β → Linked (supp (deriv (P.idx j) (toReal f))) α β → lab α = lab β) ∧
      (∀ j, ∀ α ∈ rel (deriv (P.idx j) (toReal f)), ∀ β ∈ rel (deriv (P.idx j) (toReal f)),
        lab α = lab β → Linked (supp (deriv (P.idx j) (toReal f))) α β) ∧
      (∀ y S, fourier (P.bind y) S ≠ 0 → ∃ σ : ℝ, (∀ x, P.bind y x ≠ 0 → chi S x = σ) ∧
        (∀ x, deriv y (toReal f) x ≠ 0 → chi S x = σ)) := by
  classical
  set c := eqCount (supp (deriv i₀ (toReal f₀))) with hc
  set I₀ := infl f₀ i₀ with hI₀
  set r₀ := (rel (deriv i₀ (toReal f₀))).card with hr₀
  have hI : 0 < I₀ := (infl_pos_iff f₀ i₀).mpr hi₀
  obtain ⟨κ₁, _, _, f₁, J₁, lab₁, hf₁, hJ₁, hcov₁⟩ := exists_full hf₀ hN₀ hi₀
  -- `Pq q`: some maximizer carries a covering good family of potential `q`
  let Pq : ℕ → Prop := fun q => ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
    (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) (lab : κ → Finset (Fin (Fintype.card ι))),
    Opt d I₀ r₀ c q f J lab
  have hPqle : ∀ q, Pq q → q ≤ 2 ^ c * (2 ^ c * r₀) := by
    rintro q ⟨κ, _, _, f, J, lab, -, hJ, -, rfl⟩
    exact pot_le hJ hI
  have hPq₁ : Pq (pot f₁ J₁) :=
    ⟨κ₁, inferInstance, inferInstance, f₁, J₁, lab₁, hf₁, hJ₁, hcov₁, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = Nat.findGreatest Pq (2 ^ c * (2 ^ c * r₀)) := ⟨_, rfl⟩
  have hPQ : Pq Q := by
    rw [hQdef]
    exact Nat.findGreatest_spec (hPqle _ hPq₁) hPq₁
  have hQ : PotBound d I₀ r₀ c Q (Finset (Fin (Fintype.card ι))) := by
    intro κ' _ _ g J' lab' hg hJ' hcov'
    rw [hQdef]
    exact Nat.le_findGreatest (pot_le hJ' hI)
      ⟨κ', inferInstance, inferInstance, g, J', lab', hg, hJ', hcov', rfl⟩
  obtain ⟨κ, _, _, f, J, lab, hO⟩ := hPQ
  have hf := hO.1
  have hJ := hO.2.1
  have hcov := hO.2.2.1
  have hconst : ∀ y S, fourier (bindF f J y) S ≠ 0 → Const f J y S := fun y S hS =>
    claim hI hQ (S.card + 1) κ f J lab hO y S (Nat.lt_succ_self _) hS
  have hJcard : J.card = 2 ^ c := by
    have h1 := hJ.fourier_empty hI
    have h2 : fourier (indF f J) ∅ = 1 := by
      rw [fourier]
      simp only [chi_empty, mul_one, hcov, Finset.sum_const, Finset.card_univ, card_cube,
        nsmul_eq_mul]
      push_cast
      field_simp
    rw [h2, one_mul] at h1
    exact_mod_cast h1.symm
  let eJ : J ≃ Fin (2 ^ c) := Finset.equivFinOfCardEq hJcard
  have hmemJ : ∀ j, (eJ.symm j).1 ∈ J := fun j => (eJ.symm j).2
  have hneJ : ∀ j, (supp (deriv (eJ.symm j).1 (toReal f))).Nonempty := fun j =>
    hJ.supp_nonempty hI (hmemJ j)
  obtain ⟨P, hPidx, hPA⟩ : ∃ P : Partition f c (2 ^ c),
      (∀ j, P.idx j = (eJ.symm j).1) ∧
        ∀ j, P.A j = hull (supp (deriv (eJ.symm j).1 (toReal f))) :=
    ⟨{ idx := fun j => (eJ.symm j).1
       A := fun j => hull (supp (deriv (eJ.symm j).1 (toReal f)))
       flat := fun j => isFlat_hull (hneJ j)
       eq_hull := fun j => rfl
       idx_rel := fun j =>
         (infl_pos_iff f _).mp (lt_of_lt_of_eq hI (hJ.infl_eq _ (hmemJ j)).symm)
       idx_notMem_eqIdx := fun j => by
         rw [eqIdx_hull (hneJ j), mem_eqIdx]
         rintro ⟨β, hβ, hl⟩
         exact notMem_rel_deriv _ _ (mem_rel_of_linked (Ne.symm hβ) hl (hneJ j))
       pairwiseDisjoint := fun j l hjl => by
         rw [Finset.disjoint_left]
         intro x hxj hxl
         exact hjl (eJ.symm.injective
           (Subtype.ext (flat_unique hJ.le_one (hmemJ j) (hmemJ l) hxj hxl)))
       cover := fun x => by
         obtain ⟨k, hk, hxk⟩ := exists_flat hcov x
         refine ⟨eJ ⟨k, hk⟩, ?_⟩
         show x ∈ hull (supp (deriv (eJ.symm (eJ ⟨k, hk⟩)).1 (toReal f)))
         rw [Equiv.symm_apply_apply]
         exact hxk
       eqCount_eq := fun j => by
         rw [eqCount_hull (hneJ j)]
         exact hJ.eqCount_eq _ (hmemJ j) }, fun _ => rfl, fun _ => rfl⟩
  have hbind : ∀ y, P.bind y = bindF f J y := by
    intro y
    funext x
    obtain ⟨l, hl, hxl⟩ := exists_flat hcov x
    rw [bindF_eq hJ.le_one y hl hxl, Partition.bind]
    by_cases hyl : y ∈ rel (deriv l (toReal f))
    · rw [ite_eq_left hyl]
      refine ite_eq_left ⟨eJ ⟨l, hl⟩, ?_, ?_⟩
      · rw [hPidx, Equiv.symm_apply_apply]
        exact hyl
      · rw [hPA, Equiv.symm_apply_apply]
        exact hxl
    · rw [ite_eq_right hyl]
      refine ite_eq_right ?_
      rintro ⟨j, hyj, hxj⟩
      rw [hPidx] at hyj
      rw [hPA] at hxj
      rw [flat_unique hJ.le_one (hmemJ j) hl hxj hxl] at hyj
      exact hyl hyj
  refine ⟨κ, inferInstance, inferInstance, f, P, lab, hf.1, hf.2,
    fun j => by rw [hPidx]; exact hJ.infl_eq _ (hmemJ j),
    fun j => by rw [hPidx]; exact hJ.card_rel _ (hmemJ j),
    fun j α β hαβ hl => by
      rw [hPidx] at hl
      exact hJ.lab_of_linked _ (hmemJ j) α β hαβ hl,
    fun j α hα β hβ hαβ => by
      rw [hPidx] at hα hβ ⊢
      exact hJ.linked_of_lab _ (hmemJ j) α hα β hβ hαβ,
    fun y S hS => ?_⟩
  rw [hbind y] at hS ⊢
  exact hconst y S hS

end MaximalRelevantVariables
