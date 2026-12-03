module

public import MaximalRelevantVariables.Boolean

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# Claim 1: doubling

For two disjoint copies `g, h` of a nonconstant extremizer, `(s + t)g/2 + (s - t)h/2` has degree
`d + 1` and uses `2 R_d + 2` variables; both fresh signs are relevant because the branches can take
equal or opposite values. Hence `R_{d+1} ≥ 2 R_d + 2`.
-/

open Finset

namespace MaximalRelevantVariables

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coordinates of the switch: two disjoint copies of the variables and two fresh signs. -/
abbrev SwitchIdx (ι : Type*) := (ι ⊕ ι) ⊕ Fin 2

/-- The switch `(s + t) g(x)/2 + (s - t) g(y)/2`, where `s, t` are the fresh signs. -/
def switch (g : (ι → ℤˣ) → ℤˣ) (w : SwitchIdx ι → ℤˣ) : ℤˣ :=
  if w (Sum.inr 0) = w (Sum.inr 1) then w (Sum.inr 0) * g (fun i => w (Sum.inl (Sum.inl i)))
  else w (Sum.inr 0) * g (fun i => w (Sum.inl (Sum.inr i)))

lemma toReal_switch (g : (ι → ℤˣ) → ℤˣ) (w : SwitchIdx ι → ℤˣ) :
    toReal (switch g) w =
      (chi {Sum.inr 0} w + chi {Sum.inr 1} w) / 2 * toReal g (fun i => w (Sum.inl (Sum.inl i))) +
      (chi {Sum.inr 0} w - chi {Sum.inr 1} w) / 2 *
        toReal g (fun i => w (Sum.inl (Sum.inr i))) := by
  simp only [toReal, switch, chi_singleton]
  split_ifs with h
  · rw [h, sgn_mul]
    ring
  · rw [sgn_mul, sgn_eq_neg_of_ne h]
    ring

lemma degLE_switch {g : (ι → ℤˣ) → ℤˣ} {d : ℕ} (hg : DegLE (toReal g) d) :
    DegLE (toReal (switch g)) (d + 1) := by
  have hs : ∀ a : SwitchIdx ι, DegLE (chi {a}) 1 := fun a => by
    simpa using degLE_chi ({a} : Finset (SwitchIdx ι))
  have hplus : DegLE (fun w : SwitchIdx ι → ℤˣ => (chi {Sum.inr 0} w + chi {Sum.inr 1} w) / 2) 1 :=
    (((hs (Sum.inr 0)).add (hs (Sum.inr 1))).const_mul (1 / 2)).congr fun w => by ring
  have hminus : DegLE (fun w : SwitchIdx ι → ℤˣ => (chi {Sum.inr 0} w - chi {Sum.inr 1} w) / 2) 1 :=
    (((hs (Sum.inr 0)).add ((hs (Sum.inr 1)).const_mul (-1))).const_mul (1 / 2)).congr
      fun w => by ring
  have hx : DegLE (fun w : SwitchIdx ι → ℤˣ => toReal g (fun i => w (Sum.inl (Sum.inl i)))) d :=
    (hg.comp_embedding (Function.Embedding.inl.trans Function.Embedding.inl)).congr fun w => rfl
  have hy : DegLE (fun w : SwitchIdx ι → ℤˣ => toReal g (fun i => w (Sum.inl (Sum.inr i)))) d :=
    (hg.comp_embedding (Function.Embedding.inr.trans Function.Embedding.inl)).congr fun w => rfl
  have h := (hplus.mul hx).add (hminus.mul hy)
  exact (h.congr fun w => (toReal_switch g w).symm).mono (by omega)

/-- The point with copies `x`, `y` and fresh signs `s`, `t`. -/
def switchPoint (x y : ι → ℤˣ) (s t : ℤˣ) : SwitchIdx ι → ℤˣ
  | Sum.inl (Sum.inl i) => x i
  | Sum.inl (Sum.inr i) => y i
  | Sum.inr j => if j = 0 then s else t

@[simp] lemma switchPoint_xl (x y : ι → ℤˣ) (s t : ℤˣ) (i : ι) :
    switchPoint x y s t (Sum.inl (Sum.inl i)) = x i := rfl

@[simp] lemma switchPoint_yr (x y : ι → ℤˣ) (s t : ℤˣ) (i : ι) :
    switchPoint x y s t (Sum.inl (Sum.inr i)) = y i := rfl

@[simp] lemma switchPoint_s (x y : ι → ℤˣ) (s t : ℤˣ) :
    switchPoint x y s t (Sum.inr 0) = s := rfl

@[simp] lemma switchPoint_t (x y : ι → ℤˣ) (s t : ℤˣ) :
    switchPoint x y s t (Sum.inr 1) = t := rfl

lemma switch_switchPoint (g : (ι → ℤˣ) → ℤˣ) (x y : ι → ℤˣ) (s t : ℤˣ) :
    switch g (switchPoint x y s t) = if s = t then s * g x else s * g y := rfl

lemma update_switchPoint_xl (x y : ι → ℤˣ) (s t : ℤˣ) (i : ι) (v : ℤˣ) :
    Function.update (switchPoint x y s t) (Sum.inl (Sum.inl i)) v =
      switchPoint (Function.update x i v) y s t := by
  funext p
  rcases p with (j | j) | j
  · by_cases h : j = i
    · subst h
      rw [Function.update_self, switchPoint_xl, Function.update_self]
    · rw [Function.update_of_ne (fun e => h (by simpa using e)), switchPoint_xl,
        switchPoint_xl, Function.update_of_ne h]
  · rw [Function.update_of_ne (fun e => by simp at e)]
    rfl
  · rw [Function.update_of_ne (fun e => by simp at e)]
    rfl

lemma update_switchPoint_yr (x y : ι → ℤˣ) (s t : ℤˣ) (i : ι) (v : ℤˣ) :
    Function.update (switchPoint x y s t) (Sum.inl (Sum.inr i)) v =
      switchPoint x (Function.update y i v) s t := by
  funext p
  rcases p with (j | j) | j
  · rw [Function.update_of_ne (fun e => by simp at e)]
    rfl
  · by_cases h : j = i
    · subst h
      rw [Function.update_self, switchPoint_yr, Function.update_self]
    · rw [Function.update_of_ne (fun e => h (by simpa using e)), switchPoint_yr,
        switchPoint_yr, Function.update_of_ne h]
  · rw [Function.update_of_ne (fun e => by simp at e)]
    rfl

lemma update_switchPoint_s (x y : ι → ℤˣ) (s t : ℤˣ) (v : ℤˣ) :
    Function.update (switchPoint x y s t) (Sum.inr 0) v = switchPoint x y v t := by
  funext p
  rw [Function.update_apply]
  split_ifs with h
  · rw [h]
    rfl
  · rcases p with (j | j) | j
    · rfl
    · rfl
    · have hj : j ≠ 0 := fun hj => h (by rw [hj])
      show (if j = 0 then s else t) = (if j = 0 then v else t)
      rw [ite_eq_right hj, ite_eq_right hj]

lemma update_switchPoint_t (x y : ι → ℤˣ) (s t : ℤˣ) (v : ℤˣ) :
    Function.update (switchPoint x y s t) (Sum.inr 1) v = switchPoint x y s v := by
  funext p
  rw [Function.update_apply]
  split_ifs with h
  · rw [h]
    rfl
  · rcases p with (j | j) | j
    · rfl
    · rfl
    · have hj : j ≠ 1 := fun hj => h (by rw [hj])
      show (if j = 0 then s else t) = (if j = 0 then s else v)
      by_cases hj0 : j = 0
      · rw [ite_eq_left hj0, ite_eq_left hj0]
      · exfalso
        fin_cases j <;> simp_all

lemma isRel_switch_xl {g : (ι → ℤˣ) → ℤˣ} {i : ι} (hi : IsRel g i) :
    IsRel (switch g) (Sum.inl (Sum.inl i)) := by
  obtain ⟨x, hx⟩ := hi
  refine ⟨switchPoint x x 1 1, ?_⟩
  rw [switchPoint_xl, update_switchPoint_xl, switch_switchPoint, switch_switchPoint,
    ite_eq_left rfl, ite_eq_left rfl, one_mul, one_mul]
  exact hx

lemma isRel_switch_yr {g : (ι → ℤˣ) → ℤˣ} {i : ι} (hi : IsRel g i) :
    IsRel (switch g) (Sum.inl (Sum.inr i)) := by
  obtain ⟨y, hy⟩ := hi
  refine ⟨switchPoint y y 1 (-1), ?_⟩
  rw [switchPoint_yr, update_switchPoint_yr, switch_switchPoint, switch_switchPoint,
    ite_eq_right (units_ne_neg_self 1), ite_eq_right (units_ne_neg_self 1), one_mul, one_mul]
  exact hy

lemma isRel_switch_s (g : (ι → ℤˣ) → ℤˣ) : IsRel (switch g) (Sum.inr 0) := by
  let x : ι → ℤˣ := fun _ => 1
  refine ⟨switchPoint x x 1 1, ?_⟩
  rw [switchPoint_s, update_switchPoint_s, switch_switchPoint, switch_switchPoint,
    ite_eq_right (neg_units_ne_self 1), ite_eq_left rfl]
  simp only [neg_mul, one_mul]
  exact neg_units_ne_self (g x)

lemma isRel_switch_t {g : (ι → ℤˣ) → ℤˣ} {x y : ι → ℤˣ} (hxy : g x ≠ g y) :
    IsRel (switch g) (Sum.inr 1) := by
  refine ⟨switchPoint x y 1 1, ?_⟩
  rw [switchPoint_t, update_switchPoint_t, switch_switchPoint, switch_switchPoint,
    ite_eq_right (units_ne_neg_self 1), ite_eq_left rfl, one_mul, one_mul]
  exact fun h => hxy h.symm

/-- The switch of a nonconstant `g` has `2 r(g) + 2` relevant variables. -/
theorem card_relSet_switch (g : (ι → ℤˣ) → ℤˣ) {x y : ι → ℤˣ} (hxy : g x ≠ g y) :
    2 * (relSet g).card + 2 ≤ (relSet (switch g)).card := by
  let eL : ι ↪ SwitchIdx ι := Function.Embedding.inl.trans Function.Embedding.inl
  let eR : ι ↪ SwitchIdx ι := Function.Embedding.inr.trans Function.Embedding.inl
  let A := (relSet g).map eL
  let B := (relSet g).map eR
  let C : Finset (SwitchIdx ι) := {Sum.inr 0, Sum.inr 1}
  have hsub : A ∪ B ∪ C ⊆ relSet (switch g) := by
    intro p hp
    simp only [A, B, C, Finset.mem_union, Finset.mem_map, Finset.mem_insert,
      Finset.mem_singleton] at hp
    rw [mem_relSet]
    rcases hp with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | rfl | rfl
    · exact isRel_switch_xl (mem_relSet.mp hi)
    · exact isRel_switch_yr (mem_relSet.mp hi)
    · exact isRel_switch_s g
    · exact isRel_switch_t hxy
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    simp only [A, B, Finset.mem_map] at hpA hpB
    obtain ⟨i, _, rfl⟩ := hpA
    obtain ⟨j, _, h⟩ := hpB
    simp [eL, eR] at h
  have hABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    intro p hp hpC
    simp only [A, B, C, Finset.mem_union, Finset.mem_map, Finset.mem_insert,
      Finset.mem_singleton] at hp hpC
    rcases hp with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ <;> rcases hpC with h | h <;> simp [eL, eR] at h
  have hC : C.card = 2 := by
    simp [C]
  calc 2 * (relSet g).card + 2 = A.card + B.card + C.card := by
        simp only [A, B, Finset.card_map, hC]
        ring
    _ = (A ∪ B ∪ C).card := by
        rw [Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hAB]
    _ ≤ (relSet (switch g)).card := Finset.card_le_card hsub

/-- **Claim 1.** `R_{d+1} ≥ 2 R_d + 2` for `d ≥ 1`. -/
theorem R_succ_ge {d : ℕ} (hd : 1 ≤ d) : 2 * R d + 2 ≤ R (d + 1) := by
  obtain ⟨n, g, hg, hcard⟩ := exists_extremizer d
  have hpos : 0 < (relSet g).card := by
    rw [hcard]
    exact one_le_R hd
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  obtain ⟨x, hx⟩ := mem_relSet.mp hi
  have h1 := card_relSet_switch g hx
  have h2 := card_relSet_le_R (switch g) (degLE_switch hg)
  rw [hcard] at h1
  exact h1.trans h2

end MaximalRelevantVariables
