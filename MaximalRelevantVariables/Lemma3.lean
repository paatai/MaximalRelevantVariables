module

public import MaximalRelevantVariables.Cube

/-!
# Lemma 3: the construction (4)

Duplicating the variables of least degree level by level, and then adding the parity variable,
turns a Boolean function `u` with an index `i` of least degree `a < d` into a Boolean function
with `2^d w(u) + 2^{d-a}` relevant variables, influence `2^{a-d} Inf_i(u)` at `i`, and at most
`R(D_i u) + d - a + 1` variables in its derivative at `i`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MaximalRelevantVariables

open Finset

section Aux

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Derivatives and sums of squares of expansions -/

lemma occurs_deriv_iff_exists_pair (φ : (ι → ℤˣ) → ℝ) (i j : ι) :
    Occurs (deriv i φ) j ↔ j ≠ i ∧ ∃ T, i ∈ T ∧ j ∈ T ∧ fourier φ T ≠ 0 := by
  constructor
  · rintro ⟨S, hjS, hS⟩
    rw [fourier_deriv] at hS
    split_ifs at hS with hiS
    · exact absurd rfl hS
    · exact ⟨fun h => hiS (h ▸ hjS), insert i S, mem_insert_self i S, mem_insert_of_mem hjS, hS⟩
  · rintro ⟨hji, T, hiT, hjT, hT⟩
    refine ⟨T.erase i, mem_erase.mpr ⟨hji, hjT⟩, ?_⟩
    rw [fourier_deriv, ite_eq_right (notMem_erase i T), insert_erase hiT]
    exact hT

lemma mem_rel_deriv_iff_exists_pair (φ : (ι → ℤˣ) → ℝ) (i j : ι) :
    j ∈ rel (deriv i φ) ↔ j ≠ i ∧ ∃ T, i ∈ T ∧ j ∈ T ∧ fourier φ T ≠ 0 := by
  rw [mem_rel_iff_occurs, occurs_deriv_iff_exists_pair]

lemma sum_sq_fourier_eq_of_injOn {α : Type*} [Fintype α] (c : α → ℝ) (m : α → Finset ι)
    {φ : (ι → ℤˣ) → ℝ} (hφ : ∀ x, φ x = ∑ t, c t * chi (m t) x)
    (hm : ∀ t t', c t ≠ 0 → c t' ≠ 0 → m t = m t' → t = t') (P : Finset ι → Prop)
    [DecidablePred P] :
    ∑ T ∈ univ.filter P, fourier φ T ^ 2 = ∑ t ∈ univ.filter (fun t => P (m t)), c t ^ 2 := by
  have hT : ∀ T, fourier φ T ^ 2 = ∑ t ∈ univ.filter (fun t => m t = T), c t ^ 2 := by
    intro T
    rw [fourier_eq_sum_of_eq univ c m hφ T]
    by_cases h : ∃ t ∈ univ.filter (fun t => m t = T), c t ≠ 0
    · obtain ⟨t₀, ht₀, hc₀⟩ := h
      have hz : ∀ t ∈ univ.filter (fun t => m t = T), t ≠ t₀ → c t = 0 := by
        intro t ht hne
        by_contra hc
        exact hne (hm t t₀ hc hc₀ ((mem_filter.mp ht).2.trans (mem_filter.mp ht₀).2.symm))
      rw [sum_eq_single_of_mem t₀ ht₀ hz,
        sum_eq_single_of_mem t₀ ht₀ fun t ht hne => by rw [hz t ht hne]; ring]
    · push Not at h
      rw [sum_eq_zero h, sum_eq_zero fun t ht => by rw [h t ht]; ring]
      ring
  simp_rw [hT]
  rw [sum_fiberwise_eq_sum_filter]
  congr 1
  ext t
  simp

/-! ### The duplication -/

lemma fourier_ne_zero_of_dupCoef_ne_zero {L : Finset ι} {G : (ι → ℤˣ) → ℝ}
    {t : Finset ι × Fin 4} (ht : dupCoef L G t ≠ 0) : fourier G t.1 ≠ 0 :=
  fun h => ht (dupCoef_eq_zero_of_fourier h)

lemma not_disjoint_of_dupCoef_ne_zero {L : Finset ι} {G : (ι → ℤˣ) → ℝ}
    {t : Finset ι × Fin 4} (ht : dupCoef L G t ≠ 0) (hj : t.2 ≠ 0) : ¬ Disjoint t.1 L :=
  fun hd => ht (by simp [dupCoef, hd, hj])

lemma card_dupMask_le_succ (L : Finset ι) (t : Finset ι × Fin 4) :
    (dupMask L t).card ≤ t.1.card + 1 := by
  obtain ⟨S, j⟩ := t
  fin_cases j
  · simp
  · simpa using card_insert_le (zDup L) (S.map (eOrig L))
  · simp
  · simpa using card_insert_le (zDup L) (S.map (eCopy L))

lemma dupMask_eq_or_card_le {L : Finset ι} {g : (ι → ℤˣ) → ℤˣ} {b : ℕ}
    (hL : ∀ y ∈ L, localDeg (toReal g) y ≤ b) {t : Finset ι × Fin 4}
    (ht : dupCoef L (toReal g) t ≠ 0) :
    dupMask L t = t.1.map (eOrig L) ∨ (dupMask L t).card ≤ b + 1 := by
  have hS := fourier_ne_zero_of_dupCoef_ne_zero ht
  have hd := not_disjoint_of_dupCoef_ne_zero ht
  obtain ⟨S, j⟩ := t
  by_cases hj : j = 0
  · subst hj
    exact Or.inl rfl
  · obtain ⟨y, hyS, hyL⟩ := not_disjoint_iff.mp (hd hj)
    have h1 : S.card ≤ localDeg (toReal g) y := le_localDeg hyS hS
    have h2 := hL y hyL
    have h3 : (dupMask L (S, j)).card ≤ S.card + 1 := card_dupMask_le_succ L (S, j)
    exact Or.inr (by omega)

lemma localDeg_dup_le {L : Finset ι} {g : (ι → ℤˣ) → ℤˣ} {b : ℕ}
    (hL : ∀ y ∈ L, localDeg (toReal g) y ≤ b) (v : DupIdx L) {m : ℕ} (hbm : b + 1 ≤ m)
    (hv : ∀ S, v ∈ S.map (eOrig L) → fourier (toReal g) S ≠ 0 → S.card ≤ m) :
    localDeg (toReal (dup L g)) v ≤ m := by
  refine localDeg_le fun T hvT hT => ?_
  obtain ⟨t, -, rfl, ht⟩ := exists_term_of_fourier_ne_zero univ _ _ (toReal_dup_eq L g) hT
  rcases dupMask_eq_or_card_le hL ht with h | h
  · rw [h] at hvT ⊢
    rw [card_map]
    exact hv _ hvT (fourier_ne_zero_of_dupCoef_ne_zero ht)
  · omega

lemma degLE_dup_of_localDeg_le {L : Finset ι} {g : (ι → ℤˣ) → ℤˣ} {b d : ℕ}
    (hg : DegLE (toReal g) d) (hL : ∀ y ∈ L, localDeg (toReal g) y ≤ b) (hbd : b < d) :
    DegLE (toReal (dup L g)) d := by
  intro T hT
  by_contra hne
  obtain ⟨t, -, rfl, ht⟩ := exists_term_of_fourier_ne_zero univ _ _ (toReal_dup_eq L g) hne
  rcases dupMask_eq_or_card_le hL ht with h | h
  · rw [h, card_map] at hT
    exact fourier_ne_zero_of_dupCoef_ne_zero ht (hg _ hT)
  · omega

lemma mem_of_inl_mem_dupMask {L : Finset ι} {t : Finset ι × Fin 4} {y : ι}
    (h : (Sum.inl y : DupIdx L) ∈ dupMask L t) : y ∈ t.1 := by
  obtain ⟨S, j⟩ := t
  have hc : (Sum.inl y : DupIdx L) ∈ S.map (eCopy L) → y ∈ S := by
    intro hy
    obtain ⟨x, hx, hxy⟩ := mem_map.mp hy
    by_cases hxL : x ∈ L
    · simp [eCopy, copyMap, hxL] at hxy
    · simp only [eCopy, Function.Embedding.coeFn_mk, copyMap, dite_eq_right hxL,
        Sum.inl.injEq] at hxy
      exact hxy ▸ hx
  fin_cases j <;>
    simp only [Fin.zero_eta, dupMask_zero, Fin.mk_one, dupMask_one, Fin.reduceFinMk, dupMask_two,
      dupMask_three] at h ⊢
  · exact mem_map_eOrig.mp h
  · rcases mem_insert.mp h with h | h
    · simp [zDup] at h
    · exact mem_map_eOrig.mp h
  · exact hc h
  · rcases mem_insert.mp h with h | h
    · simp [zDup] at h
    · exact hc h

lemma dupMask_subset_of_inl_mem {L : Finset ι} {t : Finset ι × Fin 4} {y : ι} (hy : y ∈ L)
    (h : (Sum.inl y : DupIdx L) ∈ dupMask L t) :
    dupMask L t ⊆ insert (zDup L) (t.1.map (eOrig L)) := by
  obtain ⟨S, j⟩ := t
  fin_cases j <;>
    simp only [Fin.zero_eta, dupMask_zero, Fin.mk_one, dupMask_one, Fin.reduceFinMk, dupMask_two,
      dupMask_three] at h ⊢
  · exact subset_insert _ _
  · exact Subset.rfl
  · exact absurd h (image_eCopy_inl hy)
  · rcases mem_insert.mp h with h | h
    · simp [zDup] at h
    · exact absurd h (image_eCopy_inl hy)

lemma zDup_mem_dupMask_iff (L S : Finset ι) (j : Fin 4) :
    zDup L ∈ dupMask L (S, j) ↔ j = 1 ∨ j = 3 := by
  fin_cases j
  · exact iff_of_false (zDup_notMem_map_eOrig L S) (by decide)
  · exact iff_of_true (mem_insert_self _ _) (by decide)
  · exact iff_of_false (zDup_notMem_map_eCopy L S) (by decide)
  · exact iff_of_true (mem_insert_self _ _) (by decide)

lemma erase_zDup_dupMask (L S : Finset ι) (j : Fin 4) :
    (dupMask L (S, j)).erase (zDup L) =
      if j = 0 ∨ j = 1 then S.map (eOrig L) else S.map (eCopy L) := by
  fin_cases j
  · exact erase_eq_of_notMem (zDup_notMem_map_eOrig L S)
  · exact erase_insert (zDup_notMem_map_eOrig L S)
  · exact erase_eq_of_notMem (zDup_notMem_map_eCopy L S)
  · exact erase_insert (zDup_notMem_map_eCopy L S)

lemma eq_of_dupMask_eq {L : Finset ι} {G : (ι → ℤˣ) → ℝ} {t t' : Finset ι × Fin 4}
    (ht : dupCoef L G t ≠ 0) (ht' : dupCoef L G t' ≠ 0) (h : dupMask L t = dupMask L t') :
    t = t' := by
  obtain ⟨S, j⟩ := t
  obtain ⟨S', j'⟩ := t'
  have hd : j ≠ 0 → ¬ Disjoint S L := not_disjoint_of_dupCoef_ne_zero ht
  have hd' : j' ≠ 0 → ¬ Disjoint S' L := not_disjoint_of_dupCoef_ne_zero ht'
  have hz : (j = 1 ∨ j = 3) ↔ (j' = 1 ∨ j' = 3) := by
    rw [← zDup_mem_dupMask_iff L S, ← zDup_mem_dupMask_iff L S', h]
  have he := congrArg (Finset.erase · (zDup L)) h
  simp only [erase_zDup_dupMask] at he
  have key₁ : ∀ a b : Fin 4, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) →
      ((a = 1 ∨ a = 3) ↔ (b = 1 ∨ b = 3)) → a = b := by decide
  have key₂ : ∀ a b : Fin 4, ¬ (a = 0 ∨ a = 1) → ¬ (b = 0 ∨ b = 1) →
      ((a = 1 ∨ a = 3) ↔ (b = 1 ∨ b = 3)) → a = b := by decide
  by_cases ho : j = 0 ∨ j = 1 <;> by_cases ho' : j' = 0 ∨ j' = 1
  · rw [ite_eq_left ho, ite_eq_left ho'] at he
    exact Prod.ext (map_injective _ he) (key₁ j j' ho ho' hz)
  · rw [ite_eq_left ho, ite_eq_right ho'] at he
    exact absurd he (map_eOrig_ne_map_eCopy (hd' fun h0 => ho' (Or.inl h0)))
  · rw [ite_eq_right ho, ite_eq_left ho'] at he
    exact absurd he.symm (map_eOrig_ne_map_eCopy (hd fun h0 => ho (Or.inl h0)))
  · rw [ite_eq_right ho, ite_eq_right ho'] at he
    exact Prod.ext (map_injective _ he) (key₂ j j' ho ho' hz)

lemma occurs_of_occurs_dup_inl {L : Finset ι} {g : (ι → ℤˣ) → ℤˣ} {y : ι}
    (h : Occurs (toReal (dup L g)) (Sum.inl y)) : Occurs (toReal g) y := by
  obtain ⟨T, hyT, hT⟩ := h
  obtain ⟨t, -, rfl, ht⟩ := exists_term_of_fourier_ne_zero univ _ _ (toReal_dup_eq L g) hT
  exact ⟨t.1, mem_of_inl_mem_dupMask hyT, fourier_ne_zero_of_dupCoef_ne_zero ht⟩

lemma occurs_dup_of_mem {L : Finset ι} {g : (ι → ℤˣ) → ℤˣ} {y : ι} (hy : y ∈ L)
    (hocc : Occurs (toReal g) y) {v : DupIdx L}
    (hv : v = Sum.inl y ∨ v = Sum.inr (Sum.inl ⟨y, hy⟩) ∨ v = zDup L) :
    Occurs (toReal (dup L g)) v ∧ localDeg (toReal g) y + 1 ≤ localDeg (toReal (dup L g)) v := by
  obtain ⟨S, hyS, hS, hcard⟩ := exists_localDeg_eq hocc
  have hSL : ¬ Disjoint S L := not_disjoint_iff.mpr ⟨y, hyS, hy⟩
  obtain ⟨h1, h3⟩ := fourier_dup_sel L g hSL
  have hne1 : fourier (toReal (dup L g)) (insert (zDup L) (S.map (eOrig L))) ≠ 0 := by
    rw [h1]
    exact div_ne_zero hS two_ne_zero
  have hne3 : fourier (toReal (dup L g)) (insert (zDup L) (S.map (eCopy L))) ≠ 0 := by
    rw [h3]
    exact neg_ne_zero.mpr (div_ne_zero hS two_ne_zero)
  have hc1 : (insert (zDup L) (S.map (eOrig L))).card = localDeg (toReal g) y + 1 := by
    rw [card_insert_of_notMem (zDup_notMem_map_eOrig L S), card_map, hcard]
  have hc3 : (insert (zDup L) (S.map (eCopy L))).card = localDeg (toReal g) y + 1 := by
    rw [card_insert_of_notMem (zDup_notMem_map_eCopy L S), card_map, hcard]
  rcases hv with rfl | rfl | rfl
  · have hm : (Sum.inl y : DupIdx L) ∈ insert (zDup L) (S.map (eOrig L)) :=
      mem_insert_of_mem (mem_map_eOrig.mpr hyS)
    exact ⟨⟨_, hm, hne1⟩, hc1 ▸ le_localDeg hm hne1⟩
  · have hm : (Sum.inr (Sum.inl ⟨y, hy⟩) : DupIdx L) ∈ insert (zDup L) (S.map (eCopy L)) :=
      mem_insert_of_mem ((mem_map_eCopy_copy hy).mpr hyS)
    exact ⟨⟨_, hm, hne3⟩, hc3 ▸ le_localDeg hm hne3⟩
  · have hm : zDup L ∈ insert (zDup L) (S.map (eOrig L)) := mem_insert_self _ _
    exact ⟨⟨_, hm, hne1⟩, hc1 ▸ le_localDeg hm hne1⟩

lemma occurs_dup_inl_of_le {L : Finset ι} {g : (ι → ℤˣ) → ℤˣ} {b : ℕ}
    (hL : ∀ y ∈ L, localDeg (toReal g) y ≤ b) {y : ι} (hocc : Occurs (toReal g) y)
    (hyb : b + 1 ≤ localDeg (toReal g) y) :
    Occurs (toReal (dup L g)) (Sum.inl y) ∧
      localDeg (toReal (dup L g)) (Sum.inl y) = localDeg (toReal g) y := by
  obtain ⟨S, hyS, hS, hcard⟩ := exists_localDeg_eq hocc
  have hSL : Disjoint S L := by
    rw [disjoint_left]
    intro x hxS hxL
    have h1 := le_localDeg hxS hS
    have h2 := hL x hxL
    omega
  have hne : fourier (toReal (dup L g)) (S.map (eOrig L)) ≠ 0 := by
    rw [fourier_dup_orig L g hSL]
    exact hS
  have hm : (Sum.inl y : DupIdx L) ∈ S.map (eOrig L) := mem_map_eOrig.mpr hyS
  refine ⟨⟨_, hm, hne⟩, le_antisymm ?_ ?_⟩
  · exact localDeg_dup_le hL _ hyb fun S' hS' hS'ne =>
      le_localDeg (mem_map_eOrig.mp hS') hS'ne
  · have := le_localDeg hm hne
    rwa [card_map, hcard] at this

lemma infl_dup_inl (L : Finset ι) (g : (ι → ℤˣ) → ℤˣ) {i : ι} (hi : i ∈ L) :
    infl (dup L g) (Sum.inl i) * 2 = infl g i := by
  rw [infl_eq_sum_fourier, infl_eq_sum_fourier,
    sum_sq_fourier_eq_of_injOn (dupCoef L (toReal g)) (dupMask L) (toReal_dup_eq L g)
      (fun t t' ht ht' h => eq_of_dupMask_eq ht ht' h) (fun T => Sum.inl i ∈ T),
    sum_filter, sum_filter, Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun S _ => ?_
  have hz : (Sum.inl i : DupIdx L) ≠ zDup L := eOrig_ne_zDup L i
  have m1 : (Sum.inl i : DupIdx L) ∈ insert (zDup L) (S.map (eOrig L)) ↔ i ∈ S := by
    rw [mem_insert, mem_map_eOrig, or_iff_right hz]
  have m2 : (Sum.inl i : DupIdx L) ∉ S.map (eCopy L) := image_eCopy_inl hi
  have m3 : (Sum.inl i : DupIdx L) ∉ insert (zDup L) (S.map (eCopy L)) := by
    rw [mem_insert, not_or]
    exact ⟨hz, m2⟩
  rw [Fin.sum_univ_four]
  simp only [dupMask_zero, dupMask_one, dupMask_two, dupMask_three, mem_map_eOrig, m1, m2, m3,
    ↓reduceIte, add_zero]
  by_cases hiS : i ∈ S
  · have hS : ¬ Disjoint S L := not_disjoint_iff.mpr ⟨i, hiS, hi⟩
    simp [hiS, dupCoef, hS]
    ring
  · simp only [hiS, ↓reduceIte, add_zero, zero_mul]

lemma rel_deriv_dup_subset (L : Finset ι) (g : (ι → ℤˣ) → ℤˣ) {i : ι} (hi : i ∈ L) :
    rel (deriv (Sum.inl i) (toReal (dup L g))) ⊆
      insert (zDup L) ((rel (deriv i (toReal g))).map (eOrig L)) := by
  intro v hv
  obtain ⟨hvi, T, hiT, hvT, hT⟩ := (mem_rel_deriv_iff_exists_pair _ _ _).mp hv
  obtain ⟨t, -, rfl, ht⟩ := exists_term_of_fourier_ne_zero univ _ _ (toReal_dup_eq L g) hT
  have hiS := mem_of_inl_mem_dupMask hiT
  rcases mem_insert.mp (dupMask_subset_of_inl_mem hi hiT hvT) with rfl | hv'
  · exact mem_insert_self _ _
  · obtain ⟨y, hyS, rfl⟩ := mem_map.mp hv'
    refine mem_insert_of_mem (mem_map_of_mem _ ((mem_rel_deriv_iff_exists_pair _ _ _).mpr
      ⟨?_, t.1, hiS, hyS, fourier_ne_zero_of_dupCoef_ne_zero ht⟩))
    rintro rfl
    exact hvi rfl

/-! ### The parity variable -/

lemma fourier_parityFun_parityMask (d : ℕ) (f : (ι → ℤˣ) → ℤˣ) (S : Finset ι) :
    fourier (toReal (parityFun d f)) (parityMask d S) = fourier (toReal f) S := by
  rw [fourier_eq_sum_of_eq univ _ _ (toReal_parityFun d f), sum_eq_single S]
  · intro S' hS' hne
    simp only [mem_filter, mem_univ, true_and] at hS'
    exact absurd (parityMask_injective d hS') hne
  · simp

lemma infl_parityFun_inl (d : ℕ) (f : (ι → ℤˣ) → ℤˣ) (i : ι) :
    infl (parityFun d f) (Sum.inl i) = infl f i := by
  rw [infl_eq_sum_fourier, infl_eq_sum_fourier,
    sum_sq_fourier_eq_of_injOn (fourier (toReal f)) (parityMask d) (toReal_parityFun d f)
      (fun S S' _ _ h => parityMask_injective d h) (fun T => Sum.inl i ∈ T)]
  simp_rw [mem_parityMask_inl]

lemma rel_deriv_parityFun_subset (d : ℕ) (f : (ι → ℤˣ) → ℤˣ) (i : ι) :
    rel (deriv (Sum.inl i) (toReal (parityFun d f))) ⊆
      insert (Sum.inr ()) ((rel (deriv i (toReal f))).map Function.Embedding.inl) := by
  intro v hv
  obtain ⟨hvi, T, hiT, hvT, hT⟩ := (mem_rel_deriv_iff_exists_pair _ _ _).mp hv
  obtain ⟨S, -, rfl, hS⟩ := exists_term_of_fourier_ne_zero univ _ _ (toReal_parityFun d f) hT
  rcases v with y | ⟨⟩
  · rw [mem_parityMask_inl] at hiT hvT
    exact mem_insert_of_mem (mem_map.mpr ⟨y, (mem_rel_deriv_iff_exists_pair _ _ _).mpr
      ⟨fun h => hvi (h ▸ rfl), S, hiT, hvT, hS⟩, rfl⟩)
  · exact mem_insert_self _ _

lemma card_relSet_lt_parityFun {d : ℕ} {f : (ι → ℤˣ) → ℤˣ} {S : Finset ι}
    (hS : fourier (toReal f) S ≠ 0) (hodd : (d + S.card) % 2 = 1) :
    (relSet f).card < (relSet (parityFun d f)).card := by
  have hu : Sum.inr () ∈ relSet (parityFun d f) :=
    mem_relSet_of_fourier (T := parityMask d S) (by rw [fourier_parityFun_parityMask]; exact hS)
      (by simp [parityMask, hodd])
  have hsub : insert (Sum.inr ()) ((relSet f).map Function.Embedding.inl) ⊆
      relSet (parityFun d f) := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact hu
    · obtain ⟨j, hj, rfl⟩ := mem_map.mp hv
      exact mem_relSet.mpr (isRel_parityFun_old (mem_relSet.mp hj))
  have := card_le_card hsub
  rwa [card_insert_of_notMem (by simp), card_map] at this

end Aux

/-! ### Raising the least degree by one -/

lemma lemma3_step {ι : Type} [Fintype ι] [DecidableEq ι] (h : (ι → ℤˣ) → ℤˣ) {d b : ℕ}
    (hbd : b < d) (hh : DegLE (toReal h) d) (hmin : ∀ j ∈ relSet h, b ≤ localDeg (toReal h) j)
    {i : ι} (hi : i ∈ relSet h) (hib : localDeg (toReal h) i = b) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (h' : (κ → ℤˣ) → ℤˣ) (i' : κ),
      DegLE (toReal h') d ∧ (∀ j ∈ relSet h', b + 1 ≤ localDeg (toReal h') j) ∧
      i' ∈ relSet h' ∧ localDeg (toReal h') i' = b + 1 ∧
      spot d (toReal h') = spot d (toReal h) + 2 ^ (d - (b + 1)) ∧
      infl h' i' * 2 = infl h i ∧
      (rel (deriv i' (toReal h'))).card ≤ (rel (deriv i (toReal h))).card + 1 ∧
      ∃ S, i' ∈ S ∧ fourier (toReal h') S ≠ 0 ∧ S.card = b := by
  classical
  obtain ⟨L, hmemL⟩ : ∃ L : Finset ι,
      ∀ y, y ∈ L ↔ Occurs (toReal h) y ∧ localDeg (toReal h) y ≤ b :=
    ⟨univ.filter fun y => Occurs (toReal h) y ∧ localDeg (toReal h) y ≤ b, fun y => by simp⟩
  have hL : ∀ y ∈ L, localDeg (toReal h) y ≤ b := fun y hy => ((hmemL y).mp hy).2
  have hLeq : ∀ y ∈ L, localDeg (toReal h) y = b := fun y hy =>
    le_antisymm (hL y hy) (hmin y ((occurs_toReal_iff h y).mp ((hmemL y).mp hy).1))
  have hocc_i : Occurs (toReal h) i := (occurs_toReal_iff h i).mpr hi
  have hiL : i ∈ L := (hmemL i).mpr ⟨hocc_i, hib.le⟩
  have hlow : ∀ y (hy : y ∈ L) (v : DupIdx L),
      (v = Sum.inl y ∨ v = Sum.inr (Sum.inl ⟨y, hy⟩) ∨ v = zDup L) →
      Occurs (toReal (dup L h)) v ∧ localDeg (toReal (dup L h)) v = b + 1 := by
    intro y hy v hv
    obtain ⟨hocc, hge⟩ := occurs_dup_of_mem hy ((hmemL y).mp hy).1 hv
    rw [hLeq y hy] at hge
    refine ⟨hocc, le_antisymm ?_ hge⟩
    rcases hv with rfl | rfl | rfl
    · exact localDeg_dup_le hL _ le_rfl fun S hS hSne =>
        ((le_localDeg (mem_map_eOrig.mp hS) hSne).trans (hL y hy)).trans (Nat.le_succ b)
    · exact localDeg_dup_le hL _ le_rfl fun S hS _ => absurd hS (copy_notMem_map_eOrig hy)
    · exact localDeg_dup_le hL _ le_rfl fun S hS _ => absurd hS (zDup_notMem_map_eOrig L S)
  have hhigh : ∀ y, Occurs (toReal h) y → y ∉ L →
      Occurs (toReal (dup L h)) (Sum.inl y) ∧
        localDeg (toReal (dup L h)) (Sum.inl y) = localDeg (toReal h) y ∧
        b + 1 ≤ localDeg (toReal h) y := by
    intro y hy hyL
    have hyb : b + 1 ≤ localDeg (toReal h) y := by
      by_contra hc
      exact hyL ((hmemL y).mpr ⟨hy, by omega⟩)
    obtain ⟨h1, h2⟩ := occurs_dup_inl_of_le hL hy hyb
    exact ⟨h1, h2, hyb⟩
  have hdeg : DegLE (toReal (dup L h)) d := degLE_dup_of_localDeg_le hh hL hbd
  have hmin' : ∀ v ∈ relSet (dup L h), b + 1 ≤ localDeg (toReal (dup L h)) v := by
    intro v hv
    have hv' := (occurs_toReal_iff _ v).mpr hv
    rcases v with y | ⟨y, hy⟩ | ⟨⟩
    · by_cases hyL : y ∈ L
      · exact (hlow y hyL _ (Or.inl rfl)).2.ge
      · obtain ⟨-, h2, h3⟩ := hhigh y (occurs_of_occurs_dup_inl hv') hyL
        omega
    · exact (hlow y hy _ (Or.inr (Or.inl rfl))).2.ge
    · exact (hlow i hiL _ (Or.inr (Or.inr rfl))).2.ge
  have hspot : spot d (toReal (dup L h)) = spot d (toReal h) + 2 ^ (d - (b + 1)) := by
    set A := 2 ^ (d - (b + 1)) with hA
    have hA2 : 2 ^ (d - b) = A + A := by
      rw [hA, ← two_mul, ← pow_succ']
      congr 1
      omega
    let cO : ι → ℕ := fun y =>
      if Occurs (toReal h) y then 2 ^ (d - localDeg (toReal h) y) else 0
    let cN : DupIdx L → ℕ := fun v =>
      if Occurs (toReal (dup L h)) v then 2 ^ (d - localDeg (toReal (dup L h)) v) else 0
    have e1 : spot d (toReal (dup L h)) = ∑ y, cN (Sum.inl y) +
        (∑ y : {y // y ∈ L}, cN (Sum.inr (Sum.inl y)) + cN (zDup L)) := by
      unfold spot
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp [cN, zDup]
    have e2 : spot d (toReal h) = ∑ y, cO y := rfl
    have hz : cN (zDup L) = A := by
      obtain ⟨h1, h2⟩ := hlow i hiL (zDup L) (Or.inr (Or.inr rfl))
      simp only [cN, ite_eq_left h1, h2, hA]
    have hc : ∀ y : {y // y ∈ L}, cN (Sum.inr (Sum.inl y)) = A := by
      rintro ⟨y, hy⟩
      obtain ⟨h1, h2⟩ := hlow y hy _ (Or.inr (Or.inl rfl))
      simp only [cN, ite_eq_left h1, h2, hA]
    have hl : ∀ y, cN (Sum.inl y) = if y ∈ L then A else cO y := by
      intro y
      by_cases hyL : y ∈ L
      · obtain ⟨h1, h2⟩ := hlow y hyL _ (Or.inl rfl)
        simp only [cN, ite_eq_left h1, h2, ite_eq_left hyL, hA]
      · rw [ite_eq_right hyL]
        by_cases hy : Occurs (toReal h) y
        · obtain ⟨h1, h2, -⟩ := hhigh y hy hyL
          simp only [cN, cO, ite_eq_left h1, ite_eq_left hy, h2]
        · have : ¬ Occurs (toReal (dup L h)) (Sum.inl y) := fun h' =>
            hy (occurs_of_occurs_dup_inl h')
          simp only [cN, cO, ite_eq_right this, ite_eq_right hy]
    have ho : ∀ y, cO y = (if y ∈ L then A else cO y) + (if y ∈ L then A else 0) := by
      intro y
      by_cases hyL : y ∈ L
      · simp only [cO, ite_eq_left hyL, ite_eq_left ((hmemL y).mp hyL).1, hLeq y hyL, hA2]
      · simp only [ite_eq_right hyL, add_zero]
    rw [e1, e2]
    simp_rw [hl, hc, hz]
    conv_rhs => rw [sum_congr rfl fun y _ => ho y]
    rw [sum_add_distrib]
    simp [sum_ite_mem]
    ring
  obtain ⟨S, hiS, hS, hcard⟩ := exists_localDeg_eq hocc_i
  have hmask : fourier (toReal (dup L h)) (S.map (eOrig L)) ≠ 0 := by
    rw [fourier_dup_orig_of_not_disjoint L h (not_disjoint_iff.mpr ⟨i, hiS, hiL⟩)]
    exact div_ne_zero hS two_ne_zero
  have hrel : (rel (deriv (Sum.inl i) (toReal (dup L h)))).card ≤
      (rel (deriv i (toReal h))).card + 1 := by
    have h1 := card_le_card (rel_deriv_dup_subset L h hiL)
    have h2 := card_insert_le (zDup L) ((rel (deriv i (toReal h))).map (eOrig L))
    rw [card_map] at h2
    omega
  exact ⟨DupIdx L, inferInstance, inferInstance, dup L h, Sum.inl i, hdeg, hmin',
    (occurs_toReal_iff _ _).mp (hlow i hiL _ (Or.inl rfl)).1, (hlow i hiL _ (Or.inl rfl)).2,
    hspot, infl_dup_inl L h hiL, hrel, S.map (eOrig L), mem_map_eOrig.mpr hiS, hmask,
    by rw [card_map, hcard, hib]⟩

/-! ### Iterating up to degree `d` -/

lemma lemma3_iter (m : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (h : (ι → ℤˣ) → ℤˣ)
    {d b : ℕ} (hd : d = b + m + 1) (hh : DegLE (toReal h) d)
    (hmin : ∀ j ∈ relSet h, b ≤ localDeg (toReal h) j) {i : ι} (hi : i ∈ relSet h)
    (hib : localDeg (toReal h) i = b) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (h' : (κ → ℤˣ) → ℤˣ) (i' : κ),
      DegLE (toReal h') d ∧ (∀ j ∈ relSet h', localDeg (toReal h') j = d) ∧
      spot d (toReal h') + 1 = spot d (toReal h) + 2 ^ (m + 1) ∧
      infl h' i' * 2 ^ (m + 1) = infl h i ∧
      (rel (deriv i' (toReal h'))).card ≤ (rel (deriv i (toReal h))).card + (m + 1) ∧
      ∃ S, i' ∈ S ∧ fourier (toReal h') S ≠ 0 ∧ S.card + 1 = d := by
  induction m generalizing ι b with
  | zero =>
    obtain ⟨κ, hκ, hκ', h₁, i₁, hdeg₁, hmin₁, -, -, hspot₁, hinfl₁, hrel₁, S, hiS, hS, hSc⟩ :=
      lemma3_step h (by omega) hh hmin hi hib
    have hd0 : d - (b + 1) = 0 := by omega
    refine ⟨κ, hκ, hκ', h₁, i₁, hdeg₁, fun j hj => le_antisymm (localDeg_le_of_degLE hdeg₁ j)
      (by have := hmin₁ j hj; omega), ?_, by simpa using hinfl₁, by simpa using hrel₁,
      S, hiS, hS, by omega⟩
    rw [hspot₁, hd0]
    simp
  | succ m ih =>
    obtain ⟨κ, hκ, hκ', h₁, i₁, hdeg₁, hmin₁, hi₁, hib₁, hspot₁, hinfl₁, hrel₁, -⟩ :=
      lemma3_step h (by omega) hh hmin hi hib
    obtain ⟨κ', hκ₂, hκ₂', h', i', hdeg', hall', hspot', hinfl', hrel', hmask'⟩ :=
      ih h₁ (b := b + 1) (by omega) hdeg₁ hmin₁ hi₁ hib₁
    have hdm : d - (b + 1) = m + 1 := by omega
    rw [hdm] at hspot₁
    refine ⟨κ', hκ₂, hκ₂', h', i', hdeg', hall', ?_, ?_, by omega, hmask'⟩
    · rw [hspot', hspot₁, pow_succ 2 (m + 1)]
      ring
    · rw [pow_succ, ← mul_assoc, hinfl', hinfl₁]

/-- **Lemma 3**, the construction (4). -/
theorem lemma3_construction {ι : Type} [Fintype ι] [DecidableEq ι] (u : (ι → ℤˣ) → ℤˣ) {d : ℕ}
    (hu : DegLE (toReal u) d) {i : ι} (hi : i ∈ relSet u)
    (hmin : ∀ j ∈ relSet u, localDeg (toReal u) i ≤ localDeg (toReal u) j)
    (ha : localDeg (toReal u) i < d) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (F : (κ → ℤˣ) → ℤˣ) (i' : κ),
      DegLE (toReal F) d ∧
      spot d (toReal u) + 2 ^ (d - localDeg (toReal u) i) ≤ (relSet F).card ∧
      infl F i' * 2 ^ d = infl u i * 2 ^ localDeg (toReal u) i ∧
      (rel (deriv i' (toReal F))).card ≤
        (rel (deriv i (toReal u))).card + (d - localDeg (toReal u) i) + 1 := by
  obtain ⟨m, hm⟩ : ∃ m, d = localDeg (toReal u) i + m + 1 :=
    ⟨d - localDeg (toReal u) i - 1, by omega⟩
  obtain ⟨κ, hκ, hκ', h, i₁, hdeg, hall, hspot, hinfl, hrel, S, -, hS, hSc⟩ :=
    lemma3_iter m u hm hu hmin hi rfl
  have hdm : d - localDeg (toReal u) i = m + 1 := by omega
  have hcard : spot d (toReal u) + 2 ^ (d - localDeg (toReal u) i) ≤
      (relSet (parityFun d h)).card := by
    have h1 := card_relSet_lt_parityFun (d := d) hS (by omega)
    have h2 := spot_eq_card_relSet h hall
    rw [hdm]
    omega
  have hinf : infl (parityFun d h) (Sum.inl i₁) * 2 ^ d =
      infl u i * 2 ^ localDeg (toReal u) i := by
    rw [infl_parityFun_inl, ← hinfl, hm]
    ring
  have hrelF : (rel (deriv (Sum.inl i₁) (toReal (parityFun d h)))).card ≤
      (rel (deriv i (toReal u))).card + (d - localDeg (toReal u) i) + 1 := by
    have h1 := card_le_card (rel_deriv_parityFun_subset d h i₁)
    have h2 := card_insert_le (Sum.inr () : κ ⊕ Unit)
      ((rel (deriv i₁ (toReal h))).map Function.Embedding.inl)
    rw [card_map] at h2
    rw [hdm]
    omega
  exact ⟨κ ⊕ Unit, inferInstance, inferInstance, parityFun d h, Sum.inl i₁,
    degLE_parityFun hdeg, hcard, hinf, hrelF⟩

/-- Lemma 3: if `i ∈ R(u)` and `deg_i(u) ≤ d - t` with `t ≥ 1`, then `2^d w(u) ≤ R_d - 2^t`. -/
theorem lemma3_bound {ι : Type} [Fintype ι] [DecidableEq ι] (u : (ι → ℤˣ) → ℤˣ) {d : ℕ}
    (hu : DegLE (toReal u) d) {i : ι} (hi : i ∈ relSet u) {t : ℕ} (ht : 1 ≤ t)
    (hdeg : localDeg (toReal u) i + t ≤ d) :
    spot d (toReal u) + 2 ^ t ≤ R d := by
  obtain ⟨j, hj, hjmin⟩ := exists_min_image (relSet u) (fun j => localDeg (toReal u) j) ⟨i, hi⟩
  have hji := hjmin i hi
  obtain ⟨κ, hκ, hκ', F, -, hF, hcard, -, -⟩ := lemma3_construction u hu hj hjmin (by omega)
  have h1 := card_relSet_le_R F hF
  have h2 : 2 ^ t ≤ 2 ^ (d - localDeg (toReal u) j) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- Lemma 3, the equality case of (4). -/
theorem lemma3_eq {ι : Type} [Fintype ι] [DecidableEq ι] (u : (ι → ℤˣ) → ℤˣ) {d : ℕ}
    (hu : DegLE (toReal u) d) {i : ι} (hi : i ∈ relSet u) {t : ℕ} (ht : 1 ≤ t)
    (hdeg : localDeg (toReal u) i + t ≤ d) (heq : spot d (toReal u) + 2 ^ t = R d) :
    localDeg (toReal u) i + t = d ∧
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (F : (κ → ℤˣ) → ℤˣ) (i' : κ),
      IsMax d F ∧ i' ∈ relSet F ∧ infl F i' * 2 ^ t = infl u i ∧
      (rel (deriv i' (toReal F))).card ≤ (rel (deriv i (toReal u))).card + t + 1 := by
  obtain ⟨j, hj, hjmin⟩ := exists_min_image (relSet u) (fun j => localDeg (toReal u) j) ⟨i, hi⟩
  have hji := hjmin i hi
  have hjt : d - localDeg (toReal u) j ≤ t := by
    obtain ⟨κ, hκ, hκ', F, -, hF, hcard, -, -⟩ := lemma3_construction u hu hj hjmin (by omega)
    have h1 := card_relSet_le_R F hF
    have h2 : 2 ^ (d - localDeg (toReal u) j) ≤ 2 ^ t := by omega
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h2
  have hieq : localDeg (toReal u) i + t = d := by omega
  have himin : ∀ k ∈ relSet u, localDeg (toReal u) i ≤ localDeg (toReal u) k := fun k hk => by
    have := hjmin k hk
    omega
  obtain ⟨κ, hκ, hκ', F, i', hF, hcard, hinfl, hrel⟩ :=
    lemma3_construction u hu hi himin (by omega)
  have hdt : d - localDeg (toReal u) i = t := by omega
  rw [hdt] at hcard hrel
  have hR := card_relSet_le_R F hF
  have hinf : infl F i' * 2 ^ t = infl u i := by
    have hpow : (2 : ℝ) ^ d = 2 ^ t * 2 ^ localDeg (toReal u) i := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow, ← mul_assoc] at hinfl
    exact mul_right_cancel₀ (by positivity) hinfl
  have hpos : 0 < infl F i' * 2 ^ t := by
    rw [hinf]
    exact (infl_pos_iff u i).mpr hi
  refine ⟨hieq, κ, hκ, hκ', F, i', ⟨hF, by omega⟩, ?_, hinf, hrel⟩
  exact (infl_pos_iff F i').mp (pos_of_mul_pos_left hpos (by positivity))

end MaximalRelevantVariables
