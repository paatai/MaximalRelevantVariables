module

public import MaximalRelevantVariables.Potential

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# The potential bound `D(f) ≤ R_d / 2^d`

Part II, page 6 (the Chiarelli–Hatami–Saks identity): in a potential maximizer of degree at most
`d`, duplicate the variables of local degree below `d`, sharing the others, and switch between
the two copies with a fresh selector. Each duplicated variable gains at most one degree on both
copies, shared top variables keep their weight and the selector adds weight; this contradicts
maximality. So a potential maximizer has every local degree equal to `d`, and its potential is
`r / 2^d ≤ R_d / 2^d`.
-/

open Finset

namespace MaximalRelevantVariables

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Fourier coefficients of explicit expansions -/

lemma fourier_eq_sum_of_eq {α : Type*} (s : Finset α) (c : α → ℝ) (m : α → Finset ι)
    {φ : (ι → ℤˣ) → ℝ} (hφ : ∀ x, φ x = ∑ t ∈ s, c t * chi (m t) x) (T : Finset ι) :
    fourier φ T = ∑ t ∈ s.filter (fun t => m t = T), c t := by
  have : φ = fun x => ∑ t ∈ s, c t * chi (m t) x := funext hφ
  rw [this, fourier_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [fourier_const_mul, fourier_chi]
  split_ifs <;> ring

lemma exists_term_of_fourier_ne_zero {α : Type*} (s : Finset α) (c : α → ℝ) (m : α → Finset ι)
    {φ : (ι → ℤˣ) → ℝ} (hφ : ∀ x, φ x = ∑ t ∈ s, c t * chi (m t) x) {T : Finset ι}
    (hT : fourier φ T ≠ 0) : ∃ t ∈ s, m t = T ∧ c t ≠ 0 := by
  rw [fourier_eq_sum_of_eq s c m hφ] at hT
  obtain ⟨t, ht, hct⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
  rw [Finset.mem_filter] at ht
  exact ⟨t, ht.1, ht.2, hct⟩

/-! ### The scaled potential -/

open Classical in
/-- `2^d` times the potential: `∑_y 2^{d - d_y}` over the occurring coordinates. -/
noncomputable def spot (d : ℕ) (φ : (ι → ℤˣ) → ℝ) : ℕ :=
  ∑ y, if Occurs φ y then 2 ^ (d - localDeg φ y) else 0

/-- The potential `D(φ) = ∑_y 2^{-d_y}`. -/
noncomputable def potential (φ : (ι → ℤˣ) → ℝ) : ℝ := ∑ y, weight φ y

lemma spot_eq_mul_potential {φ : (ι → ℤˣ) → ℝ} {d : ℕ} (hφ : DegLE φ d) :
    (spot d φ : ℝ) = 2 ^ d * potential φ := by
  classical
  unfold spot potential
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold weight
  split_ifs with hy
  · have hle := localDeg_le_of_degLE hφ y
    rw [show (2 : ℝ) ^ d = 2 ^ (d - localDeg φ y) * 2 ^ localDeg φ y by
      rw [← pow_add]; congr 1; omega]
    rw [mul_assoc, ← mul_pow]
    norm_num
  · ring

lemma spot_le (φ : (ι → ℤˣ) → ℝ) (d : ℕ) (f : (ι → ℤˣ) → ℤˣ) (hφ : φ = toReal f) :
    spot d φ ≤ 2 ^ d * (relSet f).card := by
  classical
  unfold spot
  calc ∑ y, (if Occurs φ y then 2 ^ (d - localDeg φ y) else 0)
      ≤ ∑ y, (if y ∈ relSet f then 2 ^ d else 0) := by
        refine Finset.sum_le_sum fun y _ => ?_
        by_cases hy : Occurs φ y
        · have : y ∈ relSet f := by rw [← occurs_toReal_iff, ← hφ]; exact hy
          rw [ite_eq_left hy, ite_eq_left this]
          exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
        · rw [ite_eq_right hy]
          exact Nat.zero_le _
    _ = 2 ^ d * (relSet f).card := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
        congr 2
        ext y
        simp

/-! ### Renaming preserves the potential -/

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma fourier_comap (e : ι ≃ κ) (f : (ι → ℤˣ) → ℤˣ) (T : Finset κ) :
    fourier (toReal (comap e f)) T = fourier (toReal f) (T.map e.symm.toEmbedding) := by
  have hexp : ∀ w : κ → ℤˣ, toReal (comap e f) w =
      ∑ S : Finset ι, fourier (toReal f) S * chi (S.map e.toEmbedding) w := by
    intro w
    rw [show toReal (comap e f) w = toReal f (fun i => w (e.toEmbedding i)) from rfl,
      fourier_expansion (toReal f)]
    simp_rw [chi_comp_embedding]
  have hfilt : (univ.filter fun S : Finset ι => S.map e.toEmbedding = T) =
      {T.map e.symm.toEmbedding} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro rfl
      rw [Finset.map_map]
      ext i
      simp
    · rintro rfl
      rw [Finset.map_map]
      ext k
      simp
  rw [fourier_eq_sum_of_eq univ _ _ hexp T, hfilt, Finset.sum_singleton]

lemma occurs_comap (e : ι ≃ κ) (f : (ι → ℤˣ) → ℤˣ) (i : ι) :
    Occurs (toReal (comap e f)) (e i) ↔ Occurs (toReal f) i := by
  rw [occurs_toReal_iff, occurs_toReal_iff, mem_relSet, mem_relSet, isRel_comap]

lemma localDeg_comap (e : ι ≃ κ) (f : (ι → ℤˣ) → ℤˣ) (i : ι) :
    localDeg (toReal (comap e f)) (e i) = localDeg (toReal f) i := by
  apply le_antisymm
  · refine localDeg_le fun T hT h => ?_
    rw [fourier_comap] at h
    have hiT : i ∈ T.map e.symm.toEmbedding := Finset.mem_map.mpr ⟨e i, hT, by simp⟩
    have := le_localDeg hiT h
    rwa [Finset.card_map] at this
  · refine localDeg_le fun S hS h => ?_
    have h' : fourier (toReal (comap e f)) (S.map e.toEmbedding) ≠ 0 := by
      rw [fourier_comap, Finset.map_map]
      convert h using 2
      ext i
      simp
    have hiS : e i ∈ S.map e.toEmbedding := Finset.mem_map_of_mem _ hS
    have := le_localDeg hiS h'
    rwa [Finset.card_map] at this

lemma spot_comap (e : ι ≃ κ) (f : (ι → ℤˣ) → ℤˣ) (d : ℕ) :
    spot d (toReal (comap e f)) = spot d (toReal f) := by
  classical
  unfold spot
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [occurs_comap, localDeg_comap]

/-! ### The selector duplication -/

section Duplicate

variable (L : Finset ι)

/-- Coordinates of the duplication: the originals, copies of `L`, and a selector. -/
abbrev DupIdx := ι ⊕ ({y // y ∈ L} ⊕ Unit)

/-- The selector coordinate. -/
def zDup : DupIdx L := Sum.inr (Sum.inr ())

/-- The original coordinates. -/
def eOrig : ι ↪ DupIdx L := Function.Embedding.inl

/-- The second copy of a coordinate: coordinates of `L` go to their copies. -/
def copyMap (i : ι) : DupIdx L := if h : i ∈ L then Sum.inr (Sum.inl ⟨i, h⟩) else Sum.inl i

lemma copyMap_injective : Function.Injective (copyMap L) := by
  intro i j hij
  unfold copyMap at hij
  by_cases hi : i ∈ L <;> by_cases hj : j ∈ L
  · rw [dite_eq_left hi, dite_eq_left hj] at hij
    simpa using hij
  · rw [dite_eq_left hi, dite_eq_right hj] at hij
    simp at hij
  · rw [dite_eq_right hi, dite_eq_left hj] at hij
    simp at hij
  · rw [dite_eq_right hi, dite_eq_right hj] at hij
    simpa using hij

/-- The second copy: coordinates of `L` are replaced by their copies. -/
def eCopy : ι ↪ DupIdx L := ⟨copyMap L, copyMap_injective L⟩

/-- The duplicated function `(1 + z) g(x) / 2 + (1 - z) g(x') / 2`. -/
def dup (g : (ι → ℤˣ) → ℤˣ) (w : DupIdx L → ℤˣ) : ℤˣ :=
  if w (zDup L) = 1 then g (fun i => w (eOrig L i)) else g (fun i => w (eCopy L i))

end Duplicate

lemma eOrig_ne_zDup (L : Finset ι) (x : ι) : eOrig L x ≠ zDup L := by
  simp [eOrig, zDup]

lemma eCopy_ne_zDup (L : Finset ι) (x : ι) : eCopy L x ≠ zDup L := by
  simp only [eCopy, Function.Embedding.coeFn_mk, copyMap, zDup]
  split_ifs <;> simp

lemma zDup_notMem_map_eOrig (L : Finset ι) (S : Finset ι) : zDup L ∉ S.map (eOrig L) := by
  simp [zDup, eOrig]

lemma zDup_notMem_map_eCopy (L : Finset ι) (S : Finset ι) : zDup L ∉ S.map (eCopy L) := by
  simp only [Finset.mem_map, not_exists, not_and]
  intro i _ h
  simp only [eCopy, Function.Embedding.coeFn_mk, copyMap, zDup] at h
  split_ifs at h
  simp at h

/-- Coefficients of the cancellation-free expansion of the duplication. -/
noncomputable def dupCoef (L : Finset ι) (G : (ι → ℤˣ) → ℝ) (t : Finset ι × Fin 4) : ℝ :=
  if Disjoint t.1 L then (if t.2 = 0 then fourier G t.1 else 0)
  else (if t.2 = 3 then -1 else 1) * (fourier G t.1 / 2)

/-- Masks of the cancellation-free expansion of the duplication. -/
def dupMask (L : Finset ι) (t : Finset ι × Fin 4) : Finset (DupIdx L) :=
  match t.2 with
  | 0 => t.1.map (eOrig L)
  | 1 => insert (zDup L) (t.1.map (eOrig L))
  | 2 => t.1.map (eCopy L)
  | 3 => insert (zDup L) (t.1.map (eCopy L))

@[simp] lemma dupMask_zero (L S : Finset ι) : dupMask L (S, 0) = S.map (eOrig L) := rfl
@[simp] lemma dupMask_one (L S : Finset ι) :
    dupMask L (S, 1) = insert (zDup L) (S.map (eOrig L)) := rfl
@[simp] lemma dupMask_two (L S : Finset ι) : dupMask L (S, 2) = S.map (eCopy L) := rfl
@[simp] lemma dupMask_three (L S : Finset ι) :
    dupMask L (S, 3) = insert (zDup L) (S.map (eCopy L)) := rfl

lemma dupMask_cases (L : Finset ι) (t : Finset ι × Fin 4) :
    dupMask L t = t.1.map (eOrig L) ∨ dupMask L t = insert (zDup L) (t.1.map (eOrig L)) ∨
      dupMask L t = t.1.map (eCopy L) ∨ dupMask L t = insert (zDup L) (t.1.map (eCopy L)) := by
  obtain ⟨S, j⟩ := t
  fin_cases j <;> simp

/-- The expansion of the duplication, without cancelling terms. -/
lemma toReal_dup_eq (L : Finset ι) (g : (ι → ℤˣ) → ℤˣ) (w : DupIdx L → ℤˣ) :
    toReal (dup L g) w = ∑ t ∈ (univ : Finset (Finset ι × Fin 4)),
      dupCoef L (toReal g) t * chi (dupMask L t) w := by
  have hsel : toReal (dup L g) w =
      (1 + chi {zDup L} w) / 2 * toReal g (fun i => w (eOrig L i)) +
      (1 - chi {zDup L} w) / 2 * toReal g (fun i => w (eCopy L i)) := by
    simp only [toReal, dup, chi_singleton]
    split_ifs with h
    · rw [h, sgn_one]
      ring
    · have : w (zDup L) = -1 := (Int.units_eq_one_or _).resolve_left h
      rw [this, sgn_neg, sgn_one]
      ring
  rw [hsel, fourier_expansion (toReal g) (fun i => w (eOrig L i)),
    fourier_expansion (toReal g) (fun i => w (eCopy L i))]
  simp_rw [chi_comp_embedding]
  rw [Fintype.sum_prod_type]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Fin.sum_univ_four]
  have hz1 : chi {zDup L} w * chi (S.map (eOrig L)) w =
      chi (insert (zDup L) (S.map (eOrig L))) w := by
    rw [chi_mul]
    congr 1
    ext v
    by_cases hv : v = zDup L
    · subst hv
      simp [Finset.mem_symmDiff, eOrig_ne_zDup]
    · simp [Finset.mem_symmDiff, hv]
  have hz2 : chi {zDup L} w * chi (S.map (eCopy L)) w =
      chi (insert (zDup L) (S.map (eCopy L))) w := by
    rw [chi_mul]
    congr 1
    ext v
    by_cases hv : v = zDup L
    · subst hv
      simp [Finset.mem_symmDiff, eCopy_ne_zDup]
    · simp [Finset.mem_symmDiff, hv]
  simp only [dupCoef, dupMask_zero, dupMask_one, dupMask_two, dupMask_three]
  by_cases hS : Disjoint S L
  · have hmap : S.map (eCopy L) = S.map (eOrig L) := by
      ext v
      simp only [Finset.mem_map]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have : i ∉ L := Finset.disjoint_left.mp hS hi
        refine ⟨i, hi, ?_⟩
        simp [eOrig, eCopy, copyMap, this]
      · rintro ⟨i, hi, rfl⟩
        have : i ∉ L := Finset.disjoint_left.mp hS hi
        refine ⟨i, hi, ?_⟩
        simp [eOrig, eCopy, copyMap, this]
    simp only [hS, ite_true, Fin.isValue]
    rw [← hz1, ← hz2, hmap]
    simp
    ring
  · simp only [hS, ite_false, Fin.isValue]
    rw [← hz1, ← hz2]
    simp
    ring

lemma image_eCopy_inl {L : Finset ι} {S : Finset ι} {i : ι} (hi : i ∈ L) :
    (Sum.inl i : DupIdx L) ∉ S.map (eCopy L) := by
  rw [Finset.mem_map]
  rintro ⟨j, _, h⟩
  simp only [eCopy, Function.Embedding.coeFn_mk, copyMap] at h
  by_cases hj : j ∈ L
  · rw [dite_eq_left hj] at h
    simp at h
  · rw [dite_eq_right hj] at h
    simp only [Sum.inl.injEq] at h
    exact hj (h ▸ hi)

lemma mem_map_eOrig {L S : Finset ι} {i : ι} :
    (Sum.inl i : DupIdx L) ∈ S.map (eOrig L) ↔ i ∈ S := by
  simp [eOrig]

lemma mem_map_eCopy_copy {L S : Finset ι} {i : ι} (hi : i ∈ L) :
    (Sum.inr (Sum.inl ⟨i, hi⟩) : DupIdx L) ∈ S.map (eCopy L) ↔ i ∈ S := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨j, hj, h⟩
    simp only [eCopy, Function.Embedding.coeFn_mk, copyMap] at h
    by_cases hjL : j ∈ L
    · rw [dite_eq_left hjL] at h
      simp only [Sum.inr.injEq, Sum.inl.injEq, Subtype.mk.injEq] at h
      exact h ▸ hj
    · rw [dite_eq_right hjL] at h
      simp at h
  · intro h
    refine ⟨i, h, ?_⟩
    simp only [eCopy, Function.Embedding.coeFn_mk, copyMap]
    rw [dite_eq_left hi]

lemma copy_notMem_map_eOrig {L S : Finset ι} {i : ι} (hi : i ∈ L) :
    (Sum.inr (Sum.inl ⟨i, hi⟩) : DupIdx L) ∉ S.map (eOrig L) := by
  simp [eOrig]

lemma insert_zDup_cancel {L : Finset ι} {A B : Finset (DupIdx L)} (hA : zDup L ∉ A)
    (hB : zDup L ∉ B) (h : insert (zDup L) A = insert (zDup L) B) : A = B := by
  rw [← Finset.erase_insert hA, h, Finset.erase_insert hB]

lemma map_eOrig_ne_map_eCopy {L S S' : Finset ι} (hS' : ¬ Disjoint S' L) :
    S.map (eOrig L) ≠ S'.map (eCopy L) := by
  intro h
  rw [Finset.not_disjoint_iff] at hS'
  obtain ⟨x, hxS', hxL⟩ := hS'
  have hx : (Sum.inr (Sum.inl ⟨x, hxL⟩) : DupIdx L) ∈ S'.map (eCopy L) :=
    (mem_map_eCopy_copy hxL).mpr hxS'
  rw [← h] at hx
  exact copy_notMem_map_eOrig hxL hx

lemma dupCoef_eq_zero_of_fourier {L : Finset ι} {G : (ι → ℤˣ) → ℝ} {t : Finset ι × Fin 4}
    (h : fourier G t.1 = 0) : dupCoef L G t = 0 := by
  simp only [dupCoef, h]
  split_ifs <;> ring

/-- The coefficient of the original copy of a mask avoiding `L`. -/
lemma fourier_dup_orig (L : Finset ι) (g : (ι → ℤˣ) → ℤˣ) {S : Finset ι} (hS : Disjoint S L) :
    fourier (toReal (dup L g)) (S.map (eOrig L)) = fourier (toReal g) S := by
  rw [fourier_eq_sum_of_eq univ _ _ (toReal_dup_eq L g), Finset.sum_eq_single (S, 0)]
  · simp [dupCoef, hS]
  · rintro ⟨S', j⟩ hS' hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS'
    fin_cases j
    · simp only [Fin.zero_eta, dupMask_zero] at hS'
      exact absurd (by rw [Finset.map_injective (eOrig L) hS']; rfl) hne
    · exfalso
      simp only [Fin.mk_one, dupMask_one] at hS'
      exact zDup_notMem_map_eOrig L S (hS' ▸ Finset.mem_insert_self _ _)
    · by_cases hd : Disjoint S' L
      · simp [dupCoef, hd]
      · exfalso
        simp only [Fin.reduceFinMk, dupMask_two] at hS'
        exact map_eOrig_ne_map_eCopy hd hS'.symm
    · exfalso
      simp only [Fin.reduceFinMk, dupMask_three] at hS'
      exact zDup_notMem_map_eOrig L S (hS' ▸ Finset.mem_insert_self _ _)
  · simp

/-- The coefficients of the two selected copies of a mask meeting `L`. -/
lemma fourier_dup_sel (L : Finset ι) (g : (ι → ℤˣ) → ℤˣ) {S : Finset ι} (hS : ¬ Disjoint S L) :
    fourier (toReal (dup L g)) (insert (zDup L) (S.map (eOrig L))) = fourier (toReal g) S / 2 ∧
    fourier (toReal (dup L g)) (insert (zDup L) (S.map (eCopy L))) =
      -(fourier (toReal g) S / 2) := by
  constructor
  · rw [fourier_eq_sum_of_eq univ _ _ (toReal_dup_eq L g), Finset.sum_eq_single (S, 1)]
    · simp [dupCoef, hS]
    · rintro ⟨S', j⟩ hS' hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS'
      fin_cases j
      · exfalso
        simp only [Fin.zero_eta, dupMask_zero] at hS'
        exact zDup_notMem_map_eOrig L S' (hS' ▸ Finset.mem_insert_self _ _)
      · simp only [Fin.mk_one, dupMask_one] at hS'
        have h := insert_zDup_cancel (zDup_notMem_map_eOrig L S') (zDup_notMem_map_eOrig L S) hS'
        exact absurd (by rw [Finset.map_injective (eOrig L) h]; rfl) hne
      · exfalso
        simp only [Fin.reduceFinMk, dupMask_two] at hS'
        exact zDup_notMem_map_eCopy L S' (hS' ▸ Finset.mem_insert_self _ _)
      · by_cases hd : Disjoint S' L
        · simp [dupCoef, hd]
        · exfalso
          simp only [Fin.reduceFinMk, dupMask_three] at hS'
          have h := insert_zDup_cancel (zDup_notMem_map_eCopy L S') (zDup_notMem_map_eOrig L S) hS'
          exact map_eOrig_ne_map_eCopy hd h.symm
    · simp
  · rw [fourier_eq_sum_of_eq univ _ _ (toReal_dup_eq L g), Finset.sum_eq_single (S, 3)]
    · simp [dupCoef, hS]
    · rintro ⟨S', j⟩ hS' hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS'
      fin_cases j
      · exfalso
        simp only [Fin.zero_eta, dupMask_zero] at hS'
        exact zDup_notMem_map_eOrig L S' (hS' ▸ Finset.mem_insert_self _ _)
      · exfalso
        simp only [Fin.mk_one, dupMask_one] at hS'
        have h := insert_zDup_cancel (zDup_notMem_map_eOrig L S') (zDup_notMem_map_eCopy L S) hS'
        exact map_eOrig_ne_map_eCopy hS h
      · exfalso
        simp only [Fin.reduceFinMk, dupMask_two] at hS'
        exact zDup_notMem_map_eCopy L S' (hS' ▸ Finset.mem_insert_self _ _)
      · simp only [Fin.reduceFinMk, dupMask_three] at hS'
        have h := insert_zDup_cancel (zDup_notMem_map_eCopy L S') (zDup_notMem_map_eCopy L S) hS'
        exact absurd (by rw [Finset.map_injective (eCopy L) h]; rfl) hne
    · simp

/-- The duplication of the low-degree variables of `g` raises the scaled potential. -/
theorem spot_dup_gt (g : (ι → ℤˣ) → ℤˣ) {d : ℕ} (hg : DegLE (toReal g) d)
    (L : Finset ι) (hmemL : ∀ y, y ∈ L ↔ Occurs (toReal g) y ∧ localDeg (toReal g) y < d)
    (hne : L.Nonempty) :
    DegLE (toReal (dup L g)) d ∧ spot d (toReal g) < spot d (toReal (dup L g)) := by
  classical
  set G := toReal g with hG
  have hexp := toReal_dup_eq L g
  have hsmall : ∀ S : Finset ι, ¬ Disjoint S L → fourier G S ≠ 0 → S.card + 1 ≤ d := by
    intro S hS hSne
    rw [Finset.not_disjoint_iff] at hS
    obtain ⟨y, hyS, hyL⟩ := hS
    have h1 := le_localDeg hyS hSne
    have h2 := ((hmemL y).mp hyL).2
    omega
  have hcne : ∀ t, dupCoef L G t ≠ 0 → fourier G t.1 ≠ 0 := fun t ht h =>
    ht (dupCoef_eq_zero_of_fourier h)
  have hmask : ∀ T, fourier (toReal (dup L g)) T ≠ 0 →
      ∃ t : Finset ι × Fin 4, dupMask L t = T ∧ dupCoef L G t ≠ 0 := by
    intro T hT
    obtain ⟨t, _, h1, h2⟩ := exists_term_of_fourier_ne_zero univ _ _ hexp hT
    exact ⟨t, h1, h2⟩
  have hdisj_of : ∀ S (j : Fin 4), j ≠ 0 → dupCoef L G (S, j) ≠ 0 → ¬ Disjoint S L := by
    intro S j hj ht hd
    simp [dupCoef, hd, hj] at ht
  have hcard : ∀ t : Finset ι × Fin 4, dupCoef L G t ≠ 0 → (dupMask L t).card ≤ d := by
    rintro ⟨S, j⟩ ht
    have hS := hcne _ ht
    have hSd : S.card ≤ d := by
      by_contra h
      exact hS (hg S (not_le.mp h))
    fin_cases j
    · simpa using hSd
    · have := hsmall S (hdisj_of S 1 (by decide) ht) hS
      simp only [Fin.mk_one, dupMask_one]
      rw [Finset.card_insert_of_notMem (zDup_notMem_map_eOrig L S), Finset.card_map]
      omega
    · simpa using hSd
    · have := hsmall S (hdisj_of S 3 (by decide) ht) hS
      simp only [Fin.reduceFinMk, dupMask_three]
      rw [Finset.card_insert_of_notMem (zDup_notMem_map_eCopy L S), Finset.card_map]
      omega
  have hdeg : DegLE (toReal (dup L g)) d := by
    intro T hT
    by_contra hne
    obtain ⟨t, rfl, ht⟩ := hmask T hne
    exact absurd (hcard t ht) (not_le.mpr hT)
  refine ⟨hdeg, ?_⟩
  set G' := toReal (dup L g)
  have hloc : ∀ y (hy : y ∈ L),
      localDeg G' (Sum.inl y) ≤ localDeg G y + 1 ∧
      localDeg G' (Sum.inr (Sum.inl ⟨y, hy⟩)) ≤ localDeg G y + 1 := by
    intro y hy
    constructor
    · refine localDeg_le fun T hyT hT => ?_
      obtain ⟨⟨S, j⟩, rfl, ht⟩ := hmask T hT
      have hS := hcne _ ht
      fin_cases j
      · simp only [Fin.zero_eta, dupMask_zero] at hyT ⊢
        rw [mem_map_eOrig] at hyT
        have := le_localDeg hyT hS
        rw [Finset.card_map]
        omega
      · simp only [Fin.mk_one, dupMask_one, Finset.mem_insert] at hyT ⊢
        rcases hyT with h | h
        · simp [zDup] at h
        rw [mem_map_eOrig] at h
        have := le_localDeg h hS
        rw [Finset.card_insert_of_notMem (zDup_notMem_map_eOrig L S), Finset.card_map]
        omega
      · simp only [Fin.reduceFinMk, dupMask_two] at hyT
        exact absurd hyT (image_eCopy_inl hy)
      · simp only [Fin.reduceFinMk, dupMask_three, Finset.mem_insert] at hyT
        rcases hyT with h | h
        · simp [zDup] at h
        · exact absurd h (image_eCopy_inl hy)
    · refine localDeg_le fun T hyT hT => ?_
      obtain ⟨⟨S, j⟩, rfl, ht⟩ := hmask T hT
      have hS := hcne _ ht
      fin_cases j
      · simp only [Fin.zero_eta, dupMask_zero] at hyT
        exact absurd hyT (copy_notMem_map_eOrig hy)
      · simp only [Fin.mk_one, dupMask_one, Finset.mem_insert] at hyT
        rcases hyT with h | h
        · simp [zDup] at h
        · exact absurd h (copy_notMem_map_eOrig hy)
      · simp only [Fin.reduceFinMk, dupMask_two] at hyT ⊢
        rw [mem_map_eCopy_copy hy] at hyT
        have := le_localDeg hyT hS
        rw [Finset.card_map]
        omega
      · simp only [Fin.reduceFinMk, dupMask_three, Finset.mem_insert] at hyT ⊢
        rcases hyT with h | h
        · simp [zDup] at h
        rw [mem_map_eCopy_copy hy] at h
        have := le_localDeg h hS
        rw [Finset.card_insert_of_notMem (zDup_notMem_map_eCopy L S), Finset.card_map]
        omega
  have hocc_top : ∀ y, Occurs G y → y ∉ L → Occurs G' (Sum.inl y) := by
    intro y hy hyL
    obtain ⟨S, hyS, hS, hSc⟩ := exists_localDeg_eq hy
    have hyd : localDeg G y = d := by
      have := localDeg_le_of_degLE hg y
      by_contra hne
      exact hyL ((hmemL y).mpr ⟨hy, by omega⟩)
    have hSL : Disjoint S L := by
      rw [Finset.disjoint_left]
      intro x hxS hxL
      have h1 := le_localDeg hxS hS
      have h2 := ((hmemL x).mp hxL).2
      omega
    refine ⟨S.map (eOrig L), mem_map_eOrig.mpr hyS, ?_⟩
    rw [fourier_dup_orig L g hSL]
    exact hS
  have hocc_low : ∀ y (hy : y ∈ L),
      Occurs G' (Sum.inl y) ∧ Occurs G' (Sum.inr (Sum.inl ⟨y, hy⟩)) ∧ Occurs G' (zDup L) := by
    intro y hy
    obtain ⟨S, hyS, hS⟩ := ((hmemL y).mp hy).1
    have hSL : ¬ Disjoint S L := Finset.not_disjoint_iff.mpr ⟨y, hyS, hy⟩
    obtain ⟨hc1, hc3⟩ := fourier_dup_sel L g hSL
    have hne1 : fourier G' (insert (zDup L) (S.map (eOrig L))) ≠ 0 := by
      rw [hc1]; exact div_ne_zero hS two_ne_zero
    have hne3 : fourier G' (insert (zDup L) (S.map (eCopy L))) ≠ 0 := by
      rw [hc3]; exact neg_ne_zero.mpr (div_ne_zero hS two_ne_zero)
    refine ⟨⟨_, Finset.mem_insert_of_mem (mem_map_eOrig.mpr hyS), hne1⟩,
      ⟨_, Finset.mem_insert_of_mem ((mem_map_eCopy_copy hy).mpr hyS), hne3⟩,
      ⟨_, Finset.mem_insert_self _ _, hne1⟩⟩
  let cOld : ι → ℕ := fun y => if Occurs G y then 2 ^ (d - localDeg G y) else 0
  let cNew : DupIdx L → ℕ := fun v => if Occurs G' v then 2 ^ (d - localDeg G' v) else 0
  have hsplit : spot d G' = ∑ y, cNew (Sum.inl y) +
      (∑ y : {y // y ∈ L}, cNew (Sum.inr (Sum.inl y)) + cNew (zDup L)) := by
    unfold spot
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [cNew, zDup]
  have hz : 1 ≤ cNew (zDup L) := by
    obtain ⟨y, hy⟩ := hne
    simp only [cNew, ite_eq_left (hocc_low y hy).2.2]
    exact Nat.one_le_two_pow
  let cc : ι → ℕ := fun y => if h : y ∈ L then cNew (Sum.inr (Sum.inl ⟨y, h⟩)) else 0
  have hcopies : ∑ y : {y // y ∈ L}, cNew (Sum.inr (Sum.inl y)) = ∑ y ∈ L, cc y := by
    rw [← Finset.sum_coe_sort L]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [cc, y.2]
  have hper : ∀ y, cOld y ≤ cNew (Sum.inl y) + cc y := by
    intro y
    by_cases hyo : Occurs G y
    · by_cases hyL : y ∈ L
      · obtain ⟨h1, h2, _⟩ := hocc_low y hyL
        obtain ⟨b1, b2⟩ := hloc y hyL
        have hlt := ((hmemL y).mp hyL).2
        simp only [cOld, cNew, cc, ite_eq_left hyo, ite_eq_left h1, dite_eq_left hyL,
          ite_eq_left h2]
        have e1 : 2 ^ (d - localDeg G y) =
            2 ^ (d - localDeg G y - 1) + 2 ^ (d - localDeg G y - 1) := by
          rw [← two_mul, ← pow_succ']
          congr 1
          omega
        have p1 : 2 ^ (d - localDeg G y - 1) ≤ 2 ^ (d - localDeg G' (Sum.inl y)) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have p2 : 2 ^ (d - localDeg G y - 1) ≤
            2 ^ (d - localDeg G' (Sum.inr (Sum.inl ⟨y, hyL⟩))) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · have h1 := hocc_top y hyo hyL
        have hd : localDeg G y = d := by
          have := localDeg_le_of_degLE hg y
          by_contra hne
          exact hyL ((hmemL y).mpr ⟨hyo, by omega⟩)
        simp only [cOld, cNew, cc, ite_eq_left hyo, ite_eq_left h1, dite_eq_right hyL, hd,
          Nat.sub_self, pow_zero, add_zero]
        exact Nat.one_le_two_pow
    · simp [cOld, hyo]
  have hold : spot d G = ∑ y, cOld y := rfl
  have hcc : ∑ y ∈ L, cc y = ∑ y, cc y := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro y _ hy
    simp [cc, hy]
  calc spot d G = ∑ y, cOld y := hold
    _ ≤ ∑ y, (cNew (Sum.inl y) + cc y) := Finset.sum_le_sum fun y _ => hper y
    _ = ∑ y, cNew (Sum.inl y) + ∑ y, cc y := Finset.sum_add_distrib
    _ < ∑ y, cNew (Sum.inl y) + (∑ y, cc y + cNew (zDup L)) := by omega
    _ = spot d G' := by rw [hsplit, hcopies, hcc]

/-- **The potential bound, scaled.** A Boolean function of degree at most `d` has
`∑_y 2^{d - d_y} ≤ R_d`. -/
theorem spot_le_R (f : (ι → ℤˣ) → ℤˣ) {d : ℕ} (hf : DegLE (toReal f) d) :
    spot d (toReal f) ≤ R d := by
  classical
  set Sset : Set ℕ := {m | ∃ (n : ℕ) (g : BooleanFunction n), DegLE (toReal g) d ∧
    spot d (toReal g) = m} with hSset
  have hbdd : BddAbove Sset := ⟨2 ^ d * (d * 2 ^ (d - 1)), by
    rintro m ⟨n, g, hg, rfl⟩
    exact (spot_le _ d g rfl).trans (Nat.mul_le_mul_left _ (card_relSet_le g hg))⟩
  have hne : Sset.Nonempty :=
    ⟨_, 0, fun _ => 1, (degLE_const 1 d).congr (fun x => by simp [toReal]), rfl⟩
  obtain ⟨n, g, hg, hgspot⟩ := Nat.sSup_mem hne hbdd
  have hmax : ∀ (n' : ℕ) (g' : BooleanFunction n'), DegLE (toReal g') d →
      spot d (toReal g') ≤ sSup Sset :=
    fun n' g' hg' => le_csSup hbdd ⟨n', g', hg', rfl⟩
  have hall : ∀ y, Occurs (toReal g) y → localDeg (toReal g) y = d := by
    intro y hy
    by_contra hne'
    have hlt : localDeg (toReal g) y < d := lt_of_le_of_ne (localDeg_le_of_degLE hg y) hne'
    set L := univ.filter fun y => Occurs (toReal g) y ∧ localDeg (toReal g) y < d with hL
    have hmemL : ∀ y, y ∈ L ↔ Occurs (toReal g) y ∧ localDeg (toReal g) y < d := fun y => by
      simp [L]
    have hLne : L.Nonempty := ⟨y, by simp [L, hy, hlt]⟩
    obtain ⟨hdeg', hgt⟩ := spot_dup_gt g hg L hmemL hLne
    let e := Fintype.equivFin (DupIdx L)
    have h1 := hmax _ (comap e (dup L g)) (hdeg'.comap e)
    rw [spot_comap] at h1
    omega
  have hspot_g : spot d (toReal g) = (relSet g).card := by
    unfold spot
    rw [← Finset.sum_filter]
    have hsum : ∑ y ∈ univ.filter (fun y => Occurs (toReal g) y),
        2 ^ (d - localDeg (toReal g) y) = ∑ y ∈ univ.filter (fun y => Occurs (toReal g) y), 1 := by
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [hall y (Finset.mem_filter.mp hy).2, Nat.sub_self, pow_zero]
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext y
    simp [occurs_toReal_iff]
  have hgR : spot d (toReal g) ≤ R d := hspot_g ▸ card_relSet_le_R g hg
  let e := Fintype.equivFin ι
  have h := hmax _ (comap e f) (hf.comap e)
  rw [spot_comap] at h
  omega

/-- **The potential bound.** `D(f) ≤ R_d / 2^d` in degree at most `d`. -/
theorem potential_le_R (f : (ι → ℤˣ) → ℤˣ) {d : ℕ} (hf : DegLE (toReal f) d) :
    potential (toReal f) ≤ R d / 2 ^ d := by
  have h1 := spot_eq_mul_potential hf
  have h2 : (spot d (toReal f) : ℝ) ≤ R d := by exact_mod_cast spot_le_R f hf
  rw [le_div_iff₀ (by positivity)]
  linarith

end MaximalRelevantVariables
