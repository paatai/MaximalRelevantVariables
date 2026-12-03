module

public import MaximalRelevantVariables.Maximizer

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# The two-unit gap

Part III, page 14: the scaled potential `2^k D(g)` is an integer, a potential maximizer has every
local degree equal to `k`, and a Boolean function of degree at most `k ≥ 2` with a relevant
variable of smaller local degree has `2^k D(g) ≤ R_k - 2`. Duplicating the low variables with a
fresh selector raises `2^k D` by at least one; at `R_k` the duplicate would be a count maximizer,
but it has nonzero masks `S` and `S ∪ {z}` of both parities.
-/

open Finset

namespace MaximalRelevantVariables

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coefficient of the original copy of a mask meeting `L`. -/
lemma fourier_dup_orig_of_not_disjoint (L : Finset ι) (g : (ι → ℤˣ) → ℤˣ) {S : Finset ι}
    (hS : ¬ Disjoint S L) :
    fourier (toReal (dup L g)) (S.map (eOrig L)) = fourier (toReal g) S / 2 := by
  obtain ⟨x, hxS, hxL⟩ := Finset.not_disjoint_iff.mp hS
  rw [fourier_eq_sum_of_eq univ _ _ (toReal_dup_eq L g), Finset.sum_eq_single (S, 0)]
  · simp [dupCoef, hS]
  · rintro ⟨S', j⟩ hS' hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS'
    exfalso
    fin_cases j
    · simp only [Fin.zero_eta, dupMask_zero] at hS'
      exact hne (by rw [Finset.map_injective (eOrig L) hS']; rfl)
    · simp only [Fin.mk_one, dupMask_one] at hS'
      exact zDup_notMem_map_eOrig L S (hS' ▸ Finset.mem_insert_self _ _)
    · simp only [Fin.reduceFinMk, dupMask_two] at hS'
      exact image_eCopy_inl hxL (hS' ▸ mem_map_eOrig.mpr hxS)
    · simp only [Fin.reduceFinMk, dupMask_three] at hS'
      exact zDup_notMem_map_eOrig L S (hS' ▸ Finset.mem_insert_self _ _)
  · simp

/-- With every local degree equal to `d`, the scaled potential counts the relevant variables. -/
lemma spot_eq_card_relSet (f : (ι → ℤˣ) → ℤˣ) {d : ℕ}
    (hall : ∀ y ∈ relSet f, localDeg (toReal f) y = d) :
    spot d (toReal f) = (relSet f).card := by
  classical
  unfold spot
  rw [← Finset.sum_filter]
  have hfilt : univ.filter (fun y => Occurs (toReal f) y) = relSet f := by
    ext y
    simp [occurs_toReal_iff]
  rw [hfilt, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [hall y hy, Nat.sub_self, pow_zero]

/-- The scaled potential `2^k D(g)` is an integer. -/
theorem potential_mul_pow_int (g : (ι → ℤˣ) → ℤˣ) {k : ℕ} (hg : DegLE (toReal g) k) :
    ∃ m : ℕ, (2 : ℝ) ^ k * potential (toReal g) = m :=
  ⟨spot k (toReal g), (spot_eq_mul_potential hg).symm⟩

/-- A potential maximizer has every local degree equal to the degree. -/
theorem localDeg_eq_of_potential_max (g : (ι → ℤˣ) → ℤˣ) {k : ℕ} (_hk : 1 ≤ k)
    (hg : DegLE (toReal g) k) (hmax : (2 : ℝ) ^ k * potential (toReal g) = R k)
    {y : ι} (hy : y ∈ relSet g) : localDeg (toReal g) y = k := by
  classical
  by_contra hne
  have hlt : localDeg (toReal g) y < k := lt_of_le_of_ne (localDeg_le_of_degLE hg y) hne
  set L := univ.filter fun y => Occurs (toReal g) y ∧ localDeg (toReal g) y < k
  have hmemL : ∀ y, y ∈ L ↔ Occurs (toReal g) y ∧ localDeg (toReal g) y < k := fun y => by
    simp [L]
  have hLne : L.Nonempty := ⟨y, (hmemL y).mpr ⟨(occurs_toReal_iff g y).mpr hy, hlt⟩⟩
  obtain ⟨hdeg', hgt⟩ := spot_dup_gt g hg L hmemL hLne
  have h1 := spot_le_R (dup L g) hdeg'
  have h2 : spot k (toReal g) = R k := by
    have : (spot k (toReal g) : ℝ) = R k := by rw [spot_eq_mul_potential hg, hmax]
    exact_mod_cast this
  omega

/-- **The two-unit gap.** A Boolean function of degree at most `k ≥ 2` with a relevant variable
of local degree below `k` has `2^k D(g) ≤ R_k - 2`. -/
theorem two_unit_gap (g : (ι → ℤˣ) → ℤˣ) {k : ℕ} (hk : 2 ≤ k) (hg : DegLE (toReal g) k)
    {y : ι} (hy : y ∈ relSet g) (hlow : localDeg (toReal g) y < k) :
    (2 : ℝ) ^ k * potential (toReal g) ≤ R k - 2 := by
  classical
  set L := univ.filter fun y => Occurs (toReal g) y ∧ localDeg (toReal g) y < k
  have hmemL : ∀ y, y ∈ L ↔ Occurs (toReal g) y ∧ localDeg (toReal g) y < k := fun y => by
    simp [L]
  have hyL : y ∈ L := (hmemL y).mpr ⟨(occurs_toReal_iff g y).mpr hy, hlow⟩
  obtain ⟨hdeg', hgt⟩ := spot_dup_gt g hg L hmemL ⟨y, hyL⟩
  have h1 := spot_le_R (dup L g) hdeg'
  -- at `R_k` the duplicate is a count maximizer with masks of both parities
  have hne : spot k (toReal (dup L g)) ≠ R k := by
    intro heq
    have hmax' : (2 : ℝ) ^ k * potential (toReal (dup L g)) = R k := by
      rw [← spot_eq_mul_potential hdeg', heq]
    have hcount : (relSet (dup L g)).card = R k := by
      rw [← heq, spot_eq_card_relSet]
      exact fun v hv => localDeg_eq_of_potential_max _ (by omega) hdeg' hmax' hv
    obtain ⟨S, hyS, hS⟩ := (occurs_toReal_iff g y).mpr hy
    have hSL : ¬ Disjoint S L := Finset.not_disjoint_iff.mpr ⟨y, hyS, hyL⟩
    have hS2 : fourier (toReal g) S / 2 ≠ 0 := div_ne_zero hS two_ne_zero
    have p1 := parity_of_maximizer hdeg' hcount
      (by rw [fourier_dup_orig_of_not_disjoint L g hSL]; exact hS2)
    have p2 := parity_of_maximizer hdeg' hcount
      (by rw [(fourier_dup_sel L g hSL).1]; exact hS2)
    rw [Finset.card_map] at p1
    rw [Finset.card_insert_of_notMem (zDup_notMem_map_eOrig L S), Finset.card_map] at p2
    omega
  have h4 : spot k (toReal g) + 2 ≤ R k := by omega
  have h5 : ((spot k (toReal g) + 2 : ℕ) : ℝ) ≤ R k := by exact_mod_cast h4
  push_cast at h5
  rw [← spot_eq_mul_potential hg]
  linarith

end MaximalRelevantVariables
