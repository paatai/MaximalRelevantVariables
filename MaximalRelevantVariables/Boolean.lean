module

public import MaximalRelevantVariables.Basic
public import MaximalRelevantVariables.Derivative

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# Boolean functions and the maximal number of relevant variables

Sign-valued functions on a finite sign cube, their relevant variables, the influence bound
`r(f) ≤ d 2^{d-1}` from page 1 of the paper, and `R d`, the largest number of relevant variables of
a Boolean function of real degree at most `d` on any finite sign cube.
-/

open Finset

namespace MaximalRelevantVariables

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A Boolean function as a real-valued function. -/
def toReal (f : (ι → ℤˣ) → ℤˣ) : (ι → ℤˣ) → ℝ := fun x => sgn (f x)

/-- The variable `i` is relevant to `f`. -/
def IsRel (f : (ι → ℤˣ) → ℤˣ) (i : ι) : Prop := ∃ x, f (Function.update x i (-x i)) ≠ f x

open Classical in
/-- The relevant variables of `f`. -/
noncomputable def relSet (f : (ι → ℤˣ) → ℤˣ) : Finset ι := univ.filter fun i => IsRel f i

lemma mem_relSet {f : (ι → ℤˣ) → ℤˣ} {i : ι} : i ∈ relSet f ↔ IsRel f i := by
  simp [relSet]

lemma toReal_sq (f : (ι → ℤˣ) → ℤˣ) (x : ι → ℤˣ) : toReal f x ^ 2 = 1 := sgn_sq _

lemma sum_sq_fourier_toReal (f : (ι → ℤˣ) → ℤˣ) : ∑ S, fourier (toReal f) S ^ 2 = 1 := by
  have h := sum_sq_eq (toReal f)
  simp only [toReal_sq, Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul,
    mul_one] at h
  push_cast at h
  have hpos := two_pow_card_pos (ι := ι)
  field_simp at h
  linarith

lemma deriv_toReal (f : (ι → ℤˣ) → ℤˣ) (i : ι) (x : ι → ℤˣ) :
    deriv i (toReal f) x =
      (sgn (f (Function.update x i 1)) - sgn (f (Function.update x i (-1)))) / 2 :=
  rfl

lemma deriv_toReal_cases (f : (ι → ℤˣ) → ℤˣ) (i : ι) (x : ι → ℤˣ) :
    deriv i (toReal f) x = 0 ∨ deriv i (toReal f) x = 1 ∨ deriv i (toReal f) x = -1 := by
  rw [deriv_toReal]
  rcases sgn_eq_one_or (f (Function.update x i 1)) with h1 | h1 <;>
    rcases sgn_eq_one_or (f (Function.update x i (-1))) with h2 | h2 <;>
    rw [h1, h2] <;> norm_num

lemma deriv_toReal_ne_zero_iff (f : (ι → ℤˣ) → ℤˣ) (i : ι) (x : ι → ℤˣ) :
    deriv i (toReal f) x ≠ 0 ↔ f (Function.update x i 1) ≠ f (Function.update x i (-1)) := by
  rw [deriv_toReal, Ne, div_eq_zero_iff, sub_eq_zero]
  constructor
  · intro h h'
    exact h (Or.inl (by rw [h']))
  · rintro h (h' | h')
    · exact h (sgn_injective h')
    · norm_num at h'

lemma sq_deriv_toReal (f : (ι → ℤˣ) → ℤˣ) (i : ι) (x : ι → ℤˣ) :
    deriv i (toReal f) x ^ 2 = if deriv i (toReal f) x = 0 then 0 else 1 := by
  rcases deriv_toReal_cases f i x with h | h | h <;> rw [h] <;> norm_num

lemma isRel_iff_exists_deriv (f : (ι → ℤˣ) → ℤˣ) (i : ι) :
    IsRel f i ↔ ∃ x, deriv i (toReal f) x ≠ 0 := by
  simp only [deriv_toReal_ne_zero_iff]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rcases Int.units_eq_one_or (x i) with h | h
    · have hx' : Function.update x i 1 = x := by rw [← h, Function.update_eq_self]
      rw [h] at hx
      rw [hx']
      exact hx.symm
    · have hx' : Function.update x i (-1) = x := by rw [← h, Function.update_eq_self]
      rw [h, neg_neg] at hx
      rw [hx']
      exact hx
  · rintro ⟨x, hx⟩
    refine ⟨Function.update x i 1, ?_⟩
    rw [Function.update_self, Function.update_idem]
    exact fun h => hx h.symm

lemma isRel_iff_fourier (f : (ι → ℤˣ) → ℤˣ) (i : ι) :
    IsRel f i ↔ ∃ T, i ∈ T ∧ fourier (toReal f) T ≠ 0 := by
  rw [isRel_iff_exists_deriv, exists_deriv_ne_zero_iff]

lemma mem_relSet_of_fourier {f : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (hT : fourier (toReal f) T ≠ 0)
    {i : ι} (hi : i ∈ T) : i ∈ relSet f :=
  mem_relSet.mpr ((isRel_iff_fourier f i).mpr ⟨T, hi, hT⟩)

lemma fourier_toReal_eq_zero_of_card {f : (ι → ℤˣ) → ℤˣ} {d : ℕ} (hf : DegLE (toReal f) d)
    {S : Finset ι} (hS : fourier (toReal f) S ≠ 0) : S.card ≤ d := by
  by_contra h
  exact hS (hf S (not_le.mp h))

/-- The number of points where a nonzero derivative is nonzero is `‖∂ᵢf‖²` times `2ⁿ`. -/
lemma sum_sq_deriv_toReal_eq_card (f : (ι → ℤˣ) → ℤˣ) (i : ι) :
    ∑ x, deriv i (toReal f) x ^ 2 = ((univ.filter fun x => deriv i (toReal f) x ≠ 0).card : ℝ) := by
  simp_rw [sq_deriv_toReal]
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp_all

/-- Each relevant variable has influence at least `2^{1-d}`. -/
lemma influence_ge (f : (ι → ℤˣ) → ℤˣ) {d : ℕ} (hf : DegLE (toReal f) d) {i : ι}
    (hi : IsRel f i) :
    1 ≤ (2 : ℝ) ^ (d - 1) * ∑ T : Finset ι, (if i ∈ T then fourier (toReal f) T ^ 2 else 0) := by
  obtain ⟨x₀, hx₀⟩ := (isRel_iff_exists_deriv f i).mp hi
  have hsupp := card_support_ge (hf.deriv i) hx₀
  have hsum := sum_sq_deriv i (toReal f)
  rw [sum_sq_deriv_toReal_eq_card] at hsum
  have hsupp' : ((2 : ℝ) ^ Fintype.card ι) ≤
      (2 : ℝ) ^ (d - 1) * ((univ.filter fun x => deriv i (toReal f) x ≠ 0).card : ℝ) := by
    exact_mod_cast hsupp
  rw [hsum] at hsupp'
  have hpos := two_pow_card_pos (ι := ι)
  nlinarith

lemma sum_card_mul (g : Finset ι → ℝ) :
    ∑ i, ∑ T : Finset ι, (if i ∈ T then g T else 0) = ∑ T : Finset ι, (T.card : ℝ) * g T := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

/-- The total influence of a Boolean function of degree at most `d` is at most `d`. -/
lemma total_influence_le (f : (ι → ℤˣ) → ℤˣ) {d : ℕ} (hf : DegLE (toReal f) d) :
    ∑ i, ∑ T : Finset ι, (if i ∈ T then fourier (toReal f) T ^ 2 else 0) ≤ d := by
  rw [sum_card_mul]
  calc ∑ T : Finset ι, (T.card : ℝ) * fourier (toReal f) T ^ 2
      ≤ ∑ T : Finset ι, (d : ℝ) * fourier (toReal f) T ^ 2 := by
        refine Finset.sum_le_sum fun T _ => ?_
        by_cases hT : fourier (toReal f) T = 0
        · simp [hT]
        · have := fourier_toReal_eq_zero_of_card hf hT
          have : (T.card : ℝ) ≤ d := by exact_mod_cast this
          nlinarith [sq_nonneg (fourier (toReal f) T)]
    _ = d := by rw [← Finset.mul_sum, sum_sq_fourier_toReal, mul_one]

/-- A Boolean function of degree at most `d` has at most `d 2^{d-1}` relevant variables. -/
theorem card_relSet_le (f : (ι → ℤˣ) → ℤˣ) {d : ℕ} (hf : DegLE (toReal f) d) :
    (relSet f).card ≤ d * 2 ^ (d - 1) := by
  have h1 : ((relSet f).card : ℝ) ≤
      (2 : ℝ) ^ (d - 1) * ∑ i ∈ relSet f, ∑ T : Finset ι,
        (if i ∈ T then fourier (toReal f) T ^ 2 else 0) := by
    rw [Finset.mul_sum]
    calc ((relSet f).card : ℝ) = ∑ i ∈ relSet f, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i hi => influence_ge f hf (mem_relSet.mp hi)
  have h2 : ∑ i ∈ relSet f, ∑ T : Finset ι, (if i ∈ T then fourier (toReal f) T ^ 2 else 0) ≤
      ∑ i, ∑ T : Finset ι, (if i ∈ T then fourier (toReal f) T ^ 2 else 0) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro i _ _
    exact Finset.sum_nonneg fun T _ => by split_ifs <;> positivity
  have h3 := total_influence_le f hf
  have : ((relSet f).card : ℝ) ≤ (d : ℝ) * 2 ^ (d - 1) := by
    have hpow : (0 : ℝ) ≤ 2 ^ (d - 1) := by positivity
    nlinarith
  exact_mod_cast this

/-! ### Renaming variables -/

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Transport a Boolean function along a bijection of index types. -/
def comap (e : ι ≃ κ) (f : (ι → ℤˣ) → ℤˣ) : (κ → ℤˣ) → ℤˣ := fun w => f (fun i => w (e i))

lemma DegLE.comap {f : (ι → ℤˣ) → ℤˣ} {d : ℕ} (hf : DegLE (toReal f) d) (e : ι ≃ κ) :
    DegLE (toReal (comap e f)) d :=
  hf.comp_embedding e.toEmbedding

lemma isRel_comap (e : ι ≃ κ) (f : (ι → ℤˣ) → ℤˣ) (i : ι) :
    IsRel (comap e f) (e i) ↔ IsRel f i := by
  have hupd : ∀ (w : κ → ℤˣ) (v : ℤˣ),
      (fun j => Function.update w (e i) v (e j)) = Function.update (fun j => w (e j)) i v := by
    intro w v
    exact Function.update_comp_eq_of_injective w e.injective i v
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨fun j => w (e j), ?_⟩
    simpa [comap, hupd] using hw
  · rintro ⟨x, hx⟩
    refine ⟨fun k => x (e.symm k), ?_⟩
    simp only [comap]
    convert hx using 2
    · funext j
      by_cases hj : j = i
      · subst hj
        simp
      · rw [Function.update_of_ne (e.injective.ne hj), Function.update_of_ne hj]
        simp
    · funext j
      simp

lemma relSet_comap (e : ι ≃ κ) (f : (ι → ℤˣ) → ℤˣ) :
    relSet (comap e f) = (relSet f).map e.toEmbedding := by
  ext k
  rw [Finset.mem_map_equiv, mem_relSet, mem_relSet, ← isRel_comap e f, Equiv.apply_symm_apply]

lemma card_relSet_comap (e : ι ≃ κ) (f : (ι → ℤˣ) → ℤˣ) :
    (relSet (comap e f)).card = (relSet f).card := by
  rw [relSet_comap, Finset.card_map]

/-! ### The definitions of `Basic` -/

lemma walshCoeff_eq_fourier {n : ℕ} (f : BooleanFunction n) (T : Finset (Fin n)) :
    walshCoeff f T = fourier (toReal f) T := by
  simp [walshCoeff, fourier, walsh, chi, toReal, sgn, Fintype.card_fin]

lemma degree_le_iff {n : ℕ} (f : BooleanFunction n) (d : ℕ) :
    degree f ≤ d ↔ DegLE (toReal f) d := by
  constructor
  · intro h S hS
    by_contra hne
    have hmem : S ∈ spectrumSupport f := by
      simp [spectrumSupport, walshCoeff_eq_fourier, hne]
    have := Finset.le_sup (f := Finset.card) hmem
    unfold degree at h
    omega
  · intro h
    apply Finset.sup_le
    intro S hS
    simp only [spectrumSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      walshCoeff_eq_fourier] at hS
    by_contra hlt
    exact hS (h S (not_le.mp hlt))

lemma relevantSet_eq_relSet {n : ℕ} (f : BooleanFunction n) : relevantSet f = relSet f := by
  ext i
  rw [mem_relSet]
  simp only [relevantSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-! ### The maximal number of relevant variables -/

lemma relevantCounts_bddAbove (d : ℕ) : BddAbove (relevantCounts d) := by
  refine ⟨d * 2 ^ (d - 1), ?_⟩
  rintro N ⟨n, -, f, hf, rfl⟩
  rw [relevantSet_eq_relSet]
  exact card_relSet_le f ((degree_le_iff f d).mp hf)

lemma relevantCounts_nonempty (d : ℕ) : (relevantCounts d).Nonempty := by
  refine ⟨_, 1, le_rfl, fun _ => 1, ?_, rfl⟩
  rw [degree_le_iff]
  exact (degLE_const 1 d).congr fun x => by simp [toReal, sgn]

lemma maxRelevant_mem (d : ℕ) : maxRelevant d ∈ relevantCounts d :=
  Nat.sSup_mem (relevantCounts_nonempty d) (relevantCounts_bddAbove d)

lemma le_maxRelevant {d N : ℕ} (h : N ∈ relevantCounts d) : N ≤ maxRelevant d :=
  le_csSup (relevantCounts_bddAbove d) h

/-- `R d` is `R_d`, the largest number of relevant variables of a Boolean function of degree at
most `d`. -/
noncomputable def R (d : ℕ) : ℕ := maxRelevant d

lemma R_eq_maxRelevant (d : ℕ) : R d = maxRelevant d := rfl

/-- On any finite index type, a Boolean function of degree at most `d` has at most `R d` relevant
variables. -/
theorem card_relSet_le_R (f : (ι → ℤˣ) → ℤˣ) {d : ℕ} (hf : DegLE (toReal f) d) :
    (relSet f).card ≤ R d := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    have : relSet f = ∅ := Finset.eq_empty_of_forall_notMem fun i => isEmptyElim i
    simp [this]
  · let e := Fintype.equivFin ι
    have hmem : (relSet (comap e f)).card ∈ relevantCounts d :=
      ⟨Fintype.card ι, hpos, comap e f, (degree_le_iff _ d).mpr (hf.comap e), by
        rw [relevantSet_eq_relSet]⟩
    rw [card_relSet_comap] at hmem
    exact le_maxRelevant hmem

/-- An extremizer, on a cube `{-1, 1}ⁿ`. -/
lemma exists_extremizer (d : ℕ) : ∃ (n : ℕ) (f : BooleanFunction n), DegLE (toReal f) d ∧
    (relSet f).card = R d := by
  obtain ⟨n, -, f, hf, hcard⟩ := maxRelevant_mem d
  exact ⟨n, f, (degree_le_iff f d).mp hf, by rw [← relevantSet_eq_relSet]; exact hcard⟩

lemma R_le_of_forall {d M : ℕ}
    (h : ∀ (n : ℕ) (f : BooleanFunction n), DegLE (toReal f) d → (relSet f).card ≤ M) :
    R d ≤ M := by
  obtain ⟨n, f, hf, hcard⟩ := exists_extremizer d
  rw [← hcard]
  exact h n f hf

/-- A dictator shows `R d ≥ 1` for `d ≥ 1`. -/
lemma one_le_R {d : ℕ} (hd : 1 ≤ d) : 1 ≤ R d := by
  let f : BooleanFunction 1 := fun x => x 0
  have hdeg : DegLE (toReal f) d := by
    have h := degLE_chi ({0} : Finset (Fin 1))
    rw [Finset.card_singleton] at h
    exact (h.congr fun x => by simp [toReal, f, chi_singleton]).mono hd
  have hrel : (0 : Fin 1) ∈ relSet f := by
    rw [mem_relSet]
    refine ⟨fun _ => 1, ?_⟩
    simp only [f, Function.update_self]
    exact neg_units_ne_self 1
  have h1 : 1 ≤ (relSet f).card := Finset.card_pos.mpr ⟨0, hrel⟩
  exact h1.trans (card_relSet_le_R f hdeg)

end MaximalRelevantVariables
