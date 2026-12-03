module

public import MaximalRelevantVariables.Config
public import MaximalRelevantVariables.Gval
public import MaximalRelevantVariables.Lemma5
public import MaximalRelevantVariables.SideDoubling

/-!
# Lemma 9: the bound on `g`

For `d = k+1 ≥ 5`, the least hitting number `g = gval d` of the degree-`d` terms satisfies
`(d+2)^2 < 2^{g-1}`, i.e. `d + 2 < 2^{(g-1)/2}`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MaximalRelevantVariables

open Finset

namespace Lemma9

/-! ### The numerical recursion -/

/-- The hypotheses on a sequence `V_j`: the base bound `2 V_1 ≤ g - 5`, the recursion (16), and
the positivity `V_j ≥ 0` in degree `d - j ≥ 3` given by (15). -/
def RecHyp (d g : ℕ) (V : ℕ → ℝ) : Prop :=
  2 * V 1 ≤ (g : ℝ) - 5 ∧
  (∀ j : ℕ, 1 ≤ j → j + 4 ≤ d → 3 * V j ≤ 2 * (((d : ℝ) - j - 1) / 2 ^ j) →
      V (j + 1) ≤ V j - 1 + max 0 (3 * V j - ((d : ℝ) - j - 1) / 2 ^ j) / 2) ∧
  (∀ j : ℕ, 1 ≤ j → j + 3 ≤ d → 0 ≤ V j)

/-- The recursion gives a negative upper bound in degree at least three, for `g` and every
`d ≥ d₀`. -/
def NegBound (g d₀ : ℕ) : Prop := ∀ d, d₀ ≤ d → ∀ V : ℕ → ℝ, RecHyp d g V → False

lemma negBound_mono {g d₀ d₁ : ℕ} (h : NegBound g d₀) (hd : d₀ ≤ d₁) : NegBound g d₁ :=
  fun d hd' V hV => h d (hd.trans hd') V hV

lemma negBound_le_six {g : ℕ} (hg : g ≤ 6) : NegBound g 5 := by
  intro d hd V ⟨h1, hstep, hpos⟩
  have hg' : (g : ℝ) ≤ 6 := by exact_mod_cast hg
  have hd' : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 := hstep 1 le_rfl (by omega) (by push_cast; linarith)
  have hmax : max 0 (3 * V 1 - ((d : ℝ) - ((1 : ℕ) : ℝ) - 1) / 2 ^ 1) ≤ 0 :=
    max_le le_rfl (by push_cast; linarith)
  have h3 := hpos 2 (by norm_num) (by omega)
  linarith

lemma negBound_seven : NegBound 7 6 := by
  intro d hd V ⟨h1, hstep, hpos⟩
  have hd' : (6 : ℝ) ≤ d := by exact_mod_cast hd
  push_cast at h1
  have h2 := hstep 1 le_rfl (by omega) (by push_cast; linarith)
  have hmax2 : max 0 (3 * V 1 - ((d : ℝ) - ((1 : ℕ) : ℝ) - 1) / 2 ^ 1) ≤ 1 :=
    max_le (by norm_num) (by push_cast; linarith)
  have hV2 : V 2 ≤ 1 / 2 := by linarith
  have h3 := hstep 2 (by norm_num) (by omega) (by push_cast; linarith)
  have hmax3 : max 0 (3 * V 2 - ((d : ℝ) - ((2 : ℕ) : ℝ) - 1) / 2 ^ 2) ≤ 3 / 4 :=
    max_le (by norm_num) (by push_cast; linarith)
  have h4 := hpos 3 (by norm_num) (by omega)
  norm_num at h3
  linarith

lemma negBound_eight : NegBound 8 10 := by
  intro d hd V ⟨h1, hstep, hpos⟩
  have hd' : (10 : ℝ) ≤ d := by exact_mod_cast hd
  push_cast at h1
  have h2 := hstep 1 le_rfl (by omega) (by push_cast; linarith)
  have hmax2 : max 0 (3 * V 1 - ((d : ℝ) - ((1 : ℕ) : ℝ) - 1) / 2 ^ 1) ≤ 1 / 2 :=
    max_le (by norm_num) (by push_cast; linarith)
  have hV2 : V 2 ≤ 3 / 4 := by linarith
  have h3 := hstep 2 (by norm_num) (by omega) (by push_cast; linarith)
  have hmax3 : max 0 (3 * V 2 - ((d : ℝ) - ((2 : ℕ) : ℝ) - 1) / 2 ^ 2) ≤ 1 / 2 :=
    max_le (by norm_num) (by push_cast; linarith)
  norm_num at h3
  have hV3 : V 3 ≤ 0 := by linarith
  have h4 := hstep 3 (by norm_num) (by omega) (by push_cast; linarith)
  have hmax4 : max 0 (3 * V 3 - ((d : ℝ) - ((3 : ℕ) : ℝ) - 1) / 2 ^ 3) ≤ 0 :=
    max_le le_rfl (by push_cast; linarith)
  have h5 := hpos 4 (by norm_num) (by omega)
  norm_num at h4
  linarith

/-- If the recursion gives a negative bound for `g` and `d ≥ d₀`, it does so for `g + 2` and
`d ≥ max (2 d₀ - 1) (3 g - 7)`. -/
lemma negBound_step {g d₀ : ℕ} (hg : 3 ≤ g) (hd₀ : 5 ≤ d₀) (h : NegBound g d₀) :
    NegBound (g + 2) (max (2 * d₀ - 1) (3 * g - 7)) := by
  intro d hd V ⟨h1, hstep, hpos⟩
  have hd1 : 2 * d₀ ≤ d + 1 := by have := le_trans (le_max_left _ _) hd; omega
  have hd2 : 3 * g ≤ d + 7 := by have := le_trans (le_max_right _ _) hd; omega
  have hd1' : (2 : ℝ) * d₀ ≤ d + 1 := by exact_mod_cast hd1
  have hd2' : (3 : ℝ) * g ≤ d + 7 := by exact_mod_cast hd2
  have hd₀' : (5 : ℝ) ≤ d₀ := by exact_mod_cast hd₀
  push_cast at h1
  refine h d₀ le_rfl (fun j => V (j + 1)) ⟨?_, ?_, ?_⟩
  · have h2 := hstep 1 le_rfl (by omega) (by push_cast; linarith)
    have hmax : max 0 (3 * V 1 - ((d : ℝ) - ((1 : ℕ) : ℝ) - 1) / 2 ^ 1) ≤ 0 :=
      max_le le_rfl (by push_cast; linarith)
    show 2 * V (1 + 1) ≤ (g : ℝ) - 5
    linarith
  · intro j hj hj4 hhyp
    have h2j : (0 : ℝ) < 2 ^ j := by positivity
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hc : ((d₀ : ℝ) - j - 1) / 2 ^ j ≤ ((d : ℝ) - ((j + 1 : ℕ) : ℝ) - 1) / 2 ^ (j + 1) := by
      rw [pow_succ, div_le_div_iff₀ h2j (by positivity)]
      push_cast
      nlinarith
    have h2 := hstep (j + 1) (by omega) (by omega) (by linarith)
    have hmax : max 0 (3 * V (j + 1) - ((d : ℝ) - ((j + 1 : ℕ) : ℝ) - 1) / 2 ^ (j + 1)) ≤
        max 0 (3 * V (j + 1) - ((d₀ : ℝ) - j - 1) / 2 ^ j) :=
      max_le_max le_rfl (by linarith)
    show V (j + 1 + 1) ≤ V (j + 1) - 1 + max 0 (3 * V (j + 1) - ((d₀ : ℝ) - j - 1) / 2 ^ j) / 2
    linarith
  · intro j hj hj3
    exact hpos (j + 1) (by omega) (by omega)

lemma negBound_even (m : ℕ) : NegBound (8 + 2 * m) (9 * 2 ^ m + 1) := by
  induction m with
  | zero => exact negBound_eight
  | succ m ih =>
    have h := negBound_step (by omega) (by have := Nat.one_le_two_pow (n := m); omega) ih
    refine negBound_mono (by convert h using 1) (le_of_eq ?_)
    have hm : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
    rw [pow_succ]
    omega

lemma negBound_odd (m : ℕ) : NegBound (9 + 2 * m) (13 * 2 ^ m + 1) := by
  induction m with
  | zero =>
    have h := negBound_step (by norm_num) (by norm_num) negBound_seven
    exact negBound_mono h (by norm_num)
  | succ m ih =>
    have h := negBound_step (by omega) (by have := Nat.one_le_two_pow (n := m); omega) ih
    refine negBound_mono (by convert h using 1) (le_of_eq ?_)
    have hm : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
    rw [pow_succ]
    omega

/-- The numerical conclusion of the recursion. -/
theorem numeric_final {d g : ℕ} {V : ℕ → ℝ} (hd : 5 ≤ d) (h : RecHyp d g V) :
    ((d : ℝ) + 2) ^ 2 < 2 ^ (g - 1) := by
  by_contra hcon
  push Not at hcon
  have hnat : 2 ^ (g - 1) ≤ (d + 2) ^ 2 := by exact_mod_cast hcon
  rcases Nat.lt_or_ge g 7 with hg | hg
  · exact negBound_le_six (by omega) d hd V h
  obtain ⟨m, rfl | rfl⟩ : ∃ m, g = 7 + 2 * m ∨ g = 8 + 2 * m :=
    ⟨(g - 7) / 2, by omega⟩
  · rcases m with _ | m
    · have h64 : 2 ^ 6 ≤ (d + 2) ^ 2 := by simpa using hnat
      have hd6 : 6 ≤ d := by nlinarith
      exact negBound_seven d hd6 V h
    · have hg' : 7 + 2 * (m + 1) = 9 + 2 * m := by ring
      rw [hg'] at h hnat
      refine negBound_odd m d ?_ V h
      by_contra hlt
      push Not at hlt
      have ht : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hpow : 2 ^ (9 + 2 * m - 1) = 256 * (2 ^ m) ^ 2 := by
        rw [show 9 + 2 * m - 1 = 8 + 2 * m by omega, pow_add, pow_mul']
        norm_num
      rw [hpow] at hnat
      have hle : d + 2 ≤ 13 * 2 ^ m + 2 := by omega
      have := Nat.pow_le_pow_left hle 2
      nlinarith
  · refine negBound_even m d ?_ V h
    by_contra hlt
    push Not at hlt
    have ht : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hpow : 2 ^ (8 + 2 * m - 1) = 128 * (2 ^ m) ^ 2 := by
      rw [show 8 + 2 * m - 1 = 7 + 2 * m by omega, pow_add, pow_mul']
      norm_num
    rw [hpow] at hnat
    have hle : d + 2 ≤ 9 * 2 ^ m + 2 := by omega
    have := Nat.pow_le_pow_left hle 2
    nlinarith

/-! ### A maximizer with all variables relevant, and the value of `g` -/

/-- A maximizer on `Fin (R d)` with every variable relevant. -/
lemma exists_max_fin (d : ℕ) :
    ∃ f : (Fin (R d) → ℤˣ) → ℤˣ, DegLE (toReal f) d ∧ relSet f = univ := by
  obtain ⟨n, f, hf, hcard⟩ := exists_extremizer d
  set K := relSet f with hK
  let e : Fin (R d) ≃ {i // i ∈ K} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let ext : (Fin (R d) → ℤˣ) → (Fin n → ℤˣ) :=
    fun y i => if h : i ∈ K then y (e.symm ⟨i, h⟩) else 1
  refine ⟨fun y => f (ext y), ?_, ?_⟩
  · refine hf.comp_of_degLE_chi ext fun S => ?_
    refine SupportGap.degLE_prod_card S fun i _ => ?_
    by_cases h : i ∈ K
    · refine (degLE_chi {e.symm ⟨i, h⟩}).congr fun y => ?_
      simp [ext, h, chi_singleton]
    · refine (degLE_const 1 1).congr fun y => ?_
      simp [ext, h, sgn]
  · refine eq_univ_of_forall fun m => ?_
    have hm : ((e m) : Fin n) ∈ relSet f := (e m).2
    obtain ⟨x, hx⟩ := mem_relSet.mp hm
    have key : ∀ (z : Fin n → ℤˣ) (w : Fin (R d) → ℤˣ), (∀ m', w m' = z (e m')) →
        f (ext w) = f z := by
      intro z w hw
      refine apply_eq_of_disjoint_relSet (D := Kᶜ) disjoint_compl_left fun i hi => ?_
      have hiK : i ∈ K := by simpa using hi
      simp only [ext, dite_eq_left hiK, hw, Equiv.apply_symm_apply]
    refine mem_relSet.mpr ⟨fun m' => x (e m'), ?_⟩
    dsimp only
    rw [key (Function.update x _ (-x _)) _ ?_, key x _ (fun _ => rfl)]
    · exact hx
    · intro m'
      by_cases hm' : m' = m
      · subst hm'
        simp
      · rw [Function.update_of_ne hm', Function.update_of_ne]
        intro h
        exact hm' (e.injective (Subtype.ext h))

/-- The infimum defining `g` is attained. -/
lemma gval_mem {d : ℕ} (hd : 1 ≤ d) :
    ∃ f : (Fin (R d) → ℤˣ) → ℤˣ, DegLE (toReal f) d ∧ relSet f = univ ∧
      ∃ S : Finset (Fin (R d)), S.card = gval d ∧ MeetsDegTerms f d S := by
  obtain ⟨f, hf, hrel⟩ := exists_max_fin d
  have hne : {g | ∃ f : (Fin (R d) → ℤˣ) → ℤˣ, DegLE (toReal f) d ∧ relSet f = univ ∧
      ∃ S : Finset (Fin (R d)), S.card = g ∧ MeetsDegTerms f d S}.Nonempty :=
    ⟨_, f, hf, hrel, univ, rfl, fun T hT _ => by
      rw [inter_univ]
      exact card_pos.mp (by omega)⟩
  exact Nat.sInf_mem hne

/-! ### Admissible pairs and the quantities `δ`, `W_a`, `V_j` -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `F` has degree at most `d` and `R_d` relevant variables, and fixing the coordinates in `T`
leaves degree at most `e`. -/
def Adm (d e : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) : Prop :=
  DegLE (toReal F) d ∧ (relSet F).card = R d ∧ ∀ c, DegLE (toReal (sect F T c)) e

open Classical in
/-- The indicator of a nonconstant function. -/
noncomputable def ncI (φ : (ι → ℤˣ) → ℝ) : ℝ := if ∃ y, Occurs φ y then 1 else 0

/-- The measure `δ` of the nonconstant restrictions. -/
noncomputable def dl (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) : ℝ :=
  (∑ c, ncI (toReal (sect F T c))) / 2 ^ Fintype.card ι

/-- The relevant indices outside `T`. -/
noncomputable def Yset (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) : Finset ι := relSet F \ T

/-- The ratio `|Y| / (2^j δ)`. -/
noncomputable def ratio (j : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) : ℝ :=
  (Yset F T).card / (2 ^ j * dl F T)

/-- The expected weight `𝔼_ε w_a(F_ε)`. -/
noncomputable def avgW (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (a : ι) : ℝ :=
  (∑ c, weight (toReal (sect F T c)) a) / 2 ^ Fintype.card ι

/-- `W_a = 2^d 𝔼_ε w_a(F_ε)`. -/
noncomputable def Wv (d : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (a : ι) : ℝ :=
  2 ^ d * avgW F T a

/-- `∑_{a ∈ Y} W_a²`. -/
noncomputable def Qv (d : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) : ℝ :=
  ∑ a ∈ Yset F T, Wv d F T a ^ 2

/-- The values of the ratio over all admissible pairs in degree `d - j`. -/
def ratioSet (d j : ℕ) : Set ℝ :=
  {r | ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (G : (κ → ℤˣ) → ℤˣ) (U : Finset κ),
    Adm d (d - j) G U ∧ ratio j G U = r}

/-- The maximal ratio. -/
noncomputable def Mx (d j : ℕ) : ℝ := sSup (ratioSet d j)

/-- `V_j = R_{d-j} - 1 - max |Y| / (2^j δ)`. -/
noncomputable def Vv (d j : ℕ) : ℝ := (R (d - j) : ℝ) - 1 - Mx d j

/-- The values of `∑ W_a²` over the pairs attaining the maximal ratio. -/
def QSet (d j : ℕ) : Set ℝ :=
  {q | ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (G : (κ → ℤˣ) → ℤˣ) (U : Finset κ),
    Adm d (d - j) G U ∧ ratio j G U = Mx d j ∧ Qv d G U = q}

/-! ### Finiteness -/

lemma sum_eq_pow_mul (K : Finset ι) (G : (ι → ℤˣ) → ℝ)
    (hG : ∀ x y : ι → ℤˣ, (∀ i ∈ K, x i = y i) → G x = G y) :
    ∑ c, G c = 2 ^ (Fintype.card ι - K.card) *
      ∑ u : {i // i ∈ K} → ℤˣ, G (fun i => if h : i ∈ K then u ⟨i, h⟩ else 1) := by
  rw [← (Equiv.piEquivPiSubtypeProd (fun i => i ∈ K) (fun _ => ℤˣ)).symm.sum_comp,
    Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_congr rfl fun v _ => hG _ (fun i => if h : i ∈ K then u ⟨i, h⟩ else 1)
    (fun i hi => by simp [Equiv.piEquivPiSubtypeProd, hi])]
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_units_int, nsmul_eq_mul]
  push_cast
  congr 2
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

lemma exists_nat_sum {α : Type*} [Fintype α] (f : α → ℝ) (B : ℕ)
    (hf : ∀ a, ∃ n : ℕ, f a = n ∧ n ≤ B) : ∃ m : ℕ, ∑ a, f a = m ∧ m ≤ Fintype.card α * B := by
  choose n hn hnB using hf
  refine ⟨∑ a, n a, ?_, ?_⟩
  · rw [Nat.cast_sum]
    exact sum_congr rfl fun a _ => hn a
  · calc ∑ a, n a ≤ ∑ _a : α, B := sum_le_sum fun a _ => hnB a
      _ = Fintype.card α * B := by rw [sum_const, card_univ, smul_eq_mul]

lemma sect_eq_of_eqOn (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) {c c' : ι → ℤˣ}
    (h : ∀ i ∈ T ∩ relSet F, c i = c' i) : sect F T c = sect F T c' := by
  funext x
  refine apply_eq_of_disjoint_relSet (D := T \ relSet F) disjoint_sdiff_self_left fun i hi => ?_
  simp only [glue]
  by_cases hiT : i ∈ T
  · have hiR : i ∈ relSet F := by
      by_contra hc
      exact hi (mem_sdiff.mpr ⟨hiT, hc⟩)
    rw [ite_eq_left hiT, ite_eq_left hiT, h i (mem_inter.mpr ⟨hiT, hiR⟩)]
  · rw [ite_eq_right hiT, ite_eq_right hiT]

lemma ncI_nat (φ : (ι → ℤˣ) → ℝ) : ∃ n : ℕ, ncI φ = n ∧ n ≤ 1 := by
  unfold ncI
  split_ifs
  · exact ⟨1, by norm_num, le_rfl⟩
  · exact ⟨0, by norm_num, zero_le_one⟩

lemma weight_mul_pow_nat {φ : (ι → ℤˣ) → ℝ} {e : ℕ} (hφ : DegLE φ e) (y : ι) :
    ∃ n : ℕ, weight φ y * 2 ^ e = n ∧ n ≤ 2 ^ e := by
  by_cases hy : Occurs φ y
  · have hle := localDeg_le_of_degLE hφ y
    refine ⟨2 ^ (e - localDeg φ y), ?_, Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)⟩
    rw [weight_of_occurs hy]
    push_cast
    rw [show (2 : ℝ) ^ e = 2 ^ (e - localDeg φ y) * 2 ^ localDeg φ y by
      rw [← pow_add]; congr 1; omega]
    rw [← mul_assoc, mul_comm ((1 / 2 : ℝ) ^ _), mul_assoc, ← mul_pow]
    norm_num
  · exact ⟨0, by rw [weight_of_not_occurs hy, zero_mul, Nat.cast_zero], Nat.zero_le _⟩

lemma pow_div_pow_eq {b n N : ℕ} (hb : b ≤ n) (hbN : b ≤ N) (x : ℝ) :
    2 ^ (n - b) * x / 2 ^ n = x * 2 ^ (N - b) / 2 ^ N := by
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have h1 : (2 : ℝ) ^ (n - b) * 2 ^ N = 2 ^ (N - b) * 2 ^ n := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  calc 2 ^ (n - b) * x * 2 ^ N = x * (2 ^ (n - b) * 2 ^ N) := by ring
    _ = x * (2 ^ (N - b) * 2 ^ n) := by rw [h1]
    _ = x * 2 ^ (N - b) * 2 ^ n := by ring

lemma dl_eq_nat {d e : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Adm d e F T) :
    ∃ m : ℕ, dl F T = m / 2 ^ R d ∧ m ≤ 2 ^ R d := by
  set K := T ∩ relSet F with hKdef
  have hK : K.card ≤ R d := h.2.1 ▸ card_le_card inter_subset_right
  have hKι : K.card ≤ Fintype.card ι := card_le_univ K
  rw [dl, sum_eq_pow_mul K _ (fun x y hxy => by rw [sect_eq_of_eqOn F T hxy])]
  obtain ⟨m, hm, hmB⟩ := exists_nat_sum _ 1 fun u : {i // i ∈ K} → ℤˣ =>
    ncI_nat (toReal (sect F T (fun i => if h : i ∈ K then u ⟨i, h⟩ else 1)))
  rw [Fintype.card_fun, Fintype.card_units_int, Fintype.card_coe, mul_one] at hmB
  refine ⟨m * 2 ^ (R d - K.card), ?_, ?_⟩
  · rw [hm, pow_div_pow_eq (N := R d) hKι hK]
    push_cast
    ring
  · calc m * 2 ^ (R d - K.card) ≤ 2 ^ K.card * 2 ^ (R d - K.card) :=
          Nat.mul_le_mul_right _ hmB
      _ = 2 ^ R d := by rw [← pow_add]; congr 1; omega

lemma Wv_eq_nat {d e : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Adm d e F T) (he : e ≤ d)
    (a : ι) : ∃ n : ℕ, Wv d F T a = n / 2 ^ R d ∧ n ≤ 2 ^ (d + R d) := by
  set K := T ∩ relSet F with hKdef
  have hK : K.card ≤ R d := h.2.1 ▸ card_le_card inter_subset_right
  have hKι : K.card ≤ Fintype.card ι := card_le_univ K
  have hsum := sum_eq_pow_mul K (fun c => weight (toReal (sect F T c)) a * 2 ^ e)
    (fun x y hxy => by simp only [sect_eq_of_eqOn F T hxy])
  obtain ⟨m, hm, hmB⟩ := exists_nat_sum _ (2 ^ e) fun u : {i // i ∈ K} → ℤˣ =>
    weight_mul_pow_nat (h.2.2 (fun i => if h : i ∈ K then u ⟨i, h⟩ else 1)) a
  rw [Fintype.card_fun, Fintype.card_units_int, Fintype.card_coe] at hmB
  rw [hm, ← sum_mul] at hsum
  refine ⟨m * 2 ^ (d - e) * 2 ^ (R d - K.card), ?_, ?_⟩
  · have h2e : (2 : ℝ) ^ d = 2 ^ (d - e) * 2 ^ e := by rw [← pow_add]; congr 1; omega
    have hsum' : ∑ c, weight (toReal (sect F T c)) a =
        2 ^ (Fintype.card ι - K.card) * m / 2 ^ e := by
      rw [eq_div_iff (by positivity), hsum]
    rw [Wv, avgW, hsum', h2e]
    have := pow_div_pow_eq (N := R d) hKι hK (m * 2 ^ (d - e) : ℝ)
    push_cast
    field_simp
    field_simp at this
    linear_combination this
  · calc m * 2 ^ (d - e) * 2 ^ (R d - K.card)
        ≤ 2 ^ K.card * 2 ^ e * 2 ^ (d - e) * 2 ^ (R d - K.card) := by
          gcongr
      _ = 2 ^ (d + R d) := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega

lemma Qv_eq_nat {d e : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Adm d e F T) (he : e ≤ d) :
    ∃ s : ℕ, Qv d F T = s / 4 ^ R d ∧ s ≤ R d * 4 ^ (d + R d) := by
  choose n hn hnB using Wv_eq_nat h he
  refine ⟨∑ a ∈ Yset F T, n a ^ 2, ?_, ?_⟩
  · have h4 : ((2 : ℝ) ^ R d) ^ 2 = 4 ^ R d := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [Qv, Nat.cast_sum, sum_div]
    refine sum_congr rfl fun a _ => ?_
    rw [hn a, div_pow, h4]
    push_cast
    ring
  · have hY : (Yset F T).card ≤ R d := h.2.1 ▸ card_le_card sdiff_subset
    calc ∑ a ∈ Yset F T, n a ^ 2 ≤ ∑ _a ∈ Yset F T, (2 ^ (d + R d)) ^ 2 :=
          sum_le_sum fun a _ => Nat.pow_le_pow_left (hnB a) 2
      _ = (Yset F T).card * 4 ^ (d + R d) := by
          rw [sum_const, smul_eq_mul, ← pow_mul, mul_comm (d + R d), pow_mul]
          norm_num
      _ ≤ R d * 4 ^ (d + R d) := Nat.mul_le_mul_right _ hY

lemma ratioSet_finite (d j : ℕ) : (ratioSet d j).Finite := by
  refine Set.Finite.subset ((range (R d + 1) ×ˢ range (2 ^ R d + 1)).image
    fun p : ℕ × ℕ => (p.1 : ℝ) / (2 ^ j * ((p.2 : ℝ) / 2 ^ R d))).finite_toSet ?_
  rintro r ⟨κ, _, _, G, U, hadm, rfl⟩
  obtain ⟨m, hm, hmB⟩ := dl_eq_nat hadm
  have hY : (Yset G U).card ≤ R d := hadm.2.1 ▸ card_le_card sdiff_subset
  simp only [coe_image, Set.mem_image, mem_coe, mem_product, mem_range]
  exact ⟨((Yset G U).card, m), ⟨by omega, by omega⟩, by rw [ratio, hm]⟩

lemma QSet_finite (d j : ℕ) : (QSet d j).Finite := by
  refine Set.Finite.subset ((range (R d * 4 ^ (d + R d) + 1)).image
    fun s : ℕ => (s : ℝ) / 4 ^ R d).finite_toSet ?_
  rintro q ⟨κ, _, _, G, U, hadm, -, rfl⟩
  obtain ⟨s, hs, hsB⟩ := Qv_eq_nat hadm (Nat.sub_le d j)
  simp only [coe_image, Set.mem_image, mem_coe, mem_range]
  exact ⟨s, by omega, hs.symm⟩

lemma Mx_nonneg (d j : ℕ) : 0 ≤ Mx d j := by
  refine Real.sSup_nonneg fun r ⟨κ, _, _, G, U, _, hr⟩ => ?_
  rw [← hr, ratio]
  have : 0 ≤ dl G U := by
    unfold dl
    refine div_nonneg (sum_nonneg fun c _ => ?_) (by positivity)
    unfold ncI
    split_ifs <;> norm_num
  positivity

lemma ratio_le_Mx {d j : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Adm d (d - j) F T) :
    ratio j F T ≤ Mx d j :=
  le_csSup (ratioSet_finite d j).bddAbove ⟨ι, _, _, F, T, h, rfl⟩

/-- A pair attaining the maximal ratio, with `∑ W_a²` maximal among those. -/
structure Good (d j : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) : Prop where
  adm : Adm d (d - j) F T
  att : ratio j F T = Mx d j
  qmax : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (G : (κ → ℤˣ) → ℤˣ) (U : Finset κ),
    Adm d (d - j) G U → ratio j G U = Mx d j → Qv d G U ≤ Qv d F T

lemma exists_good {d j : ℕ} (hM : 0 < Mx d j) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι),
      Good d j F T := by
  have hne : (ratioSet d j).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [Mx, h, Real.sSup_empty] at hM
    exact lt_irrefl _ hM
  obtain ⟨κ, _, _, G, U, hadm, hr⟩ := hne.csSup_mem (ratioSet_finite d j)
  have hQne : (QSet d j).Nonempty := ⟨_, κ, _, _, G, U, hadm, hr, rfl⟩
  obtain ⟨κ', _, _, G', U', hadm', hr', hq'⟩ := hQne.csSup_mem (QSet_finite d j)
  refine ⟨κ', _, _, G', U', hadm', hr', fun κ'' _ _ G'' U'' h1 h2 => ?_⟩
  rw [hq']
  exact le_csSup (QSet_finite d j).bddAbove ⟨κ'', _, _, G'', U'', h1, h2, rfl⟩

/-! ### Restrictions -/

lemma glue_self (T : Finset ι) (x : ι → ℤˣ) : glue T x x = x := by
  funext i
  simp only [glue]
  split_ifs <;> rfl

lemma glue_flip_right {T : Finset ι} {a : ι} (ha : a ∉ T) (c z : ι → ℤˣ) :
    glue T c (flip a z) = flip a (glue T c z) := by
  funext i
  by_cases hia : i = a
  · subst hia
    simp [glue, flip, ha]
  · by_cases hi : i ∈ T
    · simp [glue, flip, hi, Function.update_of_ne hia]
    · simp [glue, flip, hi, Function.update_of_ne hia]

lemma glue_flip_right_mem {T : Finset ι} {a : ι} (ha : a ∈ T) (c z : ι → ℤˣ) :
    glue T c (flip a z) = glue T c z := by
  funext i
  by_cases hi : i ∈ T
  · simp [glue, hi]
  · have hia : i ≠ a := fun h => hi (h ▸ ha)
    simp [glue, flip, hi, Function.update_of_ne hia]

lemma glue_glue (T A : Finset ι) (c c' x : ι → ℤˣ) :
    glue T c (glue A c' x) = glue (T ∪ A) (glue T c c') x := by
  funext i
  by_cases hT : i ∈ T
  · simp [glue, hT]
  · by_cases hA : i ∈ A
    · simp [glue, hT, hA]
    · simp [glue, hT, hA]

lemma sect_sect (F : (ι → ℤˣ) → ℤˣ) (T A : Finset ι) (c c' : ι → ℤˣ) :
    sect (sect F T c) A c' = sect F (T ∪ A) (glue T c c') := by
  funext x
  simp only [sect, glue_glue]

lemma sect_union (F : (ι → ℤˣ) → ℤˣ) (T A : Finset ι) (c : ι → ℤˣ) :
    sect F (T ∪ A) c = sect (sect F T c) A c := by
  rw [sect_sect, glue_self]

lemma isRel_iff_flip {g : (ι → ℤˣ) → ℤˣ} {a : ι} : IsRel g a ↔ ∃ x, g (flip a x) ≠ g x :=
  Iff.rfl

lemma mem_relSet_sect_iff {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} {c : ι → ℤˣ} {a : ι} :
    a ∈ relSet (sect F T c) ↔ a ∉ T ∧ ∃ z, F (flip a (glue T c z)) ≠ F (glue T c z) := by
  rw [mem_relSet, isRel_iff_flip]
  constructor
  · rintro ⟨z, hz⟩
    have haT : a ∉ T := fun haT => hz (by simp only [sect, glue_flip_right_mem haT])
    exact ⟨haT, z, by simpa only [sect, glue_flip_right haT] using hz⟩
  · rintro ⟨haT, z, hz⟩
    exact ⟨z, by simpa only [sect, glue_flip_right haT] using hz⟩

lemma relSet_sect_subset (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (c : ι → ℤˣ) :
    relSet (sect F T c) ⊆ Yset F T := by
  intro a ha
  obtain ⟨haT, z, hz⟩ := mem_relSet_sect_iff.mp ha
  exact mem_sdiff.mpr ⟨mem_relSet.mpr ⟨_, hz⟩, haT⟩

lemma relSet_sect_subset_self (g : (ι → ℤˣ) → ℤˣ) (A : Finset ι) (c : ι → ℤˣ) :
    relSet (sect g A c) ⊆ relSet g := by
  intro a ha
  obtain ⟨-, z, hz⟩ := mem_relSet_sect_iff.mp ha
  exact mem_relSet.mpr ⟨_, hz⟩

lemma mem_relSet_sect_self {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} {a : ι} (ha : a ∉ T)
    {x : ι → ℤˣ} (hx : F (flip a x) ≠ F x) : a ∈ relSet (sect F T x) :=
  mem_relSet_sect_iff.mpr ⟨ha, x, by rwa [glue_self]⟩

lemma degLE_sect_of_degLE {g : (ι → ℤˣ) → ℤˣ} {e : ℕ} (hg : DegLE (toReal g) e) (A : Finset ι)
    (c : ι → ℤˣ) : DegLE (toReal (sect g A c)) e := by
  intro U hU
  rw [toReal_sect, fourier_comp_glue]
  refine sum_eq_zero fun S hS => ?_
  simp only [mem_filter, mem_univ, true_and] at hS
  have : U.card ≤ S.card := by
    rw [← hS]
    exact card_le_card sdiff_subset
  rw [hg S (by omega), zero_mul]

lemma ncI_nonneg (φ : (ι → ℤˣ) → ℝ) : 0 ≤ ncI φ := by
  unfold ncI
  split_ifs <;> norm_num

lemma ncI_le_one (φ : (ι → ℤˣ) → ℝ) : ncI φ ≤ 1 := by
  unfold ncI
  split_ifs <;> norm_num

lemma ncI_toReal_of_mem {g : (ι → ℤˣ) → ℤˣ} {a : ι} (ha : a ∈ relSet g) : ncI (toReal g) = 1 := by
  unfold ncI
  rw [ite_eq_left ⟨a, (occurs_toReal_iff g a).mpr ha⟩]

lemma ncI_toReal_of_empty {g : (ι → ℤˣ) → ℤˣ} (h : relSet g = ∅) : ncI (toReal g) = 0 := by
  unfold ncI
  refine ite_eq_right fun ⟨a, ha⟩ => ?_
  have := (occurs_toReal_iff g a).mp ha
  rw [h] at this
  exact notMem_empty a this

lemma ncI_toReal_le {g g' : (ι → ℤˣ) → ℤˣ} (h : relSet g ⊆ relSet g') :
    ncI (toReal g) ≤ ncI (toReal g') := by
  rcases (relSet g).eq_empty_or_nonempty with h0 | ⟨a, ha⟩
  · rw [ncI_toReal_of_empty h0]
    exact ncI_nonneg _
  · rw [ncI_toReal_of_mem ha, ncI_toReal_of_mem (h ha)]

lemma dl_nonneg (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) : 0 ≤ dl F T :=
  div_nonneg (sum_nonneg fun c _ => ncI_nonneg _) (by positivity)

lemma dl_le_one (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) : dl F T ≤ 1 := by
  rw [dl, div_le_one (by positivity)]
  calc ∑ c, ncI (toReal (sect F T c)) ≤ ∑ _c : ι → ℤˣ, (1 : ℝ) :=
        sum_le_sum fun c _ => ncI_le_one _
    _ = 2 ^ Fintype.card ι := by simp

lemma dl_pos_of_mem {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} {a : ι} (ha : a ∈ Yset F T) :
    0 < dl F T := by
  obtain ⟨haR, haT⟩ := mem_sdiff.mp ha
  obtain ⟨x, hx⟩ := mem_relSet.mp haR
  refine div_pos (lt_of_lt_of_le ?_ (single_le_sum (fun c _ => ncI_nonneg _) (mem_univ x)))
    (by positivity)
  rw [ncI_toReal_of_mem (mem_relSet_sect_self haT hx)]
  norm_num

lemma card_Y_le {d j : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Adm d (d - j) F T) :
    ((Yset F T).card : ℝ) ≤ 2 ^ j * dl F T * Mx d j := by
  rcases (Yset F T).eq_empty_or_nonempty with h0 | ⟨a, ha⟩
  · rw [h0, card_empty, Nat.cast_zero]
    have := dl_nonneg F T
    have := Mx_nonneg d j
    positivity
  · have hdl := dl_pos_of_mem ha
    have hr := ratio_le_Mx h
    rw [ratio, div_le_iff₀ (by positivity)] at hr
    linarith

lemma Good.dl_pos {d j : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Good d j F T)
    (hM : 0 < Mx d j) : 0 < dl F T := by
  rcases (dl_nonneg F T).lt_or_eq with hlt | heq
  · exact hlt
  · have := h.att
    rw [ratio, ← heq, mul_zero, div_zero] at this
    exact absurd this hM.ne

lemma Good.card_Y {d j : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Good d j F T)
    (hM : 0 < Mx d j) : ((Yset F T).card : ℝ) = 2 ^ j * dl F T * Mx d j := by
  have hdl := h.dl_pos hM
  have := h.att
  rw [ratio, div_eq_iff (by positivity)] at this
  linarith

/-! ### Weights of restrictions -/

lemma weight_le_one (φ : (ι → ℤˣ) → ℝ) (y : ι) : weight φ y ≤ 1 := by
  unfold weight
  split_ifs
  · exact pow_le_one₀ (by norm_num) (by norm_num)
  · norm_num

lemma weight_ge_of_mem {g : (ι → ℤˣ) → ℤˣ} {d : ℕ} (hg : DegLE (toReal g) d) {a : ι}
    (ha : a ∈ relSet g) : (1 / 2 : ℝ) ^ d ≤ weight (toReal g) a := by
  rw [weight_of_occurs ((occurs_toReal_iff g a).mpr ha)]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (localDeg_le_of_degLE hg a)

lemma weight_toReal_of_notMem {g : (ι → ℤˣ) → ℤˣ} {a : ι} (ha : a ∉ relSet g) :
    weight (toReal g) a = 0 :=
  weight_of_not_occurs fun h => ha ((occurs_toReal_iff g a).mp h)

lemma potential_le_ncI {g : (ι → ℤˣ) → ℤˣ} {e : ℕ} (hg : DegLE (toReal g) e) :
    potential (toReal g) ≤ ncI (toReal g) * (R e / 2 ^ e) := by
  rcases (relSet g).eq_empty_or_nonempty with h0 | ⟨a, ha⟩
  · rw [ncI_toReal_of_empty h0, zero_mul, potential]
    refine le_of_eq (sum_eq_zero fun y _ => weight_toReal_of_notMem ?_)
    rw [h0]
    exact notMem_empty y
  · rw [ncI_toReal_of_mem ha, one_mul]
    exact potential_le_R g hg

lemma sum_weight_le_potential (φ : (ι → ℤˣ) → ℝ) (Y : Finset ι) :
    ∑ a ∈ Y, weight φ a ≤ potential φ :=
  sum_le_univ_sum_of_nonneg fun a => weight_nonneg φ a

lemma avgW_nonneg (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (a : ι) : 0 ≤ avgW F T a :=
  div_nonneg (sum_nonneg fun c _ => weight_nonneg _ a) (by positivity)

lemma Wv_nonneg (d : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (a : ι) : 0 ≤ Wv d F T a :=
  mul_nonneg (by positivity) (avgW_nonneg F T a)

/-- **(6)**: `W_a ≥ 1` on `Y`. -/
lemma one_le_Wv {d e : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Adm d e F T) {a : ι}
    (ha : a ∈ Yset F T) : 1 ≤ Wv d F T a := by
  obtain ⟨haR, haT⟩ := mem_sdiff.mp ha
  have h1 := weight_le_avg_restrict (toReal F) T haT
  have h2 := weight_ge_of_mem h.1 haR
  have h3 : (1 / 2 : ℝ) ^ d ≤ avgW F T a := by
    rw [avgW, le_div_iff₀ (by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_right h2 (by positivity)) h1
  calc (1 : ℝ) = 2 ^ d * (1 / 2) ^ d := by rw [← mul_pow]; norm_num
    _ ≤ 2 ^ d * avgW F T a := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- **Lemma 3**: `∑_{a ∈ Y} W_a ≤ 2^j δ R_e`. -/
lemma sum_Wv_le {d e : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Adm d e F T) (hed : e ≤ d) :
    ∑ a ∈ Yset F T, Wv d F T a ≤ 2 ^ (d - e) * dl F T * R e := by
  have h2 : (2 : ℝ) ^ d = 2 ^ (d - e) * 2 ^ e := by rw [← pow_add]; congr 1; omega
  have key : ∑ a ∈ Yset F T, ∑ c, weight (toReal (sect F T c)) a ≤
      ∑ c, ncI (toReal (sect F T c)) * (R e / 2 ^ e) := by
    rw [sum_comm]
    exact sum_le_sum fun c _ =>
      (sum_weight_le_potential _ _).trans (potential_le_ncI (h.2.2 c))
  simp only [Wv, avgW, ← mul_sum, ← sum_div]
  rw [dl, h2, ← sum_mul] at *
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  calc 2 ^ (d - e) * 2 ^ e * ∑ a ∈ Yset F T, ∑ c, weight (toReal (sect F T c)) a
      ≤ 2 ^ (d - e) * 2 ^ e * ((∑ c, ncI (toReal (sect F T c))) * (R e / 2 ^ e)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = 2 ^ (d - e) * ((∑ c, ncI (toReal (sect F T c))) / 2 ^ Fintype.card ι) * R e *
          2 ^ Fintype.card ι := by
        field_simp

/-! ### The base bound `2 V_1 ≤ g - 5` -/

lemma fourier_sect_eq_zero {g : (ι → ℤˣ) → ℤˣ} {A : Finset ι} {c : ι → ℤˣ} {U : Finset ι}
    (hU : ¬ Disjoint U A) : fourier (toReal (sect g A c)) U = 0 := by
  rw [toReal_sect, fourier_comp_glue]
  refine sum_eq_zero fun S hS => absurd ?_ hU
  simp only [mem_filter, mem_univ, true_and] at hS
  rw [← hS]
  exact sdiff_disjoint

lemma base_bound {k : ℕ} (hS : Setting k) : 2 * Vv (k + 1) 1 ≤ (gval (k + 1) : ℝ) - 5 := by
  obtain ⟨f, hf, hrel, S, hcard, hmeet⟩ := gval_mem (d := k + 1) (by omega)
  have hadm : Adm (k + 1) (k + 1 - 1) f S := by
    refine ⟨hf, by rw [hrel, card_univ, Fintype.card_fin], fun c U hU => ?_⟩
    rcases Nat.lt_or_ge (k + 1) U.card with h1 | h1
    · exact degLE_sect_of_degLE hf S c U h1
    · have hUd : U.card = k + 1 := by omega
      by_cases hdis : Disjoint U S
      · rw [fourier_sect_top f hf S c hUd hdis]
        by_contra hne
        obtain ⟨i, hi⟩ := hmeet U hUd hne
        exact disjoint_left.mp hdis (mem_inter.mp hi).1 (mem_inter.mp hi).2
      · exact fourier_sect_eq_zero hdis
  have hY := card_Y_le hadm
  have hgle : gval (k + 1) ≤ R (k + 1) := by
    rw [← hcard]
    exact (card_le_univ S).trans (by rw [Fintype.card_fin])
  have hYc : ((Yset f S).card : ℝ) = R (k + 1) - gval (k + 1) := by
    rw [Yset, hrel, card_univ_sdiff, Fintype.card_fin, hcard, Nat.cast_sub hgle]
  have hdl := dl_le_one f S
  have hdl0 := dl_nonneg f S
  have hM := Mx_nonneg (k + 1) 1
  have hform := hS.formula k hS.one_le le_rfl
  have hbad := hS.bad
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']
    congr 1
    have := hS.one_le
    omega
  have hR : 2 * R k + 3 ≤ R (k + 1) := by omega
  have hR' : (2 : ℝ) * R k + 3 ≤ R (k + 1) := by exact_mod_cast hR
  have h2 : (2 : ℝ) ^ 1 * dl f S * Mx (k + 1) 1 ≤ 2 * Mx (k + 1) 1 := by
    rw [pow_one]
    nlinarith
  rw [Vv, show k + 1 - 1 = k from rfl]
  linarith

/-! ### Terms of degree `e`, the sets `I` and `L` -/

/-- `S` is a term of degree `e` of the restrictions: `e` indices of `Y` whose coefficient
`a_S(ε)` does not vanish identically. -/
def IsTerm (e : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (S : Finset ι) : Prop :=
  S ⊆ Yset F T ∧ S.card = e ∧ ∃ c, fourier (toReal (sect F T c)) S ≠ 0

open Classical in
/-- `I = {a ∈ Y ; W_a ≥ 2}`. -/
noncomputable def Iset (d : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) : Finset ι :=
  (Yset F T).filter fun a => 2 ≤ Wv d F T a

open Classical in
/-- `L`: the union of the terms of degree `e` disjoint from `I`. -/
noncomputable def Lset (d e : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) : Finset ι :=
  (Yset F T).filter fun a => ∃ S, IsTerm e F T S ∧ Disjoint S (Iset d F T) ∧ a ∈ S

/-- Every term of degree `e` has all its weights at least `5/4`, or meets `I`. -/
def Dich (d e : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) : Prop :=
  ∀ S, IsTerm e F T S → (∀ a ∈ S, 5 / 4 ≤ Wv d F T a) ∨ (∃ a ∈ S, 2 ≤ Wv d F T a)

lemma mem_Iset {d : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} {a : ι} :
    a ∈ Iset d F T ↔ a ∈ Yset F T ∧ 2 ≤ Wv d F T a := by
  unfold Iset
  rw [mem_filter]

open Classical in
lemma mem_Lset {d e : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} {a : ι} :
    a ∈ Lset d e F T ↔ ∃ S, IsTerm e F T S ∧ Disjoint S (Iset d F T) ∧ a ∈ S := by
  unfold Lset
  rw [mem_filter]
  exact ⟨fun h => h.2, fun ⟨S, hS, hSI, haS⟩ => ⟨hS.1 haS, S, hS, hSI, haS⟩⟩

lemma Iset_subset (d : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) : Iset d F T ⊆ Yset F T :=
  fun _ ha => (mem_Iset.mp ha).1

lemma Lset_subset (d e : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) : Lset d e F T ⊆ Yset F T := by
  intro a ha
  obtain ⟨S, hS, -, haS⟩ := mem_Lset.mp ha
  exact hS.1 haS

lemma disjoint_Lset_Iset (d e : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) :
    Disjoint (Lset d e F T) (Iset d F T) := by
  rw [disjoint_left]
  intro a ha haI
  obtain ⟨S, -, hSI, haS⟩ := mem_Lset.mp ha
  exact disjoint_left.mp hSI haS haI

lemma Dich.five_fourths {d e : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Dich d e F T)
    {a : ι} (ha : a ∈ Lset d e F T) : 5 / 4 ≤ Wv d F T a := by
  obtain ⟨S, hS, hSI, haS⟩ := mem_Lset.mp ha
  rcases h S hS with h1 | ⟨b, hbS, hb⟩
  · exact h1 a haS
  · exact absurd (mem_Iset.mpr ⟨hS.1 hbS, hb⟩) (disjoint_left.mp hSI hbS)

lemma Good.adm' {d j e : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Good d j F T)
    (hej : e + j = d) : Adm d e F T := by
  have := h.adm
  rwa [show d - j = e by omega] at this

/-- `R_e = 2 R_{e-1} + 2` in the range of the formula. -/
lemma R_rec {k e : ℕ} (hS : Setting k) (he2 : 2 ≤ e) (hek : e ≤ k) :
    (R e : ℝ) = 2 * R (e - 1) + 2 := by
  have h1 := hS.formula e (by omega) hek
  have h2 := hS.formula (e - 1) (by omega) (by omega)
  have hpow : 2 ^ (e - 1) = 2 * 2 ^ (e - 1 - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have : R e = 2 * R (e - 1) + 2 := by omega
  exact_mod_cast this

/-- `R_e = 3 · 2^{e-1} - 2` in the range of the formula. -/
lemma R_formula {k e : ℕ} (hS : Setting k) (he1 : 1 ≤ e) (hek : e ≤ k) :
    (R e : ℝ) = 3 * 2 ^ (e - 1) - 2 := by
  have h1 := hS.formula e he1 hek
  have : ((R e + 2 : ℕ) : ℝ) = ((3 * 2 ^ (e - 1) : ℕ) : ℝ) := by rw [h1]
  push_cast at this
  linarith

/-! ### (14) -/

/-- **(14)**: fixing `I ∪ J` after `T` reduces the degree. -/
lemma step14 {k j e : ℕ} (hS : Setting k) (hej : e + j = k + 1) (hj : 1 ≤ j) (he : 2 ≤ e)
    {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Good (k + 1) j F T) (hM : 0 < Mx (k + 1) j)
    {J : Finset ι} (hJL : J ⊆ Lset (k + 1) e F T)
    (hJ : ∀ S, IsTerm e F T S → Disjoint S (Iset (k + 1) F T) → ¬ Disjoint S J) :
    2 ^ (j + 1) * dl F T * (Vv (k + 1) (j + 1) - Vv (k + 1) j + 1) ≤
      J.card - ∑ a ∈ Lset (k + 1) e F T, (Wv (k + 1) F T a - 1) := by
  set d := k + 1 with hd
  set I := Iset d F T with hI
  set L := Lset d e F T with hL
  have hadm : Adm d e F T := h.adm' hej
  have hadm' : Adm d (d - (j + 1)) F (T ∪ (I ∪ J)) := by
    refine ⟨hadm.1, hadm.2.1, fun c U hU => ?_⟩
    rw [sect_union]
    have hg := hadm.2.2 c
    rcases Nat.lt_or_ge e U.card with h1 | h1
    · exact degLE_sect_of_degLE hg _ c U h1
    · have hUe : U.card = e := by omega
      by_cases hdis : Disjoint U (I ∪ J)
      · rw [fourier_sect_top (sect F T c) hg (I ∪ J) c hUe hdis]
        by_contra hne
        have hUY : U ⊆ Yset F T := fun a ha =>
          relSet_sect_subset F T c (mem_relSet_of_fourier hne ha)
        exact hJ U ⟨hUY, hUe, c, hne⟩ (disjoint_union_right.mp hdis).1
          (disjoint_union_right.mp hdis).2
      · exact fourier_sect_eq_zero hdis
  have hIY : I ⊆ Yset F T := Iset_subset d F T
  have hLY : L ⊆ Yset F T := Lset_subset d e F T
  have hLI : Disjoint L I := disjoint_Lset_Iset d e F T
  have hJI : Disjoint J I := disjoint_of_subset_left hJL hLI
  have hY' : Yset F (T ∪ (I ∪ J)) = Yset F T \ (I ∪ J) := by
    ext a
    simp only [Yset, mem_sdiff, mem_union]
    tauto
  have hcardY' : ((Yset F (T ∪ (I ∪ J))).card : ℝ) = (Yset F T).card - I.card - J.card := by
    have hsub : I ∪ J ⊆ Yset F T := union_subset hIY (hJL.trans hLY)
    have h1 := card_sdiff_add_card_eq_card hsub
    have h2 := card_union_of_disjoint hJI.symm
    rw [hY']
    have h3 : ((Yset F T \ (I ∪ J)).card : ℝ) + (I.card + J.card) = (Yset F T).card := by
      exact_mod_cast h2 ▸ h1
    linarith
  have hdl' : dl F (T ∪ (I ∪ J)) ≤ dl F T := by
    unfold dl
    gcongr with c
    rw [sect_union F T (I ∪ J) c]
    exact ncI_toReal_le (relSet_sect_subset_self _ _ _)
  have hY'le := card_Y_le hadm'
  rw [hcardY'] at hY'le
  have hM' := Mx_nonneg d (j + 1)
  have hchain : ((Yset F T).card : ℝ) - I.card - J.card ≤ 2 ^ (j + 1) * dl F T * Mx d (j + 1) :=
    hY'le.trans (by gcongr)
  have hsumW := sum_Wv_le hadm (by omega : e ≤ d)
  rw [show d - e = j by omega] at hsumW
  have hcardY := h.card_Y hM
  have hW1 : ∀ a ∈ Yset F T, 1 ≤ Wv d F T a := fun a ha => one_le_Wv hadm ha
  have hsplit : ∑ a ∈ I, (Wv d F T a - 1) + ∑ a ∈ L, (Wv d F T a - 1) ≤
      ∑ a ∈ Yset F T, (Wv d F T a - 1) := by
    rw [← sum_union hLI.symm]
    exact sum_le_sum_of_subset_of_nonneg (union_subset hIY hLY)
      (fun a ha _ => by linarith [hW1 a ha])
  have hIc : (I.card : ℝ) ≤ ∑ a ∈ I, (Wv d F T a - 1) := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    exact sum_le_sum fun a ha => by
      have := (mem_Iset.mp ha).2
      push_cast
      linarith
  have hYsum : ∑ a ∈ Yset F T, (Wv d F T a - 1) =
      ∑ a ∈ Yset F T, Wv d F T a - (Yset F T).card := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
  have hRe := R_rec hS he (by omega : e ≤ k)
  have hMv : Mx d j = R e - 1 - Vv d j := by
    rw [Vv, show d - j = e by omega]
    ring
  have hMv' : Mx d (j + 1) = R (e - 1) - 1 - Vv d (j + 1) := by
    rw [Vv, show d - (j + 1) = e - 1 by omega]
    ring
  have hdlpos := h.dl_pos hM
  have h2j : (2 : ℝ) ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  rw [hMv] at hcardY
  rw [hMv', h2j] at hchain
  rw [h2j]
  set D := (2 : ℝ) ^ j * dl F T with hD
  set SL := ∑ a ∈ L, (Wv d F T a - 1)
  have e1 : 2 * 2 ^ j * dl F T * (R (e - 1) - 1 - Vv d (j + 1)) =
      2 * D * R (e - 1) - 2 * D - 2 * D * Vv d (j + 1) := by rw [hD]; ring
  have e2 : 2 ^ j * dl F T * (R e - 1 - Vv d j) = D * R e - D - D * Vv d j := by rw [hD]; ring
  have e3 : 2 ^ j * dl F T * R e = D * R e := by rw [hD]
  have e4 : 2 * 2 ^ j * dl F T * (Vv d (j + 1) - Vv d j + 1) =
      2 * D * Vv d (j + 1) - 2 * D * Vv d j + 2 * D := by rw [hD]; ring
  have e5 : D * R e = 2 * D * R (e - 1) + 2 * D := by rw [hRe]; ring
  rw [e1] at hchain
  rw [e2] at hcardY
  rw [e3] at hsumW
  rw [e4]
  linarith

/-! ### (15) -/

lemma sum_sum_glue (T : Finset ι) (G : (ι → ℤˣ) → ℝ) :
    ∑ c, ∑ c', G (glue T c c') = 2 ^ Fintype.card ι * ∑ u, G u := by
  let σ : (ι → ℤˣ) × (ι → ℤˣ) ≃ (ι → ℤˣ) × (ι → ℤˣ) :=
    { toFun := fun p => (glue T p.1 p.2, glue T p.2 p.1)
      invFun := fun p => (glue T p.1 p.2, glue T p.2 p.1)
      left_inv := fun p => by
        ext i <;> by_cases hi : i ∈ T <;> simp [glue, hi]
      right_inv := fun p => by
        ext i <;> by_cases hi : i ∈ T <;> simp [glue, hi] }
  have h1 : ∑ c, ∑ c', G (glue T c c') = ∑ p : (ι → ℤˣ) × (ι → ℤˣ), G (σ p).1 := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [h1, σ.sum_comp (fun p => G p.1), Fintype.sum_prod_type, sum_comm]
  simp only [sum_const, card_univ, card_cube, nsmul_eq_mul, mul_sum]
  push_cast
  rfl

/-- Restriction monotonicity (6) for the restrictions `F_{T ∪ A}`. -/
lemma sum_weight_sect_le (F : (ι → ℤˣ) → ℤˣ) (T A : Finset ι) {a : ι} (ha : a ∉ A) :
    ∑ c, weight (toReal (sect F T c)) a ≤ ∑ u, weight (toReal (sect F (T ∪ A) u)) a := by
  have h1 : ∀ c, weight (toReal (sect F T c)) a * 2 ^ Fintype.card ι ≤
      ∑ c', weight (toReal (sect F (T ∪ A) (glue T c c'))) a := fun c => by
    have := weight_le_avg_restrict (toReal (sect F T c)) A ha
    convert this using 3 with c'
    rw [← sect_sect]
    rfl
  have h3 := sum_le_sum fun c (_ : c ∈ univ) => h1 c
  rw [sum_sum_glue T (fun u => weight (toReal (sect F (T ∪ A) u)) a), ← sum_mul] at h3
  nlinarith [two_pow_card_pos (ι := ι)]

lemma potential_eq_sum (g : (ι → ℤˣ) → ℤˣ) {Y : Finset ι} (hY : relSet g ⊆ Y) :
    potential (toReal g) = ∑ a ∈ Y, weight (toReal g) a := by
  rw [potential]
  refine (sum_subset (subset_univ Y) fun a _ haY => weight_toReal_of_notMem ?_).symm
  exact fun h => haY (hY h)

/-- The bound on one restriction behind (15). -/
lemma per_restriction_bound {e : ℕ} (he : 2 ≤ e) {F : (ι → ℤˣ) → ℤˣ} {T I L L0 : Finset ι}
    (hL : ∀ U : Finset ι, U.card = e → (∃ c, fourier (toReal (sect F T c)) U ≠ 0) →
      U ⊆ Yset F T → Disjoint U I → U ⊆ L)
    (hL0c : (L0.card : ℝ) ≤ R e - 5) (c : ι → ℤˣ)
    (hg : DegLE (toReal (sect F T c)) e) :
    2 ^ e * (potential (toReal (sect F (T ∪ I) c)) -
      2 / 5 * ∑ a ∈ L \ L0, weight (toReal (sect F (T ∪ I) c)) a) ≤
      (R e - 2) * ncI (toReal (sect F T c)) := by
  set g := sect F T c with hgdef
  set H := sect F (T ∪ I) c with hHdef
  have hHg : H = sect g I c := sect_union F T I c
  have hH : DegLE (toReal H) e := by rw [hHg]; exact degLE_sect_of_degLE hg I c
  have hRe5 : (5 : ℝ) ≤ R e := by
    have := (L0.card).cast_nonneg (α := ℝ)
    linarith
  have hsum0 : 0 ≤ ∑ a ∈ L \ L0, weight (toReal H) a := sum_nonneg fun a _ => weight_nonneg _ _
  rcases (relSet H).eq_empty_or_nonempty with h0 | ⟨y0, hy0⟩
  · have hpot : potential (toReal H) = 0 := by
      rw [potential_eq_sum H (Y := ∅) (by rw [h0]), sum_empty]
    have hw : ∑ a ∈ L \ L0, weight (toReal H) a = 0 :=
      sum_eq_zero fun a _ => weight_toReal_of_notMem (by rw [h0]; exact notMem_empty a)
    rw [hpot, hw]
    have := ncI_nonneg (toReal g)
    nlinarith
  have hncI : ncI (toReal g) = 1 :=
    ncI_toReal_of_mem (relSet_sect_subset_self g I c (hHg ▸ hy0))
  rw [hncI, mul_one]
  by_cases hlow : ∃ y ∈ relSet H, localDeg (toReal H) y < e
  · obtain ⟨y, hy, hly⟩ := hlow
    have := two_unit_gap H he hH hy hly
    nlinarith [pow_pos (two_pos (α := ℝ)) e]
  push Not at hlow
  have hall : ∀ y ∈ relSet H, localDeg (toReal H) y = e := fun y hy =>
    le_antisymm (localDeg_le_of_degLE hH y) (hlow y hy)
  have hpot : (2 : ℝ) ^ e * potential (toReal H) = (relSet H).card := by
    rw [← spot_eq_mul_potential hH, spot_eq_card_relSet H hall]
  have hRL : relSet H ⊆ L := by
    intro y hy
    obtain ⟨U, hyU, hU, hUc⟩ := exists_localDeg_eq ((occurs_toReal_iff H y).mpr hy)
    rw [hall y hy] at hUc
    have hUH : U ⊆ relSet H := fun a ha => mem_relSet_of_fourier hU ha
    have hUY' : U ⊆ Yset F (T ∪ I) := hUH.trans (relSet_sect_subset F (T ∪ I) c)
    have hUI : Disjoint U I := by
      rw [disjoint_left]
      intro a haU haI
      have := hUY' haU
      simp only [Yset, mem_sdiff, mem_union] at this
      exact this.2 (Or.inr haI)
    have hUY : U ⊆ Yset F T := by
      intro a haU
      have := hUY' haU
      simp only [Yset, mem_sdiff, mem_union] at this ⊢
      exact ⟨this.1, fun h => this.2 (Or.inl h)⟩
    have hU' : fourier (toReal g) U ≠ 0 := by
      rwa [hHg, fourier_sect_top g hg I c hUc hUI] at hU
    exact hL U hUc ⟨c, hU'⟩ hUY hUI hyU
  have hw : (2 : ℝ) ^ e * ∑ a ∈ L \ L0, weight (toReal H) a = ((L \ L0) ∩ relSet H).card := by
    have : ∑ a ∈ L \ L0, weight (toReal H) a =
        ∑ a ∈ L \ L0, if a ∈ relSet H then (1 / 2 : ℝ) ^ e else 0 := by
      refine sum_congr rfl fun a _ => ?_
      split_ifs with ha
      · rw [weight_of_occurs ((occurs_toReal_iff H a).mpr ha), hall a ha]
      · exact weight_toReal_of_notMem ha
    rw [this, ← sum_filter, sum_const, filter_mem_eq_inter, nsmul_eq_mul, mul_left_comm,
      ← mul_pow]
    norm_num
  have hcardR : ((relSet H).card : ℝ) ≤ R e := by exact_mod_cast card_relSet_le_R H hH
  have hcap : ((relSet H).card : ℝ) ≤ ((L \ L0) ∩ relSet H).card + L0.card := by
    have : relSet H ⊆ ((L \ L0) ∩ relSet H) ∪ L0 := by
      intro y hy
      by_cases hy0 : y ∈ L0
      · exact mem_union_right _ hy0
      · exact mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hRL hy, hy0⟩, hy⟩)
    exact_mod_cast (card_le_card this).trans (card_union_le _ _)
  have : (2 : ℝ) ^ e * (potential (toReal H) - 2 / 5 * ∑ a ∈ L \ L0, weight (toReal H) a) =
      (relSet H).card - 2 / 5 * ((L \ L0) ∩ relSet H).card := by
    rw [← hpot, ← hw]
    ring
  rw [this]
  linarith

/-- **(15)**: `∑_{a ∈ L₀} (W_a - 1) ≤ 2^j δ V_j` for `L₀ ⊆ L` with `|L₀| ≤ R_e - 5`. -/
lemma step15 {k j e : ℕ} (hej : e + j = k + 1) (he : 3 ≤ e)
    {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Good (k + 1) j F T) (hM : 0 < Mx (k + 1) j)
    (hD : Dich (k + 1) e F T) {L0 : Finset ι} (hL0 : L0 ⊆ Lset (k + 1) e F T)
    (hL0c : (L0.card : ℝ) ≤ R e - 5) :
    ∑ a ∈ L0, (Wv (k + 1) F T a - 1) ≤ 2 ^ j * dl F T * Vv (k + 1) j := by
  set d := k + 1 with hd
  set I := Iset d F T with hI
  set L := Lset d e F T with hL
  have hadm : Adm d e F T := h.adm' hej
  have hIY : I ⊆ Yset F T := Iset_subset d F T
  have hLY : L ⊆ Yset F T := Lset_subset d e F T
  have hLI : Disjoint L I := disjoint_Lset_Iset d e F T
  have hW1 : ∀ a ∈ Yset F T, 1 ≤ Wv d F T a := fun a ha => one_le_Wv hadm ha
  set coef : ι → ℝ := fun a => (if a ∈ I then 0 else 1) - (if a ∈ L \ L0 then 2 / 5 else 0)
    with hcoef
  have hcoef0 : ∀ a, 0 ≤ coef a := by
    intro a
    simp only [hcoef]
    by_cases haL : a ∈ L \ L0
    · have haI : a ∉ I := disjoint_left.mp hLI (mem_sdiff.mp haL).1
      rw [ite_eq_right haI, ite_eq_left haL]
      norm_num
    · rw [ite_eq_right haL]
      split_ifs <;> norm_num
  -- the averaged bound behind (15)
  set H := fun u => sect F (T ∪ I) u with hH
  have hXW : ∀ a ∈ Yset F T, coef a * Wv d F T a ≤
      coef a * (2 ^ d * ((∑ u, weight (toReal (H u)) a) / 2 ^ Fintype.card ι)) := by
    intro a ha
    by_cases haI : a ∈ I
    · have haL : a ∉ L \ L0 := fun h' => disjoint_left.mp hLI (mem_sdiff.mp h').1 haI
      simp only [hcoef, ite_eq_left haI, ite_eq_right haL, sub_zero, zero_mul, le_refl]
    · refine mul_le_mul_of_nonneg_left ?_ (hcoef0 a)
      rw [Wv, avgW]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact div_le_div_of_nonneg_right (sum_weight_sect_le F T I haI) (by positivity)
  have hrow : ∀ u, ∑ a ∈ Yset F T, coef a * weight (toReal (H u)) a =
      potential (toReal (H u)) - 2 / 5 * ∑ a ∈ L \ L0, weight (toReal (H u)) a := by
    intro u
    have hR : relSet (H u) ⊆ Yset F T \ I := by
      intro a ha
      have := relSet_sect_subset F (T ∪ I) u ha
      simp only [Yset, mem_sdiff, mem_union] at this ⊢
      exact ⟨⟨this.1, fun h' => this.2 (Or.inl h')⟩, fun h' => this.2 (Or.inr h')⟩
    rw [potential_eq_sum (H u) hR]
    have h1 : ∑ a ∈ Yset F T \ I, weight (toReal (H u)) a =
        ∑ a ∈ Yset F T, (if a ∈ I then 0 else 1) * weight (toReal (H u)) a := by
      simp only [ite_mul, zero_mul, one_mul]
      rw [sum_ite, sum_const_zero, zero_add]
      congr 1
      ext a
      simp [mem_sdiff, mem_filter]
    have h2 : ∑ a ∈ L \ L0, weight (toReal (H u)) a =
        ∑ a ∈ Yset F T, (if a ∈ L \ L0 then 1 else 0) * weight (toReal (H u)) a := by
      simp only [ite_mul, one_mul, zero_mul]
      rw [← sum_filter]
      congr 1
      ext a
      simp only [mem_filter]
      exact ⟨fun h' => ⟨hLY (mem_sdiff.mp h').1, h'⟩, fun h' => h'.2⟩
    rw [h1, h2, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    simp only [hcoef]
    split_ifs <;> ring
  have hper : ∀ u, 2 ^ e * (potential (toReal (H u)) -
      2 / 5 * ∑ a ∈ L \ L0, weight (toReal (H u)) a) ≤ (R e - 2) * ncI (toReal (sect F T u)) :=
    fun u => per_restriction_bound (by omega) (fun U hUc ⟨c, hc⟩ hUY hUI => fun a haU =>
      mem_Lset.mpr ⟨U, ⟨hUY, hUc, c, hc⟩, hUI, haU⟩) hL0c u (hadm.2.2 u)
  have hkey : ∑ a ∈ Yset F T, coef a * Wv d F T a ≤ 2 ^ j * dl F T * (R e - 2) := by
    refine (sum_le_sum hXW).trans ?_
    have h2 : (2 : ℝ) ^ d = 2 ^ j * 2 ^ e := by rw [← pow_add]; congr 1; omega
    have hsum : ∑ a ∈ Yset F T, coef a * (2 ^ d * ((∑ u, weight (toReal (H u)) a) /
        2 ^ Fintype.card ι)) = 2 ^ j / 2 ^ Fintype.card ι * ∑ u, 2 ^ e *
          (potential (toReal (H u)) - 2 / 5 * ∑ a ∈ L \ L0, weight (toReal (H u)) a) := by
      have hr : ∀ u, 2 ^ e * (potential (toReal (H u)) -
          2 / 5 * ∑ a ∈ L \ L0, weight (toReal (H u)) a) =
          ∑ a ∈ Yset F T, 2 ^ e * (coef a * weight (toReal (H u)) a) := fun u => by
        rw [← hrow u, mul_sum]
      simp_rw [hr]
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [← mul_sum, ← mul_sum, h2]
      ring
    rw [hsum, dl]
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => hper u) (by positivity)).trans
      (le_of_eq ?_)
    rw [← mul_sum]
    ring
  have hpt : ∀ a ∈ Yset F T, 2 + 2 * (if a ∈ L0 then Wv d F T a - 1 else 0) ≤
      coef a * Wv d F T a + Wv d F T a := by
    intro a ha
    have hW := hW1 a ha
    simp only [hcoef]
    by_cases haI : a ∈ I
    · have haL : a ∉ L := fun h' => disjoint_left.mp hLI h' haI
      have haL0 : a ∉ L0 := fun h' => haL (hL0 h')
      have haLL : a ∉ L \ L0 := fun h' => haL (mem_sdiff.mp h').1
      rw [ite_eq_left haI, ite_eq_right haLL, ite_eq_right haL0]
      have := (mem_Iset.mp haI).2
      linarith
    · rw [ite_eq_right haI]
      by_cases haL0 : a ∈ L0
      · have haLL : a ∉ L \ L0 := fun h' => (mem_sdiff.mp h').2 haL0
        rw [ite_eq_right haLL, ite_eq_left haL0]
        linarith
      · rw [ite_eq_right haL0]
        by_cases haL : a ∈ L
        · rw [ite_eq_left (mem_sdiff.mpr ⟨haL, haL0⟩)]
          have := hD.five_fourths haL
          linarith
        · rw [ite_eq_right (fun h' => haL (mem_sdiff.mp h').1)]
          linarith
  have hsumW := sum_Wv_le hadm (by omega : e ≤ d)
  rw [show d - e = j by omega] at hsumW
  have hcardY := h.card_Y hM
  have hL0Y : L0 ⊆ Yset F T := hL0.trans hLY
  have hlhs : ∑ a ∈ Yset F T, (2 + 2 * (if a ∈ L0 then Wv d F T a - 1 else 0)) =
      2 * (Yset F T).card + 2 * ∑ a ∈ L0, (Wv d F T a - 1) := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_filter]
    rw [filter_mem_eq_inter, inter_eq_right.mpr hL0Y]
    ring
  have htot := sum_le_sum hpt
  rw [hlhs, sum_add_distrib] at htot
  rw [Vv, show d - j = e by omega]
  nlinarith

/-! ### Functions read through an injection of coordinates -/

section Pull

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- `y ↦ y ∘ e`. -/
def pull (e : ι → κ) (y : κ → ℤˣ) : ι → ℤˣ := fun i => y (e i)

lemma chi_pull (e : ι → κ) (he : Function.Injective e) (S : Finset ι) (y : κ → ℤˣ) :
    chi S (pull e y) = chi (S.map ⟨e, he⟩) y := by
  rw [chi, chi, prod_map]
  rfl

lemma fourier_pull_eq (e : ι → κ) (he : Function.Injective e) (ψ : (ι → ℤˣ) → ℝ)
    (U : Finset κ) :
    fourier (fun y => ψ (pull e y)) U =
      ∑ S ∈ univ.filter (fun S : Finset ι => S.map ⟨e, he⟩ = U), fourier ψ S :=
  fourier_eq_sum_of_eq univ (fourier ψ) (fun S => S.map ⟨e, he⟩) (fun y => by
    rw [fourier_expansion ψ (pull e y)]
    exact sum_congr rfl fun S _ => by rw [chi_pull e he]) U

lemma fourier_pull_map (e : ι → κ) (he : Function.Injective e) (ψ : (ι → ℤˣ) → ℝ)
    (S : Finset ι) : fourier (fun y => ψ (pull e y)) (S.map ⟨e, he⟩) = fourier ψ S := by
  rw [fourier_pull_eq e he]
  have : univ.filter (fun S' : Finset ι => S'.map ⟨e, he⟩ = S.map ⟨e, he⟩) = {S} := by
    ext S'
    simp [map_inj]
  rw [this, sum_singleton]

lemma exists_of_fourier_pull_ne_zero (e : ι → κ) (he : Function.Injective e)
    {ψ : (ι → ℤˣ) → ℝ} {U : Finset κ} (h : fourier (fun y => ψ (pull e y)) U ≠ 0) :
    ∃ S, S.map ⟨e, he⟩ = U ∧ fourier ψ S ≠ 0 := by
  rw [fourier_pull_eq e he] at h
  obtain ⟨S, hS, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨S, (mem_filter.mp hS).2, hne⟩

lemma degLE_pull (e : ι → κ) (he : Function.Injective e) {ψ : (ι → ℤˣ) → ℝ} {m : ℕ}
    (hψ : DegLE ψ m) : DegLE (fun y => ψ (pull e y)) m := by
  intro U hU
  by_contra hne
  obtain ⟨S, rfl, hS⟩ := exists_of_fourier_pull_ne_zero e he hne
  rw [card_map] at hU
  exact hS (hψ S hU)

lemma occurs_pull_iff (e : ι → κ) (he : Function.Injective e) (ψ : (ι → ℤˣ) → ℝ) (i : ι) :
    Occurs (fun y => ψ (pull e y)) (e i) ↔ Occurs ψ i := by
  constructor
  · rintro ⟨U, hiU, hU⟩
    obtain ⟨S, rfl, hS⟩ := exists_of_fourier_pull_ne_zero e he hU
    exact ⟨S, (mem_map' ⟨e, he⟩).mp hiU, hS⟩
  · rintro ⟨S, hiS, hS⟩
    exact ⟨S.map ⟨e, he⟩, (mem_map' ⟨e, he⟩).mpr hiS, by rwa [fourier_pull_map e he]⟩

lemma not_occurs_pull (e : ι → κ) (he : Function.Injective e) (ψ : (ι → ℤˣ) → ℝ) {k : κ}
    (hk : ∀ i, e i ≠ k) : ¬ Occurs (fun y => ψ (pull e y)) k := by
  rintro ⟨U, hkU, hU⟩
  obtain ⟨S, rfl, -⟩ := exists_of_fourier_pull_ne_zero e he hU
  obtain ⟨i, -, hi⟩ := mem_map.mp hkU
  exact hk i hi

lemma localDeg_pull (e : ι → κ) (he : Function.Injective e) (ψ : (ι → ℤˣ) → ℝ) (i : ι) :
    localDeg (fun y => ψ (pull e y)) (e i) = localDeg ψ i := by
  apply le_antisymm
  · refine localDeg_le fun U hiU hU => ?_
    obtain ⟨S, rfl, hS⟩ := exists_of_fourier_pull_ne_zero e he hU
    rw [card_map]
    exact le_localDeg ((mem_map' ⟨e, he⟩).mp hiU) hS
  · refine localDeg_le fun S hiS hS => ?_
    rw [← card_map ⟨e, he⟩]
    exact le_localDeg ((mem_map' ⟨e, he⟩).mpr hiS) (by rwa [fourier_pull_map e he])

lemma weight_toReal_pull (e : ι → κ) (he : Function.Injective e) (g : (ι → ℤˣ) → ℤˣ) (i : ι) :
    weight (toReal (fun y => g (pull e y))) (e i) = weight (toReal g) i := by
  show weight (fun y => toReal g (pull e y)) (e i) = weight (toReal g) i
  by_cases h : Occurs (toReal g) i
  · rw [weight_of_occurs ((occurs_pull_iff e he _ i).mpr h), weight_of_occurs h,
      localDeg_pull e he]
  · rw [weight_of_not_occurs (fun h' => h ((occurs_pull_iff e he _ i).mp h')),
      weight_of_not_occurs h]

lemma weight_toReal_pull_of_notMem (e : ι → κ) (he : Function.Injective e)
    (g : (ι → ℤˣ) → ℤˣ) {k : κ} (hk : ∀ i, e i ≠ k) :
    weight (toReal (fun y => g (pull e y))) k = 0 :=
  weight_of_not_occurs (not_occurs_pull e he (toReal g) hk)

lemma mem_relSet_pull (e : ι → κ) (he : Function.Injective e) (g : (ι → ℤˣ) → ℤˣ) (i : ι) :
    e i ∈ relSet (fun y => g (pull e y)) ↔ i ∈ relSet g := by
  rw [← occurs_toReal_iff, ← occurs_toReal_iff]
  exact occurs_pull_iff e he (toReal g) i

lemma notMem_relSet_pull (e : ι → κ) (he : Function.Injective e) (g : (ι → ℤˣ) → ℤˣ)
    {k : κ} (hk : ∀ i, e i ≠ k) : k ∉ relSet (fun y => g (pull e y)) := by
  rw [← occurs_toReal_iff]
  exact not_occurs_pull e he (toReal g) hk

lemma ncI_pull (e : ι → κ) (he : Function.Injective e) (g : (ι → ℤˣ) → ℤˣ) :
    ncI (toReal (fun y => g (pull e y))) = ncI (toReal g) := by
  rcases (relSet g).eq_empty_or_nonempty with h0 | ⟨i, hi⟩
  · rw [ncI_toReal_of_empty h0, ncI_toReal_of_empty]
    rw [eq_empty_iff_forall_notMem]
    intro k hk
    by_cases h : ∃ i, e i = k
    · obtain ⟨i, rfl⟩ := h
      rw [mem_relSet_pull e he, h0] at hk
      exact notMem_empty i hk
    · push Not at h
      exact notMem_relSet_pull e he g h hk
  · rw [ncI_toReal_of_mem hi, ncI_toReal_of_mem ((mem_relSet_pull e he g i).mpr hi)]

lemma degLE_toReal_pull (e : ι → κ) (he : Function.Injective e) {g : (ι → ℤˣ) → ℤˣ} {m : ℕ}
    (hg : DegLE (toReal g) m) : DegLE (toReal (fun y => g (pull e y))) m :=
  degLE_pull e he hg

end Pull

/-! ### The construction of (7) with the indices of `T` fixed -/

/-- The fixed indices of the construction: `T` and the copies of `T ∩ V`. -/
def dblT (T V : Finset ι) : Finset (ι ⊕ V) := T.disjSum (T.subtype (· ∈ V))

lemma inl_mem_dblT {T V : Finset ι} {i : ι} : (Sum.inl i : ι ⊕ V) ∈ dblT T V ↔ i ∈ T := by
  simp [dblT]

lemma inr_mem_dblT {T V : Finset ι} {v : V} :
    (Sum.inr v : ι ⊕ V) ∈ dblT T V ↔ (v : ι) ∈ T := by
  simp [dblT]

lemma glue_dblT_inl {T V : Finset ι} (w y : ι ⊕ V → ℤˣ) (i : ι) :
    glue (dblT T V) w y (Sum.inl i) = glue T (pull Sum.inl w) (pull Sum.inl y) i := by
  simp only [glue, pull, inl_mem_dblT]

lemma neg_units_eq_iff_ne (u s : ℤˣ) : -u = s ↔ u ≠ s := by
  rw [Int.units_ne_iff_eq_neg, neg_eq_iff_eq_neg]

lemma dblIdx_of_mem {V : Finset ι} {i : ι} (hi : i ∈ V) : dblIdx V i = Sum.inr ⟨i, hi⟩ := by
  rw [dblIdx_apply, dite_eq_left hi]

lemma dblIdx_of_notMem {V : Finset ι} {i : ι} (hi : i ∉ V) : dblIdx V i = Sum.inl i := by
  rw [dblIdx_apply, dite_eq_right hi]

lemma dblIdx_ne_inl {V : Finset ι} {i : ι} (hi : i ∈ V) (i' : ι) :
    dblIdx V i' ≠ Sum.inl i := by
  by_cases hi' : i' ∈ V
  · rw [dblIdx_of_mem hi']
    exact Sum.inr_ne_inl
  · rw [dblIdx_of_notMem hi']
    intro h
    exact hi' (Sum.inl_injective h ▸ hi)

section DblSect

variable (F : (ι → ℤˣ) → ℤˣ) {p q : ι} {s : ℤˣ} {T V : Finset ι}

lemma sect_dbl_of_eq (hp : p ∈ T) (hq : q ∈ T) {w : ι ⊕ V → ℤˣ}
    (hw : w (Sum.inl p) * w (Sum.inl q) = s) :
    sect (dbl p q s V F) (dblT T V) w = fun y => sect F T (pull Sum.inl w) (pull Sum.inl y) := by
  funext y
  have hside : glue (dblT T V) w y (Sum.inl p) * glue (dblT T V) w y (Sum.inl q) = s := by
    rw [glue_dblT_inl, glue_dblT_inl]
    simpa [glue, pull, hp, hq] using hw
  simp only [sect]
  rw [dbl_of_mul_eq F hside]
  congr 1
  funext i
  exact glue_dblT_inl w y i

lemma otherPt_glue_dblT (hp : p ∈ T) (w y : ι ⊕ V → ℤˣ) :
    otherPt p V (glue (dblT T V) w y) = glue T (otherPt p V w) (pull (dblIdx V) y) := by
  funext i
  by_cases hiV : i ∈ V
  · rw [otherPt_of_mem p _ hiV]
    by_cases hiT : i ∈ T
    · simp [glue, inr_mem_dblT, hiT, otherPt_of_mem p w hiV]
    · simp [glue, inr_mem_dblT, hiT, pull, dblIdx_of_mem hiV]
  · by_cases hip : i = p
    · subst hip
      rw [otherPt_self hiV]
      simp [glue, inl_mem_dblT, hp, otherPt_self hiV]
    · rw [otherPt_of_notMem _ hiV hip]
      by_cases hiT : i ∈ T
      · simp [glue, inl_mem_dblT, hiT, otherPt_of_notMem w hiV hip]
      · simp [glue, inl_mem_dblT, hiT, pull, dblIdx_of_notMem hiV]

lemma sect_dbl_of_ne (hp : p ∈ T) (hq : q ∈ T) {w : ι ⊕ V → ℤˣ}
    (hw : w (Sum.inl p) * w (Sum.inl q) ≠ s) :
    sect (dbl p q s V F) (dblT T V) w =
      fun y => sect F T (otherPt p V w) (pull (dblIdx V) y) := by
  funext y
  have hside : glue (dblT T V) w y (Sum.inl p) * glue (dblT T V) w y (Sum.inl q) ≠ s := by
    rw [glue_dblT_inl, glue_dblT_inl]
    simpa [glue, pull, hp, hq] using hw
  simp only [sect]
  rw [dbl_of_mul_ne F hside, otherPt_glue_dblT hp]

lemma sum_sect_dbl (hpq : p ≠ q) (hp : p ∈ T) (hq : q ∈ T) (hpV : p ∉ V) (hqV : q ∉ V)
    (Φ : ((ι ⊕ V → ℤˣ) → ℤˣ) → ℝ) :
    ∑ w, Φ (sect (dbl p q s V F) (dblT T V) w) =
      2 ^ V.card * ∑ x : ι → ℤˣ, if x p * x q = s then
        Φ (fun y => sect F T x (pull Sum.inl y)) + Φ (fun y => sect F T x (pull (dblIdx V) y))
      else 0 := by
  have h1 : ∀ w : ι ⊕ V → ℤˣ, Φ (sect (dbl p q s V F) (dblT T V) w) =
      (if w (Sum.inl p) * w (Sum.inl q) = s then
        Φ (fun y => sect F T (pull Sum.inl w) (pull Sum.inl y)) else 0) +
      (if w (Sum.inl p) * w (Sum.inl q) = s then 0 else
        Φ (fun y => sect F T (otherPt p V w) (pull (dblIdx V) y))) := by
    intro w
    by_cases hw : w (Sum.inl p) * w (Sum.inl q) = s
    · rw [sect_dbl_of_eq F hp hq hw, ite_eq_left hw, ite_eq_left hw, add_zero]
    · rw [sect_dbl_of_ne F hp hq hw, ite_eq_right hw, ite_eq_right hw, zero_add]
  have h2 : ∑ w : ι ⊕ V → ℤˣ, (if w (Sum.inl p) * w (Sum.inl q) = s then
      Φ (fun y => sect F T (pull Sum.inl w) (pull Sum.inl y)) else 0) =
      2 ^ V.card * ∑ x : ι → ℤˣ, (if x p * x q = s then
        Φ (fun y => sect F T x (pull Sum.inl y)) else 0) :=
    sum_comp_inl_eq V (fun x => if x p * x q = s then
      Φ (fun y => sect F T x (pull Sum.inl y)) else 0)
  have h3 : ∑ w : ι ⊕ V → ℤˣ, (if w (Sum.inl p) * w (Sum.inl q) = s then 0 else
      Φ (fun y => sect F T (otherPt p V w) (pull (dblIdx V) y))) =
      ∑ w : ι ⊕ V → ℤˣ, (if w (Sum.inl p) * w (Sum.inl q) = s then
        Φ (fun y => sect F T (pull Sum.inl w) (pull (dblIdx V) y)) else 0) := by
    refine (sum_otherPt_eq hpq hpV hqV (fun u x => if u = s then 0 else
      Φ (fun y => sect F T x (pull (dblIdx V) y)))).trans ?_
    refine sum_congr rfl fun w _ => ?_
    by_cases hw : w (Sum.inl p) * w (Sum.inl q) = s
    · have : -(w (Sum.inl p) * w (Sum.inl q)) ≠ s := by
        rw [Ne, neg_units_eq_iff_ne, not_not]
        exact hw
      show (if -(w (Sum.inl p) * w (Sum.inl q)) = s then 0 else _) = _
      rw [ite_eq_right this, ite_eq_left hw]
      rfl
    · have : -(w (Sum.inl p) * w (Sum.inl q)) = s := (neg_units_eq_iff_ne _ _).mpr hw
      show (if -(w (Sum.inl p) * w (Sum.inl q)) = s then 0 else _) = _
      rw [ite_eq_left this, ite_eq_right hw]
  have h4 : ∑ w : ι ⊕ V → ℤˣ, (if w (Sum.inl p) * w (Sum.inl q) = s then
      Φ (fun y => sect F T (pull Sum.inl w) (pull (dblIdx V) y)) else 0) =
      2 ^ V.card * ∑ x : ι → ℤˣ, (if x p * x q = s then
        Φ (fun y => sect F T x (pull (dblIdx V) y)) else 0) :=
    sum_comp_inl_eq V (fun x => if x p * x q = s then
      Φ (fun y => sect F T x (pull (dblIdx V) y)) else 0)
  rw [sum_congr rfl fun w _ => h1 w, sum_add_distrib, h2, h3, h4, ← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

end DblSect

/-! ### Sides of an equation `x_p x_q = s` among the fixed indices -/

lemma mem_Yset_iff {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} {a : ι} :
    a ∈ Yset F T ↔ ∃ c, a ∈ relSet (sect F T c) := by
  constructor
  · intro ha
    obtain ⟨haR, haT⟩ := mem_sdiff.mp ha
    obtain ⟨x, hx⟩ := mem_relSet.mp haR
    exact ⟨x, mem_relSet_sect_self haT hx⟩
  · rintro ⟨c, hc⟩
    exact relSet_sect_subset F T c hc

open Classical in
/-- The indices relevant in some restriction on the side `x_p x_q = s`. -/
noncomputable def Zs (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (p q : ι) (s : ℤˣ) : Finset ι :=
  univ.filter fun i => ∃ x : ι → ℤˣ, x p * x q = s ∧ i ∈ relSet (sect F T x)

open Classical in
lemma mem_Zs {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} {p q : ι} {s : ℤˣ} {i : ι} :
    i ∈ Zs F T p q s ↔ ∃ x : ι → ℤˣ, x p * x q = s ∧ i ∈ relSet (sect F T x) := by
  unfold Zs
  rw [mem_filter]
  exact and_iff_right (mem_univ i)

lemma Zs_subset (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (p q : ι) (s : ℤˣ) :
    Zs F T p q s ⊆ Yset F T := fun i hi => by
  obtain ⟨x, -, hx⟩ := mem_Zs.mp hi
  exact relSet_sect_subset F T x hx

lemma Yset_eq_union (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (p q : ι) :
    Yset F T = Zs F T p q 1 ∪ Zs F T p q (-1) := by
  ext i
  rw [mem_union, mem_Yset_iff, mem_Zs, mem_Zs]
  constructor
  · rintro ⟨c, hc⟩
    rcases Int.units_eq_one_or (c p * c q) with h | h
    · exact Or.inl ⟨c, h, hc⟩
    · exact Or.inr ⟨c, h, hc⟩
  · rintro (⟨c, -, hc⟩ | ⟨c, -, hc⟩) <;> exact ⟨c, hc⟩

lemma mem_relSet_onSide_iff {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} {p q : ι} (hpq : p ≠ q)
    (hp : p ∈ T) (hq : q ∈ T) (s : ℤˣ) {i : ι} (hiT : i ∉ T) :
    i ∈ relSet (onSide p q s F) ↔ i ∈ Zs F T p q s := by
  have hip : i ≠ p := fun h => hiT (h ▸ hp)
  have hiq : i ≠ q := fun h => hiT (h ▸ hq)
  rw [mem_relSet, isRel_onSide_iff F hpq s hip hiq, mem_Zs]
  constructor
  · rintro ⟨x, hx, hne⟩
    exact ⟨x, hx, mem_relSet_sect_self hiT hne⟩
  · rintro ⟨x, hx, hrel⟩
    obtain ⟨-, z, hz⟩ := mem_relSet_sect_iff.mp hrel
    refine ⟨glue T x z, ?_, hz⟩
    simpa [glue, hp, hq] using hx

lemma mem_onlyOn_iff {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} {p q : ι} (hpq : p ≠ q) (hp : p ∈ T)
    (hq : q ∈ T) (s : ℤˣ) {i : ι} (hiT : i ∉ T) :
    i ∈ onlyOn F p q s ↔ i ∈ Zs F T p q s ∧ i ∉ Zs F T p q (-s) := by
  have hip : i ≠ p := fun h => hiT (h ▸ hp)
  have hiq : i ≠ q := fun h => hiT (h ▸ hq)
  rw [← mem_relSet_onSide_iff hpq hp hq s hiT, ← mem_relSet_onSide_iff hpq hp hq (-s) hiT]
  simp [onlyOn, hip, hiq]

lemma notMem_Zs_of_mem {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} {p q : ι} {s : ℤˣ} {i : ι}
    (hi : i ∈ T) : i ∉ Zs F T p q s := fun h =>
  (mem_sdiff.mp (Zs_subset F T p q s h)).2 hi

/-- `h_s(a)`: the average weight of `a` in the restrictions on the side `x_p x_q = s`. -/
noncomputable def hside (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (p q : ι) (s : ℤˣ) (a : ι) : ℝ :=
  (∑ x : ι → ℤˣ, if x p * x q = s then weight (toReal (sect F T x)) a else 0) /
    2 ^ Fintype.card ι

lemma hside_nonneg (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (p q : ι) (s : ℤˣ) (a : ι) :
    0 ≤ hside F T p q s a :=
  div_nonneg (sum_nonneg fun x _ => by split_ifs <;> simp [weight_nonneg]) (by positivity)

lemma hside_eq_zero {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} {p q : ι} {s : ℤˣ} {a : ι}
    (ha : a ∉ Zs F T p q s) : hside F T p q s a = 0 := by
  rw [hside]
  refine div_eq_zero_iff.mpr (Or.inl (sum_eq_zero fun x _ => ?_))
  split_ifs with hx
  · exact weight_toReal_of_notMem fun h => ha (mem_Zs.mpr ⟨x, hx, h⟩)
  · rfl

lemma ite_side_split (u : ℤˣ) (A : ℝ) :
    A = (if u = 1 then A else 0) + (if u = -1 then A else 0) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [ite_eq_left rfl, ite_eq_right (units_ne_neg_self 1), add_zero]
  · rw [ite_eq_right (neg_units_ne_self 1), ite_eq_left rfl, zero_add]

lemma avgW_eq_hside (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (p q : ι) (a : ι) :
    avgW F T a = hside F T p q 1 a + hside F T p q (-1) a := by
  rw [avgW, hside, hside, ← add_div, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun x _ => ite_side_split _ _

lemma dl_eq_sides (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (p q : ι) :
    dl F T = (∑ x : ι → ℤˣ, if x p * x q = 1 then ncI (toReal (sect F T x)) else 0) /
        2 ^ Fintype.card ι +
      (∑ x : ι → ℤˣ, if x p * x q = -1 then ncI (toReal (sect F T x)) else 0) /
        2 ^ Fintype.card ι := by
  rw [dl, ← add_div, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun x _ => ite_side_split _ _

section DblData

variable (F : (ι → ℤˣ) → ℤˣ) {p q : ι} {s : ℤˣ} {T V : Finset ι}

lemma Yset_dbl (hpq : p ≠ q) (hp : p ∈ T) (hq : q ∈ T) (hpV : p ∉ V) (hqV : q ∉ V) :
    Yset (dbl p q s V F) (dblT T V) =
      (Zs F T p q s).disjSum ((Zs F T p q s).subtype (· ∈ V)) := by
  ext k
  rw [mem_Yset_iff]
  rcases k with i | v
  · rw [inl_mem_disjSum, mem_Zs]
    constructor
    · rintro ⟨w, hw⟩
      by_cases hs : w (Sum.inl p) * w (Sum.inl q) = s
      · rw [sect_dbl_of_eq F hp hq hs] at hw
        exact ⟨pull Sum.inl w, hs, (mem_relSet_pull Sum.inl Sum.inl_injective _ i).mp hw⟩
      · rw [sect_dbl_of_ne F hp hq hs] at hw
        by_cases hiV : i ∈ V
        · exact absurd hw (notMem_relSet_pull (dblIdx V) (dblIdx V).injective _
            (dblIdx_ne_inl hiV))
        · rw [← dblIdx_of_notMem hiV] at hw
          refine ⟨otherPt p V w, ?_, (mem_relSet_pull (dblIdx V) (dblIdx V).injective _ i).mp hw⟩
          rw [otherPt_mul_otherPt hpq hpV hqV]
          exact (neg_units_eq_iff_ne _ _).mpr hs
    · rintro ⟨x, hx, hrel⟩
      refine ⟨Sum.elim x fun _ => 1, ?_⟩
      have hs : (Sum.elim x fun _ => 1 : ι ⊕ V → ℤˣ) (Sum.inl p) *
          (Sum.elim x fun _ => 1 : ι ⊕ V → ℤˣ) (Sum.inl q) = s := hx
      rw [sect_dbl_of_eq F hp hq hs]
      exact (mem_relSet_pull Sum.inl Sum.inl_injective (sect F T x) i).mpr hrel
  · rw [inr_mem_disjSum, mem_subtype, mem_Zs]
    constructor
    · rintro ⟨w, hw⟩
      by_cases hs : w (Sum.inl p) * w (Sum.inl q) = s
      · rw [sect_dbl_of_eq F hp hq hs] at hw
        exact absurd hw (notMem_relSet_pull Sum.inl Sum.inl_injective _
          fun i h => Sum.inl_ne_inr h)
      · rw [sect_dbl_of_ne F hp hq hs] at hw
        have hv : dblIdx V v = Sum.inr v := dblIdx_of_mem v.2
        rw [← hv] at hw
        refine ⟨otherPt p V w, ?_, (mem_relSet_pull (dblIdx V) (dblIdx V).injective _ v).mp hw⟩
        rw [otherPt_mul_otherPt hpq hpV hqV]
        exact (neg_units_eq_iff_ne _ _).mpr hs
    · rintro ⟨x, hx, hrel⟩
      refine ⟨Sum.elim (Function.update x p (-x p)) fun k => x k, ?_⟩
      have hs : (Sum.elim (Function.update x p (-x p)) fun k => x k : ι ⊕ V → ℤˣ) (Sum.inl p) *
          (Sum.elim (Function.update x p (-x p)) fun k => x k : ι ⊕ V → ℤˣ) (Sum.inl q) ≠ s := by
        rw [Sum.elim_inl, Sum.elim_inl, Function.update_self, Function.update_of_ne hpq.symm,
          neg_mul, hx]
        exact neg_units_ne_self s
      rw [sect_dbl_of_ne F hp hq hs, otherPt_elim hpV]
      have hv : dblIdx V v = Sum.inr v := dblIdx_of_mem v.2
      rw [← hv]
      exact (mem_relSet_pull (dblIdx V) (dblIdx V).injective (sect F T x) v).mpr hrel

lemma avgW_dbl (hpq : p ≠ q) (hp : p ∈ T) (hq : q ∈ T) (hpV : p ∉ V) (hqV : q ∉ V)
    (k : ι ⊕ V) :
    avgW (dbl p q s V F) (dblT T V) k =
      (∑ x : ι → ℤˣ, if x p * x q = s then
        weight (toReal (fun y => sect F T x (pull Sum.inl y))) k +
          weight (toReal (fun y => sect F T x (pull (dblIdx V) y))) k else 0) /
        2 ^ Fintype.card ι := by
  rw [avgW, sum_sect_dbl F hpq hp hq hpV hqV (fun g => weight (toReal g) k), Fintype.card_sum,
    Fintype.card_coe, pow_add]
  field_simp

lemma avgW_dbl_inl (hpq : p ≠ q) (hp : p ∈ T) (hq : q ∈ T) (hpV : p ∉ V) (hqV : q ∉ V)
    (i : ι) :
    avgW (dbl p q s V F) (dblT T V) (Sum.inl i) =
      (if i ∈ V then 1 else 2) * hside F T p q s i := by
  rw [avgW_dbl F hpq hp hq hpV hqV, hside, mul_div_assoc', mul_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  have h1 : weight (toReal (fun y : ι ⊕ V → ℤˣ => sect F T x (pull Sum.inl y))) (Sum.inl i) =
      weight (toReal (sect F T x)) i := weight_toReal_pull Sum.inl Sum.inl_injective _ i
  have h2 : weight (toReal (fun y => sect F T x (pull (dblIdx V) y))) (Sum.inl i) =
      if i ∈ V then 0 else weight (toReal (sect F T x)) i := by
    split_ifs with hiV
    · exact weight_toReal_pull_of_notMem (dblIdx V) (dblIdx V).injective _ (dblIdx_ne_inl hiV)
    · rw [← dblIdx_of_notMem hiV]
      exact weight_toReal_pull (dblIdx V) (dblIdx V).injective _ i
  rw [h1, h2]
  split_ifs <;> ring

lemma avgW_dbl_inr (hpq : p ≠ q) (hp : p ∈ T) (hq : q ∈ T) (hpV : p ∉ V) (hqV : q ∉ V)
    (v : V) :
    avgW (dbl p q s V F) (dblT T V) (Sum.inr v) = hside F T p q s v := by
  rw [avgW_dbl F hpq hp hq hpV hqV, hside]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  have h1 : weight (toReal (fun y : ι ⊕ V → ℤˣ => sect F T x (pull Sum.inl y))) (Sum.inr v) = 0 :=
    weight_toReal_pull_of_notMem Sum.inl Sum.inl_injective _ fun i h => Sum.inl_ne_inr h
  have h2 : weight (toReal (fun y => sect F T x (pull (dblIdx V) y))) (Sum.inr v) =
      weight (toReal (sect F T x)) v := by
    rw [← dblIdx_of_mem v.2]
    exact weight_toReal_pull (dblIdx V) (dblIdx V).injective _ v
  rw [h1, h2, zero_add]

lemma dl_dbl (hpq : p ≠ q) (hp : p ∈ T) (hq : q ∈ T) (hpV : p ∉ V) (hqV : q ∉ V) :
    dl (dbl p q s V F) (dblT T V) =
      2 * ((∑ x : ι → ℤˣ, if x p * x q = s then ncI (toReal (sect F T x)) else 0) /
        2 ^ Fintype.card ι) := by
  rw [dl, sum_sect_dbl F hpq hp hq hpV hqV (fun g => ncI (toReal g)), Fintype.card_sum,
    Fintype.card_coe, pow_add]
  have : ∀ x : ι → ℤˣ, (if x p * x q = s then
      ncI (toReal fun y => sect F T x (pull Sum.inl y)) +
        ncI (toReal fun y => sect F T x (pull (dblIdx V) y)) else 0) =
      2 * (if x p * x q = s then ncI (toReal (sect F T x)) else 0) := fun x => by
    rw [ncI_pull (Sum.inl : ι → ι ⊕ V) Sum.inl_injective,
      ncI_pull (dblIdx V) (dblIdx V).injective]
    split_ifs <;> ring
  rw [sum_congr rfl fun x _ => this x, ← mul_sum]
  field_simp

end DblData

lemma adm_dbl {d e : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Adm d e F T) {p q : ι}
    (hpq : p ≠ q) (hp : p ∈ T) (hq : q ∈ T) (s : ℤˣ) (hne : (onlyOn F p q s).Nonempty) :
    Adm d e (dbl p q s (onlyOn F p q s) F) (dblT T (onlyOn F p q s)) := by
  have hpV := notMem_onlyOn_left F p q s
  refine ⟨degLE_dbl F h.1 hpq s hpV (notMem_onlyOn_right F p q s) (disjoint_onlyOn F p q s),
    (isMax_dbl F ⟨h.1, h.2.1⟩ hpq s hne).2, fun w => ?_⟩
  by_cases hw : w (Sum.inl p) * w (Sum.inl q) = s
  · rw [sect_dbl_of_eq F hp hq hw]
    exact degLE_toReal_pull Sum.inl Sum.inl_injective (h.2.2 _)
  · rw [sect_dbl_of_ne F hp hq hw]
    exact degLE_toReal_pull (dblIdx _) (dblIdx _).injective (h.2.2 _)

/-! ### The balance of weights on the two sides of an equation -/

lemma notMem_of_mem_Zs {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} {p q : ι} {s : ℤˣ} {i : ι}
    (hi : i ∈ Zs F T p q s) : i ∉ T :=
  (mem_sdiff.mp (Zs_subset F T p q s hi)).2

lemma Qv_dbl {d : ℕ} (F : (ι → ℤˣ) → ℤˣ) {p q : ι} (hpq : p ≠ q) {s : ℤˣ} {T V : Finset ι}
    (hp : p ∈ T) (hq : q ∈ T) (hpV : p ∉ V) (hqV : q ∉ V) :
    Qv d (dbl p q s V F) (dblT T V) =
      ∑ i ∈ Zs F T p q s, (2 ^ d * ((if i ∈ V then 1 else 2) * hside F T p q s i)) ^ 2 +
      ∑ i ∈ (Zs F T p q s).filter (· ∈ V), (2 ^ d * hside F T p q s i) ^ 2 := by
  rw [Qv, Yset_dbl F hpq hp hq hpV hqV, sum_disjSum]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [Wv, avgW_dbl_inl F hpq hp hq hpV hqV]
  · rw [← sum_subtype_eq_sum_filter]
    refine sum_congr rfl fun v _ => ?_
    rw [Wv, avgW_dbl_inr F hpq hp hq hpV hqV]

lemma card_Yset_dbl (F : (ι → ℤˣ) → ℤˣ) {p q : ι} (hpq : p ≠ q) {s : ℤˣ} {T V : Finset ι}
    (hp : p ∈ T) (hq : q ∈ T) (hpV : p ∉ V) (hqV : q ∉ V) :
    (Yset (dbl p q s V F) (dblT T V)).card =
      (Zs F T p q s).card + ((Zs F T p q s).filter (· ∈ V)).card := by
  rw [Yset_dbl F hpq hp hq hpV hqV, card_disjSum, card_subtype]

lemma Qv_le_of_card {d j : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Good d j F T)
    {κ : Type} [Fintype κ] [DecidableEq κ] {G : (κ → ℤˣ) → ℤˣ} {U : Finset κ}
    (hadm : Adm d (d - j) G U) (hc : ((Yset G U).card : ℝ) = 2 ^ j * dl G U * Mx d j) :
    Qv d G U ≤ Qv d F T := by
  rcases (dl_nonneg G U).lt_or_eq with hpos | h0
  · refine h.qmax κ G U hadm ?_
    rw [ratio, hc, mul_div_cancel_left₀ _ (mul_pos (by positivity) hpos).ne']
  · rw [← h0, mul_zero, zero_mul, Nat.cast_eq_zero, card_eq_zero] at hc
    rw [Qv, hc, sum_empty]
    exact sum_nonneg fun a _ => sq_nonneg _

/-- If an index is relevant on only one side of `x_p x_q = σ`, the weights of the indices
relevant on both sides are balanced. -/
lemma balance {d j : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Good d j F T)
    (hM : 0 < Mx d j) {p q : ι} (hpq : p ≠ q) (hp : p ∈ T) (hq : q ∈ T) {σ : ℤˣ}
    (hV : (onlyOn F p q σ).Nonempty) {a : ι} (ha1 : a ∈ Zs F T p q 1)
    (ha2 : a ∈ Zs F T p q (-1)) :
    hside F T p q 1 a = hside F T p q (-1) a := by
  have hadm := h.adm
  have hmax : IsMax d F := ⟨hadm.1, hadm.2.1⟩
  have hcardV := card_onlyOn_eq F hmax hpq
  have hne : ∀ s : ℤˣ, (onlyOn F p q s).Nonempty := by
    intro s
    have h1 : 0 < (onlyOn F p q σ).card := card_pos.mpr hV
    rw [← card_pos]
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
      rcases Int.units_eq_one_or s with rfl | rfl <;> omega
  have hpV : ∀ s, p ∉ onlyOn F p q s := fun s => notMem_onlyOn_left F p q s
  have hqV : ∀ s, q ∉ onlyOn F p q s := fun s => notMem_onlyOn_right F p q s
  have hadmS : ∀ s, Adm d (d - j) (dbl p q s (onlyOn F p q s) F) (dblT T (onlyOn F p q s)) :=
    fun s => adm_dbl hadm hpq hp hq s (hne s)
  have hfilt : ∀ s : ℤˣ, (Zs F T p q s).filter (· ∈ onlyOn F p q s) =
      Zs F T p q s \ Zs F T p q (-s) := by
    intro s
    ext i
    rw [mem_filter, mem_sdiff]
    constructor
    · rintro ⟨hi, hiV⟩
      exact ⟨hi, ((mem_onlyOn_iff hpq hp hq s (notMem_of_mem_Zs hi)).mp hiV).2⟩
    · rintro ⟨hi, hi'⟩
      exact ⟨hi, (mem_onlyOn_iff hpq hp hq s (notMem_of_mem_Zs hi)).mpr ⟨hi, hi'⟩⟩
  have hcardS : ∀ s : ℤˣ,
      ((Yset (dbl p q s (onlyOn F p q s) F) (dblT T (onlyOn F p q s))).card : ℝ) =
        (Zs F T p q s).card + (Zs F T p q s \ Zs F T p q (-s)).card := by
    intro s
    rw [card_Yset_dbl F hpq hp hq (hpV s) (hqV s), hfilt s]
    push_cast
    ring
  have hsum : ((Yset (dbl p q 1 (onlyOn F p q 1) F) (dblT T (onlyOn F p q 1))).card : ℝ) +
      (Yset (dbl p q (-1) (onlyOn F p q (-1)) F) (dblT T (onlyOn F p q (-1)))).card =
        2 * (Yset F T).card := by
    rw [hcardS, hcardS, neg_neg, Yset_eq_union F T p q]
    have h1 := card_sdiff_add_card (Zs F T p q 1) (Zs F T p q (-1))
    have h2 := card_sdiff_add_card (Zs F T p q (-1)) (Zs F T p q 1)
    rw [union_comm] at h2
    have h1' : ((Zs F T p q 1 \ Zs F T p q (-1)).card : ℝ) + (Zs F T p q (-1)).card =
        (Zs F T p q 1 ∪ Zs F T p q (-1)).card := by exact_mod_cast h1
    have h2' : ((Zs F T p q (-1) \ Zs F T p q 1).card : ℝ) + (Zs F T p q 1).card =
        (Zs F T p q 1 ∪ Zs F T p q (-1)).card := by exact_mod_cast h2
    linarith
  have hdlS : ∀ s, dl (dbl p q s (onlyOn F p q s) F) (dblT T (onlyOn F p q s)) =
      2 * ((∑ x : ι → ℤˣ, if x p * x q = s then ncI (toReal (sect F T x)) else 0) /
        2 ^ Fintype.card ι) :=
    fun s => dl_dbl F hpq hp hq (hpV s) (hqV s)
  have hdl := dl_eq_sides F T p q
  have hYF := h.card_Y hM
  have hle : ∀ s, ((Yset (dbl p q s (onlyOn F p q s) F) (dblT T (onlyOn F p q s))).card : ℝ) ≤
      2 ^ j * dl (dbl p q s (onlyOn F p q s) F) (dblT T (onlyOn F p q s)) * Mx d j :=
    fun s => card_Y_le (hadmS s)
  have heq : ∀ s, ((Yset (dbl p q s (onlyOn F p q s) F) (dblT T (onlyOn F p q s))).card : ℝ) =
      2 ^ j * dl (dbl p q s (onlyOn F p q s) F) (dblT T (onlyOn F p q s)) * Mx d j := by
    have h1 := hle 1
    have h2 := hle (-1)
    rw [hdlS] at h1 h2
    rw [hdl] at hYF
    intro s
    rw [hdlS]
    rcases Int.units_eq_one_or s with rfl | rfl <;> linarith
  have hQle : ∀ s, Qv d (dbl p q s (onlyOn F p q s) F) (dblT T (onlyOn F p q s)) ≤ Qv d F T :=
    fun s => Qv_le_of_card h (hadmS s) (heq s)
  have hQS : ∀ s, Qv d (dbl p q s (onlyOn F p q s) F) (dblT T (onlyOn F p q s)) =
      ∑ i ∈ Yset F T, ((2 ^ d * ((if i ∈ onlyOn F p q s then 1 else 2) * hside F T p q s i)) ^ 2 +
        if i ∈ onlyOn F p q s then (2 ^ d * hside F T p q s i) ^ 2 else 0) := by
    intro s
    rw [Qv_dbl F hpq hp hq (hpV s) (hqV s), sum_add_distrib]
    congr 1
    · exact sum_subset (Zs_subset F T p q s) fun i _ hi => by rw [hside_eq_zero hi]; ring
    · rw [sum_filter]
      exact sum_subset (Zs_subset F T p q s) fun i _ hi => by simp [hside_eq_zero hi]
  have hQF : Qv d F T =
      ∑ i ∈ Yset F T, (2 ^ d * (hside F T p q 1 i + hside F T p q (-1) i)) ^ 2 := by
    rw [Qv]
    refine sum_congr rfl fun i _ => ?_
    rw [Wv, avgW_eq_hside F T p q]
  set t : ι → ℝ := fun i =>
    ((2 ^ d * ((if i ∈ onlyOn F p q 1 then 1 else 2) * hside F T p q 1 i)) ^ 2 +
      if i ∈ onlyOn F p q 1 then (2 ^ d * hside F T p q 1 i) ^ 2 else 0) +
    ((2 ^ d * ((if i ∈ onlyOn F p q (-1) then 1 else 2) * hside F T p q (-1) i)) ^ 2 +
      if i ∈ onlyOn F p q (-1) then (2 ^ d * hside F T p q (-1) i) ^ 2 else 0) -
    2 * (2 ^ d * (hside F T p q 1 i + hside F T p q (-1) i)) ^ 2 with ht
  have hsumt : ∑ i ∈ Yset F T, t i ≤ 0 := by
    have h1 := hQle 1
    have h2 := hQle (-1)
    rw [hQS, hQF] at h1 h2
    simp only [ht]
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum]
    linarith
  have hpt : ∀ i ∈ Yset F T, t i = if i ∈ Zs F T p q 1 ∧ i ∈ Zs F T p q (-1) then
      2 * (2 ^ d) ^ 2 * (hside F T p q 1 i - hside F T p q (-1) i) ^ 2 else 0 := by
    intro i hi
    have hiT := (mem_sdiff.mp hi).2
    have hV1 := mem_onlyOn_iff (F := F) hpq hp hq 1 hiT
    have hV2 := mem_onlyOn_iff (F := F) hpq hp hq (-1) hiT
    rw [neg_neg] at hV2
    simp only [ht]
    by_cases h1 : i ∈ Zs F T p q 1 <;> by_cases h2 : i ∈ Zs F T p q (-1)
    · have n1 : i ∉ onlyOn F p q 1 := fun h' => (hV1.mp h').2 h2
      have n2 : i ∉ onlyOn F p q (-1) := fun h' => (hV2.mp h').2 h1
      simp only [n1, n2, h1, h2, and_self, ↓reduceIte]
      ring
    · have m1 : i ∈ onlyOn F p q 1 := hV1.mpr ⟨h1, h2⟩
      have n2 : i ∉ onlyOn F p q (-1) := fun h' => h2 (hV2.mp h').1
      simp only [m1, n2, h1, h2, and_false, ↓reduceIte]
      rw [hside_eq_zero h2]
      ring
    · have n1 : i ∉ onlyOn F p q 1 := fun h' => h1 (hV1.mp h').1
      have m2 : i ∈ onlyOn F p q (-1) := hV2.mpr ⟨h2, h1⟩
      simp only [n1, m2, h1, h2, false_and, ↓reduceIte]
      rw [hside_eq_zero h1]
      ring
    · have n1 : i ∉ onlyOn F p q 1 := fun h' => h1 (hV1.mp h').1
      have n2 : i ∉ onlyOn F p q (-1) := fun h' => h2 (hV2.mp h').1
      simp only [n1, n2, h1, h2, and_false, ↓reduceIte]
      rw [hside_eq_zero h1, hside_eq_zero h2]
      ring
  have ht0 : ∀ i ∈ Yset F T, 0 ≤ t i := fun i hi => by
    rw [hpt i hi]
    split_ifs <;> positivity
  have hzero := (sum_eq_zero_iff_of_nonneg ht0).mp (le_antisymm hsumt (sum_nonneg ht0)) a
    (Zs_subset F T p q 1 ha1)
  rw [hpt a (Zs_subset F T p q 1 ha1), ite_eq_left ⟨ha1, ha2⟩] at hzero
  have hD : (0 : ℝ) < 2 * (2 ^ d) ^ 2 := by positivity
  have := (mul_eq_zero.mp hzero).resolve_left hD.ne'
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  linarith

/-! ### The coefficient of a top term as a function of the fixed signs -/

/-- `a_S(ε)`: the coefficient of `x^S` in the restriction `F_ε`. -/
noncomputable def coefFn (F : (ι → ℤˣ) → ℤˣ) (T S : Finset ι) (c : ι → ℤˣ) : ℝ :=
  fourier (toReal (sect F T c)) S

lemma coefFn_eq_sum (F : (ι → ℤˣ) → ℤˣ) {T S : Finset ι} (hST : Disjoint S T) (c : ι → ℤˣ) :
    coefFn F T S c =
      ∑ W : Finset ι, (if W ⊆ T then fourier (toReal F) (S ∪ W) else 0) * chi W c := by
  rw [coefFn, toReal_sect, fourier_comp_glue]
  simp_rw [ite_mul, zero_mul]
  rw [← sum_filter]
  refine sum_nbij' (fun U => U ∩ T) (fun W => S ∪ W) (fun U _ => ?_) (fun W hW => ?_)
    (fun U hU => ?_) (fun W hW => ?_) (fun U hU => ?_)
  · simp [inter_subset_right]
  · simp only [mem_filter, mem_univ, true_and] at hW ⊢
    rw [union_sdiff_distrib, sdiff_eq_self_of_disjoint hST, sdiff_eq_empty_iff_subset.mpr hW,
      union_empty]
  · simp only [mem_filter, mem_univ, true_and] at hU
    rw [← hU, sdiff_union_inter]
  · simp only [mem_filter, mem_univ, true_and] at hW
    rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp hST, empty_union,
      inter_eq_left.mpr hW]
  · simp only [mem_filter, mem_univ, true_and] at hU
    rw [← hU, sdiff_union_inter]

lemma fourier_coefFn (F : (ι → ℤˣ) → ℤˣ) {T S : Finset ι} (hST : Disjoint S T) (W : Finset ι) :
    fourier (coefFn F T S) W = if W ⊆ T then fourier (toReal F) (S ∪ W) else 0 :=
  fourier_of_eq_sum (c := fun W => if W ⊆ T then fourier (toReal F) (S ∪ W) else 0)
    (coefFn_eq_sum F hST) W

lemma degLE_coefFn {d e j : ℕ} {F : (ι → ℤˣ) → ℤˣ} (hF : DegLE (toReal F) d) {T S : Finset ι}
    (hST : Disjoint S T) (hS : S.card = e) (hej : e + j = d) : DegLE (coefFn F T S) j := by
  intro W hW
  rw [fourier_coefFn F hST]
  split_ifs with hWT
  · refine hF _ ?_
    rw [card_union_of_disjoint (disjoint_of_subset_right hWT hST)]
    omega
  · rfl

lemma chi_antipode (W : Finset ι) (x : ι → ℤˣ) :
    chi W (fun i => -x i) = (-1) ^ W.card * chi W x := by
  have h : ∀ i, sgn (-x i) = -1 * sgn (x i) := fun i => by rw [sgn_neg]; ring
  rw [chi, chi]
  simp_rw [h]
  rw [prod_mul_distrib, prod_const]

lemma coefFn_neg {d e j : ℕ} {F : (ι → ℤˣ) → ℤˣ} (hF : IsMax d F) {T S : Finset ι}
    (hST : Disjoint S T) (hS : S.card = e) (hej : e + j = d) (x : ι → ℤˣ) :
    coefFn F T S (fun i => -x i) = (-1) ^ j * coefFn F T S x := by
  rw [coefFn_eq_sum F hST, coefFn_eq_sum F hST, mul_sum]
  refine sum_congr rfl fun W _ => ?_
  rw [chi_antipode]
  split_ifs with hWT
  · by_cases h0 : fourier (toReal F) (S ∪ W) = 0
    · rw [h0]
      ring
    · have hpar := parity_of_maximizer hF.1 hF.2 h0
      rw [card_union_of_disjoint (disjoint_of_subset_right hWT hST)] at hpar
      have : (-1 : ℝ) ^ W.card = (-1) ^ j := by
        rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := j)]
        congr 1
        omega
      rw [this]
      ring
  · ring

lemma coefFn_congr (F : (ι → ℤˣ) → ℤˣ) (T S : Finset ι) {x y : ι → ℤˣ}
    (h : ∀ i ∈ T, x i = y i) : coefFn F T S x = coefFn F T S y := by
  rw [coefFn, coefFn, sect_eq_of_eqOn F T fun i hi => h i (mem_inter.mp hi).1]

lemma card_mul_le_sum_weight {d e : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (hadm : Adm d e F T)
    {S : Finset ι} {a : ι} (ha : a ∈ S) (P : Finset (ι → ℤˣ))
    (hP : ∀ x ∈ P, coefFn F T S x ≠ 0) :
    (P.card : ℝ) * (1 / 2) ^ e ≤ ∑ x ∈ P, weight (toReal (sect F T x)) a := by
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun x hx => weight_ge_of_mem (hadm.2.2 x) (mem_relSet_of_fourier (hP x hx) ha)

lemma two_pow_mul_half_pow {d e j : ℕ} (hej : e + j = d) :
    (2 : ℝ) ^ d * (1 / 2) ^ e = 2 ^ j := by
  rw [← hej, pow_add, mul_right_comm, ← mul_pow]
  norm_num

lemma Wv_ge_of_support {d e j : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (hadm : Adm d e F T)
    (hej : e + j = d) {S : Finset ι} {a : ι} (ha : a ∈ S) (P : Finset (ι → ℤˣ))
    (hP : ∀ x ∈ P, coefFn F T S x ≠ 0) :
    2 ^ j * (P.card : ℝ) / 2 ^ Fintype.card ι ≤ Wv d F T a := by
  have h1 := card_mul_le_sum_weight hadm ha P hP
  have h2 : ∑ x ∈ P, weight (toReal (sect F T x)) a ≤ ∑ x, weight (toReal (sect F T x)) a :=
    sum_le_univ_sum_of_nonneg fun x => weight_nonneg _ a
  rw [Wv, avgW, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc 2 ^ j * (P.card : ℝ) = 2 ^ d * ((P.card : ℝ) * (1 / 2) ^ e) := by
        rw [← two_pow_mul_half_pow hej]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)

lemma hside_ge_of_support {d e j : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (hadm : Adm d e F T)
    (hej : e + j = d) {S : Finset ι} {a : ι} (ha : a ∈ S) {p q : ι} {σ : ℤˣ}
    (P : Finset (ι → ℤˣ)) (hP : ∀ x ∈ P, coefFn F T S x ≠ 0) (hPσ : ∀ x ∈ P, x p * x q = σ) :
    2 ^ j * (P.card : ℝ) / 2 ^ Fintype.card ι ≤ 2 ^ d * hside F T p q σ a := by
  have h1 := card_mul_le_sum_weight hadm ha P hP
  have h2 : ∑ x ∈ P, weight (toReal (sect F T x)) a ≤
      ∑ x : ι → ℤˣ, if x p * x q = σ then weight (toReal (sect F T x)) a else 0 := by
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg
      (fun x hx => mem_filter.mpr ⟨mem_univ x, hPσ x hx⟩) (fun x _ _ => weight_nonneg _ a)
  rw [hside, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc 2 ^ j * (P.card : ℝ) = 2 ^ d * ((P.card : ℝ) * (1 / 2) ^ e) := by
        rw [← two_pow_mul_half_pow hej]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)

lemma Wv_eq_sides (d : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (p q : ι) (σ : ℤˣ) (a : ι) :
    Wv d F T a = 2 ^ d * hside F T p q σ a + 2 ^ d * hside F T p q (-σ) a := by
  rw [Wv, avgW_eq_hside F T p q, mul_add]
  rcases Int.units_eq_one_or σ with rfl | rfl
  · rfl
  · rw [neg_neg, add_comm]

lemma sum_update_side {p q : ι} (hpq : p ≠ q) (s : ℤˣ) (Φ : (ι → ℤˣ) → ℝ) :
    ∑ c : ι → ℤˣ, Φ (Function.update c p (s * c q)) =
      2 * ∑ c : ι → ℤˣ, if c p * c q = s then Φ c else 0 := by
  have h1 : ∀ c : ι → ℤˣ, Φ (Function.update c p (s * c q)) =
      (if c p * c q = s then Φ c else 0) + (if c p * c q = s then 0 else Φ (flip p c)) := by
    intro c
    by_cases hc : c p * c q = s
    · rw [ite_eq_left hc, ite_eq_left hc, ← units_mul_eq_iff_eq_mul.mp hc,
        Function.update_eq_self, add_zero]
    · rw [ite_eq_right hc, ite_eq_right hc, zero_add, flip, units_mul_ne_iff_eq_neg_mul.mp hc,
        neg_mul, neg_neg]
  have h2 : ∑ c : ι → ℤˣ, (if c p * c q = s then 0 else Φ (flip p c)) =
      ∑ c : ι → ℤˣ, if c p * c q = s then Φ c else 0 := by
    refine Fintype.sum_equiv (flipEquiv p) _ _ fun c => ?_
    show (if c p * c q = s then 0 else Φ (flip p c)) =
      if flip p c p * flip p c q = s then Φ (flip p c) else 0
    have e1 : flip p c p = -c p := by simp [flip]
    have e2 : flip p c q = c q := by simp [flip, Function.update_of_ne hpq.symm]
    rw [e1, e2, neg_mul]
    by_cases hc : c p * c q = s
    · rw [ite_eq_left hc, ite_eq_right fun h => (neg_units_eq_iff_ne _ _).mp h hc]
    · rw [ite_eq_right hc, ite_eq_left ((neg_units_eq_iff_ne _ _).mpr hc)]
  rw [sum_congr rfl fun c _ => h1 c, sum_add_distrib, h2]
  ring

lemma sect_onSide (F : (ι → ℤˣ) → ℤˣ) {T : Finset ι} {p q : ι} (hp : p ∈ T) (hq : q ∈ T)
    (s : ℤˣ) (c : ι → ℤˣ) :
    sect (onSide p q s F) T c = sect F T (Function.update c p (s * c q)) := by
  funext y
  simp only [sect, onSide]
  congr 1
  funext i
  by_cases hip : i = p
  · subst hip
    simp [glue, hp, hq]
  · by_cases hiT : i ∈ T
    · simp [glue, hiT, Function.update_of_ne hip, hq]
    · simp [glue, hiT, Function.update_of_ne hip]

/-- **(6)** on one side of an equation: an index relevant there has weight at least `1/2`. -/
lemma hside_ge_of_mem {d : ℕ} {F : (ι → ℤˣ) → ℤˣ} (hF : DegLE (toReal F) d) {T : Finset ι}
    {p q : ι} (hpq : p ≠ q) (hp : p ∈ T) (hq : q ∈ T) {s : ℤˣ} {a : ι}
    (ha : a ∈ Zs F T p q s) : 1 / 2 ≤ 2 ^ d * hside F T p q s a := by
  have haT := notMem_of_mem_Zs ha
  have haG := (mem_relSet_onSide_iff hpq hp hq s haT).mpr ha
  have hG : DegLE (toReal (onSide p q s F)) d :=
    hF.comp_of_degLE_chi (fun x => Function.update x p (s * x q)) (degLE_chi_update p q s)
  have hw := weight_ge_of_mem hG haG
  have h6 := weight_le_avg_restrict (toReal (onSide p q s F)) T haT
  have hsum : ∑ c : ι → ℤˣ, weight (fun x => toReal (onSide p q s F) (glue T c x)) a =
      2 * ∑ c : ι → ℤˣ, if c p * c q = s then weight (toReal (sect F T c)) a else 0 := by
    rw [← sum_update_side hpq s (fun c => weight (toReal (sect F T c)) a)]
    refine sum_congr rfl fun c _ => ?_
    rw [← sect_onSide F hp hq s c]
    rfl
  rw [hsum] at h6
  have hA := (mul_le_mul_of_nonneg_right hw (by positivity :
    (0 : ℝ) ≤ 2 ^ Fintype.card ι)).trans h6
  have h3 := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 2 ^ d)
  have h2d : (2 : ℝ) ^ d * (1 / 2) ^ d = 1 := by
    rw [← mul_pow]
    norm_num
  rw [← mul_assoc, h2d, one_mul] at h3
  rw [hside, mul_div_assoc', le_div_iff₀ (by positivity)]
  linarith

/-! ### Flats from minimal supports -/

lemma flat_of_minSupport [Nonempty ι] {j : ℕ} {φ : (ι → ℤˣ) → ℝ} (hφ : DegLE φ j)
    (hmin : 2 ^ j * (univ.filter fun x => φ x ≠ 0).card = 2 ^ Fintype.card ι)
    (hpar : ∀ x, φ (fun i => -x i) ≠ 0 ↔ φ x ≠ 0) :
    IsFlat (univ.filter fun x => φ x ≠ 0) ∧ eqCount (univ.filter fun x => φ x ≠ 0) = j := by
  obtain ⟨c0, Bs, ε, rep, C, hC, -, -, -, hφeq⟩ := minSupport_structure_of_parity hφ hmin hpar
  set FB := univ.filter fun x => φ x ≠ 0 with hFB
  have hmem : ∀ x, x ∈ FB ↔ InBlockFlat ∅ c0 Bs ε x := by
    intro x
    rw [hFB, mem_filter, hφeq x]
    simp only [mem_univ, true_and]
    split_ifs with h
    · simp only [h, iff_true]
      exact mul_ne_zero hC (prod_ne_zero_iff.mpr fun B _ => pow_ne_zero _ (sgn_ne_zero _))
    · simp [h]
  have hcard : FB.card ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hmin
    have : 0 < 2 ^ Fintype.card ι := by positivity
    omega
  obtain ⟨x0, hx0⟩ := card_ne_zero.mp hcard
  have hlink : ∀ B ∈ Bs, ∀ i ∈ B, ∀ i' ∈ B, Linked FB i i' := by
    intro B hB i hi i' hi' x hx y hy
    have h1 := ((hmem x).mp hx).2 B hB i hi i' hi'
    have h2 := ((hmem y).mp hy).2 B hB i hi i' hi'
    rw [units_mul_eq_mul_iff] at h1 h2
    rw [← h1, ← h2]
  have hhull : hull FB ⊆ FB := by
    intro z hz
    rw [hmem]
    refine ⟨fun i hi => absurd hi (notMem_empty i), fun B hB i hi i' hi' => ?_⟩
    have h1 := mem_hull.mp hz i i' (hlink B hB i hi i' hi') x0 hx0
    have h2 := ((hmem x0).mp hx0).2 B hB i hi i' hi'
    rw [units_mul_eq_mul_iff] at h2 ⊢
    rw [h2, h1]
  have hflat : IsFlat FB := ⟨⟨x0, hx0⟩, Subset.antisymm hhull (subset_hull FB)⟩
  refine ⟨hflat, ?_⟩
  have h1 := card_hull_mul hflat.1
  rw [hflat.2] at h1
  have hpos : 0 < FB.card := Nat.pos_of_ne_zero hcard
  have h2 : 2 ^ eqCount FB = 2 ^ j := by
    have h3 := h1.trans hmin.symm
    rw [mul_comm (2 ^ j)] at h3
    exact Nat.eq_of_mul_eq_mul_left hpos h3
  exact Nat.pow_right_injective le_rfl h2

lemma eqIdx_subset_of_flip {A : Finset (ι → ℤˣ)} (hA : A.Nonempty) {T : Finset ι}
    (hT : ∀ x i, i ∉ T → (flip i x ∈ A ↔ x ∈ A)) : eqIdx A ⊆ T := by
  intro i hi
  by_contra hiT
  obtain ⟨b, hb, hlink⟩ := mem_eqIdx.mp hi
  obtain ⟨x0, hx0⟩ := hA
  have h1 := hlink x0 hx0 (flip i x0) ((hT x0 i hiT).mpr hx0)
  rw [flip, Function.update_self, Function.update_of_ne hb, neg_mul] at h1
  exact units_ne_neg_self _ h1

lemma exists_eq_of_notMem_flat {A : Finset (ι → ℤˣ)} (hA : IsFlat A) {T : Finset ι}
    (hidx : eqIdx A ⊆ T) {x : ι → ℤˣ} (hx : x ∉ A) :
    ∃ p q : ι, ∃ σ : ℤˣ, p ≠ q ∧ p ∈ T ∧ q ∈ T ∧ x p * x q = -σ ∧
      ∀ y ∈ A, y p * y q = σ := by
  rw [← hA.2, mem_hull] at hx
  push Not at hx
  obtain ⟨p, q, hlink, z, hz, hne⟩ := hx
  have hpq : p ≠ q := by
    rintro rfl
    exact hne (by rw [Int.units_mul_self, Int.units_mul_self])
  exact ⟨p, q, z p * z q, hpq, hidx (mem_eqIdx.mpr ⟨q, hpq.symm, hlink⟩),
    hidx (mem_eqIdx.mpr ⟨p, hpq, hlink.symm⟩), Int.units_ne_iff_eq_neg.mp hne,
    fun y hy => hlink y hy z hz⟩

/-! ### The dichotomy for a term of top degree -/

lemma fourier_eq_zero_of_not_subset {e : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι}
    (hsect : ∀ c, DegLE (toReal (sect F T c)) e) {S : Finset ι} (hST : Disjoint S T)
    (hS : S.card = e) {U : Finset ι} (hU : Disjoint U S) (hUT : ¬ U ⊆ T) :
    fourier (toReal F) (S ∪ U) = 0 := by
  have hU' : (U \ T).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, sdiff_eq_empty_iff_subset]
    exact hUT
  have hS'T : Disjoint (S ∪ U \ T) T := disjoint_union_left.mpr ⟨hST, sdiff_disjoint⟩
  have hS'card : e < (S ∪ U \ T).card := by
    rw [card_union_of_disjoint (disjoint_of_subset_right sdiff_subset hU.symm)]
    have := card_pos.mpr hU'
    omega
  have h1 := fourier_coefFn F hS'T (U ∩ T)
  rw [ite_eq_left inter_subset_right, union_assoc, sdiff_union_inter] at h1
  rw [← h1]
  have : coefFn F T (S ∪ U \ T) = fun _ => 0 := funext fun x => hsect x _ hS'card
  rw [this, fourier_zero]

/-- **The dichotomy**: for a term of degree `e` of the restrictions, either every index of the
term has `W_a ≥ 5/4`, or some index of the term has `W_a ≥ 2`. -/
theorem dich {k j e : ℕ} (hS : Setting k) (hej : e + j = k + 1) (hj : 1 ≤ j) (he : 3 ≤ e)
    {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Good (k + 1) j F T) (hM : 0 < Mx (k + 1) j) :
    Dich (k + 1) e F T := by
  intro S hTerm
  obtain ⟨hSY, hScard, c₀, hc₀⟩ := hTerm
  have hadm : Adm (k + 1) e F T := h.adm' hej
  have hmax : IsMax (k + 1) F := ⟨hadm.1, hadm.2.1⟩
  have hST : Disjoint S T := disjoint_left.mpr fun a ha => (mem_sdiff.mp (hSY ha)).2
  have hSnT : ∀ a ∈ S, a ∉ T := fun a ha => (mem_sdiff.mp (hSY ha)).2
  have hφdeg : DegLE (coefFn F T S) j := degLE_coefFn hadm.1 hST hScard hej
  have hφ0 : coefFn F T S c₀ ≠ 0 := hc₀
  rcases support_gap hφdeg hφ0 with hmin | hbig
  swap
  · left
    intro a ha
    have h1 := Wv_ge_of_support hadm hej ha (univ.filter fun x => coefFn F T S x ≠ 0)
      (fun x hx => (mem_filter.mp hx).2)
    have hbig' : (5 : ℝ) * 2 ^ Fintype.card ι ≤
        4 * (2 ^ j * ((univ.filter fun x => coefFn F T S x ≠ 0).card : ℝ)) := by
      exact_mod_cast hbig
    refine le_trans ?_ h1
    rw [le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨a₁, ha₁⟩ : S.Nonempty := by
    rw [← card_pos, hScard]
    omega
  have : Nonempty ι := ⟨a₁⟩
  have hpar : ∀ x, coefFn F T S (fun i => -x i) ≠ 0 ↔ coefFn F T S x ≠ 0 := fun x => by
    rw [coefFn_neg hmax hST hScard hej x]
    exact ⟨fun h' h0 => h' (by rw [h0, mul_zero]),
      fun h' => mul_ne_zero (pow_ne_zero _ (by norm_num)) h'⟩
  obtain ⟨hflat, hcount⟩ := flat_of_minSupport hφdeg hmin hpar
  set FB := univ.filter fun x => coefFn F T S x ≠ 0 with hFB
  have hmemFB : ∀ x, x ∈ FB ↔ coefFn F T S x ≠ 0 := fun x => by
    rw [hFB, mem_filter]
    exact and_iff_right (mem_univ x)
  have hFBT : ∀ x i, i ∉ T → (flip i x ∈ FB ↔ x ∈ FB) := fun x i hi => by
    rw [hmemFB, hmemFB, coefFn_congr F T S fun i' hi' => ?_]
    have : i' ≠ i := fun h' => hi (h' ▸ hi')
    simp [flip, Function.update_of_ne this]
  have hidx : eqIdx FB ⊆ T := eqIdx_subset_of_flip hflat.1 hFBT
  have hc₀FB : c₀ ∈ FB := (hmemFB c₀).mpr hφ0
  have hone : 2 ^ j * (FB.card : ℝ) / 2 ^ Fintype.card ι = 1 := by
    have : (2 : ℝ) ^ j * FB.card = 2 ^ Fintype.card ι := by exact_mod_cast hmin
    rw [this, div_self (by positivity)]
  -- the data of an equation separating a point off `FB`
  have hsep : ∀ a ∈ S, ∀ x, x ∉ FB → F (flip a x) ≠ F x →
      ∃ p q : ι, ∃ σ : ℤˣ, p ≠ q ∧ p ∈ T ∧ q ∈ T ∧ (∀ y ∈ FB, y p * y q = σ) ∧
        a ∈ Zs F T p q σ ∧ a ∈ Zs F T p q (-σ) ∧ 1 ≤ 2 ^ (k + 1) * hside F T p q σ a := by
    intro a ha x hx hflip
    obtain ⟨p, q, σ, hpq, hp, hq, hxσ, hFBσ⟩ := exists_eq_of_notMem_flat hflat hidx hx
    refine ⟨p, q, σ, hpq, hp, hq, hFBσ, mem_Zs.mpr ⟨c₀, hFBσ c₀ hc₀FB,
      mem_relSet_of_fourier hφ0 ha⟩, mem_Zs.mpr ⟨x, hxσ, mem_relSet_sect_self (hSnT a ha) hflip⟩,
      ?_⟩
    rw [← hone]
    exact hside_ge_of_support hadm hej ha FB (fun y hy => (hmemFB y).mp hy) hFBσ
  by_cases hall : ∀ a ∈ S, ∀ x, x ∉ FB → F (flip a x) = F x
  · exfalso
    have hφ0' : ∀ x, x ∉ FB → coefFn F T S x = 0 := fun x hx => by
      by_contra h'
      exact hx ((hmemFB x).mpr h')
    have hparam : DegLE (param FB (coefFn F T S)) 0 :=
      (degLE_iff_param hflat hφ0' 0).mp (by rw [add_zero, hcount]; exact hφdeg)
    have hconst : ∀ x, param FB (coefFn F T S) x = fourier (param FB (coefFn F T S)) ∅ :=
      fun x => by
        rw [fourier_expansion (param FB (coefFn F T S)) x, sum_eq_single ∅]
        · rw [chi_empty, mul_one]
        · intro W _ hW
          rw [hparam W (card_pos.mpr (nonempty_iff_ne_empty.mpr hW)), zero_mul]
        · intro h'
          exact absurd (mem_univ _) h'
    set lam := fourier (param FB (coefFn F T S)) ∅ with hlam_def
    have hφu : ∀ x, coefFn F T S x = lam * uFlat FB x := fun x => by
      rw [eq_uFlat_mul_param hflat hφ0' x, hconst, mul_comm]
    have hlam : lam ≠ 0 := fun h0 => hφ0 (by rw [hφu, h0, zero_mul])
    have htop : ∀ U : Finset ι, Disjoint U S →
        fourier (toReal F) (S ∪ U) = lam * fourier (uFlat FB) U := by
      intro U hU
      by_cases hUT : U ⊆ T
      · have h1 := fourier_coefFn F hST U
        rw [ite_eq_left hUT] at h1
        rw [← h1, ← fourier_const_mul]
        exact congrArg (fun φ => fourier φ U) (funext hφu)
      · rw [fourier_eq_zero_of_dependsOn (dependsOn_uFlat FB) fun h' => hUT (h'.trans hidx),
          mul_zero]
        exact fourier_eq_zero_of_not_subset hadm.2.2 hST hScard hU hUT
    have hdeg := degLE_indicator_mul F hadm.1 hflat (S := S) (by rw [hScard, hcount]; omega)
      (by rw [hScard]; omega) (disjoint_of_subset_right hidx hST) hall hlam htop
    have h5 := lemma5 hS.formula F hadm.1 hadm.2.1 hflat (by rw [hcount]; omega)
      (by rw [hcount]; omega) hdeg
    have hRe := hS.formula e (by omega) (by omega)
    have hpow : 2 ^ j * (3 * 2 ^ (e - 1)) = 3 * 2 ^ k := by
      rw [mul_left_comm, ← pow_add, show j + (e - 1) = k by omega]
    rw [hcount, show k + 1 - j = e by omega, hRe, hpow] at h5
    have := hS.bad
    omega
  push Not at hall
  by_cases hsome : ∃ a' ∈ S, ∀ x, x ∉ FB → F (flip a' x) = F x
  · right
    obtain ⟨a, haS, x, hx, hflip⟩ := hall
    obtain ⟨a', ha'S, ha'⟩ := hsome
    obtain ⟨p, q, σ, hpq, hp, hq, hFBσ, haσ, haσ', hge⟩ := hsep a haS x hx hflip
    have hV : (onlyOn F p q σ).Nonempty := by
      refine ⟨a', (mem_onlyOn_iff hpq hp hq σ (hSnT a' ha'S)).mpr ⟨mem_Zs.mpr ⟨c₀,
        hFBσ c₀ hc₀FB, mem_relSet_of_fourier hφ0 ha'S⟩, fun hz => ?_⟩⟩
      obtain ⟨z, hzσ, hrel⟩ := mem_Zs.mp hz
      obtain ⟨-, w, hw⟩ := mem_relSet_sect_iff.mp hrel
      refine hw (ha' _ fun hmem => ?_)
      have h1 := hFBσ _ hmem
      rw [glue_eqOn T z w p hp, glue_eqOn T z w q hq, hzσ] at h1
      exact neg_units_ne_self σ h1
    have hbal : hside F T p q 1 a = hside F T p q (-1) a := by
      rcases Int.units_eq_one_or σ with rfl | rfl
      · exact balance h hM hpq hp hq hV haσ haσ'
      · rw [neg_neg] at haσ'
        exact balance h hM hpq hp hq hV haσ' haσ
    have hbal' : hside F T p q (-σ) a = hside F T p q σ a := by
      rcases Int.units_eq_one_or σ with rfl | rfl
      · exact hbal.symm
      · rw [neg_neg]
        exact hbal
    refine ⟨a, haS, ?_⟩
    rw [Wv_eq_sides (k + 1) F T p q σ a, hbal']
    linarith
  · left
    push Not at hsome
    intro a haS
    obtain ⟨x, hx, hflip⟩ := hsome a haS
    obtain ⟨p, q, σ, hpq, hp, hq, -, -, haσ', hge⟩ := hsep a haS x hx hflip
    have h2 := hside_ge_of_mem hadm.1 hpq hp hq haσ'
    rw [Wv_eq_sides (k + 1) F T p q σ a]
    linarith

/-! ### (16) and the recursion -/

/-- The dichotomy for all maximizers in the relevant range. -/
def DichAll (k : ℕ) : Prop :=
  ∀ j e : ℕ, e + j = k + 1 → 1 ≤ j → 3 ≤ e → ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
    (F : (κ → ℤˣ) → ℤˣ) (T : Finset κ), Good (k + 1) j F T → 0 < Mx (k + 1) j →
      Dich (k + 1) e F T

lemma two_mul_le_two_pow {n : ℕ} (hn : 2 ≤ n) : 2 * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ]
    omega

lemma R_ge {k e : ℕ} (hS : Setting k) (he : 3 ≤ e) (hek : e ≤ k) : 10 ≤ R e := by
  have h1 := hS.formula e (by omega) hek
  have : 2 ^ 2 ≤ 2 ^ (e - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma pos_V {k j : ℕ} (hS : Setting k) (hD : DichAll k) (hj : 1 ≤ j) (hjd : j + 3 ≤ k + 1) :
    0 ≤ Vv (k + 1) j := by
  set e := k + 1 - j with he_def
  have hej : e + j = k + 1 := by omega
  have hR := R_ge hS (by omega : 3 ≤ e) (by omega)
  have hR' : (10 : ℝ) ≤ R e := by exact_mod_cast hR
  rcases (Mx_nonneg (k + 1) j).lt_or_eq with hM | hM
  · obtain ⟨ι, _, _, F, T, h⟩ := exists_good hM
    have h15 := step15 hej (by omega) h hM (hD j e hej hj (by omega) ι F T h hM)
      (empty_subset _) (by rw [card_empty, Nat.cast_zero]; linarith)
    rw [sum_empty] at h15
    have hpos : 0 < 2 ^ j * dl F T := mul_pos (by positivity) (h.dl_pos hM)
    by_contra hneg
    push Not at hneg
    nlinarith
  · rw [Vv, ← hM]
    linarith

/-- **(16)**. -/
lemma step16 {k j : ℕ} (hS : Setting k) (hD : DichAll k) (hj : 1 ≤ j) (hjd : j + 4 ≤ k + 1)
    (hV : 3 * Vv (k + 1) j ≤ 2 * ((((k + 1 : ℕ) : ℝ) - j - 1) / 2 ^ j)) :
    Vv (k + 1) (j + 1) ≤ Vv (k + 1) j - 1 +
      max 0 (3 * Vv (k + 1) j - (((k + 1 : ℕ) : ℝ) - j - 1) / 2 ^ j) / 2 := by
  set e := k + 1 - j with he_def
  have hej : e + j = k + 1 := by omega
  have he4 : 4 ≤ e := by omega
  have hek : e ≤ k := by omega
  have hcast : (((k + 1 : ℕ) : ℝ) - j - 1) = (e : ℝ) - 1 := by
    rw [he_def, Nat.cast_sub (by omega : j ≤ k + 1)]
  rw [hcast] at hV ⊢
  have hRe := R_formula hS (by omega : 1 ≤ e) hek
  have hpe : 2 * (e - 1) ≤ 2 ^ (e - 1) := two_mul_le_two_pow (by omega)
  have hpe' : (2 : ℝ) * ((e : ℝ) - 1) ≤ 2 ^ (e - 1) := by
    have : ((2 * (e - 1) : ℕ) : ℝ) ≤ ((2 ^ (e - 1) : ℕ) : ℝ) := by exact_mod_cast hpe
    push_cast [Nat.cast_sub (by omega : 1 ≤ e)] at this
    linarith
  have h2j : (2 : ℝ) ≤ 2 ^ j := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
  have he1 : (3 : ℝ) ≤ (e : ℝ) - 1 := by
    have : (4 : ℝ) ≤ e := by exact_mod_cast he4
    linarith
  rcases (Mx_nonneg (k + 1) j).lt_or_eq with hM | hM
  · obtain ⟨ι, _, _, F, T, h⟩ := exists_good hM
    have hDich := hD j e hej hj (by omega) ι F T h hM
    have hdl1 := dl_le_one F T
    have hdlpos := h.dl_pos hM
    set D := (2 : ℝ) ^ j * dl F T with hDdef
    have hDpos : 0 < D := mul_pos (by positivity) hdlpos
    set L := Lset (k + 1) e F T with hL
    have hR22 : 22 ≤ R e := by
      have h1 := hS.formula e (by omega) hek
      have : 2 ^ 3 ≤ 2 ^ (e - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    obtain ⟨L0, hL0L, hL0c⟩ := exists_subset_card_eq (min_le_left L.card (R e - 5))
    have hL0c' : (L0.card : ℝ) ≤ R e - 5 := by
      have : L0.card ≤ R e - 5 := hL0c ▸ min_le_right _ _
      have : ((L0.card : ℕ) : ℝ) ≤ ((R e - 5 : ℕ) : ℝ) := by exact_mod_cast this
      rwa [Nat.cast_sub (by omega : 5 ≤ R e), Nat.cast_ofNat] at this
    have h15 := step15 hej (by omega) h hM hDich hL0L hL0c'
    have hquarter : ∀ {A : Finset ι}, A ⊆ L → (A.card : ℝ) / 4 ≤
        ∑ a ∈ A, (Wv (k + 1) F T a - 1) := fun {A} hA => by
      rw [div_eq_mul_inv, card_eq_sum_ones, Nat.cast_sum, sum_mul]
      refine sum_le_sum fun a ha => ?_
      have := hDich.five_fourths (hA ha)
      push_cast
      linarith
    have hq0 := hquarter hL0L
    have hVpos : 0 ≤ Vv (k + 1) j := by
      by_contra hneg
      push Not at hneg
      have : D * Vv (k + 1) j < 0 := mul_neg_of_pos_of_neg hDpos hneg
      have := (L0.card).cast_nonneg (α := ℝ)
      linarith
    have hDV : 3 * (D * Vv (k + 1) j) ≤ 2 * ((e : ℝ) - 1) := by
      have h1 : D * Vv (k + 1) j ≤ 2 ^ j * Vv (k + 1) j := by
        rw [hDdef, mul_assoc, mul_comm (dl F T), ← mul_assoc]
        exact mul_le_of_le_one_right (by positivity) hdl1
      have h2 : 3 * (2 ^ j * Vv (k + 1) j) ≤ 2 * ((e : ℝ) - 1) := by
        have h3 := mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ 2 ^ j)
        have h4 : (2 : ℝ) ^ j * (2 * (((e : ℝ) - 1) / 2 ^ j)) = 2 * ((e : ℝ) - 1) := by
          field_simp
        rw [h4] at h3
        linarith
      linarith
    have hlt : L0.card < R e - 5 := by
      have : (L0.card : ℝ) < R e - 5 := by
        rw [hRe]
        linarith
      have h' : ((L0.card : ℕ) : ℝ) < ((R e - 5 : ℕ) : ℝ) := by
        rwa [Nat.cast_sub (by omega : 5 ≤ R e), Nat.cast_ofNat]
      exact_mod_cast h'
    have hL0eq : L0 = L := by
      refine eq_of_subset_of_card_le hL0L ?_
      rcases min_choice L.card (R e - 5) with h' | h'
      · rw [hL0c, h']
      · rw [hL0c, h'] at hlt
        omega
    rw [hL0eq] at h15 hq0
    obtain ⟨A, hAL, hAc⟩ := exists_subset_card_eq (min_le_left L.card (e - 1))
    have hJ : ∀ S, IsTerm e F T S → Disjoint S (Iset (k + 1) F T) → ¬ Disjoint S (L \ A) := by
      intro S hS hSI hdis
      have hSL : S ⊆ L := fun a ha => mem_Lset.mpr ⟨S, hS, hSI, ha⟩
      have hSA : S ⊆ A := by
        intro a ha
        by_contra haA
        exact disjoint_left.mp hdis ha (mem_sdiff.mpr ⟨hSL ha, haA⟩)
      have := card_le_card hSA
      rw [hS.2.1, hAc] at this
      have := min_le_right L.card (e - 1)
      omega
    have h14 := step14 hS hej hj (by omega) h hM sdiff_subset hJ
    rw [card_sdiff_of_subset hAL, hAc] at h14
    have h2D : (2 : ℝ) ^ (j + 1) * dl F T = 2 * D := by rw [hDdef, pow_succ]; ring
    rw [h2D] at h14
    set m := max 0 (3 * Vv (k + 1) j - ((e : ℝ) - 1) / 2 ^ j) with hm
    have hm0 : 0 ≤ m := le_max_left _ _
    have hm1 : 3 * Vv (k + 1) j - ((e : ℝ) - 1) / 2 ^ j ≤ m := le_max_right _ _
    have hDe : D * (((e : ℝ) - 1) / 2 ^ j) = dl F T * ((e : ℝ) - 1) := by
      rw [hDdef]
      field_simp
    have hkey : 2 * D * (Vv (k + 1) (j + 1) - Vv (k + 1) j + 1) ≤ D * m := by
      rcases le_or_gt L.card (e - 1) with hc | hc
      · rw [min_eq_left hc, Nat.sub_self, Nat.cast_zero] at h14
        have : 0 ≤ ∑ a ∈ L, (Wv (k + 1) F T a - 1) := by
          have := (L.card).cast_nonneg (α := ℝ)
          linarith
        nlinarith
      · rw [min_eq_right hc.le, Nat.cast_sub hc.le, Nat.cast_sub (by omega : 1 ≤ e),
          Nat.cast_one] at h14
        have hDm : D * (3 * Vv (k + 1) j - ((e : ℝ) - 1) / 2 ^ j) ≤ D * m :=
          mul_le_mul_of_nonneg_left hm1 hDpos.le
        have hdle : dl F T * ((e : ℝ) - 1) ≤ (e : ℝ) - 1 := by nlinarith
        have : (L.card : ℝ) ≤ 4 * (D * Vv (k + 1) j) := by linarith
        nlinarith
    have : 2 * (Vv (k + 1) (j + 1) - Vv (k + 1) j + 1) ≤ m := by
      have h' : D * (2 * (Vv (k + 1) (j + 1) - Vv (k + 1) j + 1)) ≤ D * m := by linarith
      exact le_of_mul_le_mul_left h' hDpos
    linarith
  · exfalso
    have hVj : Vv (k + 1) j = R e - 1 := by
      rw [Vv, ← hM]
      ring
    rw [hVj, hRe] at hV
    have h3 : 2 * ((e : ℝ) - 1) / 2 ^ j ≤ (e : ℝ) - 1 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    rw [mul_div_assoc'] at hV
    nlinarith

/-- Lemma 9 from the dichotomy. -/
theorem lemma9_of_dich {k : ℕ} (hS : Setting k) (hD : DichAll k) (hk : 5 ≤ k + 1) :
    ((k : ℝ) + 3) ^ 2 < 2 ^ (gval (k + 1) - 1) := by
  have hrec : RecHyp (k + 1) (gval (k + 1)) (Vv (k + 1)) :=
    ⟨base_bound hS, fun j hj hjd hV => step16 hS hD hj hjd hV,
      fun j hj hjd => pos_V hS hD hj hjd⟩
  have := numeric_final hk hrec
  push_cast at this
  convert this using 2
  ring

theorem dichAll {k : ℕ} (hS : Setting k) : DichAll k :=
  fun _ _ hej hj he _ _ _ _ _ h hM => dich hS hej hj he h hM

end Lemma9

/-- **Lemma 9.** The squared form of `d + 2 < 2^{(g-1)/2}`. -/
theorem lemma9 {k : ℕ} (hS : Setting k) :
    5 ≤ k + 1 → ((k : ℝ) + 3) ^ 2 < 2 ^ (gval (k + 1) - 1) :=
  fun hk => Lemma9.lemma9_of_dich hS (Lemma9.dichAll hS) hk

end MaximalRelevantVariables
