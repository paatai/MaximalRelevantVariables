module

public import MaximalRelevantVariables.Config
public import MaximalRelevantVariables.Lemma5
public import MaximalRelevantVariables.OddLinear

/-!
# Section 4: parameters of the optimal configuration

The basic numeric inequalities `(10)` satisfied by the optimal configuration:
`2 ≤ s`, `3/2 ≤ r ≤ 2^s`, `h ≤ 2 s r`, and `N r ≤ (k+1) 2^k`.

On `A` we write `D_i f = u_A P`. Since `u_A² = 1_A` and `P` depends only on the chosen
variables, `𝔼 (D_i f)² = 2^{-c} 𝔼 P²`, so `r = 2^k Inf_i(f) = 2^s 𝔼 P²`. The function `P` is
ternary of degree at most `s` and has the parity of `s`. The case `P² = 1` is excluded by
Lemma 5 (for `c > 0`) and by `R(f) ≤ 1 + R_k` (for `c = 0`), which gives `s ≥ 1`. The integer
energy gap gives `r = 1` or `r ≥ 3/2`, and `r = 1` would give an equation `x_a = ± x_b` on the
support of `P`, impossible since `A` is the hull of `{D_i f ≠ 0}`. For `s = 1` the odd linear
form `P` has one coefficient (`P² = 1`) or coefficients `± 1/2` (`r ≤ 1`), so `s ≥ 2`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MaximalRelevantVariables

open Finset

section Aux

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma flip_apply_self' (i : ι) (x : ι → ℤˣ) : flip i x i = -x i := by
  simp [flip]

private lemma flip_apply_of_ne' {i j : ι} (h : j ≠ i) (x : ι → ℤˣ) : flip i x j = x j :=
  Function.update_of_ne h _ _

private lemma chi_neg (S : Finset ι) (x : ι → ℤˣ) :
    chi S (fun j => -x j) = (-1) ^ S.card * chi S x := by
  simp only [chi, sgn_neg]
  exact Finset.prod_neg _

/-- A function whose nonzero Fourier masks all have the parity of `m` satisfies
`φ(-x) = (-1)^m φ(x)`. -/
private lemma eq_neg_one_pow_mul_of_parity {φ : (ι → ℤˣ) → ℝ} {m : ℕ}
    (h : ∀ S, fourier φ S ≠ 0 → S.card % 2 = m % 2) (x : ι → ℤˣ) :
    φ (fun j => -x j) = (-1) ^ m * φ x := by
  rw [fourier_expansion φ (fun j => -x j), fourier_expansion φ x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : fourier φ S = 0
  · simp [hS]
  · rw [chi_neg, neg_one_pow_eq_pow_mod_two (R := ℝ) S.card, h S hS,
      ← neg_one_pow_eq_pow_mod_two]
    ring

/-- `u_A² = ∏ (1 + x_b σ_b x_{rep b}) / 2`. -/
private lemma uFlat_sq_eq_prod (A : Finset (ι → ℤˣ)) (x : ι → ℤˣ) :
    uFlat A x ^ 2 = ∏ b ∈ univ.filter (fun b => rep A b ≠ b),
      (1 + sgn (x b) * sgn (relSign A b * x (rep A b))) / 2 := by
  rw [uFlat, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun b _ => ?_
  linear_combination (1 / 4 : ℝ) * sgn_sq (x b) +
    (1 / 4 : ℝ) * sgn_sq (relSign A b * x (rep A b))

/-- For a function vanishing off a flat `A`, `∑ φ² = 2^{-c} ∑ P²`, where `P` is its parameter
function and `c` the number of independent equations of `A`. -/
private lemma sum_sq_eq_of_flat {A : Finset (ι → ℤˣ)} (hA : IsFlat A) {φ : (ι → ℤˣ) → ℝ}
    (hφ : ∀ x, x ∉ A → φ x = 0) :
    ∑ x, φ x ^ 2 = (1 / 2) ^ eqCount A * ∑ x, param A φ x ^ 2 := by
  have key := sum_prod_mul_of_flip A (N := univ.filter fun b => rep A b ≠ b)
    (fun b hb => (mem_filter.mp hb).2) (g := fun x => param A φ x ^ 2) fun b hb x => by
      have hb' : b ∉ reps A := fun h => (mem_filter.mp hb).2 (mem_reps.mp h)
      have h : param A φ (flip b x) = param A φ x := dependsOn_param A φ _ _ fun j hj =>
        flip_apply_of_ne' (fun hjb : j = b => hb' (hjb ▸ hj)) x
      show param A φ (flip b x) ^ 2 = param A φ x ^ 2
      rw [h]
  rw [← eqCount_eq_card_compl_reps] at key
  rw [← key]
  refine sum_congr rfl fun x _ => ?_
  show φ x ^ 2 = _ * param A φ x ^ 2
  rw [← uFlat_sq_eq_prod A x, ← mul_pow, ← eq_uFlat_mul_param hA hφ x]

end Aux

namespace Config

variable {k : ℕ}

section Params

variable (cfg : Config k)

private lemma deriv1_eq_zero_of_notMem {x : Fin cfg.n → ℤˣ} (hx : x ∉ cfg.Aset) :
    cfg.deriv1 x = 0 := by
  by_contra h
  exact hx (cfg.derivSupp_subset_Aset (mem_supp.mpr h))

private lemma eqCount_Aset : eqCount cfg.Aset = cfg.cval :=
  eqCount_hull cfg.derivSupp_nonempty

private lemma degLE_deriv1 : DegLE cfg.deriv1 k := by
  have h := cfg.deg.deriv cfg.i
  rw [Nat.add_sub_cancel] at h
  exact h

private lemma deriv1_eq_uFlat_mul (x : Fin cfg.n → ℤˣ) :
    cfg.deriv1 x = uFlat cfg.Aset x * cfg.Pfun x :=
  eq_uFlat_mul_param cfg.isFlat_Aset (fun _ hx => cfg.deriv1_eq_zero_of_notMem hx) x

private lemma degLE_Pfun : DegLE cfg.Pfun cfg.sval := by
  refine (degLE_iff_param cfg.isFlat_Aset (fun _ hx => cfg.deriv1_eq_zero_of_notMem hx)
    cfg.sval).mp ?_
  rw [cfg.eqCount_Aset, cfg.cval_add_sval]
  exact cfg.degLE_deriv1

private lemma deriv1_cases (x : Fin cfg.n → ℤˣ) :
    cfg.deriv1 x = 0 ∨ cfg.deriv1 x = 1 ∨ cfg.deriv1 x = -1 :=
  deriv_toReal_cases cfg.f cfg.i x

private lemma uFlat_lift_sq (x : Fin cfg.n → ℤˣ) :
    uFlat cfg.Aset (lift cfg.Aset x) ^ 2 = 1 := by
  have h := uFlat_sq cfg.isFlat_Aset (lift cfg.Aset x)
  rw [ite_eq_left (lift_mem cfg.isFlat_Aset x)] at h
  exact h

private lemma isTernary_Pfun : IsTernary cfg.Pfun := by
  intro x
  show cfg.deriv1 (lift cfg.Aset x) * uFlat cfg.Aset (lift cfg.Aset x) = 0 ∨
    cfg.deriv1 (lift cfg.Aset x) * uFlat cfg.Aset (lift cfg.Aset x) = 1 ∨
    cfg.deriv1 (lift cfg.Aset x) * uFlat cfg.Aset (lift cfg.Aset x) = -1
  rcases eq_one_or_eq_neg_one_of_sq_eq_one (cfg.uFlat_lift_sq x) with h | h <;>
    rcases cfg.deriv1_cases (lift cfg.Aset x) with h' | h' | h' <;>
    simp [h, h']

/-- `𝔼 (D_i f)² = 2^{-c} 𝔼 P²`. -/
private lemma sum_sq_deriv1 :
    ∑ x, cfg.deriv1 x ^ 2 = (1 / 2) ^ cfg.cval * ∑ x, cfg.Pfun x ^ 2 := by
  rw [← cfg.eqCount_Aset]
  exact sum_sq_eq_of_flat cfg.isFlat_Aset fun _ hx => cfg.deriv1_eq_zero_of_notMem hx

/-- `r = 2^s 𝔼 P²`. -/
private lemma rval_mul :
    cfg.rval * 2 ^ Fintype.card (Fin cfg.n) = 2 ^ cfg.sval * ∑ x, cfg.Pfun x ^ 2 := by
  have h1 : infl cfg.f cfg.i = (∑ x, cfg.deriv1 x ^ 2) / 2 ^ Fintype.card (Fin cfg.n) :=
    infl_eq_sum cfg.f cfg.i
  have hk : (2 : ℝ) ^ k = 2 ^ cfg.cval * 2 ^ cfg.sval := by
    rw [← pow_add, cfg.cval_add_sval]
  have hc : (2 : ℝ) ^ cfg.cval * (1 / 2) ^ cfg.cval = 1 := by
    rw [← mul_pow]
    norm_num
  show 2 ^ k * infl cfg.f cfg.i * 2 ^ Fintype.card (Fin cfg.n) = _
  rw [h1, mul_assoc, div_mul_cancel₀ _ two_pow_card_ne_zero, cfg.sum_sq_deriv1, hk]
  linear_combination (2 ^ cfg.sval * ∑ x, cfg.Pfun x ^ 2) * hc

private lemma sum_sq_Pfun :
    ∑ x, cfg.Pfun x ^ 2 = ((univ.filter fun x => cfg.Pfun x ≠ 0).card : ℝ) := by
  rw [sum_sq_eq, sum_sq_fourier_ternary cfg.isTernary_Pfun]

private lemma Pfun_ne_zero_of_mem {x : Fin cfg.n → ℤˣ} (hx : x ∈ cfg.derivSupp) :
    cfg.Pfun x ≠ 0 := by
  have hx' : cfg.deriv1 x ≠ 0 := mem_supp.mp hx
  intro h
  apply hx'
  rw [cfg.deriv1_eq_uFlat_mul x, h, mul_zero]

private lemma exists_Pfun_ne_zero : ∃ x, cfg.Pfun x ≠ 0 := by
  obtain ⟨x, hx⟩ := cfg.derivSupp_nonempty
  exact ⟨x, cfg.Pfun_ne_zero_of_mem hx⟩

private lemma uFlat_ne_zero_of_mem {x : Fin cfg.n → ℤˣ} (hx : x ∈ cfg.Aset) :
    uFlat cfg.Aset x ≠ 0 := by
  intro h
  have h2 := uFlat_sq cfg.isFlat_Aset x
  rw [ite_eq_left hx, h] at h2
  norm_num at h2

private lemma toReal_eq_deriv1 {x : Fin cfg.n → ℤˣ} (h : cfg.deriv1 x ≠ 0) :
    toReal cfg.f x = cfg.deriv1 x * sgn (x cfg.i) :=
  toReal_eq_of_deriv cfg.f cfg.i x h

/-- The case `P² = 1` is impossible: `D_i f` is not nonzero on all of `A`. For `c > 0` this
contradicts Lemma 5, and for `c = 0` it gives `R(f) ≤ 1 + R_k < N`. -/
private lemma not_forall_mem_Aset (hS : Setting k) : ¬ ∀ x ∈ cfg.Aset, cfg.deriv1 x ≠ 0 := by
  intro hall
  have hc := cfg.cval_le
  rcases Nat.eq_zero_or_pos cfg.cval with hc0 | hc0
  · have hAuniv : cfg.Aset = univ := by
      apply Finset.eq_univ_of_card
      have h2 : cfg.Aset.card * 2 ^ cfg.cval = 2 ^ Fintype.card (Fin cfg.n) :=
        card_hull_mul cfg.derivSupp_nonempty
      rw [hc0, pow_zero, mul_one] at h2
      rw [h2, card_cube]
    have hne : ∀ x, cfg.deriv1 x ≠ 0 := fun x => hall x (by rw [hAuniv]; exact mem_univ x)
    obtain ⟨g, hg⟩ : ∃ g : (Fin cfg.n → ℤˣ) → ℤˣ, ∀ x, toReal g x = cfg.deriv1 x :=
      ⟨fun x => cfg.f (Function.update x cfg.i 1), fun x => by
        have hopp := sgn_eq_neg_of_ne ((deriv_toReal_ne_zero_iff cfg.f cfg.i x).mp (hne x))
        show sgn (cfg.f (Function.update x cfg.i 1)) = deriv cfg.i (toReal cfg.f) x
        rw [deriv_toReal, hopp]
        ring⟩
    have hgR := card_relSet_le_R g (cfg.degLE_deriv1.congr fun x => (hg x).symm)
    have hsub : relSet cfg.f ⊆ insert cfg.i (relSet g) := by
      intro j hj
      by_cases hji : j = cfg.i
      · rw [hji]
        exact mem_insert_self _ _
      · refine mem_insert_of_mem (mem_relSet.mpr ?_)
        obtain ⟨x, hx⟩ := mem_relSet.mp hj
        refine ⟨x, fun hgx => hx (sgn_injective ?_)⟩
        have e1 := cfg.toReal_eq_deriv1 (hne (Function.update x j (-x j)))
        have e2 := cfg.toReal_eq_deriv1 (hne x)
        have e3 : toReal g (Function.update x j (-x j)) = toReal g x := congrArg sgn hgx
        rw [hg, hg] at e3
        have hi : Function.update x j (-x j) cfg.i = x cfg.i :=
          Function.update_of_ne (fun h => hji h.symm) _ _
        show toReal cfg.f (Function.update x j (-x j)) = toReal cfg.f x
        rw [e1, e2, e3, hi]
    have h1 := card_le_card hsub
    have h2 := card_insert_le cfg.i (relSet g)
    rw [cfg.card_rel] at h1
    have hf := hS.formula k hS.one_le le_rfl
    have hb := hS.bad
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ', show k - 1 + 1 = k by have := hS.one_le; omega]
    omega
  · have hind : ∀ x, (if x ∈ cfg.Aset then toReal cfg.f x else 0) =
        chi {cfg.i} x * cfg.deriv1 x := by
      intro x
      rw [chi_singleton]
      split_ifs with hx
      · rw [cfg.toReal_eq_deriv1 (hall x hx)]
        ring
      · rw [cfg.deriv1_eq_zero_of_notMem hx, mul_zero]
    have hdeg : DegLE (fun x => if x ∈ cfg.Aset then toReal cfg.f x else 0) (k + 1) := by
      have h := (degLE_chi {cfg.i}).mul cfg.degLE_deriv1
      rw [card_singleton, add_comm] at h
      exact h.congr fun x => (hind x).symm
    have h5 := lemma5 hS.formula cfg.f cfg.deg cfg.card_rel cfg.isFlat_Aset
      (by rw [cfg.eqCount_Aset]; exact hc0) (by rw [cfg.eqCount_Aset]; exact hc) hdeg
    rw [cfg.eqCount_Aset] at h5
    have hf := hS.formula (k + 1 - cfg.cval) (by omega) (by omega)
    rw [hf] at h5
    have hpow : 2 ^ cfg.cval * 2 ^ (k + 1 - cfg.cval - 1) = 2 ^ k := by
      rw [← pow_add, show cfg.cval + (k + 1 - cfg.cval - 1) = k by omega]
    have hb := hS.bad
    have h3 : R (k + 1) + 2 = 3 * 2 ^ k := by
      rw [h5, ← hpow]
      ring
    omega

private lemma not_forall_Pfun_ne_zero (hS : Setting k) : ¬ ∀ x, cfg.Pfun x ≠ 0 := fun h =>
  cfg.not_forall_mem_Aset hS fun x hx => by
    rw [cfg.deriv1_eq_uFlat_mul x]
    exact mul_ne_zero (cfg.uFlat_ne_zero_of_mem hx) (h x)

/-- `s ≥ 1`: for `s = 0` the function `P` is a nonzero constant, so `P² = 1`. -/
private lemma one_le_sval (hS : Setting k) : 1 ≤ cfg.sval := by
  by_contra hs
  have h0 : DegLE cfg.Pfun 0 := by
    have h := cfg.degLE_Pfun
    rw [show cfg.sval = 0 by omega] at h
    exact h
  have hconst : ∀ x, cfg.Pfun x = fourier cfg.Pfun ∅ := fun x => by
    rw [fourier_expansion cfg.Pfun x, sum_eq_single ∅ (fun S _ hS => by
      rw [h0 S (card_pos.mpr (nonempty_iff_ne_empty.mpr hS)), zero_mul]) (by simp), chi_empty,
      mul_one]
  obtain ⟨x₀, hx₀⟩ := cfg.exists_Pfun_ne_zero
  rw [hconst x₀] at hx₀
  exact cfg.not_forall_Pfun_ne_zero hS fun x => by rw [hconst x]; exact hx₀

private lemma parity_deriv1 {S : Finset (Fin cfg.n)} (hS : fourier cfg.deriv1 S ≠ 0) :
    S.card % 2 = k % 2 := by
  have h : fourier (deriv cfg.i (toReal cfg.f)) S ≠ 0 := hS
  rw [fourier_deriv] at h
  split_ifs at h with hi
  · exact absurd rfl h
  · have := parity_of_maximizer cfg.deg cfg.card_rel h
    rw [card_insert_of_notMem hi] at this
    omega

/-- `P` has the parity of `s`. -/
private lemma parity_Pfun {T : Finset (Fin cfg.n)} (hT : fourier cfg.Pfun T ≠ 0) :
    T.card % 2 = cfg.sval % 2 := by
  have hTr : T ⊆ reps cfg.Aset := by
    by_contra h
    exact hT (fourier_eq_zero_of_dependsOn (dependsOn_param cfg.Aset cfg.deriv1) h)
  have hdisj : Disjoint T (univ.filter fun b => rep cfg.Aset b ≠ b) :=
    disjoint_right.mpr fun b hb hbT => (mem_filter.mp hb).2 (mem_reps.mp (hTr hbT))
  have hne : fourier cfg.deriv1 (T ∪ univ.filter fun b => rep cfg.Aset b ≠ b) ≠ 0 := by
    have h1 := fourier_uFlat_mul_union cfg.Aset (dependsOn_param cfg.Aset cfg.deriv1) hTr
    have h2 : fourier cfg.deriv1 (T ∪ univ.filter fun b => rep cfg.Aset b ≠ b) =
        fourier (fun x => uFlat cfg.Aset x * param cfg.Aset cfg.deriv1 x)
          (T ∪ univ.filter fun b => rep cfg.Aset b ≠ b) := by
      congr 1
      funext x
      exact cfg.deriv1_eq_uFlat_mul x
    rw [h2, h1]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hT
  have h := cfg.parity_deriv1 hne
  rw [card_union_of_disjoint hdisj, ← eqCount_eq_card_compl_reps, cfg.eqCount_Aset] at h
  have := cfg.cval_add_sval
  omega

private lemma Pfun_neg (x : Fin cfg.n → ℤˣ) :
    cfg.Pfun (fun j => -x j) = (-1) ^ cfg.sval * cfg.Pfun x :=
  eq_neg_one_pow_mul_of_parity (fun _ hS => cfg.parity_Pfun hS) x

/-- No equation `x_a x_b = ±1` with `a ≠ b` holds on the support of `P`: both indices would be
chosen indices linked on `{D_i f ≠ 0}`, hence in the same block of `A`. -/
private lemma not_linked_supp_Pfun {a b : Fin cfg.n} (hab : a ≠ b)
    (h : ∀ x y, cfg.Pfun x ≠ 0 → cfg.Pfun y ≠ 0 → x a * x b = y a * y b) : False := by
  obtain ⟨x₀, hx₀⟩ := cfg.exists_Pfun_ne_zero
  have hmem : ∀ a b, a ≠ b →
      (∀ x y, cfg.Pfun x ≠ 0 → cfg.Pfun y ≠ 0 → x a * x b = y a * y b) →
      a ∈ reps cfg.Aset := by
    intro a b hab h
    by_contra ha
    have hfl : cfg.Pfun (flip a x₀) = cfg.Pfun x₀ :=
      dependsOn_param cfg.Aset cfg.deriv1 _ _ fun r hr =>
        flip_apply_of_ne' (fun hra : r = a => ha (hra ▸ hr)) x₀
    have h1 := h (flip a x₀) x₀ (by rw [hfl]; exact hx₀) hx₀
    rw [flip_apply_self', flip_apply_of_ne' (Ne.symm hab)] at h1
    exact neg_units_ne_self (x₀ a) (mul_right_cancel h1)
  have ha := hmem a b hab h
  have hb := hmem b a (Ne.symm hab) fun x y hx hy => by
    rw [mul_comm (x b), mul_comm (y b)]
    exact h x y hx hy
  have hlink : Linked cfg.derivSupp a b := fun x hx y hy =>
    h x y (cfg.Pfun_ne_zero_of_mem hx) (cfg.Pfun_ne_zero_of_mem hy)
  have hrep : rep cfg.Aset a = rep cfg.Aset b :=
    rep_eq_rep_iff.mpr ((linked_hull_iff cfg.derivSupp_nonempty).mpr hlink)
  rw [mem_reps.mp ha, mem_reps.mp hb] at hrep
  exact hab hrep

/-- `3/2 ≤ r`: by the integer energy gap `r = 1` or `r ≥ 3/2`, and `r = 1` gives an equation
`x_a = ± x_b` on the support of `P` by the minimum-support structure. -/
private lemma three_halves_le_rval (hS : Setting k) : (3 : ℝ) / 2 ≤ cfg.rval := by
  obtain ⟨x₀, hx₀⟩ := cfg.exists_Pfun_ne_zero
  have hpos := two_pow_card_pos (ι := Fin cfg.n)
  have hr := cfg.rval_mul
  rcases energy_gap cfg.isTernary_Pfun.isIntValued cfg.degLE_Pfun hx₀ with h | h
  · exfalso
    have hmin : 2 ^ cfg.sval * (univ.filter fun x => cfg.Pfun x ≠ 0).card =
        2 ^ Fintype.card (Fin cfg.n) := by
      rw [cfg.sum_sq_Pfun] at h
      exact_mod_cast h
    have : Nonempty (Fin cfg.n) := ⟨cfg.i⟩
    have hpar : ∀ x, cfg.Pfun (fun j => -x j) ≠ 0 ↔ cfg.Pfun x ≠ 0 := fun x => by
      rw [cfg.Pfun_neg x]
      exact ⟨fun h' => right_ne_zero_of_mul h',
        fun h' => mul_ne_zero (pow_ne_zero _ (by norm_num)) h'⟩
    obtain ⟨c, Bs, ε, rp, C, -, hB, -, hcount, hPf⟩ :=
      minSupport_structure_of_parity cfg.degLE_Pfun hmin hpar
    have hs := cfg.one_le_sval hS
    obtain ⟨B, hBmem⟩ : Bs.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      rw [Finset.sum_empty] at hcount
      omega
    have hBc := hB.1 B hBmem
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
    refine cfg.not_linked_supp_Pfun hab fun x y hx hy => ?_
    have hfx : InBlockFlat ∅ c Bs ε x := by
      by_contra hc
      exact hx (by rw [hPf x, ite_eq_right hc])
    have hfy : InBlockFlat ∅ c Bs ε y := by
      by_contra hc
      exact hy (by rw [hPf y, ite_eq_right hc])
    have e1 := hfx.2 B hBmem a ha b hb
    have e2 := hfy.2 B hBmem a ha b hb
    rw [units_mul_eq_mul_iff]
    calc x a * y a = ε a * x a * (ε a * y a) := by
          rw [mul_mul_mul_comm, Int.units_mul_self, one_mul]
      _ = ε b * x b * (ε b * y b) := by rw [e1, e2]
      _ = x b * y b := by rw [mul_mul_mul_comm, Int.units_mul_self, one_mul]
  · rw [← hr] at h
    have h' : (3 / 2 : ℝ) * 2 ^ Fintype.card (Fin cfg.n) ≤
        cfg.rval * 2 ^ Fintype.card (Fin cfg.n) := by
      linarith
    exact le_of_mul_le_mul_right h' hpos

/-- `s ≥ 2`: for `s = 1` the odd linear form `P` has either a single coefficient, and then
`P² = 1`, or all coefficients of absolute value at most `1/2`, and then `r ≤ 1`. -/
private lemma two_le_sval (hS : Setting k) : 2 ≤ cfg.sval := by
  have h1 := cfg.one_le_sval hS
  by_contra hs
  have hs1 : cfg.sval = 1 := by omega
  have hdeg : DegLE cfg.Pfun 1 := by
    have h := cfg.degLE_Pfun
    rw [hs1] at h
    exact h
  have hodd : fourier cfg.Pfun ∅ = 0 := by
    by_contra h
    have := cfg.parity_Pfun h
    rw [hs1, card_empty] at this
    norm_num at this
  obtain ⟨hge, hsum⟩ := odd_linear_coeffs cfg.isTernary_Pfun hdeg hodd
  have hexp := OddLinear.eq_sum_fourier_singleton_mul_sgn hdeg hodd
  have hsq : ∑ x, cfg.Pfun x ^ 2 =
      2 ^ Fintype.card (Fin cfg.n) * ∑ j, fourier cfg.Pfun {j} ^ 2 := by
    have h2 : ∀ x, cfg.Pfun x ^ 2 =
        ∑ j, fourier cfg.Pfun {j} * (cfg.Pfun x * chi {j} x) := by
      intro x
      calc cfg.Pfun x ^ 2 = cfg.Pfun x * ∑ j, fourier cfg.Pfun {j} * sgn (x j) := by
            rw [← hexp x, sq]
        _ = _ := by
            rw [mul_sum]
            refine sum_congr rfl fun j _ => ?_
            rw [chi_singleton]
            ring
    rw [sum_congr rfl fun x _ => h2 x, sum_comm, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum, sum_mul_chi_eq]
    ring
  have hr := cfg.rval_mul
  rw [hs1, pow_one, hsq] at hr
  have hpos := two_pow_card_pos (ι := Fin cfg.n)
  have hrc : cfg.rval = 2 * ∑ j, fourier cfg.Pfun {j} ^ 2 := by
    have h3 : cfg.rval * 2 ^ Fintype.card (Fin cfg.n) =
        (2 * ∑ j, fourier cfg.Pfun {j} ^ 2) * 2 ^ Fintype.card (Fin cfg.n) := by
      rw [hr]
      ring
    exact mul_right_cancel₀ hpos.ne' h3
  have h32 := cfg.three_halves_le_rval hS
  by_cases hbig : ∃ j₀, 1 / 2 < |fourier cfg.Pfun {j₀}|
  · obtain ⟨j₀, hj₀⟩ := hbig
    have hzero : ∀ j, j ≠ j₀ → fourier cfg.Pfun {j} = 0 := by
      intro j hj
      by_contra hcj
      have h3 := hge j hcj
      have h4 : |fourier cfg.Pfun {j₀}| + |fourier cfg.Pfun {j}| ≤
          ∑ j, |fourier cfg.Pfun {j}| := by
        have h5 := sum_le_sum_of_subset_of_nonneg (subset_univ {j₀, j})
          (f := fun j => |fourier cfg.Pfun {j}|) fun _ _ _ => abs_nonneg _
        rw [sum_pair (Ne.symm hj)] at h5
        exact h5
      linarith
    apply cfg.not_forall_Pfun_ne_zero hS
    intro x
    rw [hexp x, sum_eq_single j₀ (fun j _ hj => by rw [hzero j hj, zero_mul]) (by simp)]
    refine mul_ne_zero (fun h => ?_) (sgn_ne_zero _)
    rw [h, abs_zero] at hj₀
    linarith
  · have hsmall : ∀ j, |fourier cfg.Pfun {j}| ≤ 1 / 2 := fun j =>
      le_of_not_gt fun h => hbig ⟨j, h⟩
    have h3 : ∑ j, fourier cfg.Pfun {j} ^ 2 ≤ 1 / 2 := by
      calc ∑ j, fourier cfg.Pfun {j} ^ 2 ≤ ∑ j, 1 / 2 * |fourier cfg.Pfun {j}| :=
            sum_le_sum fun j _ => by
              rw [← sq_abs]
              nlinarith [hsmall j, abs_nonneg (fourier cfg.Pfun {j})]
        _ = 1 / 2 * ∑ j, |fourier cfg.Pfun {j}| := by rw [mul_sum]
        _ ≤ 1 / 2 := by linarith
    linarith

/-- `r ≤ 2^s`, since `P² ≤ 1`. -/
private lemma rval_le_two_pow : cfg.rval ≤ 2 ^ cfg.sval := by
  have hr := cfg.rval_mul
  have hpos := two_pow_card_pos (ι := Fin cfg.n)
  have hle : ∑ x, cfg.Pfun x ^ 2 ≤ 2 ^ Fintype.card (Fin cfg.n) := by
    calc ∑ x, cfg.Pfun x ^ 2 ≤ ∑ _x : Fin cfg.n → ℤˣ, (1 : ℝ) :=
          sum_le_sum fun x _ => by
            rw [cfg.isTernary_Pfun.sq x]
            split_ifs <;> norm_num
      _ = 2 ^ Fintype.card (Fin cfg.n) := by
          rw [sum_const, card_univ, card_cube, nsmul_eq_mul, mul_one]
          norm_num
  have h' : cfg.rval * 2 ^ Fintype.card (Fin cfg.n) ≤
      2 ^ cfg.sval * 2 ^ Fintype.card (Fin cfg.n) := by
    rw [hr]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  exact le_of_mul_le_mul_right h' hpos

/-- `h ≤ 2 s r`: each relevant variable of `P` has derivative energy at least `2^{-s-1}`, and the
total derivative energy is at most `s 𝔼 P²`. -/
private lemma hval_le : (cfg.hval : ℝ) ≤ 2 * cfg.sval * cfg.rval := by
  have h := card_rel_ternary_le cfg.isTernary_Pfun cfg.degLE_Pfun (rel cfg.Pfun)
    (fun j hj => mem_rel_iff_occurs.mp hj)
  rw [← cfg.sum_sq_Pfun] at h
  have hr := cfg.rval_mul
  have hpos := two_pow_card_pos (ι := Fin cfg.n)
  have h' : (cfg.hval : ℝ) * 2 ^ Fintype.card (Fin cfg.n) ≤
      2 * cfg.sval * cfg.rval * 2 ^ Fintype.card (Fin cfg.n) := by
    calc (cfg.hval : ℝ) * 2 ^ Fintype.card (Fin cfg.n)
        ≤ 2 ^ (cfg.sval + 1) * cfg.sval * ∑ x, cfg.Pfun x ^ 2 := h
      _ = 2 * cfg.sval * (2 ^ cfg.sval * ∑ x, cfg.Pfun x ^ 2) := by ring
      _ = 2 * cfg.sval * cfg.rval * 2 ^ Fintype.card (Fin cfg.n) := by
          rw [← hr]
          ring
  exact le_of_mul_le_mul_right h' hpos

/-- `N r ≤ (k+1) 2^k`: by the choice of `i`, `N Inf_i(f) ≤ ∑_j Inf_j(f) ≤ d = k + 1`. -/
private lemma card_mul_rval_le : (R (k + 1) : ℝ) * cfg.rval ≤ (k + 1) * 2 ^ k := by
  have hinfl : ∀ j, infl cfg.f j =
      ∑ T : Finset (Fin cfg.n), (if j ∈ T then fourier (toReal cfg.f) T ^ 2 else 0) :=
    fun j => by rw [infl_eq_sum_fourier, sum_filter]
  have h1 : ((relSet cfg.f).card : ℝ) * infl cfg.f cfg.i ≤ ∑ j ∈ relSet cfg.f, infl cfg.f j := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun j hj => cfg.min_infl cfg.f j cfg.deg cfg.card_rel hj
  have h2 : ∑ j ∈ relSet cfg.f, infl cfg.f j ≤ ∑ j, infl cfg.f j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => by
      unfold infl
      positivity
  have h3 : ∑ j, infl cfg.f j ≤ (k : ℝ) + 1 := by
    simp_rw [hinfl]
    have := total_influence_le cfg.f cfg.deg
    push_cast at this
    exact this
  rw [cfg.card_rel] at h1
  have h4 : (R (k + 1) : ℝ) * infl cfg.f cfg.i ≤ k + 1 := by linarith
  show (R (k + 1) : ℝ) * (2 ^ k * infl cfg.f cfg.i) ≤ (k + 1) * 2 ^ k
  calc (R (k + 1) : ℝ) * (2 ^ k * infl cfg.f cfg.i)
      = 2 ^ k * ((R (k + 1) : ℝ) * infl cfg.f cfg.i) := by ring
    _ ≤ 2 ^ k * (k + 1) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = (k + 1) * 2 ^ k := by ring

end Params

/-- **The bounds (10).** The optimal configuration satisfies the basic inequalities relating
`s = k - c`, `r = 2^k Inf_i f`, `h = R(P)` and `N = R_{k+1}`. -/
theorem params (cfg : Config k) (hS : Setting k) :
    2 ≤ cfg.sval ∧ (3 : ℝ) / 2 ≤ cfg.rval ∧ cfg.rval ≤ 2 ^ cfg.sval ∧
      (cfg.hval : ℝ) ≤ 2 * cfg.sval * cfg.rval ∧
      (R (k + 1) : ℝ) * cfg.rval ≤ (k + 1) * 2 ^ k :=
  ⟨cfg.two_le_sval hS, cfg.three_halves_le_rval hS, cfg.rval_le_two_pow, cfg.hval_le,
    cfg.card_mul_rval_le⟩

end Config

end MaximalRelevantVariables
