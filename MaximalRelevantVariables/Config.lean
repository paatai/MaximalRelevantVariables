module

public import MaximalRelevantVariables.Cube
public import MaximalRelevantVariables.BlockFlat

/-!
# The optimal configuration of Section 4

At the first degree `d = k + 1` where the formula fails, the paper fixes a Boolean function `f` of
degree at most `d` with `R(f) = N` relevant variables and an index `i ∈ R(f)` chosen so that
`Inf_i(f)` is least, then `R(D_i f)` least, then the number `c` of independent equations
`x_a x_b = ±1` on `{D_i f ≠ 0}` is greatest. This file packages that choice and its parameters.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MaximalRelevantVariables

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Rename

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private def cubeEmb (e : ι ≃ κ) : (ι → ℤˣ) ↪ (κ → ℤˣ) :=
  ⟨fun x k => x (e.symm k), fun x y h => funext fun i => by simpa using congrFun h (e i)⟩

private lemma cubeEmb_apply (e : ι ≃ κ) (x : ι → ℤˣ) (k : κ) : cubeEmb e x k = x (e.symm k) :=
  rfl

private lemma supp_comp (e : ι ≃ κ) (φ : (ι → ℤˣ) → ℝ) :
    supp (fun w : κ → ℤˣ => φ (fun j => w (e j))) = (supp φ).map (cubeEmb e) := by
  ext w
  simp only [mem_supp, Finset.mem_map]
  constructor
  · exact fun hw => ⟨fun j => w (e j), hw, funext fun k => by simp [cubeEmb_apply]⟩
  · rintro ⟨x, hx, rfl⟩
    simpa [cubeEmb_apply] using hx

private lemma rel_comp (e : ι ≃ κ) (φ : (ι → ℤˣ) → ℝ) :
    rel (fun w : κ → ℤˣ => φ (fun j => w (e j))) = (rel φ).map e.toEmbedding := by
  ext k
  have hflip : ∀ w : κ → ℤˣ,
      (fun j => flip k w (e j)) = flip (e.symm k) (fun j => w (e j)) := fun w => by
    funext j
    by_cases hj : j = e.symm k
    · subst hj
      simp [flip]
    · have hk : e j ≠ k := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
      simp [flip, Function.update_of_ne hj, Function.update_of_ne hk]
  rw [Finset.mem_map_equiv, mem_rel, mem_rel]
  simp only [hflip]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨_, hw⟩
  · rintro ⟨x, hx⟩
    refine ⟨cubeEmb e x, ?_⟩
    simpa [cubeEmb_apply] using hx

private lemma linked_map_cubeEmb (e : ι ≃ κ) (S : Finset (ι → ℤˣ)) (a b : κ) :
    Linked (S.map (cubeEmb e)) a b ↔ Linked S (e.symm a) (e.symm b) := by
  simp only [Linked, Finset.forall_mem_map, cubeEmb_apply]

private lemma card_blocks_map_cubeEmb (e : ι ≃ κ) (S : Finset (ι → ℤˣ)) :
    (blocks (S.map (cubeEmb e))).card = (blocks S).card := by
  classical
  refine Finset.card_nbij' (fun B => B.map e.symm.toEmbedding) (fun B => B.map e.toEmbedding)
    (fun B hB => ?_) (fun B hB => ?_) (fun B _ => ?_) (fun B _ => ?_)
  · obtain ⟨a, rfl⟩ := mem_blocks.mp (Finset.mem_coe.mp hB)
    refine Finset.mem_coe.mpr (mem_blocks.mpr ⟨e.symm a, ?_⟩)
    ext b
    simp [Finset.mem_map_equiv, linked_map_cubeEmb]
  · obtain ⟨a, rfl⟩ := mem_blocks.mp (Finset.mem_coe.mp hB)
    refine Finset.mem_coe.mpr (mem_blocks.mpr ⟨e a, ?_⟩)
    ext b
    simp [Finset.mem_map_equiv, linked_map_cubeEmb]
  · ext b
    simp [Finset.mem_map_equiv]
  · ext b
    simp [Finset.mem_map_equiv]

private lemma eqCount_map_cubeEmb (e : ι ≃ κ) (S : Finset (ι → ℤˣ)) :
    eqCount (S.map (cubeEmb e)) = eqCount S := by
  unfold eqCount
  rw [card_blocks_map_cubeEmb, Fintype.card_congr e]

lemma deriv_toReal_comap (e : ι ≃ κ) (f : (ι → ℤˣ) → ℤˣ) (i : ι) :
    deriv (e i) (toReal (comap e f)) = fun w => deriv i (toReal f) (fun j => w (e j)) := by
  funext w
  have hupd : ∀ v : ℤˣ, (fun j => Function.update w (e i) v (e j)) =
      Function.update (fun j => w (e j)) i v := fun v =>
    Function.update_comp_eq_of_injective w e.injective i v
  simp only [deriv, toReal, comap, hupd]

end Rename

/-- The influence is invariant under a renaming of the variables. -/
lemma infl_comap (e : ι ≃ κ) (f : (ι → ℤˣ) → ℤˣ) (i : ι)
    [Fintype κ] [DecidableEq κ] : infl (comap e f) (e i) = infl f i := by
  unfold infl
  rw [deriv_toReal_comap, supp_comp, Finset.card_map, Fintype.card_congr e]

/-- The number of relevant variables of the derivative is invariant under renaming. -/
lemma card_rel_deriv_comap (e : ι ≃ κ) (f : (ι → ℤˣ) → ℤˣ) (i : ι)
    [Fintype κ] [DecidableEq κ] :
    (rel (deriv (e i) (toReal (comap e f)))).card = (rel (deriv i (toReal f))).card := by
  rw [deriv_toReal_comap, rel_comp, Finset.card_map]

/-- The number of independent equations on the support of the derivative is invariant under
renaming. -/
lemma eqCount_supp_deriv_comap (e : ι ≃ κ) (f : (ι → ℤˣ) → ℤˣ) (i : ι)
    [Fintype κ] [DecidableEq κ] :
    eqCount (supp (deriv (e i) (toReal (comap e f)))) =
      eqCount (supp (deriv i (toReal f))) := by
  rw [deriv_toReal_comap, supp_comp, eqCount_map_cubeEmb]

section Extremal

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma exists_infl_mul_two_pow_eq (g : (κ → ℤˣ) → ℤˣ) {d : ℕ} (hg : DegLE (toReal g) d)
    (j : κ) : ∃ z : ℕ, infl g j * 2 ^ (2 * d + 1) = z := by
  obtain ⟨z, hz⟩ := weight_grid (isTernary_deriv_toReal g j)
    ((hg.deriv j).mono (by omega : d - 1 ≤ d + 1)) (Nat.le_add_left 1 d)
  rw [show 2 * (d + 1) - 1 = 2 * d + 1 by omega] at hz
  have hz' : ((supp (deriv j (toReal g))).card : ℝ) * 2 ^ (2 * d + 1) =
      z * 2 ^ Fintype.card κ := by
    exact_mod_cast hz
  refine ⟨z, ?_⟩
  rw [infl, div_mul_eq_mul_div, hz', mul_div_cancel_right₀ _ two_pow_card_ne_zero]

lemma eqCount_supp_deriv_le (g : (κ → ℤˣ) → ℤˣ) {k : ℕ} (hg : DegLE (toReal g) (k + 1))
    {j : κ} (hj : j ∈ relSet g) : eqCount (supp (deriv j (toReal g))) ≤ k := by
  obtain ⟨x₀, hx₀⟩ := (isRel_iff_exists_deriv g j).mp (mem_relSet.mp hj)
  have hne : (supp (deriv j (toReal g))).Nonempty := ⟨x₀, mem_supp.mpr hx₀⟩
  have hd : DegLE (deriv j (toReal g)) k := by simpa using hg.deriv j
  have h1 : 2 ^ Fintype.card κ ≤ 2 ^ k * (supp (deriv j (toReal g))).card :=
    card_support_ge hd hx₀
  have h2 := card_hull_mul hne
  have h3 := Finset.card_le_card (subset_hull (supp (deriv j (toReal g))))
  have hpos : 0 < (hull (supp (deriv j (toReal g)))).card :=
    Finset.card_pos.mpr (hne.mono (subset_hull _))
  have h4 : (hull (supp (deriv j (toReal g)))).card * 2 ^ eqCount (supp (deriv j (toReal g))) ≤
      (hull (supp (deriv j (toReal g)))).card * 2 ^ k := by
    rw [h2, mul_comm]
    exact h1.trans (Nat.mul_le_mul_left _ h3)
  exact (Nat.pow_le_pow_iff_right one_lt_two).mp (Nat.le_of_mul_le_mul_left h4 hpos)

end Extremal

/-- The optimal configuration at degree `k + 1`: a Boolean function `f` with the maximal number of
relevant variables and a relevant index `i` that is lexicographically optimal for
`(Inf_i(f), R(D_i f), -c)`. -/
structure Config (k : ℕ) where
  /-- The number of variables. -/
  n : ℕ
  /-- The Boolean function. -/
  f : (Fin n → ℤˣ) → ℤˣ
  /-- The chosen relevant index. -/
  i : Fin n
  /-- The degree is at most `k + 1`. -/
  deg : DegLE (toReal f) (k + 1)
  /-- `f` has `R_{k+1}` relevant variables. -/
  card_rel : (relSet f).card = R (k + 1)
  /-- `i` is relevant. -/
  irel : i ∈ relSet f
  /-- The influence of `i` is least over all Boolean functions with `R_{k+1}` relevant variables. -/
  min_infl : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (g : (κ → ℤˣ) → ℤˣ) (j : κ),
    DegLE (toReal g) (k + 1) → (relSet g).card = R (k + 1) → j ∈ relSet g →
    infl f i ≤ infl g j
  /-- `R(D_i f)` is least among those of least influence. -/
  min_relDeriv : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (g : (κ → ℤˣ) → ℤˣ) (j : κ),
    DegLE (toReal g) (k + 1) → (relSet g).card = R (k + 1) → j ∈ relSet g →
    infl g j ≤ infl f i →
    (rel (deriv i (toReal f))).card ≤ (rel (deriv j (toReal g))).card
  /-- `c` is greatest among those of least influence and least `R(D_i f)`. -/
  max_c : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (g : (κ → ℤˣ) → ℤˣ) (j : κ),
    DegLE (toReal g) (k + 1) → (relSet g).card = R (k + 1) → j ∈ relSet g →
    infl g j ≤ infl f i → (rel (deriv j (toReal g))).card ≤ (rel (deriv i (toReal f))).card →
    eqCount (supp (deriv j (toReal g))) ≤ eqCount (supp (deriv i (toReal f)))

/-- The optimal configuration exists. -/
theorem nonempty_config (k : ℕ) : Nonempty (Config k) := by
  classical
  let P₁ : ℕ → Prop := fun m => ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
    (g : (κ → ℤˣ) → ℤˣ) (j : κ), DegLE (toReal g) (k + 1) ∧ (relSet g).card = R (k + 1) ∧
      j ∈ relSet g ∧ infl g j * 2 ^ (2 * (k + 1) + 1) = m
  have h₁ : ∃ m, P₁ m := by
    obtain ⟨n, f, hf, hcard⟩ := exists_extremizer (k + 1)
    obtain ⟨j, hj⟩ : (relSet f).Nonempty := by
      rw [← Finset.card_pos, hcard]
      exact one_le_R (Nat.le_add_left 1 k)
    obtain ⟨z, hz⟩ := exists_infl_mul_two_pow_eq f hf j
    exact ⟨z, Fin n, inferInstance, inferInstance, f, j, hf, hcard, hj, hz⟩
  let P₂ : ℕ → Prop := fun m => ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
    (g : (κ → ℤˣ) → ℤˣ) (j : κ), DegLE (toReal g) (k + 1) ∧ (relSet g).card = R (k + 1) ∧
      j ∈ relSet g ∧ infl g j * 2 ^ (2 * (k + 1) + 1) = Nat.find h₁ ∧
      (rel (deriv j (toReal g))).card = m
  have h₂ : ∃ m, P₂ m := by
    obtain ⟨κ, _, _, g, j, hg, hcard, hj, hz⟩ := Nat.find_spec h₁
    exact ⟨_, κ, inferInstance, inferInstance, g, j, hg, hcard, hj, hz, rfl⟩
  let P₃ : ℕ → Prop := fun m => ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
    (g : (κ → ℤˣ) → ℤˣ) (j : κ), DegLE (toReal g) (k + 1) ∧ (relSet g).card = R (k + 1) ∧
      j ∈ relSet g ∧ infl g j * 2 ^ (2 * (k + 1) + 1) = Nat.find h₁ ∧
      (rel (deriv j (toReal g))).card = Nat.find h₂ ∧ eqCount (supp (deriv j (toReal g))) = m
  obtain ⟨m, hm⟩ : ∃ m, P₃ m := by
    obtain ⟨κ, _, _, g, j, hg, hcard, hj, hz, hr⟩ := Nat.find_spec h₂
    exact ⟨_, κ, inferInstance, inferInstance, g, j, hg, hcard, hj, hz, hr, rfl⟩
  have hmk : m ≤ k := by
    obtain ⟨κ, _, _, g, j, hg, -, hj, -, -, rfl⟩ := hm
    exact eqCount_supp_deriv_le g hg hj
  obtain ⟨κ, _, _, g, j, hg, hcard, hj, hz, hr, hc⟩ := Nat.findGreatest_spec hmk hm
  have hmin : ∀ {κ' : Type} [Fintype κ'] [DecidableEq κ'] (g' : (κ' → ℤˣ) → ℤˣ) (j' : κ'),
      DegLE (toReal g') (k + 1) → (relSet g').card = R (k + 1) → j' ∈ relSet g' →
      infl g j ≤ infl g' j' := by
    intro κ' _ _ g' j' hg' hcard' hj'
    obtain ⟨z', hz'⟩ := exists_infl_mul_two_pow_eq g' hg' j'
    have hle : Nat.find h₁ ≤ z' :=
      Nat.find_min' h₁ ⟨κ', inferInstance, inferInstance, g', j', hg', hcard', hj', hz'⟩
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ (2 * (k + 1) + 1))
    rw [hz, hz']
    exact_mod_cast hle
  have hinfl : ∀ {κ' : Type} [Fintype κ'] [DecidableEq κ'] (g' : (κ' → ℤˣ) → ℤˣ) (j' : κ'),
      DegLE (toReal g') (k + 1) → (relSet g').card = R (k + 1) → j' ∈ relSet g' →
      infl g' j' ≤ infl g j → infl g' j' * 2 ^ (2 * (k + 1) + 1) = Nat.find h₁ := by
    intro κ' _ _ g' j' hg' hcard' hj' hle
    rw [le_antisymm hle (hmin g' j' hg' hcard' hj'), hz]
  have hrel : ∀ {κ' : Type} [Fintype κ'] [DecidableEq κ'] (g' : (κ' → ℤˣ) → ℤˣ) (j' : κ'),
      DegLE (toReal g') (k + 1) → (relSet g').card = R (k + 1) → j' ∈ relSet g' →
      infl g' j' ≤ infl g j → Nat.find h₂ ≤ (rel (deriv j' (toReal g'))).card := by
    intro κ' _ _ g' j' hg' hcard' hj' hle
    exact Nat.find_min' h₂ ⟨κ', inferInstance, inferInstance, g', j', hg', hcard', hj',
      hinfl g' j' hg' hcard' hj' hle, rfl⟩
  obtain ⟨e⟩ : Nonempty (κ ≃ Fin (Fintype.card κ)) := ⟨Fintype.equivFin κ⟩
  refine ⟨{
    n := Fintype.card κ
    f := comap e g
    i := e j
    deg := hg.comap e
    card_rel := (card_relSet_comap e g).trans hcard
    irel := mem_relSet.mpr ((isRel_comap e g j).mpr (mem_relSet.mp hj))
    min_infl := ?_
    min_relDeriv := ?_
    max_c := ?_ }⟩
  · intro κ' _ _ g' j' hg' hcard' hj'
    rw [infl_comap]
    exact hmin g' j' hg' hcard' hj'
  · intro κ' _ _ g' j' hg' hcard' hj' hle
    rw [infl_comap] at hle
    rw [card_rel_deriv_comap, hr]
    exact hrel g' j' hg' hcard' hj' hle
  · intro κ' _ _ g' j' hg' hcard' hj' hle hle'
    rw [infl_comap] at hle
    rw [card_rel_deriv_comap, hr] at hle'
    rw [eqCount_supp_deriv_comap, hc]
    exact Nat.le_findGreatest (eqCount_supp_deriv_le g' hg' hj')
      ⟨κ', inferInstance, inferInstance, g', j', hg', hcard', hj', hinfl g' j' hg' hcard' hj' hle,
        le_antisymm hle' (hrel g' j' hg' hcard' hj' hle), rfl⟩

namespace Config

variable {k : ℕ} (cfg : Config k)

/-- The support `{D_i f ≠ 0}` of the derivative. -/
noncomputable def derivSupp : Finset (Fin cfg.n → ℤˣ) := supp (deriv cfg.i (toReal cfg.f))

/-- The derivative `D_i f`. -/
noncomputable def deriv1 : (Fin cfg.n → ℤˣ) → ℝ := deriv cfg.i (toReal cfg.f)

/-- The set `A` given by the equations `x_a x_b = ±1` on `{D_i f ≠ 0}`. -/
noncomputable def Aset : Finset (Fin cfg.n → ℤˣ) := hull cfg.derivSupp

/-- The number `c` of independent equations. -/
noncomputable def cval : ℕ := eqCount cfg.derivSupp

/-- `s = k - c`. -/
noncomputable def sval : ℕ := k - cfg.cval

/-- The parameter function `P = D_i f / u_A`. -/
noncomputable def Pfun : (Fin cfg.n → ℤˣ) → ℝ := param cfg.Aset cfg.deriv1

/-- `h = R(P)`. -/
noncomputable def hval : ℕ := (rel cfg.Pfun).card

/-- `r = 2^k Inf_i(f) = 2^s 𝔼_A P²`. -/
noncomputable def rval : ℝ := 2 ^ k * infl cfg.f cfg.i

lemma derivSupp_nonempty : cfg.derivSupp.Nonempty := by
  obtain ⟨x, hx⟩ := (isRel_iff_exists_deriv cfg.f cfg.i).mp (mem_relSet.mp cfg.irel)
  exact ⟨x, mem_supp.mpr hx⟩

lemma isFlat_Aset : IsFlat cfg.Aset :=
  isFlat_hull cfg.derivSupp_nonempty

/-- `{D_i f ≠ 0} ⊆ A` and `A` is given by the equations valid on it. -/
lemma derivSupp_subset_Aset : cfg.derivSupp ⊆ cfg.Aset :=
  subset_hull _

lemma cval_le : cfg.cval ≤ k :=
  eqCount_supp_deriv_le cfg.f cfg.deg cfg.irel

lemma cval_add_sval : cfg.cval + cfg.sval = k := by
  have h := cfg.cval_le
  show cfg.cval + (k - cfg.cval) = k
  omega

end Config

end MaximalRelevantVariables
