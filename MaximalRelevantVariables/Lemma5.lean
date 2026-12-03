module

public import MaximalRelevantVariables.Config
public import MaximalRelevantVariables.Lemma4
public import MaximalRelevantVariables.BlockFlat
public import MaximalRelevantVariables.PartitionBound

/-!
# Lemma 5: the doubling identity on a flat

If a maximizer `f` of degree `d = k+1` restricts to a function of the same degree on a flat `F`
with `t` independent equations (`0 < t ≤ k`), then `R_d + 2 = 2^t (R_{d-t} + 2)`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MaximalRelevantVariables

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Lemma5

/-! ### Lower bounds for the number of equations -/

private lemma eqCount_le_of_subset {S T : Finset (ι → ℤˣ)} (hS : S.Nonempty) (hST : S ⊆ T) :
    eqCount T ≤ eqCount S := by
  have h1 := card_hull_mul hS
  have h2 := card_hull_mul (hS.mono hST)
  have h3 : (hull S).card ≤ (hull T).card := card_le_card (hull_mono hS hST)
  have hpos : 0 < (hull S).card := card_pos.mpr (hS.mono (subset_hull S))
  have h4 : (hull S).card * 2 ^ eqCount T ≤ (hull S).card * 2 ^ eqCount S :=
    calc (hull S).card * 2 ^ eqCount T ≤ (hull T).card * 2 ^ eqCount T :=
          Nat.mul_le_mul_right _ h3
      _ = (hull S).card * 2 ^ eqCount S := by rw [h1, h2]
  exact (Nat.pow_le_pow_iff_right one_lt_two).mp (Nat.le_of_mul_le_mul_left h4 hpos)

private lemma one_le_eqCount {S : Finset (ι → ℤˣ)} (hS : S.Nonempty) (h : hull S ≠ univ) :
    1 ≤ eqCount S := by
  by_contra h0
  have h1 := card_hull_mul hS
  rw [show eqCount S = 0 by omega, pow_zero, mul_one] at h1
  exact h (eq_univ_of_card _ (h1.trans card_cube.symm))

section Prod

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The points of the cube on `ι ⊕ κ` whose two parts lie in `A` and in `B`. -/
private def prodSet (A : Finset (ι → ℤˣ)) (B : Finset (κ → ℤˣ)) : Finset (ι ⊕ κ → ℤˣ) :=
  (A ×ˢ B).map (Equiv.sumArrowEquivProdArrow ι κ ℤˣ).symm.toEmbedding

private lemma mem_prodSet {A : Finset (ι → ℤˣ)} {B : Finset (κ → ℤˣ)} {w : ι ⊕ κ → ℤˣ} :
    w ∈ prodSet A B ↔ (fun a => w (Sum.inl a)) ∈ A ∧ (fun b => w (Sum.inr b)) ∈ B := by
  rw [prodSet, mem_map_equiv, Equiv.symm_symm, mem_product]
  rfl

private lemma card_prodSet (A : Finset (ι → ℤˣ)) (B : Finset (κ → ℤˣ)) :
    (prodSet A B).card = A.card * B.card := by
  rw [prodSet, card_map, card_product]

private lemma prodSet_nonempty {A : Finset (ι → ℤˣ)} {B : Finset (κ → ℤˣ)} (hA : A.Nonempty)
    (hB : B.Nonempty) : (prodSet A B).Nonempty := by
  obtain ⟨x, hx⟩ := hA
  obtain ⟨y, hy⟩ := hB
  exact ⟨Sum.elim x y, mem_prodSet.mpr ⟨hx, hy⟩⟩

private lemma hull_prodSet_subset {A : Finset (ι → ℤˣ)} {B : Finset (κ → ℤˣ)} (hA : A.Nonempty)
    (hB : B.Nonempty) : hull (prodSet A B) ⊆ prodSet (hull A) (hull B) := by
  intro z hz
  rw [mem_hull] at hz
  obtain ⟨x₀, hx₀⟩ := hA
  obtain ⟨y₀, hy₀⟩ := hB
  rw [mem_prodSet, mem_hull, mem_hull]
  constructor
  · intro a b hab x hx
    have hlink : Linked (prodSet A B) (Sum.inl a) (Sum.inl b) := fun w hw w' hw' =>
      hab _ (mem_prodSet.mp hw).1 _ (mem_prodSet.mp hw').1
    exact hz _ _ hlink (Sum.elim x y₀) (mem_prodSet.mpr ⟨hx, hy₀⟩)
  · intro a b hab y hy
    have hlink : Linked (prodSet A B) (Sum.inr a) (Sum.inr b) := fun w hw w' hw' =>
      hab _ (mem_prodSet.mp hw).2 _ (mem_prodSet.mp hw').2
    exact hz _ _ hlink (Sum.elim x₀ y) (mem_prodSet.mpr ⟨hx₀, hy⟩)

/-- The equations of the two factors stay independent in a product. -/
private lemma eqCount_prodSet {A : Finset (ι → ℤˣ)} {B : Finset (κ → ℤˣ)} (hA : A.Nonempty)
    (hB : B.Nonempty) : eqCount A + eqCount B ≤ eqCount (prodSet A B) := by
  have h1 := card_hull_mul hA
  have h2 := card_hull_mul hB
  have h3 := card_hull_mul (prodSet_nonempty hA hB)
  rw [Fintype.card_sum, pow_add] at h3
  have h4 : (hull (prodSet A B)).card ≤ (hull A).card * (hull B).card :=
    (card_le_card (hull_prodSet_subset hA hB)).trans_eq (card_prodSet _ _)
  have hpos : 0 < (hull A).card * (hull B).card :=
    Nat.mul_pos (card_pos.mpr (hA.mono (subset_hull A))) (card_pos.mpr (hB.mono (subset_hull B)))
  have h5 : (hull A).card * (hull B).card * 2 ^ (eqCount A + eqCount B) ≤
      (hull A).card * (hull B).card * 2 ^ eqCount (prodSet A B) :=
    calc (hull A).card * (hull B).card * 2 ^ (eqCount A + eqCount B)
        = ((hull A).card * 2 ^ eqCount A) * ((hull B).card * 2 ^ eqCount B) := by ring
      _ = (hull (prodSet A B)).card * 2 ^ eqCount (prodSet A B) := by rw [h1, h2, h3]
      _ ≤ (hull A).card * (hull B).card * 2 ^ eqCount (prodSet A B) :=
          Nat.mul_le_mul_right _ h4
  exact (Nat.pow_le_pow_iff_right one_lt_two).mp (Nat.le_of_mul_le_mul_left h5 hpos)

end Prod

/-! ### The functions `G_e` -/

/-- The points of the cube on two indices whose two signs are equal. -/
private def pairEq : Finset (Fin 2 → ℤˣ) := univ.filter fun v => v 0 = v 1

private lemma pairEq_nonempty : pairEq.Nonempty := ⟨fun _ => 1, by simp [pairEq]⟩

private lemma one_le_eqCount_pairEq : 1 ≤ eqCount pairEq := by
  refine one_le_eqCount pairEq_nonempty fun h => ?_
  have hlink : Linked pairEq 0 1 := by
    intro x hx y hy
    simp only [pairEq, mem_filter, mem_univ, true_and] at hx hy
    rw [hx, hy, Int.units_mul_self, Int.units_mul_self]
  have hz : (fun j : Fin 2 => if j = 0 then (1 : ℤˣ) else -1) ∈ hull pairEq := by
    rw [h]
    exact mem_univ _
  have h1 := mem_hull.mp hz 0 1 hlink (fun _ => 1) (by simp [pairEq])
  simp at h1

section Switch

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private lemma switch_update_xl (G : (κ → ℤˣ) → ℤˣ) (w : SwitchIdx κ → ℤˣ) (i : κ) (v : ℤˣ) :
    switch G (Function.update w (Sum.inl (Sum.inl i)) v) =
      if w (Sum.inr 0) = w (Sum.inr 1) then
        w (Sum.inr 0) * G (Function.update (fun a => w (Sum.inl (Sum.inl a))) i v)
      else w (Sum.inr 0) * G (fun a => w (Sum.inl (Sum.inr a))) := by
  have h0 : Function.update w (Sum.inl (Sum.inl i)) v (Sum.inr 0) = w (Sum.inr 0) :=
    Function.update_of_ne Sum.inr_ne_inl _ _
  have h1 : Function.update w (Sum.inl (Sum.inl i)) v (Sum.inr 1) = w (Sum.inr 1) :=
    Function.update_of_ne Sum.inr_ne_inl _ _
  have hx : (fun a => Function.update w (Sum.inl (Sum.inl i)) v (Sum.inl (Sum.inl a))) =
      Function.update (fun a => w (Sum.inl (Sum.inl a))) i v := by
    funext a
    by_cases ha : a = i
    · subst ha
      simp
    · rw [Function.update_of_ne ha, Function.update_of_ne (by simpa using ha)]
  have hy : (fun a => Function.update w (Sum.inl (Sum.inl i)) v (Sum.inl (Sum.inr a))) =
      fun a => w (Sum.inl (Sum.inr a)) := by
    funext a
    exact Function.update_of_ne (by simp) _ _
  unfold switch
  rw [h0, h1, hx, hy]

private lemma supp_deriv_switch_subset (G : (κ → ℤˣ) → ℤˣ) (i : κ) :
    supp (deriv (Sum.inl (Sum.inl i)) (toReal (switch G))) ⊆
      prodSet (prodSet (supp (deriv i (toReal G))) univ) pairEq := by
  intro w hw
  rw [mem_supp, deriv_toReal, switch_update_xl, switch_update_xl] at hw
  rw [mem_prodSet, mem_prodSet, mem_supp, deriv_toReal]
  split_ifs at hw with hst
  · rw [sgn_mul, sgn_mul] at hw
    refine ⟨⟨fun h => hw ?_, mem_univ _⟩, by simp [pairEq, hst]⟩
    linear_combination sgn (w (Sum.inr 0)) * h
  · rw [sub_self, zero_div] at hw
    exact absurd rfl hw

end Switch

/-- The functions `G_e` obtained from `G_1(x) = x_1` by the doubling construction: degree `e`,
at least `3·2^{e-1} - 2` relevant variables, and a relevant index whose derivative is supported
on a set with at least `e - 1` independent equations. -/
private lemma exists_tree (e : ℕ) (he : 1 ≤ e) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (G : (κ → ℤˣ) → ℤˣ) (i : κ),
      DegLE (toReal G) e ∧ 3 * 2 ^ (e - 1) ≤ (relSet G).card + 2 ∧ i ∈ relSet G ∧
      e - 1 ≤ eqCount (supp (deriv i (toReal G))) := by
  induction e, he using Nat.le_induction with
  | base =>
    have hrel : () ∈ relSet (fun w : Unit → ℤˣ => w ()) := by
      refine mem_relSet.mpr ⟨fun _ => 1, ?_⟩
      simp only [Function.update_self]
      exact neg_units_ne_self 1
    refine ⟨Unit, inferInstance, inferInstance, fun w => w (), (), ?_, ?_, hrel, by simp⟩
    · have h := degLE_chi ({()} : Finset Unit)
      rw [card_singleton] at h
      exact h.congr fun x => by simp [toReal, chi_singleton]
    · have := card_pos.mpr ⟨_, hrel⟩
      rw [show (1 : ℕ) - 1 = 0 from rfl, pow_zero]
      omega
  | succ e he ih =>
    obtain ⟨κ, _, _, G, i, hG, hcard, hi, hc⟩ := ih
    obtain ⟨x, hx⟩ := mem_relSet.mp hi
    have hrel : Sum.inl (Sum.inl i) ∈ relSet (switch G) :=
      mem_relSet.mpr (isRel_switch_xl (mem_relSet.mp hi))
    refine ⟨SwitchIdx κ, inferInstance, inferInstance, switch G, Sum.inl (Sum.inl i),
      degLE_switch hG, ?_, hrel, ?_⟩
    · have h := card_relSet_switch G hx
      have hp : 2 ^ (e + 1 - 1) = 2 * 2 ^ (e - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      omega
    · have hne : (supp (deriv (Sum.inl (Sum.inl i)) (toReal (switch G)))).Nonempty := by
        obtain ⟨w, hw⟩ := (isRel_iff_exists_deriv _ _).mp (mem_relSet.mp hrel)
        exact ⟨w, mem_supp.mpr hw⟩
      have hneG : (supp (deriv i (toReal G))).Nonempty := by
        obtain ⟨w, hw⟩ := (isRel_iff_exists_deriv G i).mp (mem_relSet.mp hi)
        exact ⟨w, mem_supp.mpr hw⟩
      have hU : (univ : Finset (κ → ℤˣ)).Nonempty := univ_nonempty
      have h1 := eqCount_le_of_subset hne (supp_deriv_switch_subset G i)
      have h2 := eqCount_prodSet (prodSet_nonempty hneG hU) pairEq_nonempty
      have h3 := eqCount_prodSet hneG hU
      have h4 := one_le_eqCount_pairEq
      omega

/-! ### Replacing the parameter function of `f 1_F` by `G_e` -/

section NewFun

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The sign `∏ x_b` over the indices which are not chosen; on `F` its value is `u_F`. -/
private noncomputable def flatSign (F : Finset (ι → ℤˣ)) (x : ι → ℤˣ) : ℤˣ :=
  ∏ b ∈ univ.filter (fun b => rep F b ≠ b), x b

private lemma sgn_flatSign {F : Finset (ι → ℤˣ)} {x : ι → ℤˣ} (hx : x ∈ F) :
    sgn (flatSign F x) = uFlat F x := by
  rw [uFlat_of_mem hx, flatSign]
  simp only [sgn, Units.coe_prod, Int.cast_prod]

/-- The function `f 1_F`. -/
private noncomputable def restr (f : (ι → ℤˣ) → ℤˣ) (F : Finset (ι → ℤˣ)) (x : ι → ℤˣ) : ℝ :=
  if x ∈ F then toReal f x else 0

/-- The function `f (1 - 1_F) + u_F G`, with `G` on new variables. -/
private noncomputable def newFun (f : (ι → ℤˣ) → ℤˣ) (F : Finset (ι → ℤˣ))
    (G : (κ → ℤˣ) → ℤˣ) (w : ι ⊕ κ → ℤˣ) : ℤˣ :=
  if (fun a => w (Sum.inl a)) ∈ F then
    flatSign F (fun a => w (Sum.inl a)) * G (fun b => w (Sum.inr b))
  else f (fun a => w (Sum.inl a))

private lemma newFun_elim (f : (ι → ℤˣ) → ℤˣ) (F : Finset (ι → ℤˣ)) (G : (κ → ℤˣ) → ℤˣ)
    (x : ι → ℤˣ) (y : κ → ℤˣ) :
    newFun f F G (Sum.elim x y) = if x ∈ F then flatSign F x * G y else f x := rfl

private lemma toReal_newFun {f : (ι → ℤˣ) → ℤˣ} {F : Finset (ι → ℤˣ)} (hF : IsFlat F)
    (G : (κ → ℤˣ) → ℤˣ) (w : ι ⊕ κ → ℤˣ) :
    toReal (newFun f F G) w =
      (toReal f (fun a => w (Sum.inl a)) - restr f F (fun a => w (Sum.inl a))) +
        uFlat F (fun a => w (Sum.inl a)) * toReal G (fun b => w (Sum.inr b)) := by
  by_cases hx : (fun a => w (Sum.inl a)) ∈ F
  · simp only [toReal, newFun, restr, ite_eq_left hx, sgn_mul, sgn_flatSign hx]
    ring
  · simp only [toReal, newFun, restr, ite_eq_right hx, uFlat_of_notMem hF hx]
    ring

private lemma degLE_newFun {f : (ι → ℤˣ) → ℤˣ} {F : Finset (ι → ℤˣ)} (hF : IsFlat F)
    {G : (κ → ℤˣ) → ℤˣ} {d e : ℕ} (hf : DegLE (toReal f) d) (hdeg : DegLE (restr f F) d)
    (hG : DegLE (toReal G) e) (hd : eqCount F + e ≤ d) : DegLE (toReal (newFun f F G)) d := by
  have h1 : DegLE (fun x => toReal f x - restr f F x) d :=
    (hf.add (hdeg.const_mul (-1))).congr fun x => by ring
  have h2 := (h1.comp_embedding (Function.Embedding.inl : ι ↪ ι ⊕ κ)).add
    ((((degLE_uFlat F).comp_embedding (Function.Embedding.inl : ι ↪ ι ⊕ κ)).mul
      (hG.comp_embedding (Function.Embedding.inr : κ ↪ ι ⊕ κ))).mono hd)
  exact h2.congr fun w => (toReal_newFun hF G w).symm

private lemma rel_newFun_inr {f : (ι → ℤˣ) → ℤˣ} {F : Finset (ι → ℤˣ)} (hF : IsFlat F)
    {G : (κ → ℤˣ) → ℤˣ} {b : κ} (hb : b ∈ relSet G) : Sum.inr b ∈ relSet (newFun f F G) := by
  obtain ⟨y, hy⟩ := mem_relSet.mp hb
  obtain ⟨x₀, hx₀⟩ := hF.1
  refine mem_relSet.mpr ⟨Sum.elim x₀ y, ?_⟩
  rw [Sum.elim_inr, Sum.update_elim_inr, newFun_elim, newFun_elim, ite_eq_left hx₀,
    ite_eq_left hx₀]
  exact fun h => hy (mul_left_cancel h)

private lemma rel_newFun_of_mem_eqIdx {f : (ι → ℤˣ) → ℤˣ} {F : Finset (ι → ℤˣ)} (hF : IsFlat F)
    {G : (κ → ℤˣ) → ℤˣ} {y₁ y₂ : κ → ℤˣ} (hG : G y₁ ≠ G y₂) {j : ι} (hj : j ∈ eqIdx F) :
    Sum.inl j ∈ relSet (newFun f F G) := by
  obtain ⟨b, hbj, hlink⟩ := mem_eqIdx.mp hj
  obtain ⟨x₀, hx₀⟩ := hF.1
  have hflip : Function.update x₀ j (-x₀ j) ∉ F := by
    intro h
    have h1 := hlink _ h x₀ hx₀
    rw [Function.update_self, Function.update_of_ne hbj, neg_mul] at h1
    exact neg_units_ne_self _ h1
  obtain ⟨y, hy⟩ : ∃ y, flatSign F x₀ * G y ≠ f (Function.update x₀ j (-x₀ j)) := by
    by_contra h
    push Not at h
    exact hG (mul_left_cancel ((h y₁).trans (h y₂).symm))
  refine mem_relSet.mpr ⟨Sum.elim x₀ y, ?_⟩
  rw [Sum.elim_inl, Sum.update_elim_inl, newFun_elim, newFun_elim, ite_eq_right hflip,
    ite_eq_left hx₀]
  exact fun h => hy h.symm

private lemma rel_newFun_of_notMem {f : (ι → ℤˣ) → ℤˣ} {F : Finset (ι → ℤˣ)} (hF : IsFlat F)
    (G : (κ → ℤˣ) → ℤˣ) {j : ι} (hjF : j ∉ eqIdx F) (hjf : j ∈ relSet f)
    (hju : j ∉ rel (param F (restr f F))) : Sum.inl j ∈ relSet (newFun f F G) := by
  obtain ⟨x, hx⟩ := mem_relSet.mp hjf
  have hmem : ∀ z, flip j z ∈ F ↔ z ∈ F := fun z => by
    have h := flip_mem_hull_iff hF.1 hjF (x := z)
    rwa [hF.2] at h
  have hφ0 : ∀ z, z ∉ F → restr f F z = 0 := fun z hz => ite_eq_right hz
  have hxF : x ∉ F := by
    intro hxF
    have hfx : flip j x ∈ F := (hmem x).mpr hxF
    have h1 : uFlat F (flip j x) = uFlat F x := dependsOn_uFlat F _ _ fun a ha => by
      have haj : a ≠ j := fun h => hjF (h ▸ ha)
      exact Function.update_of_ne haj _ _
    have h2 : param F (restr f F) (flip j x) = param F (restr f F) x :=
      dependsOn_rel _ _ _ fun a ha => by
        have haj : a ≠ j := fun h => hju (h ▸ ha)
        exact Function.update_of_ne haj _ _
    have h3 := eq_uFlat_mul_param hF hφ0 (flip j x)
    rw [h1, h2, ← eq_uFlat_mul_param hF hφ0 x] at h3
    simp only [restr, toReal, hfx, hxF, ite_true] at h3
    exact hx (sgn_injective h3)
  have hfx : Function.update x j (-x j) ∉ F := (hmem x).not.mpr hxF
  obtain ⟨y⟩ : Nonempty (κ → ℤˣ) := ⟨fun _ => 1⟩
  refine mem_relSet.mpr ⟨Sum.elim x y, ?_⟩
  rw [Sum.elim_inl, Sum.update_elim_inl, newFun_elim, newFun_elim, ite_eq_right hfx,
    ite_eq_right hxF]
  exact hx

private lemma deriv_newFun_elim (f : (ι → ℤˣ) → ℤˣ) (F : Finset (ι → ℤˣ)) (G : (κ → ℤˣ) → ℤˣ)
    (b : κ) (x : ι → ℤˣ) (y : κ → ℤˣ) :
    deriv (Sum.inr b) (toReal (newFun f F G)) (Sum.elim x y) =
      if x ∈ F then sgn (flatSign F x) * deriv b (toReal G) y else 0 := by
  rw [deriv_toReal, deriv_toReal, Sum.update_elim_inr, Sum.update_elim_inr, newFun_elim,
    newFun_elim]
  split_ifs
  · rw [sgn_mul, sgn_mul]
    ring
  · ring

private lemma supp_deriv_newFun_subset (f : (ι → ℤˣ) → ℤˣ) (F : Finset (ι → ℤˣ))
    (G : (κ → ℤˣ) → ℤˣ) (b : κ) :
    supp (deriv (Sum.inr b) (toReal (newFun f F G))) ⊆ prodSet F (supp (deriv b (toReal G))) := by
  intro w hw
  have hw' : Sum.elim (fun a => w (Sum.inl a)) (fun c => w (Sum.inr c)) = w :=
    Sum.elim_comp_inl_inr w
  rw [mem_supp, ← hw', deriv_newFun_elim] at hw
  rw [mem_prodSet, mem_supp]
  by_cases hx : (fun a => w (Sum.inl a)) ∈ F
  · rw [ite_eq_left hx] at hw
    exact ⟨hx, right_ne_zero_of_mul hw⟩
  · rw [ite_eq_right hx] at hw
    exact absurd rfl hw

end NewFun

/-! ### The partition of Lemma 4 and the count of relevant variables -/

/-- On each set of the partition the derivative is a nonzero multiple of `u_{A_j}`: it depends
only on the indices of the equations and does not vanish on the set. -/
private lemma partition_deriv {k c m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {f : (α → ℤˣ) → ℤˣ} (hf : DegLE (toReal f) (k + 1)) (P : Partition f c m) (hkc : k ≤ c)
    (j : Fin m) :
    DependsOn (deriv (P.idx j) (toReal f)) (eqIdx (P.A j)) ∧
      ∀ x ∈ P.A j, deriv (P.idx j) (toReal f) x ≠ 0 := by
  have hA := P.flat j
  have hD0 : ∀ x, x ∉ P.A j → deriv (P.idx j) (toReal f) x = 0 := by
    intro x hx
    by_contra h
    apply hx
    rw [P.eq_hull j]
    exact subset_hull _ (mem_supp.mpr h)
  have hdeg : DegLE (deriv (P.idx j) (toReal f)) (eqCount (P.A j) + 0) := by
    rw [P.eqCount_eq j, add_zero]
    exact (hf.deriv (P.idx j)).mono (by omega)
  have h0 := (degLE_iff_param hA hD0 0).mp hdeg
  have hconst : ∀ x, param (P.A j) (deriv (P.idx j) (toReal f)) x =
      fourier (param (P.A j) (deriv (P.idx j) (toReal f))) ∅ := fun x => by
    rw [fourier_expansion (param (P.A j) (deriv (P.idx j) (toReal f))) x,
      sum_eq_single ∅ (fun S _ hS => by
        rw [h0 S (card_pos.mpr (nonempty_iff_ne_empty.mpr hS)), zero_mul]) (by simp),
      chi_empty, mul_one]
  have hDeq : ∀ x, deriv (P.idx j) (toReal f) x =
      uFlat (P.A j) x * fourier (param (P.A j) (deriv (P.idx j) (toReal f))) ∅ := fun x => by
    rw [eq_uFlat_mul_param hA hD0 x, hconst x]
  refine ⟨fun x y hxy => by rw [hDeq x, hDeq y, dependsOn_uFlat (P.A j) x y hxy],
    fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := (isRel_iff_exists_deriv f (P.idx j)).mp (mem_relSet.mp (P.idx_rel j))
  rw [hDeq] at hy
  rw [hDeq]
  have hu : uFlat (P.A j) x ≠ 0 := by
    intro h
    have h2 := uFlat_sq hA x
    rw [ite_eq_left hx, h] at h2
    norm_num at h2
  exact mul_ne_zero hu (right_ne_zero_of_mul hy)

/-- The relevant variables of `f` are the indices `i_j` and the indices of the equations. -/
private lemma card_relSet_le_of_partition {k c m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {f : (α → ℤˣ) → ℤˣ} (hf : DegLE (toReal f) (k + 1)) (P : Partition f c m) (hkc : k ≤ c) :
    (relSet f).card ≤ m + 2 * (m - 1) := by
  have hsub : relSet f ⊆ univ.image P.idx ∪ P.Z := by
    intro v hv
    by_contra hcon
    rw [mem_union, not_or] at hcon
    obtain ⟨hvi, hvZ⟩ := hcon
    obtain ⟨x, hx⟩ := mem_relSet.mp hv
    obtain ⟨j, hxj⟩ := P.cover x
    have hvj : v ∉ eqIdx (P.A j) := fun h => hvZ (mem_biUnion.mpr ⟨j, mem_univ j, h⟩)
    have hne : P.idx j ≠ v := fun h => hvi (mem_image.mpr ⟨j, mem_univ j, h⟩)
    obtain ⟨hdep, hnz⟩ := partition_deriv hf P hkc j
    have hflip : flip v x ∈ P.A j := by
      have h := flip_mem_hull_iff (P.flat j).1 hvj (x := x)
      rw [(P.flat j).2] at h
      exact h.mpr hxj
    have hD : deriv (P.idx j) (toReal f) (flip v x) = deriv (P.idx j) (toReal f) x :=
      hdep _ _ fun a ha => by
        have hav : a ≠ v := fun h => hvj (h ▸ ha)
        exact Function.update_of_ne hav _ _
    have h1 := toReal_eq_mul_deriv f (P.idx j) x (hnz x hxj)
    have h2 := toReal_eq_mul_deriv f (P.idx j) (flip v x) (hnz _ hflip)
    have h3 : flip v x (P.idx j) = x (P.idx j) := Function.update_of_ne hne _ _
    rw [hD, h3, ← h1] at h2
    exact hx (sgn_injective h2)
  calc (relSet f).card ≤ (univ.image P.idx ∪ P.Z).card := card_le_card hsub
    _ ≤ (univ.image P.idx).card + P.Z.card := card_union_le _ _
    _ ≤ m + 2 * (m - 1) := by
      have h1 : (univ.image P.idx).card ≤ m := card_image_le.trans (by simp)
      have h2 := P.card_Z_le
      omega

/-- A maximizer with a relevant index whose derivative is supported on a set with at least `k`
independent equations forces `R_{k+1} + 2 ≤ 3 · 2^k`. -/
private lemma upper_of_witness {k : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (g : (α → ℤˣ) → ℤˣ) (hg : DegLE (toReal g) (k + 1)) (hN : (relSet g).card = R (k + 1))
    {i₀ : α} (hi₀ : i₀ ∈ relSet g) (hc : k ≤ eqCount (supp (deriv i₀ (toReal g)))) :
    R (k + 1) + 2 ≤ 3 * 2 ^ k := by
  have hck : eqCount (supp (deriv i₀ (toReal g))) = k :=
    le_antisymm (eqCount_supp_deriv_le g hg hi₀) hc
  obtain ⟨κ, _, _, f, P, hf, hNf, -, -⟩ := lemma4 hg hN hi₀
  have h := card_relSet_le_of_partition hf P hc
  rw [hNf, hck] at h
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  omega

end Lemma5

/-- **Lemma 5.** The doubling identity for a maximizer restricted to a flat. The hypothesis
`hform` is the inductive formula `R_j + 2 = 3·2^{j-1}` for `1 ≤ j ≤ k = d - 1`. -/
theorem lemma5 {k : ℕ} (hform : ∀ j, 1 ≤ j → j ≤ k → R j + 2 = 3 * 2 ^ (j - 1))
    (f : (ι → ℤˣ) → ℤˣ)
    (hf : DegLE (toReal f) (k + 1)) (hN : (relSet f).card = R (k + 1))
    {F : Finset (ι → ℤˣ)} (hF : IsFlat F)
    (ht0 : 0 < eqCount F) (htk : eqCount F ≤ k)
    (hdeg : DegLE (fun x => if x ∈ F then toReal f x else 0) (k + 1)) :
    R (k + 1) + 2 = 2 ^ eqCount F * (R (k + 1 - eqCount F) + 2) := by
  have hk1 : 1 ≤ k := le_trans ht0 htk
  have he1 : 1 ≤ k + 1 - eqCount F := by omega
  have hRe := hform (k + 1 - eqCount F) he1 (by omega)
  obtain ⟨κ, _, _, G, i, hG, hGcard, hi, hGc⟩ := Lemma5.exists_tree (k + 1 - eqCount F) he1
  have hdeg' : DegLE (Lemma5.restr f F) (k + 1) := hdeg
  have hφ0 : ∀ x, x ∉ F → Lemma5.restr f F x = 0 := fun x hx => ite_eq_right hx
  have hu : DegLE (param F (Lemma5.restr f F)) (k + 1 - eqCount F) :=
    (degLE_iff_param hF hφ0 _).mp (hdeg'.mono (by omega))
  have hgu : ∀ x, toReal (fun z => f (lift F z) * Lemma5.flatSign F (lift F z)) x =
      param F (Lemma5.restr f F) x := fun x => by
    simp only [toReal, param, Lemma5.restr, ite_eq_left (lift_mem hF x), sgn_mul,
      Lemma5.sgn_flatSign (lift_mem hF x)]
  have hcardu : (rel (param F (Lemma5.restr f F))).card ≤ R (k + 1 - eqCount F) := by
    have h1 := card_relSet_le_R _ (hu.congr fun x => (hgu x).symm)
    rwa [← rel_toReal, funext hgu] at h1
  obtain ⟨y, hy⟩ := mem_relSet.mp hi
  have hdegN : DegLE (toReal (Lemma5.newFun f F G)) (k + 1) :=
    Lemma5.degLE_newFun hF hf hdeg' hG (by omega)
  have hsub : ((relSet f) \ rel (param F (Lemma5.restr f F))).disjSum (relSet G) ⊆
      relSet (Lemma5.newFun f F G) := by
    intro v hv
    rcases v with j | b
    · rw [inl_mem_disjSum, mem_sdiff] at hv
      by_cases hjF : j ∈ eqIdx F
      · exact Lemma5.rel_newFun_of_mem_eqIdx hF hy hjF
      · exact Lemma5.rel_newFun_of_notMem hF G hjF hv.1 hv.2
    · rw [inr_mem_disjSum] at hv
      exact Lemma5.rel_newFun_inr hF hv
  have hNN : (relSet (Lemma5.newFun f F G)).card = R (k + 1) := by
    refine le_antisymm (card_relSet_le_R _ hdegN) ?_
    have h1 := card_le_card hsub
    rw [card_disjSum] at h1
    have h2 := le_card_sdiff (rel (param F (Lemma5.restr f F))) (relSet f)
    omega
  have hi₀ : Sum.inr i ∈ relSet (Lemma5.newFun f F G) := Lemma5.rel_newFun_inr hF hi
  have hc : k ≤ eqCount (supp (deriv (Sum.inr i) (toReal (Lemma5.newFun f F G)))) := by
    have hne : (supp (deriv (Sum.inr i) (toReal (Lemma5.newFun f F G)))).Nonempty := by
      obtain ⟨w, hw⟩ := (isRel_iff_exists_deriv _ _).mp (mem_relSet.mp hi₀)
      exact ⟨w, mem_supp.mpr hw⟩
    have hneG : (supp (deriv i (toReal G))).Nonempty := by
      obtain ⟨w, hw⟩ := (isRel_iff_exists_deriv G i).mp (mem_relSet.mp hi)
      exact ⟨w, mem_supp.mpr hw⟩
    have h1 := Lemma5.eqCount_le_of_subset hne (Lemma5.supp_deriv_newFun_subset f F G i)
    have h2 := Lemma5.eqCount_prodSet hF.1 hneG
    omega
  have hup := Lemma5.upper_of_witness _ hdegN hNN hi₀ hc
  have hlow := R_succ_ge hk1
  have hRk := hform k hk1 le_rfl
  have hp : 2 ^ eqCount F * 2 ^ (k + 1 - eqCount F - 1) = 2 ^ k := by
    rw [← pow_add]
    congr 1
    omega
  have hpk : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hRe]
  calc R (k + 1) + 2 = 3 * 2 ^ k := by omega
    _ = 2 ^ eqCount F * (3 * 2 ^ (k + 1 - eqCount F - 1)) := by rw [← hp]; ring

end MaximalRelevantVariables
