module

public import MaximalRelevantVariables.Config
public import MaximalRelevantVariables.SideDoubling
public import MaximalRelevantVariables.PartitionBound

/-!
# Lemma 4: a partition of the cube

From a maximizer `f₀` and a relevant index `i₀`, with `c` independent equations on the support of
`D_{i₀} f₀`, some maximizer `f` admits a partition of the cube into `m = 2^c` flats `A_j`, each
given by the equations valid on the support of a derivative `D_{i_j} f` that is a copy of
`D_{i₀} f₀`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MaximalRelevantVariables

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A partition of the cube into `m` flats coming from derivatives of `f`. -/
structure Partition (f : (ι → ℤˣ) → ℤˣ) (c m : ℕ) where
  /-- The index `i_j` whose derivative gives the `j`-th set. -/
  idx : Fin m → ι
  /-- The `j`-th set `A_j`. -/
  A : Fin m → Finset (ι → ℤˣ)
  flat : ∀ j, IsFlat (A j)
  eq_hull : ∀ j, A j = hull (supp (deriv (idx j) (toReal f)))
  idx_rel : ∀ j, idx j ∈ relSet f
  idx_notMem_eqIdx : ∀ j, idx j ∉ eqIdx (A j)
  pairwiseDisjoint : ∀ j l, j ≠ l → Disjoint (A j) (A l)
  cover : ∀ x, ∃ j, x ∈ A j
  eqCount_eq : ∀ j, eqCount (A j) = c

/-- The indices used in the equations of all the sets of a partition. -/
noncomputable def Partition.Z {f : (ι → ℤˣ) → ℤˣ} {c m : ℕ} (P : Partition f c m) : Finset ι :=
  univ.biUnion fun j => eqIdx (P.A j)

/-- The partition bound: the equations use at most `2(m-1)` indices. -/
theorem Partition.card_Z_le {f : (ι → ℤˣ) → ℤˣ} {c m : ℕ} (P : Partition f c m) :
    P.Z.card ≤ 2 * (m - 1) :=
  card_biUnion_eqIdx_le P.A P.flat P.pairwiseDisjoint P.cover

/-- On the support of `D_i f`, the function is `x_i D_i f`. -/
lemma toReal_eq_mul_deriv (f : (ι → ℤˣ) → ℤˣ) (i : ι) (x : ι → ℤˣ)
    (hx : deriv i (toReal f) x ≠ 0) :
    toReal f x = sgn (x i) * deriv i (toReal f) x := by
  have hne : f (Function.update x i 1) ≠ f (Function.update x i (-1)) :=
    (deriv_toReal_ne_zero_iff f i x).mp hx
  have hsgn : sgn (f (Function.update x i 1)) = -sgn (f (Function.update x i (-1))) := by
    rcases sgn_eq_one_or (f (Function.update x i 1)) with h1 | h1 <;>
      rcases sgn_eq_one_or (f (Function.update x i (-1))) with h2 | h2
    · exact absurd (sgn_injective (h1.trans h2.symm)) hne
    · rw [h1, h2]; norm_num
    · rw [h1, h2]
    · exact absurd (sgn_injective (h1.trans h2.symm)) hne
  show sgn (f x) = sgn (x i) * deriv i (toReal f) x
  rw [deriv_toReal]
  rcases Int.units_eq_one_or (x i) with hxi | hxi
  · have hupd : Function.update x i 1 = x := by
      funext j; rw [Function.update_apply]; split_ifs with hj
      · subst hj; exact hxi.symm
      · rfl
    have hfx : f x = f (Function.update x i 1) := by rw [hupd]
    rw [hfx, hxi, hsgn]; simp only [sgn_one]; ring
  · have hupd : Function.update x i (-1) = x := by
      funext j; rw [Function.update_apply]; split_ifs with hj
      · subst hj; exact hxi.symm
      · rfl
    have hfx : f x = f (Function.update x i (-1)) := by rw [hupd]
    rw [hfx, hxi, hsgn]; simp only [sgn_one, sgn_neg]; ring

/-! ### Signed renamings of the variables -/

section Transport

variable {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']

/-- A signed renaming of the variables: `(sEmb ρ s w)_k = s_k w_{ρ k}`. -/
def sEmb (ρ : κ ↪ κ') (s : κ → ℤˣ) (w : κ' → ℤˣ) : κ → ℤˣ := fun k => s k * w (ρ k)

lemma sEmb_surj (ρ : κ ↪ κ') (s : κ → ℤˣ) (x : κ → ℤˣ) : ∃ w, sEmb ρ s w = x := by
  refine ⟨Function.extend ρ (fun k => s k * x k) 1, funext fun k => ?_⟩
  simp only [sEmb]
  rw [ρ.injective.extend_apply, ← mul_assoc, Int.units_mul_self, one_mul]

lemma sEmb_flip_self (ρ : κ ↪ κ') (s : κ → ℤˣ) (w : κ' → ℤˣ) (k : κ) :
    sEmb ρ s (flip (ρ k) w) = flip k (sEmb ρ s w) := by
  funext j
  simp only [sEmb, flip]
  by_cases hj : j = k
  · subst hj
    simp
  · rw [Function.update_of_ne (ρ.injective.ne hj), Function.update_of_ne hj]
    rfl

lemma sEmb_flip_of_notMem (ρ : κ ↪ κ') (s : κ → ℤˣ) (w : κ' → ℤˣ) {α : κ'}
    (hα : ∀ k, ρ k ≠ α) : sEmb ρ s (flip α w) = sEmb ρ s w := by
  funext j
  simp only [sEmb, flip, Function.update_of_ne (hα j)]

lemma sEmb_mul (ρ : κ ↪ κ') (s : κ → ℤˣ) (w : κ' → ℤˣ) (a b : κ) :
    sEmb ρ s w a * sEmb ρ s w b = s a * s b * (w (ρ a) * w (ρ b)) := by
  simp only [sEmb]
  exact mul_mul_mul_comm _ _ _ _

lemma mem_supp_comp {φ : (κ → ℤˣ) → ℝ} {τ : (κ' → ℤˣ) → κ → ℤˣ} {w : κ' → ℤˣ} :
    w ∈ supp (fun w => φ (τ w)) ↔ τ w ∈ supp φ := by
  rw [mem_supp, mem_supp]

lemma rel_comp_sEmb (ρ : κ ↪ κ') (s : κ → ℤˣ) (φ : (κ → ℤˣ) → ℝ) :
    rel (fun w => φ (sEmb ρ s w)) = (rel φ).map ρ := by
  ext α
  rw [mem_rel, Finset.mem_map]
  constructor
  · rintro ⟨w, hw⟩
    by_cases hα : ∃ k, ρ k = α
    · obtain ⟨k, rfl⟩ := hα
      refine ⟨k, mem_rel.mpr ⟨sEmb ρ s w, ?_⟩, rfl⟩
      rwa [sEmb_flip_self] at hw
    · push Not at hα
      exact absurd (by rw [sEmb_flip_of_notMem ρ s w hα]) hw
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨x, hx⟩ := mem_rel.mp hk
    obtain ⟨w, rfl⟩ := sEmb_surj ρ s x
    exact ⟨w, by rwa [sEmb_flip_self]⟩

/-- Two distinct linked indices of a nonempty support are relevant. -/
lemma mem_rel_of_linked {φ : (κ → ℤˣ) → ℝ} {α β : κ} (hne : α ≠ β)
    (h : Linked (supp φ) α β) (hS : (supp φ).Nonempty) : α ∈ rel φ := by
  by_contra hα
  obtain ⟨x, hx⟩ := hS
  have hfl : φ (flip α x) = φ x := by
    by_contra hc
    exact hα (mem_rel.mpr ⟨x, hc⟩)
  have hx' : flip α x ∈ supp φ := mem_supp.mpr (by rw [hfl]; exact mem_supp.mp hx)
  have := h _ hx' x hx
  rw [flip, Function.update_self, Function.update_of_ne hne.symm, neg_mul] at this
  exact neg_units_ne_self _ this

lemma linked_sEmb_iff (ρ : κ ↪ κ') (s : κ → ℤˣ) (φ : (κ → ℤˣ) → ℝ) (a b : κ) :
    Linked (supp fun w => φ (sEmb ρ s w)) (ρ a) (ρ b) ↔ Linked (supp φ) a b := by
  constructor
  · intro h x hx y hy
    obtain ⟨w, rfl⟩ := sEmb_surj ρ s x
    obtain ⟨w', rfl⟩ := sEmb_surj ρ s y
    rw [sEmb_mul, sEmb_mul, h w (mem_supp_comp.mpr hx) w' (mem_supp_comp.mpr hy)]
  · intro h w hw w' hw'
    have := h _ (mem_supp_comp.mp hw) _ (mem_supp_comp.mp hw')
    rw [sEmb_mul, sEmb_mul] at this
    exact mul_left_cancel this

lemma chi_sEmb (ρ : κ ↪ κ') (s : κ → ℤˣ) (S : Finset κ) (w : κ' → ℤˣ) :
    chi S (sEmb ρ s w) = chi S s * chi (S.map ρ) w := by
  rw [← chi_comp_embedding, chi, chi, chi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [sEmb, sgn_mul]

/-- A signed renaming preserves expectations. -/
lemma sum_comp_sEmb (ρ : κ ↪ κ') (s : κ → ℤˣ) (G : (κ → ℤˣ) → ℝ) :
    (∑ w, G (sEmb ρ s w)) * 2 ^ Fintype.card κ = (∑ x, G x) * 2 ^ Fintype.card κ' := by
  have h1 : ∀ w, G (sEmb ρ s w) = ∑ S, fourier G S * chi S s * chi (S.map ρ) w := by
    intro w
    rw [fourier_expansion G (sEmb ρ s w)]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [chi_sEmb]
    ring
  have h2 : ∑ w, G (sEmb ρ s w) = fourier G ∅ * 2 ^ Fintype.card κ' := by
    simp_rw [h1]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_chi, Finset.map_eq_empty]
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro S _ hS
      simp [hS]
    · simp
  have h3 : ∑ x, G x = fourier G ∅ * 2 ^ Fintype.card κ := by
    have := sum_mul_chi_eq G ∅
    simp only [chi_empty, mul_one] at this
    rw [this]
    ring
  rw [h2, h3]
  ring

lemma card_preimage_sEmb (ρ : κ ↪ κ') (s : κ → ℤˣ) (X : Finset (κ → ℤˣ)) :
    (univ.filter fun w => sEmb ρ s w ∈ X).card * 2 ^ Fintype.card κ =
      X.card * 2 ^ Fintype.card κ' := by
  have h := sum_comp_sEmb ρ s (fun x => if x ∈ X then (1 : ℝ) else 0)
  rw [Finset.sum_boole, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter] at h
  exact_mod_cast h

lemma supp_comp_sEmb (ρ : κ ↪ κ') (s : κ → ℤˣ) (φ : (κ → ℤˣ) → ℝ) :
    supp (fun w => φ (sEmb ρ s w)) = univ.filter fun w => sEmb ρ s w ∈ supp φ := by
  ext w
  rw [mem_supp_comp, Finset.mem_filter]
  simp

lemma hull_supp_sEmb (ρ : κ ↪ κ') (s : κ → ℤˣ) (φ : (κ → ℤˣ) → ℝ) :
    hull (supp fun w => φ (sEmb ρ s w)) = univ.filter fun w => sEmb ρ s w ∈ hull (supp φ) := by
  ext z
  rw [Finset.mem_filter, mem_hull, mem_hull]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro h a b hab x hx
    obtain ⟨w, rfl⟩ := sEmb_surj ρ s x
    rw [sEmb_mul, sEmb_mul,
      h _ _ ((linked_sEmb_iff ρ s φ a b).mpr hab) w (mem_supp_comp.mpr hx)]
  · intro h α β hαβ w hw
    by_cases he : α = β
    · subst he
      rw [Int.units_mul_self, Int.units_mul_self]
    have hne : (supp fun w => φ (sEmb ρ s w)).Nonempty := ⟨w, hw⟩
    have hα := mem_rel_of_linked he hαβ hne
    have hβ := mem_rel_of_linked (Ne.symm he) hαβ.symm hne
    rw [rel_comp_sEmb, Finset.mem_map] at hα hβ
    obtain ⟨a, -, rfl⟩ := hα
    obtain ⟨b, -, rfl⟩ := hβ
    have := h a b ((linked_sEmb_iff ρ s φ a b).mp hαβ) _ (mem_supp_comp.mp hw)
    rw [sEmb_mul, sEmb_mul] at this
    exact mul_left_cancel this

lemma supp_sEmb_nonempty (ρ : κ ↪ κ') (s : κ → ℤˣ) {φ : (κ → ℤˣ) → ℝ}
    (hne : (supp φ).Nonempty) : (supp fun w => φ (sEmb ρ s w)).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨w, rfl⟩ := sEmb_surj ρ s x
  exact ⟨w, mem_supp_comp.mpr hx⟩

lemma eqCount_supp_sEmb (ρ : κ ↪ κ') (s : κ → ℤˣ) {φ : (κ → ℤˣ) → ℝ}
    (hne : (supp φ).Nonempty) :
    eqCount (supp fun w => φ (sEmb ρ s w)) = eqCount (supp φ) := by
  have h1 := card_hull_mul hne
  have h2 := card_hull_mul (supp_sEmb_nonempty ρ s hne)
  have h3 := card_preimage_sEmb ρ s (hull (supp φ))
  rw [← hull_supp_sEmb] at h3
  have hpos : 0 < (hull (supp φ)).card * 2 ^ Fintype.card κ' :=
    Nat.mul_pos (Finset.card_pos.mpr (hne.mono (subset_hull _))) (by positivity)
  apply Nat.pow_right_injective (le_refl 2)
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc (hull (supp φ)).card * 2 ^ Fintype.card κ' *
        2 ^ eqCount (supp fun w => φ (sEmb ρ s w))
      = (hull (supp fun w => φ (sEmb ρ s w))).card *
          2 ^ eqCount (supp fun w => φ (sEmb ρ s w)) * 2 ^ Fintype.card κ := by
        rw [← h3]
        ring
    _ = 2 ^ Fintype.card κ' * ((hull (supp φ)).card * 2 ^ eqCount (supp φ)) := by
        rw [h2, h1, mul_comm]
    _ = (hull (supp φ)).card * 2 ^ Fintype.card κ' * 2 ^ eqCount (supp φ) := by ring

/-- What a signed renaming of a derivative keeps. -/
lemma transfer_sEmb {L : Type*} (ρ : κ ↪ κ') (s : κ → ℤˣ) {φ : (κ → ℤˣ) → ℝ}
    (hne : (supp φ).Nonempty) (lab : κ → L) (lab' : κ' → L)
    (hlab : ∀ k ∈ rel φ, lab' (ρ k) = lab k) :
    ((supp fun w => φ (sEmb ρ s w)).card : ℝ) / 2 ^ Fintype.card κ' =
        (supp φ).card / 2 ^ Fintype.card κ ∧
      (rel fun w => φ (sEmb ρ s w)).card = (rel φ).card ∧
      eqCount (supp fun w => φ (sEmb ρ s w)) = eqCount (supp φ) ∧
      ((∀ α β, α ≠ β → Linked (supp φ) α β → lab α = lab β) →
        ∀ α β, α ≠ β → Linked (supp fun w => φ (sEmb ρ s w)) α β → lab' α = lab' β) ∧
      ((∀ α ∈ rel φ, ∀ β ∈ rel φ, lab α = lab β → Linked (supp φ) α β) →
        ∀ α ∈ rel (fun w => φ (sEmb ρ s w)), ∀ β ∈ rel (fun w => φ (sEmb ρ s w)),
          lab' α = lab' β → Linked (supp fun w => φ (sEmb ρ s w)) α β) := by
  refine ⟨?_, by rw [rel_comp_sEmb, Finset.card_map], eqCount_supp_sEmb ρ s hne, ?_, ?_⟩
  · have h := card_preimage_sEmb ρ s (supp φ)
    rw [← supp_comp_sEmb] at h
    rw [div_eq_div_iff two_pow_card_ne_zero two_pow_card_ne_zero]
    exact_mod_cast h
  · intro h α β hαβ hl
    have hne' := supp_sEmb_nonempty ρ s hne
    have hα := mem_rel_of_linked hαβ hl hne'
    have hβ := mem_rel_of_linked (Ne.symm hαβ) hl.symm hne'
    rw [rel_comp_sEmb, Finset.mem_map] at hα hβ
    obtain ⟨a, ha, rfl⟩ := hα
    obtain ⟨b, hb, rfl⟩ := hβ
    rw [hlab a ha, hlab b hb]
    exact h a b (fun h' => hαβ (congrArg ρ h')) ((linked_sEmb_iff ρ s φ a b).mp hl)
  · intro h α hα β hβ hl
    rw [rel_comp_sEmb, Finset.mem_map] at hα hβ
    obtain ⟨a, ha, rfl⟩ := hα
    obtain ⟨b, hb, rfl⟩ := hβ
    rw [hlab a ha, hlab b hb] at hl
    exact (linked_sEmb_iff ρ s φ a b).mpr (h a ha b hb hl)

lemma mem_hull_supp_of_eq {ψ : (κ' → ℤˣ) → ℝ} {φ : (κ → ℤˣ) → ℝ} {ρ : κ ↪ κ'}
    {s : κ → ℤˣ} (h : ψ = fun w => φ (sEmb ρ s w)) (w : κ' → ℤˣ) :
    w ∈ hull (supp ψ) ↔ sEmb ρ s w ∈ hull (supp φ) := by
  rw [h, hull_supp_sEmb, Finset.mem_filter]
  simp

end Transport

/-! ### The two sides of an equation `x_a x_b = ±1` -/

section Sides

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma deriv_ne_zero_iff_flip (f : (κ → ℤˣ) → ℤˣ) (l : κ) (y : κ → ℤˣ) :
    deriv l (toReal f) y ≠ 0 ↔ f (flip l y) ≠ f y := by
  rw [deriv_toReal_ne_zero_iff]
  rcases Int.units_eq_one_or (y l) with h | h
  · have h1 : Function.update y l 1 = y := by rw [← h, Function.update_eq_self]
    have h2 : Function.update y l (-1) = flip l y := by rw [flip, h]
    rw [h1, h2, ne_comm]
  · have h1 : Function.update y l (-1) = y := by rw [← h, Function.update_eq_self]
    have h2 : Function.update y l 1 = flip l y := by rw [flip, h, neg_neg]
    rw [h1, h2]

lemma notMem_rel_deriv (l : κ) (φ : (κ → ℤˣ) → ℝ) : l ∉ rel (deriv l φ) := by
  rw [mem_rel]
  push Not
  intro x
  simp only [deriv, flip, Function.update_idem]

lemma side_of_mem_onlyOn {f : (κ → ℤˣ) → ℤˣ} {a b : κ} (hab : a ≠ b) {ε : ℤˣ} {l : κ}
    (hl : l ∈ onlyOn f a b ε) {x : κ → ℤˣ} (hx : x ∈ supp (deriv l (toReal f))) :
    x a * x b = ε := by
  simp only [onlyOn, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  obtain ⟨⟨-, hl2⟩, hla, hlb⟩ := hl
  by_contra hxe
  apply hl2
  rw [mem_relSet, isRel_onSide_iff f hab (-ε) hla hlb]
  exact ⟨x, Int.units_ne_iff_eq_neg.mp hxe, (deriv_ne_zero_iff_flip f l x).mp (mem_supp.mp hx)⟩

lemma mem_onlyOn_of_side {f : (κ → ℤˣ) → ℤˣ} {a b : κ} (hab : a ≠ b) (ε : ℤˣ) {l : κ}
    (hla : l ≠ a) (hlb : l ≠ b) (hne : (supp (deriv l (toReal f))).Nonempty)
    (hside : ∀ x ∈ supp (deriv l (toReal f)), x a * x b = ε) : l ∈ onlyOn f a b ε := by
  obtain ⟨x₀, hx₀⟩ := hne
  simp only [onlyOn, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
  refine ⟨⟨?_, ?_⟩, hla, hlb⟩
  · rw [mem_relSet, isRel_onSide_iff f hab ε hla hlb]
    exact ⟨x₀, hside x₀ hx₀, (deriv_ne_zero_iff_flip f l x₀).mp (mem_supp.mp hx₀)⟩
  · rw [mem_relSet, isRel_onSide_iff f hab (-ε) hla hlb]
    rintro ⟨y, hy, hfy⟩
    have := hside y (mem_supp.mpr ((deriv_ne_zero_iff_flip f l y).mpr hfy))
    rw [hy] at this
    exact neg_units_ne_self ε this

lemma hull_side {S : Finset (κ → ℤˣ)} (hS : S.Nonempty) {a b : κ} {ε : ℤˣ}
    (h : ∀ x ∈ S, x a * x b = ε) : ∀ z ∈ hull S, z a * z b = ε := by
  obtain ⟨x₀, hx₀⟩ := hS
  intro z hz
  rw [mem_hull.mp hz a b (fun x hx y hy => (h x hx).trans (h y hy).symm) x₀ hx₀, h x₀ hx₀]

lemma mem_hull_congr {φ : (κ → ℤˣ) → ℝ} (hne : (supp φ).Nonempty) {x y : κ → ℤˣ}
    (hxy : ∀ k ∈ rel φ, x k = y k) : x ∈ hull (supp φ) ↔ y ∈ hull (supp φ) := by
  have key : ∀ x y : κ → ℤˣ, (∀ k ∈ rel φ, x k = y k) →
      x ∈ hull (supp φ) → y ∈ hull (supp φ) := by
    intro x y hxy hx
    rw [mem_hull] at hx ⊢
    intro α β hαβ z hz
    by_cases he : α = β
    · subst he
      rw [Int.units_mul_self, Int.units_mul_self]
    rw [← hxy α (mem_rel_of_linked he hαβ hne),
      ← hxy β (mem_rel_of_linked (Ne.symm he) hαβ.symm hne)]
    exact hx α β hαβ z hz
  exact ⟨key x y hxy, key y x fun k hk => (hxy k hk).symm⟩

/-- A variable relevant for `D_l f` at a point of the side `x_a x_b = ε` is relevant for `f_ε`. -/
lemma mem_relSet_onSide_of_deriv {f : (κ → ℤˣ) → ℤˣ} {a b : κ} (hab : a ≠ b) {ε : ℤˣ}
    {l k : κ} (hla : l ≠ a) (hlb : l ≠ b) (hka : k ≠ a) (hkb : k ≠ b) (hkl : k ≠ l)
    {y : κ → ℤˣ} (hy : y a * y b = ε)
    (hne : deriv l (toReal f) (flip k y) ≠ deriv l (toReal f) y) :
    k ∈ relSet (onSide a b ε f) := by
  rw [mem_relSet, isRel_onSide_iff f hab ε hka hkb]
  by_contra hcon
  push Not at hcon
  apply hne
  have hupd : ∀ v, Function.update (flip k y) l v = flip k (Function.update y l v) := by
    intro v
    simp only [flip]
    rw [Function.update_of_ne hkl, Function.update_comm hkl]
  have hside : ∀ v, Function.update y l v a * Function.update y l v b = ε := by
    intro v
    rw [Function.update_of_ne hla.symm, Function.update_of_ne hlb.symm]
    exact hy
  simp only [deriv, hupd]
  simp only [toReal]
  rw [hcon _ (hside 1), hcon _ (hside (-1))]

lemma apply_update_of_notMem_rel {φ : (κ → ℤˣ) → ℝ} {a : κ} (ha : a ∉ rel φ)
    (z : κ → ℤˣ) (v : ℤˣ) : φ (Function.update z a v) = φ z := by
  rcases eq_or_ne v (z a) with h | h
  · rw [h, Function.update_eq_self]
  · rw [Int.units_ne_iff_eq_neg.mp h]
    by_contra hc
    exact ha (mem_rel.mpr ⟨z, hc⟩)

/-- If `D_l f` does not depend on `x_a` or on `x_b`, a variable relevant for `D_l f` is relevant
for `f` on both sides of `x_a x_b`. -/
lemma mem_relSet_onSide_of_rel {f : (κ → ℤˣ) → ℤˣ} {a b : κ} (hab : a ≠ b) {l k : κ}
    (hla : l ≠ a) (hlb : l ≠ b) (hka : k ≠ a) (hkb : k ≠ b) (hkl : k ≠ l)
    (hk : k ∈ rel (deriv l (toReal f)))
    (h : a ∉ rel (deriv l (toReal f)) ∨ b ∉ rel (deriv l (toReal f))) (ε : ℤˣ) :
    k ∈ relSet (onSide a b ε f) := by
  obtain ⟨y, hy⟩ := mem_rel.mp hk
  rcases h with ha | hb
  · refine mem_relSet_onSide_of_deriv hab hla hlb hka hkb hkl
      (y := Function.update y a (ε * y b)) ?_ ?_
    · rw [Function.update_self, Function.update_of_ne hab.symm, mul_assoc, Int.units_mul_self,
        mul_one]
    · have h1 : flip k (Function.update y a (ε * y b)) =
          Function.update (flip k y) a (ε * y b) := by
        simp only [flip]
        rw [Function.update_of_ne hka, Function.update_comm hka]
      rw [h1, apply_update_of_notMem_rel ha, apply_update_of_notMem_rel ha]
      exact hy
  · refine mem_relSet_onSide_of_deriv hab hla hlb hka hkb hkl
      (y := Function.update y b (ε * y a)) ?_ ?_
    · rw [Function.update_self, Function.update_of_ne hab, mul_comm ε, ← mul_assoc,
        Int.units_mul_self, one_mul]
    · have h1 : flip k (Function.update y b (ε * y a)) =
          Function.update (flip k y) b (ε * y a) := by
        simp only [flip]
        rw [Function.update_of_ne hkb, Function.update_comm hkb]
      rw [h1, apply_update_of_notMem_rel hb, apply_update_of_notMem_rel hb]
      exact hy

end Sides

/-! ### Families of disjoint flats of derivatives -/

section Families

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `F = ∑_{j ∈ J} 1_{A_j}` for the flats `A_j` given by the equations valid on `{D_j f ≠ 0}`. -/
noncomputable def indF (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) (x : κ → ℤˣ) : ℝ :=
  ∑ j ∈ J, if x ∈ hull (supp (deriv j (toReal f))) then 1 else 0

/-- A family of disjoint flats `A_j`, `j ∈ J`, whose derivatives `D_j f` have influence `I₀`,
`r₀` relevant variables and `c` independent equations, with a labelling of the indices that
gives the blocks of every `A_j`, and with no index `j` appearing in any of the derivatives. -/
structure Good {L : Type*} (I₀ : ℝ) (r₀ c : ℕ) (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ)
    (lab : κ → L) : Prop where
  infl_eq : ∀ j ∈ J, infl f j = I₀
  card_rel : ∀ j ∈ J, (rel (deriv j (toReal f))).card = r₀
  eqCount_eq : ∀ j ∈ J, eqCount (supp (deriv j (toReal f))) = c
  le_one : ∀ x, indF f J x ≤ 1
  lab_of_linked : ∀ j ∈ J, ∀ α β, α ≠ β → Linked (supp (deriv j (toReal f))) α β →
    lab α = lab β
  linked_of_lab : ∀ j ∈ J, ∀ α ∈ rel (deriv j (toReal f)), ∀ β ∈ rel (deriv j (toReal f)),
    lab α = lab β → Linked (supp (deriv j (toReal f))) α β
  notMem_rel : ∀ j ∈ J, ∀ l ∈ J, j ∉ rel (deriv l (toReal f))

variable {L : Type*} {I₀ : ℝ} {r₀ c : ℕ} {f : (κ → ℤˣ) → ℤˣ} {J : Finset κ} {lab : κ → L}

lemma Good.supp_nonempty (hJ : Good I₀ r₀ c f J lab) (hI : 0 < I₀) {j : κ}
    (hj : j ∈ J) : (supp (deriv j (toReal f))).Nonempty := by
  have h := hJ.infl_eq j hj
  rw [← h, infl] at hI
  rw [← Finset.card_pos]
  exact_mod_cast (div_pos_iff_of_pos_right two_pow_card_pos).mp hI

lemma sum_indF_mul (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) (G : (κ → ℤˣ) → ℝ) :
    ∑ x, indF f J x * G x = ∑ j ∈ J, ∑ x ∈ hull (supp (deriv j (toReal f))), G x := by
  unfold indF
  simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

lemma Good.fourier_empty (hJ : Good I₀ r₀ c f J lab) (hI : 0 < I₀) :
    fourier (indF f J) ∅ * 2 ^ c = J.card := by
  have hA : ∀ j ∈ J, (∑ _x ∈ hull (supp (deriv j (toReal f))), (1 : ℝ)) * 2 ^ c =
      2 ^ Fintype.card κ := by
    intro j hj
    have := card_hull_mul (hJ.supp_nonempty hI hj)
    rw [hJ.eqCount_eq j hj] at this
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast this
  have h1 := sum_indF_mul f J (fun _ => 1)
  simp only [mul_one] at h1
  rw [fourier]
  simp only [chi_empty, mul_one]
  rw [h1, mul_assoc, Finset.sum_mul, Finset.sum_congr rfl hA, Finset.sum_const, nsmul_eq_mul]
  field_simp

lemma Good.card_le (hJ : Good I₀ r₀ c f J lab) (hI : 0 < I₀) : J.card ≤ 2 ^ c := by
  have h := hJ.fourier_empty hI
  have h2 : fourier (indF f J) ∅ ≤ 1 := by
    rw [fourier]
    simp only [chi_empty, mul_one]
    have : ∑ x, indF f J x ≤ ∑ _x : κ → ℤˣ, (1 : ℝ) := Finset.sum_le_sum fun x _ => hJ.le_one x
    rw [Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul, mul_one] at this
    push_cast at this
    rw [inv_mul_le_iff₀ two_pow_card_pos]
    linarith
  have : (J.card : ℝ) ≤ 2 ^ c := by
    rw [← h]
    have : (0 : ℝ) < 2 ^ c := by positivity
    nlinarith
  exact_mod_cast this

lemma Good.one_of_fourier (hJ : Good I₀ r₀ c f J lab) (hI : 0 < I₀) (hJne : J.Nonempty)
    (h : ∀ S : Finset κ, S.Nonempty → fourier (indF f J) S = 0) : ∀ x, indF f J x = 1 := by
  have hconst : ∀ x, indF f J x = fourier (indF f J) ∅ := by
    intro x
    rw [fourier_expansion (indF f J) x, Finset.sum_eq_single ∅]
    · rw [chi_empty, mul_one]
    · intro S _ hS
      rw [h S (Finset.nonempty_iff_ne_empty.mpr hS), zero_mul]
    · simp
  obtain ⟨j, hj⟩ := hJne
  obtain ⟨x₀, hx₀⟩ := hJ.supp_nonempty hI hj
  have hx₀' : x₀ ∈ hull (supp (deriv j (toReal f))) := subset_hull _ hx₀
  have h1 : 1 ≤ indF f J x₀ := by
    unfold indF
    calc (1 : ℝ) = if x₀ ∈ hull (supp (deriv j (toReal f))) then 1 else 0 := by simp [hx₀']
      _ ≤ _ := Finset.single_le_sum
          (f := fun j => if x₀ ∈ hull (supp (deriv j (toReal f))) then (1 : ℝ) else 0)
          (fun i _ => by split_ifs <;> norm_num) hj
  have h2 : indF f J x₀ = 1 := le_antisymm (hJ.le_one x₀) h1
  intro x
  rw [hconst x, ← hconst x₀, h2]

/-- The family `{i₀}`, labelled by the blocks of `{D_{i₀} f₀ ≠ 0}`. -/
lemma good_base (f₀ : (κ → ℤˣ) → ℤˣ) (i₀ : κ) :
    Good (infl f₀ i₀) (rel (deriv i₀ (toReal f₀))).card (eqCount (supp (deriv i₀ (toReal f₀))))
      f₀ {i₀} (blockOf (supp (deriv i₀ (toReal f₀)))) where
  infl_eq j hj := by rw [Finset.mem_singleton.mp hj]
  card_rel j hj := by rw [Finset.mem_singleton.mp hj]
  eqCount_eq j hj := by rw [Finset.mem_singleton.mp hj]
  le_one x := by
    unfold indF
    rw [Finset.sum_singleton]
    split_ifs <;> norm_num
  lab_of_linked j hj α β _ h := by
    rw [Finset.mem_singleton.mp hj] at h
    ext γ
    rw [mem_blockOf, mem_blockOf]
    exact ⟨h.symm.trans, h.trans⟩
  linked_of_lab j hj α _ β _ h := by
    rw [Finset.mem_singleton.mp hj]
    have : β ∈ blockOf (supp (deriv i₀ (toReal f₀))) α := by
      rw [h]
      exact mem_blockOf_self _ β
    exact mem_blockOf.mp this
  notMem_rel j hj l hl := by
    rw [Finset.mem_singleton.mp hj, Finset.mem_singleton.mp hl]
    exact notMem_rel_deriv _ _

/-- A character with a nonzero sum over the flat of `A` uses two distinct indices linked in `A`:
otherwise the signs of the block of an index of `S` change the sign of the character. -/
lemma exists_linked_of_sum_chi {A : Finset (κ → ℤˣ)} {S : Finset κ} (hS : S.Nonempty)
    (h : ∑ x ∈ hull A, chi S x ≠ 0) : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ Linked A a b := by
  obtain ⟨a, ha⟩ := hS
  by_contra hcon
  push Not at hcon
  apply h
  have hBmem : blockOf A a ∈ blocks A := by
    refine mem_blocks.mpr ⟨a, ?_⟩
    ext b
    simp only [mem_blockOf, Finset.mem_filter, Finset.mem_univ, true_and]
  have hSB : ∀ k ∈ S, k ∈ blockOf A a ↔ k = a := by
    intro k hk
    rw [mem_blockOf]
    constructor
    · intro hl
      by_contra hka
      exact hcon a ha k hk (Ne.symm hka) hl
    · rintro rfl
      exact linked_refl A k
  have hinv : ∀ x, flipSet (blockOf A a) (flipSet (blockOf A a) x) = x := by
    intro x
    funext k
    by_cases hk : k ∈ blockOf A a <;> simp [flipSet, hk]
  have hchi : ∀ x, chi S (flipSet (blockOf A a) x) = -chi S x := by
    intro x
    rw [chi, chi, ← Finset.mul_prod_erase S _ ha, ← Finset.mul_prod_erase S _ ha]
    have h1 : flipSet (blockOf A a) x a = -x a := by
      simp [flipSet, (hSB a ha).mpr rfl]
    have h2 : ∏ k ∈ S.erase a, sgn (flipSet (blockOf A a) x k) = ∏ k ∈ S.erase a, sgn (x k) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hkB : k ∉ blockOf A a := fun h' =>
        Finset.ne_of_mem_erase hk ((hSB k (Finset.mem_of_mem_erase hk)).mp h')
      simp [flipSet, hkB]
    rw [h1, h2, sgn_neg, neg_mul]
  have hsum : ∑ x ∈ hull A, chi S x = ∑ x ∈ hull A, -chi S x :=
    Finset.sum_nbij' (flipSet (blockOf A a)) (flipSet (blockOf A a))
      (fun x hx => flipSet_mem_hull hBmem hx) (fun x hx => flipSet_mem_hull hBmem hx)
      (fun x _ => hinv x) (fun x _ => hinv x) (fun x _ => by rw [hchi, neg_neg])
  rw [Finset.sum_neg_distrib] at hsum
  linarith

end Families

/-! ### The construction of (7) applied to a family -/

section Doubling

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {L : Type*} {I₀ : ℝ} {r₀ c : ℕ}
  {f : (κ → ℤˣ) → ℤˣ} {J : Finset κ} {lab : κ → L}

/-- Derivatives which are signed renamings of the derivatives of a good family, with compatible
labels and indices, form a good family as soon as their flats are disjoint. -/
lemma good_of_rep {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    (hJ : Good I₀ r₀ c f J lab) (hI : 0 < I₀) {g : (κ' → ℤˣ) → ℤˣ} {J' : Finset κ'}
    {lab' : κ' → L}
    (hrep : ∀ l' ∈ J', ∃ l ∈ J, ∃ (ρ : κ ↪ κ') (s : κ → ℤˣ),
      deriv l' (toReal g) = (fun w => deriv l (toReal f) (sEmb ρ s w)) ∧
      (∀ k ∈ rel (deriv l (toReal f)), lab' (ρ k) = lab k) ∧ (∀ k, ρ k ∈ J' → k ∈ J))
    (hle : ∀ w, indF g J' w ≤ 1) : Good I₀ r₀ c g J' lab' where
  infl_eq l' hl' := by
    obtain ⟨l, hl, ρ, s, hD, hlab, -⟩ := hrep l' hl'
    have h := (transfer_sEmb ρ s (hJ.supp_nonempty hI hl) lab lab' hlab).1
    rw [← hJ.infl_eq l hl, infl, infl, hD, h]
  card_rel l' hl' := by
    obtain ⟨l, hl, ρ, s, hD, hlab, -⟩ := hrep l' hl'
    rw [hD, (transfer_sEmb ρ s (hJ.supp_nonempty hI hl) lab lab' hlab).2.1, hJ.card_rel l hl]
  eqCount_eq l' hl' := by
    obtain ⟨l, hl, ρ, s, hD, hlab, -⟩ := hrep l' hl'
    rw [hD, (transfer_sEmb ρ s (hJ.supp_nonempty hI hl) lab lab' hlab).2.2.1,
      hJ.eqCount_eq l hl]
  le_one := hle
  lab_of_linked l' hl' α β hαβ hlink := by
    obtain ⟨l, hl, ρ, s, hD, hlab, -⟩ := hrep l' hl'
    rw [hD] at hlink
    exact (transfer_sEmb ρ s (hJ.supp_nonempty hI hl) lab lab' hlab).2.2.2.1
      (hJ.lab_of_linked l hl) α β hαβ hlink
  linked_of_lab l' hl' α hα β hβ hαβ := by
    obtain ⟨l, hl, ρ, s, hD, hlab, -⟩ := hrep l' hl'
    rw [hD] at hα hβ ⊢
    exact (transfer_sEmb ρ s (hJ.supp_nonempty hI hl) lab lab' hlab).2.2.2.2
      (hJ.linked_of_lab l hl) α hα β hβ hαβ
  notMem_rel j' hj' l' hl' := by
    obtain ⟨l, hl, ρ, s, hD, -, hρJ⟩ := hrep l' hl'
    rw [hD, rel_comp_sEmb, Finset.mem_map]
    rintro ⟨k, hk, rfl⟩
    exact hJ.notMem_rel k (hρJ k hj') l hl hk

/-- The point of the side `x_a x_b = ε` read by the construction of (7). -/
def dblPt (a b : κ) (ε : ℤˣ) (V : Finset κ) (w : κ ⊕ V → ℤˣ) : κ → ℤˣ :=
  if w (Sum.inl a) * w (Sum.inl b) = ε then fun k => w (Sum.inl k) else otherPt a V w

lemma dbl_eq_dblPt {α : Type*} (a b : κ) (ε : ℤˣ) (V : Finset κ)
    (φ : (κ → ℤˣ) → α) (w : κ ⊕ V → ℤˣ) : dbl a b ε V φ w = φ (dblPt a b ε V w) := by
  unfold dbl dblPt
  split_ifs <;> rfl

lemma dblPt_of_eq {a b : κ} {ε : ℤˣ} {V : Finset κ} {w : κ ⊕ V → ℤˣ}
    (h : w (Sum.inl a) * w (Sum.inl b) = ε) : dblPt a b ε V w = fun k => w (Sum.inl k) :=
  ite_eq_left h

lemma dblPt_of_ne {a b : κ} {ε : ℤˣ} {V : Finset κ} {w : κ ⊕ V → ℤˣ}
    (h : w (Sum.inl a) * w (Sum.inl b) ≠ ε) : dblPt a b ε V w = otherPt a V w :=
  ite_eq_right h

lemma dblPt_side {a b : κ} (hab : a ≠ b) (ε : ℤˣ) {V : Finset κ} (haV : a ∉ V)
    (hbV : b ∉ V) (w : κ ⊕ V → ℤˣ) : dblPt a b ε V w a * dblPt a b ε V w b = ε := by
  by_cases h : w (Sum.inl a) * w (Sum.inl b) = ε
  · rw [dblPt_of_eq h]
    exact h
  · rw [dblPt_of_ne h, otherPt_mul_otherPt hab haV hbV, Int.units_ne_iff_eq_neg.mp h, neg_neg]

lemma sEmb_inl_one {V : Finset κ} (w : κ ⊕ V → ℤˣ) :
    sEmb Function.Embedding.inl 1 w = fun k => w (Sum.inl k) := by
  funext k
  simp [sEmb]

lemma sEmb_dblIdx {a : κ} {V : Finset κ} (haV : a ∉ V) (w : κ ⊕ V → ℤˣ) :
    sEmb (dblIdx V) (Function.update 1 a (-1)) w = otherPt a V w := by
  rw [otherPt_eq_flip_dblIdx haV]
  funext k
  by_cases hk : k = a
  · rw [hk]
    simp [sEmb, flip]
  · simp [sEmb, flip, Function.update_of_ne hk]

/-- `k ↦ inl (swap a b k)`. -/
def swapInl (a b : κ) (V : Finset κ) : κ ↪ κ ⊕ V :=
  (Equiv.swap a b).toEmbedding.trans Function.Embedding.inl

lemma swapInl_apply (a b : κ) (V : Finset κ) (k : κ) :
    swapInl a b V k = Sum.inl (Equiv.swap a b k) :=
  rfl

/-- The construction of (7) at two indices linked in a flat of a good family of a maximizer: a
maximizer with a good family, whose sum of indicators is the construction applied to the old
sum. -/
lemma good_dbl {d : ℕ} (hf : IsMax d f) (hJ : Good I₀ r₀ c f J lab) (hI : 0 < I₀)
    {j₀ : κ} (hj₀ : j₀ ∈ J) {a b : κ} (hab : a ≠ b)
    (hlink : Linked (supp (deriv j₀ (toReal f))) a b) (ε : ℤˣ) {V : Finset κ}
    (hV : V = onlyOn f a b ε) :
    ∃ J' : Finset (κ ⊕ V), IsMax d (dbl a b ε V f) ∧
      Good I₀ r₀ c (dbl a b ε V f) J' (Sum.elim lab fun v => lab v.1) ∧
      ∀ w, indF (dbl a b ε V f) J' w = dbl a b ε V (indF f J) w := by
  obtain ⟨V', hV'⟩ : ∃ V', V' = onlyOn f a b (-ε) := ⟨_, rfl⟩
  have hne : ∀ l ∈ J, (supp (deriv l (toReal f))).Nonempty := fun l hl => hJ.supp_nonempty hI hl
  have haJ : a ∉ J := fun h =>
    hJ.notMem_rel a h j₀ hj₀ (mem_rel_of_linked hab hlink (hne j₀ hj₀))
  have hbJ : b ∉ J := fun h =>
    hJ.notMem_rel b h j₀ hj₀ (mem_rel_of_linked hab.symm hlink.symm (hne j₀ hj₀))
  have hla : ∀ l ∈ J, l ≠ a := fun l hl h => haJ (h ▸ hl)
  have hlb : ∀ l ∈ J, l ≠ b := fun l hl h => hbJ (h ▸ hl)
  have hlabab : lab a = lab b := hJ.lab_of_linked j₀ hj₀ a b hab hlink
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
    have hc := card_onlyOn_eq f hf hab
    have hpos : 0 < (onlyOn f a b (x₀ a * x₀ b)).card := Finset.card_pos.mpr ⟨j₀, hmem⟩
    rw [← Finset.card_pos, hV]
    rcases Int.units_eq_one_or ε with h | h <;>
      rcases Int.units_eq_one_or (x₀ a * x₀ b) with h' | h' <;>
      rw [h] <;> rw [h'] at hpos <;> omega
  -- an index of `J` on neither side does not see both `a` and `b`, nor the indices of `V`
  have hother : ∀ l ∈ J, l ∉ V → l ∉ V' →
      a ∉ rel (deriv l (toReal f)) ∨ b ∉ rel (deriv l (toReal f)) := by
    intro l hl hlV hlV'
    by_contra hcon
    push Not at hcon
    have hlk := hJ.linked_of_lab l hl a hcon.1 b hcon.2 hlabab
    obtain ⟨x₀, hx₀⟩ := hne l hl
    have hmem := mem_onlyOn_of_side hab (x₀ a * x₀ b) (hla l hl) (hlb l hl) (hne l hl)
      fun x hx => hlk x hx x₀ hx₀
    rcases eq_or_ne (x₀ a * x₀ b) ε with h | h
    · rw [h, ← hV] at hmem
      exact hlV hmem
    · rw [Int.units_ne_iff_eq_neg.mp h, ← hV'] at hmem
      exact hlV' hmem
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
      deriv (Sum.inl l) (toReal (dbl a b ε V f)) = fun w => deriv l (toReal f) (sEmb ρ s w) := by
    intro l hl hlV ρ s hag
    funext w
    rw [toReal_dbl, deriv_dbl_inl (toReal f) ε V (hla l hl) (hlb l hl) hlV, dbl_eq_dblPt]
    exact dependsOn_rel _ _ _ fun k hk => (hag w k hk).symm
  have hA2 : ∀ l ∈ J, l ∉ V → l ∉ V' → a ∉ rel (deriv l (toReal f)) → ∀ w : κ ⊕ V → ℤˣ,
      ∀ k ∈ rel (deriv l (toReal f)), sEmb Function.Embedding.inl 1 w k = dblPt a b ε V w k := by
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
  obtain ⟨J', hJ'⟩ : ∃ J' : Finset (κ ⊕ V),
      J' = (J.filter (· ∉ V')).disjSum (J.subtype (· ∈ V)) := ⟨_, rfl⟩
  have hinl : ∀ k, (Sum.inl k : κ ⊕ V) ∈ J' → k ∈ J := fun k hk => by
    rw [hJ', Finset.inl_mem_disjSum, Finset.mem_filter] at hk
    exact hk.1
  have hF : ∀ w, indF (dbl a b ε V f) J' w = dbl a b ε V (indF f J) w := by
    intro w
    rw [dbl_eq_dblPt]
    unfold indF
    rw [hJ', Finset.sum_disjSum]
    have h2 : ∑ v ∈ J.subtype (· ∈ V),
        (if w ∈ hull (supp (deriv (Sum.inr v) (toReal (dbl a b ε V f)))) then (1 : ℝ) else 0) =
        ∑ l ∈ J.filter (· ∈ V),
          if otherPt a V w ∈ hull (supp (deriv l (toReal f))) then 1 else 0 := by
      rw [← Finset.sum_subtype_eq_sum_filter
        (fun l => if otherPt a V w ∈ hull (supp (deriv l (toReal f))) then (1 : ℝ) else 0)]
      refine Finset.sum_congr rfl fun v _ => if_congr ?_ rfl rfl
      rw [mem_hull_supp_of_eq (hR4 v) w, sEmb_dblIdx haV]
    rw [h2, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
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
        · exact if_congr ((mem_hull_supp_of_eq (hR23 l hl hlV _ _ (hA2 l hl hlV hlV' ha)) w).trans
            (mem_hull_congr (hne l hl) (hA2 l hl hlV hlV' ha w))) rfl rfl
        · exact if_congr ((mem_hull_supp_of_eq (hR23 l hl hlV _ _ (hA3 l hl hlV hlV' hb)) w).trans
            (mem_hull_congr (hne l hl) (hA3 l hl hlV hlV' hb w))) rfl rfl
  refine ⟨J', by subst hV; exact isMax_dbl f hf hab ε hVne, good_of_rep hJ hI ?_ ?_, hF⟩
  · intro l' hl'
    rcases l' with l | v
    · have hl'' := hl'
      rw [hJ', Finset.inl_mem_disjSum, Finset.mem_filter] at hl''
      obtain ⟨hl, hlV'⟩ := hl''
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
    · have hl'' := hl'
      rw [hJ', Finset.inr_mem_disjSum, Finset.mem_subtype] at hl''
      refine ⟨v.1, hl'', dblIdx V, Function.update 1 a (-1), hR4 v, fun k _ => ?_, fun k hk => ?_⟩
      · rw [dblIdx_apply]
        split_ifs <;> rfl
      · rw [dblIdx_apply] at hk
        split_ifs at hk with hkV
        · rw [hJ', Finset.inr_mem_disjSum, Finset.mem_subtype] at hk
          exact hk
        · exact hinl k hk
  · intro w
    rw [hF w, dbl_eq_dblPt]
    exact hJ.le_one _

end Doubling

/-! ### The descent on the size of a nonzero coefficient -/

section Descent

variable {κ : Type} [Fintype κ] [DecidableEq κ] {L : Type*} {I₀ : ℝ} {r₀ c : ℕ}
  {f : (κ → ℤˣ) → ℤˣ} {J : Finset κ} {lab : κ → L}

/-- For a family of the largest size `M`, a nonzero coefficient `F̂(S)`, `S ≠ ∅`, gives a nonzero
coefficient on a smaller nonempty set, for a family of size `M` of some maximizer: by (8) with
`T = ∅`, `F̂(e) = 0` for two linked indices `e = {a, b} ⊆ S`, and then `S \ e` works either for
`F` or, by (8) again, for the construction of (7). -/
lemma descent {d M : ℕ} (hf : IsMax d f) (hJ : Good I₀ r₀ c f J lab) (hI : 0 < I₀)
    (hJM : J.card = M)
    (hmax : ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (g : (κ' → ℤˣ) → ℤˣ) (J' : Finset κ'),
      IsMax d g → ∀ lab' : κ' → L, Good I₀ r₀ c g J' lab' → J'.card ≤ M)
    {S : Finset κ} (hSne : S.Nonempty) (hS : fourier (indF f J) S ≠ 0) :
    ∃ (κ' : Type) (_ : Fintype κ') (_ : DecidableEq κ') (g : (κ' → ℤˣ) → ℤˣ) (J' : Finset κ')
      (lab' : κ' → L), IsMax d g ∧ Good I₀ r₀ c g J' lab' ∧ J'.card = M ∧
      ∃ T : Finset κ', T.Nonempty ∧ T.card < S.card ∧ fourier (indF g J') T ≠ 0 := by
  have hsum : ∑ j ∈ J, ∑ x ∈ hull (supp (deriv j (toReal f))), chi S x ≠ 0 := by
    rw [← sum_indF_mul]
    intro h0
    apply hS
    rw [fourier, h0, mul_zero]
  obtain ⟨j, hj, hjS⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  obtain ⟨a, ha, b, hb, hab, hlink⟩ := exists_linked_of_sum_chi hSne hjS
  have haV := notMem_onlyOn_left f a b
  have hbV := notMem_onlyOn_right f a b
  have hsize : ∀ (ε : ℤˣ) (J' : Finset (κ ⊕ onlyOn f a b ε)) (lab' : κ ⊕ onlyOn f a b ε → L),
      Good I₀ r₀ c (dbl a b ε (onlyOn f a b ε) f) J' lab' →
      (∀ w, indF (dbl a b ε (onlyOn f a b ε) f) J' w =
        dbl a b ε (onlyOn f a b ε) (indF f J) w) →
      (fourier (indF f J) ∅ + sgn ε * fourier (indF f J) {a, b}) * 2 ^ c = J'.card := by
    intro ε J' lab' hJ' hF
    have hFe : indF (dbl a b ε (onlyOn f a b ε) f) J' = dbl a b ε (onlyOn f a b ε) (indF f J) :=
      funext hF
    have h := fourier_dbl_of_disjoint (indF f J) hab ε (haV ε) (hbV ε) (T := ∅)
      (Finset.notMem_empty a) (Finset.notMem_empty b) (Finset.disjoint_empty_left _)
    rw [Finset.map_empty, ← hFe, Finset.insert_empty] at h
    rw [← h]
    exact hJ'.fourier_empty hI
  obtain ⟨J₁, hg₁, hJ₁, hF₁⟩ := good_dbl hf hJ hI hj hab hlink 1 rfl
  obtain ⟨J₂, hg₂, hJ₂, hF₂⟩ := good_dbl hf hJ hI hj hab hlink (-1) rfl
  have h₀ := hJ.fourier_empty hI
  rw [hJM] at h₀
  have h₁ := hsize 1 J₁ _ hJ₁ hF₁
  have h₂ := hsize (-1) J₂ _ hJ₂ hF₂
  have hle₁ : (J₁.card : ℝ) ≤ M := by exact_mod_cast hmax _ _ J₁ hg₁ _ hJ₁
  have hle₂ : (J₂.card : ℝ) ≤ M := by exact_mod_cast hmax _ _ J₂ hg₂ _ hJ₂
  have hpow : (0 : ℝ) < 2 ^ c := by positivity
  rw [sgn_one, one_mul, add_mul] at h₁
  rw [sgn_neg, sgn_one, neg_one_mul, add_mul, neg_mul] at h₂
  have hab0 : fourier (indF f J) {a, b} = 0 := by
    have e : fourier (indF f J) {a, b} * 2 ^ c = 0 := le_antisymm (by linarith) (by linarith)
    exact (mul_eq_zero.mp e).resolve_right hpow.ne'
  have hJ₁M : J₁.card = M := by
    rw [hab0, zero_mul, add_zero, h₀] at h₁
    exact_mod_cast h₁.symm
  have hab' : ({a, b} : Finset κ) ≠ S := fun h => hS (h ▸ hab0)
  have hbS : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  obtain ⟨T, hT⟩ : ∃ T, T = (S.erase a).erase b := ⟨_, rfl⟩
  have haT : a ∉ T := fun h =>
    Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (hT ▸ h)) rfl
  have hbT : b ∉ T := fun h => Finset.ne_of_mem_erase (hT ▸ h) rfl
  have hins : insert a (insert b T) = S := by
    rw [hT, Finset.insert_erase hbS, Finset.insert_erase ha]
  have hTlt : T.card < S.card := by
    rw [hT]
    exact (Finset.card_erase_lt_of_mem hbS).trans (Finset.card_erase_lt_of_mem ha)
  have hTne : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hT0
    apply hab'
    rw [← hins, hT0, Finset.insert_empty]
  by_cases hT0 : fourier (indF f J) T = 0
  · refine ⟨κ ⊕ onlyOn f a b 1, inferInstance, inferInstance, _, J₁, _, hg₁, hJ₁, hJ₁M,
      T.map Function.Embedding.inl, hTne.map, by rw [Finset.card_map]; exact hTlt, ?_⟩
    have hFe : indF (dbl a b 1 (onlyOn f a b 1) f) J₁ = dbl a b 1 (onlyOn f a b 1) (indF f J) :=
      funext hF₁
    rw [hFe]
    by_cases hTV : Disjoint T (onlyOn f a b 1)
    · rw [fourier_dbl_of_disjoint (indF f J) hab 1 (haV 1) (hbV 1) haT hbT hTV, hins, hT0,
        sgn_one, zero_add, one_mul]
      exact hS
    · rw [fourier_dbl_of_not_disjoint (indF f J) hab 1 (haV 1) (hbV 1) haT hbT hTV, hins, hT0,
        sgn_one, zero_add, one_mul]
      exact div_ne_zero hS two_ne_zero
  · exact ⟨κ, inferInstance, inferInstance, f, J, lab, hf, hJ, hJM, T, hTne, hTlt, hT0⟩

end Descent

/-- **Lemma 4.** Applied to a maximizer `f₀` and a relevant index `i₀`, some maximizer `f`
(possibly on a larger set of variables) admits a partition into `m = 2^c` flats whose derivatives
are copies of `D_{i₀} f₀`, so they share its influence, its number of relevant variables, and its
number of equations. -/
theorem lemma4 {d : ℕ} {f₀ : (ι → ℤˣ) → ℤˣ} (hf₀ : DegLE (toReal f₀) d)
    (hN₀ : (relSet f₀).card = R d) {i₀ : ι} (hi₀ : i₀ ∈ relSet f₀) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (f : (κ → ℤˣ) → ℤˣ)
      (P : Partition f (eqCount (supp (deriv i₀ (toReal f₀))))
        (2 ^ eqCount (supp (deriv i₀ (toReal f₀))))),
      DegLE (toReal f) d ∧ (relSet f).card = R d ∧
      (∀ j, infl f (P.idx j) = infl f₀ i₀) ∧
      (∀ j, (rel (deriv (P.idx j) (toReal f))).card = (rel (deriv i₀ (toReal f₀))).card) := by
  classical
  set c := eqCount (supp (deriv i₀ (toReal f₀))) with hc
  set I₀ := infl f₀ i₀ with hI₀
  set r₀ := (rel (deriv i₀ (toReal f₀))).card with hr₀
  have hI : 0 < I₀ := (infl_pos_iff f₀ i₀).mpr hi₀
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  -- `P m`: some maximizer carries a good family of `m` flats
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
  have hcov : ∀ x, indF f J x = 1 := by
    refine hJ.one_of_fourier hI hJne fun S hS => ?_
    by_contra hS0
    exact hQ S.card ⟨κ, _, _, f, J, lab, hf, hJ, hJM, S, hS, rfl, hS0⟩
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
  refine ⟨κ, inferInstance, inferInstance, f,
    { idx := fun j => (eJ.symm j).1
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
        have hne : (eJ.symm j).1 ≠ (eJ.symm l).1 := fun h =>
          hjl (eJ.symm.injective (Subtype.ext h))
        have h2 : (2 : ℝ) ≤ indF f J x := by
          unfold indF
          calc (2 : ℝ) = ∑ k ∈ {(eJ.symm j).1, (eJ.symm l).1},
                if x ∈ hull (supp (deriv k (toReal f))) then (1 : ℝ) else 0 := by
                rw [Finset.sum_pair hne, ite_eq_left hxj, ite_eq_left hxl]
                norm_num
            _ ≤ _ := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => by
                  split_ifs <;> norm_num
                intro k hk
                rcases Finset.mem_insert.mp hk with rfl | hk
                · exact hmemJ j
                · rw [Finset.mem_singleton.mp hk]
                  exact hmemJ l
        linarith [hJ.le_one x]
      cover := fun x => by
        have h : (∑ k ∈ J, if x ∈ hull (supp (deriv k (toReal f))) then (1 : ℝ) else 0) ≠ 0 := by
          have h' := hcov x
          unfold indF at h'
          rw [h']
          exact one_ne_zero
        obtain ⟨k, hk, hxk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        refine ⟨eJ ⟨k, hk⟩, ?_⟩
        show x ∈ hull (supp (deriv (eJ.symm (eJ ⟨k, hk⟩)).1 (toReal f)))
        rw [Equiv.symm_apply_apply]
        by_contra hx
        exact hxk (ite_eq_right hx)
      eqCount_eq := fun j => by
        rw [eqCount_hull (hneJ j)]
        exact hJ.eqCount_eq _ (hmemJ j) },
    hf.1, hf.2, fun j => hJ.infl_eq _ (hmemJ j), fun j => hJ.card_rel _ (hmemJ j)⟩

end MaximalRelevantVariables
