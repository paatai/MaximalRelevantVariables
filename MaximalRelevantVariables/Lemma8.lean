module

public import MaximalRelevantVariables.Lemma7
public import MaximalRelevantVariables.Section4
public import MaximalRelevantVariables.Lemma3
public import MaximalRelevantVariables.Gval

/-!
# Lemma 8

For the partition of Lemma 7, two indices `a ≠ b` linked in every set of the partition form a
common pair; there is at most one common pair. Every term of degree `d` of `f` meets the common
pair or the indices relevant for every derivative whose block of the `j`-th set has a relevant
parameter; this gives `g ≤ 2 + G_j`. If equality holds, every such parameter `p` satisfies
`P_j(x) P_j(x^{(p)}) = 0`, which improves the energy bound `R(P_j) ≤ 2 s r`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MaximalRelevantVariables

open Finset

namespace Partition

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {f : (κ → ℤˣ) → ℤˣ} {c m : ℕ}

/-- The parameter function `P_j` of the `j`-th set. -/
noncomputable def par (P : Partition f c m) (j : Fin m) : (κ → ℤˣ) → ℝ :=
  param (P.A j) (deriv (P.idx j) (toReal f))

/-- The indices relevant for every derivative of the partition. -/
noncomputable def U (P : Partition f c m) : Finset κ :=
  univ.filter fun y => ∀ j, y ∈ rel (deriv (P.idx j) (toReal f))

/-- `G_j`: the relevant parameters of `P_j` outside the indices of `rel D_j \ Z` relevant for
some other derivative only. -/
noncomputable def G (P : Partition f c m) (j : Fin m) : ℕ :=
  (rel (P.par j) \ ((rel (deriv (P.idx j) (toReal f)) \ P.Z) \ P.U)).card

end Partition

/-- The support of `D_y f` lies in `B_y`, as soon as `y` is relevant for some derivative. -/
theorem Partition.exists_of_deriv_ne_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    {f : (κ → ℤˣ) → ℤˣ} {c m : ℕ} (P : Partition f c m)
    (hconst : ∀ y S, fourier (P.bind y) S ≠ 0 → ∃ σ : ℝ, (∀ x, P.bind y x ≠ 0 → chi S x = σ) ∧
      (∀ x, deriv y (toReal f) x ≠ 0 → chi S x = σ))
    {y : κ} {x : κ → ℤˣ} (hx : deriv y (toReal f) x ≠ 0)
    (hy : ∃ j, y ∈ rel (deriv (P.idx j) (toReal f))) :
    ∃ j, y ∈ rel (deriv (P.idx j) (toReal f)) ∧ x ∈ P.A j := by
  classical
  obtain ⟨j₀, hj₀⟩ := hy
  obtain ⟨x₀, hx₀⟩ := (isRel_iff_exists_deriv f (P.idx j₀)).mp (mem_relSet.mp (P.idx_rel j₀))
  have hx₀A : x₀ ∈ P.A j₀ := by
    rw [P.eq_hull j₀]
    exact subset_hull _ (mem_supp.mpr hx₀)
  have hb₀ : P.bind y x₀ = 1 := by
    unfold Partition.bind
    rw [ite_eq_left ⟨j₀, hj₀, hx₀A⟩]
  have hbx : P.bind y x = P.bind y x₀ := by
    rw [fourier_expansion (P.bind y) x, fourier_expansion (P.bind y) x₀]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : fourier (P.bind y) S = 0
    · simp [hS]
    · obtain ⟨σ, h1, h2⟩ := hconst y S hS
      rw [h2 x hx, h1 x₀ (by rw [hb₀]; exact one_ne_zero)]
  rw [hb₀] at hbx
  unfold Partition.bind at hbx
  by_contra hcon
  rw [ite_eq_right hcon] at hbx
  exact zero_ne_one hbx

namespace L8

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma flipSet_flipSet (B : Finset ι) (x : ι → ℤˣ) : flipSet B (flipSet B x) = x := by
  funext j
  unfold flipSet
  split_ifs <;> simp

lemma chi_flipSet (W B : Finset ι) (x : ι → ℤˣ) :
    chi W (flipSet B x) = (-1) ^ (W ∩ B).card * chi W x := by
  have h : ∀ i ∈ W, sgn (flipSet B x i) = (if i ∈ B then -1 else 1) * sgn (x i) := by
    intro i _
    unfold flipSet
    split_ifs <;> simp [sgn_neg]
  rw [chi, Finset.prod_congr rfl h, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const,
    Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter, chi]

/-- A character with an odd number of indices in a block sums to zero over a set stable under
flipping the block. -/
lemma sum_chi_eq_zero_of_odd {A' : Finset (ι → ℤˣ)} {B W : Finset ι}
    (hA' : ∀ x ∈ A', flipSet B x ∈ A') (hodd : Odd (W ∩ B).card) :
    ∑ x ∈ A', chi W x = 0 := by
  have h : ∑ x ∈ A', chi W x = ∑ x ∈ A', -chi W x := by
    refine Finset.sum_nbij' (flipSet B) (flipSet B) hA' hA' (fun x _ => flipSet_flipSet B x)
      (fun x _ => flipSet_flipSet B x) fun x _ => ?_
    rw [chi_flipSet, hodd.neg_one_pow]
    ring
  rw [Finset.sum_neg_distrib] at h
  linarith

lemma chi_neg' (S : Finset ι) (x : ι → ℤˣ) :
    chi S (fun j => -x j) = (-1) ^ S.card * chi S x := by
  simp only [chi, sgn_neg]
  exact Finset.prod_neg _

lemma eq_neg_one_pow_mul_of_parity' {φ : (ι → ℤˣ) → ℝ} {m : ℕ}
    (h : ∀ S, fourier φ S ≠ 0 → S.card % 2 = m % 2) (x : ι → ℤˣ) :
    φ (fun j => -x j) = (-1) ^ m * φ x := by
  rw [fourier_expansion φ (fun j => -x j), fourier_expansion φ x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : fourier φ S = 0
  · simp [hS]
  · rw [chi_neg', neg_one_pow_eq_pow_mod_two (R := ℝ) S.card, h S hS,
      ← neg_one_pow_eq_pow_mod_two]
    ring

/-- The derivatives of a maximizer have a parity. -/
lemma deriv_neg_of_max {f : (ι → ℤˣ) → ℤˣ} {d : ℕ} (hf : DegLE (toReal f) d)
    (hN : (relSet f).card = R d) (i : ι) (x : ι → ℤˣ) :
    deriv i (toReal f) (fun j => -x j) = (-1) ^ (d + 1) * deriv i (toReal f) x := by
  refine eq_neg_one_pow_mul_of_parity' (fun S hS => ?_) x
  rw [fourier_deriv] at hS
  split_ifs at hS with hi
  · exact absurd rfl hS
  · have := parity_of_maximizer hf hN hS
    rw [Finset.card_insert_of_notMem hi] at this
    omega

lemma neg_mem_supp_deriv {f : (ι → ℤˣ) → ℤˣ} {d : ℕ} (hf : DegLE (toReal f) d)
    (hN : (relSet f).card = R d) (i : ι) {x : ι → ℤˣ} (hx : x ∈ supp (deriv i (toReal f))) :
    (fun j => -x j) ∈ supp (deriv i (toReal f)) := by
  rw [mem_supp] at hx ⊢
  rw [deriv_neg_of_max hf hN]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hx

lemma glue_update_of_notMem' {H : Finset ι} {y : ι} (hy : y ∉ H) (a x : ι → ℤˣ) (v : ℤˣ) :
    glue H a (Function.update x y v) = Function.update (glue H a x) y v := by
  funext l
  by_cases hl : l = y
  · subst hl
    simp [glue, hy]
  · simp [glue, Function.update_of_ne hl]

lemma deriv_comp_glue {H : Finset ι} {y : ι} (hy : y ∉ H) (φ : (ι → ℤˣ) → ℝ) (a : ι → ℤˣ) :
    deriv y (fun x => φ (glue H a x)) = fun x => deriv y φ (glue H a x) := by
  funext x
  simp only [deriv, glue_update_of_notMem' hy]

lemma glue_eq_self_of_agree {H : Finset ι} {a x : ι → ℤˣ} (h : ∀ i ∈ H, x i = a i) :
    glue H a x = x := by
  funext i
  unfold glue
  split_ifs with hi
  · exact (h i hi).symm
  · rfl

lemma glue_flip_of_mem {H : Finset ι} {y : ι} (hy : y ∈ H) (a x : ι → ℤˣ) :
    glue H a (flip y x) = glue H a x := by
  funext l
  unfold glue
  split_ifs with hl
  · rfl
  · rw [flip, Function.update_of_ne (fun h => hl (by rw [h]; exact hy))]

lemma glue_flip_of_notMem' {H : Finset ι} {y : ι} (hy : y ∉ H) (a x : ι → ℤˣ) :
    glue H a (flip y x) = flip y (glue H a x) := by
  rw [flip, glue_update_of_notMem' hy, flip]
  congr 1
  simp [glue, hy]

lemma rel_comp_glue (φ : (ι → ℤˣ) → ℝ) (H : Finset ι) (a : ι → ℤˣ) :
    rel (fun x => φ (glue H a x)) ⊆ rel φ \ H := by
  intro y hy
  obtain ⟨x, hx⟩ := mem_rel.mp hy
  by_cases hyH : y ∈ H
  · exact absurd (by simp only [glue_flip_of_mem hyH]) hx
  · refine mem_sdiff.mpr ⟨mem_rel.mpr ⟨glue H a x, ?_⟩, hyH⟩
    simpa only [glue_flip_of_notMem' hyH] using hx

lemma degLE_comp_glue {φ : (ι → ℤˣ) → ℝ} {k : ℕ} (hφ : DegLE φ k) (H : Finset ι)
    (a : ι → ℤˣ) : DegLE (fun x => φ (glue H a x)) k := by
  intro U hU
  rw [fourier_comp_glue]
  refine Finset.sum_eq_zero fun S hS => ?_
  have hSU := (Finset.mem_filter.mp hS).2
  have hcard : U.card ≤ S.card := by
    rw [← hSU]
    exact Finset.card_le_card Finset.sdiff_subset
  rw [hφ S (lt_of_lt_of_le hU hcard), zero_mul]

lemma glue_glue_swap (H : Finset ι) (a x : ι → ℤˣ) :
    glue H (glue H a x) (glue H x a) = a := by
  funext t
  unfold glue
  split_ifs <;> rfl

/-- Averaging over all restrictions: `∑_a ∑_x g(glue H a x) = 2ⁿ ∑_z g(z)`. -/
lemma sum_sum_glue (g : (ι → ℤˣ) → ℝ) (H : Finset ι) :
    ∑ a, ∑ x, g (glue H a x) = 2 ^ Fintype.card ι * ∑ z, g z := by
  rw [← Finset.sum_product' (f := fun a x => g (glue H a x))]
  have h : ∑ p ∈ (univ : Finset (ι → ℤˣ)) ×ˢ (univ : Finset (ι → ℤˣ)), g (glue H p.1 p.2) =
      ∑ p ∈ (univ : Finset (ι → ℤˣ)) ×ˢ (univ : Finset (ι → ℤˣ)), g p.1 := by
    refine Finset.sum_nbij' (fun p => (glue H p.1 p.2, glue H p.2 p.1))
      (fun p => (glue H p.1 p.2, glue H p.2 p.1)) (fun _ _ => by simp) (fun _ _ => by simp)
      (fun p _ => ?_) (fun p _ => ?_) fun p _ => rfl
    · ext1
      · exact glue_glue_swap H p.1 p.2
      · exact glue_glue_swap H p.2 p.1
    · ext1
      · exact glue_glue_swap H p.1 p.2
      · exact glue_glue_swap H p.2 p.1
  rw [h, Finset.sum_product]
  simp only [Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  push_cast
  ring

lemma symmDiff_singleton_of_mem {v : ι} {Y : Finset ι} (hv : v ∈ Y) :
    symmDiff {v} Y = Y.erase v := by
  ext t
  simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨h1, h2⟩)
    · exact absurd hv h
    · exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩
    exact Or.inr ⟨h2, h1⟩

lemma symmDiff_singleton_of_notMem {v : ι} {Y : Finset ι} (hv : v ∉ Y) :
    symmDiff {v} Y = insert v Y := by
  ext t
  simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
  constructor
  · rintro (⟨rfl, -⟩ | ⟨h1, -⟩)
    · exact Or.inl rfl
    · exact Or.inr h1
  · rintro (rfl | h)
    · exact Or.inl ⟨rfl, hv⟩
    · by_cases ht : t = v
      · subst ht
        exact absurd h hv
      · exact Or.inr ⟨h, ht⟩

/-- In the orbit of `V` under `Δ e₁`, `Δ e₂` (two distinct pairs) some set has two elements. -/
lemma orbit_two {e₁ e₂ V : Finset ι} (h1 : e₁.card = 2) (h2 : e₂.card = 2) (hne : e₁ ≠ e₂) :
    2 ≤ V.card ∨ 2 ≤ (symmDiff V e₁).card ∨ 2 ≤ (symmDiff V e₂).card ∨
      2 ≤ (symmDiff (symmDiff V e₁) e₂).card := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hV, hV1, hV2, hV12⟩ := hcon
  rcases Nat.lt_succ_iff.mp hV |>.lt_or_eq with hV0 | hV1'
  · have : V = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this
    have he : symmDiff (∅ : Finset ι) e₁ = e₁ := by
      ext t
      simp [Finset.mem_symmDiff]
    rw [he] at hV1
    omega
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hV1'
    have hv1 : v ∈ e₁ := by
      by_contra h
      rw [symmDiff_singleton_of_notMem h, Finset.card_insert_of_notMem h] at hV1
      omega
    have hv2 : v ∈ e₂ := by
      by_contra h
      rw [symmDiff_singleton_of_notMem h, Finset.card_insert_of_notMem h] at hV2
      omega
    have hv12 : v ∉ symmDiff e₁ e₂ := by
      rw [Finset.mem_symmDiff]
      tauto
    rw [symmDiff_assoc, symmDiff_singleton_of_notMem hv12, Finset.card_insert_of_notMem hv12]
      at hV12
    have : symmDiff e₁ e₂ = ∅ := Finset.card_eq_zero.mp (by omega)
    exact hne (symmDiff_eq_bot.mp this)

/-- A function supported on two distinct equations `x_a x_b = σ₁`, `x_{a'} x_{b'} = σ₂` loses
two degrees when the four indices are fixed. -/
lemma degLE_comp_glue_two {φ : (ι → ℤˣ) → ℝ} {k : ℕ} (hφ : DegLE φ k) {e₁ e₂ : Finset ι}
    (h1 : e₁.card = 2) (h2 : e₂.card = 2) (hne : e₁ ≠ e₂) {σ₁ σ₂ : ℝ}
    (hσ₁ : ∀ x, φ x * chi e₁ x = σ₁ * φ x) (hσ₂ : ∀ x, φ x * chi e₂ x = σ₂ * φ x)
    (hs₁ : σ₁ ^ 2 = 1) (hs₂ : σ₂ ^ 2 = 1) (a : ι → ℤˣ) :
    DegLE (fun x => φ (glue (e₁ ∪ e₂) a x)) (k - 2) := by
  have hrel : ∀ (e : Finset ι) (σ : ℝ), (∀ x, φ x * chi e x = σ * φ x) → σ ^ 2 = 1 →
      ∀ S, fourier φ S = σ * fourier φ (symmDiff S e) := by
    intro e σ he hs S
    have h : fourier φ (symmDiff S e) = σ * fourier φ S := by
      have h1 : ∑ x, φ x * chi (symmDiff S e) x = σ * ∑ x, φ x * chi S x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← chi_mul, ← mul_assoc, mul_right_comm, he x]
        ring
      rw [sum_mul_chi_eq, sum_mul_chi_eq] at h1
      exact mul_left_cancel₀ two_pow_card_ne_zero (by rw [h1]; ring)
    rw [h, ← mul_assoc, ← sq, hs, one_mul]
  intro U hU
  rw [fourier_comp_glue]
  refine Finset.sum_eq_zero fun S hS => ?_
  have hSU : S \ (e₁ ∪ e₂) = U := (Finset.mem_filter.mp hS).2
  suffices hS0 : fourier φ S = 0 by rw [hS0, zero_mul]
  have hsplit : ∀ S' : Finset ι, S' \ (e₁ ∪ e₂) = U →
      S'.card = U.card + (S' ∩ (e₁ ∪ e₂)).card := by
    intro S' hS'
    rw [← hS', ← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ _),
      Finset.sdiff_union_inter]
  have hsd : ∀ (S' e : Finset ι), e ⊆ e₁ ∪ e₂ → symmDiff S' e \ (e₁ ∪ e₂) = S' \ (e₁ ∪ e₂) := by
    intro S' e he
    ext t
    simp only [Finset.mem_sdiff, Finset.mem_symmDiff]
    constructor
    · rintro ⟨h | ⟨h, -⟩, ht⟩
      · exact ⟨h.1, ht⟩
      · exact absurd (he h) ht
    · rintro ⟨h, ht⟩
      exact ⟨Or.inl ⟨h, fun h' => ht (he h')⟩, ht⟩
  have he₁ : e₁ ⊆ e₁ ∪ e₂ := Finset.subset_union_left
  have he₂ : e₂ ⊆ e₁ ∪ e₂ := Finset.subset_union_right
  have hinter : ∀ (S' e : Finset ι), e ⊆ e₁ ∪ e₂ →
      symmDiff S' e ∩ (e₁ ∪ e₂) = symmDiff (S' ∩ (e₁ ∪ e₂)) e := by
    intro S' e he
    ext t
    simp only [Finset.mem_inter, Finset.mem_symmDiff]
    constructor
    · rintro ⟨h | h, ht⟩
      · exact Or.inl ⟨⟨h.1, ht⟩, h.2⟩
      · exact Or.inr ⟨h.1, fun h' => h.2 h'.1⟩
    · rintro (h | h)
      · exact ⟨Or.inl ⟨h.1.1, h.2⟩, h.1.2⟩
      · exact ⟨Or.inr ⟨h.1, fun h' => h.2 ⟨h', he h.1⟩⟩, he h.1⟩
  have hbig : ∀ S' : Finset ι, S' \ (e₁ ∪ e₂) = U → 2 ≤ (S' ∩ (e₁ ∪ e₂)).card →
      fourier φ S' = 0 := by
    intro S' hS' h2'
    exact hφ S' (by rw [hsplit S' hS']; omega)
  rcases orbit_two (V := S ∩ (e₁ ∪ e₂)) h1 h2 hne with h | h | h | h
  · exact hbig S hSU h
  · rw [hrel e₁ σ₁ hσ₁ hs₁ S, hbig _ (by rw [hsd S e₁ he₁, hSU]) (by rw [hinter S e₁ he₁]; exact h),
      mul_zero]
  · rw [hrel e₂ σ₂ hσ₂ hs₂ S, hbig _ (by rw [hsd S e₂ he₂, hSU]) (by rw [hinter S e₂ he₂]; exact h),
      mul_zero]
  · rw [hrel e₁ σ₁ hσ₁ hs₁ S, hrel e₂ σ₂ hσ₂ hs₂ (symmDiff S e₁),
      hbig _ (by rw [hsd _ e₂ he₂, hsd S e₁ he₁, hSU])
        (by rw [hinter _ e₂ he₂, hinter S e₁ he₁]; exact h), mul_zero, mul_zero]

end Generic

section Generic2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `φ w_e = σ φ` with `σ² = 1`, then `φ̂(S) = σ φ̂(S Δ e)`. -/
lemma fourier_eq_mul_symmDiff {φ : (ι → ℤˣ) → ℝ} {e : Finset ι} {σ : ℝ}
    (he : ∀ x, φ x * chi e x = σ * φ x) (hs : σ ^ 2 = 1) (S : Finset ι) :
    fourier φ S = σ * fourier φ (symmDiff S e) := by
  have h : fourier φ (symmDiff S e) = σ * fourier φ S := by
    have h1 : ∑ x, φ x * chi (symmDiff S e) x = σ * ∑ x, φ x * chi S x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← chi_mul, ← mul_assoc, mul_right_comm, he x]
      ring
    rw [sum_mul_chi_eq, sum_mul_chi_eq] at h1
    exact mul_left_cancel₀ two_pow_card_ne_zero (by rw [h1]; ring)
  rw [h, ← mul_assoc, ← sq, hs, one_mul]

/-- A function invariant under flipping `u` has no Fourier mass on masks containing `u`. -/
lemma fourier_eq_zero_of_flip_inv {g : (ι → ℤˣ) → ℝ} {u : ι} (hg : ∀ x, g (flip u x) = g x)
    {S : Finset ι} (hu : u ∈ S) : fourier g S = 0 := by
  have h : ∑ x, g x * chi S x = 0 := sum_eq_zero_of_flip_neg u _ fun x => by
    rw [hg, chi_flip_of_mem hu]
    ring
  rw [sum_mul_chi_eq] at h
  exact (mul_eq_zero.mp h).resolve_left two_pow_card_ne_zero

/-- A character constant on a set stable under flipping a block meets the block evenly. -/
lemma even_inter_of_chi_const {A' : Finset (ι → ℤˣ)} {B S : Finset ι} {σ : ℝ}
    {x : ι → ℤˣ} (hx : x ∈ A') (hB : flipSet B x ∈ A') (hσ : ∀ y ∈ A', chi S y = σ) :
    Even (S ∩ B).card := by
  have h1 := hσ x hx
  have h2 := hσ _ hB
  rw [chi_flipSet, h1] at h2
  have hσ0 : σ ≠ 0 := by
    rw [← h1]
    exact chi_ne_zero S x
  have h3 : ((-1 : ℝ)) ^ (S ∩ B).card = 1 :=
    mul_right_cancel₀ hσ0 (h2.trans (one_mul σ).symm)
  rcases Nat.even_or_odd (S ∩ B).card with he | ho
  · exact he
  · rw [ho.neg_one_pow] at h3
    norm_num at h3

lemma symmDiff_inter_eq_singleton {V T B : Finset ι} {t : ι} (hTB : T ∩ B = {t})
    (hVB : Disjoint V B) : symmDiff V T ∩ B = {t} := by
  ext q
  simp only [Finset.mem_inter, Finset.mem_symmDiff]
  constructor
  · rintro ⟨h | h, hq⟩
    · exact absurd hq (Finset.disjoint_left.mp hVB h.1)
    · rw [← hTB]
      exact Finset.mem_inter.mpr ⟨h.1, hq⟩
  · intro hq
    have hq' : q ∈ T ∩ B := by
      rw [hTB]
      exact hq
    obtain ⟨hqT, hqB⟩ := Finset.mem_inter.mp hq'
    exact ⟨Or.inr ⟨hqT, fun hqV => Finset.disjoint_left.mp hVB hqV hqB⟩, hqB⟩

lemma sum_chi_mul_chi_eq_zero_of_block {A' : Finset (ι → ℤˣ)} {V T B : Finset ι} {t : ι}
    (hA' : ∀ x ∈ A', flipSet B x ∈ A') (hTB : T ∩ B = {t}) (hVB : Disjoint V B) :
    ∑ x ∈ A', chi V x * chi T x = 0 := by
  simp_rw [chi_mul]
  refine sum_chi_eq_zero_of_odd hA' ?_
  rw [symmDiff_inter_eq_singleton hTB hVB, Finset.card_singleton]
  exact odd_one

/-- If every other mask of `F` meets some flippable block oddly against `T`, then summing
`F w_T` over the set only sees the coefficient at `T`. -/
lemma sum_mul_chi_eq_of_odd {F : (ι → ℤˣ) → ℝ} {A' : Finset (ι → ℤˣ)} {T : Finset ι}
    (hodd : ∀ S, S ≠ T → fourier F S ≠ 0 →
      ∃ B : Finset ι, (∀ x ∈ A', flipSet B x ∈ A') ∧ Odd (symmDiff S T ∩ B).card) :
    ∑ x ∈ A', F x * chi T x = fourier F T * A'.card := by
  have h1 : ∀ x, F x * chi T x = ∑ S, fourier F S * chi (symmDiff S T) x := by
    intro x
    rw [fourier_expansion F x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [mul_assoc, chi_mul]
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_comm, Finset.sum_eq_single T]
  · rw [← Finset.mul_sum, symmDiff_self, Finset.bot_eq_empty]
    simp
  · intro S _ hST
    by_cases hS : fourier F S = 0
    · simp [hS]
    · obtain ⟨B, hB, hodd'⟩ := hodd S hST hS
      rw [← Finset.mul_sum, sum_chi_eq_zero_of_odd hB hodd', mul_zero]
  · intro h
    exact absurd (Finset.mem_univ T) h

lemma deriv_flip_self (i : ι) (φ : (ι → ℤˣ) → ℝ) (x : ι → ℤˣ) :
    deriv i φ (flip i x) = deriv i φ x := by
  simp only [deriv, flip, Function.update_idem]

lemma notMem_rel_deriv (i : ι) (φ : (ι → ℤˣ) → ℝ) : i ∉ rel (deriv i φ) := by
  intro h
  obtain ⟨x, hx⟩ := mem_rel.mp h
  exact hx (deriv_flip_self i φ x)

/-- A relevant parameter in a trivial block is relevant for the function itself. -/
lemma mem_rel_of_mem_rel_param {A : Finset (ι → ℤˣ)} {φ : (ι → ℤˣ) → ℝ} {r : ι}
    (hr : r ∉ eqIdx A) (h : r ∈ rel (param A φ)) : r ∈ rel φ := by
  obtain ⟨x, hx⟩ := mem_rel.mp h
  have hrep : rep A r = r := rep_eq_self_of_notMem_eqIdx hr
  have hlift : lift A (flip r x) = flip r (lift A x) := by
    funext a
    by_cases ha : a = r
    · subst ha
      simp only [lift, hrep, flip, Function.update_self]
      rw [mul_neg]
    · have hra : rep A a ≠ r := by
        intro h
        apply hr
        have hl : Linked A a r := h ▸ linked_rep A a
        exact mem_eqIdx.mpr ⟨a, ha, hl.symm⟩
      simp only [lift, flip, Function.update_of_ne hra, Function.update_of_ne ha]
  have hu : uFlat A (flip r (lift A x)) = uFlat A (lift A x) :=
    dependsOn_uFlat A _ _ fun q hq => by
      have hqr : q ≠ r := fun h => hr (h ▸ hq)
      simp [flip, Function.update_of_ne hqr]
  refine mem_rel.mpr ⟨lift A x, fun hφ => hx ?_⟩
  simp only [param, hlift, hu, hφ]

lemma exists_agree_of_not_linked {S : Finset (ι → ℤˣ)} (hneg : ∀ x ∈ S, (fun j => -x j) ∈ S)
    {a a' : ι} (hl : ¬ Linked S a a') (s s' : ℤˣ) : ∃ x ∈ S, x a = s ∧ x a' = s' := by
  have key : ∀ x ∈ S, x a * x a' = s * s' → ∃ x ∈ S, x a = s ∧ x a' = s' := by
    intro x hx hxs
    by_cases ha : x a = s
    · refine ⟨x, hx, ha, ?_⟩
      rw [ha] at hxs
      exact mul_left_cancel hxs
    · have h1 : x a = -s := Int.units_ne_iff_eq_neg.mp ha
      have h2 : x a' = -s' := by
        rw [h1] at hxs
        have h3 : s * x a' = s * -s' := by
          rw [mul_neg, ← hxs, neg_mul, neg_neg]
        exact mul_left_cancel h3
      exact ⟨fun j => -x j, hneg x hx, by simp [h1], by simp [h2]⟩
  simp only [Linked, not_forall] at hl
  obtain ⟨x, hx, y, hy, hxy⟩ := hl
  by_cases h : x a * x a' = s * s'
  · exact key x hx h
  · refine key y hy ?_
    have h1 := Int.units_ne_iff_eq_neg.mp h
    have h2 := Int.units_ne_iff_eq_neg.mp hxy
    exact (neg_inj.mp (h1.symm.trans h2)).symm

lemma exists_agree_one {S : Finset (ι → ℤˣ)} (hne : S.Nonempty)
    (hneg : ∀ x ∈ S, (fun j => -x j) ∈ S) (a : ι) (s : ℤˣ) : ∃ x ∈ S, x a = s := by
  obtain ⟨x, hx⟩ := hne
  by_cases ha : x a = s
  · exact ⟨x, hx, ha⟩
  · exact ⟨fun j => -x j, hneg x hx, by simp [Int.units_ne_iff_eq_neg.mp ha]⟩

lemma chi_pair_const {a b : ι} (hab : a ≠ b) {S : Finset (ι → ℤˣ)} (hl : Linked S a b)
    {x y : ι → ℤˣ} (hx : x ∈ S) (hy : y ∈ S) : chi {a, b} x = chi {a, b} y := by
  rw [chi, chi, Finset.prod_pair hab, Finset.prod_pair hab, ← sgn_mul, ← sgn_mul, hl x hx y hy]

lemma uFlat_sq_eq_prod' (A : Finset (ι → ℤˣ)) (x : ι → ℤˣ) :
    uFlat A x ^ 2 = ∏ b ∈ univ.filter (fun b => rep A b ≠ b),
      (1 + sgn (x b) * sgn (relSign A b * x (rep A b))) / 2 := by
  rw [uFlat, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun b _ => ?_
  linear_combination (1 / 4 : ℝ) * sgn_sq (x b) +
    (1 / 4 : ℝ) * sgn_sq (relSign A b * x (rep A b))

/-- For a function vanishing off a flat `A`, `∑ φ² = 2^{-c} ∑ P²`. -/
lemma sum_sq_eq_of_flat' {A : Finset (ι → ℤˣ)} (hA : IsFlat A) {φ : (ι → ℤˣ) → ℝ}
    (hφ : ∀ x, x ∉ A → φ x = 0) :
    ∑ x, φ x ^ 2 = (1 / 2) ^ eqCount A * ∑ x, param A φ x ^ 2 := by
  have key := sum_prod_mul_of_flip A (N := univ.filter fun b => rep A b ≠ b)
    (fun b hb => (mem_filter.mp hb).2) (g := fun x => param A φ x ^ 2) fun b hb x => by
      have hb' : b ∉ reps A := fun h => (mem_filter.mp hb).2 (mem_reps.mp h)
      have h : param A φ (flip b x) = param A φ x := dependsOn_param A φ _ _ fun j hj => by
        have hjb : j ≠ b := fun hjb => hb' (hjb ▸ hj)
        simp [flip, Function.update_of_ne hjb]
      show param A φ (flip b x) ^ 2 = param A φ x ^ 2
      rw [h]
  rw [← eqCount_eq_card_compl_reps] at key
  rw [← key]
  refine sum_congr rfl fun x _ => ?_
  show φ x ^ 2 = _ * param A φ x ^ 2
  rw [← uFlat_sq_eq_prod' A x, ← mul_pow, ← eq_uFlat_mul_param hA hφ x]

/-- The derivative energy of `p` when `φ(x) φ(x^{(p)}) = 0`. -/
lemma sum_sq_deriv_of_mul_flip_eq_zero {φ : (ι → ℤˣ) → ℝ} {p : ι}
    (h : ∀ x, φ x * φ (flip p x) = 0) :
    ∑ x, deriv p φ x ^ 2 = (∑ x, φ x ^ 2) / 2 := by
  have hpt : ∀ x, deriv p φ x ^ 2 = (φ x ^ 2 + φ (flip p x) ^ 2) / 4 := by
    intro x
    have e : deriv p φ x = (φ (Function.update x p 1) - φ (Function.update x p (-1))) / 2 := rfl
    have hx := h x
    rcases Int.units_eq_one_or (x p) with hxp | hxp
    · have h1 : Function.update x p 1 = x := by
        rw [← hxp]
        exact Function.update_eq_self p x
      have h2 : Function.update x p (-1) = flip p x := by rw [flip, hxp]
      rw [e, h1, h2]
      linear_combination (-1 / 2 : ℝ) * hx
    · have h1 : Function.update x p (-1) = x := by
        rw [← hxp]
        exact Function.update_eq_self p x
      have h2 : Function.update x p 1 = flip p x := by rw [flip, hxp, neg_neg]
      rw [e, h1, h2]
      linear_combination (-1 / 2 : ℝ) * hx
  rw [Finset.sum_congr rfl fun x _ => hpt x, ← Finset.sum_div, Finset.sum_add_distrib]
  have hflip : ∑ x, φ (flip p x) ^ 2 = ∑ x, φ x ^ 2 :=
    (flipEquiv p).sum_comp (fun x => φ x ^ 2)
  rw [hflip]
  ring

/-- **Energy bound.** A ternary function of degree at most `k` with `J` relevant inputs, of which
the inputs in `J₀` satisfy `φ(x) φ(x^{(p)}) = 0`, has
`(|J| - |J₀|) 2ⁿ + |J₀| 2^k ∑ φ² ≤ 2^{k+1} k ∑ φ²`. -/
theorem energy_bound {φ : (ι → ℤˣ) → ℝ} {k : ℕ} (hφ : IsTernary φ) (hk : DegLE φ k)
    {J J₀ : Finset ι} (hJ₀ : J₀ ⊆ J) (hJ : ∀ j ∈ J, ∃ T, j ∈ T ∧ fourier φ T ≠ 0)
    (h0 : ∀ p ∈ J₀, ∀ x, φ x * φ (flip p x) = 0) :
    ((J.card : ℝ) - J₀.card) * 2 ^ Fintype.card ι + J₀.card * 2 ^ k * ∑ x, φ x ^ 2 ≤
      2 ^ (k + 1) * k * ∑ x, φ x ^ 2 := by
  have hpos := two_pow_card_pos (ι := ι)
  have hone : ∀ j ∈ J, (2 : ℝ) ^ Fintype.card ι ≤ 2 ^ (k + 1) * ∑ x, deriv j φ x ^ 2 := by
    intro j hj
    obtain ⟨T, hjT, hT⟩ := hJ j hj
    obtain ⟨x₀, hx₀⟩ := (exists_deriv_ne_zero_iff j φ).mpr ⟨T, hjT, hT⟩
    have hsupp := card_support_ge (hk.deriv j) hx₀
    have hsupp' : ((2 : ℝ) ^ Fintype.card ι) ≤
        2 ^ (k - 1) * ((univ.filter fun x => deriv j φ x ≠ 0).card : ℝ) := by
      exact_mod_cast hsupp
    have hen : ((univ.filter fun x => deriv j φ x ≠ 0).card : ℝ) / 4 ≤ ∑ x, deriv j φ x ^ 2 := by
      rw [Finset.card_filter]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs with hx
      · linarith [abs_deriv_ternary_ge hφ j x hx]
      · rw [zero_div]
        exact sq_nonneg _
    have hk2 : (2 : ℝ) ^ (k + 1) = 4 * 2 ^ (k - 1) ∨ k = 0 := by
      rcases Nat.eq_zero_or_pos k with h | h
      · right
        exact h
      · left
        rw [show k + 1 = (k - 1) + 2 by omega, pow_add]
        ring
    rcases hk2 with hk2 | hk0
    · rw [hk2]
      nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) (k - 1)]
    · subst hk0
      exfalso
      exact hT (hk T (Finset.card_pos.mpr ⟨j, hjT⟩))
  have htot : ∑ j ∈ J, ∑ x, deriv j φ x ^ 2 ≤ k * ∑ x, φ x ^ 2 := by
    calc ∑ j ∈ J, ∑ x, deriv j φ x ^ 2
        ≤ ∑ j, ∑ x, deriv j φ x ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun j _ _ => Finset.sum_nonneg fun x _ => sq_nonneg _)
      _ = (2 : ℝ) ^ Fintype.card ι * ∑ T : Finset ι, (T.card : ℝ) * fourier φ T ^ 2 := by
          simp_rw [sum_sq_deriv]
          rw [← Finset.mul_sum, sum_card_mul]
      _ ≤ (2 : ℝ) ^ Fintype.card ι * ∑ T : Finset ι, (k : ℝ) * fourier φ T ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun T _ => ?_) hpos.le
          by_cases hT : fourier φ T = 0
          · simp [hT]
          · have : T.card ≤ k := by
              by_contra h
              exact hT (hk T (not_le.mp h))
            have : (T.card : ℝ) ≤ k := by exact_mod_cast this
            nlinarith [sq_nonneg (fourier φ T)]
      _ = k * ∑ x, φ x ^ 2 := by
          rw [← Finset.mul_sum, sum_sq_eq]
          ring
  have hsplit := Finset.sum_sdiff hJ₀ (f := fun j => ∑ x, deriv j φ x ^ 2)
  have hJ0sum : ∑ j ∈ J₀, ∑ x, deriv j φ x ^ 2 = J₀.card * ((∑ x, φ x ^ 2) / 2) := by
    rw [Finset.sum_congr rfl fun p hp => sum_sq_deriv_of_mul_flip_eq_zero (h0 p hp),
      Finset.sum_const, nsmul_eq_mul]
  have hrest : ((J \ J₀).card : ℝ) * 2 ^ Fintype.card ι ≤
      2 ^ (k + 1) * ∑ j ∈ J \ J₀, ∑ x, deriv j φ x ^ 2 := by
    rw [Finset.mul_sum]
    calc ((J \ J₀).card : ℝ) * 2 ^ Fintype.card ι = ∑ j ∈ J \ J₀, (2 : ℝ) ^ Fintype.card ι := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun j hj => hone j (Finset.sdiff_subset hj)
  have hcard : ((J \ J₀).card : ℝ) = J.card - J₀.card := by
    have := Finset.card_sdiff_add_card_eq_card hJ₀
    rw [← this]
    push_cast
    ring
  have hk2 : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
  have hp : (0 : ℝ) ≤ 2 ^ (k + 1) := by positivity
  rw [← hcard]
  calc ((J \ J₀).card : ℝ) * 2 ^ Fintype.card ι + J₀.card * 2 ^ k * ∑ x, φ x ^ 2
      ≤ 2 ^ (k + 1) * ∑ j ∈ J \ J₀, ∑ x, deriv j φ x ^ 2 +
          2 ^ (k + 1) * ∑ j ∈ J₀, ∑ x, deriv j φ x ^ 2 := by
        rw [hJ0sum]
        have h2 : (2 : ℝ) ^ (k + 1) * (J₀.card * ((∑ x, φ x ^ 2) / 2)) =
            J₀.card * 2 ^ k * ∑ x, φ x ^ 2 := by
          rw [hk2]
          ring
        linarith
    _ = 2 ^ (k + 1) * ∑ j ∈ J, ∑ x, deriv j φ x ^ 2 := by
        rw [← mul_add, hsplit]
    _ ≤ 2 ^ (k + 1) * (k * ∑ x, φ x ^ 2) := mul_le_mul_of_nonneg_left htot hp
    _ = 2 ^ (k + 1) * k * ∑ x, φ x ^ 2 := by ring

end Generic2

section PartitionBasics

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {f : (κ → ℤˣ) → ℤˣ} {c m : ℕ}
  (P : Partition f c m)

/-- `I_y`: the sets whose derivative depends on `y`. -/
noncomputable def Iset (y : κ) : Finset (Fin m) :=
  univ.filter fun j => y ∈ rel (deriv (P.idx j) (toReal f))

lemma mem_Iset {y : κ} {j : Fin m} : j ∈ Iset P y ↔ y ∈ rel (deriv (P.idx j) (toReal f)) := by
  simp [Iset]

lemma mem_U {y : κ} : y ∈ P.U ↔ ∀ j, y ∈ rel (deriv (P.idx j) (toReal f)) := by
  simp [Partition.U]

lemma supp_nonempty (j : Fin m) : (supp (deriv (P.idx j) (toReal f))).Nonempty := by
  obtain ⟨x, hx⟩ := (isRel_iff_exists_deriv f (P.idx j)).mp (mem_relSet.mp (P.idx_rel j))
  exact ⟨x, mem_supp.mpr hx⟩

lemma mem_A_of_ne (j : Fin m) {x : κ → ℤˣ} (hx : deriv (P.idx j) (toReal f) x ≠ 0) :
    x ∈ P.A j := by
  rw [P.eq_hull j]
  exact subset_hull _ (mem_supp.mpr hx)

lemma A_nonempty (j : Fin m) : (P.A j).Nonempty := by
  obtain ⟨x, hx⟩ := supp_nonempty P j
  exact ⟨x, mem_A_of_ne P j (mem_supp.mp hx)⟩

lemma deriv_eq_zero_of_notMem (j : Fin m) {x : κ → ℤˣ} (hx : x ∉ P.A j) :
    deriv (P.idx j) (toReal f) x = 0 := by
  by_contra h
  exact hx (mem_A_of_ne P j h)

lemma linked_A_iff (j : Fin m) {a b : κ} :
    Linked (P.A j) a b ↔ Linked (supp (deriv (P.idx j) (toReal f))) a b := by
  rw [P.eq_hull j]
  exact linked_hull_iff (supp_nonempty P j)

lemma eq_of_mem_A {j l : Fin m} {x : κ → ℤˣ} (hj : x ∈ P.A j) (hl : x ∈ P.A l) : j = l := by
  by_contra h
  exact Finset.disjoint_left.mp (P.pairwiseDisjoint j l h) hj hl

lemma not_linked_of_notMem_rel {φ : (κ → ℤˣ) → ℝ} {a b : κ} (hab : a ≠ b)
    (hne : (supp φ).Nonempty) (ha : a ∉ rel φ) : ¬ Linked (supp φ) a b := by
  intro hl
  obtain ⟨x, hx⟩ := hne
  have hfx : φ (flip a x) = φ x := by
    by_contra h
    exact ha (mem_rel.mpr ⟨x, h⟩)
  have hx' : flip a x ∈ supp φ := by
    rw [mem_supp] at hx ⊢
    rwa [hfx]
  have h := hl x hx (flip a x) hx'
  simp only [flip, Function.update_self, Function.update_of_ne hab.symm] at h
  rw [neg_mul] at h
  exact units_ne_neg_self _ h

lemma eqIdx_A_subset (j : Fin m) : eqIdx (P.A j) ⊆ rel (deriv (P.idx j) (toReal f)) := by
  intro a ha
  obtain ⟨b, hba, hl⟩ := mem_eqIdx.mp ha
  by_contra h
  exact not_linked_of_notMem_rel (Ne.symm hba) (supp_nonempty P j) h ((linked_A_iff P j).mp hl)

lemma mem_rel_of_linked (j : Fin m) {a b : κ} (hab : a ≠ b) (hl : Linked (P.A j) a b) :
    a ∈ rel (deriv (P.idx j) (toReal f)) :=
  eqIdx_A_subset P j (mem_eqIdx.mpr ⟨b, Ne.symm hab, hl⟩)

lemma idx_notMem_rel (j : Fin m) : P.idx j ∉ rel (deriv (P.idx j) (toReal f)) :=
  notMem_rel_deriv _ _

lemma blockOf_mem_blocks (j : Fin m) (t : κ) :
    blockOf (P.A j) t ∈ blocks (supp (deriv (P.idx j) (toReal f))) := by
  rw [← blocks_hull (supp_nonempty P j), ← P.eq_hull j]
  refine mem_blocks.mpr ⟨t, ?_⟩
  ext b
  simp [mem_blockOf]

lemma flipSet_blockOf_mem (j : Fin m) (t : κ) {x : κ → ℤˣ} (hx : x ∈ P.A j) :
    flipSet (blockOf (P.A j) t) x ∈ P.A j := by
  have h := blockOf_mem_blocks P j t
  rw [P.eq_hull j] at h hx ⊢
  exact flipSet_mem_hull h hx

lemma bind_eq_one {y : κ} {x : κ → ℤˣ} {j : Fin m}
    (hy : y ∈ rel (deriv (P.idx j) (toReal f))) (hx : x ∈ P.A j) : P.bind y x = 1 := by
  unfold Partition.bind
  rw [ite_eq_left ⟨j, hy, hx⟩]

lemma bind_eq_zero {y : κ} {x : κ → ℤˣ} {l : Fin m} (hx : x ∈ P.A l)
    (hy : y ∉ rel (deriv (P.idx l) (toReal f))) : P.bind y x = 0 := by
  unfold Partition.bind
  rw [ite_eq_right]
  rintro ⟨j, hj, hxj⟩
  rw [eq_of_mem_A P hxj hx] at hj
  exact hy hj

lemma bind_eq_of_Iset_eq {y z : κ} (h : Iset P y = Iset P z) : P.bind y = P.bind z := by
  funext x
  have hiff : ∀ j, y ∈ rel (deriv (P.idx j) (toReal f)) ↔
      z ∈ rel (deriv (P.idx j) (toReal f)) := fun j => by
    rw [← mem_Iset P, ← mem_Iset P, h]
  unfold Partition.bind
  simp only [hiff]

lemma bind_flip_self (u : κ) (x : κ → ℤˣ) : P.bind u (flip u x) = P.bind u x := by
  have key : ∀ x : κ → ℤˣ, (∃ j, u ∈ rel (deriv (P.idx j) (toReal f)) ∧ x ∈ P.A j) →
      ∃ j, u ∈ rel (deriv (P.idx j) (toReal f)) ∧ flip u x ∈ P.A j := by
    rintro x ⟨j, hu, hx⟩
    obtain ⟨l, hl⟩ := P.cover (flip u x)
    by_cases hul : u ∈ rel (deriv (P.idx l) (toReal f))
    · exact ⟨l, hul, hl⟩
    · exfalso
      have hue : u ∉ eqIdx (supp (deriv (P.idx l) (toReal f))) := by
        intro h
        apply hul
        apply eqIdx_A_subset P l
        rw [P.eq_hull l, eqIdx_hull (supp_nonempty P l)]
        exact h
      have hxl : x ∈ P.A l := by
        rw [P.eq_hull l] at hl ⊢
        exact (flip_mem_hull_iff (supp_nonempty P l) hue).mp hl
      rw [eq_of_mem_A P hx hxl] at hu
      exact hul hu
  unfold Partition.bind
  by_cases h : ∃ j, u ∈ rel (deriv (P.idx j) (toReal f)) ∧ x ∈ P.A j
  · rw [ite_eq_left h, ite_eq_left (key x h)]
  · rw [ite_eq_right h, ite_eq_right]
    intro h'
    apply h
    have := key (flip u x) h'
    rwa [flip_flip] at this

/-- `x_a x_b`, `a ≠ b`, is constant on every set of the partition. -/
def Common (a b : κ) : Prop := a ≠ b ∧ ∀ j, Linked (P.A j) a b

open Classical in
/-- The indices of the common products. -/
noncomputable def CI : Finset κ := univ.filter fun a => ∃ b, Common P a b

lemma mem_CI {a : κ} : a ∈ CI P ↔ ∃ b, Common P a b := by
  simp [CI]

lemma Common.symm' {a b : κ} (h : Common P a b) : Common P b a :=
  ⟨h.1.symm, fun j => (h.2 j).symm⟩

lemma CI_subset_U : CI P ⊆ P.U := by
  intro a ha
  obtain ⟨b, hab, hl⟩ := (mem_CI P).mp ha
  exact (mem_U P).mpr fun j => mem_rel_of_linked P j hab (hl j)

end PartitionBasics

section Labelled

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {f : (κ → ℤˣ) → ℤˣ} {c m : ℕ}

/-- The conclusions of Lemma 7 used in Lemma 8. -/
structure Labelled (P : Partition f c m) {L : Type*} (lab : κ → L) : Prop where
  hlab1 : ∀ j α β, α ≠ β → Linked (supp (deriv (P.idx j) (toReal f))) α β → lab α = lab β
  hlab2 : ∀ j, ∀ α ∈ rel (deriv (P.idx j) (toReal f)), ∀ β ∈ rel (deriv (P.idx j) (toReal f)),
    lab α = lab β → Linked (supp (deriv (P.idx j) (toReal f))) α β
  hconst : ∀ y S, fourier (P.bind y) S ≠ 0 → ∃ σ : ℝ, (∀ x, P.bind y x ≠ 0 → chi S x = σ) ∧
    (∀ x, deriv y (toReal f) x ≠ 0 → chi S x = σ)

variable {P : Partition f c m} {L : Type*} {lab : κ → L}

lemma Labelled.common_of_U (HL : Labelled P lab) {u u' : κ} (hu : u ∈ P.U) (hu' : u' ∈ P.U)
    (hne : u ≠ u') {j : Fin m} (hl : Linked (P.A j) u u') : Common P u u' := by
  refine ⟨hne, fun l => ?_⟩
  have hlab := HL.hlab1 j u u' hne ((linked_A_iff P j).mp hl)
  exact (linked_A_iff P l).mpr (HL.hlab2 l u ((mem_U P).mp hu l) u' ((mem_U P).mp hu' l) hlab)

/-- **The key step.** An index of a term of degree `d` avoiding the common indices is relevant
for every derivative of the partition as soon as it is relevant for one. -/
theorem Labelled.mem_U_of_term (HL : Labelled P lab) {d : ℕ} (hdeg : DegLE (toReal f) d)
    {T : Finset κ} (hT : T.card = d) (hTf : fourier (toReal f) T ≠ 0)
    (hTC : Disjoint T (CI P)) {y : κ} (hyT : y ∈ T) {j₁ : Fin m}
    (hy : y ∈ rel (deriv (P.idx j₁) (toReal f))) : y ∈ P.U := by
  classical
  by_contra hyU
  set Zs := univ.filter fun z => Iset P y ⊆ Iset P z ∧ z ∉ P.U with hZs
  have hyZ : y ∈ Zs := by simp [hZs, hyU]
  obtain ⟨z, hzZ, hzmax⟩ := Zs.exists_max_image (fun z => (Iset P z).card) ⟨y, hyZ⟩
  simp only [hZs, Finset.mem_filter, Finset.mem_univ, true_and] at hzZ
  obtain ⟨hyz, hzU⟩ := hzZ
  have hj₁ : z ∈ rel (deriv (P.idx j₁) (toReal f)) :=
    (mem_Iset P).mp (hyz ((mem_Iset P).mpr hy))
  obtain ⟨l, hl⟩ : ∃ l, z ∉ rel (deriv (P.idx l) (toReal f)) := by
    by_contra h
    push Not at h
    exact hzU ((mem_U P).mpr h)
  obtain ⟨x₁, hx₁⟩ := A_nonempty P j₁
  obtain ⟨x₂, hx₂⟩ := A_nonempty P l
  have hb₁ : P.bind z x₁ = 1 := bind_eq_one P hj₁ hx₁
  have hb₂ : P.bind z x₂ = 0 := bind_eq_zero P hx₂ hl
  obtain ⟨S, hSne, hS⟩ : ∃ S : Finset κ, S ≠ ∅ ∧ fourier (P.bind z) S ≠ 0 := by
    by_contra h
    push Not at h
    have hc : ∀ x, P.bind z x = fourier (P.bind z) ∅ := by
      intro x
      rw [fourier_expansion (P.bind z) x, Finset.sum_eq_single ∅]
      · rw [chi_empty, mul_one]
      · intro S _ hS
        rw [h S (Finset.nonempty_iff_ne_empty.mpr hS), zero_mul]
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    have := (hc x₁).trans (hc x₂).symm
    rw [hb₁, hb₂] at this
    norm_num at this
  obtain ⟨σ, hσB, -⟩ := HL.hconst z S hS
  have heven : ∀ j ∈ Iset P z, ∀ t, Even (S ∩ blockOf (P.A j) t).card := by
    intro j hj t
    obtain ⟨x, hx⟩ := A_nonempty P j
    have hzj := (mem_Iset P).mp hj
    refine even_inter_of_chi_const (A' := P.A j) (σ := σ) hx (flipSet_blockOf_mem P j t hx)
      fun w hw => ?_
    exact hσB w (by rw [bind_eq_one P hzj hw]; exact one_ne_zero)
  have hpartner : ∀ u ∈ S, ∀ j ∈ Iset P z, ∃ u' ∈ S, u' ≠ u ∧ Linked (P.A j) u u' := by
    intro u hu j hj
    have he := heven j hj u
    have hmem : u ∈ S ∩ blockOf (P.A j) u := Finset.mem_inter.mpr ⟨hu, mem_blockOf_self _ u⟩
    have h2 : 1 < (S ∩ blockOf (P.A j) u).card := by
      rcases Nat.lt_or_ge 1 (S ∩ blockOf (P.A j) u).card with h | h
      · exact h
      · have h1 : (S ∩ blockOf (P.A j) u).card = 1 :=
          le_antisymm h (Finset.card_pos.mpr ⟨u, hmem⟩)
        rw [h1] at he
        exact absurd he (by decide)
    obtain ⟨u', hu', hne⟩ := Finset.exists_mem_ne h2 u
    obtain ⟨hu'S, hu'B⟩ := Finset.mem_inter.mp hu'
    exact ⟨u', hu'S, hne, mem_blockOf.mp hu'B⟩
  have hsub : ∀ u ∈ S, Iset P z ⊆ Iset P u := by
    intro u hu j hj
    obtain ⟨u', -, hne, hl⟩ := hpartner u hu j hj
    exact (mem_Iset P).mpr (mem_rel_of_linked P j hne.symm hl)
  have hSU : ∀ u ∈ S, u ∈ P.U := by
    intro u hu
    by_contra huU
    have hle := hzmax u (by simp [hZs, huU, hyz.trans (hsub u hu)])
    have heq : Iset P z = Iset P u := Finset.eq_of_subset_of_card_le (hsub u hu) hle
    apply hS
    rw [bind_eq_of_Iset_eq P heq]
    exact fourier_eq_zero_of_flip_inv (bind_flip_self P u) hu
  have hSC : ∀ u ∈ S, u ∈ CI P := by
    intro u hu
    obtain ⟨u', hu'S, hne, hl⟩ := hpartner u hu j₁ ((mem_Iset P).mpr hj₁)
    exact (mem_CI P).mpr ⟨u', HL.common_of_U (hSU u hu) (hSU u' hu'S) hne.symm hl⟩
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro u hu huT
    exact Finset.disjoint_left.mp hTC huT (hSC u hu)
  have hDy : ∀ x, deriv y (toReal f) x * chi S x = σ * deriv y (toReal f) x := by
    intro x
    by_cases hx : deriv y (toReal f) x = 0
    · rw [hx, zero_mul, mul_zero]
    · obtain ⟨j, hj, hxj⟩ := P.exists_of_deriv_ne_zero HL.hconst hx ⟨j₁, hy⟩
      have hzj : z ∈ rel (deriv (P.idx j) (toReal f)) :=
        (mem_Iset P).mp (hyz ((mem_Iset P).mpr hj))
      rw [hσB x (by rw [bind_eq_one P hzj hxj]; exact one_ne_zero), mul_comm]
  have hσ2 : σ ^ 2 = 1 := by
    have := hσB x₁ (by rw [hb₁]; exact one_ne_zero)
    rw [← this, sq, chi_mul_self]
  have hd1 : 1 ≤ d := hT ▸ Finset.card_pos.mpr ⟨y, hyT⟩
  have hdisj : Disjoint (T.erase y) S :=
    Finset.disjoint_of_subset_left (Finset.erase_subset y T) hST.symm
  have hcard : d ≤ (symmDiff (T.erase y) S).card := by
    rw [Disjoint.symmDiff_eq_sup hdisj, Finset.sup_eq_union, Finset.card_union_of_disjoint hdisj,
      Finset.card_erase_of_mem hyT, hT]
    have : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
    omega
  have hzero := (hdeg.deriv y) _ (by omega : d - 1 < (symmDiff (T.erase y) S).card)
  rw [fourier_eq_mul_symmDiff hDy hσ2, symmDiff_symmDiff_cancel_right,
    fourier_deriv_erase y _ hyT] at hzero
  have hσ0 : σ ≠ 0 := by
    intro h
    rw [h] at hσ2
    norm_num at hσ2
  exact hTf ((mul_eq_zero.mp hzero).resolve_left hσ0)

lemma Labelled.term_linked_eq (HL : Labelled P lab) {d : ℕ} (hdeg : DegLE (toReal f) d)
    {T : Finset κ} (hT : T.card = d) (hTf : fourier (toReal f) T ≠ 0)
    (hTC : Disjoint T (CI P)) (j : Fin m) {t t' : κ} (ht : t ∈ T) (ht' : t' ∈ T)
    (hl : Linked (P.A j) t t') : t = t' := by
  by_contra hne
  have hu := HL.mem_U_of_term hdeg hT hTf hTC ht (mem_rel_of_linked P j hne hl)
  have hu' := HL.mem_U_of_term hdeg hT hTf hTC ht' (mem_rel_of_linked P j (Ne.symm hne) hl.symm)
  exact Finset.disjoint_left.mp hTC ht ((mem_CI P).mpr ⟨t', HL.common_of_U hu hu' hne hl⟩)

lemma Labelled.blockOf_disjoint_CI (HL : Labelled P lab) {d : ℕ} (hdeg : DegLE (toReal f) d)
    {T : Finset κ} (hT : T.card = d) (hTf : fourier (toReal f) T ≠ 0)
    (hTC : Disjoint T (CI P)) (j : Fin m) {t : κ} (ht : t ∈ T) :
    Disjoint (blockOf (P.A j) t) (CI P) := by
  rw [Finset.disjoint_left]
  intro q hq hqC
  have hl := mem_blockOf.mp hq
  by_cases htq : t = q
  · subst htq
    exact Finset.disjoint_left.mp hTC ht hqC
  · have hu := HL.mem_U_of_term hdeg hT hTf hTC ht (mem_rel_of_linked P j htq hl)
    exact Finset.disjoint_left.mp hTC ht
      ((mem_CI P).mpr ⟨q, HL.common_of_U hu (CI_subset_U P hqC) htq hl⟩)

/-- The indices of such a term in nontrivial blocks are at most the number of equations. -/
lemma Labelled.card_inter_eqIdx_le (HL : Labelled P lab) {d : ℕ} (hdeg : DegLE (toReal f) d)
    {T : Finset κ} (hT : T.card = d) (hTf : fourier (toReal f) T ≠ 0)
    (hTC : Disjoint T (CI P)) (j : Fin m) :
    (T.filter (· ∈ eqIdx (P.A j))).card ≤ eqCount (P.A j) := by
  classical
  set T' := T.filter (· ∈ eqIdx (P.A j)) with hT'
  have hinj : Set.InjOn (blockOf (P.A j)) T' := by
    intro t ht t' ht' h
    have h' : t' ∈ blockOf (P.A j) t := by
      rw [h]
      exact mem_blockOf_self _ _
    exact HL.term_linked_eq hdeg hT hTf hTC j (Finset.mem_filter.mp ht).1
      (Finset.mem_filter.mp ht').1 (mem_blockOf.mp h')
  have hsub : T'.image (blockOf (P.A j)) ⊆ (blocks (P.A j)).filter (fun B => 2 ≤ B.card) := by
    intro B hB
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hB
    have hte := (Finset.mem_filter.mp ht).2
    obtain ⟨b, hbt, hl⟩ := mem_eqIdx.mp hte
    refine Finset.mem_filter.mpr ⟨mem_blocks.mpr ⟨t, ?_⟩, ?_⟩
    · ext q
      simp [mem_blockOf]
    · have hsub2 : ({t, b} : Finset κ) ⊆ blockOf (P.A j) t := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact mem_blockOf_self _ _
        · rw [Finset.mem_singleton.mp hq]
          exact mem_blockOf.mpr hl
      have h2 := Finset.card_le_card hsub2
      rw [Finset.card_pair hbt.symm] at h2
      exact h2
  have hle : ((blocks (P.A j)).filter (fun B => 2 ≤ B.card)).card ≤ eqCount (P.A j) := by
    rw [eqCount_eq_sum, Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_le_sum fun B _ => ?_
    split_ifs with h <;> omega
  calc T'.card = (T'.image (blockOf (P.A j))).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := hle

lemma Labelled.exists_free_index (HL : Labelled P lab) {d : ℕ} (hdeg : DegLE (toReal f) d)
    {T : Finset κ} (hT : T.card = d) (hTf : fourier (toReal f) T ≠ 0)
    (hTC : Disjoint T (CI P)) (j : Fin m) (hc : eqCount (P.A j) + 3 ≤ d) (i p : κ) :
    ∃ t ∈ T, t ∉ eqIdx (P.A j) ∧ t ≠ i ∧ t ≠ p := by
  classical
  have h1 := HL.card_inter_eqIdx_le hdeg hT hTf hTC j
  have h2 := Finset.card_filter_add_card_filter_not (s := T)
    (fun t => t ∈ eqIdx (P.A j))
  set T'' := T.filter (fun t => t ∉ eqIdx (P.A j)) with hT''
  have h3 : 3 ≤ T''.card := by omega
  have h4 : 1 ≤ ((T''.erase i).erase p).card := by
    have := Finset.pred_card_le_card_erase (s := T''.erase i) (a := p)
    have := Finset.pred_card_le_card_erase (s := T'') (a := i)
    omega
  obtain ⟨t, ht⟩ := Finset.card_pos.mp h4
  simp only [Finset.mem_erase, hT'', Finset.mem_filter] at ht
  exact ⟨t, ht.2.2.1, ht.2.2.2, ht.2.1, ht.1⟩

/-- **Restriction to a flat.** Let `T` be a term of degree `d` avoiding the common indices, and
fix the coordinates in `Φ` (disjoint from the blocks of `T` in `A_j`) at a point `xz ∈ A_j`.
If `f = α w_W + β w_{W'}` on the resulting part of `A_j`, where `W, W'` miss the block of some
index of `T`, we get a contradiction: summing `f w_T` there sees only `f̂(T)`. -/
theorem Labelled.gh (HL : Labelled P lab) {d : ℕ} (hdeg : DegLE (toReal f) d)
    {T : Finset κ} (hT : T.card = d) (hTf : fourier (toReal f) T ≠ 0)
    (hTC : Disjoint T (CI P)) (j : Fin m) (Φ : Finset κ)
    (hTΦ : ∀ t ∈ T, Disjoint (blockOf (P.A j) t) Φ) {xz : κ → ℤˣ} (hxz : xz ∈ P.A j)
    {W W' : Finset κ} {α β : ℝ}
    (hF : ∀ x ∈ P.A j, (∀ q ∈ Φ, x q = xz q) → toReal f x = α * chi W x + β * chi W' x)
    (hW : ∃ t ∈ T, Disjoint W (blockOf (P.A j) t))
    (hW' : ∃ t ∈ T, Disjoint W' (blockOf (P.A j) t)) : False := by
  classical
  set A' := (P.A j).filter fun x => ∀ q ∈ Φ, x q = xz q with hA'
  have hxzA' : xz ∈ A' := Finset.mem_filter.mpr ⟨hxz, fun _ _ => rfl⟩
  have hclosed : ∀ t ∈ T, ∀ x ∈ A', flipSet (blockOf (P.A j) t) x ∈ A' := by
    intro t ht x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨flipSet_blockOf_mem P j t hx.1, fun q hq => ?_⟩
    have hqB : q ∉ blockOf (P.A j) t := fun h => Finset.disjoint_left.mp (hTΦ t ht) h hq
    simp only [flipSet, hqB, ite_false]
    exact hx.2 q hq
  have hTB : ∀ t ∈ T, T ∩ blockOf (P.A j) t = {t} := by
    intro t ht
    ext q
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, hqB⟩
      exact (HL.term_linked_eq hdeg hT hTf hTC j ht hq (mem_blockOf.mp hqB)).symm
    · rintro rfl
      exact ⟨ht, mem_blockOf_self _ _⟩
  have hzeroV : ∀ V : Finset κ, (∃ t ∈ T, Disjoint V (blockOf (P.A j) t)) →
      ∑ x ∈ A', chi V x * chi T x = 0 := by
    rintro V ⟨t, ht, hV⟩
    exact sum_chi_mul_chi_eq_zero_of_block (hclosed t ht) (hTB t ht) hV
  have hother : ∀ S, S ≠ T → fourier (toReal f) S ≠ 0 →
      ∃ B : Finset κ, (∀ x ∈ A', flipSet B x ∈ A') ∧ Odd (symmDiff S T ∩ B).card := by
    intro S hST hS
    suffices h : ∃ t ∈ T, Disjoint S (blockOf (P.A j) t) by
      obtain ⟨t, ht, hdis⟩ := h
      refine ⟨blockOf (P.A j) t, hclosed t ht, ?_⟩
      rw [symmDiff_inter_eq_singleton (hTB t ht) hdis, Finset.card_singleton]
      exact odd_one
    by_contra hcon
    push Not at hcon
    have hSd : S.card ≤ d := by
      by_contra h
      exact hS (hdeg S (not_le.mp h))
    have hpd : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' →
        Disjoint (S ∩ blockOf (P.A j) t) (S ∩ blockOf (P.A j) t') := by
      intro t ht t' ht' hne
      rw [Finset.disjoint_left]
      intro q hq hq'
      exact hne (HL.term_linked_eq hdeg hT hTf hTC j ht ht'
        ((mem_blockOf.mp (Finset.mem_inter.mp hq).2).trans
          (mem_blockOf.mp (Finset.mem_inter.mp hq').2).symm))
    set Bs := T.biUnion fun t => blockOf (P.A j) t with hBs
    have hcardS : d ≤ (S ∩ Bs).card := by
      rw [Finset.inter_biUnion, Finset.card_biUnion hpd]
      calc d = ∑ _t ∈ T, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hT]
        _ ≤ ∑ t ∈ T, (S ∩ blockOf (P.A j) t).card := Finset.sum_le_sum fun t ht =>
          Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp (hcon t ht))
    have hle := Finset.card_le_card (Finset.inter_subset_left : S ∩ Bs ⊆ S)
    have hScard : S.card = d := by omega
    have hSB : S ⊆ Bs := by
      have h2 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left : S ∩ Bs ⊆ S)
        (by omega)
      rw [← h2]
      exact Finset.inter_subset_right
    obtain ⟨s, hsS, hsT⟩ : ∃ s ∈ S, s ∉ T := by
      by_contra h
      push Not at h
      exact hST (Finset.eq_of_subset_of_card_le h (by rw [hT, hScard]))
    obtain ⟨t, ht, hst⟩ := Finset.mem_biUnion.mp (hSB hsS)
    have hts : t ≠ s := fun h => hsT (h ▸ ht)
    have hl : Linked (P.A j) t s := mem_blockOf.mp hst
    have hSC : Disjoint S (CI P) := by
      rw [Finset.disjoint_left]
      intro q hq hqC
      obtain ⟨t', ht', hqt'⟩ := Finset.mem_biUnion.mp (hSB hq)
      exact Finset.disjoint_left.mp (HL.blockOf_disjoint_CI hdeg hT hTf hTC j ht') hqt' hqC
    have hu := HL.mem_U_of_term hdeg hT hTf hTC ht (mem_rel_of_linked P j hts hl)
    have hu' := HL.mem_U_of_term hdeg hScard hS hSC hsS
      (mem_rel_of_linked P j (Ne.symm hts) hl.symm)
    exact Finset.disjoint_left.mp hTC ht ((mem_CI P).mpr ⟨s, HL.common_of_U hu hu' hts hl⟩)
  have h1 := sum_mul_chi_eq_of_odd (A' := A') hother
  have h2' : ∀ x ∈ A', toReal f x * chi T x =
      α * (chi W x * chi T x) + β * (chi W' x * chi T x) := by
    intro x hx
    rw [hF x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2]
    ring
  have h2 : ∑ x ∈ A', toReal f x * chi T x = 0 := by
    rw [Finset.sum_congr rfl h2', Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hzeroV W hW, hzeroV W' hW']
    ring
  rw [h2] at h1
  have hcard : (A'.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨xz, hxzA'⟩).ne'
  exact hTf ((mul_eq_zero.mp h1.symm).resolve_right hcard)

end Labelled

lemma disjoint_blockOf_of_notMem {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Finset (κ → ℤˣ)} {t : κ} (ht : t ∉ eqIdx A) {V : Finset κ} (htV : t ∉ V) :
    Disjoint V (blockOf A t) := by
  rw [Finset.disjoint_left]
  intro q hqV hqB
  have hq : q = t := by
    by_contra hne
    exact ht (mem_eqIdx.mpr ⟨q, hne, mem_blockOf.mp hqB⟩)
  exact htV (hq ▸ hqV)

section HitSection

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {f : (κ → ℤˣ) → ℤˣ} {c m : ℕ}
  (P : Partition f c m)

/-- `X_j`: the indices whose block in `A_j` carries a relevant variable of `P_j`. -/
noncomputable def X (j : Fin m) : Finset κ :=
  univ.filter fun u => rep (P.A j) u ∈ rel (P.par j)

/-- `W_j`: the index `i_j` together with the indices which are not chosen in `A_j`. -/
noncomputable def Wset (j : Fin m) : Finset κ :=
  insert (P.idx j) (univ.filter fun b => rep (P.A j) b ≠ b)

lemma mem_X {j : Fin m} {u : κ} : u ∈ X P j ↔ rep (P.A j) u ∈ rel (P.par j) := by
  simp [X]

lemma rel_par_subset_reps (j : Fin m) : rel (P.par j) ⊆ reps (P.A j) :=
  rel_subset_of_dependsOn (dependsOn_param _ _)

lemma rep_of_mem_rel_par {j : Fin m} {r : κ} (hr : r ∈ rel (P.par j)) : rep (P.A j) r = r :=
  mem_reps.mp (rel_par_subset_reps P j hr)

lemma rel_par_subset_X (j : Fin m) : rel (P.par j) ⊆ X P j := fun r hr =>
  (mem_X P).mpr (by rw [rep_of_mem_rel_par P hr]; exact hr)

lemma mem_X_of_linked {j : Fin m} {u t : κ} (hu : u ∈ X P j) (hl : Linked (P.A j) u t) :
    t ∈ X P j := by
  rw [mem_X] at hu ⊢
  rwa [← rep_eq_rep_iff.mpr hl]

lemma par_eq_of_agree {j : Fin m} {x y : κ → ℤˣ} (h : ∀ r ∈ rel (P.par j), x r = y r) :
    P.par j x = P.par j y :=
  dependsOn_rel _ x y h

lemma deriv_eq_chi_mul_par {j : Fin m} {x : κ → ℤˣ} (hx : x ∈ P.A j) :
    deriv (P.idx j) (toReal f) x =
      chi (univ.filter fun b => rep (P.A j) b ≠ b) x * P.par j x := by
  have hDx := eq_uFlat_mul_param (P.flat j) (fun y hy => deriv_eq_zero_of_notMem P j hy) x
  rw [uFlat_of_mem hx] at hDx
  exact hDx

lemma par_ne_zero_of_deriv {j : Fin m} {x : κ → ℤˣ} (hx : deriv (P.idx j) (toReal f) x ≠ 0) :
    P.par j x ≠ 0 := by
  intro h
  rw [deriv_eq_chi_mul_par P (mem_A_of_ne P j hx), h, mul_zero] at hx
  exact hx rfl

/-- On `A_j`, where `P_j ≠ 0`, the function is `P_j w_{W_j}`. -/
lemma toReal_eq_par_mul_chi {j : Fin m} {x : κ → ℤˣ} (hx : x ∈ P.A j) (hP : P.par j x ≠ 0) :
    toReal f x = P.par j x * chi (Wset P j) x := by
  have hDx := deriv_eq_chi_mul_par P hx
  have hne : deriv (P.idx j) (toReal f) x ≠ 0 := by
    rw [hDx]
    exact mul_ne_zero (chi_ne_zero _ _) hP
  have hiN : P.idx j ∉ univ.filter (fun b => rep (P.A j) b ≠ b) := by
    simp [rep_eq_self_of_notMem_eqIdx (P.idx_notMem_eqIdx j)]
  have hW : chi (Wset P j) x =
      sgn (x (P.idx j)) * chi (univ.filter fun b => rep (P.A j) b ≠ b) x := by
    unfold Wset chi
    rw [Finset.prod_insert hiN]
  rw [toReal_eq_mul_deriv f (P.idx j) x hne, hDx, hW]
  ring

variable {P} {L : Type*} {lab : κ → L}

/-- **The hitting set.** If `Y ⊆ X_j` is a union of blocks of `A_j` and `f` has the form
`α w_{W_j} + β w_{W_j ∪ {p}}` on the part of `A_j` where the coordinates in `Y` are fixed, then
`CI ∪ (U ∩ Y)` meets every term of degree `d` of `f`. -/
theorem Labelled.meets (HL : Labelled P lab) {d : ℕ} (hdeg : DegLE (toReal f) d)
    (hc : c + 3 ≤ d) (j : Fin m) {Y : Finset κ} (hYX : Y ⊆ X P j)
    (hYsat : ∀ u ∈ Y, ∀ t, Linked (P.A j) u t → t ∈ Y) (p : κ)
    {xz : κ → ℤˣ} (hxz : xz ∈ P.A j) {α β : ℝ}
    (hF : ∀ x ∈ P.A j, (∀ q ∈ Y, x q = xz q) →
      toReal f x = α * chi (Wset P j) x + β * chi (insert p (Wset P j)) x) :
    MeetsDegTerms f d (CI P ∪ (P.U ∩ Y)) := by
  intro T hT hTf
  by_contra hempty
  have hdisj : Disjoint T (CI P ∪ (P.U ∩ Y)) := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    exact Finset.not_nonempty_iff_eq_empty.mp hempty
  have hTC : Disjoint T (CI P) := hdisj.mono_right Finset.subset_union_left
  have hTY : ∀ t ∈ T, t ∉ Y := by
    intro t ht htY
    by_cases htU : t ∈ P.U
    · exact Finset.disjoint_left.mp hdisj ht
        (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨htU, htY⟩))
    · have hR : ∀ l, t ∉ rel (deriv (P.idx l) (toReal f)) := fun l hl =>
        htU (HL.mem_U_of_term hdeg hT hTf hTC ht hl)
      have hte : t ∉ eqIdx (P.A j) := fun h => hR j (eqIdx_A_subset P j h)
      have hrep := rep_eq_self_of_notMem_eqIdx hte
      have htX := (mem_X P).mp (hYX htY)
      rw [hrep] at htX
      exact hR j (mem_rel_of_mem_rel_param hte htX)
  have hTΦ : ∀ t ∈ T, Disjoint (blockOf (P.A j) t) Y := by
    intro t ht
    rw [Finset.disjoint_left]
    intro q hq hqY
    exact hTY t ht (hYsat q hqY t (mem_blockOf.mp hq).symm)
  have hcount : eqCount (P.A j) + 3 ≤ d := by
    rw [P.eqCount_eq j]
    exact hc
  obtain ⟨t, ht, hte, hti, htp⟩ := HL.exists_free_index hdeg hT hTf hTC j hcount (P.idx j) p
  have hrep := rep_eq_self_of_notMem_eqIdx hte
  have htW : t ∉ Wset P j := by
    simp [Wset, hti, hrep]
  have htW' : t ∉ insert p (Wset P j) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨htp, fun h => htW (by simpa [Wset] using h)⟩
  exact HL.gh hdeg hT hTf hTC j Y hTΦ hxz hF ⟨t, ht, disjoint_blockOf_of_notMem hte htW⟩
    ⟨t, ht, disjoint_blockOf_of_notMem hte htW'⟩

/-- Distinct indices of `(U ∩ X_j) \ CI` have distinct representatives, which are counted
by `G_j`. -/
lemma Labelled.card_UX_le (HL : Labelled P lab) (j : Fin m) :
    ((P.U ∩ X P j) \ CI P).card ≤ P.G j := by
  have hinj : Set.InjOn (rep (P.A j)) ((P.U ∩ X P j) \ CI P : Finset κ) := by
    intro u hu u' hu' h
    by_contra hne
    simp only [Finset.coe_sdiff, Finset.coe_inter, Set.mem_sdiff, Set.mem_inter_iff,
      Finset.mem_coe] at hu hu'
    have hl : Linked (P.A j) u u' := rep_eq_rep_iff.mp h
    exact hu.2 ((mem_CI P).mpr ⟨u', HL.common_of_U hu.1.1 hu'.1.1 hne hl⟩)
  have hsub : ((P.U ∩ X P j) \ CI P).image (rep (P.A j)) ⊆
      rel (P.par j) \ ((rel (deriv (P.idx j) (toReal f)) \ P.Z) \ P.U) := by
    intro r hr
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hr
    simp only [Finset.mem_sdiff, Finset.mem_inter] at hu
    refine Finset.mem_sdiff.mpr ⟨(mem_X P).mp hu.1.2, ?_⟩
    rw [Finset.mem_sdiff, Finset.mem_sdiff]
    rintro ⟨⟨-, hZ⟩, hU⟩
    by_cases h : rep (P.A j) u = u
    · rw [h] at hU
      exact hU hu.1.1
    · exact hZ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
        mem_eqIdx.mpr ⟨u, Ne.symm h, (linked_rep _ u).symm⟩⟩)
  calc ((P.U ∩ X P j) \ CI P).card = (((P.U ∩ X P j) \ CI P).image (rep (P.A j))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := Finset.card_le_card hsub

lemma card_CI_union_le (Y : Finset κ) :
    (CI P ∪ (P.U ∩ Y)).card ≤ (CI P).card + ((P.U ∩ Y) \ CI P).card := by
  rw [← Finset.union_sdiff_self_eq_union]
  exact Finset.card_union_le _ _

end HitSection

section GvalTransport

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A set meeting every term of degree `d` of a maximizer has at least `g` elements. -/
theorem gval_le_card {f : (κ → ℤˣ) → ℤˣ} {d : ℕ} (hf : DegLE (toReal f) d)
    (hN : (relSet f).card = R d) {H : Finset κ} (hH : MeetsDegTerms f d H) :
    gval d ≤ H.card := by
  classical
  set K := relSet f with hK
  let e : Fin (R d) ≃ {i // i ∈ K} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hN])).symm
  let ρ : Fin (R d) ↪ κ := e.toEmbedding.trans (Function.Embedding.subtype _)
  let ext : (Fin (R d) → ℤˣ) → (κ → ℤˣ) :=
    fun y i => if h : i ∈ K then y (e.symm ⟨i, h⟩) else 1
  let g : (Fin (R d) → ℤˣ) → ℤˣ := fun y => f (ext y)
  have hfac : ∀ z : κ → ℤˣ, f z = g (sEmb ρ 1 z) := by
    intro z
    refine apply_eq_of_disjoint_relSet (D := Kᶜ) disjoint_compl_left fun i hi => ?_
    have hiK : i ∈ K := by simpa using hi
    simp [ext, sEmb, ρ, hiK]
  have hfour : ∀ T : Finset (Fin (R d)),
      fourier (toReal g) T = fourier (toReal f) (T.map ρ) := by
    intro T
    have h := sum_comp_sEmb ρ 1 (fun y => toReal g y * chi T y)
    have h2 : ∀ z : κ → ℤˣ, toReal g (sEmb ρ 1 z) * chi T (sEmb ρ 1 z) =
        toReal f z * chi (T.map ρ) z := by
      intro z
      rw [chi_sEmb]
      have h1 : chi T (1 : Fin (R d) → ℤˣ) = 1 := by simp [chi, sgn]
      rw [h1, one_mul]
      simp only [toReal, ← hfac z]
    simp only [h2] at h
    rw [sum_mul_chi_eq, sum_mul_chi_eq, Fintype.card_fin] at h
    have hp1 : (0 : ℝ) < 2 ^ Fintype.card κ := two_pow_card_pos
    have hp2 : (0 : ℝ) < 2 ^ R d := by positivity
    have h3 : (2 : ℝ) ^ Fintype.card κ * 2 ^ R d *
        (fourier (toReal f) (T.map ρ) - fourier (toReal g) T) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp h3 with h' | h'
    · exact absurd h' (by positivity)
    · linarith
  have hdeg : DegLE (toReal g) d := by
    intro T hT
    rw [hfour]
    exact hf _ (by rwa [Finset.card_map])
  have hrel : relSet g = univ := by
    refine Finset.eq_univ_of_forall fun m => ?_
    rw [← occurs_toReal_iff]
    have hm : ρ m ∈ relSet f := (e m).2
    obtain ⟨S, hmS, hS⟩ := (occurs_toReal_iff f (ρ m)).mpr hm
    have hSK : ∀ y ∈ S, ∃ m', ρ m' = y := fun y hy =>
      ⟨e.symm ⟨y, (occurs_toReal_iff f y).mp ⟨S, hy, hS⟩⟩, by simp [ρ]⟩
    have hTS : (univ.filter fun m' => ρ m' ∈ S).map ρ = S := by
      ext y
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨m', hm', rfl⟩
        exact hm'
      · intro hy
        obtain ⟨m', rfl⟩ := hSK y hy
        exact ⟨m', hy, rfl⟩
    refine ⟨univ.filter fun m' => ρ m' ∈ S, by simp [hmS], ?_⟩
    rw [hfour, hTS]
    exact hS
  have hmeet : MeetsDegTerms g d (univ.filter fun m => ρ m ∈ H) := by
    intro T hT hTg
    rw [hfour] at hTg
    obtain ⟨y, hy⟩ := hH (T.map ρ) (by rw [Finset.card_map, hT]) hTg
    obtain ⟨hyT, hyH⟩ := Finset.mem_inter.mp hy
    obtain ⟨m, hmT, rfl⟩ := Finset.mem_map.mp hyT
    exact ⟨m, Finset.mem_inter.mpr ⟨hmT, by simp [hyH]⟩⟩
  have hcard : (univ.filter fun m => ρ m ∈ H).card ≤ H.card := by
    rw [← Finset.card_map ρ]
    refine Finset.card_le_card fun y hy => ?_
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hy
    simpa using hm
  refine le_trans ?_ hcard
  exact Nat.sInf_le ⟨g, hdeg, hrel, _, rfl, hmeet⟩

/-- **Averaging (12).** If every restriction of the coordinates in `J₀` satisfies
`S(f_α) + t ≤ R_d`, then `t ≤ |J₀|`, and for `|J₀| ≤ t` all of them are equalities. -/
theorem av_bound {f : (κ → ℤˣ) → ℤˣ} {d : ℕ} (hf : DegLE (toReal f) d)
    (hN : (relSet f).card = R d) (J0 : Finset κ) (t : ℕ)
    (h : ∀ α, spot d (toReal (fun x => f (glue J0 α x))) + t ≤ R d) :
    t ≤ J0.card ∧ (J0.card ≤ t → ∀ α, spot d (toReal (fun x => f (glue J0 α x))) + t = R d) := by
  classical
  set n := Fintype.card κ with hn
  have hspot : ∀ α, (spot d (toReal (fun x => f (glue J0 α x))) : ℝ) =
      2 ^ d * ∑ y, weight (fun x => toReal f (glue J0 α x)) y := fun α =>
    spot_eq_mul_potential (degLE_comp_glue hf J0 α)
  set K := relSet f \ J0 with hKdef
  have hK : (R d : ℝ) - J0.card ≤ K.card := by
    have h1 := Finset.card_le_card_sdiff_add_card (s := relSet f) (t := J0)
    rw [hN] at h1
    have h2 : (R d : ℝ) ≤ K.card + J0.card := by exact_mod_cast h1
    linarith
  have hw : ∀ y ∈ relSet f, (1 / 2 : ℝ) ^ d ≤ weight (toReal f) y := by
    intro y hy
    rw [weight_of_occurs ((occurs_toReal_iff f y).mpr hy)]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (localDeg_le_of_degLE hf y)
  have hpos : (0 : ℝ) < 2 ^ n := two_pow_card_pos
  have hlow : (K.card : ℝ) * 2 ^ n * (1 / 2) ^ d ≤
      ∑ α : κ → ℤˣ, ∑ y, weight (fun x => toReal f (glue J0 α x)) y := by
    calc (K.card : ℝ) * 2 ^ n * (1 / 2) ^ d = ∑ _y ∈ K, (1 / 2 : ℝ) ^ d * 2 ^ n := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ y ∈ K, weight (toReal f) y * 2 ^ n := Finset.sum_le_sum fun y hy =>
          mul_le_mul_of_nonneg_right (hw y (Finset.mem_sdiff.mp hy).1) hpos.le
      _ ≤ ∑ y ∈ K, ∑ α : κ → ℤˣ, weight (fun x => toReal f (glue J0 α x)) y :=
          Finset.sum_le_sum fun y hy =>
            weight_le_avg_restrict (toReal f) J0 (Finset.mem_sdiff.mp hy).2
      _ = ∑ α : κ → ℤˣ, ∑ y ∈ K, weight (fun x => toReal f (glue J0 α x)) y := Finset.sum_comm
      _ ≤ ∑ α : κ → ℤˣ, ∑ y, weight (fun x => toReal f (glue J0 α x)) y :=
          Finset.sum_le_sum fun α _ => Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ K) fun y _ _ => weight_nonneg _ y
  have hlow' : (K.card : ℝ) * 2 ^ n ≤
      ∑ α : κ → ℤˣ, (spot d (toReal (fun x => f (glue J0 α x))) : ℝ) := by
    have h2d : (0 : ℝ) < 2 ^ d := by positivity
    have e1 : ∑ α : κ → ℤˣ, (spot d (toReal (fun x => f (glue J0 α x))) : ℝ) =
        2 ^ d * ∑ α : κ → ℤˣ, ∑ y, weight (fun x => toReal f (glue J0 α x)) y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => hspot α
    rw [e1]
    have e2 : (K.card : ℝ) * 2 ^ n = 2 ^ d * ((K.card : ℝ) * 2 ^ n * (1 / 2) ^ d) := by
      have : (2 : ℝ) ^ d * (1 / 2) ^ d = 1 := by
        rw [← mul_pow]
        norm_num
      linear_combination (-(K.card : ℝ) * 2 ^ n) * this
    rw [e2]
    exact mul_le_mul_of_nonneg_left hlow h2d.le
  have hup : ∀ α, (spot d (toReal (fun x => f (glue J0 α x))) : ℝ) ≤ R d - t := by
    intro α
    have h1 : ((spot d (toReal (fun x => f (glue J0 α x))) + t : ℕ) : ℝ) ≤ R d := by
      exact_mod_cast h α
    push_cast at h1
    linarith
  have hconst : ∑ _α : κ → ℤˣ, ((R d : ℝ) - t) = 2 ^ n * ((R d : ℝ) - t) := by
    rw [Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul]
    push_cast
    ring
  have hsum : ∑ α : κ → ℤˣ, (spot d (toReal (fun x => f (glue J0 α x))) : ℝ) ≤
      2 ^ n * ((R d : ℝ) - t) :=
    (Finset.sum_le_sum fun α _ => hup α).trans hconst.le
  have hKt : (K.card : ℝ) ≤ R d - t := by
    have h1 := hlow'.trans hsum
    nlinarith
  refine ⟨by exact_mod_cast (by linarith : (t : ℝ) ≤ J0.card), fun hle α => ?_⟩
  by_contra hne
  have hlt : spot d (toReal (fun x => f (glue J0 α x))) + t + 1 ≤ R d := by
    have := h α
    omega
  have hlt' : (spot d (toReal (fun x => f (glue J0 α x))) : ℝ) < R d - t := by
    have h1 : ((spot d (toReal (fun x => f (glue J0 α x))) + t + 1 : ℕ) : ℝ) ≤ R d := by
      exact_mod_cast hlt
    push_cast at h1
    linarith
  have hstrict : ∑ α : κ → ℤˣ, (spot d (toReal (fun x => f (glue J0 α x))) : ℝ) <
      2 ^ n * ((R d : ℝ) - t) :=
    (Finset.sum_lt_sum (fun α _ => hup α) ⟨α, Finset.mem_univ _, hlt'⟩).trans_le hconst.le
  have hle' : (J0.card : ℝ) ≤ t := by exact_mod_cast hle
  have h3 : (R d : ℝ) - t ≤ K.card := by linarith
  have h4 := mul_le_mul_of_nonneg_right h3 hpos.le
  linarith [hlow'.trans_lt hstrict]

/-- `|{α : α_a α_b = σ₁, α_{a'} α_{b'} = σ₂}| = 2^n / 4` for two distinct pairs. -/
lemma card_filter_two_pairs {a b a' b' : κ} (hab : a ≠ b) (ha'b' : a' ≠ b')
    (hne : ({a, b} : Finset κ) ≠ {a', b'}) (σ₁ σ₂ : ℤˣ) :
    ((univ.filter fun α : κ → ℤˣ => α a * α b = σ₁ ∧ α a' * α b' = σ₂).card : ℝ) * 4 =
      2 ^ Fintype.card κ := by
  have hind : ∀ u σ : ℤˣ, (if u = σ then (1 : ℝ) else 0) = (1 + sgn σ * sgn u) / 2 := by
    intro u σ
    split_ifs with h
    · rw [h, sgn_mul_self]
      norm_num
    · rw [sgn_eq_neg_of_ne (Ne.symm h), mul_neg, sgn_mul_self]
      norm_num
  have hpt : ∀ α : κ → ℤˣ, (if α a * α b = σ₁ ∧ α a' * α b' = σ₂ then (1 : ℝ) else 0) =
      (1 + sgn σ₁ * chi {a, b} α + sgn σ₂ * chi {a', b'} α +
        sgn σ₁ * sgn σ₂ * chi (symmDiff {a, b} {a', b'}) α) / 4 := by
    intro α
    have e : (if α a * α b = σ₁ ∧ α a' * α b' = σ₂ then (1 : ℝ) else 0) =
        (if α a * α b = σ₁ then (1 : ℝ) else 0) * (if α a' * α b' = σ₂ then (1 : ℝ) else 0) := by
      split_ifs <;> simp_all
    rw [e, hind, hind, ← chi_mul, chi, chi, Finset.prod_pair hab, Finset.prod_pair ha'b']
    simp only [sgn_mul]
    ring
  rw [Finset.natCast_card_filter, Finset.sum_congr rfl fun α _ => hpt α, ← Finset.sum_div,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_chi, sum_chi, sum_chi]
  have h1 : ({a, b} : Finset κ) ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨a, by simp⟩
  have h2 : ({a', b'} : Finset κ) ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨a', by simp⟩
  have h3 : symmDiff ({a, b} : Finset κ) {a', b'} ≠ ∅ := fun h =>
    hne (symmDiff_eq_bot.mp h)
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
  simp [Finset.card_univ]

end GvalTransport

/-- The hypotheses of Lemma 8. -/
structure Hyp {k : ℕ} (cfg : Config k) {κ : Type} [Fintype κ] [DecidableEq κ]
    {f : (κ → ℤˣ) → ℤˣ} (P : Partition f cfg.cval (2 ^ cfg.cval)) {L : Type*} (lab : κ → L) :
    Prop where
  setting : Setting k
  hdeg : DegLE (toReal f) (k + 1)
  hcard : (relSet f).card = R (k + 1)
  hinfl : ∀ j, infl f (P.idx j) = infl cfg.f cfg.i
  hrel : ∀ j, (rel (deriv (P.idx j) (toReal f))).card = (rel (deriv cfg.i (toReal cfg.f))).card
  hL : Labelled P lab

section Main

variable {k : ℕ} {cfg : Config k} {κ : Type} [Fintype κ] [DecidableEq κ]
  {f : (κ → ℤˣ) → ℤˣ} {P : Partition f cfg.cval (2 ^ cfg.cval)} {L : Type*} {lab : κ → L}

lemma agree_of_eq {r t : κ} {x y : κ → ℤˣ} (he : x r * x t = y r * y t) (h : x r = y r) :
    x t = y t := by
  rw [h] at he
  exact mul_left_cancel he

lemma Hyp.two_le_k (H : Hyp cfg P lab) : 2 ≤ k := by
  have h1 := (Config.params cfg H.setting).1
  have h2 := cfg.cval_add_sval
  omega

lemma pair_subset_rel {a b : κ} (h : Common P a b) (j : Fin (2 ^ cfg.cval)) :
    ({a, b} : Finset κ) ⊆ rel (deriv (P.idx j) (toReal f)) := by
  intro t ht
  rcases Finset.mem_insert.mp ht with rfl | h'
  · exact mem_rel_of_linked P j h.1 (h.2 j)
  · rw [Finset.mem_singleton.mp h']
    exact mem_rel_of_linked P j h.1.symm (h.2 j).symm

/-- Restricting the coordinates of two distinct common pairs lowers the local degree of `i_j`. -/
lemma Hyp.restrict (H : Hyp cfg P lab) {a b a' b' : κ} (h1 : Common P a b)
    (h2 : Common P a' b') (hne : ({a, b} : Finset κ) ≠ {a', b'}) (j : Fin (2 ^ cfg.cval))
    {α xs : κ → ℤˣ} (hxs : xs ∈ supp (deriv (P.idx j) (toReal f)))
    (hagr : ∀ t ∈ ({a, b} ∪ {a', b'} : Finset κ), xs t = α t) :
    P.idx j ∈ relSet (fun x => f (glue ({a, b} ∪ {a', b'}) α x)) ∧
      localDeg (toReal (fun x => f (glue ({a, b} ∪ {a', b'}) α x))) (P.idx j) + 2 ≤ k + 1 := by
  set J0 : Finset κ := {a, b} ∪ {a', b'} with hJ0
  set D := deriv (P.idx j) (toReal f) with hD
  have hJ0R : J0 ⊆ rel D := Finset.union_subset (pair_subset_rel h1 j) (pair_subset_rel h2 j)
  have hiJ0 : P.idx j ∉ J0 := fun h => idx_notMem_rel P j (hJ0R h)
  have hderiv : deriv (P.idx j) (toReal (fun x => f (glue J0 α x))) =
      fun x => D (glue J0 α x) :=
    deriv_comp_glue hiJ0 (toReal f) α
  refine ⟨?_, ?_⟩
  · rw [mem_relSet, isRel_iff_exists_deriv, hderiv]
    refine ⟨xs, ?_⟩
    show D (glue J0 α xs) ≠ 0
    rw [glue_eq_self_of_agree hagr]
    exact mem_supp.mp hxs
  · obtain ⟨x₀, hx₀⟩ := supp_nonempty P j
    have hDk : DegLE D k := by
      have := H.hdeg.deriv (P.idx j)
      simpa using this
    have hσ : ∀ a b : κ, Common P a b → ∀ x, D x * chi {a, b} x = chi {a, b} x₀ * D x := by
      intro a b hab x
      by_cases hx : D x = 0
      · rw [hx, zero_mul, mul_zero]
      · rw [chi_pair_const hab.1 ((linked_A_iff P j).mp (hab.2 j)) (mem_supp.mpr hx) hx₀,
          mul_comm]
    have hsq : ∀ a b : κ, (chi {a, b} x₀) ^ 2 = 1 := fun a b => by rw [sq, chi_mul_self]
    have hdeg2 := degLE_comp_glue_two hDk (Finset.card_pair h1.1) (Finset.card_pair h2.1) hne
      (hσ a b h1) (hσ a' b' h2) (hsq a b) (hsq a' b') α
    have hk := H.two_le_k
    have hloc : localDeg (toReal (fun x => f (glue J0 α x))) (P.idx j) ≤ k - 1 := by
      refine localDeg_le fun S hiS hS => ?_
      have h' : fourier (fun x => D (glue J0 α x)) (S.erase (P.idx j)) ≠ 0 := by
        rw [← hderiv, fourier_deriv_erase _ _ hiS]
        exact hS
      by_contra hlt
      exact h' (hdeg2 _ (by rw [Finset.card_erase_of_mem hiS]; omega))
    omega

/-- Two distinct common pairs force `|J₀| = 4` and equality in (12) for every restriction. -/
lemma Hyp.two_pairs (H : Hyp cfg P lab) {a b a' b' : κ} (h1 : Common P a b)
    (h2 : Common P a' b') (hne : ({a, b} : Finset κ) ≠ {a', b'}) :
    ({a, b} ∪ {a', b'} : Finset κ).card = 4 ∧
      ∀ α, spot (k + 1) (toReal (fun x => f (glue ({a, b} ∪ {a', b'}) α x))) + 4 =
        R (k + 1) := by
  set J0 : Finset κ := {a, b} ∪ {a', b'} with hJ0
  have hall : ∀ α, spot (k + 1) (toReal (fun x => f (glue J0 α x))) + 4 ≤ R (k + 1) := by
    intro α
    obtain ⟨j, hj⟩ := P.cover α
    set S := supp (deriv (P.idx j) (toReal f)) with hSdef
    have hαS : α ∈ hull S := by
      rw [← P.eq_hull j]
      exact hj
    have hneg : ∀ x ∈ S, (fun t => -x t) ∈ S := fun x hx =>
      neg_mem_supp_deriv H.hdeg H.hcard (P.idx j) hx
    have hl1 : Linked S a b := (linked_A_iff P j).mp (h1.2 j)
    have hl2 : Linked S a' b' := (linked_A_iff P j).mp (h2.2 j)
    have hag : ∃ xs ∈ S, ∀ t ∈ J0, xs t = α t := by
      by_cases hl : Linked S a a'
      · obtain ⟨xs, hxs, hxa⟩ := exists_agree_one (supp_nonempty P j) hneg a (α a)
        refine ⟨xs, hxs, fun t ht => ?_⟩
        have hat : Linked S a t := by
          rcases Finset.mem_union.mp ht with h | h
          · rcases Finset.mem_insert.mp h with rfl | h
            · exact linked_refl S _
            · rw [Finset.mem_singleton.mp h]
              exact hl1
          · rcases Finset.mem_insert.mp h with rfl | h
            · exact hl
            · rw [Finset.mem_singleton.mp h]
              exact hl.trans hl2
        exact agree_of_eq (mem_hull.mp hαS a t hat xs hxs).symm hxa
      · obtain ⟨xs, hxs, hxa, hxa'⟩ := exists_agree_of_not_linked hneg hl (α a) (α a')
        refine ⟨xs, hxs, fun t ht => ?_⟩
        rcases Finset.mem_union.mp ht with h | h
        · rcases Finset.mem_insert.mp h with rfl | h
          · exact hxa
          · rw [Finset.mem_singleton.mp h]
            exact agree_of_eq (mem_hull.mp hαS a b hl1 xs hxs).symm hxa
        · rcases Finset.mem_insert.mp h with rfl | h
          · exact hxa'
          · rw [Finset.mem_singleton.mp h]
            exact agree_of_eq (mem_hull.mp hαS a' b' hl2 xs hxs).symm hxa'
    obtain ⟨xs, hxs, hagr⟩ := hag
    obtain ⟨hrel, hloc⟩ := H.restrict h1 h2 hne j hxs hagr
    have h := lemma3_bound _ (degLE_comp_glue H.hdeg J0 α) hrel (t := 2) (by norm_num) hloc
    norm_num at h
    exact h
  have hcard : J0.card ≤ 4 := (Finset.card_union_le _ _).trans
    (by rw [Finset.card_pair h1.1, Finset.card_pair h2.1])
  obtain ⟨hle, heq⟩ := av_bound H.hdeg H.hcard J0 4 hall
  exact ⟨le_antisymm hcard hle, heq hcard⟩

/-- **Uniqueness of the common pair**: two common pairs coincide. -/
theorem Hyp.common_unique (H : Hyp cfg P lab) {a b a' b' : κ} (h1 : Common P a b)
    (h2 : Common P a' b') : ({a, b} : Finset κ) = {a', b'} := by
  by_contra hne
  obtain ⟨h4, hspot⟩ := H.two_pairs h1 h2 hne
  set J0 : Finset κ := {a, b} ∪ {a', b'} with hJ0
  have hdisj : Disjoint ({a, b} : Finset κ) {a', b'} := by
    rw [← Finset.card_union_eq_card_add_card, ← hJ0, h4, Finset.card_pair h1.1,
      Finset.card_pair h2.1]
  have haa' : a ≠ a' := fun h => Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a _)
    (by rw [h]; exact Finset.mem_insert_self a' _)
  have hnl : ∀ j, ¬ Linked (P.A j) a a' := by
    intro j hl
    have hc : Common P a a' := H.hL.common_of_U (CI_subset_U P ((mem_CI P).mpr ⟨b, h1⟩))
      (CI_subset_U P ((mem_CI P).mpr ⟨b', h2⟩)) haa' hl
    have hne' : ({a, b} : Finset κ) ≠ {a, a'} := by
      intro h
      have hb : b ∈ ({a, a'} : Finset κ) := by
        rw [← h]
        simp
      rcases Finset.mem_insert.mp hb with h' | h'
      · exact h1.1 h'.symm
      · have hba' : b = a' := Finset.mem_singleton.mp h'
        exact Finset.disjoint_left.mp hdisj (show b ∈ ({a, b} : Finset κ) by simp)
          (show b ∈ ({a', b'} : Finset κ) by rw [hba']; simp)
    have h3 := (H.two_pairs h1 hc hne').1
    have h5 : ({a, b} ∪ {a, a'} : Finset κ).card ≤ 3 := by
      have : ({a, b} ∪ {a, a'} : Finset κ) = {a, b, a'} := by
        ext q
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [this]
      exact Finset.card_le_three
    omega
  let j₀ : Fin (2 ^ cfg.cval) := ⟨0, by positivity⟩
  set D := deriv (P.idx j₀) (toReal f) with hD
  obtain ⟨x₀, hx₀⟩ := supp_nonempty P j₀
  have hl₁ : Linked (supp D) a b := (linked_A_iff P j₀).mp (h1.2 j₀)
  have hl₂ : Linked (supp D) a' b' := (linked_A_iff P j₀).mp (h2.2 j₀)
  have hnl₀ : ¬ Linked (supp D) a a' := fun h => hnl j₀ ((linked_A_iff P j₀).mpr h)
  set M₀ := univ.filter fun α : κ → ℤˣ =>
    α a * α b = x₀ a * x₀ b ∧ α a' * α b' = x₀ a' * x₀ b' with hM₀
  have hM₀card : (M₀.card : ℝ) * 4 = 2 ^ Fintype.card κ :=
    card_filter_two_pairs h1.1 h2.1 hne _ _
  have hJa : a ∈ J0 := by simp [hJ0]
  have hJb : b ∈ J0 := by simp [hJ0]
  have hJa' : a' ∈ J0 := by simp [hJ0]
  have hJb' : b' ∈ J0 := by simp [hJ0]
  have hglue0 : ∀ α ∉ M₀, ∀ x, D (glue J0 α x) = 0 := by
    intro α hα x
    by_contra hx
    have hxs := mem_supp.mpr hx
    apply hα
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · have := hl₁ _ hxs x₀ hx₀
      simpa only [glue, hJa, hJb, ite_true] using this
    · have := hl₂ _ hxs x₀ hx₀
      simpa only [glue, hJa', hJb', ite_true] using this
  set E : (κ → ℤˣ) → ℝ := fun α => ∑ x, D (glue J0 α x) ^ 2 with hE
  have hEsum : ∑ α ∈ M₀, E α = 2 ^ Fintype.card κ * ∑ z, D z ^ 2 := by
    rw [← sum_sum_glue (fun z => D z ^ 2) J0]
    refine Finset.sum_subset (Finset.subset_univ M₀) fun α _ hα => ?_
    exact Finset.sum_eq_zero fun x _ => by rw [hglue0 α hα x]; ring
  obtain ⟨α, hαM, hαmin⟩ := Finset.exists_min_image M₀ E ⟨x₀, by simp [hM₀]⟩
  have hpos : (0 : ℝ) < 2 ^ Fintype.card κ := two_pow_card_pos
  have hmin : (M₀.card : ℝ) * E α ≤ 2 ^ Fintype.card κ * ∑ z, D z ^ 2 := by
    rw [← hEsum]
    calc (M₀.card : ℝ) * E α = ∑ _β ∈ M₀, E α := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ β ∈ M₀, E β := Finset.sum_le_sum fun β hβ => hαmin β hβ
  have hEα : E α ≤ 4 * ∑ z, D z ^ 2 := by
    have h5 : (2 : ℝ) ^ Fintype.card κ * E α ≤ 2 ^ Fintype.card κ * (4 * ∑ z, D z ^ 2) := by
      calc (2 : ℝ) ^ Fintype.card κ * E α = 4 * (M₀.card * E α) := by
            rw [← hM₀card]
            ring
        _ ≤ 4 * (2 ^ Fintype.card κ * ∑ z, D z ^ 2) := by linarith
        _ = 2 ^ Fintype.card κ * (4 * ∑ z, D z ^ 2) := by ring
    exact le_of_mul_le_mul_left h5 hpos
  have hαM' := (Finset.mem_filter.mp hαM).2
  obtain ⟨xs, hxs, hxa, hxa'⟩ := exists_agree_of_not_linked
    (fun x hx => neg_mem_supp_deriv H.hdeg H.hcard (P.idx j₀) hx) hnl₀ (α a) (α a')
  have hagr : ∀ t ∈ J0, xs t = α t := by
    intro t ht
    rcases Finset.mem_union.mp ht with h | h
    · rcases Finset.mem_insert.mp h with rfl | h
      · exact hxa
      · rw [Finset.mem_singleton.mp h]
        exact agree_of_eq ((hl₁ xs hxs x₀ hx₀).trans hαM'.1.symm) hxa
    · rcases Finset.mem_insert.mp h with rfl | h
      · exact hxa'
      · rw [Finset.mem_singleton.mp h]
        exact agree_of_eq ((hl₂ xs hxs x₀ hx₀).trans hαM'.2.symm) hxa'
  obtain ⟨hrelα, hloc⟩ := H.restrict h1 h2 hne j₀ hxs hagr
  have heq : spot (k + 1) (toReal (fun x => f (glue J0 α x))) + 2 ^ 2 = R (k + 1) := by
    rw [show (2 : ℕ) ^ 2 = 4 by norm_num]
    exact hspot α
  obtain ⟨-, κ', _, _, F, i', hF, hi', hinflF, hrelF⟩ :=
    lemma3_eq _ (degLE_comp_glue H.hdeg J0 α) hrelα (t := 2) (by norm_num) hloc heq
  have hJ0R : J0 ⊆ rel D := Finset.union_subset (pair_subset_rel h1 j₀) (pair_subset_rel h2 j₀)
  have hiJ0 : P.idx j₀ ∉ J0 := fun h => idx_notMem_rel P j₀ (hJ0R h)
  have hderiv : deriv (P.idx j₀) (toReal (fun x => f (glue J0 α x))) =
      fun x => D (glue J0 α x) :=
    deriv_comp_glue hiJ0 (toReal f) α
  have hinflα : infl (fun x => f (glue J0 α x)) (P.idx j₀) = E α / 2 ^ Fintype.card κ := by
    rw [infl_eq_sum, hderiv]
  have hinfl0 : infl f (P.idx j₀) = (∑ z, D z ^ 2) / 2 ^ Fintype.card κ := infl_eq_sum f _
  have hinflF' : infl F i' ≤ infl cfg.f cfg.i := by
    rw [← H.hinfl j₀, hinfl0]
    have h5 : infl F i' * 4 = E α / 2 ^ Fintype.card κ := by
      rw [← hinflα, ← hinflF]
      norm_num
    have h6 : E α / 2 ^ Fintype.card κ ≤ 4 * ((∑ z, D z ^ 2) / 2 ^ Fintype.card κ) := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hEα hpos.le
    linarith
  have hmin' := cfg.min_relDeriv F i' hF.1 hF.2 hi' hinflF'
  have hrelα' : (rel (deriv (P.idx j₀) (toReal (fun x => f (glue J0 α x))))).card + 4 ≤
      (rel D).card := by
    rw [hderiv]
    have h5 := Finset.card_le_card (rel_comp_glue D J0 α)
    rw [Finset.card_sdiff_of_subset hJ0R, h4] at h5
    have h6 := Finset.card_le_card hJ0R
    rw [h4] at h6
    omega
  have h7 : (rel D).card = (rel (deriv cfg.i (toReal cfg.f))).card := H.hrel j₀
  omega

lemma Hyp.card_CI_le (H : Hyp cfg P lab) : (CI P).card ≤ 2 := by
  by_cases h : (CI P).Nonempty
  · obtain ⟨a, ha⟩ := h
    obtain ⟨b, hab⟩ := (mem_CI P).mp ha
    have hsub : CI P ⊆ {a, b} := by
      intro q hq
      obtain ⟨q', hq'⟩ := (mem_CI P).mp hq
      rw [← H.common_unique hq' hab]
      simp
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp

lemma Hyp.hc (H : Hyp cfg P lab) : cfg.cval + 3 ≤ k + 1 := by
  have h1 := (Config.params cfg H.setting).1
  have h2 := cfg.cval_add_sval
  omega

/-- The hitting set `CI ∪ (U ∩ X_j)` gives `g ≤ 2 + |(U ∩ X_j) \ CI|`. -/
theorem Hyp.gval_le_UX (H : Hyp cfg P lab) (j : Fin (2 ^ cfg.cval)) :
    gval (k + 1) ≤ 2 + ((P.U ∩ X P j) \ CI P).card := by
  obtain ⟨x₀, hx₀⟩ := supp_nonempty P j
  have hx₀' := mem_supp.mp hx₀
  have hx₀A := mem_A_of_ne P j hx₀'
  have hP0 := par_ne_zero_of_deriv P hx₀'
  have hmeet := H.hL.meets H.hdeg H.hc j (Y := X P j) subset_rfl
    (fun u hu t hl => mem_X_of_linked P hu hl) (P.idx j) hx₀A (α := P.par j x₀) (β := 0)
    (fun x hx hag => by
      have hPx : P.par j x = P.par j x₀ :=
        par_eq_of_agree P fun r hr => hag r (rel_par_subset_X P j hr)
      rw [toReal_eq_par_mul_chi P hx (by rw [hPx]; exact hP0), hPx]
      ring)
  have h1 := gval_le_card H.hdeg H.hcard hmeet
  have h2 := card_CI_union_le (P := P) (X P j)
  have h3 := H.card_CI_le
  omega

/-- **Refinement.** If `|(U ∩ X_j) \ CI| + 2 ≤ g`, then for every `u ∈ (U ∩ X_j) \ CI`,
`P_j(x) P_j(x^{(rep u)}) = 0`: otherwise fixing the coordinates of `X_j` outside the block of
`u` writes `f` as a combination of two characters, giving a smaller hitting set. -/
theorem Hyp.refine (H : Hyp cfg P lab) (j : Fin (2 ^ cfg.cval))
    (hG : ((P.U ∩ X P j) \ CI P).card + 2 ≤ gval (k + 1))
    {u : κ} (hu : u ∈ (P.U ∩ X P j) \ CI P) (x : κ → ℤˣ) :
    P.par j x * P.par j (flip (rep (P.A j) u) x) = 0 := by
  by_contra hne
  set r := rep (P.A j) u with hr
  set Y := X P j \ blockOf (P.A j) u with hY
  set xz := lift (P.A j) x with hxz
  have hxzA : xz ∈ P.A j := lift_mem (P.flat j) x
  have hv0 : P.par j x ≠ 0 := left_ne_zero_of_mul hne
  have hv1 : P.par j (flip r x) ≠ 0 := right_ne_zero_of_mul hne
  have huX : u ∈ X P j := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hu).1).2
  have hrrel : r ∈ rel (P.par j) := (mem_X P).mp huX
  have hrr : rep (P.A j) r = r := rep_of_mem_rel_par P hrrel
  have hri : r ≠ P.idx j := by
    intro h
    rw [h] at hrrel
    exact idx_notMem_rel P j (mem_rel_of_mem_rel_param (P.idx_notMem_eqIdx j) hrrel)
  have hrW : r ∉ Wset P j := by
    simp [Wset, hri, hrr]
  have hagree : ∀ y ∈ P.A j, (∀ q ∈ Y, y q = xz q) →
      ∀ q ∈ rel (P.par j), q ≠ r → y q = x q := by
    intro y hy hag q hq hqr
    have hqY : q ∈ Y := by
      refine Finset.mem_sdiff.mpr ⟨rel_par_subset_X P j hq, fun hqB => hqr ?_⟩
      have h1 : rep (P.A j) q = rep (P.A j) u := rep_eq_rep_iff.mpr (mem_blockOf.mp hqB).symm
      rw [rep_of_mem_rel_par P hq] at h1
      exact h1
    rw [hag q hqY, hxz, lift_apply_of_mem_reps _ _ (rel_par_subset_reps P j hq)]
  have hs : sgn (x r) * sgn (x r) = 1 := sgn_mul_self _
  have hF : ∀ y ∈ P.A j, (∀ q ∈ Y, y q = xz q) →
      toReal f y = (P.par j x + P.par j (flip r x)) / 2 * chi (Wset P j) y +
        sgn (x r) * (P.par j x - P.par j (flip r x)) / 2 * chi (insert r (Wset P j)) y := by
    intro y hy hag
    have hPy : P.par j y = if y r = x r then P.par j x else P.par j (flip r x) := by
      split_ifs with hyr
      · exact par_eq_of_agree P fun q hq => by
          by_cases hqr : q = r
          · rw [hqr]
            exact hyr
          · exact hagree y hy hag q hq hqr
      · exact par_eq_of_agree P fun q hq => by
          by_cases hqr : q = r
          · rw [hqr]
            simp only [flip, Function.update_self]
            exact Int.units_ne_iff_eq_neg.mp hyr
          · rw [hagree y hy hag q hq hqr]
            simp [flip, Function.update_of_ne hqr]
    have hPy0 : P.par j y ≠ 0 := by
      rw [hPy]
      split_ifs <;> assumption
    rw [toReal_eq_par_mul_chi P hy hPy0]
    have hchi : chi (insert r (Wset P j)) y = sgn (y r) * chi (Wset P j) y := by
      unfold chi
      rw [Finset.prod_insert hrW]
    rw [hchi, hPy]
    split_ifs with hyr
    · rw [hyr]
      linear_combination
        (-(P.par j x - P.par j (flip r x)) / 2 * chi (Wset P j) y) * hs
    · have h1 : sgn (y r) = -sgn (x r) := by
        rw [Int.units_ne_iff_eq_neg.mp hyr, sgn_neg]
      rw [h1]
      linear_combination ((P.par j x - P.par j (flip r x)) / 2 * chi (Wset P j) y) * hs
  have hYX : Y ⊆ X P j := Finset.sdiff_subset
  have hYsat : ∀ q ∈ Y, ∀ t, Linked (P.A j) q t → t ∈ Y := by
    intro q hq t hl
    obtain ⟨hqX, hqB⟩ := Finset.mem_sdiff.mp hq
    refine Finset.mem_sdiff.mpr ⟨mem_X_of_linked P hqX hl, fun htB => hqB ?_⟩
    exact mem_blockOf.mpr ((mem_blockOf.mp htB).trans hl.symm)
  have hmeet := H.hL.meets H.hdeg H.hc j hYX hYsat r hxzA hF
  have h1 := gval_le_card H.hdeg H.hcard hmeet
  have h2 := card_CI_union_le (P := P) Y
  have h3 := H.card_CI_le
  have h4 : ((P.U ∩ Y) \ CI P).card + 1 ≤ ((P.U ∩ X P j) \ CI P).card := by
    have hsub : (P.U ∩ Y) \ CI P ⊆ ((P.U ∩ X P j) \ CI P).erase u := by
      intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_sdiff.mp hq
      obtain ⟨hqU, hqY⟩ := Finset.mem_inter.mp hq1
      obtain ⟨hqX, hqB⟩ := Finset.mem_sdiff.mp hqY
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hqU, hqX⟩, hq2⟩⟩
      rintro rfl
      exact hqB (mem_blockOf_self _ _)
    have h5 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hu] at h5
    have hpos : 0 < ((P.U ∩ X P j) \ CI P).card := Finset.card_pos.mpr ⟨u, hu⟩
    omega
  omega

lemma isTernary_par (j : Fin (2 ^ cfg.cval)) : IsTernary (P.par j) := by
  intro x
  have hu := uFlat_sq (P.flat j) (lift (P.A j) x)
  rw [ite_eq_left (lift_mem (P.flat j) x)] at hu
  show deriv (P.idx j) (toReal f) (lift (P.A j) x) * uFlat (P.A j) (lift (P.A j) x) = 0 ∨
    deriv (P.idx j) (toReal f) (lift (P.A j) x) * uFlat (P.A j) (lift (P.A j) x) = 1 ∨
    deriv (P.idx j) (toReal f) (lift (P.A j) x) * uFlat (P.A j) (lift (P.A j) x) = -1
  rcases eq_one_or_eq_neg_one_of_sq_eq_one hu with h | h <;>
    rcases deriv_toReal_cases f (P.idx j) (lift (P.A j) x) with h' | h' | h' <;>
    simp [h, h']

lemma Hyp.degLE_par (H : Hyp cfg P lab) (j : Fin (2 ^ cfg.cval)) :
    DegLE (P.par j) cfg.sval := by
  have hD : DegLE (deriv (P.idx j) (toReal f)) (eqCount (P.A j) + cfg.sval) := by
    rw [P.eqCount_eq j, cfg.cval_add_sval]
    have := H.hdeg.deriv (P.idx j)
    simpa using this
  exact (degLE_iff_param (P.flat j) (fun y hy => deriv_eq_zero_of_notMem P j hy) _).mp hD

/-- `r = 2^s 𝔼 P_j²`. -/
lemma Hyp.rval_mul (H : Hyp cfg P lab) (j : Fin (2 ^ cfg.cval)) :
    cfg.rval * 2 ^ Fintype.card κ = 2 ^ cfg.sval * ∑ x, P.par j x ^ 2 := by
  have h1 : infl f (P.idx j) =
      (∑ x, deriv (P.idx j) (toReal f) x ^ 2) / 2 ^ Fintype.card κ := infl_eq_sum f _
  have h2 : ∑ x, deriv (P.idx j) (toReal f) x ^ 2 =
      (1 / 2) ^ cfg.cval * ∑ x, P.par j x ^ 2 := by
    have := sum_sq_eq_of_flat' (P.flat j) (fun y hy => deriv_eq_zero_of_notMem P j hy)
    rw [P.eqCount_eq j] at this
    exact this
  have hk : (2 : ℝ) ^ k = 2 ^ cfg.cval * 2 ^ cfg.sval := by
    rw [← pow_add, cfg.cval_add_sval]
  have hc : (2 : ℝ) ^ cfg.cval * (1 / 2) ^ cfg.cval = 1 := by
    rw [← mul_pow]
    norm_num
  show 2 ^ k * infl cfg.f cfg.i * 2 ^ Fintype.card κ = _
  rw [← H.hinfl j, h1, mul_assoc, div_mul_cancel₀ _ two_pow_card_ne_zero, h2, hk]
  linear_combination (2 ^ cfg.sval * ∑ x, P.par j x ^ 2) * hc

/-- **The energy bound**: `R(P_j) + (r - 1)|J₀| ≤ 2 s r` for a set `J₀` of variables of `P_j`
along which `P_j` vanishes on one of every two neighbours. -/
theorem Hyp.energy (H : Hyp cfg P lab) (j : Fin (2 ^ cfg.cval)) {J₀ : Finset κ}
    (hJ₀ : J₀ ⊆ rel (P.par j)) (h0 : ∀ p ∈ J₀, ∀ x, P.par j x * P.par j (flip p x) = 0) :
    ((rel (P.par j)).card : ℝ) + (cfg.rval - 1) * J₀.card ≤ 2 * cfg.sval * cfg.rval := by
  have hJ : ∀ q ∈ rel (P.par j), ∃ T, q ∈ T ∧ fourier (P.par j) T ≠ 0 := fun q hq =>
    mem_rel_iff_occurs.mp hq
  have h := energy_bound (isTernary_par j) (H.degLE_par j) hJ₀ hJ h0
  have hE : (2 : ℝ) ^ cfg.sval * ∑ x, P.par j x ^ 2 = cfg.rval * 2 ^ Fintype.card κ :=
    (H.rval_mul j).symm
  have hpos : (0 : ℝ) < 2 ^ Fintype.card κ := two_pow_card_pos
  have e1 : (J₀.card : ℝ) * 2 ^ cfg.sval * ∑ x, P.par j x ^ 2 =
      J₀.card * (cfg.rval * 2 ^ Fintype.card κ) := by
    rw [mul_assoc, hE]
  have e2 : (2 : ℝ) ^ (cfg.sval + 1) * cfg.sval * ∑ x, P.par j x ^ 2 =
      2 * cfg.sval * (cfg.rval * 2 ^ Fintype.card κ) := by
    rw [← hE]
    ring
  rw [e1, e2] at h
  have h' : (((rel (P.par j)).card : ℝ) + (cfg.rval - 1) * J₀.card) * 2 ^ Fintype.card κ ≤
      (2 * cfg.sval * cfg.rval) * 2 ^ Fintype.card κ := by
    have e3 : (((rel (P.par j)).card : ℝ) + (cfg.rval - 1) * J₀.card) * 2 ^ Fintype.card κ =
        (((rel (P.par j)).card : ℝ) - J₀.card) * 2 ^ Fintype.card κ +
          J₀.card * (cfg.rval * 2 ^ Fintype.card κ) := by ring
    have e4 : (2 * cfg.sval * cfg.rval : ℝ) * 2 ^ Fintype.card κ =
        2 * cfg.sval * (cfg.rval * 2 ^ Fintype.card κ) := by ring
    rw [e3, e4]
    exact h
  exact le_of_mul_le_mul_right h' hpos

lemma Labelled.injOn_rep (HL : Labelled P lab) (j : Fin (2 ^ cfg.cval)) :
    Set.InjOn (rep (P.A j)) ((P.U ∩ X P j) \ CI P : Finset κ) := by
  intro u hu u' hu' h
  by_contra hne
  simp only [Finset.coe_sdiff, Finset.coe_inter, Set.mem_sdiff, Set.mem_inter_iff,
    Finset.mem_coe] at hu hu'
  exact hu.2 ((mem_CI P).mpr ⟨u', HL.common_of_U hu.1.1 hu'.1.1 hne (rep_eq_rep_iff.mp h)⟩)

end Main

end L8

/-- **Lemma 8**, with the bounds on `R(P_j)` it gives. -/
theorem lemma8 {k : ℕ} (cfg : Config k) (hS : Setting k) {κ : Type} [Fintype κ] [DecidableEq κ]
    {f : (κ → ℤˣ) → ℤˣ} (P : Partition f cfg.cval (2 ^ cfg.cval)) {L : Type*} (lab : κ → L)
    (hfdeg : DegLE (toReal f) (k + 1)) (hfcard : (relSet f).card = R (k + 1))
    (hinfl : ∀ j, infl f (P.idx j) = infl cfg.f cfg.i)
    (hrel : ∀ j, (rel (deriv (P.idx j) (toReal f))).card =
      (rel (deriv cfg.i (toReal cfg.f))).card)
    (hlab1 : ∀ j α β, α ≠ β → Linked (supp (deriv (P.idx j) (toReal f))) α β → lab α = lab β)
    (hlab2 : ∀ j, ∀ α ∈ rel (deriv (P.idx j) (toReal f)), ∀ β ∈ rel (deriv (P.idx j) (toReal f)),
      lab α = lab β → Linked (supp (deriv (P.idx j) (toReal f))) α β)
    (hconst : ∀ y S, fourier (P.bind y) S ≠ 0 → ∃ σ : ℝ, (∀ x, P.bind y x ≠ 0 → chi S x = σ) ∧
      (∀ x, deriv y (toReal f) x ≠ 0 → chi S x = σ))
    (j : Fin (2 ^ cfg.cval)) :
    gval (k + 1) ≤ 2 + P.G j ∧
      (P.G j + 2 ≤ gval (k + 1) →
        ((rel (P.par j)).card : ℝ) + (cfg.rval - 1) * ((gval (k + 1) : ℝ) - 2) ≤
          2 * cfg.sval * cfg.rval) ∧
      ((rel (P.par j)).card : ℝ) ≤ 2 * cfg.sval * cfg.rval := by
  have H : L8.Hyp cfg P lab := ⟨hS, hfdeg, hfcard, hinfl, hrel, ⟨hlab1, hlab2, hconst⟩⟩
  have hg := H.gval_le_UX j
  have hUX := H.hL.card_UX_le j
  have hr := (Config.params cfg hS).2.1
  refine ⟨by omega, fun hG => ?_, ?_⟩
  · set J₀ := ((P.U ∩ L8.X P j) \ L8.CI P).image (rep (P.A j)) with hJ₀def
    have hJ₀card : J₀.card = ((P.U ∩ L8.X P j) \ L8.CI P).card :=
      Finset.card_image_of_injOn (H.hL.injOn_rep j)
    have hJ₀ : J₀ ⊆ rel (P.par j) := by
      intro q hq
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hq
      exact (L8.mem_X P).mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hu).1).2
    have h0 : ∀ p ∈ J₀, ∀ x, P.par j x * P.par j (flip p x) = 0 := by
      intro p hp x
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      exact H.refine j (by omega) hu x
    have hE := H.energy j hJ₀ h0
    have hgJ : (gval (k + 1) : ℝ) - 2 ≤ J₀.card := by
      have h1 : gval (k + 1) ≤ 2 + J₀.card := by
        rw [hJ₀card]
        exact hg
      have h2 : (gval (k + 1) : ℝ) ≤ 2 + J₀.card := by exact_mod_cast h1
      linarith
    have hr1 : (0 : ℝ) ≤ cfg.rval - 1 := by linarith
    have h3 := mul_le_mul_of_nonneg_left hgJ hr1
    linarith
  · have hE := H.energy j (J₀ := ∅) (Finset.empty_subset _) (by simp)
    rw [Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at hE
    exact hE

end MaximalRelevantVariables
