module

public import MaximalRelevantVariables.TwoUnitGap
public import MaximalRelevantVariables.SupportGap
public import MaximalRelevantVariables.EnergyGap
public import MaximalRelevantVariables.Square
public import MaximalRelevantVariables.Sections
public import MaximalRelevantVariables.Doubling

/-!
# Vocabulary for the upper bound

Supports, relevant variables of real functions, influences, the sets given by equations
`x_a x_b = ±1`, and maximizers.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MaximalRelevantVariables

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Supports, relevant variables, influences -/

/-- The support `{φ ≠ 0}` of a real function on the cube. -/
noncomputable def supp (φ : (ι → ℤˣ) → ℝ) : Finset (ι → ℤˣ) :=
  univ.filter fun x => φ x ≠ 0

lemma mem_supp {φ : (ι → ℤˣ) → ℝ} {x : ι → ℤˣ} : x ∈ supp φ ↔ φ x ≠ 0 := by
  simp [supp]

open Classical in
/-- The relevant variables of a real function on the cube. -/
noncomputable def rel (φ : (ι → ℤˣ) → ℝ) : Finset ι :=
  univ.filter fun j => ∃ x, φ (flip j x) ≠ φ x

lemma mem_rel {φ : (ι → ℤˣ) → ℝ} {j : ι} : j ∈ rel φ ↔ ∃ x, φ (flip j x) ≠ φ x := by
  simp [rel]

lemma mem_rel_iff_occurs {φ : (ι → ℤˣ) → ℝ} {j : ι} : j ∈ rel φ ↔ Occurs φ j := by
  rw [mem_rel, Occurs, ← exists_deriv_ne_zero_iff]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, fun h0 => hx ?_⟩
    have e : φ (Function.update x j 1) = φ (Function.update x j (-1)) := by
      rw [deriv] at h0
      linarith
    rcases Int.units_eq_one_or (x j) with h | h
    · rw [show Function.update x j 1 = x by rw [← h, Function.update_eq_self],
        show Function.update x j (-1) = flip j x by rw [flip, h]] at e
      exact e.symm
    · rw [show Function.update x j 1 = flip j x by rw [flip, h, neg_neg],
        show Function.update x j (-1) = x by rw [← h, Function.update_eq_self]] at e
      exact e
  · rintro ⟨x, hx⟩
    refine ⟨Function.update x j 1, fun h0 => hx ?_⟩
    rw [flip, Function.update_self, Function.update_idem] at h0
    rw [deriv, h0, sub_self, zero_div]

lemma rel_toReal (f : (ι → ℤˣ) → ℤˣ) : rel (toReal f) = relSet f := by
  ext j
  rw [mem_rel_iff_occurs, occurs_toReal_iff]

/-- The influence `Inf_i(f) = 𝔼 (D_i f)² = P(D_i f ≠ 0)`. -/
noncomputable def infl (f : (ι → ℤˣ) → ℤˣ) (i : ι) : ℝ :=
  ((supp (deriv i (toReal f))).card : ℝ) / 2 ^ Fintype.card ι

lemma infl_eq_sum (f : (ι → ℤˣ) → ℤˣ) (i : ι) :
    infl f i = (∑ x, deriv i (toReal f) x ^ 2) / 2 ^ Fintype.card ι := by
  rw [sum_sq_deriv_toReal_eq_card]
  rfl

lemma infl_eq_sum_fourier (f : (ι → ℤˣ) → ℤˣ) (i : ι) :
    infl f i = ∑ S ∈ univ.filter (fun S : Finset ι => i ∈ S), fourier (toReal f) S ^ 2 := by
  rw [infl_eq_sum, sum_sq_deriv, mul_div_cancel_left₀ _ two_pow_card_ne_zero, Finset.sum_filter]

lemma infl_pos_iff (f : (ι → ℤˣ) → ℤˣ) (i : ι) : 0 < infl f i ↔ i ∈ relSet f := by
  rw [infl, div_pos_iff_of_pos_right two_pow_card_pos, Nat.cast_pos, Finset.card_pos, mem_relSet,
    isRel_iff_exists_deriv]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, mem_supp.mp hx⟩, fun ⟨x, hx⟩ => ⟨x, mem_supp.mpr hx⟩⟩

/-- `φ` depends only on the coordinates in `J`. -/
def DependsOn (φ : (ι → ℤˣ) → ℝ) (J : Finset ι) : Prop :=
  ∀ x y : ι → ℤˣ, (∀ j ∈ J, x j = y j) → φ x = φ y

lemma rel_subset_of_dependsOn {φ : (ι → ℤˣ) → ℝ} {J : Finset ι} (h : DependsOn φ J) :
    rel φ ⊆ J := by
  intro j hj
  obtain ⟨x, hx⟩ := mem_rel.mp hj
  by_contra hjJ
  refine hx (h _ _ fun i hi => ?_)
  have hij : i ≠ j := fun h => hjJ (h ▸ hi)
  simp [flip, Function.update_of_ne hij]

lemma dependsOn_rel (φ : (ι → ℤˣ) → ℝ) : DependsOn φ (rel φ) := by
  intro x y hxy
  rw [fourier_expansion φ x, fourier_expansion φ y]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : fourier φ S = 0
  · rw [hS, zero_mul, zero_mul]
  · congr 1
    unfold chi
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [hxy j (mem_rel_iff_occurs.mpr ⟨S, hj, hS⟩)]

/-! ### Sets given by equations `x_a x_b = ±1` -/

/-- The product `x_a x_b` is constant on `S`. -/
def Linked (S : Finset (ι → ℤˣ)) (a b : ι) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x a * x b = y a * y b

open Classical in
/-- The set given by all equations `x_a x_b = ±1` valid on `S`. -/
noncomputable def hull (S : Finset (ι → ℤˣ)) : Finset (ι → ℤˣ) :=
  univ.filter fun z => ∀ a b, Linked S a b → ∀ x ∈ S, z a * z b = x a * x b

open Classical in
/-- The blocks of `S`: the classes of linked indices. -/
noncomputable def blocks (S : Finset (ι → ℤˣ)) : Finset (Finset ι) :=
  univ.image fun a => univ.filter fun b => Linked S a b

/-- The number of independent equations `x_a x_b = ±1` valid on `S`. -/
noncomputable def eqCount (S : Finset (ι → ℤˣ)) : ℕ :=
  Fintype.card ι - (blocks S).card

open Classical in
/-- The indices used in the equations valid on `S`, i.e. the indices of nontrivial blocks. -/
noncomputable def eqIdx (S : Finset (ι → ℤˣ)) : Finset ι :=
  univ.filter fun a => ∃ b, b ≠ a ∧ Linked S a b

/-- `A` is a nonempty set given by equations `x_a x_b = ±1`. -/
def IsFlat (A : Finset (ι → ℤˣ)) : Prop := A.Nonempty ∧ hull A = A

/-- Change the signs of the coordinates in `B`. -/
def flipSet (B : Finset ι) (x : ι → ℤˣ) : ι → ℤˣ := fun j => if j ∈ B then -x j else x j

lemma units_mul_eq_mul_iff (p q r s : ℤˣ) : p * q = r * s ↔ p * r = q * s := by
  have key : ∀ p q r s : ℤˣ, p * q = r * s → p * r = q * s := by
    intro p q r s h
    calc p * r = p * q * (q * r) := by
          rw [mul_assoc, ← mul_assoc q, Int.units_mul_self, one_mul]
      _ = r * s * (q * r) := by rw [h]
      _ = q * s * (r * r) := by ac_rfl
      _ = q * s := by rw [Int.units_mul_self, mul_one]
  exact ⟨key p q r s, key p r q s⟩

lemma linked_refl (S : Finset (ι → ℤˣ)) (a : ι) : Linked S a a := fun x _ y _ => by
  rw [Int.units_mul_self, Int.units_mul_self]

lemma Linked.symm {S : Finset (ι → ℤˣ)} {a b : ι} (h : Linked S a b) : Linked S b a :=
  fun x hx y hy => by rw [mul_comm (x b), mul_comm (y b)]; exact h x hx y hy

lemma Linked.trans {S : Finset (ι → ℤˣ)} {a b c : ι} (h : Linked S a b) (h' : Linked S b c) :
    Linked S a c := fun x hx y hy =>
  (units_mul_eq_mul_iff _ _ _ _).mpr <|
    ((units_mul_eq_mul_iff _ _ _ _).mp (h x hx y hy)).trans
      ((units_mul_eq_mul_iff _ _ _ _).mp (h' x hx y hy))

lemma Linked.mono {S T : Finset (ι → ℤˣ)} {a b : ι} (h : Linked T a b) (hST : S ⊆ T) :
    Linked S a b := fun x hx y hy => h x (hST hx) y (hST hy)

lemma mem_hull {S : Finset (ι → ℤˣ)} {z : ι → ℤˣ} :
    z ∈ hull S ↔ ∀ a b, Linked S a b → ∀ x ∈ S, z a * z b = x a * x b := by
  unfold hull
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma mem_hull_iff_of_mem {S : Finset (ι → ℤˣ)} {x₀ : ι → ℤˣ} (hx₀ : x₀ ∈ S) {z : ι → ℤˣ} :
    z ∈ hull S ↔ ∀ a b, Linked S a b → z a * x₀ a = z b * x₀ b := by
  rw [mem_hull]
  constructor
  · exact fun h a b hab => (units_mul_eq_mul_iff _ _ _ _).mp (h a b hab x₀ hx₀)
  · intro h a b hab x hx
    rw [← hab x₀ hx₀ x hx]
    exact (units_mul_eq_mul_iff _ _ _ _).mpr (h a b hab)

lemma subset_hull (S : Finset (ι → ℤˣ)) : S ⊆ hull S := fun z hz =>
  mem_hull.mpr fun _ _ hab x hx => hab z hz x hx

lemma linked_hull_iff {S : Finset (ι → ℤˣ)} (hS : S.Nonempty) {a b : ι} :
    Linked (hull S) a b ↔ Linked S a b := by
  refine ⟨fun h => h.mono (subset_hull S), fun h z hz w hw => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hS
  rw [mem_hull.mp hz a b h x₀ hx₀, mem_hull.mp hw a b h x₀ hx₀]

lemma hull_hull {S : Finset (ι → ℤˣ)} (hS : S.Nonempty) : hull (hull S) = hull S := by
  refine Finset.Subset.antisymm (fun z hz => mem_hull.mpr fun a b hab x hx => ?_) (subset_hull _)
  exact mem_hull.mp hz a b ((linked_hull_iff hS).mpr hab) x (subset_hull S hx)

lemma isFlat_hull {S : Finset (ι → ℤˣ)} (hS : S.Nonempty) : IsFlat (hull S) :=
  ⟨hS.mono (subset_hull S), hull_hull hS⟩

lemma hull_mono {S T : Finset (ι → ℤˣ)} (hS : S.Nonempty) (hST : S ⊆ T) : hull S ⊆ hull T := by
  intro z hz
  refine mem_hull.mpr fun a b hab x hx => ?_
  obtain ⟨x₀, hx₀⟩ := hS
  rw [mem_hull.mp hz a b (hab.mono hST) x₀ hx₀]
  exact hab x₀ (hST hx₀) x hx

lemma hull_subset_of_isFlat {S A : Finset (ι → ℤˣ)} (hS : S.Nonempty) (hA : IsFlat A)
    (hSA : S ⊆ A) : hull S ⊆ A := fun _ hz => hA.2 ▸ hull_mono hS hSA hz

open Classical in
lemma mem_blocks {S : Finset (ι → ℤˣ)} {B : Finset ι} :
    B ∈ blocks S ↔ ∃ a, B = univ.filter fun b => Linked S a b := by
  unfold blocks
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩

lemma mem_block_iff {S : Finset (ι → ℤˣ)} {B : Finset ι} (hB : B ∈ blocks S) {a b : ι}
    (ha : a ∈ B) : b ∈ B ↔ Linked S a b := by
  obtain ⟨c, rfl⟩ := mem_blocks.mp hB
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  exact ⟨fun h => ha.symm.trans h, fun h => ha.trans h⟩

lemma exists_mem_blocks (S : Finset (ι → ℤˣ)) (a : ι) : ∃ B ∈ blocks S, a ∈ B := by
  classical
  exact ⟨_, mem_blocks.mpr ⟨a, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ a, linked_refl S a⟩⟩

lemma eq_of_mem_blocks {S : Finset (ι → ℤˣ)} {B B' : Finset ι} (hB : B ∈ blocks S)
    (hB' : B' ∈ blocks S) {a : ι} (ha : a ∈ B) (ha' : a ∈ B') : B = B' := by
  ext b
  rw [mem_block_iff hB ha, mem_block_iff hB' ha']

lemma nonempty_of_mem_blocks {S : Finset (ι → ℤˣ)} {B : Finset ι} (hB : B ∈ blocks S) :
    B.Nonempty := by
  classical
  obtain ⟨a, rfl⟩ := mem_blocks.mp hB
  exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, linked_refl S a⟩⟩

open Classical in
lemma filter_linked_eq_of_mem_blocks {S : Finset (ι → ℤˣ)} {B : Finset ι} (hB : B ∈ blocks S)
    {a : ι} (ha : a ∈ B) : (univ.filter fun b => Linked S a b) = B := by
  ext b
  rw [Finset.mem_filter, mem_block_iff hB ha]
  exact and_iff_right (Finset.mem_univ b)

lemma blocks_hull {S : Finset (ι → ℤˣ)} (hS : S.Nonempty) : blocks (hull S) = blocks S := by
  unfold blocks
  refine Finset.image_congr fun a _ => ?_
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, linked_hull_iff hS]

lemma eqCount_hull {S : Finset (ι → ℤˣ)} (hS : S.Nonempty) : eqCount (hull S) = eqCount S := by
  rw [eqCount, eqCount, blocks_hull hS]

lemma eqIdx_hull {S : Finset (ι → ℤˣ)} (hS : S.Nonempty) : eqIdx (hull S) = eqIdx S := by
  ext a
  simp only [eqIdx, Finset.mem_filter, Finset.mem_univ, true_and, linked_hull_iff hS]

lemma eqCount_add_card_blocks (S : Finset (ι → ℤˣ)) :
    eqCount S + (blocks S).card = Fintype.card ι := by
  have h : (blocks S).card ≤ Fintype.card ι := by
    unfold blocks
    exact Finset.card_image_le.trans_eq Finset.card_univ
  unfold eqCount
  omega

lemma sum_card_blocks (S : Finset (ι → ℤˣ)) : ∑ B ∈ blocks S, B.card = Fintype.card ι := by
  classical
  rw [← Finset.card_univ,
    Finset.card_eq_sum_card_image (fun a => univ.filter fun b => Linked S a b)]
  refine Finset.sum_congr rfl fun B hB => ?_
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ha => filter_linked_eq_of_mem_blocks hB ha, fun h => ?_⟩
  rw [← h]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, linked_refl S a⟩

lemma eqCount_eq_sum (S : Finset (ι → ℤˣ)) :
    eqCount S = ∑ B ∈ blocks S, (B.card - 1) := by
  rw [Finset.sum_tsub_distrib _ fun B hB => Finset.card_pos.mpr (nonempty_of_mem_blocks hB),
    sum_card_blocks, ← Finset.card_eq_sum_ones]
  rfl

lemma mem_eqIdx {S : Finset (ι → ℤˣ)} {a : ι} : a ∈ eqIdx S ↔ ∃ b, b ≠ a ∧ Linked S a b := by
  unfold eqIdx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma card_hull {S : Finset (ι → ℤˣ)} (hS : S.Nonempty) : (hull S).card = 2 ^ (blocks S).card := by
  classical
  obtain ⟨x₀, hx₀⟩ := hS
  have hblk : ∀ a, (univ.filter fun b => Linked S a b) ∈ blocks S := fun a =>
    mem_blocks.mpr ⟨a, rfl⟩
  have hc : ∀ B : {B // B ∈ blocks S}, ∃ c, c ∈ B.1 := fun B => nonempty_of_mem_blocks B.2
  choose c hc using hc
  have hcb : ∀ a, Linked S a (c ⟨_, hblk a⟩) := fun a => (Finset.mem_filter.mp (hc ⟨_, hblk a⟩)).2
  have hbc : ∀ B : {B // B ∈ blocks S}, (⟨_, hblk (c B)⟩ : {B // B ∈ blocks S}) = B := fun B =>
    Subtype.ext (filter_linked_eq_of_mem_blocks B.2 (hc B))
  have hlink : ∀ a b, Linked S a b →
      (⟨_, hblk a⟩ : {B // B ∈ blocks S}) = ⟨_, hblk b⟩ := fun a b hab => by
    refine Subtype.ext (Finset.ext fun d => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hab.symm.trans, hab.trans⟩
  let e : {z // z ∈ hull S} ≃ ({B // B ∈ blocks S} → ℤˣ) :=
    { toFun := fun z B => z.1 (c B) * x₀ (c B)
      invFun := fun g => ⟨fun a => g ⟨_, hblk a⟩ * x₀ a,
        (mem_hull_iff_of_mem hx₀).mpr fun a b hab => by
          simp only [hlink a b hab, mul_assoc, Int.units_mul_self, mul_one]⟩
      left_inv := fun z => Subtype.ext <| funext fun a => by
        have h := (mem_hull_iff_of_mem hx₀).mp z.2 _ _ (hcb a)
        dsimp only
        rw [← h, mul_assoc, Int.units_mul_self, mul_one]
      right_inv := fun g => funext fun B => by
        simp only [hbc B, mul_assoc, Int.units_mul_self, mul_one] }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_units_int,
    Fintype.card_coe]

lemma card_hull_mul {S : Finset (ι → ℤˣ)} (hS : S.Nonempty) :
    (hull S).card * 2 ^ eqCount S = 2 ^ Fintype.card ι := by
  rw [card_hull hS, ← pow_add, add_comm, eqCount_add_card_blocks]

lemma flipSet_mem_hull {S : Finset (ι → ℤˣ)} {B : Finset ι} (hB : B ∈ blocks S)
    {x : ι → ℤˣ} (hx : x ∈ hull S) : flipSet B x ∈ hull S := by
  rw [mem_hull] at hx ⊢
  intro a b hab y hy
  have hiff : a ∈ B ↔ b ∈ B :=
    ⟨fun ha => (mem_block_iff hB ha).mpr hab, fun hb => (mem_block_iff hB hb).mpr hab.symm⟩
  unfold flipSet
  by_cases ha : a ∈ B
  · rw [ite_eq_left ha, ite_eq_left (hiff.mp ha), neg_mul_neg]
    exact hx a b hab y hy
  · rw [ite_eq_right ha, ite_eq_right (mt hiff.mpr ha)]
    exact hx a b hab y hy

lemma flip_mem_hull_iff {S : Finset (ι → ℤˣ)} (hS : S.Nonempty) {j : ι} (hj : j ∉ eqIdx S)
    {x : ι → ℤˣ} : flip j x ∈ hull S ↔ x ∈ hull S := by
  obtain ⟨x₀, hx₀⟩ := hS
  rw [mem_hull_iff_of_mem hx₀, mem_hull_iff_of_mem hx₀]
  refine forall₂_congr fun a b => imp_congr_right fun hab => ?_
  rcases eq_or_ne a b with rfl | hne
  · exact iff_of_true rfl rfl
  have ha : a ≠ j := by
    rintro rfl
    exact hj (mem_eqIdx.mpr ⟨b, hne.symm, hab⟩)
  have hb : b ≠ j := by
    rintro rfl
    exact hj (mem_eqIdx.mpr ⟨a, hne, hab.symm⟩)
  rw [flip, Function.update_of_ne ha, Function.update_of_ne hb]

/-! ### Maximizers -/

/-- `f` has degree at most `d` and the maximal number `R_d` of relevant variables. -/
def IsMax (d : ℕ) (f : (ι → ℤˣ) → ℤˣ) : Prop :=
  DegLE (toReal f) d ∧ (relSet f).card = R d

/-- The situation at the first degree `d = k + 1` where the formula fails:
`R_j + 2 = 3 · 2^{j-1}` for `1 ≤ j ≤ k` and `R_d ≥ 3 · 2^k - 1`. -/
structure Setting (k : ℕ) : Prop where
  one_le : 1 ≤ k
  formula : ∀ j, 1 ≤ j → j ≤ k → R j + 2 = 3 * 2 ^ (j - 1)
  bad : 3 * 2 ^ k ≤ R (k + 1) + 1

end MaximalRelevantVariables
