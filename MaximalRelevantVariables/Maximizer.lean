module

public import MaximalRelevantVariables.Selector

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# Count maximizers

A Boolean function of degree at most `d` with `R_d` relevant variables (a count maximizer) has
every local degree equal to `d`, and all its nonzero Fourier masks have the parity of `d`
(Part II, page 6, and Part III, page 14):

* substituting the product `u v` of two fresh signs for a variable of smaller local degree keeps
  the degree at most `d` and adds a relevant variable;
* `u^d f(u x)` keeps the degree at most `d`, keeps every old variable, and makes the fresh sign `u`
  relevant unless `f(-x) = (-1)^d f(x)`.
-/

open Finset

namespace MaximalRelevantVariables

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Substituting a product of two fresh signs -/

/-- Replace the coordinate `y` by the product of two fresh signs. -/
def prodSub (y : ι) (w : ι ⊕ Fin 2 → ℤˣ) : ι → ℤˣ :=
  fun i => if i = y then w (Sum.inr 0) * w (Sum.inr 1) else w (Sum.inl i)

/-- The mask of a character after the substitution. -/
def prodMask (y : ι) (S : Finset ι) : Finset (ι ⊕ Fin 2) :=
  if y ∈ S then insert (Sum.inr 0) (insert (Sum.inr 1) ((S.erase y).map Function.Embedding.inl))
  else S.map Function.Embedding.inl

lemma chi_prodSub (y : ι) (S : Finset ι) (w : ι ⊕ Fin 2 → ℤˣ) :
    chi S (prodSub y w) = chi (prodMask y S) w := by
  unfold prodMask
  split_ifs with hy
  · rw [chi_eq_mul_erase hy]
    have h1 : (Sum.inr 0 : ι ⊕ Fin 2) ∉
        insert (Sum.inr 1) ((S.erase y).map Function.Embedding.inl) := by
      simp
    have h2 : (Sum.inr 1 : ι ⊕ Fin 2) ∉ (S.erase y).map Function.Embedding.inl := by simp
    rw [show chi (insert (Sum.inr 0)
          (insert (Sum.inr 1) ((S.erase y).map Function.Embedding.inl))) w =
        sgn (w (Sum.inr 0)) * (sgn (w (Sum.inr 1)) *
          chi ((S.erase y).map Function.Embedding.inl) w) by
      rw [chi, Finset.prod_insert h1, Finset.prod_insert h2]
      rfl]
    rw [← chi_comp_embedding]
    have hrest : chi (S.erase y) (prodSub y w) =
        chi (S.erase y) (fun i => w (Function.Embedding.inl i)) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      simp [prodSub, Finset.ne_of_mem_erase hi]
    rw [hrest]
    simp only [prodSub, ite_true, sgn_mul]
    ring
  · rw [chi, chi, Finset.prod_map]
    refine Finset.prod_congr rfl fun i hi => ?_
    have : i ≠ y := fun h => hy (h ▸ hi)
    simp [prodSub, this]

lemma card_prodMask (y : ι) (S : Finset ι) :
    (prodMask y S).card = if y ∈ S then S.card + 1 else S.card := by
  unfold prodMask
  split_ifs with hy
  · rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
      Finset.card_map, Finset.card_erase_of_mem hy]
    have : 1 ≤ S.card := Finset.card_pos.mpr ⟨y, hy⟩
    omega
  · rw [Finset.card_map]

/-- Substituting `u v` for a variable of local degree below `d` keeps degree at most `d`. -/
lemma degLE_prodSub {f : (ι → ℤˣ) → ℤˣ} {d : ℕ} (hf : DegLE (toReal f) d) {y : ι}
    (hy : localDeg (toReal f) y < d) :
    DegLE (toReal (fun w => f (prodSub y w))) d := by
  have hexp : ∀ w, toReal (fun w => f (prodSub y w)) w =
      ∑ S : Finset ι, fourier (toReal f) S * chi (prodMask y S) w := by
    intro w
    rw [show toReal (fun w => f (prodSub y w)) w = toReal f (prodSub y w) from rfl,
      fourier_expansion (toReal f)]
    simp_rw [chi_prodSub]
  refine DegLE.congr ?_ (fun w => (hexp w).symm)
  refine DegLE.sum fun S _ => ?_
  by_cases hS : fourier (toReal f) S = 0
  · exact (degLE_zero_fun _).congr fun w => by rw [hS, zero_mul]
  · have hcard : (prodMask y S).card ≤ d := by
      rw [card_prodMask]
      split_ifs with hyS
      · have := le_localDeg hyS hS
        omega
      · by_contra h
        exact hS (hf S (by omega))
    exact ((degLE_chi _).mono hcard).const_mul _

/-- The point carrying `x` on the old coordinates and `(a, b)` on the fresh ones. -/
def prodPoint (x : ι → ℤˣ) (a b : ℤˣ) : ι ⊕ Fin 2 → ℤˣ :=
  Sum.elim x (fun j => if j = 0 then a else b)

lemma prodSub_prodPoint (y : ι) (x : ι → ℤˣ) :
    prodSub y (prodPoint x (x y) 1) = x := by
  funext i
  by_cases h : i = y
  · subst h
    simp [prodSub, prodPoint]
  · simp [prodSub, prodPoint, h]

lemma isRel_prodSub_old {f : (ι → ℤˣ) → ℤˣ} {y i : ι} (hiy : i ≠ y) (hi : IsRel f i) :
    IsRel (fun w => f (prodSub y w)) (Sum.inl i) := by
  obtain ⟨x, hx⟩ := hi
  refine ⟨prodPoint x (x y) 1, ?_⟩
  have h1 : prodSub y (Function.update (prodPoint x (x y) 1) (Sum.inl i)
      (-prodPoint x (x y) 1 (Sum.inl i))) = Function.update x i (-x i) := by
    funext j
    by_cases hj : j = y
    · subst hj
      simp [prodSub, prodPoint, Function.update_of_ne hiy.symm]
    · by_cases hji : j = i
      · subst hji
        simp [prodSub, prodPoint, hj]
      · simp [prodSub, prodPoint, hj, hji]
  simp only
  rw [h1, prodSub_prodPoint]
  exact hx

lemma isRel_prodSub_fresh {f : (ι → ℤˣ) → ℤˣ} {y : ι} (hy : IsRel f y) (j : Fin 2) :
    IsRel (fun w => f (prodSub y w)) (Sum.inr j) := by
  obtain ⟨x, hx⟩ := hy
  fin_cases j
  · refine ⟨prodPoint x (x y) 1, ?_⟩
    have h1 : prodSub y (Function.update (prodPoint x (x y) 1) (Sum.inr 0)
        (-prodPoint x (x y) 1 (Sum.inr 0))) = Function.update x y (-x y) := by
      funext i
      by_cases hi : i = y
      · subst hi
        simp [prodSub, prodPoint]
      · simp [prodSub, prodPoint, hi]
    simp only [Fin.zero_eta]
    rw [h1, prodSub_prodPoint]
    exact hx
  · refine ⟨prodPoint x 1 (x y), ?_⟩
    have h0 : prodSub y (prodPoint x 1 (x y)) = x := by
      funext i
      by_cases hi : i = y
      · subst hi
        simp [prodSub, prodPoint]
      · simp [prodSub, prodPoint, hi]
    have h1 : prodSub y (Function.update (prodPoint x 1 (x y)) (Sum.inr 1)
        (-prodPoint x 1 (x y) (Sum.inr 1))) = Function.update x y (-x y) := by
      funext i
      by_cases hi : i = y
      · subst hi
        simp [prodSub, prodPoint]
      · simp [prodSub, prodPoint, hi]
    simp only [Fin.mk_one]
    rw [h1, h0]
    exact hx

/-- **Count maximizers have every local degree `d`.** -/
theorem localDeg_eq_of_maximizer {f : (ι → ℤˣ) → ℤˣ} {d : ℕ} (hf : DegLE (toReal f) d)
    (hmax : (relSet f).card = R d) {y : ι} (hy : y ∈ relSet f) :
    localDeg (toReal f) y = d := by
  by_contra hne
  have hlt : localDeg (toReal f) y < d := lt_of_le_of_ne (localDeg_le_of_degLE hf y) hne
  set g := fun w => f (prodSub y w)
  have hdeg := degLE_prodSub hf hlt
  have hsub : ((relSet f).erase y).map Function.Embedding.inl ∪
      {Sum.inr 0, Sum.inr 1} ⊆ relSet g := by
    intro v hv
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_erase, Function.Embedding.inl_apply,
      Finset.mem_insert, Finset.mem_singleton] at hv
    rw [mem_relSet]
    rcases hv with ⟨i, ⟨hiy, hi⟩, rfl⟩ | rfl | rfl
    · exact isRel_prodSub_old hiy (mem_relSet.mp hi)
    · exact isRel_prodSub_fresh (mem_relSet.mp hy) 0
    · exact isRel_prodSub_fresh (mem_relSet.mp hy) 1
  have hdisj : Disjoint (((relSet f).erase y).map Function.Embedding.inl)
      ({Sum.inr 0, Sum.inr 1} : Finset (ι ⊕ Fin 2)) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_map, Function.Embedding.inl_apply] at hv
    obtain ⟨i, _, rfl⟩ := hv
    simp at hv'
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_erase_of_mem hy] at hcard
  have h2 : ({Sum.inr 0, Sum.inr 1} : Finset (ι ⊕ Fin 2)).card = 2 := by simp
  rw [h2] at hcard
  have hR := card_relSet_le_R g hdeg
  have hpos : 1 ≤ (relSet f).card := Finset.card_pos.mpr ⟨y, hy⟩
  omega

/-! ### Parity -/

/-- `u^d f(u x)` on the old coordinates and a fresh sign `u`. -/
def parityFun (d : ℕ) (f : (ι → ℤˣ) → ℤˣ) (w : ι ⊕ Unit → ℤˣ) : ℤˣ :=
  w (Sum.inr ()) ^ d * f (fun i => w (Sum.inr ()) * w (Sum.inl i))

/-- The mask of a character in `u^d f(u x)`. -/
def parityMask (d : ℕ) (S : Finset ι) : Finset (ι ⊕ Unit) :=
  if (d + S.card) % 2 = 1 then insert (Sum.inr ()) (S.map Function.Embedding.inl)
  else S.map Function.Embedding.inl

lemma sgn_pow (u : ℤˣ) (m : ℕ) : sgn u ^ m = if m % 2 = 1 then sgn u else 1 := by
  rcases sgn_eq_one_or u with h | h <;> rw [h]
  · simp
  · rcases Nat.even_or_odd m with he | ho
    · rw [he.neg_one_pow, ite_eq_right (by rw [Nat.even_iff.mp he]; norm_num)]
    · rw [ho.neg_one_pow, ite_eq_left (Nat.odd_iff.mp ho)]

lemma toReal_parityFun (d : ℕ) (f : (ι → ℤˣ) → ℤˣ) (w : ι ⊕ Unit → ℤˣ) :
    toReal (parityFun d f) w =
      ∑ S : Finset ι, fourier (toReal f) S * chi (parityMask d S) w := by
  have hu : ∀ S : Finset ι, chi S (fun i => w (Sum.inr ()) * w (Sum.inl i)) =
      sgn (w (Sum.inr ())) ^ S.card * chi (S.map Function.Embedding.inl) w := by
    intro S
    rw [chi, chi, Finset.prod_map]
    simp only [sgn_mul, Finset.prod_mul_distrib, Finset.prod_const, Function.Embedding.inl_apply]
  simp only [toReal, parityFun, sgn_mul]
  rw [show sgn (f fun i => w (Sum.inr ()) * w (Sum.inl i)) =
      toReal f (fun i => w (Sum.inr ()) * w (Sum.inl i)) from rfl, fourier_expansion (toReal f)]
  rw [show (sgn (w (Sum.inr ()) ^ d)) = sgn (w (Sum.inr ())) ^ d by
    simp [sgn]]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [hu, parityMask]
  have hz : (Sum.inr () : ι ⊕ Unit) ∉ S.map Function.Embedding.inl := by simp
  split_ifs with h
  · rw [show chi (insert (Sum.inr ()) (S.map Function.Embedding.inl)) w =
        sgn (w (Sum.inr ())) * chi (S.map Function.Embedding.inl) w by
      rw [chi, Finset.prod_insert hz]
      rfl]
    have := sgn_pow (w (Sum.inr ())) (d + S.card)
    rw [ite_eq_left h] at this
    calc sgn (w (Sum.inr ())) ^ d * (fourier (toReal f) S *
          (sgn (w (Sum.inr ())) ^ S.card * chi (S.map Function.Embedding.inl) w))
        = fourier (toReal f) S * (sgn (w (Sum.inr ())) ^ (d + S.card) *
            chi (S.map Function.Embedding.inl) w) := by rw [pow_add]; ring
      _ = fourier (toReal f) S * (sgn (w (Sum.inr ())) * chi (S.map Function.Embedding.inl) w) := by
          rw [this]
  · have := sgn_pow (w (Sum.inr ())) (d + S.card)
    rw [ite_eq_right h] at this
    rw [show sgn (w (Sum.inr ())) ^ d * (fourier (toReal f) S *
        (sgn (w (Sum.inr ())) ^ S.card * chi (S.map Function.Embedding.inl) w)) =
        fourier (toReal f) S * (sgn (w (Sum.inr ())) ^ (d + S.card) *
          chi (S.map Function.Embedding.inl) w) by rw [pow_add]; ring, this, one_mul]

lemma mem_parityMask_inl (d : ℕ) (S : Finset ι) (i : ι) :
    (Sum.inl i : ι ⊕ Unit) ∈ parityMask d S ↔ i ∈ S := by
  unfold parityMask
  split_ifs <;> simp

lemma parityMask_injective (d : ℕ) {S S' : Finset ι} (h : parityMask d S = parityMask d S') :
    S = S' := by
  ext i
  rw [← mem_parityMask_inl d S i, ← mem_parityMask_inl d S' i, h]

lemma degLE_parityFun {f : (ι → ℤˣ) → ℤˣ} {d : ℕ} (hf : DegLE (toReal f) d) :
    DegLE (toReal (parityFun d f)) d := by
  refine DegLE.congr ?_ (fun w => (toReal_parityFun d f w).symm)
  refine DegLE.sum fun S _ => ?_
  by_cases hS : fourier (toReal f) S = 0
  · exact (degLE_zero_fun _).congr fun w => by rw [hS, zero_mul]
  · have hSd : S.card ≤ d := by
      by_contra h
      exact hS (hf S (by omega))
    have hcard : (parityMask d S).card ≤ d := by
      unfold parityMask
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]
        have : S.card ≠ d := by
          intro he
          rw [he] at h
          omega
        omega
      · rw [Finset.card_map]
        exact hSd
    exact ((degLE_chi _).mono hcard).const_mul _

/-- The point with old coordinates `x` and fresh sign `1`. -/
def parityPoint (x : ι → ℤˣ) : ι ⊕ Unit → ℤˣ := Sum.elim x (fun _ => 1)

lemma isRel_parityFun_old {f : (ι → ℤˣ) → ℤˣ} {d : ℕ} {i : ι} (hi : IsRel f i) :
    IsRel (parityFun d f) (Sum.inl i) := by
  obtain ⟨x, hx⟩ := hi
  refine ⟨parityPoint x, ?_⟩
  have h0 : (fun j => parityPoint x (Sum.inr ()) * parityPoint x (Sum.inl j)) = x := by
    funext j
    simp [parityPoint]
  have h1 : (fun j => Function.update (parityPoint x) (Sum.inl i) (-parityPoint x (Sum.inl i))
      (Sum.inr ()) * Function.update (parityPoint x) (Sum.inl i) (-parityPoint x (Sum.inl i))
        (Sum.inl j)) = Function.update x i (-x i) := by
    funext j
    rw [Function.update_of_ne (show (Sum.inr () : ι ⊕ Unit) ≠ Sum.inl i by simp)]
    by_cases hj : j = i
    · subst hj
      simp [parityPoint]
    · rw [Function.update_of_ne (show (Sum.inl j : ι ⊕ Unit) ≠ Sum.inl i by simpa using hj),
        Function.update_of_ne hj]
      simp [parityPoint]
  have hu1 : Function.update (parityPoint x) (Sum.inl i) (-parityPoint x (Sum.inl i))
      (Sum.inr ()) = 1 := by
    rw [Function.update_of_ne (show (Sum.inr () : ι ⊕ Unit) ≠ Sum.inl i by simp)]
    simp [parityPoint]
  simp only [parityFun]
  rw [h1, h0, hu1]
  simp only [parityPoint, Sum.elim_inr, one_pow, one_mul]
  exact hx

/-- **Count maximizers have parity.** Every nonzero Fourier mask has the parity of `d`. -/
theorem parity_of_maximizer {f : (ι → ℤˣ) → ℤˣ} {d : ℕ} (hf : DegLE (toReal f) d)
    (hmax : (relSet f).card = R d) {S : Finset ι} (hS : fourier (toReal f) S ≠ 0) :
    S.card % 2 = d % 2 := by
  by_contra hpar
  have hodd : (d + S.card) % 2 = 1 := by omega
  set g := parityFun d f
  have hdeg := degLE_parityFun (d := d) hf
  -- the fresh sign is relevant
  have hu : Sum.inr () ∈ relSet g := by
    apply mem_relSet_of_fourier (T := parityMask d S)
    · rw [fourier_eq_sum_of_eq univ _ _ (toReal_parityFun d f), Finset.sum_eq_single S]
      · exact hS
      · intro S' hS' hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS'
        exfalso
        exact hne (parityMask_injective d hS')
      · simp
    · simp [parityMask, hodd]
  have hsub : (relSet f).map Function.Embedding.inl ∪ {Sum.inr ()} ⊆ relSet g := by
    intro v hv
    simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.inl_apply,
      Finset.mem_singleton] at hv
    rcases hv with ⟨i, hi, rfl⟩ | rfl
    · exact mem_relSet.mpr (isRel_parityFun_old (mem_relSet.mp hi))
    · exact hu
  have hdisj : Disjoint ((relSet f).map Function.Embedding.inl)
      ({Sum.inr ()} : Finset (ι ⊕ Unit)) := by
    simp
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_singleton] at hcard
  have hR := card_relSet_le_R g hdeg
  omega

end MaximalRelevantVariables
