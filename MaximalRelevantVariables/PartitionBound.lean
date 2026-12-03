module

public import MaximalRelevantVariables.Cube
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The partition bound

If the cube is partitioned into `m` nonempty sets, each given by equations `x_a x_b = ±1`, then
the equations use at most `2(m - 1)` indices.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MaximalRelevantVariables

open Finset

namespace PartitionBound

open Module Submodule

section Field

variable (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V]

def constDual (A : Set V) : Submodule K (Dual K V) where
  carrier := {ℓ | ∀ x ∈ A, ∀ y ∈ A, ℓ x = ℓ y}
  add_mem' {ℓ ℓ'} h h' x hx y hy := by simp [h x hx y hy, h' x hx y hy]
  zero_mem' := by simp
  smul_mem' c ℓ h x hx y hy := by simp [h x hx y hy]

def IsCutOut (A : Set V) : Prop :=
  ∀ a ∈ A, ∀ v, (∀ ℓ ∈ constDual K A, ℓ v = ℓ a) → v ∈ A

variable {K}

def IsSaturated (L : Submodule K (Dual K V)) (S : Set V) : Prop :=
  ∀ v w, (∀ ℓ ∈ L, ℓ v = ℓ w) → v ∈ S → w ∈ S

lemma constDual_anti {A B : Set V} (h : A ⊆ B) : constDual K B ≤ constDual K A :=
  fun _ hℓ x hx y hy => hℓ x (h hx) y (h hy)

lemma IsCutOut.mem_of_apply_eq {A : Set V} (hA : IsCutOut K A) {L : Submodule K (Dual K V)}
    (hL : constDual K A ≤ L) {v w : V} (hvw : ∀ ℓ ∈ L, ℓ v = ℓ w) (hw : w ∈ A) : v ∈ A :=
  hA w hw v fun ℓ hℓ => hvw ℓ (hL hℓ)

lemma exists_apply_eq_of_notMem [FiniteDimensional K V] {L : Submodule K (Dual K V)}
    {β : Dual K V} (hβ : β ∉ L) {S : Set V} (hS : S.Nonempty) (hL : IsSaturated L S) (c : K) :
    ∃ v ∈ S, β v = c := by
  obtain ⟨u, hu, hβu⟩ : ∃ u, (∀ ℓ ∈ L, ℓ u = 0) ∧ β u ≠ 0 := by
    by_contra! h
    apply hβ
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := L)]
    exact (mem_dualAnnihilator _).2 fun w hw => h w ((mem_dualCoannihilator _).1 hw)
  obtain ⟨s, hs⟩ := hS
  refine ⟨s + ((c - β s) / β u) • u, hL s _ (fun ℓ hℓ => ?_) hs, ?_⟩
  · simp [hu ℓ hℓ]
  · simp [hβu]

theorem finrank_sup_add_one_le [FiniteDimensional K V] {κ : Type*} (J : Finset κ)
    (A : κ → Set V) (L : Submodule K (Dual K V)) (S : Set V) (hS : S.Nonempty)
    (hL : IsSaturated L S) (hA : ∀ j ∈ J, (A j).Nonempty ∧ IsCutOut K (A j))
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (A i) (A j))
    (hcov : ∀ v, v ∈ S ↔ ∃ j ∈ J, v ∈ A j) :
    finrank K ↥(L ⊔ J.sup fun j => constDual K (A j)) + 1 ≤ finrank K L + #J := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, #J = n := ⟨_, rfl⟩
  rw [hn]
  induction n using Nat.strong_induction_on generalizing J A L S with
  | _ n ih =>
    by_cases hle : ∀ j ∈ J, constDual K (A j) ≤ L
    · rw [sup_eq_left.2 (Finset.sup_le hle)]
      obtain ⟨s, hs⟩ := hS
      obtain ⟨j, hj, -⟩ := (hcov s).1 hs
      have := Finset.card_pos.2 ⟨j, hj⟩
      omega
    push Not at hle
    obtain ⟨j₀, hj₀, hj₀L⟩ := hle
    obtain ⟨β, hβ, hβL⟩ := IsConcreteLE.not_le_iff_exists.1 hj₀L
    obtain ⟨a₀, ha₀⟩ := (hA j₀ hj₀).1
    set c := β a₀ + 1 with hc
    set L' := L ⊔ K ∙ β
    set A' : κ → Set V := fun j => {v | v ∈ A j ∧ β v = c}
    set J' := J.filter fun j => (A' j).Nonempty with hJ'
    set X := L' ⊔ J'.sup fun j => constDual K (A' j)
    set J'' := J.filter fun j => ¬ (A' j).Nonempty
    have hβL' : β ∈ L' := mem_sup_right (mem_span_singleton_self β)
    have hLL' : L ≤ L' := le_sup_left
    have hL'X : L' ≤ X := le_sup_left
    have hAA' : ∀ j, A' j ⊆ A j := fun j v hv => hv.1
    have hJ'X : ∀ j ∈ J', constDual K (A j) ≤ X := fun j hj =>
      (constDual_anti (hAA' j)).trans
        ((Finset.le_sup (f := fun j => constDual K (A' j)) hj).trans le_sup_right)
    have hj₀J' : ¬ (A' j₀).Nonempty := by
      rintro ⟨v, hv, hβv⟩
      have h := (hβ v hv a₀ ha₀).symm.trans hβv
      simp [hc] at h
    have hS' : {v | v ∈ S ∧ β v = c}.Nonempty := exists_apply_eq_of_notMem hβL hS hL c
    have hsat' : IsSaturated L' {v | v ∈ S ∧ β v = c} := fun v w hvw hv =>
      ⟨hL v w (fun ℓ hℓ => hvw ℓ (hLL' hℓ)) hv.1, (hvw β hβL').symm.trans hv.2⟩
    have hA'cut : ∀ j ∈ J', (A' j).Nonempty ∧ IsCutOut K (A' j) := by
      intro j hj
      rw [hJ', mem_filter] at hj
      refine ⟨hj.2, fun a ha v hv =>
        ⟨(hA j hj.1).2 a ha.1 v fun ℓ hℓ => hv ℓ (constDual_anti (hAA' j) hℓ), ?_⟩⟩
      have hβj : β ∈ constDual K (A' j) := fun x hx y hy => hx.2.trans hy.2.symm
      exact (hv β hβj).trans ha.2
    have hdisj' : ∀ i ∈ J', ∀ j ∈ J', i ≠ j → Disjoint (A' i) (A' j) := fun i hi j hj hij =>
      (hdisj i (mem_filter.1 hi).1 j (mem_filter.1 hj).1 hij).mono (hAA' i) (hAA' j)
    have hcov' : ∀ v, v ∈ {v | v ∈ S ∧ β v = c} ↔ ∃ j ∈ J', v ∈ A' j := by
      intro v
      constructor
      · rintro ⟨hv, hβv⟩
        obtain ⟨j, hj, hvj⟩ := (hcov v).1 hv
        exact ⟨j, mem_filter.2 ⟨hj, v, hvj, hβv⟩, hvj, hβv⟩
      · rintro ⟨j, hj, hvj, hβv⟩
        exact ⟨(hcov v).2 ⟨j, (mem_filter.1 hj).1, hvj⟩, hβv⟩
    have hcard : #J' + #J'' = n := hn ▸ card_filter_add_card_filter_not _
    have hJ'pos : 0 < #J' := by
      obtain ⟨v, hv, hβv⟩ := hS'
      obtain ⟨j, hj, hvj⟩ := (hcov v).1 hv
      exact card_pos.2 ⟨j, mem_filter.2 ⟨hj, v, hvj, hβv⟩⟩
    have hJ'lt : #J' < n := hn ▸ card_lt_card (filter_ssubset.2 ⟨j₀, hj₀, hj₀J'⟩)
    have h1 : finrank K X + 1 ≤ finrank K L' + #J' :=
      ih #J' hJ'lt J' A' L' _ hS' hsat' hA'cut hdisj' hcov' rfl
    have h2 : finrank K L' ≤ finrank K L + 1 := by
      have hβ0 : β ≠ 0 := fun h => hβL (h ▸ L.zero_mem)
      calc finrank K L' ≤ finrank K L + finrank K (K ∙ β) :=
            finrank_add_le_finrank_add_finrank _ _
        _ = finrank K L + 1 := by rw [finrank_span_singleton hβ0]
    have hS'' : {v | v ∈ S ∧ ∀ j ∈ J', v ∉ A j}.Nonempty := by
      refine ⟨a₀, (hcov a₀).2 ⟨j₀, hj₀, ha₀⟩, fun j hj ha => ?_⟩
      have hne : j₀ ≠ j := by
        rintro rfl
        exact hj₀J' (mem_filter.1 hj).2
      exact Set.disjoint_left.1 (hdisj j₀ hj₀ j (mem_filter.1 hj).1 hne) ha₀ ha
    have hsat'' : IsSaturated X {v | v ∈ S ∧ ∀ j ∈ J', v ∉ A j} := by
      rintro v w hvw ⟨hv, hvA⟩
      refine ⟨hL v w (fun ℓ hℓ => hvw ℓ (hL'X (hLL' hℓ))) hv, fun j hj hw => hvA j hj ?_⟩
      exact (hA j (mem_filter.1 hj).1).2.mem_of_apply_eq (hJ'X j hj) hvw hw
    have hA'' : ∀ j ∈ J'', (A j).Nonempty ∧ IsCutOut K (A j) := fun j hj =>
      hA j (mem_filter.1 hj).1
    have hdisj'' : ∀ i ∈ J'', ∀ j ∈ J'', i ≠ j → Disjoint (A i) (A j) := fun i hi j hj =>
      hdisj i (mem_filter.1 hi).1 j (mem_filter.1 hj).1
    have hcov'' : ∀ v, v ∈ {v | v ∈ S ∧ ∀ j ∈ J', v ∉ A j} ↔ ∃ j ∈ J'', v ∈ A j := by
      intro v
      constructor
      · rintro ⟨hv, hvA⟩
        obtain ⟨j, hj, hvj⟩ := (hcov v).1 hv
        exact ⟨j, mem_filter.2 ⟨hj, fun hne => hvA j (mem_filter.2 ⟨hj, hne⟩) hvj⟩, hvj⟩
      · rintro ⟨j, hj, hvj⟩
        refine ⟨(hcov v).2 ⟨j, (mem_filter.1 hj).1, hvj⟩, fun i hi hvi => ?_⟩
        have hne : i ≠ j := by
          rintro rfl
          exact (mem_filter.1 hj).2 (mem_filter.1 hi).2
        exact Set.disjoint_left.1 (hdisj i (mem_filter.1 hi).1 j (mem_filter.1 hj).1 hne) hvi hvj
    have h3 := ih #J'' (by omega) J'' A X _ hS'' hsat'' hA'' hdisj'' hcov'' rfl
    have h4 : finrank K ↥(L ⊔ J.sup fun j => constDual K (A j)) ≤
        finrank K ↥(X ⊔ J''.sup fun j => constDual K (A j)) := by
      apply Submodule.finrank_mono
      refine sup_le (hLL'.trans (hL'X.trans le_sup_left)) (Finset.sup_le fun j hj => ?_)
      by_cases hj' : (A' j).Nonempty
      · exact (hJ'X j (mem_filter.2 ⟨hj, hj'⟩)).trans le_sup_left
      · exact (Finset.le_sup (f := fun j => constDual K (A j)) (mem_filter.2 ⟨hj, hj'⟩)).trans
          le_sup_right
    omega

lemma card_le_two_mul_finrank {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Submodule K (Dual K (ι → K))) (Z : Finset ι)
    (hZ : ∀ a ∈ Z, ∃ b, b ≠ a ∧ ((LinearMap.proj a : Dual K (ι → K)) - LinearMap.proj b) ∈ W) :
    #Z ≤ 2 * finrank K W := by
  classical
  let s : Setoid ι :=
    { r := fun a b => ((LinearMap.proj a : Dual K (ι → K)) - LinearMap.proj b) ∈ W
      iseqv := ⟨fun a => by simp, fun h => by simpa using W.neg_mem h,
        fun h h' => by simpa using W.add_mem h h'⟩ }
  let r : ι → ι := fun a => (Quotient.mk s a).out
  have hr (a : ι) : s (r a) a := Quotient.mk_out a
  have hr' {a b : ι} (h : s a b) : r a = r b := congrArg Quotient.out (Quotient.sound h)
  set N := univ.filter fun a => r a ≠ a
  have hli : LinearIndependent K
      fun a : N => ((LinearMap.proj a.1 : Dual K (ι → K)) - LinearMap.proj (r a.1)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    have hne : ∀ b : N, r b.1 ≠ a.1 := by
      intro b hb
      have := (mem_filter.1 a.2).2
      rw [← hb, hr' (hr b.1)] at this
      exact this rfl
    have h := LinearMap.congr_fun hg (Pi.single a.1 1)
    simpa [Pi.single_apply, hne] using h
  have h1 : #N ≤ finrank K W := by
    rw [← Fintype.card_coe N, ← finrank_span_eq_card hli]
    apply Submodule.finrank_mono
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    simpa using W.neg_mem (hr a.1)
  have h2 : Z ⊆ N ∪ N.image r := by
    intro a ha
    by_cases h : r a = a
    · obtain ⟨b, hba, hab⟩ := hZ a ha
      have hrb : r b = a := (hr' hab).symm.trans h
      refine mem_union_right _ (mem_image.2 ⟨b, mem_filter.2 ⟨mem_univ _, ?_⟩, hrb⟩)
      rw [hrb]
      exact hba.symm
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
  calc #Z ≤ #(N ∪ N.image r) := card_le_card h2
    _ ≤ #N + #(N.image r) := card_union_le _ _
    _ ≤ #N + #N := Nat.add_le_add_left (card_image_le (s := N) (f := r)) _
    _ ≤ 2 * finrank K W := by omega

end Field

def ofZMod (z : ZMod 2) : ℤˣ := if z = 0 then 1 else -1

lemma ofZMod_mul_ofZMod_eq_iff : ∀ p q p' q' : ZMod 2,
    ofZMod p * ofZMod q = ofZMod p' * ofZMod q' ↔ p - q = p' - q' := by
  decide

lemma exists_ofZMod_eq (u : ℤˣ) : ∃ z, ofZMod z = u := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

end PartitionBound

open Module PartitionBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The partition bound.** -/
theorem card_biUnion_eqIdx_le {m : ℕ} (A : Fin m → Finset (ι → ℤˣ)) (hA : ∀ j, IsFlat (A j))
    (hdisj : ∀ j l, j ≠ l → Disjoint (A j) (A l)) (hcov : ∀ x, ∃ j, x ∈ A j) :
    (univ.biUnion fun j => eqIdx (A j)).card ≤ 2 * (m - 1) := by
  classical
  let ψ : (ι → ZMod 2) → ι → ℤˣ := fun v i => ofZMod (v i)
  let B : Fin m → Set (ι → ZMod 2) := fun j => {v | ψ v ∈ A j}
  have hlink : ∀ j a b, Linked (A j) a b →
      ((LinearMap.proj a : Dual (ZMod 2) (ι → ZMod 2)) - LinearMap.proj b) ∈
        constDual (ZMod 2) (B j) := by
    intro j a b h x hx y hy
    exact (ofZMod_mul_ofZMod_eq_iff _ _ _ _).1 (h _ hx _ hy)
  have hrank := finrank_sup_add_one_le (K := ZMod 2) univ B ⊥ Set.univ Set.univ_nonempty
    (fun _ w _ _ => Set.mem_univ w) ?_ ?_ ?_
  · have hZ := card_le_two_mul_finrank (univ.sup fun j => constDual (ZMod 2) (B j))
      (univ.biUnion fun j => eqIdx (A j)) fun a ha => ?_
    · rw [bot_sup_eq, finrank_bot, card_univ, Fintype.card_fin, zero_add] at hrank
      omega
    obtain ⟨j, -, hj⟩ := mem_biUnion.1 ha
    obtain ⟨b, hba, hab⟩ := mem_eqIdx.1 hj
    exact ⟨b, hba, Finset.le_sup (f := fun j => constDual (ZMod 2) (B j)) (mem_univ j)
      (hlink j a b hab)⟩
  · intro j _
    refine ⟨?_, fun a ha v hv => ?_⟩
    · obtain ⟨x, hx⟩ := (hA j).1
      choose z hz using exists_ofZMod_eq
      refine ⟨fun i => z (x i), ?_⟩
      have : ψ (fun i => z (x i)) = x := funext fun i => hz (x i)
      simpa [B, this] using hx
    · have hv' : ψ v ∈ hull (A j) := by
        refine mem_hull.2 fun c d hcd x hx => ?_
        have h := hv _ (hlink j c d hcd)
        simp only [LinearMap.sub_apply, LinearMap.proj_apply] at h
        exact ((ofZMod_mul_ofZMod_eq_iff _ _ _ _).2 h).trans (hcd _ ha x hx)
      simpa [B, (hA j).2] using hv'
  · intro i _ j _ hij
    exact Set.disjoint_left.2 fun v hi hj => Finset.disjoint_left.1 (hdisj i j hij) hi hj
  · intro v
    simpa [B] using hcov (ψ v)

end MaximalRelevantVariables
