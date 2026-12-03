module

public import MaximalRelevantVariables.Cube

/-!
# The number `g`

`g` is the least number of indices needed to meet every term of degree `d`, over all Boolean
functions of degree at most `d` with `N = R_d` relevant variables.
-/

@[expose] public section

namespace MaximalRelevantVariables

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `S` meets every term of degree `d` of `f`. -/
def MeetsDegTerms (f : (ι → ℤˣ) → ℤˣ) (d : ℕ) (S : Finset ι) : Prop :=
  ∀ T : Finset ι, T.card = d → fourier (toReal f) T ≠ 0 → (T ∩ S).Nonempty

/-- The least number of indices meeting every term of degree `d`, over all maximizers (realised on
`Fin (R d)` with all variables relevant). -/
noncomputable def gval (d : ℕ) : ℕ :=
  sInf {g | ∃ f : (Fin (R d) → ℤˣ) → ℤˣ, DegLE (toReal f) d ∧ relSet f = univ ∧
    ∃ S : Finset (Fin (R d)), S.card = g ∧ MeetsDegTerms f d S}

end MaximalRelevantVariables
