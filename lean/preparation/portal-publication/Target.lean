import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open scoped BigOperators

/-- The integer coefficient of √(-3), denoted a(n) in OEIS A363412. -/
def BalaA363412TwoAdic.b (n : ℕ) : ℤ :=
  (∏ k ∈ Finset.range (n + 1), (⟨1, (k : ℤ)⟩ : ℤ√(-3))).im

/-- OEIS A363412, COMMENT (i), expressed by the limit of the real ratio. -/
def wishpool_target_prop : Prop :=
  (∀ᶠ n : ℕ in Filter.atTop, BalaA363412TwoAdic.b n ≠ 0) ∧
  Filter.Tendsto
    (fun n : ℕ => (padicValInt 2 (BalaA363412TwoAdic.b n) : ℝ) / (n : ℝ))
    Filter.atTop (nhds ((1 : ℝ) / 2))
