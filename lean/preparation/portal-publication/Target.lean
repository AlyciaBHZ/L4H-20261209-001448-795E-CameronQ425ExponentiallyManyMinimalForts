import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-- A fort is a nonempty vertex set with no outside vertex having exactly one neighbor in it. -/
def CameronQ425.IsFort {n : ℕ} (G : SimpleGraph (Fin n)) (F : Finset (Fin n)) : Prop :=
  F.Nonempty ∧ ∀ x ∉ F, Nat.card {y : Fin n // y ∈ F ∧ G.Adj x y} ≠ 1

/-- Inclusion-minimal forts contain no proper subset that is itself a fort. -/
def CameronQ425.IsMinimalFort {n : ℕ} (G : SimpleGraph (Fin n)) (F : Finset (Fin n)) : Prop :=
  CameronQ425.IsFort G F ∧ ∀ S ⊂ F, ¬ CameronQ425.IsFort G S

noncomputable def CameronQ425.minimalFortCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Nat.card {F : Finset (Fin n) // CameronQ425.IsMinimalFort G F}

/-- Cameron et al., arXiv v1, Question 4.25, first question. -/
def wishpool_target_prop : Prop :=
  ∃ b : ℝ, 1 < b ∧ ∀ N : ℕ, ∃ n : ℕ, N < n ∧
    ∃ G : SimpleGraph (Fin n), b ^ n ≤ (CameronQ425.minimalFortCount G : ℝ)
