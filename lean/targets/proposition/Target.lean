import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Real.Sqrt

open scoped BigOperators

abbrev Family (n : ℕ) := Finset (Finset (Fin n))

def covering {n : ℕ} (F : Family n) : Prop :=
  ∀ x : Fin n, ∃ A ∈ F, x ∈ A

def unionDeficitAtLeast {n : ℕ} (F : Family n) (r d : ℕ) : Prop :=
  ∀ A : Fin r → Finset (Fin n), (∀ i, A i ∈ F) →
    ((Finset.univ.biUnion A).card : ℕ) + d ≤ n

def braceDaykin {n : ℕ} (Z : Finset (Fin n)) : Family n :=
  (Finset.univ.powerset.filter fun A => (A ∩ Z).card ≤ 1)

def wishpool_target_prop : Prop :=
  ∀ n r : ℕ, 1 ≤ n → 3 ≤ r → ∀ F : Family n,
    covering F → unionDeficitAtLeast F r 1 →
    (∀ Z : Finset (Fin n), Z.card = r + 1 → ¬ F ⊆ braceDaykin Z) →
    2 ^ (r + 2) * F.card ≤ (r + 6) * 2 ^ n
