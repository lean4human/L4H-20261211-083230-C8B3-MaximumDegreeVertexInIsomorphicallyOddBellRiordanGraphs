import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n p : ℕ) (g : PowerSeries ℤ),
    2 ≤ n →
    2 ^ p ≤ n - 1 →
    n - 1 < 2 ^ (p + 1) →
    PowerSeries.coeff 0 g % 2 = 1 →
    (∀ k : ℕ, PowerSeries.coeff (2 * k + 1) g % 2 = PowerSeries.coeff k g % 2) →
    let adjacency : ℕ → ℕ → ℕ := fun i j =>
      if j < i then
        Int.toNat (PowerSeries.coeff (i - 1) (g * (PowerSeries.X * g) ^ j) % 2)
      else if i < j then
        Int.toNat (PowerSeries.coeff (j - 1) (g * (PowerSeries.X * g) ^ i) % 2)
      else 0
    let degree : ℕ → ℕ := fun i => (Finset.range n).sum (fun j => adjacency i j)
    ∀ i : ℕ, i < n → degree i ≤ degree (2 ^ p)
