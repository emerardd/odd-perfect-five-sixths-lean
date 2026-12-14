module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.PrimeFin

@[expose] public section

/-- For every odd perfect number n, n < 2^((5/6)·4^ω(n)).
The natural-number statement avoids fractions by taking sixth powers. -/
theorem Nat.Perfect.odd_five_sixths {n : ℕ} (hn : Nat.Perfect n) (ho : Odd n) :
    n^6 < 2^(5*4^n.primeFactors.card) := by sorry
