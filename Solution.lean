module

public import Assemble
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.PrimeFin

@[expose] public section

/-!
# A five-sixths bound for odd perfect numbers

The terminal statement below uses Mathlib's definitions of `Nat.Perfect`,
`Nat.primeFactors` and `Odd` directly.  The intermediate list-based definitions
appear in Bradley Arthur Taylor's Foundation.lean; the equivalences needed
to transfer to Mathlib are proved here.
-/

set_option autoImplicit false
namespace DicksonNielsen

theorem list_sum_toFinset {l : List ℕ} (hl : l.Nodup) :
    listSum l = ∑ i ∈ l.toFinset, i := by
  induction l with
  | nil => simp [listSum]
  | cons a l ih =>
    obtain ⟨ha,hd⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using ha), listSum, ih hd]

theorem sigma_standard {n : ℕ} (hn : 0 < n) :
    sigma n = ∑ i ∈ n.divisors, i := by
  have he : (divs n).toFinset = n.divisors := by
    ext d
    rw [List.mem_toFinset,mem_divs_iff hn,Nat.mem_divisors]
    constructor
    · exact fun h => ⟨h.2,hn.ne'⟩
    · exact fun h => ⟨Nat.pos_of_dvd_of_pos h.1 hn,h.1⟩
  unfold sigma
  rw [list_sum_toFinset (nodup_divs n),he]

theorem omega_standard {n : ℕ} (hn : 0 < n) :
    omega n = n.primeFactors.card := by
  have he : (primeFactors n).toFinset = n.primeFactors := by
    ext p
    rw [List.mem_toFinset, mem_primeFactors_iff hn, Nat.mem_primeFactors_of_ne_zero hn.ne']
    constructor
    · exact fun h => ⟨lean_prime h.1, h.2⟩
    · exact fun h => ⟨⟨h.1.two_le,fun _ => (Nat.dvd_prime h.1).mp⟩,h.2⟩
  unfold omega
  rw [← he, List.toFinset_card_of_nodup (strictlyInc_nodup (strictlyInc_primeFactors n))]

theorem isOddPerfect_standard {n : ℕ} : IsOddPerfect n ↔ Odd n ∧ Nat.Perfect n := by
  constructor
  · rintro ⟨hn,ho,hs⟩
    refine ⟨Nat.odd_iff.mpr ho,(Nat.perfect_iff_sum_divisors_eq_two_mul hn).mpr ?_⟩
    exact (sigma_standard hn).symm.trans hs
  · rintro ⟨ho,hp⟩
    exact ⟨hp.2,Nat.odd_iff.mp ho,(sigma_standard hp.2).trans
      ((Nat.perfect_iff_sum_divisors_eq_two_mul hp.2).mp hp)⟩

end DicksonNielsen

/-- For every odd perfect number n, n < 2^((5/6)·4^ω(n)).
The natural-number statement avoids fractions by taking sixth powers. -/
theorem Nat.Perfect.odd_five_sixths {n : ℕ} (hn : Nat.Perfect n) (ho : Odd n) :
    n^6 < 2^(5*4^n.primeFactors.card) := by
  rw [← DicksonNielsen.omega_standard hn.2]
  exact DicksonNielsen.odd_perfect_five_sixths
    (DicksonNielsen.isOddPerfect_standard.mpr ⟨ho,hn⟩)
