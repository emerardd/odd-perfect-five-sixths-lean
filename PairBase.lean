module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.LinearCombination
public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Foundation

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.unusedVariables false
namespace DicksonNielsen

/-- Divisibility between powers of the same nontrivial base. -/
theorem power_compare {b c d : ℕ} (hb : 1 < b)
    (hc : ∃ i : ℕ, c = b ^ i) (hd : ∃ j : ℕ, d = b ^ j) (h : c ≤ d) :
    ∃ k : ℕ, d = b ^ k * c := by
  obtain ⟨i,rfl⟩ := hc
  obtain ⟨j,rfl⟩ := hd
  refine ⟨j-i, ?_⟩
  rw [← pow_add, Nat.sub_add_cancel ((Nat.pow_le_pow_iff_right hb).mp h)]

theorem p_dvd_power_quot {b c d : ℕ} (hb : 1 < b)
    (hc : ∃ i : ℕ, c = b ^ i) (hd : ∃ j : ℕ, d = b ^ j) (h : c ≤ d) :
    c ∣ d := by
  obtain ⟨k,hk⟩ := power_compare hb hc hd h
  exact ⟨b ^ k, by rw [hk, mul_comm]⟩

/-- A nonzero difference known modulo a number greater than the smaller side. -/
theorem positive_gap {a b n : ℕ} (hb : b < n) (he : a ≠ b)
    (hc : a ≡ b [MOD n]) : ∃ h : ℕ, 0 < h ∧ a = b + h*n := by
  have hab : b < a := by
    by_contra hh
    exact he (hc.eq_of_lt_of_lt (by omega) hb)
  obtain ⟨h,hh⟩ := (Nat.modEq_iff_dvd' hab.le).mp hc.symm
  refine ⟨h,?_,?_⟩
  · by_contra h0
    have : h = 0 := by omega
    rw [this, mul_zero] at hh
    omega
  · rw [mul_comm h n]
    omega

theorem modeq_sum_right {a b n c d : ℕ} (he : a + c*n = b + d*n) : a ≡ b [MOD n] := by
  have hh := congrArg (· % n) he
  unfold Nat.ModEq
  simpa using hh

/-- The arithmetic data needed under the strict reverse of (3). -/
structure PairBad (p q P Q u v A D : ℕ) : Prop where
  Pp : 0 < P
  Qp : 0 < Q
  up : 0 < u
  vp : 0 < v
  Dp : 0 < D
  A2 : 2 ≤ A
  pprime : Nat.Prime p
  qprime : Nat.Prime q
  pP : p ∣ P
  npD : ¬p ∣ D
  cp : P.Coprime q
  ucmp : P < u → P ∣ u
  Qpow : ∃ k : ℕ, Q = q ^ k
  vpow : ∃ k : ℕ, v = q ^ k
  pu : P*u = A*v+1
  du : D*u = Q+A
  bal : P*A + P*Q = D + D*A*v
  aval : D*A*v < 2*P*Q
  qval : D*v < P*Q
  uv : 2*v < P*u
  big : 64*D^3*P^4*Q < v^3

namespace PairBad
variable {p q P Q u v A D : ℕ}

theorem start (h : PairBad p q P Q u v A D) :
    4*D*P < v ∧ D < Q ∧ D < v := by
  have hP := h.Pp
  have hQ := h.Qp
  have hD := h.Dp
  have hp : 4*D*P < v := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
    calc (4*D*P)^3 = 64*D^3*P^3 := by ring
      _ ≤ 64*D^3*P^3 * (P*Q) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = 64*D^3*P^4*Q := by ring
      _ < v^3 := h.big
  have hv : D < v := by nlinarith
  have hq : D < Q := by
    apply Nat.lt_of_mul_lt_mul_left (a := P)
    have : P < v := by nlinarith
    linarith only [Nat.mul_lt_mul_of_pos_left this hD,h.qval]
  exact ⟨hp,hq,hv⟩

theorem npa (h : PairBad p q P Q u v A D) : P*A ≠ D := by
  intro e
  exact h.npD (e ▸ (dvd_mul_of_dvd_left h.pP A))

end PairBad
end DicksonNielsen

