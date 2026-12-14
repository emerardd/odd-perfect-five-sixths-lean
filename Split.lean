module

public import PairBase

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option linter.unusedVariables false
namespace DicksonNielsen
theorem lean_prime {p : ℕ} (hp : IsPrime p) : Nat.Prime p := by
  refine Nat.prime_def_lt.mpr ⟨hp.1, ?_⟩
  intro m hm hd
  exact (hp.2 m hd).resolve_right (ne_of_lt hm)

/-- Elementary lifting at an odd prime dividing q-1. -/
theorem lift_bound {p q e b : ℕ} (hp : Nat.Prime p) (ho : p % 2 = 1)
    (hq : 1 < q) (hnq : ¬p ∣ q) (hd : p ∣ q-1)
    (hu : p^b ∣ sigmaPow q e) : p^b ≤ e+1 := by
  have he := Nat.emultiplicity_pow_sub_pow hp (Nat.odd_iff.mpr ho) hd hnq (e+1)
  have hg : q^(e+1)-1=(q-1)*sigmaPow q e := by
    have hh := sigmaPow_mul_pred q e hq.le
    omega
  rw [one_pow,hg,emultiplicity_mul hp.prime] at he
  have hf : emultiplicity p (q-1) ≠ ⊤ := ne_of_lt
    (emultiplicity_lt_top.mpr (Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one,by omega⟩))
  have hx : emultiplicity p (sigmaPow q e) = emultiplicity p (e+1) :=
    WithTop.add_left_cancel hf he
  apply Nat.le_of_dvd (Nat.succ_pos _)
  rw [pow_dvd_iff_le_emultiplicity, ← hx]
  exact pow_dvd_iff_le_emultiplicity.mp hu

theorem three_pow_four (n : ℕ) (hn : 8 ≤ n) : n^4 < 3^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hm := Nat.pow_le_pow_left (show 8*(n+1) ≤ 9*n by omega) 4
    rw [pow_succ 3 n]
    linarith only [hm,ih,Nat.zero_le (n^4)]

theorem split_at_prime {p q a e M : ℕ} (hp : IsPrime p) (ho : p%2=1)
    (hq : IsPrime q) (hne : p ≠ q) (ha : 1 ≤ a)
    (hcop : Nat.gcd M (p^a) = 1)
    (heq : sigma M * sigmaPow p a * sigmaPow q e = 2 * (M*p^a*q^e)) :
    ∃ i b c : ℕ, i+b=a ∧ 0<c ∧ sigmaPow q e = p^b*c ∧ ¬p∣c ∧ p^i ∣ sigma M := by
  have hp3 := odd_prime_ge_three hp ho
  have hpp : 0 < p := by omega
  have hp' := lean_prime hp
  let b := vp p (sigmaPow q e)
  have hW := sigmaPow_pos q e
  obtain ⟨c,hc : sigmaPow q e = p^b*c⟩ := vp_pow_dvd hp hW
  have hcp : 0 < c := by
    rw [hc] at hW
    exact Nat.pos_of_mul_pos_left hW
  have hnd : ¬p∣c := by
    intro h
    apply vp_not_pow_succ_dvd hp hW
    change p^(b+1) ∣ sigmaPow q e
    rw [hc,pow_succ]
    exact mul_dvd_mul_left _ h
  have hn : ¬p ∣ (2*M*q^e) := by
    intro hd
    rcases hp'.dvd_mul.mp hd with hm | hq'
    · rcases hp'.dvd_mul.mp hm with h2 | hm'
      · have := Nat.le_of_dvd (by decide : 0 < 2) h2; omega
      · have hh := Nat.dvd_gcd hm' (dvd_pow_self p (by omega : a ≠ 0))
        rw [hcop] at hh
        exact hp'.not_dvd_one hh
    · exact hne (prime_dvd_prime_pow hp hq hq')
  have he : sigma M * sigmaPow p a * sigmaPow q e = p^a * (2*M*q^e) :=
    heq.trans (by ring)
  have hba : b ≤ a := by
    by_contra hx
    have hd : p^(a+1) ∣ p^a * (2*M*q^e) := by
      rw [← he,hc]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow p (by omega : a+1≤b)) c) _
    rw [pow_succ] at hd
    exact hn (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hpp) hd)
  have hd : p^a ∣ sigma M * sigmaPow q e := by
    apply Nat.Coprime.dvd_of_dvd_mul_left (coprime_prime_pow_sigmaPow hp a)
    exact ⟨2*M*q^e,(by rw [← he]; ring)⟩
  have hd' : p^b*p^(a-b) ∣ p^b*(sigma M*c) := by
    rw [← pow_add,Nat.add_sub_of_le hba]
    rw [hc] at hd
    rwa [show p^b*(sigma M*c)=sigma M*(p^b*c) by ring]
  refine ⟨a-b,b,c,Nat.sub_add_cancel hba,hcp,hc,hnd,?_⟩
  exact Nat.Coprime.dvd_of_dvd_mul_right
    (Nat.Coprime.pow_left (a-b) (prime_coprime_of_not_dvd hp hnd))
    (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hpp) hd')

end DicksonNielsen

