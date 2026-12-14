module

public import Link
public import Reduction

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false
namespace DicksonNielsen

theorem geometric_balance {N M p q a e : ℕ}
    (hperf : IsOddPerfect N) (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q)
    (hM : 0 < M) (hN : N = M*p^a*q^e) (hc1 : Nat.gcd M (p^a) = 1)
    (hc2 : Nat.gcd M (q^e) = 1) :
    sigma M * sigmaPow p a * sigmaPow q e = 2 * (M*p^a*q^e) := by
  have hpp := (lean_prime hp).pos
  have hqp := (lean_prime hq).pos
  have hc : (p^a).Coprime (q^e) := Nat.Coprime.pow a e (prime_coprime_of_ne hp hq hne)
  have sm := sigma_mul_coprime (by positivity : 0 < M*p^a) (by positivity : 0 < q^e)
    (Nat.Coprime.mul_left hc2 hc)
  rw [sigma_mul_coprime hM (by positivity) hc1, sigma_prime_pow hp a,sigma_prime_pow hq e] at sm
  exact sm.symm.trans (by rw [← hN]; exact hperf.2.2)

theorem sorted_product {M p q a e : ℕ}
    (hp : IsPrime p) (ho : p%2=1) (hq : IsPrime q) (qo : q%2=1) (hne : p ≠ q)
    (hM : 0 < M) (ha : 1 ≤ a) (he : 1 ≤ e) (hc1 : Nat.gcd M (p^a) = 1)
    (hc2 : Nat.gcd M (q^e) = 1)
    (hsig : sigma M * sigmaPow p a * sigmaPow q e = 2 * (M*p^a*q^e))
    (hs : p^(a+1) ≤ q^(e+1)) :
    (p^(a+1)*q^(e+1))^3 < 512*(sigma M*p*q)^7 := by
  have hp3 := odd_prime_ge_three hp ho
  have hq3 := odd_prime_ge_three hq qo
  have hp' := lean_prime hp
  have hq' := lean_prime hq
  have hpp := hp'.pos
  have hqp := hq'.pos
  obtain ⟨i,b,c,hia,hc,hsc,hnc,hdi⟩ := split_at_prime hp ho hq hne ha hc1 hsig
  have hsig' : sigma M * sigmaPow q e * sigmaPow p a = 2 * (M*q^e*p^a) := by
    linarith only [hsig]
  obtain ⟨j,d,f,hje,hf,hsf,hnf,hdj⟩ := split_at_prime hq qo hp hne.symm he hc2 hsig'
  let P := p^(i+1)
  let Q := q^(j+1)
  let u := p^b
  let v := q^d
  let A := (p-1)*f
  let B := (q-1)*c
  have hP : 0 < P := Nat.pow_pos hpp
  have hQ : 0 < Q := Nat.pow_pos hqp
  have hu : 0 < u := Nat.pow_pos hpp
  have hv : 0 < v := Nat.pow_pos hqp
  have hA : 2 ≤ A := le_trans (by omega : 2 ≤ p-1) (Nat.le_mul_of_pos_right _ hf)
  have hxp : P*u=p^(a+1) := by
    dsimp [P,u]; rw [← pow_add,show i+1+b=a+1 by omega]
  have hyp : Q*v=q^(e+1) := by
    dsimp [Q,v]; rw [← pow_add,show j+1+d=e+1 by omega]
  have hx : P*u=A*v+1 := by
    rw [hxp,← sigmaPow_mul_pred p a (by omega),hsf]
    dsimp [A,v]; ring
  have hy : Q*v=B*u+1 := by
    rw [hyp,← sigmaPow_mul_pred q e (by omega),hsc]
    dsimp [B,u]; ring
  have hcop : Nat.Coprime p q := prime_coprime_of_ne hp hq hne
  have huc : P < u → P ∣ u :=
    fun h => p_dvd_power_quot hp'.one_lt ⟨i+1,rfl⟩ ⟨b,rfl⟩ h.le
  have hlift : p ∣ B → u ≤ e+1 := by
    intro hd
    have hsub : p ∣ q-1 := (hp'.dvd_mul.mp hd).resolve_right hnc
    apply lift_bound hp' ho hq'.one_lt (hp'.coprime_iff_not_dvd.mp hcop) hsub
    exact ⟨c,hsc⟩
  have hprod := product_link hp' hq' hq3 hP hQ hu hv hA
    (dvd_pow_self p (by omega : i+1 ≠ 0)) (hcop.pow_left (i+1)) huc
    ⟨j+1,rfl⟩ ⟨d,rfl⟩ hx hy (by rw [hxp,hyp];exact hs) hyp hlift
  have hdiv := (hcop.pow i j).mul_dvd_of_dvd_of_dvd hdi hdj
  have hL : P*Q ≤ sigma M*p*q := by
    dsimp [P,Q]
    rw [pow_succ, pow_succ, show p^i*p*(q^j*q) = p^i*q^j*p*q by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.le_of_dvd (sigma_pos hM) hdiv))
  rw [hxp,hyp] at hprod
  exact lt_of_lt_of_le hprod (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL _))

/-- The full two-component estimate in integral form. -/
theorem local_five_sixths {N M p q a e : ℕ}
    (hperf : IsOddPerfect N) (hp : IsPrime p) (ho : p%2=1)
    (hq : IsPrime q) (qo : q%2=1) (hne : p ≠ q)
    (hM : 0 < M) (ha : 1 ≤ a) (he : 1 ≤ e) (hN : N = M*p^a*q^e)
    (hc1 : Nat.gcd M (p^a) = 1) (hc2 : Nat.gcd M (q^e) = 1) :
    N^3*(p*q)^6 < 512*(sigma M*p*q)^10 := by
  have hsig := geometric_balance hperf hp hq hne hM hN hc1 hc2
  have hp' := (lean_prime hp).pos
  have hq' := (lean_prime hq).pos
  have hprod : (p^(a+1)*q^(e+1))^3 < 512*(sigma M*p*q)^7 := by
    rcases le_total (p^(a+1)) (q^(e+1)) with hs | hs
    · exact sorted_product hp ho hq qo hne hM ha he hc1 hc2 hsig hs
    · have hsig' : sigma M * sigmaPow q e * sigmaPow p a = 2 * (M*q^e*p^a) := by
        linarith only [hsig]
      have hh := sorted_product hq qo hp ho hne.symm hM he ha hc2 hc1 hsig' hs
      rw [mul_comm (q^(e+1)) (p^(a+1)), mul_right_comm (sigma M) q p] at hh
      exact hh
  calc N^3*(p*q)^6 = M^3*(p*q)^3*(p^(a+1)*q^(e+1))^3 := by
        rw [hN,pow_succ p a, pow_succ q e]
        ring
    _ < M^3*(p*q)^3*(512*(sigma M*p*q)^7) :=
        Nat.mul_lt_mul_of_pos_left hprod (by positivity)
    _ ≤ (sigma M)^3*(p*q)^3*(512*(sigma M*p*q)^7) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (sigma_ge_self hM) _))
    _ = 512*(sigma M*p*q)^10 := by ring

theorem local_uniform : TwoComponentEstimate := by
  intro N M p q a e hperf hp ho hq qo hne hM ha he hN hc1 hc2
  have hsig := geometric_balance hperf hp hq hne hM hN hc1 hc2
  have hp' := (lean_prime hp).pos
  have hq' := (lean_prime hq).pos
  have hval := local_five_sixths hperf hp ho hq qo hne hM ha he hN hc1 hc2
  have hsm : sigma M < 2*M := by
    apply Nat.lt_of_mul_lt_mul_left (a:=p^a*q^e)
    have hh := Nat.mul_lt_mul_of_lt_of_lt
      (sigmaPow_gt_pow (p:=p) ha) (sigmaPow_gt_pow (p:=q) he)
    linarith only [Nat.mul_lt_mul_of_pos_left hh (sigma_pos hM), hsig]
  have hpq : 15 ≤ p*q := distinct_two_odd_primes_prod_ge_15 ho qo
    (odd_prime_ge_three hp ho) (odd_prime_ge_three hq qo) hne
  apply Nat.lt_of_mul_lt_mul_left (a:=(p*q)^6)
  calc (p*q)^6*N^3 = N^3*(p*q)^6 := mul_comm _ _
    _ < 512*(sigma M*p*q)^10 := hval
    _ ≤ 512*(2*M*p*q)^10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsm.le)) _)
    _ = (512*2^10)*(M*q*p)^10 := by ring
    _ ≤ (p*q)^6*(M*q*p)^10 := Nat.mul_le_mul_right _
      (Nat.le_trans (by decide : 512*2^10 ≤ 15^6) (Nat.pow_le_pow_left hpq 6))

/-- N < 2^((5/6)·4^ω(N)), with no fractions or real powers. -/
theorem odd_perfect_five_sixths {N : ℕ} (hperf : IsOddPerfect N) :
    N^6 < 2^(5*4^(omega N)) := by
  have hh := close_five_sixths local_uniform hperf
  have hk := omega_ge_three hperf
  have he : (2^(2*omega N-2)*10)*2 = 5*4^(omega N) := by
    have ht : 4^(omega N) = 2^(2*omega N-2) * 4 := by
      calc 4^(omega N) = (2^2)^(omega N) := by rfl
        _ = 2^(2*omega N) := (pow_mul _ _ _).symm
        _ = 2^(2*omega N-2+2) := congrArg (2^·) (by omega)
        _ = 2^(2*omega N-2)*4 := by rw [pow_add]; rfl
    rw [ht]
    ring
  calc N^6 = (N^3)^2 := by rw [← pow_mul]
    _ < ((2^(2^(2*omega N-2)))^10)^2 := Nat.pow_lt_pow_left hh (by decide)
    _ = 2^(5*4^(omega N)) := by rw [← pow_mul, ← pow_mul, ← mul_assoc, he]


end DicksonNielsen

