module

public import PairBase

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option linter.unusedVariables false
namespace DicksonNielsen
namespace PairBad
variable {p q P Q u v A D : ℕ}

/-- When v divides Q, expose the first two exact remainders. -/
theorem firstI (h : PairBad p q P Q u v A D)
    {w : ℕ} (hw : Q = w*v) :
    ∃ H : ℕ, 0 < H ∧ D*A = P*w+H ∧ A^2 = H*u+w ∧
      D*H*v + D^2 = P^2*w + P*H ∧ D*H*v < 2*P^2*w := by
  have hP := h.Pp
  have hv := h.vp
  have hD := h.Dp
  have hbal := h.bal
  rw [hw] at hbal
  have hm : P*A ≡ D [MOD v] := modeq_sum_right (c:=P*w) (d:=D*A) (by
    linarith only [hbal])
  obtain ⟨H,hH,he⟩ := positive_gap h.start.2.2 h.npa hm
  have hA : D*A = P*w+H := by
    apply Nat.eq_of_mul_eq_mul_left hv
    linarith only [hbal, he]
  have hu : A^2 = H*u+w := by
    have hh := h.du
    rw [hw] at hh
    linarith only [congrArg (fun z => A*z) hh, congrArg (fun z => u*z) hA,
      congrArg (fun z => w*z) h.pu]
  have hv1 : D*H*v + D^2 = P^2*w + P*H := by
    linarith only [congrArg (fun z => D*z) he, congrArg (fun z => P*z) hA]
  have h2 : D*H*v < 2*P^2*w := by
    apply Nat.lt_of_mul_lt_mul_left (a:=v)
    have hh := h.aval
    rw [hw] at hh
    linarith only [congrArg (fun z => D*v*z) he, Nat.mul_lt_mul_of_pos_left hh hP,
      Nat.zero_le (D^2 * v)]
  exact ⟨H,hH,hA,hu,hv1,h2⟩

theorem squeezeI (h : PairBad p q P Q u v A D)
    {w H : ℕ} (hw : Q = w*v) (hH : 0 < H) (h2 : D*H*v < 2*P^2*w) :
    32*P^2*H < v ∧ 32*P*D^4 < v ∧ D^2 < w ∧ P ∣ u := by
  have hP := h.Pp
  have hv := h.vp
  have hD := h.Dp
  have hbig : 64*D^3*P^4*w < v^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=v)
    have hh := h.big
    rw [hw] at hh
    linarith only [hh]
  have hx : 32*D^4*P^2*H < v := by
    apply Nat.lt_of_mul_lt_mul_left (a:=v)
    linarith only [Nat.mul_lt_mul_of_pos_left h2 (by positivity : 0 < 32*D^3*P^2), hbig]
  have h1 : 32*P^2*H < v := by
    apply lt_of_le_of_lt _ hx
    exact (by rw [show 32*D^4*P^2*H = 32*P^2*H*D^4 by ring]
              exact Nat.le_mul_of_pos_right _ (by positivity))
  have h3 : 32*P*D^4 < v := by
    calc 32*P*D^4 ≤ 32*P*D^4*(P*H) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = 32*D^4*P^2*H := by ring
      _ < v := hx
  have h4 : 16*D^5*H^2 < w := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2*P^2)
    linarith only [Nat.mul_lt_mul_of_pos_left hx (by positivity : 0 < D*H), h2]
  have h5 : D^2 < w := by
    calc D^2 ≤ D^2*(16*D^3*H^2) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = 16*D^5*H^2 := by ring
      _ < w := h4
  have hp : P < u := by
    apply Nat.lt_of_mul_lt_mul_left (a:=P)
    linarith only [h1,h.uv, Nat.le_mul_of_pos_right (P^2) hH, Nat.zero_le (P^2)]
  exact ⟨h1,h3,h5,h.ucmp hp⟩

theorem secondI (h : PairBad p q P Q u v A D)
    {w H : ℕ} (hw : ∃ i : ℕ, w = q^i) (hH : 0 < H)
    (he : D*H*v + D^2 = P^2*w + P*H)
    (h1 : 32*P^2*H < v) (h3 : 32*P*D^4 < v) (h5 : D^2 < w) :
    ∃ t J : ℕ, (∃ i : ℕ, t = q^i) ∧ v = t*w ∧ 0 < J ∧
      P*H = D^2+J*w ∧ D*H*t = P^2+J := by
  have hP := h.Pp
  have hv := h.vp
  have hD := h.Dp
  have hw0 : 0 < w := by omega
  have hne : P*H ≠ D^2 := by
    intro e
    have hd : p ∣ D^2 := e ▸ (dvd_mul_of_dvd_left h.pP H)
    exact h.npD (by
      rw [sq] at hd
      -- p comes with its primality in the arithmetic setup.
      exact (h.pprime.dvd_mul.mp hd).elim id id)
  have hwv : w < v := by
    by_contra hcontra
    obtain ⟨k,hk⟩ := power_compare h.qprime.one_lt h.vpow hw (by omega)
    have hh : P*H ≡ D^2 [MOD v] := modeq_sum_right (c:=P^2*q^k) (d:=D*H) (by
      rw [hk] at he
      linarith only [he])
    have hph : P*H < v := by
      linarith only [h1, Nat.le_mul_of_pos_right (P*H) hP, Nat.zero_le (P^2*H)]
    have hd : D^2 < v := by
      calc D^2 ≤ D^2*(32*P*D^2) := Nat.le_mul_of_pos_right _ (by positivity)
        _ = 32*P*D^4 := by ring
        _ < v := h3
    exact hne (hh.eq_of_lt_of_lt hph hd)
  obtain ⟨k,hk⟩ := power_compare h.qprime.one_lt hw h.vpow hwv.le
  have hm : P*H ≡ D^2 [MOD w] := modeq_sum_right (c:=P^2) (d:=D*H*q^k) (by
    rw [hk] at he
    linarith only [he])
  obtain ⟨J,hJ,hj⟩ := positive_gap h5 hne hm
  refine ⟨q^k,J,⟨k,rfl⟩,hk,hJ,hj,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hw0
  rw [hk] at he
  linarith only [he,hj]

/-- The two independent divisibilities of D^4 + J*H^2. -/
theorem both_moduli (h : PairBad p q P Q u v A D)
    {w H t J : ℕ} (hw : ∃ i : ℕ, w = q^i) (ht : ∃ i : ℕ, t = q^i)
    (hA : D*A=P*w+H) (hu : A^2=H*u+w) (hpu : P ∣ u)
    (hj : P*H=D^2+J*w) (hk : D*H*t=P^2+J) :
    P * min w t ∣ D^4 + J*H^2 := by
  let m := min w t
  have hmw : m ∣ w := by
    by_cases hle : w ≤ t
    · simp [m, min_eq_left hle]
    · dsimp [m]; rw [min_eq_right (by omega : t ≤ w)]
      exact p_dvd_power_quot h.qprime.one_lt ht hw (by omega)
  have hmt : m ∣ t := by
    by_cases hle : t ≤ w
    · simp [m, min_eq_right hle]
    · dsimp [m]; rw [min_eq_left (by omega : w ≤ t)]
      exact p_dvd_power_quot h.qprime.one_lt hw ht (by omega)
  have hcop : P.Coprime m := by
    obtain ⟨i,hi⟩ := hw
    exact Nat.Coprime.of_dvd_right (hi ▸ hmw : m ∣ q^i) (h.cp.pow_right i)
  apply hcop.mul_dvd_of_dvd_of_dvd
  · have h0 : H ≡ D*A [MOD P] := modeq_sum_right (c:=w) (d:=0) (by
      linarith only [hA])
    have h2 : A^2 ≡ w [MOD P] := by
      obtain ⟨r,hr⟩ := hpu
      apply modeq_sum_right (c:=0) (d:=H*r)
      rw [hr] at hu
      linarith only [hu]
    have h4 : H^2 ≡ D^2*w [MOD P] := by
      have h1 := h0.pow 2
      rw [mul_pow] at h1
      exact h1.trans (h2.mul_left (D^2))
    apply Nat.modEq_zero_iff_dvd.mp
    apply ((h4.mul_left J).add_left (D^4)).trans
    apply Nat.modEq_zero_iff_dvd.mpr
    exact ⟨D^2 * H, by linarith only [congrArg (fun z => D^2*z) hj]⟩
  · have hc : P*H ≡ D^2 [MOD m] := by
      obtain ⟨r,hr⟩ := hmw
      apply modeq_sum_right (c:=0) (d:=J*r)
      rw [hr] at hj
      linarith only [hj]
    apply Nat.modEq_zero_iff_dvd.mp
    have hs : D^4 ≡ (P*H)^2 [MOD m] := by
      rw [show D^4=(D^2)^2 by ring]
      exact (hc.pow 2).symm
    apply (hs.add_right (J*H^2)).trans
    apply Nat.modEq_zero_iff_dvd.mpr
    rw [show (P*H)^2+J*H^2=(P^2+J)*H^2 by ring, ← hk]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hmt _) _

/-- Quantitative contradiction in the first branch. -/
theorem narrow_impossible (h : PairBad p q P Q u v A D) (hle : v ≤ Q) : False := by
  obtain ⟨i,hi⟩ := power_compare h.qprime.one_lt h.vpow h.Qpow hle
  let w := q^i
  have hw : ∃ n : ℕ, w = q^n := ⟨i,rfl⟩
  have he : Q = w*v := hi
  obtain ⟨H,hH,hA,hu,hv1,h2⟩ := h.firstI he
  obtain ⟨h1,h3,h5,hpu⟩ := h.squeezeI he hH h2
  obtain ⟨t,J,ht,htw,hJ,hj,hk⟩ := h.secondI hw hH hv1 h1 h3 h5
  have hP := h.Pp
  have hD := h.Dp
  have hv := h.vp
  have hw0 : 0 < w := by omega
  have hJw : J*w < P*H := by
    linarith only [hj, (by positivity : 0 < D^2)]
  have hJv : J*v < 2*P^3 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=H)
    have h0 : H*v ≤ D*H*v := by
      rw [mul_assoc D H v]
      exact Nat.le_mul_of_pos_left _ hD
    linarith only [Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt h0 h2) hJ,
      Nat.mul_lt_mul_of_pos_left hJw (by positivity : 0 < 2*P^2)]
  have hF : 512*P*J*H^2 < v := by
    apply Nat.lt_of_mul_lt_mul_left (a:=v)
    linarith only [Nat.mul_lt_mul_of_pos_left hJv (by positivity : 0 < 512*P*H^2),
      Nat.pow_lt_pow_left h1 (by decide : 2 ≠ 0)]
  have hwv : v < 2*P^2*w := by
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity : 0 < D*H)) h2
  have htw' : P < t := by
    apply Nat.lt_of_mul_lt_mul_left (a:=w)
    have hwph : w < P*H := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hJ) hJw
    linarith only [Nat.mul_lt_mul_of_pos_left hwph hP, h1, htw, Nat.zero_le (P^2*H)]
  have htv : v < 2*P^2*t := by
    linarith only [Nat.le_mul_of_pos_left v hJ, hJv,
      Nat.mul_lt_mul_of_pos_left htw' (by positivity : 0 < 2*P^2)]
  have hmv : v < 2*P^2*min w t := by
    by_cases hwle : w ≤ t
    · rw [min_eq_left hwle]; exact hwv
    · rw [min_eq_right (by omega : t ≤ w)]; exact htv
  have hdiv := h.both_moduli hw ht hA hu hpu hj hk
  have hbound := Nat.le_of_dvd (by positivity : 0 < D^4+J*H^2) hdiv
  linarith only [Nat.mul_le_mul_left (2*P) hbound, hmv, h3, hF, Nat.zero_le v]

end PairBad
end DicksonNielsen

