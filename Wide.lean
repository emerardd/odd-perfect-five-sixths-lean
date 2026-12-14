module

public import PairBase

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option linter.unusedVariables false
namespace DicksonNielsen
namespace PairBad
variable {p q P Q u v A D : ℕ}

theorem firstII (h : PairBad p q P Q u v A D)
    {w : ℕ} (hw : v = w*Q) :
    ∃ H : ℕ, 0 < H ∧ D*w*A = P+H ∧ w*A^2 = H*u+1 ∧
      H*Q + (H*A+D) = D*w*A^2 ∧ D*H*v < 2*P^2 := by
  have hP := h.Pp
  have hQ := h.Qp
  have hD := h.Dp
  have hbal := h.bal
  rw [hw] at hbal
  have hm : P*A ≡ D [MOD Q] := modeq_sum_right (c:=P) (d:=D*w*A) (by
    linarith only [hbal])
  obtain ⟨H,hH,he⟩ := positive_gap h.start.2.1 h.npa hm
  have hA : D*w*A = P+H := by
    apply Nat.eq_of_mul_eq_mul_left hQ
    linarith only [hbal, he]
  have hu : w*A^2 = H*u+1 := by
    have hh := h.pu
    rw [hw] at hh
    linarith only [congrArg (fun z => w*A*z) h.du, congrArg (fun z => u*z) hA, hh]
  have hv1 : H*Q + (H*A+D) = D*w*A^2 := by
    linarith only [congrArg (fun z => A*z) hA, he]
  have h2 : D*H*v < 2*P^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=Q)
    linarith only [congrArg (fun z => D*v*z) he, Nat.mul_lt_mul_of_pos_left h.aval hP,
      Nat.zero_le (D^2 * v)]
  exact ⟨H,hH,hA,hu,hv1,h2⟩

theorem squeezeII (h : PairBad p q P Q u v A D)
    {H : ℕ} (hH : 0 < H) (h2 : D*H*v < 2*P^2) :
    8*D*P*(H*A+D)<v ∧ H^2<P := by
  have hP := h.Pp
  have hQ := h.Qp
  have hv := h.vp
  have hD := h.Dp
  have hA : 0 < A := lt_of_lt_of_le (by decide) h.A2
  have h3 : D*v < 2*P^2 :=
    lt_of_le_of_lt (by rw [mul_right_comm D H v]; exact Nat.le_mul_of_pos_right _ hH) h2
  have hx : 16*D^5*P*H*A < v := by
    apply Nat.lt_of_mul_lt_mul_left (a:=v^2)
    have hvv := Nat.mul_lt_mul_of_lt_of_lt h2 h.aval
    linarith only [Nat.mul_lt_mul_of_pos_left hvv (by positivity : 0 < 16*D^3*P), h.big]
  have hy : 32*D^5*P < v := by
    apply Nat.lt_of_mul_lt_mul_left (a:=v^2)
    have hvv := Nat.mul_lt_mul_of_lt_of_lt h3 h.qval
    linarith only [Nat.mul_lt_mul_of_pos_left hvv (by positivity : 0 < 32*D^3*P), h.big]
  have hz : 64*D^4*P^3 < v^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=v)
    linarith only [Nat.mul_lt_mul_of_pos_left h.qval (by positivity : 0 < 64*D^3*P^3), h.big]
  constructor
  · have hx' : 16*D*P*H*A < v := by
      calc 16*D*P*H*A ≤ 16*D*P*H*A*D^4 := Nat.le_mul_of_pos_right _ (by positivity)
        _ = 16*D^5*P*H*A := by ring
        _ < v := hx
    have hy' : 32*D^2*P < v := by
      calc 32*D^2*P ≤ 32*D^2*P*D^3 := Nat.le_mul_of_pos_right _ (by positivity)
        _ = 32*D^5*P := by ring
        _ < v := hy
    linarith only [hx',hy',hv]
  · have hsq : 16*D^6*H^2 < P := by
      apply Nat.lt_of_mul_lt_mul_left (a:=P^3)
      linarith only [Nat.mul_lt_mul_of_pos_left hz (by positivity : 0 < D^2*H^2),
        Nat.pow_lt_pow_left h2 (by decide : 2 ≠ 0)]
    calc H^2 ≤ H^2*(16*D^6) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = 16*D^6*H^2 := by ring
      _ < P := hsq

/-- The second congruence forces equality below the modulus. -/
theorem wide_impossible (h : PairBad p q P Q u v A D) (hle : Q < v) : False := by
  obtain ⟨i,hi⟩ := power_compare h.qprime.one_lt h.Qpow h.vpow hle.le
  let w := q^i
  have hw : ∃ n : ℕ, w = q^n := ⟨i,rfl⟩
  have he : v = w*Q := hi
  have hP := h.Pp
  have hQ := h.Qp
  have hv := h.vp
  have hD := h.Dp
  have hw0 : 0 < w := Nat.pow_pos h.qprime.pos
  have hqw : q ∣ w := by
    have hi0 : i ≠ 0 := by
      intro hi0
      rw [hi0,pow_zero,one_mul] at hi
      omega
    exact dvd_pow_self q hi0
  obtain ⟨H,hH,hA,hu,hv1,h2⟩ := h.firstII he
  obtain ⟨hv3,hhs⟩ := h.squeezeII hH h2
  have hsmall : H*A+D < Q := by
    apply Nat.lt_of_mul_lt_mul_left (a:=P)
    have h4 : P*(H*A+D) ≤ 8*D*P*(H*A+D) := by
      rw [show 8*D*P*(H*A+D)=8*D*(P*(H*A+D)) by ring]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    linarith only [h4,hv3,h.qval,Nat.le_mul_of_pos_left v hD]
  have hwQ : w < Q := by
    by_contra hn
    have hd := p_dvd_power_quot h.qprime.one_lt h.Qpow hw (by omega)
    have h1 : Q ∣ H*A+D := by
      have h2' : Q ∣ H*Q+(H*A+D) := by
        rw [hv1]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
      exact (Nat.dvd_add_right (Nat.dvd_mul_left Q H)).mp h2'
    exact (Nat.not_dvd_of_pos_of_lt (by positivity) hsmall) h1
  have hd := p_dvd_power_quot h.qprime.one_lt hw h.Qpow hwQ.le
  have hw' : w ∣ H*A+D := by
    have h2' : w ∣ H*Q+(H*A+D) := by
      rw [hv1]
      exact dvd_mul_of_dvd_left (Nat.dvd_mul_left w D) _
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hd H)).mp h2'
  have h8 : 8*D*P < Q := by
    apply Nat.lt_of_mul_lt_mul_left (a:=w)
    have h4 := Nat.mul_le_mul_left (8*D*P) (Nat.le_of_dvd (by positivity) hw')
    linarith only [h4,hv3,he]
  have hpu : P ∣ u := by
    apply h.ucmp
    apply Nat.lt_of_mul_lt_mul_left (a:=D)
    linarith only [h.du,h8, hQ, Nat.zero_le A]
  have hsmallw : D^2*w < P := by
    apply Nat.lt_of_mul_lt_mul_left (a:=P)
    have h4 : D*v < 2*P^2 :=
      lt_of_le_of_lt (by rw [mul_right_comm D H v]; exact Nat.le_mul_of_pos_right _ hH) h2
    linarith only [Nat.mul_lt_mul_of_pos_left h8 (by positivity : 0 < D*w),
      congrArg (fun z => D*z) he,h4,Nat.zero_le (P^2)]
  have h0 : H ≡ D*w*A [MOD P] := modeq_sum_right (c:=1) (d:=0) (by
    linarith only [hA])
  have h3 : w*A^2 ≡ 1 [MOD P] := by
    obtain ⟨r,hr⟩ := hpu
    apply modeq_sum_right (c:=0) (d:=H*r)
    rw [hr] at hu
    linarith only [hu]
  have h4 : H^2 ≡ D^2*w [MOD P] := by
    have h1 := h0.pow 2
    rw [show (D*w*A)^2=D^2*w*(w*A^2) by ring] at h1
    have h2' := h3.mul_left (D^2*w)
    rw [mul_one] at h2'
    exact h1.trans h2'
  have ht := h4.eq_of_lt_of_lt hhs hsmallw
  have hqH : q ∣ H := h.qprime.dvd_of_dvd_pow (show q ∣ H^2 by
    rw [ht]; exact dvd_mul_of_dvd_right hqw _)
  have hqP : q ∣ P := by
    have hq : q ∣ P+H := hA ▸ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqw D) A)
    exact (Nat.dvd_add_left hqH).mp hq
  exact h.qprime.coprime_iff_not_dvd.mp h.cp.symm hqP

end PairBad
end DicksonNielsen

