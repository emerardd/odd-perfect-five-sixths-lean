module

public import Narrow
public import Wide
public import Split

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false
namespace DicksonNielsen

theorem product_link {p q P Q u v A B e : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hq3 : 3 ≤ q)
    (hP : 0 < P) (hQ : 0 < Q) (hu : 0 < u) (hv : 0 < v) (hA : 2 ≤ A)
    (hpP : p ∣ P) (hcop : P.Coprime q) (huc : P < u → P ∣ u)
    (hqQ : ∃ i : ℕ, Q=q^i) (hqv : ∃ i : ℕ, v=q^i)
    (hx : P*u=A*v+1) (hy : Q*v=B*u+1) (hs : P*u≤Q*v)
    (hpow : Q*v=q^(e+1)) (hlift : p ∣ B → u≤e+1) :
    ((P*u)*(Q*v))^3 < 512*(P*Q)^7 := by
  have hav : A < Q := by
    apply Nat.lt_of_mul_lt_mul_right (show A*v < Q*v by omega)
  have hAB : A*B < P*Q := by
    apply Nat.lt_of_mul_lt_mul_left (a:=u*v)
    have h1 : A*v < P*u := by omega
    have h2 : B*u < Q*v := by omega
    linarith only [Nat.mul_lt_mul_of_lt_of_lt h1 h2]
  let D := P*Q-A*B
  have hD : 0 < D := Nat.sub_pos_of_lt hAB
  have hdef : P*Q = D + A*B := (Nat.sub_add_cancel hAB.le).symm
  have hDu : D*u=Q+A := by
    linarith only [congrArg (fun z => u*z) hdef,congrArg (fun z => Q*z) hx,
      congrArg (fun z => A*z) hy]
  have hDv : D*v=P+B := by
    linarith only [congrArg (fun z => v*z) hdef,congrArg (fun z => P*z) hy,
      congrArg (fun z => B*z) hx]
  have hbal : P*A+P*Q=D+D*A*v := by
    linarith only [hdef, congrArg (fun z => A*z) hDv]
  have hval : D*A*v < 2*P*Q := by
    linarith only [hbal,Nat.mul_lt_mul_of_pos_left hav hP,hD]
  have hqval : D*v < P*Q := by
    linarith only [hval,Nat.mul_le_mul_left (D*v) hA]
  have huv : 2*v < P*u := by
    linarith only [hx,Nat.mul_le_mul_right v hA]
  have hmain : v^3 ≤ 64*D^3*P^4*Q := by
    by_contra hbad
    have hbig : 64*D^3*P^4*Q < v^3 := Nat.lt_of_not_ge hbad
    have hnpD : ¬p ∣ D := by
      intro hd
      have hpAB : p ∣ A*B := (Nat.dvd_add_right hd).mp
        (hdef ▸ (dvd_mul_of_dvd_left hpP Q))
      have hnpA : ¬p ∣ A := by
        intro hdA
        have h1 : p ∣ A*v+1 := hx ▸ (dvd_mul_of_dvd_left hpP u)
        exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left hdA v)).mp h1)
      have hbound := hlift ((hp.dvd_mul.mp hpAB).resolve_left hnpA)
      have h4 : 4*P < v := by
        apply (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
        calc (4*P)^3 ≤ (4*P)^3*(D^3*P*Q) := Nat.le_mul_of_pos_right _ (by positivity)
          _ = 64*D^3*P^4*Q := by ring
          _ < v^3 := hbig
      have hu8 : 8 ≤ u := by
        apply Nat.le_of_mul_le_mul_left _ hP
        linarith only [huv,h4]
      have hu4 : Q*v < u^4 := by
        have hm : P^4*Q < v^3 := by
          calc P^4*Q ≤ P^4*Q*(64*D^3) := Nat.le_mul_of_pos_right _ (by positivity)
            _ = 64*D^3*P^4*Q := by ring
            _ < v^3 := hbig
        apply Nat.lt_of_mul_lt_mul_left (a:=P^4)
        have hlt : v < P*u := by omega
        linarith only [Nat.mul_lt_mul_of_pos_left hm hv, Nat.pow_lt_pow_left hlt (by decide : 4 ≠ 0)]
      exact (not_lt_of_ge (calc u^4 ≤ 3^u := (three_pow_four u hu8).le
        _ ≤ 3^(e+1) := Nat.pow_le_pow_right (by decide) hbound
        _ ≤ q^(e+1) := Nat.pow_le_pow_left hq3 _
        _ = Q*v := hpow.symm)) hu4
    have hb : PairBad p q P Q u v A D :=
      ⟨hP,hQ,hu,hv,hD,hA,hp,hq,hpP,hnpD,hcop,huc,hqQ,hqv,hx,hDu,hbal,hval,hqval,huv,hbig⟩
    rcases le_or_gt v Q with hl | hl
    · exact hb.narrow_impossible hl
    · exact hb.wide_impossible hl
  have hDX : D*(P*u)<2*(P*Q) := by
    linarith only [congrArg (fun z => P*z) hDu,Nat.mul_lt_mul_of_pos_left hav hP]
  apply Nat.lt_of_mul_lt_mul_left (a:=D^3)
  calc D^3*((P*u)*(Q*v))^3 = (D*(P*u))^3*Q^3*v^3 := by ring
    _ < (2*(P*Q))^3*Q^3*v^3 := by
      exact Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hDX (by decide)) (by positivity))
        (by positivity)
    _ ≤ (2*(P*Q))^3*Q^3*(64*D^3*P^4*Q) := Nat.mul_le_mul_left _ hmain
    _ = D^3*(512*(P*Q)^7) := by ring

end DicksonNielsen

