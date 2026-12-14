module

public import Crossing

@[expose] public section

/- Adapted from Bradley Arthur Taylor, DicksonNielsen.lean, lines 1836–2266.
   The MIT license is in TAYLOR-LICENSE. This file stops at the pair-selection
   lemma, independent of any subsequent local estimates. -/

namespace DicksonNielsen

def TwoComponentEstimate : Prop :=
  ∀ {N M p q a e : Nat},
    IsOddPerfect N → IsPrime p → p % 2 = 1 → IsPrime q → q % 2 = 1 →
    p ≠ q → 0 < M → 1 ≤ a → 1 ≤ e → N = M * p ^ a * q ^ e →
    Nat.gcd M (p ^ a) = 1 → Nat.gcd M (q ^ e) = 1 →
    N ^ 3 < (M * q * p) ^ 10

set_option maxHeartbeats 3000000 in
theorem close_five_sixths (localBound : TwoComponentEstimate)
    {N : Nat} (hperf : IsOddPerfect N) :
    N ^ 3 < (2 ^ (2 ^ (2 * omega N - 2))) ^ 10 := by
  let k := omega N
  have hk3 : 3 ≤ k := omega_ge_three hperf
  have hinit_hv : ValidState N [] [] (primeFactors N) :=
    ⟨by simpa using strictlyInc_nodup (strictlyInc_primeFactors N), fun p => by simp⟩
  have hinit_ne : primeFactors N ≠ [] := by
    intro h
    have h0 : omega N = 0 := by unfold omega; simp [h]
    omega
  have hinit_A : stateA N [] [] ≤ 2 ^ (2 ^ (2 * ([] : List Nat).length + ([] : List Nat).length)) := by
    unfold stateA; simp [blockProd, sigma_one, listProd]
  have hinit_B : stateB N [] [] ≤ 2 ^ (2 ^ (2 * ([] : List Nat).length + ([] : List Nat).length)) := by
    unfold stateB; simp [blockProd, listProdPred]
  rcases alternating_to_final_up hperf (2 * (primeFactors N).length + 0) [] [] (primeFactors N)
      hinit_hv hinit_ne rfl hinit_A hinit_B with
    ⟨T, D, hv, hs1, hB_lt_A, hA_lt, hs1_prev⟩
  let s := D.length
  let A_star := stateA N T D
  let B_star := stateB N T D
  have hsub := validState_sub hv
  have hnd := validState_nodups hv
  have hlen_TD : T.length + s = k := by
    have := validState_len hv; simp at this; exact this
  have hT_pr : ∀ p ∈ T, IsPrime p := fun p hp => (odd_prime_of_mem_primeFactors hperf (hsub.1 p hp)).1
  have hD_odd : ∀ p ∈ D, IsPrime p ∧ p % 2 = 1 ∧ 3 ≤ p := fun p hp =>
    odd_prime_of_mem_primeFactors hperf (hsub.2.1 p hp)
  have hA_ge_prod : blockProd N T * listProd D ≤ A_star := by
    unfold A_star stateA
    exact Nat.mul_le_mul_right _ (sigma_ge_self (blockProd_pos hT_pr))
  -- Split on s = 1, s = 2, and s ≥ 3!
  by_cases hs_eq1 : s = 1
  · -- CASE s = 1: N = M_old * Q^E < 2 * M_old^2, and 2 * M_old ≤ 2^(2^(2*k - 2))!
    have hM_bd := hs1_prev hs_eq1
    cases hDc : D with
    | nil => simp [s, hDc] at hs_eq1
    | cons Q tl =>
      cases tl with
      | cons _ _ => simp [s, hDc] at hs_eq1
      | nil =>
        have hQ_mem : Q ∈ primeFactors N := hsub.2.1 Q (by rw [hDc]; exact List.Mem.head [])
        have ⟨hQp, _, hQ3⟩ := odd_prime_of_mem_primeFactors hperf hQ_mem
        let M := blockProd N T
        let E := vp Q N
        have hE1 : 1 ≤ E := vp_pos_of_dvd hQp hperf.1 ((mem_primeFactors_iff hperf.1).mp hQ_mem).2
        have hM_pos : 0 < M := blockProd_pos hT_pr
        have hN_fac : N = M * Q ^ E := by
          calc N = blockProd N (primeFactors N) := eq_blockProd_primeFactors hperf.1
            _ = blockProd N (T ++ D ++ []) :=
                blockProd_eq_of_nodup_iff (strictlyInc_nodup (strictlyInc_primeFactors N)) hv.nd (fun p => (hv.mem_iff p).symm)
            _ = M * Q ^ E := by simp only [List.append_nil, hDc, blockProd_append, blockProd, Nat.mul_one]; rfl
        have hcop : Nat.gcd M (Q ^ E) = 1 := by
          have h1 := List.nodup_append.mp (by simpa [hDc] using hv.nd : (T ++ [Q]).Nodup)
          exact Nat.Coprime.pow_right E (Nat.Coprime.symm (coprime_prime_blockProd hQp hT_pr (fun h => h1.2.2 Q h Q (List.Mem.head []) rfl)))
        have hQE_dvd : Q ^ E ∣ sigma M := by
          have hsig := sigma_mul_coprime hM_pos (Nat.pow_pos (by omega : 0 < Q)) hcop
          rw [sigma_prime_pow hQp E, ← hN_fac, hperf.2.2, hN_fac] at hsig
          have h1 : Q ^ E ∣ sigmaPow Q E * sigma M := ⟨2 * M, by rw [Nat.mul_comm, ← hsig]; ac_rfl⟩
          exact Nat.Coprime.dvd_of_dvd_mul_left (coprime_prime_pow_sigmaPow hQp E) h1
        have hsigM_lt : sigma M < 2 * M := by
          have hsig := sigma_mul_coprime hM_pos (Nat.pow_pos (by omega : 0 < Q)) hcop
          rw [sigma_prime_pow hQp E, ← hN_fac, hperf.2.2, hN_fac] at hsig
          have h1 : sigma M * Q ^ E < (2 * M) * Q ^ E := by
            calc sigma M * Q ^ E < sigma M * sigmaPow Q E := Nat.mul_lt_mul_of_pos_left (sigmaPow_gt_pow hE1) (sigma_pos hM_pos)
              _ = 2 * (M * Q ^ E) := hsig.symm
              _ = (2 * M) * Q ^ E := by ac_rfl
          exact Nat.lt_of_mul_lt_mul_right h1
        have hQE_lt : Q ^ E < 2 * M := Nat.lt_of_le_of_lt (Nat.le_of_dvd (sigma_pos hM_pos) hQE_dvd) hsigM_lt
        have h2N_lt : 2 * N < (2 * M) ^ 2 := by
          rw [Nat.pow_two]
          calc 2 * N = 2 * (M * Q ^ E) := congrArg (2 * ·) hN_fac
            _ = (2 * M) * Q ^ E := by ac_rfl
            _ < (2 * M) * (2 * M) := Nat.mul_lt_mul_of_pos_left hQE_lt (by omega)
        have hl : N < (2 ^ (2 ^ (2 * k - 2))) ^ 2 :=
          Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left N (by decide : 0 < 2)) h2N_lt)
            (Nat.pow_le_pow_left hM_bd 2)
        calc N ^ 3 < ((2 ^ (2 ^ (2 * k - 2))) ^ 2) ^ 3 :=
                Nat.pow_lt_pow_left hl (by decide)
          _ = (2 ^ (2 ^ (2 * k - 2))) ^ (2 * 3) := (Nat.pow_mul _ _ _).symm
          _ ≤ (2 ^ (2 ^ (2 * k - 2))) ^ 10 :=
                Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (by decide)
  · -- Now s ≥ 2! Sort D by increasing yVal N: D_s = sortBy (yVal N) D!
    have hs2 : 2 ≤ s := by omega
    let D_s := sortBy (yVal N) D
    let ys_all := D_s.map (yVal N)
    have hDs_len : D_s.length = s := sortBy_length (yVal N) D
    have hys_len : ys_all.length = s := by dsimp [ys_all]; rw [List.length_map, hDs_len]
    have hDs_nd : D_s.Nodup := nodup_sortBy (yVal N) hnd.2.1
    have hDs_mem : ∀ p, p ∈ D_s ↔ p ∈ D := fun p => mem_sortBy_iff (yVal N) p D
    have hDs_odd : ∀ p ∈ D_s, IsPrime p ∧ p % 2 = 1 ∧ 3 ≤ p := fun p hp => hD_odd p ((hDs_mem p).mp hp)
    have hys_inc : Nondecreasing ys_all := nondecreasing_map_sortBy (yVal N) D
    have hys_ge2 : ∀ y ∈ ys_all, 2 ≤ y := by
      intro y hy; rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
      unfold yVal; exact Nat.le_trans (hDs_odd p hp).1.1 (Nat.le_self_pow (by omega) p)
    have hrat_final : A_star * listProdPred ys_all = B_star * listProd ys_all := by
      have h := state_ratio_eq hperf hv
      simp only [blockProd, sigma_one, Nat.mul_one] at h
      have heq1 : listProd ys_all = listProd (D.map (yVal N)) :=
        listProd_map_eq_of_nodup_iff (yVal N) hDs_nd hnd.2.1 hDs_mem
      have heq2 : listProdPred ys_all = listProdPred (D.map (yVal N)) :=
        listProdPred_map_eq_of_nodup_iff (yVal N) hDs_nd hnd.2.1 hDs_mem
      rw [heq1, heq2]; exact h.symm
    -- Split D_s = L_small ++ [p_prev, Q]!
    let L_small := D_s.take (s - 2)
    let p_prev := D_s[s - 2]'(by omega)
    let Q := D_s[s - 1]'(by omega)
    have hDs_split : D_s = L_small ++ [p_prev, Q] := by
      have h1 := List.take_append_drop (s - 2) D_s
      have h2 := List.drop_eq_getElem_cons (i := s - 2) (l := D_s) (by omega)
      have h3 := List.drop_eq_getElem_cons (i := s - 1) (l := D_s) (by omega)
      have h4 : D_s.drop s = [] := List.drop_of_length_le (by omega)
      have hs_1 : s - 2 + 1 = s - 1 := by omega
      have hs_2 : s - 1 + 1 = s := by omega
      rw [← h1, h2, hs_1, h3, hs_2, h4]
    have hp_mem_Ds : p_prev ∈ D_s := List.getElem_mem (by omega)
    have hQ_mem_Ds : Q ∈ D_s := List.getElem_mem (by omega)
    have ⟨hp_pr, hp_odd, hp3⟩ := hDs_odd p_prev hp_mem_Ds
    have ⟨hQ_pr, hQ_odd, hQ3⟩ := hDs_odd Q hQ_mem_Ds
    have hpQ_ne : p_prev ≠ Q := by
      have hnd2 : [p_prev, Q].Nodup := (List.nodup_append.mp (hDs_split ▸ hDs_nd)).2.1
      intro heq; rcases List.nodup_cons.mp hnd2 with ⟨hnot, _⟩
      exact hnot (by simp [heq])
    -- Set M_small = blockProd N (T ++ L_small), a = vp p_prev N, E = vp Q N!
    let M_small := blockProd N (T ++ L_small)
    let a := vp p_prev N
    let E := vp Q N
    have hL_pr : ∀ r ∈ L_small, IsPrime r := fun r hr => (hDs_odd r (List.mem_of_mem_take hr)).1
    have hTL_pr : ∀ r ∈ T ++ L_small, IsPrime r := fun r hr => by
      rcases List.mem_append.mp hr with h | h; exact hT_pr r h; exact hL_pr r h
    have hM_pos : 0 < M_small := blockProd_pos hTL_pr
    have ha1 : 1 ≤ a := vp_pos_of_dvd hp_pr hperf.1 ((mem_primeFactors_iff hperf.1).mp (hsub.2.1 p_prev ((hDs_mem p_prev).mp hp_mem_Ds))).2
    have hE1 : 1 ≤ E := vp_pos_of_dvd hQ_pr hperf.1 ((mem_primeFactors_iff hperf.1).mp (hsub.2.1 Q ((hDs_mem Q).mp hQ_mem_Ds))).2
    -- Factor N = M_small * p_prev^a * Q^E and coprimality:
    have hT_Ds_nd : (T ++ D_s).Nodup := by
      have h1 := List.nodup_append.mp (by simpa using hv.nd : (T ++ D).Nodup)
      exact List.nodup_append.mpr ⟨h1.1, hDs_nd, fun x hx y hy => h1.2.2 x hx y ((hDs_mem y).mp hy)⟩
    have hsplit_all : T ++ D_s = (T ++ L_small) ++ [p_prev, Q] := by
      rw [hDs_split, List.append_assoc]
    have hN_fac : N = M_small * p_prev ^ a * Q ^ E := by
      calc N = blockProd N (primeFactors N) := eq_blockProd_primeFactors hperf.1
        _ = blockProd N (T ++ D_s) :=
            blockProd_eq_of_nodup_iff (strictlyInc_nodup (strictlyInc_primeFactors N)) hT_Ds_nd (fun r => by
              have := hv.mem_iff r; simp only [List.append_nil, List.mem_append] at this ⊢
              rw [hDs_mem]; exact this.symm)
        _ = blockProd N ((T ++ L_small) ++ [p_prev, Q]) := by rw [hsplit_all]
        _ = M_small * p_prev ^ a * Q ^ E := by
            rw [blockProd_append]; simp only [blockProd, Nat.mul_one, Nat.mul_assoc]; rfl
    have hdisj_all := (List.nodup_append.mp (hsplit_all ▸ hT_Ds_nd)).2.2
    have hcop_Mp : Nat.gcd M_small (p_prev ^ a) = 1 :=
      Nat.Coprime.pow_right a (Nat.Coprime.symm (coprime_prime_blockProd hp_pr hTL_pr
        (fun h => hdisj_all p_prev h p_prev (List.Mem.head [Q]) rfl)))
    have hcop_MQ : Nat.gcd M_small (Q ^ E) = 1 :=
      Nat.Coprime.pow_right E (Nat.Coprime.symm (coprime_prime_blockProd hQ_pr hTL_pr
        (fun h => hdisj_all Q h Q (List.Mem.tail p_prev (List.Mem.head [])) rfl)))
    -- Invoke Lemma 2 (Universal Prime-Power Squeeze)!
    have hl := localBound hperf hp_pr hp_odd hQ_pr hQ_odd hpQ_ne hM_pos ha1 hE1 hN_fac hcop_Mp hcop_MQ
    -- Key inequality relating M_small, Q, p_prev, L_small, and A_star:
    --   M_small * Q * p_prev * (listProd L_small)^2 ≤ A_star * listProd (L_small.map (yVal N))!
    have hM_bound_core : M_small * Q * p_prev * (listProd L_small) ^ 2 ≤
        A_star * listProd (L_small.map (yVal N)) := by
      have hD_prod : listProd D = listProd L_small * p_prev * Q := by
        rw [listProd_eq_of_nodup_iff hnd.2.1 hDs_nd (fun p => (hDs_mem p).symm),
            hDs_split, listProd_append]
        simp only [listProd, Nat.mul_one]; ac_rfl
      have hL_y : listProd L_small * blockProd N L_small = listProd (L_small.map (yVal N)) := by
        have hgen : ∀ L : List Nat, listProd L * blockProd N L = listProd (L.map (yVal N)) := by
          intro L; induction L with
          | nil => simp [listProd, blockProd]
          | cons r tl ihl =>
            simp only [List.map_cons, listProd, blockProd]
            calc (r * listProd tl) * (r ^ vp r N * blockProd N tl)
                = (r ^ vp r N * r) * (listProd tl * blockProd N tl) := by ac_rfl
              _ = yVal N r * listProd (tl.map (yVal N)) := by rw [← yVal_eq_mul, ihl]
        exact hgen L_small
      dsimp [M_small]
      rw [blockProd_append, Nat.pow_two]
      calc blockProd N T * blockProd N L_small * Q * p_prev * (listProd L_small * listProd L_small)
          = (blockProd N T * (listProd L_small * p_prev * Q)) * (listProd L_small * blockProd N L_small) := by ac_rfl
        _ = (blockProd N T * listProd D) * listProd (L_small.map (yVal N)) := by rw [hD_prod, hL_y]
        _ ≤ A_star * listProd (L_small.map (yVal N)) := Nat.mul_le_mul_right _ hA_ge_prod
    have hwb : M_small * Q * p_prev ≤ A_star ^ (2 ^ (s - 2)) := by
      by_cases hs_eq2 : s = 2
      · -- SUBCASE s = 2!
        have hL_nil : L_small = [] := by dsimp [L_small]; rw [hs_eq2]; simp
        have hM_le : M_small * Q * p_prev ≤ A_star := by
          have h := hM_bound_core
          rw [hL_nil] at h; simpa [listProd] using h
        simpa [hs_eq2] using hM_le
      · -- SUBCASE s ≥ 3!
        have hs3 : 3 ≤ s := by omega
        -- Show A_star ≥ 105 and A_star ≥ s + 2!
        have hA_ge_s2 : s + 2 ≤ A_star := by
          have h1 : 3 ^ s ≤ listProd D := odd_primes_prod_ge_three_pow (fun p hp => (hD_odd p hp).2.2)
          have h2 : listProd D ≤ A_star := by
            have hT1 : 1 ≤ blockProd N T := blockProd_pos hT_pr
            calc listProd D = 1 * listProd D := (Nat.one_mul _).symm
              _ ≤ blockProd N T * listProd D := Nat.mul_le_mul_right _ hT1
              _ ≤ A_star := hA_ge_prod
          have h3 : s + 2 ≤ 3 ^ s := by
            have hgen : ∀ n, 3 ≤ n → n + 2 ≤ 3 ^ n := by
              intro n; induction n with
              | zero => omega
              | succ n ihn =>
                intro h
                by_cases h3 : n = 2
                · subst h3; decide
                · have := ihn (by omega); rw [Nat.pow_succ]; omega
            exact hgen s hs3
          omega
        have hA_ge_105 : 105 ≤ A_star := by
          let p₁ := D_s[0]'(by omega)
          have hp1_mem : p₁ ∈ L_small := by
            dsimp [L_small]
            have h := List.getElem_mem (l := D_s.take (s - 2)) (n := 0) (by rw [List.length_take_of_le (by omega)]; omega)
            have heq : (D_s.take (s - 2))[0]'(by rw [List.length_take_of_le (by omega)]; omega) = p₁ := List.getElem_take
            exact heq ▸ h
          have ⟨_, hp1_odd, hp1_3⟩ := hDs_odd p₁ (List.mem_of_mem_take hp1_mem)
          have hdisj_L := (List.nodup_append.mp (hDs_split ▸ hDs_nd)).2.2
          have hp1_ne_pp : p₁ ≠ p_prev := fun h => hdisj_L p₁ hp1_mem p_prev (List.Mem.head [Q]) h
          have hp1_ne_Q : p₁ ≠ Q := fun h => hdisj_L p₁ hp1_mem Q (List.Mem.tail p_prev (List.Mem.head [])) h
          have h105 := distinct_three_odd_primes_prod_ge_105 hp1_odd hp_odd hQ_odd hp1_3 hp3 hQ3 hp1_ne_pp hp1_ne_Q hpQ_ne
          have hL_ge_p1 : p₁ ≤ listProd L_small := by
            have hgen : ∀ L : List Nat, (∀ x ∈ L, 1 ≤ x) → ∀ x ∈ L, x ≤ listProd L := by
              intro L; induction L with
              | nil => intro _ _ h; simp at h
              | cons a tl ihl =>
                intro hpos x hx
                simp only [listProd]
                cases hx with
                | head => exact Nat.le_mul_of_pos_right a (listProd_pos fun z hz => hpos z (List.Mem.tail a hz))
                | tail _ hxt =>
                  calc x ≤ listProd tl := ihl (fun z hz => hpos z (List.Mem.tail a hz)) x hxt
                    _ ≤ a * listProd tl := Nat.le_mul_of_pos_left _ (hpos a (List.Mem.head tl))
            exact hgen L_small (fun r hr => by have := (hL_pr r hr).1; omega) p₁ hp1_mem
          have hD_prod : listProd D = listProd L_small * p_prev * Q := by
            rw [listProd_eq_of_nodup_iff hnd.2.1 hDs_nd (fun p => (hDs_mem p).symm),
                hDs_split, listProd_append]
            simp only [listProd, Nat.mul_one]; ac_rfl
          have hprod_ge : p₁ * p_prev * Q ≤ listProd D := by
            rw [hD_prod]
            exact Nat.mul_le_mul_right Q (Nat.mul_le_mul_right p_prev hL_ge_p1)
          have hT1 : 1 ≤ blockProd N T := blockProd_pos hT_pr
          calc 105 ≤ p₁ * p_prev * Q := h105
            _ ≤ listProd D := hprod_ge
            _ = 1 * listProd D := (Nat.one_mul _).symm
            _ ≤ blockProd N T * listProd D := Nat.mul_le_mul_right _ hT1
            _ ≤ A_star := hA_ge_prod
        -- Also 105 ≤ listProd L_small * p_prev * Q AND 3 ≤ listProd L_small, 15 ≤ p_prev * Q!
        have hQp_ge15 : 15 ≤ p_prev * Q := distinct_two_odd_primes_prod_ge_15 hp_odd hQ_odd hp3 hQ3 hpQ_ne
        have hL_ge3 : 3 ≤ listProd L_small := by
          have h1 := odd_primes_prod_ge_three_pow (L := L_small) (fun r hr => (hDs_odd r (List.mem_of_mem_take hr)).2.2)
          have hlenL : 1 ≤ L_small.length := by dsimp [L_small]; rw [List.length_take_of_le (by omega)]; omega
          exact Nat.le_trans (Nat.le_self_pow (by omega) 3) h1
        have hB_star_pos : 1 ≤ B_star := by
          unfold B_star stateB
          exact Nat.mul_pos (Nat.mul_pos (by decide) (blockProd_pos hT_pr))
            (listProdPred_pos (fun p hp => (hD_odd p hp).1.1))
        -- Invoke final_up_last_step!
        have hlast := final_up_last_step hys_len hs3 hB_star_pos hB_lt_A hA_ge_s2 hA_ge_105 hys_ge2 hys_inc hrat_final
        let A_f := A_star * listProdPred (ys_all.take (s - 2))
        have hAf_4 : A_f < 4 * A_star ^ (2 ^ (s - 2)) := hlast.2.2.2.1
        -- Final Up-phase ratio bound on L_small: 10 * listProd (L_small.map (yVal N)) < 11 * listProdPred (L_small.map (yVal N))!
        have hL_nd : L_small.Nodup := (List.nodup_append.mp (hDs_split ▸ hDs_nd)).1
        have hL_ratio := final_up_ratio_lt_11_10 hperf hL_nd
          (fun p hp => hsub.2.1 p ((hDs_mem p).mp (List.mem_of_mem_take hp)))
        have hys_take_L : ys_all.take (s - 2) = L_small.map (yVal N) := (List.map_take).symm
        -- Combine hM_bound_core with hL_ratio:
        --   10 * M_small * Q * p_prev * (listProd L_small)^2 < 11 * A_f!
        have hM_Af : 10 * (M_small * Q * p_prev * (listProd L_small) ^ 2) < 11 * A_f := by
          dsimp [A_f]; rw [hys_take_L]
          calc 10 * (M_small * Q * p_prev * (listProd L_small) ^ 2)
              ≤ 10 * (A_star * listProd (L_small.map (yVal N))) := Nat.mul_le_mul_left 10 hM_bound_core
            _ = A_star * (10 * listProd (L_small.map (yVal N))) := by ac_rfl
            _ < A_star * (11 * listProdPred (L_small.map (yVal N))) := Nat.mul_lt_mul_of_pos_left hL_ratio (by omega)
            _ = 11 * (A_star * listProdPred (L_small.map (yVal N))) := by ac_rfl
        have hL2 : 9 ≤ (listProd L_small) ^ 2 := by
          rw [Nat.pow_two]; exact Nat.mul_le_mul hL_ge3 hL_ge3
        have hmul := Nat.mul_le_mul_left (M_small * Q * p_prev) hL2
        omega
    have hbase : A_star ^ (2 ^ (s - 2)) ≤ 2 ^ (2 ^ (2 * k - 2)) := by
      have hpw : 2 ^ (2 * k - s) * 2 ^ (s - 2) = 2 ^ (2 * k - 2) := by
        rw [← Nat.pow_add]
        exact congrArg (2 ^ ·) (by omega)
      calc A_star ^ (2 ^ (s - 2)) ≤ (2 ^ (2 ^ (2 * k - s))) ^ (2 ^ (s - 2)) :=
          Nat.pow_le_pow_left (Nat.le_of_lt hA_lt) _
        _ = 2 ^ (2 ^ (2 * k - 2)) := by rw [← Nat.pow_mul, hpw]
    exact Nat.lt_of_lt_of_le hl (Nat.pow_le_pow_left (Nat.le_trans hwb hbase) _)

end DicksonNielsen

