import A211384Track22ActualShiftThreshold

/-!
# Uniformly excluding the endpoint for a fixed row at a prime base
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem shift_separated_limit (p : ℕ) :
    ∃ w, ∀ q z, Peak p q z → z.Prime → 2*p ≤ q → w ≤ p*q*z →
      Q p (q*z-1) ≤ Q p (q*z) ∧
      (∀ t u : ℕ, 1 < t → 0 < u → (p≠2 ∨ ¬2 ∣ u) → u*t=q*z-1 →
        Q p t < Q p z) := by
  obtain ⟨v,hv⟩ := uniform_quotients (a (16*p))
  obtain ⟨w,hw⟩ := all_base_bound (v+16)
  refine ⟨w,?_⟩
  intro q z h hz hq hn
  have hp := h.pair.left.large
  have hx : v+16 < z := lt_of_not_ge fun he => hn.not_gt (hw _ _ _ h he)
  have hl := lt_index hp hz.pos
  have he := separated_peak h hz (by omega) hq (fun t ht ht' =>
    hv _ 2 t h.before (by decide) (by omega) ht')
  refine ⟨he,?_⟩
  intro t u ht hu ho hu'
  have hi := lt_index h.pair.right.large hz.pos
  have hb := h.before.scale h.pair.left ht hu ho (by
    rw [hu',Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  rw [hu'] at hb
  exact (hb.trans he).trans_lt h.loss

theorem shift_before_endpoint (p : ℕ) :
    ∃ w, ∀ q z c, Peak p q z → z.Prime → 2*p ≤ q → w ≤ p*q*z →
      Q p (q*z) < c → c ≤ Q p z →
      ∃ i, (q-2)*z < i ∧ i < q*z ∧ Exit p (q*z) c i ∧
        a (i/stretch p) < a i-a (i-1) ∧ a (i/stretch p) < modulus i := by
  obtain ⟨w,hw⟩ := shift_separated_limit p
  refine ⟨w,?_⟩
  intro q z c h hz hq hn hd hc
  have hp := h.pair.left.large
  have ht : q ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ prime_iff.mp h.pair.right)
  obtain ⟨i,hi,g,hl,ha,hm⟩ := last_shift h (by omega) (by omega) hd hc
  refine ⟨i,hl,lt_of_le_of_ne g.upto ?_,g,ha,hm⟩
  intro h'
  subst i
  exact hd.not_ge (g.high.trans (hw q z h hz hq hn).1)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.shift_separated_limit
#print axioms A211384Rounding.LastFall.shift_before_endpoint
