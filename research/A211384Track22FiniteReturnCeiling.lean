import A211384Track22FiniteSquareCharge
import A211384Track22FiniteSquareTripling

/-!
# A reset quotient estimate at every odd multiplier, including the tripling boundary
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

open private flat_log_cost from A211384Track22FiniteSquareFlatCost
open private pack_charge packExtras from A211384Track22FiniteSquareCharge
open private TriplingCap.iterate from A211384Track22FiniteSquareTripling

variable {e : Nat}

theorem Prior.return_cap (h : Prior n) (he : 11≤e) (hn : 3*e≤n) (hk : 3≤k)
    (hv : Q 3 e≤k) : TriplingCap e k := by
  refine ⟨by omega,hk,?_⟩
  intro d hd hy
  by_cases hh : d=1
  · subst d;rw [show Q 2 1=3 by decide];exact hk
  have hit : ∃ m, 0<m ∧ ¬2∣m ∧ e≤m*d ∧ 2*(m*d)<3*e := by
    by_cases ht : 4*d≤e
    · obtain ⟨m,hm,ho,h₁,h₂⟩ := odd_above hd (by omega : 0<e)
      exact ⟨m,hm,ho,h₁,by omega⟩
    exact ⟨5,by decide,by decide,by omega,by omega⟩
  obtain ⟨m,hm,ho,h₁,h₂⟩ := hit
  have h₃ := h.row (by decide : 0<2) hm (by omega : 1<d) (.inr ho) (by omega)
  have h₄ := Nat.mul_le_mul_right (a e) hv
  rw [quot] at h₄
  apply Nat.le_trans h₃
  apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos hm hd))
  rw [quot]
  exact Nat.le_trans (term_mono h₂.le) (Nat.le_trans h₄ (Nat.mul_le_mul_left k (term_mono h₁)))

private theorem TriplingCap.return_extras (h : TriplingCap (q*z) b) (hq : 0<q)
    (ht : 1<s) (hx : 0<x) (he : s*x=z)
    (hl : ∀ r ∈ x.primeFactors, s≤r) :
    0<packExtras q s x ∧ packExtras q s x≤b^(2*Nat.log 2 x) := by
  have aux (r : Nat) (hr : r∈x.primeFactors.erase s) :
      0<Q s (q*(x/r)) ∧ Q s (q*(x/r))≤b^(Nat.log 2 s+1) := by
    obtain ⟨hi,hw⟩ := Finset.mem_erase.mp hr
    obtain ⟨_,hd,_⟩ := Nat.mem_primeFactors.mp hw
    have hu : 0<x/r := Nat.pos_of_mul_pos_left (by rw [Nat.mul_div_cancel' hd];exact hx : 0<r*(x/r))
    have hv := Nat.mul_le_mul_right (s*(q*(x/r))) (show 2≤r by have := hl r hw;omega)
    rw [Nat.mul_left_comm s q,Nat.mul_left_comm r q,Nat.mul_left_comm r s,Nat.mul_div_cancel' hd,he,Nat.mul_left_comm q s] at hv
    have hn := TriplingCap.iterate h (Nat.mul_pos hq hu)
      (Nat.mul_le_mul_right (q*(x/r)) (Nat.lt_pow_succ_log_self (by decide : 1<2) s).le) hv
    exact ⟨q_pos (by omega) (Nat.mul_pos hq hu),Nat.le_of_mul_le_mul_right
      (by rw [quot];exact hn) (positive (Nat.mul_pos hq hu))⟩
  refine ⟨Finset.prod_pos (fun r hr => (aux r hr).1),?_⟩
  have hi := Finset.prod_le_prod (fun r _ => Nat.zero_le (Q s (q*(x/r))))
    (fun r hr => (aux r hr).2)
  rw [Finset.prod_const,←Nat.pow_mul] at hi
  have hp : 0<b := by have := h.large;omega
  refine Nat.le_trans hi (Nat.pow_le_pow_right hp ?_)
  have hj := Nat.le_log_of_pow_le (by decide : 1<2) (by omega : 2^1≤s)
  have hk := Nat.mul_le_mul (by omega : Nat.log 2 s+1≤2*Nat.log 2 s)
    (Finset.card_le_card (Finset.erase_subset s x.primeFactors))
  rw [Nat.mul_assoc] at hk
  exact Nat.le_trans hk (Nat.mul_le_mul_left 2 (flat_log_cost ht hx hl))

theorem Peak.return_ceiling (h : Peak p q z) (hp : 3≤p) (hz : 26≤z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b)
    : Q z q≤Q p (q*z)^(3*Nat.log 2 z-1) := by
  have hq := h.pair.right.large
  have hh := Nat.mul_le_mul hq hz
  have hn := Nat.mul_le_mul_right (q*z) hp
  rw [←Nat.mul_assoc p q] at hn
  have h₁ := quotient_spacing (by omega : 0<q*z) (by decide : 0<3) hp
  have h₂ := quotient_spacing (by omega : 0<q*z) (by decide : 0<1) (by omega : 1≤p)
  have h₃ := q_pos (by decide : 0<1) (by omega : 0<q*z)
  have cap := h.before.return_cap (by omega : 11≤q*z) hn
    (by omega : 3≤Q p (q*z)) (by omega)
  let s := z.minFac
  let x := z/s
  have ht : Nat.Prime s := Nat.minFac_prime (by omega)
  have hi := ht.two_le
  have he : s*x=z := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hx : 0<x := Nat.pos_of_mul_pos_left (by omega : 0<s*x)
  have hl (r : Nat) (hr : r∈x.primeFactors) : s≤r := by
    obtain ⟨hr',hd,_⟩ := Nat.mem_primeFactors.mp hr
    apply Nat.minFac_le_of_dvd hr'.two_le
    exact Nat.dvd_trans hd (by rw [←he];exact Nat.dvd_mul_left ..)
  obtain ⟨ha,_,hd⟩ := h.step_resets (by omega) hb hs hf
  have hu := pack_charge hx (prime_iff.mpr ht) h.pair.right
    (by rwa [he]) (by rwa [he])
  rw [he] at hu
  obtain ⟨ha₀,hk⟩ := cap.return_extras (by omega) ht.one_lt hx he hl
  have hr := Nat.le_of_dvd (Nat.mul_pos ha₀ (positive (Nat.mul_pos (by omega) hx))) hu
  have hu' := Nat.mul_le_mul_left q (by have := Nat.mul_le_mul_right x hi;omega : 2*x≤z)
  rw [Nat.mul_left_comm q 2] at hu'
  have hv := Nat.le_mul_of_pos_left x (by omega : 0<s)
  have hm : a (q*x)≤Q p (q*z)^(Nat.log 2 z+1)*a q := by
    apply TriplingCap.iterate cap (by omega) _ hu'
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_trans (by omega : x≤z)
      (Nat.lt_pow_succ_log_self (by decide : 1<2) z).le)
  have hy := Nat.mul_le_mul hk hm
  rw [←Nat.mul_assoc,←Nat.pow_add] at hy
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<q))
  rw [quot,Nat.mul_comm z q]
  refine Nat.le_trans hr (Nat.le_trans hy
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by have := cap.large;omega) ?_)))
  have hv := Nat.mul_le_mul hi (Nat.pow_log_le_self 2 (by omega : x≠0))
  rw [←Nat.pow_succ',he] at hv
  have := Nat.le_log_of_pow_le (by decide : 1<2) hv
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.return_cap
#print axioms A211384Rounding.Peak.return_ceiling
