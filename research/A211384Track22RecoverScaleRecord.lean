import A211384Track22RecoverStripBudget

/-!
# A nearly linear record for the larger of doubling and tripling quotients
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter

variable {K L : ℕ}

theorem scale_record_core (hl : 12 ≤ L) (hh : 80001*L ≤ K) (hk : K ≤ 2^L)
    (he : scaleReady (50*L)) (hw : 2^K ≤ w) (hu : w ≤ 2^(K+1)) :
    ¬ ScaleCap 3 (2^(K-80000*L)) (2*w) := by
  intro h
  obtain ⟨P,f,hf⟩ := strip_supply hl he
  have hb := strip_budget hl hh hw h
  have h₀ : 0 < 2 := by decide
  have h₁ : 4 ≤ 2^(K-37000*L) := Nat.pow_le_pow_right h₀
    (by omega : 2 ≤ K-37000*L)
  have h₂ : 2*2^(K-37000*L) ≤ 2^K := by
    rw [←Nat.pow_succ']
    exact Nat.pow_le_pow_right h₀ (by omega)
  have h₃ : 2*2^(K-37000*L)+2^(K-37006*L) ≤ w := by
    have ha := Nat.pow_le_pow_right h₀ (by omega : K-37006*L ≤ K-37000*L)
    have hx : 4*2^(K-37000*L) ≤ 2^K := by
      rw [show 4=2^2 by decide,←Nat.pow_add]
      exact Nat.pow_le_pow_right h₀ (by omega)
    omega
  have h₄ : 12*K ≤ 2^(2*L) := by
    rw [Nat.mul_comm 2 L,Nat.pow_mul,sq]
    exact Nat.mul_le_mul (by omega) hk
  have h₅ := scale_height_bound h (by omega) hu (Nat.pow_le_pow_right h₀ (Nat.sub_le _ _))
  have ht := hf.force hb (strip_length hl) (Nat.two_pow_pos _) (strip_width hl hh) h₃
    (strip_power_dvd hh) h₁ h₂ h₄ h₅
  exact ht.not_ge (strip_total_cost hl hh hk)

theorem scale_record :
    ∀ᶠ w : ℕ in atTop, ¬ ScaleCap 3
      (2^(Nat.log 2 w-80000*(Nat.log 2 (Nat.log 2 w)+1))) (2*w) := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp scale_ready
  obtain ⟨n,hn⟩ := eventually_atTop.mp (mark_log_eventually 80001 1)
  filter_upwards [eventually_ge_atTop (2^(2^(m+12)+n))] with w hw
  have hk := Nat.le_log_of_pow_le (by decide : 1 < 2) hw
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2)
    (show 2^(m+12) ≤ Nat.log 2 w by omega)
  have hv := hn (Nat.log 2 w) ((Nat.le_add_left n (2^(m+12))).trans hk)
  rw [pow_one] at hv
  exact scale_record_core (by omega) hv.le
    (Nat.lt_pow_succ_log_self (by decide) _).le (hm _ (by omega))
    (Nat.pow_log_le_self _ (Nat.ne_of_gt ((Nat.two_pow_pos _).trans_le hw)))
    (Nat.lt_pow_succ_log_self (by decide) _).le

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.scale_record_core
#print axioms A211384Rounding.LastFall.scale_record
