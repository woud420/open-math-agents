import A211384Aligned22Square

/-!
# A genuine smaller unit step for every prime exponent on the predecessor
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

theorem saturated_lower (h : Aligned n p q l V) (hv : V=a l) (ho : ¬2∣l) :
    Bad (l+1) ∧ Earlier n := by
  obtain ⟨hp,hl,_⟩ := h.limits
  have h₀ : a (l+1) = a l+1 := by
    have hh := Nat.le_of_dvd (show 0<V+1 by omega) h.quotients.2.2.2.2.1
    have := increasing (show l<l+1 by omega)
    omega
  have h₁ : 101<l+1 := by
    by_contra! hh
    have ha := small_growth (show 3≤l+1 by omega) hh (by omega : 600≤p)
    rw [←h.first,h.top,h₀,mul_comm (a p),hv] at ha
    omega
  have h₂ := Nat.not_prime_of_dvd_of_ne (show 2∣l+1 by omega) (by decide) (by omega)
  have h₄ : l+1<n := by
    rw [h.first];simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1<p) (Nat.succ_pos l)
  have hb : Bad (l+1) := ⟨by omega,h₂,by omega,by omega,by rwa [Nat.add_sub_cancel]⟩
  exact ⟨hb,l+1,h₄,hb⟩

theorem prime_lower (h : Aligned n p q l V) (hv : V.Prime) :
    Bad (l+1) ∧ Earlier n := by
  have h₀ := h.limits.2.1.trans (increasing.id_le l)
  have h₁ := ((Nat.dvd_prime hv).mp h.quotients.2.2.2.2.2).resolve_left (by omega)
  have h₂ : l.Prime := by
    by_contra! hh
    obtain ⟨d,hd,h₃,h₄⟩ := (Nat.not_prime_iff_exists_dvd_lt h.limits.2.1).mp hh
    have h₅ := increasing h₄
    have := h₃.trans (increasing.id_le d)
    exact ((Nat.dvd_prime hv).mp ((term_dvd hd).trans h.quotients.2.2.2.2.2)).elim
      (by omega) (by omega)
  have h₃ : 2<l := by
    by_contra! hh
    have hl := h.limits.2.1
    have ha := h.quotients.1
    have h₄ := small_growth (show 3≤l+1 by omega) (by omega) (by have := h.limits.1;omega : 600≤p)
    rw [mult_eq (l+1),ha] at h₄
    have := Nat.lt_of_mul_lt_mul_right h₄
    have := increasing (show l<l+1 by omega)
    omega
  exact h.saturated_lower h₁.symm (by have := h₂.eq_two_or_odd;omega)

theorem prime_power_lower (h : Aligned n p q l V) (hr : r.Prime)
    (hk : k.Prime) (hs : a (n-1)=r^k) : Bad (l+1) ∧ Earlier n := by
  exact h.prime_lower ((h.lower_prime_exponent hr hs hk).1.symm ▸ hr)

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.saturated_lower
#print axioms A211384Reflect19.Aligned.prime_lower
#print axioms A211384Reflect19.Aligned.prime_power_lower
