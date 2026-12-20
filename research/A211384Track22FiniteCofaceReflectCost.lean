import A211384Track22FiniteCofaceReflectPayment

/-!
# Bounding a greedy multiplier by exceptional factors and earlier loss denominators
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def ReflectCost (q r x b : Nat) :=
  ∀ s v, IsPrime s → s≠r → q*x=s*v → 1<v → lossDiv s r v∣b

theorem Peak.reflect_cost (h : Peak p q (r*x)) (hr : IsPrime r)
    (hn : r≠q) (hx : 1<x)
    (he : a (q*(r*x))=modulus (q*(r*x))) (hb : 0<b)
    (hd : ReflectCost q r x b) : Nat.gcd (multiplier (q*x)) (Q r x)∣b := by
  have hm := mul_pos_of_step (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.right.large)
    (Nat.zero_lt_of_lt hx))
  by_contra! hh
  obtain ⟨t,k,ht,hk,hu,hw⟩ := corner_factor (Nat.gcd_pos_of_pos_left (Q r x) hm) hb hh
  obtain ⟨s,v,hs,hsr,hv,hv',_,hl,_⟩ := h.reflect_power_rise hr hn hx he ht hk
    (Nat.dvd_trans hu (Nat.gcd_dvd_left ..)) (Nat.dvd_trans hu (Nat.gcd_dvd_right ..))
  exact hw (Nat.dvd_trans hl (hd s v hs hsr hv hv'))

theorem Peak.reflect_multiplier (h : Peak p q (r*x)) (hr : IsPrime r)
    (hn : r≠q) (hx : 1<x)
    (he : a (q*(r*x))=modulus (q*(r*x))) (hb : 0<b)
    (hd : ReflectCost q r x b) : multiplier (q*x)∣cofaceFree q (r*x) x*b := by
  have hq := h.pair.right
  have hv := lt_trans hx (lt_index hq.large (Nat.zero_lt_of_lt hx))
  have hm := mul_pos_of_step (Nat.zero_lt_of_lt hv)
  rw [coface_free_eq (Nat.zero_lt_of_lt hq.large) (Nat.zero_lt_of_lt hx)]
  have ht := (multiplier_deletions hv).mp (dvd_refl _) q x hq rfl
  have hu := corner_strip_pair (q_pos (Nat.zero_lt_of_lt hq.large)
    (Nat.zero_lt_of_lt hx)) hm ht (b:=Q r x)
  have hl := Nat.mul_dvd_mul hu (h.reflect_cost hr hn hx he hb hd)
  rwa [residual_mul] at hl

end A211384Rounding
#print axioms A211384Rounding.Peak.reflect_cost
#print axioms A211384Rounding.Peak.reflect_multiplier
