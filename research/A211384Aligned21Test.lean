import A211384Aligned21Congruence

/-!
# A descent test using only terms at proper indices
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

theorem prime_test (h : Aligned n p q l V)
    (hr : 2≤r) (hs : s.Prime) (hl : r*s=l+1)
    (hd : c∣p-1) (hf : c∣s-1)
    (hz : a c∣ mult s (p-1)-1)
    (hc : a (s*p-1)<a (s*(p-1))+mult s (p-1))
    (hb : a s∣ mult s (p-1) ∨ (V+1)*a s ≤ mult s (p-1)^2)
    (hw : a (n-1)+1<a (n-r)+(a c+1)*mult r (s*(p-1))) :
    Bad (s*p) ∧ Earlier n := by
  have he : mult s (p-1)=mult s p := by
    rcases hb with hb|hb
    · exact (h.prime_round hl hs hc).1.mpr hb
    exact (h.prime_short hl hs hc hb).1.symm
  have h₀ := h.reverse_factor hl
  have h₁ := h₀.1.eq_or_lt.resolve_right (fun hh => (h₀.2.2.mp hh).ne he)
  exact h.constant_descent hr hs.two_le hl he hd hf (by rwa [←he]) (by rwa [h₁])

theorem odd_prime_test (h : Aligned n p q l V)
    (hr : 2≤r) (hs : s.Prime) (ho : 2< s) (hl : r*s=l+1)
    (hz : mult s (p-1)%3=1)
    (hc : a (s*p-1)<a (s*(p-1))+mult s (p-1))
    (hb : a s∣ mult s (p-1) ∨ (V+1)*a s ≤ mult s (p-1)^2)
    (hw : a (n-1)+1<a (n-r)+4*mult r (s*(p-1))) :
    Bad (s*p) ∧ Earlier n := by
  have h₀ := h.left.eq_two_or_odd.resolve_left (by have := h.odd;omega)
  have h₁ := hs.eq_two_or_odd.resolve_left (by omega)
  exact h.prime_test hr hs hl (by omega : 2∣p-1) (by omega)
    (by rw [show a 2=3 by decide];omega) hc hb (by rwa [show a 2+1=4 by decide])

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.prime_test
#print axioms A211384Reflect19.Aligned.odd_prime_test
