import A211384BridgeShared

/-!
# Crossed predecessor divisibility

Take S from the earlier prime value and T from the later predecessor.
If each divides the opposite prime-square predecessor, their product
must lose a fixed power of the product of the two original values.
-/

namespace A211384Bridge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 1800000

private theorem overlap {Y E F S T : ℕ} (he : E=F+1)
    (hs : S ∣ E) (ht : T ∣ Y) :
    S.gcd Y * T.gcd F ∣ Y := by
  have h₁ : E.Coprime F := by
    rw [he,Nat.coprime_self_add_left]
    exact Nat.coprime_one_left _
  have h₂ := (h₁.of_dvd_left ((Nat.gcd_dvd_left S Y).trans hs)).of_dvd_right
    (Nat.gcd_dvd_right T F)
  exact h₂.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right ..) ((Nat.gcd_dvd_left ..).trans ht)

theorem Early.crossed {p q H J S T : ℕ} (hp : Early p H) (hq : Early q J)
    (he : a q=a (q-1)+1)
    (hb : a (p^2-1)=(a p-1)*(a p*H+1)) (hc : a (q^2-1)=(a q-1)*(a q*J+1))
    (hs : 0<S) (ht : 0<T) (hs' : S ∣ a q) (ht' : T ∣ a p-1)
    (hd : S ∣ a (p^2-1)) (hd' : T ∣ a (q^2-1)) (hx : a p=a (p-1)+1) :
    (S*T)^100 < (a q*(a p-1))^81 := by
  obtain ⟨_,_,_,_,_,s⟩ := hp.twist
  obtain ⟨_,_,_,_,_,t⟩ := hq.twist
  have hX := s.pos.1
  have hE := t.pos.1
  have hy : 0<a p-1 := by omega
  have hf : 0<a (q-1) := by omega
  have hz : 0<a q := by omega
  have h₀ := hp.shared hq hb hs hd (dvd_mul_of_dvd_left hs' _)
  have h₁ := hq.shared hp hc ht hd' (dvd_mul_of_dvd_right
    (show T ∣ a (p-1) by simpa [hx] using ht') _)
  rw [show a q-1=a (q-1) by omega] at h₁
  have hg := Nat.gcd_pos_of_pos_left (a p-1) hs
  have hg' := Nat.gcd_pos_of_pos_left (a (q-1)) ht
  have h₂ := lmono (Nat.mul_pos hg hg') (Nat.le_of_dvd hy (overlap he hs' ht'))
  rw [lmul hg hg'] at h₂
  have h₃ := lmono hg' ((Nat.le_of_dvd hf (Nat.gcd_dvd_right ..)).trans
    (show a (q-1)≤a q by omega))
  have h₄ := lmono hs (Nat.le_of_dvd hz hs')
  have h₅ := lmono (Nat.lt_trans Nat.zero_lt_one hX) (show a p≤2*(a p-1) by omega)
  rw [lmul (by decide) hy] at h₅
  by_contra! h
  have h₆ := lmono (pow_pos (Nat.mul_pos hz hy) 81) h
  rw [lpow,lpow,lmul hz hy,lmul hs ht] at h₆
  norm_num at h₆
  linarith only [h₀,h₁,h₂,h₃,h₄,h₅,h₆,hq.large,hq.upper,lpos hE]

theorem Early.no_crossed {p q H J : ℕ} (hp : Early p H) (hq : Early q J)
    (hp' : p.Prime) (hq' : q.Prime) (hp₀ : 3≤p) (hq₀ : 3≤q)
    (hb : a (p^2-1)=(a p-1)*(a p*H+1)) (hc : a (q^2-1)=(a q-1)*(a q*J+1))
    (hd : q ∣ p^2-1) (hd' : p-1 ∣ q^2-1) : False := by
  have hx := OMA.A211384.prime_increment p hp₀ hp'
  have he := OMA.A211384.prime_increment q hq₀ hq'
  have hy := A211384ABC.pos (p-1) (by omega)
  have hz := A211384ABC.pos q hq'.pos
  have h := hp.crossed hq he hb hc hz hy dvd_rfl (by simp [hx])
    (term_dvd hd) (term_dvd hd') hx
  rw [show a p-1=a (p-1) by omega] at h
  exact h.not_ge (Nat.pow_le_pow_right (Nat.mul_pos hz hy) (by decide))

theorem Early.no_double {p q H J : ℕ} (hp : Early p H) (hq : Early q J)
    (hp' : p.Prime) (hq' : q.Prime) (hq₀ : 3≤q) (hpq : p+1=2*q)
    (hb : a (p^2-1)=(a p-1)*(a p*H+1)) (hc : a (q^2-1)=(a q-1)*(a q*J+1)) :
    False := by
  apply hp.no_crossed hq hp' hq' (by omega) hq₀ hb hc
  · rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1,hpq]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have h := hq'.odd_of_ne_two (by omega)
  obtain ⟨k,hk⟩ := h
  rw [show q^2-1=(q-1)*(q+1) by rw [mul_comm];simpa using Nat.pow_two_sub_pow_two q 1]
  refine ⟨k+1,?_⟩
  rw [show p-1=2*(q-1) by omega,show q+1=2*(k+1) by omega]
  ring

#print axioms Early.crossed
#print axioms Early.no_double

end A211384Bridge
