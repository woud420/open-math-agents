import A211384SuperTripleDualRun

/-!
# Two exact products and a divisibility test at a fall

When the common factor has size four the terms at p(p−1) and
q(q−1) attain their minimum possible values. The doubling quotients
at p and q then divide the preceding terms. Both are therefore odd.
-/

namespace SuperGrowth.Triple.Dual
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open PairWindow
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000
variable {p q n t : ℕ}

theorem least_product (hp : p.Prime) (hl : 3≤p)
    (h : a (p*(p-1))<2*(a p*a (p-1))) :
    a (p*(p-1))=a p*a (p-1) ∧ Q 2 p ∣ a (p-1) := by
  have hc : (a p).Coprime (a (p-1)) := by
    rw [OMA.A211384.prime_increment _ hl hp, Nat.coprime_self_add_left]
    exact Nat.coprime_one_left _
  obtain ⟨c,hc'⟩ := hc.mul_dvd_of_dvd_of_dvd
    (term_dvd (dvd_mul_right p (p-1))) (term_dvd (dvd_mul_left (p-1) p))
  have hh := apos (Nat.mul_pos hp.pos (by omega : 0<p-1))
  have he : a (p*(p-1))=a p*a (p-1) := by
    have h' : c<2 := by
      rw [hc',mul_comm _ c] at h
      exact Nat.lt_of_mul_lt_mul_right h
    interval_cases c <;> simp at hc' <;> omega
  have hd : a (2*p) ∣ a (p*(p-1)) := by
    have := hp.eq_two_or_odd
    rw [mul_comm 2]
    exact term_dvd (Nat.mul_dvd_mul_left p (by omega))
  rw [he,←mul_Q,mul_comm _ (a p)] at hd
  exact ⟨he,Nat.dvd_of_mul_dvd_mul_left (apos hp.pos) hd⟩

theorem saturation (hp : p.Prime) (hq : q.Prime) (hl : 5≤p) (ho : p<q)
    (hu : q≤2*p) (hv : Q 2 (p*q)≤3)
    (hprev : ∀ t, 8≤t → t<p*q → 4≤Q 2 t) (hg : (a p).gcd (a q)=4) :
    a (p*(p-1))=a p*a (p-1) ∧ Q 2 p∣a (p-1) ∧
    a (q*(q-1))=a q*a (q-1) ∧ Q 2 q∣a (q-1) := by
  have hm := Nat.mul_le_mul hl (show 4≤p-1 by omega)
  have hn := Nat.mul_lt_mul_of_pos_left (show p-1<q by omega) hp.pos
  have hw : Q 2 (p*q)<Q 2 (p*q-1) := by
    have := hprev (p*q-1) (by omega) (by omega)
    omega
  have h₀ := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left ho hp.pos)
    (by decide : 0<2)
  rw [←sq] at h₀
  have h₁ := Nat.mul_le_mul_right (a (p^2))
    (hprev (p^2) (by rw [sq];exact (show 8≤5*5 by decide).trans (Nat.mul_le_mul hl hl))
      (by omega))
  rw [mul_Q] at h₁
  have h₂ := (Nat.mul_le_mul_left 4 (Plateau.square (by omega) hp)).trans_lt
    (h₁.trans_lt (increasing h₀))
  have h₃ := (semi_cap hp hq hv hw).1
  rw [hg] at h₃
  obtain ⟨h₄,h₅⟩ := small_range hp hq hl ho hu hv hw hg
  have hp₀ : a (p*(p-1)) < 2*(a p*a (p-1)) := by
    have hh := Nat.mul_le_mul_right (a (p*(p-1))) (hprev (p*(p-1)) (by omega) hn)
    rw [mul_Q] at hh
    have := increasing (show 2*(p*(p-1))<2*(p*q) by omega)
    omega
  have hq₀ : a (q*(q-1)) < 2*(a q*a (q-1)) := by
    have hh : 16*a p < 9*a q := by
      apply Nat.lt_of_mul_lt_mul_left (a:=a p)
      rw [mul_left_comm,mul_left_comm (a p) 9,←sq]
      omega
    have hb := OMA.A211384.prime_increment q (by omega) hq
    have ha := increasing.monotone hl
    rw [show a 5 = 7 by decide] at ha
    have hj := Nat.mul_lt_mul_of_pos_right (show 9*a p<8*a (q-1) by omega) (apos hq.pos)
    rw [mul_assoc,mul_assoc,mul_comm (a (q-1))] at hj
    have hi := increasing (show q*(q-1)<2*(p*q) by
      rw [←mul_assoc,mul_comm q]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hq.pos)
    omega
  obtain ⟨hp₁,hp₂⟩ := least_product hp (by omega) hp₀
  exact ⟨hp₁,hp₂,least_product hq (by omega) hq₀⟩

end SuperGrowth.Triple.Dual
#print axioms SuperGrowth.Triple.Dual.saturation
