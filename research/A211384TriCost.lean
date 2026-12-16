import A211384TriCut

/-!
# Uniform descent for simultaneous cofactor bounds
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

open A211384Tri A211384Prong A211384Edge

variable {h m N b q j : ℕ}

theorem Cut.fall (hc : Cut h 2 m 2 2 b) (hp : h.Prime) (hd : 8 ≤ h*m)
    (hn : 2*(h*m) ≤ N) (he : ¬Earlier N) (hb : 0 < b)
    (hv : mult 2 (h*m)=2) (hw : 2 < mult 2 (h*m-1)) :
    h+2*(h/2) < 2*b ∧ (h+2*(h/2) < b ∨
      (a (h*m)=2*M (h*m) ∧ mult 2 (h*m-1)=3 ∧
        M (h*m)≤a (h*m-1) ∧ 3*a (h*m-1)<4*M (h*m))) := by
  have hm : 0 < m := Nat.pos_of_mul_pos_left (by omega : 0 < h*m)
  have hl := drop_at_scale hp hd hn he hv
  rcases (sharp_drop hd hv hw).2 with h₁|h₁
  · have h₂ := (hc.weaken hp (by decide) (by decide : 2*1 ∣ 2*2)).dvd hp hm
      (by omega) (by decide) hb (by simpa using h₁) hv
    have h₃ := Nat.le_of_dvd (by omega : 0 < 1*b) h₂
    exact ⟨by omega,.inl (by omega)⟩
  have h₂ := hc.dvd hp hm (by omega) (by decide) hb h₁.1 hv
  exact ⟨hl.trans_le (Nat.le_of_dvd (by omega) h₂),.inr h₁⟩

theorem Cut.descend (hc : Cut h 2 m 2 2 b) (hp : h.Prime) (hd : 8 ≤ h*m)
    (hn : 2*(h*m) ≤ N) (hb : 0 < b)
    (hv : mult 2 (h*m)=2) (hw : 2 < mult 2 (h*m-1))
    (hl : 2*b ≤ h+2*(h/2) ∨
      (b ≤ h+2*(h/2) ∧ (3 < mult 2 (h*m-1) ∨ 2*a (h*m-1) < a (h*m)))) :
    Earlier N := by
  by_contra he
  obtain ⟨h₁,h₂⟩ := hc.fall hp hd hn he hb hv hw
  omega

theorem Cut.at_power (hp : h.Prime) (hq : q.Prime)
    {R V k t : ℕ} (hs : mult h (h^j) ∣ b * missing (mult k (h*(h^j))) (V*R)^t) :
    Cut h k (h^j*q) R V b := by
  intro r hr hh
  obtain ⟨hr,hd,_⟩ := Nat.mem_primeFactors.mp hr
  have h₁ := (hr.dvd_mul.mp hd).resolve_left fun h' =>
    hh ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h'))
  rw [(Nat.prime_dvd_prime_iff_eq hr hq).mp h₁,Nat.mul_div_cancel _ hq.pos]
  refine ⟨t,?_⟩
  rw [mult_eq h (h^j),mul_comm (mult h (h^j)),mul_assoc]
  exact Nat.mul_dvd_mul (term_dvd (dvd_mul_right ..)) hs

theorem power_cost_descent (hp : h.Prime) (hq : q.Prime) (hd : 8 ≤ h*(h^j*q))
    (hn : 2*(h*(h^j*q)) ≤ N)
    (hv : mult 2 (h*(h^j*q))=2) (hw : 2 < mult 2 (h*(h^j*q)-1))
    (hl : 2*mult h (h^j) ≤ h+2*(h/2) ∨
      (mult h (h^j) ≤ h+2*(h/2) ∧
        (3 < mult 2 (h*(h^j*q)-1) ∨ 2*a (h*(h^j*q)-1) < a (h*(h^j*q))))) :
    Earlier N := by
  have hb := hp.pos.trans_le (mult_lower (pow_pos hp.pos j) h)
  exact (Cut.at_power (t:=0) hp hq (dvd_mul_right ..)).descend hp hd hn hb hv hw hl

theorem nine_descent (hq : q.Prime) (hn : 18*q ≤ N)
    (hv : mult 2 (9*q)=2) (hw : 2 < mult 2 (9*q-1))
    (hl : 3 < mult 2 (9*q-1) ∨ 2*a (9*q-1) < a (9*q)) : Earlier N := by
  have := hq.two_le
  rw [show 9*q=3*(3^1*q) by omega] at hv hw hl
  exact power_cost_descent (j:=1) (by decide : Nat.Prime 3) hq (by omega) (by omega) hv hw
    (.inr ⟨by decide +kernel,hl⟩)

end A211384Greedy
#print axioms A211384Greedy.Cut.fall
#print axioms A211384Greedy.Cut.descend
#print axioms A211384Greedy.power_cost_descent
#print axioms A211384Greedy.nine_descent
