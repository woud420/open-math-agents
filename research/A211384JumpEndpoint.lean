import A211384JumpBudget

/-!
# A second aligned product one step before the half interval
-/
namespace A211384Jump
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem endpoint_mod {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₀ : 32≤q)
    (he : p+1=2*q) (hx : a (p*(q-1))=a (q-1)*a p)
    (hy : mult 2 (q-1)=a q+2) :
    a q∣a (p*(q-1))-a (p*(q-1)-1)-1 := by
  have h₀ := OMA.A211384.prime_increment q (by omega) hq
  have h₁ := OMA.A211384.prime_increment p (by omega) hp
  have h₂ : a (p-1)=(a q+2)*a (q-1) := by
    rw [show p-1=2*(q-1) by omega,mult_eq,hy]
  have h₃ : p*(q-1)-1=q*(p-2) := by
    rw [Nat.mul_sub,Nat.mul_sub,mul_comm p q,mul_one]
    have := Nat.mul_le_mul_left q (by omega : 2≤p)
    omega
  have h₄ := term_dvd (show q∣p*(q-1)-1 by rw [h₃];exact dvd_mul_right ..)
  have h₅ : a (p*(q-1))=a q*(a (q-1)*(a q+1)-1)+1 := by
    have h : 1≤a (q-1)*(a q+1) := Nat.mul_pos (pos _ (by omega)) (by omega)
    have h' := congrArg (fun t => a q*t) (Nat.sub_add_cancel h)
    rw [hx,h₁,h₂,h₀]
    rw [h₀] at h'
    nlinarith only [h']
  rw [Nat.sub_right_comm,h₅,Nat.add_sub_cancel]
  exact Nat.dvd_sub (dvd_mul_right ..) h₄

theorem endpoint_descent {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₀ : 32≤q)
    (he : p+1=2*q) (hx : a (p*(q-1))=a (q-1)*a p)
    (hy : mult 2 (q-1)=a q+2) :
    let j := q-1
    let b := p*j
    (Bad b ∧ Earlier (p^2)) ∨
      (a q+1≤a b-a (b-1) ∧ a q+1≤M b ∧
        a ((p-1)*j)+a (p-1)≤a j*a (p-1)) := by
  intro j b
  have h₀ : 26≤b := by unfold b j;nlinarith [show 31≤q-1 by omega]
  have h₁ : p<b := by unfold b j;nlinarith [show 31≤q-1 by omega]
  have h₂ : b<p^2 := by unfold b j;rw [sq];exact Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
  have h₃ := increasing (show b-1<b by omega)
  by_cases h : a b=a (b-1)+1
  · have hb : Bad b := ⟨by omega,fun hb => ((Nat.dvd_prime hb).mp (dvd_mul_right p j)).elim
      (by omega) (by omega),by omega,by omega,h⟩
    exact .inl ⟨hb,b,h₂,hb⟩
  have h₄ := Nat.le_of_dvd (show 0<a b-a (b-1)-1 by omega) (endpoint_mod hp hq hq₀ he hx hy)
  have h₅ := greedy b (by omega)
  have h₆ := increasing (show (p-1)*j<b-1 by
    rw [Nat.sub_mul,one_mul];change p*j-j<p*j-1;have : 2≤j := by unfold j;omega
    change 26≤p*j at h₀;omega)
  have h₇ := OMA.A211384.prime_increment p (by omega) hp
  have h₈ : a q=a j+1 := OMA.A211384.prime_increment q (by omega) hq
  change a b=a j*a p at hx
  rw [h₇,mul_add,mul_one] at hx
  have h₉ : a ((p-1)*j)<a j*a (p-1) := by omega
  have h₁₀ := term_dvd (dvd_mul_right (p-1) j)
  have h₁₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₉)
    (Nat.dvd_sub (dvd_mul_left (a (p-1)) (a j)) h₁₀)
  exact .inr ⟨by omega,by omega,by omega⟩

#print axioms endpoint_mod
#print axioms endpoint_descent
end A211384Jump
