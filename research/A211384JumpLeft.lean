import A211384JumpPrecursor

/-!
# An explicit threshold for descent at the left endpoint
-/
namespace A211384Jump
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem first_jump {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₀ : 32≤q)
    (he : p+1=2*q) (hx : a (p*(q-1))=a (q-1)*a p)
    (hy : mult 2 (q-1)=a q+2) :
    let b := p*(q-1)
    let T := missing (a (p-2)) (a q)
    T+a q≤a (p-1) ∧
      ((Bad b ∧ Earlier (p^2)) ∨
        (T+a q+1≤a (p-1) ∧ a q+1≤M b ∧
        a ((p-1)*(q-1))+a (p-1)≤a (q-1)*a (p-1))) := by
  intro b T
  have hx₀ := OMA.A211384.prime_increment p (by omega) hp
  have he₀ := OMA.A211384.prime_increment q (by omega) hq
  have h₀ : a (p-1)=(a q+2)*a (q-1) := by
    rw [show p-1=2*(q-1) by omega,mult_eq,hy]
  have hb : b-1=q*(p-2) := by
    unfold b
    rw [Nat.mul_sub,Nat.mul_sub,mul_one,mul_comm p q]
    have := Nat.mul_le_mul_left q (by omega : 2≤p)
    omega
  have h₁ : a b+ a q*a q=a q*a (p-1)+1 := by
    change a b=a (q-1)*a p at hx
    rw [hx,hx₀,h₀,he₀];ring
  have h₂ : a q∣a (b-1) := term_dvd (by rw [hb];exact dvd_mul_right ..)
  obtain ⟨l,hl⟩ := h₂
  have h₃ : T∣l := (lift_iff (pos _ (by omega))).mp (by
    rw [←hl,hb];exact term_dvd (dvd_mul_left ..))
  have hb₀ : 1<b := by unfold b;nlinarith [show 31≤q-1 by omega]
  have h₄ := Nat.le_of_dvd (Nat.pos_of_mul_pos_left
    (show 0<a q*l by rw [←hl];exact pos _ (by omega))) h₃
  have h₅ := increasing (show b-1<b by omega)
  have h₆ : a q*(l+a q)≤a q*a (p-1) := by rw [mul_add];omega
  have h₇ := Nat.le_of_mul_le_mul_left h₆ (pos _ hq.pos)
  refine ⟨by omega,?_⟩
  rcases endpoint_descent hp hq hq₀ he hx hy with h|⟨hg,hm,ht⟩
  · exact .inl h
  change a q+1≤a b-a (b-1) at hg
  have h₈ : a q*(l+a q)<a q*a (p-1) := by rw [mul_add];have := pos _ hq.pos;omega
  have := Nat.lt_of_mul_lt_mul_left h₈
  exact .inr ⟨by omega,hm,ht⟩

theorem first_descent {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₀ : 32≤q)
    (he : p+1=2*q) (hx : a (p*(q-1))=a (q-1)*a p)
    (hy : mult 2 (q-1)=a q+2) (hc : (a (p-2)).Coprime (a q))
    (hs : M (p-1)≤a q) : Bad (p*(q-1)) ∧ Earlier (p^2) := by
  have h := (first_jump hp hq hq₀ he hx hy).2
  have h₀ := (greedy (p-1) (by omega)).trans hs
  rw [show p-1-1=p-2 by omega] at h₀
  have h₁ : missing (a (p-2)) (a q)=a (p-2) := by rw [missing,hc.gcd_eq_one,Nat.div_one]
  exact h.resolve_right (by intro h';have := h'.1;omega)

#print axioms first_jump
#print axioms first_descent
end A211384Jump
