import A211384ExactDrop

/-!
# An earlier unit step or a large cost beyond the middle

In the first branch of OrderPair, if a(qp) equals a(q)a(p), the
unit step at qp follows by descent. Otherwise a(qp) ≥ 2a(q)a(p)
because a(q) divides a(p)+1. At the small-cost alternative of
ExactDrop the increase from q(p−1) to qp therefore exceeds a(q)a(p).
-/

namespace A211384ExactAfter
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 2000000

theorem dichotomy {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq₀ : 3 ≤ q) (h : p+1=2*q) (he : a (p^2) = (a p)^2)
    (hplus : a (p+1)=(a q+2)*a q) (hodd : ¬2 ∣ a q)
    (hl : a (p-1)=(a q+2)*a (q-1)) :
    a ((q-1)*p)+a (q-1)*a p < a (q*(p-1)) ∨
    a (q*p) = a (q*p-1)+1 ∨
    a (q*(p-1))+a q*a p < a (q*p) := by
  rcases A211384ExactDrop.first hp hq hq₀ h he hplus hodd hl with h₁|⟨hu,hv⟩
  · exact Or.inl h₁
  right
  have hp' := OMA.A211384.prime_increment p (by omega) hp
  have hq' := OMA.A211384.prime_increment q hq₀ hq
  have hpb : a p+1=a q*(a q+1) := by rw [hp',hl,hq']; ring
  have hc : (a q).Coprime (a p) := by
    have h₀ : (a p+1).Coprime (a p) := by
      rw [Nat.coprime_self_add_left]
      exact Nat.coprime_one_left _
    exact h₀.coprime_dvd_left ⟨_,hpb⟩
  obtain ⟨m,hm⟩ := hc.mul_dvd_of_dvd_of_dvd
    (term_dvd (dvd_mul_right q p)) (term_dvd (dvd_mul_left p q))
  have hm₀ := positive _ (Nat.mul_pos hq.pos hp.pos)
  rw [hm] at hm₀
  have hm₁ := Nat.pos_of_mul_pos_left hm₀
  by_cases hm₂ : m=1
  · left
    rw [hm₂,mul_one] at hm
    exact A211384SquareRatios.descent hp hq hq₀ (by omega)
      hu.ge hm ⟨2,by omega⟩
  right
  have hv' : a (q*(p-1)) = a (p-1)*a q := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos (a q))
    rw [hv,(A211384SquareInterval.equality hp (by omega)
      (A211384GapDescent.equality hp (by omega) he) he).2.1,hpb,mul_assoc]
  have hv₀ := increasing (show p-1 < p by omega)
  have h₁ := Nat.mul_lt_mul_of_pos_right hv₀ (positive _ hq.pos)
  have h₂ := Nat.mul_le_mul_left (a q*a p) (show 2 ≤ m by omega)
  rw [mul_comm (a p) (a q)] at h₁
  rw [hv',hm]
  omega

end A211384ExactAfter
