import A211384Aligned22Side

/-!
# A denominator in the exponent and its congruence at every common predecessor divisor
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

theorem power_index (h : Aligned n p q l V) (hr : r.Prime)
    (hs : a n=r^k) :
    ∃ j d, 0<j ∧ 2≤d ∧ V+1=r^j ∧ a p=(V+1)^d ∧ k=j*(d+1) ∧
      (V+1)∣a q-a p-1 ∧
      (∀ c, c∣V → c∣a q-a p → c∣d) := by
  obtain ⟨i,j,hi,hj,hp,hv,_,hk,⟨d,hd⟩,_,he⟩ := h.upper_power hr hs
  have hd' : 2≤d := by
    rw [hd,mul_comm 2] at he
    exact Nat.le_of_mul_le_mul_left he hj
  have h₀ : a p=(V+1)^d := by rw [hp,hd,pow_mul,←hv]
  have h₁ : V*(a q-a p)+1=(V+1)^d := by
    rw [h.width.1,←h₀,OMA.A211384.prime_increment _ h.odd h.left]
  have h₂ : 0<a q-a p := Nat.sub_pos_of_lt (increasing h.order)
  refine ⟨j,d,hj,hd',hv,h₀,by rw [hk,hd,mul_add,mul_one],?_,?_⟩
  · have hh := Nat.dvd_sub (dvd_mul_right (V+1) (a q-a p))
      (dvd_pow_self (V+1) (show d≠0 by omega))
    rw [add_mul,one_mul,←h₁,show V*(a q-a p)+(a q-a p)-(V*(a q-a p)+1)=a q-a p-1 by omega] at hh
    exact hh
  intro c hc hg
  have hdvd (w : ℕ) : V*c∣(V+1)^w-(V*w+1) ∧ V*w+1≤(V+1)^w := by
    induction w with
    | zero => simp
    | succ w ih =>
      obtain ⟨x,hx⟩ := ih.1
      have heq : (V+1)^w=V*w+1+V*c*x := by have := ih.2;omega
      obtain ⟨z,hz⟩ := hc
      have h₃ : (V+1)^(w+1)=V*(w+1)+1+V*c*(z*w+x*(V+1)) := by
        rw [pow_succ,heq,hz];ring
      exact ⟨⟨_,by rw [h₃,Nat.add_sub_cancel_left]⟩,by rw [h₃];omega⟩
  obtain ⟨h₃,h₄⟩ := hdvd d
  rw [←h₁, Nat.add_sub_add_right, ←Nat.mul_sub] at h₃
  have h₅ : 0<V := by rw [←h.quotients.2.1];exact h.size.trans (mult_lower h.right.pos _)
  have h₆ := Nat.le_of_mul_le_mul_left (show V*d ≤ V*(a q-a p) by omega) h₅
  have h₇ := Nat.dvd_of_mul_dvd_mul_left h₅ h₃
  have := Nat.dvd_sub hg h₇
  rwa [show a q-a p-(a q-a p-d)=d by omega] at this

theorem power_third (h : Aligned n p q l V) (hr : r.Prime)
    (hs : a n=r^k) :
    ∃ j d, 0<j ∧ 3∣d ∧ 3≤d ∧ V+1=r^j ∧ a p=(V+1)^d ∧ k=j*(d+1) := by
  obtain ⟨j,d,hj,hd,hv,hp,hk,_,hf⟩ := h.power_index hr hs
  have h₀ := h.upper_side hr hs
  have h₁ := (show 3∣a 2 by decide).trans
    ((term_dvd (by omega : 2∣l)).trans h.quotients.2.2.2.2.2)
  have h₂ : 2∣q-p := by
    have := h.left.eq_two_or_odd;have := h.right.eq_two_or_odd
    have := h.odd;have := h.order;omega
  obtain ⟨_,_,f⟩ := h.fall
  have h₃ := hf 3 h₁ ((show 3∣a 2 by decide).trans ((term_dvd h₂).trans f.charge))
  exact ⟨j,d,hj,h₃,by omega,hv,hp,hk⟩

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.power_index
#print axioms A211384Reflect19.Aligned.power_third
