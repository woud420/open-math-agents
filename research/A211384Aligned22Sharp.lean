import A211384Aligned22Both

/-!
# A factor congruent to one modulo six in every predecessor exponent
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

private theorem first_order (hv : 2≤V) (u : ℕ) :
    ∃ z, V^(2*u)=1+(V+1)*((V-1)*u+(V+1)*z) := by
  have h₀ : V^2=1+(V+1)*(V-1) := by
    have := Nat.pow_two_sub_pow_two V 1
    rw [one_pow] at this
    have := Nat.pow_le_pow_left hv 2
    omega
  induction u with
  | zero => exact ⟨0,by simp⟩
  | succ u ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨z+(V-1)*((V-1)*u+(V+1)*z),?_⟩
    rw [Nat.mul_succ 2,pow_add,hz,h₀];ring

theorem lower_index (h : Aligned n p q l V) (hr : r.Prime)
    (hs : a (n-1)=r^k) :
    ∃ j u, 0<j ∧ 0<u ∧ V=r^j ∧ a q=V^(2*u) ∧ k=j*(2*u+1) ∧
      (∀ c, c∣V+1 → c∣a q-a p → c∣2*u) ∧ V∣a q-a p+1 := by
  obtain ⟨i,j,hi,hj,hq,hv,hk,_,_,⟨u,hu⟩⟩ := h.lower_power hr hs
  have hu' : 0<u := Nat.pos_of_mul_pos_left (by rwa [←hu] : 0<2*j*u)
  have h₁ : a q=V^(2*u) := by rw [hq,hv,←pow_mul,hu];congr 1;ring
  have h₂ : 2≤V := by rw [←h.quotients.2.1];exact h.limits.2.1.trans (mult_lower h.right.pos _)
  have h₃ := OMA.A211384.prime_increment _ h.odd h.left
  have h₄ := h.width.1
  have h₅ := increasing h.order
  have h₆ : 1+(V+1)*(a q-a p)=a q := by rw [add_mul,one_mul];omega
  refine ⟨j,u,hj,hu',hv,h₁,by rw [hk,hu];ring,?_,?_⟩
  · intro c hc hd
    obtain ⟨z,hz⟩ := first_order h₂ u
    have h₇ := Nat.eq_of_mul_eq_mul_left (show 0<V+1 by omega) (Nat.add_left_cancel (h₆.trans (h₁.trans hz)))
    rw [h₇] at hd
    have h₈ := (Nat.dvd_add_left (dvd_mul_of_dvd_left hc z)).mp hd
    have h₉ := Nat.dvd_sub (dvd_mul_of_dvd_left hc u) h₈
    rw [←Nat.sub_mul,show V+1-(V-1)=2 by omega] at h₉
    exact h₉
  have h₇ : V∣a q := by rw [h₁];exact dvd_pow_self _ (by omega)
  rw [←h₆,add_mul,one_mul,show 1+(V*(a q-a p)+(a q-a p))=
    V*(a q-a p)+(a q-a p+1) by omega] at h₇
  exact (Nat.dvd_add_right (dvd_mul_right ..)).mp h₇

theorem lower_six (h : Aligned n p q l V) (hr : r.Prime)
    (hs : a (n-1)=r^k) :
    ∃ j d, 0<j ∧ 7≤d ∧ 6∣d-1 ∧ V=r^j ∧ a q=V^(d-1) ∧ k=j*d := by
  obtain ⟨j,u,hj,hu,hv,hq,hk,hf,_⟩ := h.lower_index hr hs
  have h₂ : 2∣q-p := by
    have := h.left.eq_two_or_odd;have := h.right.eq_two_or_odd
    have := h.odd;have := h.order;omega
  obtain ⟨_,_,f⟩ := h.fall
  have h₃ := hf 3 (h.lower_side hr hs).2.2.2.1 ((show 3∣a 2 by decide).trans
    ((term_dvd h₂).trans f.charge))
  exact ⟨j,2*u+1,hj,by omega,by omega,hv,by rwa [Nat.add_sub_cancel],hk⟩

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.lower_index
#print axioms A211384Reflect19.Aligned.lower_six
