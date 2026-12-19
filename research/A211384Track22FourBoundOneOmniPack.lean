import A211384Track22FourBoundOneOmniPay

/-!
# The additional room obtained from a third and a distant last deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem Prior.omni_finish (h : Prior n)
    (hx : 10000≤x) (ht : 6*x≤A) (hm : 7≤m)
    (hs : 7*3^(m/2)≤5*p) (hn : 2*(p*A)<n) (hc : Q 2 (p*A)≤b)
    (hb : 0<b) (hh : halfQ x^2≤b^3*Q 3 (17*A/25)) :
    halfQ x^m≤b^(3*m+1)*Q p A := by
  let D := 17*A/25
  have hd : 25*D≤17*A ∧ 17*A≤25*D+24 := by unfold D;omega
  have hu := Nat.mul_le_mul_right A hs
  rw [Nat.mul_assoc,Nat.mul_assoc] at hu
  have hv := Nat.mul_le_mul_left (3^(m/2)) hd.1
  rw [Nat.mul_left_comm _ 25,Nat.mul_left_comm _ 17] at hv
  have hw := Nat.mul_le_mul_right A (Nat.pow_le_pow_of_le (by decide : 1<3)
    (by omega : 3≤m/2))
  let S := 3^(m/2)*(2*D)
  have he : S+x+1≤p*A := by unfold S;rw [Nat.mul_left_comm];omega
  have hh' := h.tri_repeat (by decide : 0<3) (by decide) (by omega : 1<D)
    (by decide : 0<2) (by change S<n;omega : 3^(m/2)*(2*D)<n)
  obtain ⟨i,hi,ho,hl,h₁⟩ := odd_above (by omega : 0<(x+1)/2)
    (show 0<S from Nat.mul_pos (Nat.pow_pos (by decide)) (by omega))
  have h₂ := h.scale twoPrime (by omega : 1<(x+1)/2) hi (.inr ho) (by omega)
  have h₃ := Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (by omega : A≤2*D)))
    (Nat.le_trans hh' (term_mono hl))
  have h₄ := Nat.mul_le_mul h₂ h₃
  rw [quot,←Nat.mul_assoc] at h₄
  have h₅ := Nat.mul_le_mul_right (a (p*A)) hc
  rw [quot] at h₅
  have h₆ : halfQ x*Q 3 D^(m/2)*a A≤b*a (p*A) :=
    Nat.le_trans h₄ (Nat.le_trans (term_mono (by omega)) h₅)
  have h₇ := Nat.pow_le_pow_left hh (m/2)
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at h₇
  have h₈ := Nat.mul_le_mul_left (halfQ x) h₇
  rw [←Nat.pow_succ',Nat.mul_left_comm] at h₈
  have h₉ : 0<halfQ x := q_pos (by decide) (by omega)
  apply Nat.le_trans (Nat.pow_le_pow_right h₉ (by omega : m≤2*(m/2)+1))
  apply Nat.le_trans h₈
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<A))
  rw [Nat.mul_assoc,Nat.pow_succ b (3*m),Nat.mul_assoc _ (Q p A),quot,Nat.mul_assoc _ b]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hb (by omega)) h₆

theorem SingleInter.distant (f : SingleInter n b p A t) (g : OmniRate p k j m)
    (hy : Removed p A y) (ht : t≤y) (he : (p*y)%3=1) (hs : 6*(p*y)≤A) :
    halfQ (p*y)^m≤b^(3*m+1)*Q p A := by
  have hp := g.lower
  have h₀ := f.large
  have h₁ := Nat.le_mul_of_pos_left y (by omega : 0<p)
  have h₂ := Nat.mul_le_mul_right A hp
  have h₃ := f.low.2.1
  have h₄ := (f.part (Nat.dvd_mul_left A p) (by omega)).2.2
  obtain ⟨i,hi,hl,hh⟩ := f.before.dual_three (by omega : 10000≤(p*y-1)/3)
    (by omega : p*y=3*((p*y-1)/3)+1) hs (by omega) (f.third hy ht he) h₄
  have h₅ := Nat.mul_le_mul_left i (by omega : 10000≤p*y)
  rw [Nat.mul_comm i 10000] at h₅
  have h₆ := g.pay
  have h₇ := g.big
  have h₈ := g.small
  have hb := Nat.lt_of_lt_of_le (q_pos (by decide) (by omega)) h₄
  have hm : 7≤m := by
    by_cases h : k=2 ∧ j=2
    · have := g.three
      rw [h.2] at this
      omega
    omega
  have h₉ := hh (17*A/25) (by omega) (by omega)
  rcases g.fit with hv|⟨he',hv⟩
  · exact f.before.omni_finish (by omega) hs hm hv h₃ f.low.2.2 hb h₉
  have h₁₀ := Nat.mul_le_mul_right A hv
  rw [Nat.mul_assoc,Nat.mul_assoc] at h₁₀
  have h₁₁ := Nat.mul_le_mul_left (3^(m/2)) (by omega : 25*(17*A/25)≤17*A)
  rw [Nat.mul_left_comm _ 25,Nat.mul_left_comm _ 17] at h₁₁
  have hp' : 3^(m/2)*(2*(17*A/25))≤2*(p*A) := by rw [Nat.mul_left_comm];omega
  have hn := f.before.tri_repeat (by decide : 0<3) (by decide) (by omega : 1<17*A/25)
    (by decide : 0<2) (Nat.lt_of_le_of_lt hp' h₃)
  have hc := Nat.mul_le_mul_right (a (p*A)) f.low.2.2
  rw [quot] at hc
  have hh' := Nat.pow_le_pow_left h₉ (m/2)
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,show 2*(m/2)=m by omega] at hh'
  apply Nat.le_trans hh'
  apply Nat.le_of_mul_le_mul_right _ (positive f.pos)
  rw [Nat.mul_assoc,Nat.pow_succ b (3*m),Nat.mul_assoc _ (Q p A),quot,Nat.mul_assoc _ b]
  apply Nat.mul_le_mul (Nat.pow_le_pow_right hb (by omega))
  exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (by omega : A≤2*(17*A/25))))
    (Nat.le_trans hn (Nat.le_trans (term_mono hp') hc))

end A211384Rounding
#print axioms A211384Rounding.Prior.omni_finish
#print axioms A211384Rounding.SingleInter.distant
