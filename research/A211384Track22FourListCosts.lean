import A211384Track22ListBack

/-!
# Three compressed quotients with arbitrary starting indices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {l : Nat}

set_option exponentiation.threshold 3000

theorem FoCenters.three_costs (hc : FoCenters n b (p*i) (p*j) (p*l) t)
    (h : Prior n) (hd : HighAt t d) (ha₁ : 1<i) (ha₂ : 1<j) (ha₃ : 1<l)
    (hv : p*l≤t) (hp : 2^(304*k+28)≤p) (hu : p≤2^(304*k+332)) (hb : 0<b) :
    ∃ x y z, 1<x ∧ x≤t ∧ 1<y ∧ y≤t ∧ 1<z ∧ z≤t ∧
      Q p l*(Q p j*Q p i)≤
        Q foWidth x*(Q foWidth y*Q foWidth z)*(b^4*Q 2 d)^(303*k) := by
  obtain ⟨h₁,h₂⟩ := hc.order
  have ht := hd.large
  have he := Nat.mul_pos (Nat.pow_pos hb (n:=4))
    (q_pos (by decide : 0<2) (by omega : 0<d))
  obtain ⟨x,hx,hx',ha⟩ := fo_endpoint ha₃ (by decide : 1<5) (by decide)
    (by decide : 2^304≤5^131) hp hu hv he (by
      intro i h₃ h₄
      obtain ⟨w,hw,h₅,h₆⟩ := hc.five h h₃ h₄
      exact Nat.le_trans h₆ (Nat.mul_le_mul (Nat.pow_le_pow_right hb (by decide))
        (hd.best w hw h₅)))
  obtain ⟨y,hy,hy',hc'⟩ := fo_endpoint ha₂ (by decide : 1<9) (by decide)
    (by decide : 2^304≤9^96) hp hu (by omega : p*j≤t) he (by
      intro i h₃ h₄
      obtain ⟨w,hw,h₅,h₆⟩ := hc.nine h h₃ h₄
      exact Nat.le_trans h₆ (Nat.mul_le_mul (Nat.pow_le_pow_right hb (by decide))
        (hd.best w hw h₅)))
  obtain ⟨z,hz,hz',hf⟩ := fo_endpoint ha₁ (by decide : 1<16) (by decide)
    (by decide : 2^304≤16^76) hp hu (by omega : p*i≤t) he (by
      intro i h₃ h₄
      obtain ⟨w,hw,h₅,h₆⟩ := hc.sixteen h h₃ h₄
      exact Nat.le_trans h₆ (Nat.mul_le_mul_left _ (hd.best w hw h₅)))
  refine ⟨x,y,z,hx,hx',hy,hy',hz,hz',?_⟩
  have hl := Nat.mul_le_mul ha (Nat.mul_le_mul hc' hf)
  rw [Nat.mul_mul_mul_comm (Q _ y),←Nat.pow_add,Nat.mul_mul_mul_comm (Q _ x),
    ←Nat.pow_add,show 131*k+(96*k+76*k)=303*k by omega] at hl
  exact hl

theorem FoCenters.three_max (hc : FoCenters n b (p*i) (p*u) (p*l) t)
    (h : Prior n) (hd : HighAt t d) (ha₁ : 1<i) (ha₂ : 1<u) (ha₃ : 1<l)
    (hv' : p*l≤t) (hv : 2^608028≤p) (hn : 2*(p*t)<n)
    (hm : Q p t≤b*(Q p l*(Q p u*Q p i))) : Q 2 d≤b^2500 := by
  obtain ⟨j,hu,h₁,h₂⟩ := fo_log_blocks hv
  have hl := hd.large
  have hw := hd.bound
  have hb := Nat.lt_of_lt_of_le (q_pos (by decide : 0<2)
    (by omega : 0<t)) hc.last
  obtain ⟨x,y,z,hx,hx',hy,hy',hz,hz',he⟩ := hc.three_costs h hd ha₁ ha₂ ha₃ hv' h₁ h₂ hb
  have h₃ := Nat.le_trans (Nat.pow_le_pow_of_le (by decide : 1<2)
    (by omega : 304*j-1000+1004≤304*j+28)) h₁
  have ha := h.fo_insert hx hx' hy hy' hz hz' hd h₃ hn
  have hh := Nat.le_trans hm (Nat.mul_le_mul_left _ he)
  have hf := Nat.mul_pos (q_pos (by decide : 0<foWidth) (by omega : 0<x))
    (Nat.mul_pos (q_pos (by decide : 0<foWidth) (by omega : 0<y))
      (q_pos (by decide : 0<foWidth) (by omega : 0<z)))
  exact fo_bound hb (q_pos (by decide) (by omega)) hu (tri_fee_cancel hf ha hh)


end A211384Rounding
#print axioms A211384Rounding.FoCenters.three_costs
#print axioms A211384Rounding.FoCenters.three_max
