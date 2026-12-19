import A211384Track22JointFixedTransfer

/-!
# A common final transfer at multipliers twenty-three and twenty-nine
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem fixed_fifth_fit (hx : 10000≤x) (ht : 2*x+100≤t) :
    ∃ d k, x≤5*d ∧ 23*d≤5*x ∧ 0<k ∧ t≤3*(k*d) ∧ 5*(k*d)≤2*t := by
  by_cases he : 2*t≤5*x+100
  · exact ⟨max ((x+4)/5) ((t+11)/12),4,by omega,by omega,by decide,by omega,by omega⟩
  let d := (x+4)/5
  have hd : x≤5*d ∧ 5*d≤x+4 := by unfold d;omega
  obtain ⟨k,hk,h₄,h₅⟩ := ceil_mul (by omega : 0<3*d) (by omega : 0<t)
  rw [Nat.mul_left_comm k 3] at h₄ h₅
  have h₆ : 5*(k*d)≤2*t := by
    by_cases hk' : k≤5
    · have := Nat.mul_le_mul_right d hk';omega
    have := Nat.mul_le_mul_right d (by omega : 6≤k)
    omega
  exact ⟨d,k,hd.1,by omega,hk,h₄,h₆⟩

theorem Prior.fixed_route (h : Prior n) (hd : 1<d) (hx : 10000≤x)
    (ht : 2*x+100≤t) (hn : 2*t<n) (hh : Q 2 x≤b) (hj : Q 2 t≤b)
    (hm : 0<m) (hi : 0<i) (ho : ¬2∣m ∨ ¬2∣i)
    (h₁ : 5*x≤23*(i*d)) (h₂ : m*(i*d)≤2*x) :
    Q m d≤b^2*Q 3 ((t+2)/3) := by
  obtain ⟨w,k,hw,he,hk,hl,hu⟩ := fixed_fifth_fit hx ht
  have ha := h.fo_compress hd hm hi ho (by omega : w≤i*d) h₂ hw (by omega) hh
  have hb := h.fo_compress (by omega : 1<w) (by decide : 0<5) hk (.inl (by decide))
    (by omega : (t+2)/3≤k*w) hu (by omega : t≤3*((t+2)/3)) hn hj
  rw [Nat.pow_two,Nat.mul_assoc]
  exact Nat.le_trans ha (Nat.mul_le_mul_left _ hb)

theorem Prior.fixed_first_wide (h : Prior n) (hx : 10000≤x) (hp : 17≤p) (hp' : p≤29)
    (hy : 2*(p*x)+100≤y) (hz : 6*y≤z) (hu : 2*z+100≤29*y) (hn : 2*z<n)
    (hc : Q 2 x≤b) (hi : Q 2 (p*x)≤b) (hj : Q 2 y≤b) (hh : Q 2 z≤b) :
    Q p x≤b^5*Q 3 ((z+2)/3) := by
  have h₁ := Nat.mul_le_mul_right x hp
  have ha := h.fixed_last hx hp hp' hy (by omega) hc hi hj
  have hb : Q 2 ((y+1)/2)^2≤b*Q 3 ((z+2)/3) := by
    by_cases hv : z≤15*((y+1)/2)
    · exact h.fixed_two (by omega) (by omega) hn (by decide : 0<5) (by decide : 0<11)
        (by decide) (by decide) (by omega) (by omega) (by omega) hh
    by_cases hw : z≤21*((y+1)/2)
    · exact h.fixed_two (by omega) (by omega) hn (by decide : 0<7) (by decide : 0<15)
        (by decide) (by decide) (by omega) (by omega) (by omega) hh
    by_cases hw' : z≤27*((y+1)/2)
    · exact h.fixed_two (by omega) (by omega) hn (by decide : 0<9) (by decide : 0<19)
        (by decide) (by decide) (by omega) (by omega) (by omega) hh
    exact h.fixed_two (by omega) (by omega) hn (by decide : 0<11) (by decide : 0<23)
      (by decide) (by decide) (by omega) (by omega) (by omega) hh
  rw [Nat.pow_succ b 4,Nat.mul_assoc]
  exact Nat.le_trans ha (Nat.mul_le_mul_left _ hb)

theorem Prior.fixed_pair_route (h : Prior n) (hd : 1<d) (hx : 10000≤x)
    (ht : 2*x+100≤t) (hn : 2*t<n) (hh : Q 2 x≤b) (hj : Q 2 t≤b)
    (hz : Q 2 z≤b) (hi : 0<i) (hk : 0<k) (ho : ¬2∣k)
    (h₁ : 3*(i*d)≤2*z) (h₂ : z≤2*(i*d)) (h₃ : z≤x)
    (h₄ : 5*x≤23*(k*(i*d))) (h₅ : 6*(k*(i*d))≤2*x) :
    Q 3 d^2≤b^3*Q 3 ((t+2)/3) := by
  have ha := h.row (by decide : 0<3) hi hd (.inl (by decide)) (by omega)
  have hb := h.row (by decide : 0<3) (Nat.mul_pos (by decide : 0<2) hi) hd (.inl (by decide))
    (by rw [Nat.mul_assoc];omega)
  rw [Nat.mul_assoc] at hb
  have hv := Nat.le_mul_of_pos_left d hi
  have hc := tri_overlap (by omega : 0<i*d) (Nat.le_refl _) h₁ h₂
    (by omega : 3*(2*(i*d))≤6*(i*d)) hz
  have h₀ := h.fixed_route (by omega : 1<i*d) hx ht hn hh hj (by decide) hk (.inr ho) h₄ h₅
  rw [Nat.pow_two,Nat.pow_succ',Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul hb ha) (Nat.le_trans hc (Nat.mul_le_mul_left _ h₀))

end A211384Rounding
#print axioms A211384Rounding.fixed_fifth_fit
#print axioms A211384Rounding.Prior.fixed_route
#print axioms A211384Rounding.Prior.fixed_first_wide
#print axioms A211384Rounding.Prior.fixed_pair_route
