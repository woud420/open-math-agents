import A211384Track22MixedBridge

/-!
# Double and single transfers before a widely separated deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem mixed_x_fit (hz : 1000≤z) (ht : 42*z≤t) :
    ∃ i d, 0<i ∧ 15*z+15≤3*d ∧ 2*d≤13*z ∧ 61*t≤100*(i*d) ∧ 3*(i*d)≤2*t := by
  obtain ⟨i,hi,h₁,h₂⟩ := ceil_mul (by omega : 0<640*z) (by omega : 0<61*t)
  rw [Nat.mul_left_comm i 640] at h₁ h₂
  obtain ⟨v,hv,h₃,h₄⟩ := ceil_mul (by omega : 0<100*i) (by omega : 0<61*t)
  rw [Nat.mul_comm v,Nat.mul_assoc] at h₃ h₄
  have hi' := Nat.mul_le_mul_left i hz
  rw [Nat.mul_comm i 1000] at hi'
  have hd : 2*v≤13*z := by
    apply Nat.le_of_not_lt
    intro he
    have := Nat.mul_le_mul_left i (Nat.le_of_lt he)
    rw [Nat.mul_left_comm i 13,Nat.mul_left_comm i 2] at this
    omega
  let d := max v (5*z+5)
  refine ⟨i,d,hi,by unfold d;omega,by unfold d;omega,?_,?_⟩
  · exact Nat.le_trans h₃ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_max_left ..)))
  by_cases he : 5*z+5≤v
  · rw [show d=v from Nat.max_eq_left he]
    omega
  rw [show d=5*z+5 from Nat.max_eq_right (by omega),Nat.mul_add,Nat.mul_left_comm i 5,
    Nat.mul_comm i 5]
  omega

theorem Prior.mixed_x (h : Prior n) (hx : 1000≤x) (hy : 14*x≤y)
    (hz : 2*y≤z) (ht : 42*z≤t) (hn : 14*t<n)
    (hc : Q 2 x≤b) (hf : Q 2 y≤b) (hg : Q 2 z≤b)
    (hh : Q 2 (7*z)≤b) (hu : Q 2 t≤b) :
    Q 7 x^2≤b^8*Q 2 ((61*t+99)/100) := by
  obtain ⟨i,d,hi,hl,he,ho,hk⟩ := mixed_x_fit (by omega) ht
  have ha := h.fb_first hx hy hz (by omega) hc hf hg
  have hb := h.mixed_double (by omega) (by omega) hh hl he
  have hv := h.fo_compress (by omega : 1<d) (by decide : 0<3) hi (.inl (by decide))
    (by omega : (61*t+99)/100≤i*d) hk (by omega : t≤2*((61*t+99)/100)) (by omega) hu
  have hh' := Nat.pow_le_pow_left ha 2
  rw [Nat.mul_pow,←Nat.pow_mul] at hh'
  have hw := Nat.le_trans hh' (Nat.mul_le_mul_left _ (Nat.le_trans hb (Nat.mul_le_mul_left _ hv)))
  rw [←Nat.mul_assoc (b^_),←Nat.pow_succ,←Nat.mul_assoc,←Nat.pow_succ] at hw
  exact hw

theorem Prior.mixed_y (h : Prior n) (hy : 1000≤y) (hz : 2*y≤z)
    (ht : 42*z≤t) (hn : 14*t<n)
    (hf : Q 2 y≤b) (hh : Q 2 (7*z)≤b) (hu : Q 2 t≤b) :
    Q 7 y≤b^3*Q 2 ((56*t+99)/100) := by
  let v := (7*z+2)/3
  have he : 7*z≤3*v ∧ 3*v≤7*z+2 := by unfold v;omega
  obtain ⟨k,hk,h₁,h₂⟩ := ceil_mul (by omega : 0<100*v) (by omega : 0<56*t)
  rw [Nat.mul_left_comm k 100] at h₁ h₂
  have ha := h.mixed_single hy (by omega : 14*y≤7*z) (by omega) hf hh
  have hb := h.fo_compress (by omega : 1<v) (by decide : 0<3) hk (.inl (by decide))
    (by omega : (56*t+99)/100≤k*v) (by omega) (by omega : t≤2*((56*t+99)/100)) (by omega) hu
  rw [Nat.pow_succ b 2,Nat.mul_assoc]
  exact Nat.le_trans ha (Nat.mul_le_mul_left _ hb)

end A211384Rounding
#print axioms A211384Rounding.mixed_x_fit
#print axioms A211384Rounding.Prior.mixed_x
#print axioms A211384Rounding.Prior.mixed_y
