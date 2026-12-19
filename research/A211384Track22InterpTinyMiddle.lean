import A211384Track22InterpTinyLower

/-!
# Transfers across the interval between three halves and twice q
-/
namespace A211384Rounding

variable {s x q : Nat}

theorem tiny_middle_fit (hq : 3≤q) (hl : 3*q<2*s)
    (hu : s<2*q) (hx : 1<x) (hb : q=3 → 5≤x) (ho : ¬2∣q) (hs : ¬2∣s) :
    ∃ y, 1<y ∧ y≤q*x ∧ s*x≤2*y ∧ 2*((2*q+1)*x)≤5*y ∧
      10*y≤3*(2*(s*x)-1) := by
  have h₀ := Nat.mul_le_mul_right x hq
  have h₁ := Nat.mul_le_mul_right x (show 3*q+1≤2*s by omega)
  have h₂ := Nat.mul_lt_mul_of_pos_right hu (by omega : 0<x)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_assoc] at h₁
  rw [Nat.mul_assoc] at h₂
  rw [Nat.succ_mul (2*q) x,Nat.mul_assoc]
  by_cases hh : 5*q<3*s
  · have h₃ := Nat.mul_le_mul_right x (by omega : 5*q+1≤3*s)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_assoc] at h₃
    exact ⟨q*x,by omega,by omega,by omega,by omega,by omega⟩
  have h₃ : 8*(q*x)+4*x+12≤6*(s*x) ∨ q=3 := by
    by_cases hm : q=5
    · subst q
      have := Nat.mul_le_mul_right x (by omega : 9≤s)
      omega
    by_cases hm' : q=3
    · exact .inr hm'
    have := Nat.mul_le_mul_right x (by omega : 7≤q)
    omega
  rcases h₃ with h₃|h₃
  · exact ⟨(6*(s*x)-3)/10,by omega,by
      have := Nat.mul_le_mul_right x (by omega : 3*s≤5*q)
      rw [Nat.mul_assoc,Nat.mul_assoc] at this
      omega,by omega,by omega,by omega⟩
  subst q
  rw [show s=5 by omega]
  exact ⟨3*x-1,by omega,by omega,by omega,by omega,by omega⟩

theorem Prior.interp_tiny_middle (h : Prior (2*q*(2*(s*x)))) (hq : 3≤q)
    (hl : 3*q<2*s) (hu : s<2*q) (hx : 1<x) (hb : q=3 → 5≤x) (ho : ¬2∣q) (hs : ¬2∣s)
    (ha : Q 2 (s*x)=Q 2 x) :
    Q 2 (q*x)*a (2*(s*x))≤a (3*(2*(s*x)-1)) := by
  obtain ⟨y,hy,h₁,h₂,h₃,h₄⟩ := tiny_middle_fit hq hl hu hx hb ho hs
  have h₅ := Nat.mul_le_mul_right (2*(s*x)) (by omega : 6≤2*q)
  have h₆ := h.row (by decide : 0<2) (by omega : 0<2*q+1) hx (.inr (by omega)) (by omega)
  have h₇ := Nat.mul_le_mul_right (a ((2*q+1)*x)) h₆
  rw [quot] at h₇
  have h₈ := Nat.le_trans (Nat.mul_le_mul_left (Q 2 x) (term_mono
    (show 2*(q*x)≤(2*q+1)*x by rw [Nat.succ_mul (2*q) x,Nat.mul_assoc];omega)))
    (Nat.le_trans h₇ (term_mono h₃))
  have h₉ := Nat.le_trans (Nat.mul_le_mul h₈ (term_mono h₂))
    (h.product (by decide : 0<5) (by decide : 0<2) hy (.inl (by decide)) (by omega))
  rw [Nat.mul_right_comm,←ha,quot,←quot 2 (q*x),Nat.mul_comm (a (2*(s*x))),
    Nat.mul_right_comm (Q 2 (q*x))] at h₉
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<y))
  exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono h₁))
    (Nat.le_trans h₉ (Nat.mul_le_mul_right _ (term_mono (by omega))))

end A211384Rounding
#print axioms A211384Rounding.tiny_middle_fit
#print axioms A211384Rounding.Prior.interp_tiny_middle
