import A211384Track22InterpPackPrefix

/-!
# Odd multiples covering successive doublings
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem pack_reach_next (hz : 3≤z) (hq : z<q)
    (hm : 2≤m) (hy : m*y≤q*z) :
    ∃ d i, 2≤d ∧ ¬2∣d ∧ (i≤q ∨ d-1=2*(m-1)) ∧
      q*(z-1)≤d*i ∧ d*i<q*z ∧ y≤2*i := by
  have hp : 0<q*(z-1) := Nat.mul_pos (by omega) (by omega)
  have hv := Nat.le_mul_of_pos_right q (by omega : 0<z)
  by_cases hh : z<2*m
  · by_cases ho : 2∣z
    · refine ⟨z-1,q,by omega,by omega,.inl (by omega),by rw [Nat.mul_comm];exact Nat.le_refl _,?_,?_⟩
      · rw [Nat.mul_comm _ q]
        exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      · apply Nat.le_of_mul_le_mul_left _ (by omega : 0<m)
        rw [Nat.mul_left_comm,←Nat.mul_assoc,Nat.mul_comm _ q]
        exact Nat.le_trans hy (Nat.mul_le_mul_left _ (by omega))
    refine ⟨z,q-1,by omega,ho,.inl (by omega),?_,?_,?_⟩
    · rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_one,Nat.mul_comm z q]
      omega
    · rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm z q]
      omega
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<m)
    have ht := Nat.mul_le_mul_right (q-1) (by omega : z+1≤2*m)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_sub,Nat.mul_one,Nat.mul_comm z q] at ht
    rw [Nat.mul_left_comm,←Nat.mul_assoc]
    omega
  obtain ⟨i,_,ha,hb⟩ := ceil_mul (by omega : 0<2*m-1) hp
  refine ⟨2*m-1,i,by omega,by omega,.inr (by omega),by rwa [Nat.mul_comm _ i],?_,?_⟩
  · rw [Nat.mul_comm]
    rw [Nat.mul_sub q,Nat.mul_one] at hb
    omega
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<m)
  have hd := Nat.mul_le_mul_right (2*m-1) hy
  have he := Nat.mul_le_mul_right (2*m) ha
  have hf : (q*z)*(2*m-1)≤q*(z-1)*(2*m) := by
    rw [Nat.mul_assoc,Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    rw [Nat.mul_sub,Nat.mul_one,Nat.sub_mul,Nat.one_mul]
    omega
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<2*m-1)
  exact Nat.le_trans (Nat.le_trans hd hf) (Nat.le_trans he (Nat.le_of_eq (by ac_rfl)))

theorem Peak.pack_fan (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hi : 1<i) (ho : ¬2∣d) (hl : q*(z-1)≤d*i) (hu : d*i<q*z) :
    2*Q 2 i*a (z-1)<a (2*z) := by
  have hh : 0<d := Nat.pos_of_mul_pos_right
    (Nat.lt_of_lt_of_le (Nat.mul_pos (by have := h.pair.right.large;omega) (by omega)) hl)
  have ht := h.before.scale twoPrime hi hh (.inr ho) (by rw [Nat.mul_assoc];omega)
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht))
    (h.pack_inside hz hb hs hf hl hu)

end A211384Rounding
#print axioms A211384Rounding.pack_reach_next
#print axioms A211384Rounding.Peak.pack_fan
