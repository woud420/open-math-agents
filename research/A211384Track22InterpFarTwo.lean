import A211384Track22InterpFarRoom

/-!
# The sharper cost needed for small exceptions
-/
namespace A211384Rounding

variable {r s q i j x n : Nat}

def InterpFarTwo (r s : Nat) :=
  ∃ u v d m k, 0<u ∧ 0<v ∧ 0<d ∧ 0<m ∧ 0<k ∧ (¬2∣u ∨ ¬2∣v) ∧
    (¬2∣m ∨ ¬2∣k) ∧ r*r≤2*u ∧ d≤2*v ∧ s≤m*d ∧ s≤k*d ∧
    u*(v*2)<r*s ∧ m*(k*d)<r*s

theorem Prior.interp_far_two (h : Prior n) (hx : 1<x) (ho : ¬2∣r)
    (hn : r*(s*x)<n) (he : Q r (s*x)=Q r x)
    (hc : InterpFarTwo r s) :
    a (r*(s*x))^2 ≤ a (r*(s*x)-1)^2*Q 2 x := by
  obtain ⟨u,v,d,m,k,hu,hv,hd,hm,hk,ho',ho'',hl,hj,hlm,hlk,h₁,h₂⟩ := hc
  have h₃ := Nat.mul_lt_mul_of_pos_right h₁ (by omega : 0<x)
  have h₄ := Nat.mul_lt_mul_of_pos_right h₂ (by omega : 0<x)
  rw [Nat.mul_assoc,Nat.mul_assoc v,Nat.mul_assoc r] at h₃
  rw [Nat.mul_assoc,Nat.mul_assoc k,Nat.mul_assoc r] at h₄
  have h₅ := Nat.mul_le_mul_right x hl
  have h₆ := Nat.mul_le_mul_right x hj
  have h₇ := Nat.mul_le_mul_right x hlm
  have h₈ := Nat.mul_le_mul_right x hlk
  rw [Nat.mul_assoc,Nat.mul_comm 2 u,Nat.mul_assoc] at h₅
  rw [Nat.mul_comm 2 v,Nat.mul_assoc] at h₆
  rw [Nat.mul_assoc] at h₇ h₈
  have h₉ := Nat.le_mul_of_pos_left x hd
  have hy := Nat.le_mul_of_pos_left (u*(2*x)) hv
  rw [Nat.mul_left_comm v u] at hy
  have ha := h.product (by omega : 0<r) (by omega : 0<r) hx (.inl ho) (by omega)
  have hb := Nat.le_trans (Nat.mul_le_mul (term_mono h₅) (term_mono h₆))
    (Nat.le_trans (h.product hu hv (by omega) ho' (by omega))
      (Nat.mul_le_mul_right (a (2*x)) (term_mono (by omega : u*(v*(2*x))≤r*(s*x)-1))))
  have ht := Nat.le_trans (Nat.mul_le_mul (term_mono h₇) (term_mono h₈))
    (Nat.le_trans (h.product hm hk (by omega) ho'' (by omega))
      (Nat.mul_le_mul_right (a (d*x)) (term_mono (by omega : m*(k*(d*x))≤r*(s*x)-1))))
  have hh := Nat.mul_le_mul ha ht
  rw [←Nat.pow_two,←Nat.pow_two,←Nat.mul_pow,←face_product he,Nat.mul_pow] at hh
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (positive (by omega : 0<x))
    (positive (by omega : 0<d*x)))
  rw [Nat.mul_assoc _ (Q 2 x),←Nat.mul_assoc (Q 2 x),quot]
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
  refine Nat.le_trans ?_ (Nat.le_trans (Nat.mul_le_mul_right (a (d*x)) hh) ?_)
  · rw [Nat.pow_two (a x)]
    exact Nat.le_of_eq (by ac_rfl)
  have hh' := Nat.mul_le_mul_right (a x*a (r*(s*x)-1)*a (d*x)) hb
  rw [Nat.pow_two (a (r*(s*x)-1))]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hh' (Nat.le_of_eq (by ac_rfl)))

theorem interp_far_two_fit (hr : 3≤r) (ho : ¬2∣r) (hs : 2*r<s)
    (he : (r=5 ∧ (s=11 ∨ s=17)) ∨ (r=7 ∧ s=17) ∨ (13≤r ∧ 2*s<5*r)) :
    InterpFarTwo r s := by
  rcases he with ⟨rfl,h⟩|⟨rfl,rfl⟩|⟨h,h'⟩
  · rcases h with rfl|rfl
    · exact ⟨13,2,4,3,4,by decide⟩
    exact ⟨13,3,6,3,4,by decide⟩
  · exact ⟨25,2,4,5,5,by decide⟩
  let u := (r*r+1)/2
  let m := (s+3)/4
  let k := 2*((s+3)/8)+1
  have hu : r*r≤2*u ∧ 2*u≤r*r+1 := by unfold u;omega
  have hm : s≤m*4 ∧ m*4≤s+3 := by unfold m;omega
  have hk : s≤k*4 ∧ k*4≤s+7 ∧ ¬2∣k := by unfold k;omega
  have hu' : ¬2∣u := by
    have he : r=2*(r/2)+1 := by omega
    have ht : r*r=4*((r/2)*(r/2))+4*(r/2)+1 := by
      conv => lhs;rw [he]
      rw [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_mul_mul_comm]
      omega
    unfold u
    omega
  refine ⟨u,2,4,m,k,by omega,by decide,by decide,by omega,by omega,.inl hu',.inr hk.2.2,
    hu.1,by decide,hm.1,hk.1,?_,?_⟩
  · have := Nat.mul_le_mul_left r (show 2*r+1≤s by omega)
    rw [Nat.mul_add,Nat.mul_left_comm,Nat.mul_one] at this
    omega
  have h₁ := Nat.mul_le_mul hm.2 hk.2.1
  rw [Nat.mul_comm m 4,Nat.mul_assoc,Nat.add_mul s,Nat.mul_add s,Nat.mul_comm s 7] at h₁
  have h₂ := Nat.mul_le_mul_right s (Nat.le_of_lt h')
  rw [Nat.mul_assoc,Nat.mul_assoc] at h₂
  have h₃ := Nat.mul_le_mul_right s h
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.interp_far_two
#print axioms A211384Rounding.interp_far_two_fit
