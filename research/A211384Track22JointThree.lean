import A211384Track22JointEndpoint

/-!
# Transferring tripling across the final step without using its disputed inequality
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def jointWindows (d x : Nat) := ∃ u v k m,
  1<u ∧ 1<v ∧ 0<k ∧ 0<m ∧ ¬2∣k ∧ ¬2∣m ∧
  u≤2*d ∧ v≤2*d ∧ 3*d≤2*u ∧ 3*d≤2*v ∧
  x≤k*u ∧ 2*(k*u)≤m*v ∧ m*v<3*x

theorem joint_windows (hd : 5≤d) (ho : ¬2∣x) (hr : Removed 3 x d) :
    jointWindows d x := by
  rcases hr.top ho with hh|hh
  · by_cases hx : 8*d≤x
    · obtain ⟨k,hk,hh,hl,hv⟩ := two_odd_above (by omega : 0<2*d) (by omega : 4*(2*d)≤x)
      have hi : 2∣(2*k+1)*(2*d) := Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_left ..)
      exact ⟨2*d,2*d,k,2*k+1,by omega,by omega,hk,by omega,hh,by omega,
        by omega,by omega,by omega,by omega,hl,by rw [Nat.add_mul,Nat.mul_assoc];omega,by omega⟩
    have he : x=7*d := by
      obtain ⟨r,_,_,he⟩ := hr
      have hi := Nat.le_of_mul_le_mul_right (by omega : 6*d≤r*d) (by omega : 0<d)
      have hl := Nat.lt_of_mul_lt_mul_right (by omega : r*d<8*d)
      have hv : ¬2∣r := fun hc => ho (Nat.dvd_trans hc ⟨_,he⟩)
      rwa [show r=7 by omega] at he
    let u := (3*d+1)/2
    have hu : 3*d≤2*u ∧ 2*u≤3*d+1 := by unfold u;omega
    exact ⟨u,u,5,11,by omega,by omega,by omega,by omega,by omega,by omega,
      by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
  exact ⟨2*d,2*d,3,7,by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem Prior.joint_move (h : Prior (2*(3*x))) (hd : 1<d) (hu : 1<u)
    (hk : ¬2∣k) (hs : 0<k) (hl : k*u<3*x) (hv : u≤2*d) (hy : 3*d≤2*u)
    (hc : Q 2 d≤b) : Q 3 d≤b*b*Q 2 (k*u) := by
  have he := h.scale twoPrime hu hs (.inr hk) (by omega)
  have hh := Nat.le_mul_of_pos_left (a (3*d))
    (Nat.lt_of_lt_of_le (q_pos (by decide) (by omega)) hc)
  exact Nat.le_trans (from_triple hd hv hy hc hh) (Nat.mul_le_mul_left _ he)

theorem Prior.joint_three (h : Prior (2*(3*x))) (hd : 5≤d)
    (ho : ¬2∣x) (hr : Removed 3 x d) (hc : JointLow b (3*x)) :
    Q 3 d*Q 3 d≤b^5*Q 3 x := by
  obtain ⟨u,v,k,m,hu,hv,hk,hm,ho,ho',hl,hl',hy,hy',ha,ha',ha''⟩ := joint_windows hd ho hr
  have hi := hc _ (by omega : 1<d) (Nat.dvd_trans hr.dvd (Nat.dvd_mul_left ..))
  have := hr.lt (by omega)
  exact multiply_windows (h.joint_move (by omega) hu ho hk (by omega) hl hy hi)
    (h.joint_move (by omega) hv ho' hm ha'' hl' hy' hi)
    (two_intervals (by omega) ha ha' (by omega) (hc _ (by omega) (Nat.dvd_refl _)))

end A211384Rounding
#print axioms A211384Rounding.joint_windows
#print axioms A211384Rounding.Prior.joint_move
#print axioms A211384Rounding.Prior.joint_three
