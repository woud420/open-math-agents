import A211384Track22FiniteGreedyOriginWideBridgeFit

/-!
# A uniform lower bound for each upper deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_bridge_top (h : Peak p p (r*x)) (hz : p<r*x) (hr : 1<r)
    (hc : 0<c) (hk : 0<k) (ho : ¬2∣k) (h₀ : k≤p+2)
    (hp : 6*((c+i)*(c+i))≤p) (hl : p<c*k) (hm : (c+i)*k*r≤p*p) :
    a (r*x)^i*a (p*(r*x))≤a (r*x-1)^i*a (p*p*x) := by
  have hp' := h.pair.left.large
  have h₁ : (c+i)*(k*(r*x-1))≤p*p*x := by
    refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))) ?_
    rw [←Nat.mul_assoc k r,←Nat.mul_assoc (c+i),←Nat.mul_assoc (c+i)]
    exact Nat.mul_le_mul_right _ hm
  have h₂ : p*p*x<p*p*(r*x) := by
    exact Nat.mul_lt_mul_of_pos_left (lt_index hr (Nat.pos_of_mul_pos_left (by omega : 0<r*x)))
      (by positivity)
  have h₃ : p*(r*x)≤c*(k*(r*x-1)) := by
    rw [←Nat.mul_assoc c]
    apply le_trans _ (Nat.mul_le_mul_right _ (show p+1≤c*k by omega))
    rw [Nat.succ_mul]
    conv_lhs => rw [show r*x=(r*x-1)+1 by omega,Nat.mul_succ]
    omega
  apply le_trans (Nat.mul_le_mul_left _ (term_mono h₃))
  apply le_trans _ (Nat.mul_le_mul_left _ (term_mono h₁))
  apply h.origin_wide_bridge_run (by omega) hc hk ho _ (lt_of_le_of_lt h₁ h₂)
  intro j hj hj'
  have hh := le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (show j+1≤c+i by omega) (show j+1≤c+i by omega))) hp
  simpa only [Nat.add_sub_cancel] using origin_bridge_place hz (by omega : 2≤j+1) hh h₀

theorem Peak.origin_bridge_even (h : Peak p p (r*x)) (hz : p<r*x) (hr : 1<r)
    (hi : 0< i) (hp : 24*(i*i)≤p) (hl : 3*r≤p) :
    a (r*x)^i*a (p*(r*x))≤a (r*x-1)^i*a (p*p*x) := by
  obtain ⟨k,hk,ho,ha,hb⟩ := odd_above hi (Nat.succ_pos p)
  rw [Nat.mul_comm k i] at ha hb
  have h₁ := Nat.le_mul_of_pos_left i hi
  have h₂ := Nat.mul_le_mul_left (k-2) hi
  have hk' : k≤p+2 := by
    rw [Nat.mul_one,Nat.sub_mul,Nat.mul_comm k i] at h₂
    omega
  apply h.origin_bridge_top hz hr hi hk ho hk' (by nlinarith only [hp]) ha
  have h₄ : (i+i)*k≤3*p := by rw [Nat.add_mul];omega
  exact le_trans (Nat.mul_le_mul_right _ h₄)
    (by rw [Nat.mul_right_comm 3 p];exact Nat.mul_le_mul_right _ hl)

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_bridge_top
#print axioms A211384Rounding.Peak.origin_bridge_even
