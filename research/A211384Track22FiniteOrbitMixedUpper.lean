import A211384Track22FiniteOrbitMixedRun

/-!
# Uniform amplification above either side with no relative prime size condition
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_mixed_upper (h : Peak p q (w+1))
    (hi : 0< i) (hp : 64*(i*i)≤p) (hq : 32*(i*i)≤q) (hw : 8*i≤w)
    (ha : 3*q*(w+1)≤d) (hb : d<p*q*(w+1)) :
    a (w+1)^i*a (q*(w+1))≤a w^i*a d := by
  have h₁ := Nat.le_mul_of_pos_left i hi
  have h₂ := Nat.le_mul_of_pos_right q (show 0<w+1 by omega)
  have h₃ := Nat.le_mul_of_pos_left w hi
  obtain ⟨k,hk,ho,hl,hm⟩ := odd_above (show 0< i*w by omega)
    (show 0<q*(w+1) by omega)
  rw [Nat.mul_left_comm k i] at hl hm
  have h₄ : 2*(i*(k*w))≤3*q*(w+1) := by
    have h₅ := Nat.mul_le_mul_right w (show 4*i≤q by omega)
    rw [Nat.mul_assoc 3,Nat.mul_succ q]
    rw [Nat.mul_succ q] at hm
    rw [Nat.mul_assoc 4] at h₅
    omega
  have h₆ : k≤2*q := by
    have h₇ := Nat.le_mul_of_pos_left (k*w) hi
    have h₈ := Nat.mul_le_mul_left q (show 3*(w+1)≤4*w by omega)
    rw [Nat.mul_left_comm,Nat.mul_left_comm q 4,←Nat.mul_assoc 3] at h₈
    apply Nat.le_of_mul_le_mul_right _ (show 0<w by omega)
    rw [Nat.mul_assoc 2]
    omega
  have h₉ : (i+i)*(k*w)≤d := by rw [←Nat.two_mul,Nat.mul_assoc];exact le_trans h₄ ha
  exact le_trans (Nat.mul_le_mul_left _ (term_mono hl)) (le_trans
    (h.orbit_mixed_run hi (by nlinarith only [hp]) (by nlinarith only [hq]) (by omega)
      hk h₆ ho (lt_of_le_of_lt h₉ hb)) (Nat.mul_le_mul_left _ (term_mono h₉)))

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_mixed_upper
