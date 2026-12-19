import A211384Track22InterpTiny
import A211384Track22StepPair
import A211384Track22WidePower

/-!
# An even base with two prime factors bounds the other prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.tie_even_pair (h : Peak 2 q z) (hw : Widest 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (ho : 2∣z) (hc : ¬ThreeDistinct z) : 4*q≤z := by
  obtain ⟨r,s,x,hr,ht,hl,hx,rfl,_⟩ := h.step_nopair (by omega) hb hs hf hc
  have hp := hr.large
  have hr' : r=2 := by
    apply Classical.byContradiction
    intro hh
    exact hc ⟨2,r,s,twoPrime,hr,ht,Ne.symm hh,by omega,by omega,
      ho,Nat.dvd_mul_right ..,by rw [Nat.mul_left_comm];exact Nat.dvd_mul_right ..⟩
  subst r
  obtain ⟨ha,hd,he⟩ := h.step_resets (by omega) hb hs hf
  have hv := (h.interp_tiny_options ht hl hx hc ha hd he).1
  have hi : q≤s := by
    apply Nat.le_of_not_lt
    intro hu
    rw [Nat.mul_left_comm 2 s] at h hw hv
    exact Nat.not_lt_of_ge (Nat.le_of_eq hv.symm) (hw.strict h ht (by omega) (by omega) hu)
  rw [Nat.mul_comm s x,←Nat.mul_assoc]
  exact Nat.mul_le_mul (by omega) hi

end A211384Rounding
#print axioms A211384Rounding.Peak.tie_even_pair
