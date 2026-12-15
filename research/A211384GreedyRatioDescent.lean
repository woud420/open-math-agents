import A211384GreedyRatioWindow

/-!
# Descent across more than one copy of the previous term
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

variable {d k u c g b : ℕ}

theorem small_remainder (hd : 3≤d) (hk : 2≤k) (hu : Bad (k*d))
    (ha : u*a d=c*a (d-1)+g)
    (hb : b∣c*mult k d) (he : b∣u*mult k (d-1))
    (hs : mult k d*g<b*a (d-1)+u*k)
    (hw : u*window k d<b*a (d-1)+mult k d*g)
    (hl : u*window k d<2*mult k d) (hp : 0<u) :
    g=1 ∧ u*a k∣mult k d ∧ c*mult k d=u*mult k (d-1) := by
  obtain ⟨h₀,h₁,h₂⟩ := scaled_window hd hk hu ha hb he hs hw
  obtain ⟨h₃,h₄,_⟩ := window_test hd hk hu
  have h₅ := Nat.mul_le_mul_left u h₄
  have h₆ := Nat.mul_pos hp ((show 0<k by omega).trans_le h₃)
  have h₇ : 0<g := Nat.pos_of_mul_pos_left (show 0 < mult k d*g by omega)
  have h₈ : g<2 := Nat.lt_of_mul_lt_mul_left (by rw [mul_comm _ 2];omega :
      mult k d*g < mult k d*2)
  rw [show g=1 by omega,mul_one] at h₂
  exact ⟨by omega,h₂,h₀⟩

theorem rational_descent (hd : 26≤d) (hn : ¬d.Prime)
    (hk : 2≤k) (hu : Bad (k*d))
    (ha : u*a d=c*a (d-1)+g)
    (hb : b∣c*mult k d) (he : b∣u*mult k (d-1))
    (hs : mult k d*g<b*a (d-1)+u*k)
    (hw : u*window k d<b*a (d-1)+mult k d*g)
    (hl : u*window k d<2*mult k d) (hp : 0<u)
    (ht : u=c ∨ ¬u*a k∣mult k d ∨ c*mult k d≠u*mult k (d-1)) :
    Bad d ∧ Earlier (k*d) := by
  obtain ⟨h₀,h₁,h₂⟩ := small_remainder (by omega) hk hu ha hb he hs hw hl hp
  have h₃ := ht.resolve_right (by tauto)
  have h₄ := increasing (show d-1<d by omega)
  rw [←h₃] at ha
  have h₅ : u*(a d-a (d-1))=1 := by rw [Nat.mul_sub];omega
  have h₆ := Nat.le_mul_of_pos_left (a d-a (d-1)) hp
  have h₇ : Bad d := ⟨by omega,hn,by omega,by omega,by omega⟩
  exact ⟨h₇,d,by nlinarith,h₇⟩

theorem exceptional_window (hd : 3≤d) (hk : 2≤k) (hu : Bad (k*d))
    (ha : a d=c*a (d-1)+1) (hv : ¬a k∣mult k d) :
    a (d-1)+k ≤ mult k d ∨ a (d-1)+mult k d≤window k d := by
  by_contra! h
  obtain ⟨t,_,ht,_⟩ := ratio_window hd hk hu
    (u:=1) (c:=c) (by simpa) (one_dvd _) (one_dvd _) (by simpa using h.1)
    (by simpa using h.2)
  exact hv ⟨t,by simpa using ht⟩

end A211384Greedy
#print axioms A211384Greedy.small_remainder
#print axioms A211384Greedy.rational_descent
#print axioms A211384Greedy.exceptional_window
