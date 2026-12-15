import A211384GreedyDoubledStep
import A211384GreedyDivide
import A211384GreedyWindow

/-!
# Testing a rational approximation to local growth without alignment
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

variable {d k u c g b : ℕ}

/-- The same spacing can be used on the two quotients even when
neither predecessor divides the other. -/
theorem scaled_window (hd : 3≤d) (hk : 2≤k) (hu : Bad (k*d))
    (ha : u*a d=c*a (d-1)+g)
    (hb : b∣c*mult k d) (he : b∣u*mult k (d-1))
    (hs : mult k d*g<b*a (d-1)+u*k)
    (hw : u*window k d<b*a (d-1)+mult k d*g) :
    c*mult k d=u*mult k (d-1) ∧
    u*(a (k*d)-a (left k d))=mult k d*g ∧ u*a k∣mult k d*g := by
  let T := a (k*d)-a (left k d)
  obtain ⟨h₀,h₁,h₂,_⟩ := window_test hd hk hu
  have h₃ : a (left k d)+T=a (k*d) :=
    Nat.add_sub_of_le (increasing.monotone (Nat.mul_le_mul_left k (Nat.sub_le ..)))
  have h₄ := congrArg (u * ·) h₃
  rw [mul_add,left,mult_eq k (d-1),mult_eq k d,mul_left_comm u (mult k d),ha,
    mul_add,←mul_assoc,←mul_assoc,mul_comm (mult k d) c] at h₄
  have h₅ := Nat.mul_le_mul_left u h₀
  have h₆ := Nat.mul_le_mul_left u h₁
  change u*k≤u*T at h₅
  change u*T≤u*window k d at h₆
  have h₇ : c*mult k d=u*mult k (d-1) := by
    rcases lt_trichotomy (c*mult k d) (u*mult k (d-1)) with h|h|h
    · have h' := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub he hb)
      have h'' := Nat.mul_le_mul_right (a (d-1)) h'
      rw [Nat.sub_mul] at h''
      omega
    · exact h
    · have h' := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hb he)
      have h'' := Nat.mul_le_mul_right (a (d-1)) h'
      rw [Nat.sub_mul] at h''
      omega
  rw [h₇] at h₄
  have h₈ : u*T=mult k d*g := by omega
  exact ⟨h₇,h₈,h₈ ▸ Nat.mul_dvd_mul_left u h₂⟩

theorem ratio_window (hd : 3≤d) (hk : 2≤k) (hu : Bad (k*d))
    (ha : u*a d=c*a (d-1)+1)
    (hb : b∣c*mult k d) (he : b∣u*mult k (d-1))
    (hs : mult k d<b*a (d-1)+u*k)
    (hw : u*window k d<b*a (d-1)+mult k d) :
    ∃ t, 0<t ∧ mult k d=u*a k*t ∧ mult k (d-1)=c*a k*t ∧
      a (k*d)=a (left k d)+a k*t := by
  have h := scaled_window hd hk hu ha hb he (by simpa) (by simpa)
  rw [mul_one] at h
  obtain ⟨h₀,h₁,h₂⟩ := h
  have h₃ : 0<u := by by_contra! hh;rw [show u=0 by omega,zero_mul] at ha;omega
  have h₄ := mult_lower (show 0<d by omega) k
  obtain ⟨t,ht⟩ := h₂
  have h₅ : 0<t := Nat.pos_of_mul_pos_left (show 0<u*a k*t by omega)
  have h₆ : u*(a k*t)=mult k d := by rw [←mul_assoc,←ht]
  have h₇ : a (k*d)-a (left k d)=a k*t :=
    Nat.eq_of_mul_eq_mul_left h₃ (h₁.trans h₆.symm)
  have h₈ := increasing (show left k d<k*d from Nat.mul_lt_mul_of_pos_left
    (by omega) (by omega))
  refine ⟨t,h₅,ht,Nat.eq_of_mul_eq_mul_left h₃ ?_,by omega⟩
  rw [←h₀,ht]
  ring

end A211384Greedy
#print axioms A211384Greedy.scaled_window
#print axioms A211384Greedy.ratio_window
