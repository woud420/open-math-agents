import A211384ScaleShortGap

/-!
# Counting changes by their exact multiplicative cost
-/
namespace A211384Scale
open Filter OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2000

theorem cost_drop {b e k : ℕ} (hb : 0<b) (he : b<e) (hk : 0<k)
    (hd : mult k e < mult k b) :
    (mult k b-mult k e)*a b*a e < a (k*e)*(a e-a b) := by
  have h₀ := increasing (Nat.mul_lt_mul_of_pos_left he hk)
  rw [mult_eq k b,mult_eq k e] at h₀
  have h₁ := Nat.mul_le_mul_right (a b) hd.le
  have h₂ : (mult k b-mult k e)*a b < mult k e*(a e-a b) := by
    rw [Nat.mul_sub,Nat.sub_mul];omega
  rw [mult_eq k e,mul_right_comm (mult k e) (a e)]
  exact Nat.mul_lt_mul_of_pos_right h₂ (pos e (by omega))

theorem cost_scale {p H : ℕ} (hp : 3≤p) (hh : 0<H)
    (ha : a (p^2-1)=a (p-1)*(a p*H+1)) :
    a (p^2-1)≤a p^2*H := by
  rw [ha,sq,mul_assoc]
  have h₅ := increasing (show p-1<p by omega)
  have h₆ : a (p-1)≤a p*H := h₅.le.trans (Nat.le_mul_of_pos_right _ hh)
  have h₇ := Nat.mul_le_mul_right (a p*H) (show a (p-1)+1≤a p from h₅)
  rw [add_mul,one_mul] at h₇
  rw [mul_add,mul_one]
  omega

theorem mass {p b e k H R F : ℕ} (hp : 3≤p) (hb : 0<b) (he : b<e)
    (hk : 0<k) (he' : k*e=p^2-1) (hh : 0<H)
    (ha : a (p^2-1)=a (p-1)*(a p*H+1))
    (hd : mult k e < mult k b) (hf : 0<F) (hx : F*a p≤a b)
    (hs : H*(a e-a b)≤R*F^2) :
    mult k b-mult k e<R ∧ a e<R*(F*a p) := by
  let d := mult k b-mult k e
  let z := F*a p
  have h₀ : 0<z := Nat.mul_pos hf (pos _ (by omega))
  have h₁ : 0<d := Nat.sub_pos_of_lt hd
  have h₂ := increasing he
  have h₃ := cost_drop hb he hk hd
  rw [he'] at h₃
  have h₄ : d*z*a e<R*z^2 := by
    calc
      _ ≤ d*a b*a e := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left d hx)
      _ < a (p^2-1)*(a e-a b) := h₃
      _ ≤ a p^2*H*(a e-a b) := Nat.mul_le_mul_right _ (cost_scale hp hh ha)
      _ ≤ a p^2*(R*F^2) := by rw [mul_assoc];exact Nat.mul_le_mul_left _ hs
      _ = _ := by unfold z;ring
  rw [sq,←mul_assoc R z z,mul_right_comm d z (a e)] at h₄
  have h₅ := Nat.lt_of_mul_lt_mul_right h₄
  have h₆ := (Nat.mul_le_mul_left d (hx.trans h₂.le)).trans_lt h₅
  exact ⟨Nat.lt_of_mul_lt_mul_right h₆,(Nat.le_mul_of_pos_left _ h₁).trans_lt h₅⟩

end A211384Scale
#print axioms A211384Scale.cost_drop
#print axioms A211384Scale.mass
