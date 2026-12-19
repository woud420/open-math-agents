import A211384Track22FourBoundOneRule
import A211384Track22OffsetLSevLast

/-!
# A short transfer ending at the larger low center
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem Prior.single_cube (h : Prior n) (hy : 10000≤y)
    (ht : 2*y+100≤t) (hn : 2*t<n)
    (hc : Q 2 y≤b) (hf : Q 2 t≤b)
    (hs : t≤4*3^k*y) :
    a t≤b^(k+2)*Q 2 ((t+1)/2)^(k+1)*a y := by
  let d := (t+1)/2
  let D := b*Q 2 ((t+1)/2)
  have hd : t≤2*d ∧ 2*d≤t+1 := by unfold d;omega
  have ha := Nat.mul_le_mul_right (a y) hc
  rw [quot] at ha
  have hb : 0<b := Nat.lt_of_lt_of_le (q_pos (by decide) (by omega : 0<y)) hc
  have h₀ : 0<D := Nat.mul_pos hb (q_pos (by decide) (by omega))
  have h₁ : d≤3^k*(2*y) := by
    rw [Nat.mul_assoc] at hs
    rw [Nat.mul_left_comm _ 2]
    omega
  have H (i) (hi : 1<i) (hh : 5*i≤t) : Q 3 i≤D := h.off_sev_cube hi hh hn hf
  have h₂ : a d≤D^k*a (2*y) := by
    clear hs
    generalize he : d=e at h₁ ⊢
    have htt : e≤d := Nat.le_of_eq he.symm
    clear he
    induction k generalizing e with
    | zero =>
      rw [Nat.pow_zero,Nat.one_mul] at h₁ ⊢
      exact term_mono h₁
    | succ k ih =>
      by_cases he : e≤3^k*(2*y)
      · exact Nat.le_trans (ih e he htt) (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right h₀ (by omega)))
      let i := (e+2)/3
      have hi : e≤3*i ∧ 3*i≤e+2 := by unfold i;omega
      have hx := Nat.le_mul_of_pos_left (2*y) (Nat.pow_pos (by decide : 0<3) (n:=k))
      have h₃ := H i (by omega) (by omega)
      have hk : i≤3^k*(2*y) := by rw [Nat.pow_succ',Nat.mul_assoc] at h₁;omega
      have hv := Nat.mul_le_mul h₃ (ih i hk (by omega))
      rw [quot,←Nat.mul_assoc,←Nat.pow_succ'] at hv
      exact Nat.le_trans (term_mono hi.1) hv
  have hu : a t≤D*a d := by
    have he := Nat.le_mul_of_pos_left (Q 2 d) hb
    have hj := Nat.mul_le_mul_right (a d) he
    rw [quot] at hj
    exact Nat.le_trans (term_mono hd.1) hj
  apply Nat.le_trans hu
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans h₂ (Nat.mul_le_mul_left _ ha)))
  unfold D
  rw [Nat.mul_pow, Nat.pow_succ (Q 2 _), Nat.pow_succ b (k+1),Nat.pow_succ b k]
  exact Nat.le_of_eq (by ac_rfl)

end A211384Rounding
#print axioms A211384Rounding.Prior.single_cube
