import A211384Track22FixPack

/-!
# Fitting the terminal window and all compressed doublings
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem FixPlan.fit (hf : FixPlan p k m) (hh : 1000*(p*p)≤q) (hr : p<r) :
    let t := q*r
    let x := 2^k*(2*r)
    1000*(p*r)≤t ∧ x≤p*r ∧ 9*t≤3*m*t+100*x ∧
      2^k*(3*m*t+100*x+8*p)≤2*(p*t) := by
  let t := q*r
  let x := 2^k*(2*r)
  have hl := hf.lower
  have hk := hf.room
  have h₁ := Nat.pow_pos (by decide : 0<2) (n:=k)
  have h₂ := Nat.le_mul_of_pos_right p (by omega : 0<p)
  have h₃ := Nat.mul_le_mul_right r (by omega : 1000*p≤q)
  rw [Nat.mul_assoc] at h₃
  have h₄ := Nat.mul_le_mul_right r (by omega : 2*2^k≤p)
  rw [Nat.mul_comm 2,Nat.mul_assoc] at h₄
  have h₅ := Nat.mul_le_mul_right t (by omega : 9≤3*m)
  refine ⟨h₃,h₄,Nat.le_trans h₅ (Nat.le_add_right ..),?_⟩
  have h₆ := Nat.le_mul_of_pos_right p (by omega : 0<r)
  have h₇ := Nat.mul_le_mul (by omega : 2^k≤p)
    (by omega : 100*x+8*p≤1000*(p*r))
  rw [Nat.mul_left_comm p 1000,←Nat.mul_assoc p p r,←Nat.mul_assoc 1000] at h₇
  have h₈ := Nat.le_trans h₇ (Nat.mul_le_mul_right r hh)
  have hs := hf.slack
  have h₉ := Nat.mul_le_mul_right t (show 3*m*2^k+1≤2*p by omega)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (3*m),Nat.mul_assoc,
    Nat.mul_assoc 2 p] at h₉
  change 2^k*(3*m*t+100*x+8*p)≤2*(p*t)
  rw [Nat.add_assoc,Nat.mul_add]
  exact Nat.le_trans (Nat.add_le_add_left h₈ _) h₉

theorem FixPlan.split (hf : FixPlan p k m) (hr : 1<r) (hc : Q 2 r≤b) :
    Q p r≤b*(Q (2^k) (2*r)*Q m (2^k*(2*r))) := by
  have he := Nat.mul_le_mul_right r hf.span
  rw [Nat.mul_comm (2*m) _,Nat.mul_comm 2 m,Nat.mul_assoc,
    Nat.mul_assoc,Nat.mul_left_comm (2^k) m] at he
  have hi := Nat.mul_le_mul_right (a r) hc
  rw [quot] at hi
  have hj := Nat.mul_le_mul_left (Q (2^k) (2*r)) hi
  rw [quot] at hj
  have hk := Nat.mul_le_mul_left (Q m (2^k*(2*r))) hj
  rw [quot] at hk
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<r))
  rw [quot]
  exact Nat.le_trans (term_mono he) (Nat.le_trans hk (Nat.le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.FixPlan.fit
#print axioms A211384Rounding.FixPlan.split
