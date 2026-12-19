import A211384Track22OffsetLJunctionPush
import A211384Track22JointFixedColorEnd

/-!
# All tripling quotients telescope at least primes congruent to two
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A s : Nat} {l : List Nat}


theorem junction_window (hp : 73≤p) : ∃ j, 4*3^j<p ∧ p≤4*3^(j+1) := by
  have hh : p≤4*3^p := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.le_trans (Nat.pow_le_pow_left (by decide : 2≤3) _) (Nat.le_mul_of_pos_left _ (by decide)))
  obtain ⟨i,he,hf⟩ := least_of_exists (P:=fun i=>p≤4*3^i) ⟨p,hh⟩
  cases i with
  | zero => rw [Nat.pow_zero] at he;omega
  | succ i => exact ⟨i,Nat.lt_of_not_ge (hf i (by omega)),he⟩

theorem SingleBaseTwo.junction_run (f : SingleBaseTwo n b p A t) (hc : InterColor (p*A))
    (ht : 100*p*t*t≤d) (ho : (d::l).Pairwise (· < ·)) (hl : ∀ i∈d::l, Removed p A i)
    (hj : p≤4*3^(j+1)) :
    thirdQ (p*d)^(j+2)*fee p (d::l) ≤ (b^(4*(j+2)))^(l.length+1)*thirdQ A^(j+2) := by
  have h₀ := f.lo
  have h₁ := f.large
  have hu := Nat.le_mul_of_pos_left t (by omega : 0<100*p)
  have hv := Nat.le_mul_of_pos_left t (by omega : 0<100*p*t)
  have hb := Nat.lt_of_lt_of_le (q_pos (by decide) (Nat.lt_trans Nat.zero_lt_one f.low.1))
    f.low.2.2
  have H (d z) (hd : Removed p A d) (hd' : t≤d) (hz : 6*(p*d)≤z)
      (hn : 2*z<n) (hg : Q 2 z≤b) :
      thirdQ (p*d)^(j+2)*Q p d ≤ b^(4*(j+2))*thirdQ z^(j+2) := by
    have h₃ := Nat.mul_le_mul_right d h₀
    obtain ⟨he,hf,hn'⟩ := f.part_pair hd.dvd (by omega)
    have h₄ := Nat.pow_le_pow_left (f.before.off_junction_transfer (by omega) hn hf hg hz) (j+2)
    rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul] at h₄
    have h₅ := f.before.single_cube (by omega : 10000≤d) (by omega) hn' he hf
      (Nat.mul_le_mul_right _ hj)
    rw [←quot p] at h₅
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_right h₅ (positive (by omega))))
    rw [Nat.mul_left_comm]
    apply Nat.le_trans (Nat.mul_le_mul_left _ h₄)
    rw [←Nat.mul_assoc,←Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (by omega))
  induction l generalizing d with
  | nil =>
    have hd := hl d (.head _)
    have h₃ := f.junction_end hc hd ht
    have h₄ := Nat.le_mul_of_pos_left d (by omega : 0<p)
    have h₅ := f.part (Nat.dvd_mul_left A p) (by omega)
    rw [fee_cons,fee_nil,Nat.mul_one,List.length_nil,Nat.pow_one]
    exact H d A hd (by omega) (by omega) h₅.2.1 h₅.2.2
  | cons y l ih =>
    obtain ⟨hd,hy⟩ := List.forall_mem_cons.mp hl
    obtain ⟨ha,hr⟩ := List.pairwise_cons.mp ho
    have hx := ha y (.head _)
    have hh := ih (by omega) hr hy
    obtain ⟨_,hg,hn⟩ := f.part_pair (hy _ (.head _)).dvd (by omega)
    have h₃ := Nat.mul_le_mul_left p (Nat.le_of_lt (f.space hd (hy _ (.head _)) hx (by omega)))
    rw [Nat.mul_left_comm p] at h₃
    have h₄ := H d (p*y) hd (by omega) h₃ hn hg
    rw [fee_cons,←Nat.mul_assoc,List.length_cons,Nat.pow_succ' (m:=b^(4*(j+2))),
      Nat.mul_assoc (b^(4*(j+2)))]
    apply Nat.le_trans (Nat.mul_le_mul_right _ h₄)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hh

end A211384Rounding
#print axioms A211384Rounding.junction_window
#print axioms A211384Rounding.SingleBaseTwo.junction_run
