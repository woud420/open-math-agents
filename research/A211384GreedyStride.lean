import A211384GreedyMixedTriple

/-!
# Two consecutive changes of a quotient along multiples
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


def rise (k d : ℕ) := mult k d - mult (k-1) d

theorem rise_facts {k d : ℕ} (hk : 2≤k) (hd : 1<d) :
    0<rise k d ∧ a (k*d)=a ((k-1)*d)+rise k d*a d ∧
    (a (k*d)-a (k*d-1))+(d-1)≤rise k d*a d := by
  have h₀ := Nat.le_mul_of_pos_left d (by omega : 0<k)
  have h₁ := increasing (show (k-1)*d<k*d by rw [Nat.sub_mul,one_mul];omega)
  have h₂ := increasing (show k*d-1<k*d by omega)
  have h₃ : a ((k-1)*d)+(d-1)≤a (k*d-1) := by
    rw [show k*d-1=(k-1)*d+(d-1) by rw [Nat.sub_mul,one_mul];omega]
    suffices h : ∀ t, a ((k-1)*d)+t≤a ((k-1)*d+t) from h _
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have := increasing (show (k-1)*d+t<(k-1)*d+t+1 by omega)
      rw [←Nat.add_assoc ((k-1)*d) t 1]
      omega
  have h₄ := h₁
  rw [mult_eq k d,mult_eq (k-1) d] at h₄
  have h₅ := Nat.lt_of_mul_lt_mul_right h₄
  have h₆ : rise k d*a d=a (k*d)-a ((k-1)*d) := by
    rw [rise,Nat.sub_mul,←mult_eq,←mult_eq]
  exact ⟨Nat.sub_pos_of_lt h₅,by omega,by omega⟩

theorem rise_residue {k d b : ℕ} (hk : 2≤k) (hd : 1<d) (hu : Bad (k*d))
    (hb : b∣a (k*d-1)) (hc : b∣a ((k-1)*d)) (he : b∣a (d-1)) :
    (a d-a (d-1))*rise k d ≡ 1 [MOD b] := by
  have h₀ := (rise_facts hk hd).2.1
  have h₁ := hu.2.2.2.2
  have h₄ := Nat.mul_pos (rise_facts hk hd).1 (pos d (by omega))
  have h₂ := increasing (show d-1<d by omega)
  have h₃ : a d-a (d-1) ≡ a d [MOD b] := by
    apply (Nat.modEq_iff_dvd' (Nat.sub_le ..)).mpr
    rwa [Nat.sub_sub_self h₂.le]
  apply (h₃.mul_right _).trans
  rw [mul_comm]
  symm
  apply (Nat.modEq_iff_dvd' (by omega : 1≤rise k d*a d)).mpr
  rw [show rise k d*a d-1=a (k*d-1)-a ((k-1)*d) by omega]
  exact Nat.dvd_sub hb hc

#print axioms rise_facts
#print axioms rise_residue
end A211384Greedy
