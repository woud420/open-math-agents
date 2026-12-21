import A211384Track22FiniteReturnOctaveList

/-!
# Paying part of each deletion with the octave bound
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_octave_growth (h : Peak 2 q z) (hh : ReturnOctave z b m)
    (hu : 1<u) (hl : 2^k*u*b^2≤q*z) :
    a (2^k*u)^m≤Q 2 z^((m+1)*k)*a u^m := by
  induction k with
  | zero=>simp
  | succ k ih =>
    have hi := Nat.le_mul_of_pos_left u (Nat.two_pow_pos k)
    rw [Nat.pow_succ',Nat.mul_assoc 2 (2^k)] at hl ⊢
    have hd := h.return_octave (by omega : 1<2^k*u) hl hh
    have hp := ih (by rw [Nat.mul_assoc 2 (2^k*u)] at hl;omega)
    rw [Nat.mul_succ,Nat.pow_add,Nat.mul_comm (Q 2 z^_),Nat.mul_assoc]
    have ht := Nat.mul_le_mul hd hp
    rw [←Nat.mul_pow,quot] at ht
    exact ht

theorem Peak.return_octave_ratio (h : Peak 2 q z) (hh : ReturnOctave z b m)
    (hz : 26≤z) (hc : 0<c)
    (hs : (test 2 q z).oneSided c) (hf : (test 2 q z).fits c)
    (hq : z<q) (ht : 1<s) (hr : s<r) (hu : 0<u) (he : r*(s*u)=z)
    (hw : k≤Nat.log 2 s+1) (hl : 2^k*b^2≤r*s) :
    Q s (q*u)^m≤Q 2 z^((m+1)*k)*packCeiling z^((Nat.log 2 s+1-k)*m) := by
  have hx := Nat.lt_pow_succ_log_self (by decide : 1<2) s
  have hi : s*r≤2^(Nat.log 2 s+1)*(r-1) := by
    have hw := Nat.mul_le_mul_right (r-1) hx
    rw [Nat.succ_mul,Nat.mul_sub,Nat.mul_one] at hw
    change _ + _ ≤ 2^(Nat.log 2 s+1)*(r-1) at hw
    omega
  have hp := Nat.le_mul_of_pos_right q hu
  have hd := h.return_octave_growth hh (by omega : 1<q*u) (k:=k) (by
    rw [←he]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
      (Nat.le_trans (Nat.mul_le_mul_right (q*u) hl) (Nat.le_of_eq (by ac_rfl))))
  have hv : a (s*(q*u))≤packCeiling z^(Nat.log 2 s+1-k)*a (2^k*(q*u)) := by
    apply h.pack_chain_from hz hc hs hf hq (by omega : 2≤r)
    · rw [←he];exact Nat.le_of_eq (by ac_rfl)
    · exact Nat.le_trans hp (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k))
    rw [←he,show q*(r*(s*u))=s*r*(q*u) by ac_rfl]
    refine Nat.le_trans (Nat.mul_le_mul_right _ hi) (Nat.le_of_eq ?_)
    have he' : 2^(Nat.log 2 s+1)=2^(Nat.log 2 s+1-k)*2^k := by
      rw [←Nat.pow_add,Nat.sub_add_cancel hw]
    rw [he']
    ring
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=m) (positive (by omega : 0<q*u)))
  rw [←Nat.mul_pow,quot]
  refine Nat.le_trans (Nat.pow_le_pow_left hv m) ?_
  rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm (Q 2 z^_),Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hd

end A211384Rounding
#print axioms A211384Rounding.Peak.return_octave_growth
#print axioms A211384Rounding.Peak.return_octave_ratio
