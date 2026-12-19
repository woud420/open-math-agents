import A211384Track22FourOddReserve

/-!
# Cancellation bounds the doubling maximum independently of all four primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

set_option exponentiation.threshold 3000

theorem fo_bound (hb : 0<b) (hd : 0<d) (hk : 2000≤k)
    (hc : d^(304*k-1000)≤b*(b^4*d)^(303*k)) : d≤b^2500 := by
  rw [show 304*k-1000=k-1000+303*k by omega,Nat.pow_add,Nat.mul_pow,
    ←Nat.pow_mul,←Nat.mul_assoc,Nat.mul_comm b,←Nat.pow_succ] at hc
  have hi := Nat.le_of_mul_le_mul_right hc (Nat.pow_pos hd)
  apply (Nat.pow_le_pow_iff_left (by omega : k-1000≠0)).mp
  rw [←Nat.pow_mul]
  exact Nat.le_trans hi (Nat.pow_le_pow_right hb (by omega))

theorem fo_log_blocks (hp : 2^608028≤p) :
    ∃ k, 2000≤k ∧ 2^(304*k+28)≤p ∧ p≤2^(304*k+332) := by
  have hi : 608028≤p.log2 := by
    apply Nat.le_of_not_lt
    intro hs
    exact Nat.not_le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=p))
      (Nat.pow_le_pow_of_le (by decide : 1<2) (by omega : p.log2+1≤608028))) hp
  let k := (p.log2-28)/304
  have hh : 2000≤k ∧ 304*k+28≤p.log2 ∧ p.log2+1≤304*k+332 := by unfold k;omega
  have hv := Nat.pow_pos (by decide : 0<2) (n:=608028)
  exact ⟨k,hh.1,Nat.le_trans (Nat.pow_le_pow_of_le (by decide) hh.2.1)
    (Nat.log2_self_le (by omega)),Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
      (Nat.pow_le_pow_of_le (by decide) hh.2.2)⟩

theorem FoCenters.maximum (hc : FoCenters n b (p*(q*r)) (p*(q*s)) (p*(r*s)) (q*(r*s)))
    (h : Prior n) (hd : HighAt (q*(r*s)) d)
    (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r) (hs : IsPrime s)
    (hi : p<q) (hj : q<r) (hk : r<s)
    (hv : 2^608028≤p) (hn : 2*(p*(q*(r*s)))<n)
    (hm : a (p*(q*(r*s)))≤b*modulus (p*(q*(r*s)))) :
    Q 2 d≤b^2500 := by
  obtain ⟨j,hu,h₁,h₂⟩ := fo_log_blocks hv
  have hl := hd.large
  have hw := hd.bound
  have hb := Nat.lt_of_lt_of_le (q_pos (by decide : 0<2)
    (by omega : 0<q*(r*s))) hc.last
  obtain ⟨x,y,z,hx,hx',hy,hy',hz,hz',he⟩ := hc.cost h hd hq.large hj hk
    (Nat.mul_le_mul_right _ (Nat.le_of_lt hi)) h₁ h₂ hb
  have h₃ := Nat.le_trans (Nat.pow_le_pow_of_le (by decide : 1<2)
    (by omega : 304*j-1000+1004≤304*j+28)) h₁
  have ha := h.fo_insert hx hx' hy hy' hz hz' hd h₃ hn
  have hh := Nat.le_trans (four_upper hp hq hr hs hm) (Nat.mul_le_mul_left _ he)
  have hf := Nat.mul_pos (q_pos (by decide : 0<foWidth) (by omega : 0<x))
    (Nat.mul_pos (q_pos (by decide : 0<foWidth) (by omega : 0<y))
      (q_pos (by decide : 0<foWidth) (by omega : 0<z)))
  exact fo_bound hb (q_pos (by decide) (by omega)) hu (tri_fee_cancel hf ha hh)

end A211384Rounding
#print axioms A211384Rounding.fo_bound
#print axioms A211384Rounding.fo_log_blocks
#print axioms A211384Rounding.FoCenters.maximum
