import A211384Track22FiniteReturnLogLadder

/-!
# Eight projected centers control twelve doublings
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

inductive ReturnLadder (n b d : Nat) : Nat → Nat → Prop
  | first {w : Nat} : 4096*d≤w → 3*w<n → Q 2 w≤b → ReturnLadder n b d 0 w
  | step {w x k : Nat} : ReturnLadder n b d k x →
      4096*x≤w → 3*w<n → Q 2 w≤b → ReturnLadder n b d (k+1) w

theorem ReturnLadder.price (h : ReturnLadder n b d k w)
    (hn : Prior n) (hd : 1<d) (hk : k≤7) :
    4096*d≤w ∧ ∃ y, 1<y ∧ y≤w ∧ w≤30*y ∧
      Q 2 d^(k+5)≤b^(k+1)*Q (17+2*k) y := by
  induction h with
  | first hw ht hb =>
    obtain ⟨y,hy,hl,hu,hh⟩ := hn.return_ladder_start hd (by omega) ht hb
    exact ⟨hw,y,hy,hl,by omega, by simpa using hh⟩
  | @step w x k _ hw ht hb ih =>
    obtain ⟨hr,y,hy,hl,_,hh⟩ := ih (by omega)
    obtain ⟨v,hv,hi,hj,hu⟩ := hn.return_ladder_step hd (by omega : 4096*d≤w) ht hb hy
      (by omega) (by omega : 17≤17+2*k) (by omega) (by omega)
    refine ⟨by omega,v,hv,hi,hj,?_⟩
    rw [show k+1+5=k+5+1 by omega, Nat.pow_succ', Nat.pow_succ b,
      Nat.mul_assoc (b^(k+1)), show 17+2*(k+1)=17+2*k+2 by omega]
    exact Nat.le_trans (Nat.mul_le_mul_left _ hh)
      (by rw [Nat.mul_left_comm];exact Nat.mul_le_mul_left _ hu)

theorem Peak.return_ladder_pay (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z<q) (hd : 1<d) (hu : 30≤u)
    (hl : ReturnLadder (2*q*z) (Q 2 z) d 7 (q*u))
    (he : z=r*u) (hr : 4096≤r) :
    Q 2 d^12 ≤ Q 2 z^8*packCeiling z^5 := by
  obtain ⟨_,y,hy,hx,hw,hp⟩ := hl.price h.before hd (by decide)
  refine Nat.le_trans hp (Nat.mul_le_mul_left _ ?_)
  have h₁ : q*z=r*(q*u) := by rw [he,Nat.mul_left_comm]
  let m := q*z/(31*y)
  have hm : 63≤m := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<31*y)).mpr
    rw [h₁]
    exact Nat.le_trans (by omega) (Nat.mul_le_mul_right _ hr)
  have h₂ := Nat.lt_mul_div_succ (q*z) (by omega : 0<31*y)
  rw [Nat.mul_comm (31*y)] at h₂
  change q*z<(m+1)*(31*y) at h₂
  have h₃ : 31*(m+1)≤2^5*(m-1) := by omega
  have h₄ := Nat.mul_le_mul_right y h₃
  rw [Nat.mul_comm 31,Nat.mul_assoc] at h₄
  have h₅ := Nat.mul_le_mul_left q hu
  rw [Nat.mul_comm q 30] at h₅
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<y))
  rw [quot]
  exact h.pack_chain_from hz hb hs hf hq (by omega : 2≤m)
    (Nat.div_mul_le_self _ _) (by omega) (by omega)

end A211384Rounding
#print axioms A211384Rounding.ReturnLadder.price
#print axioms A211384Rounding.Peak.return_ladder_pay
