import A211384Track22InterpPack

/-!
# A product bound on the doubling quotient at an exact halving
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem interior_half (hz : 1<z) (hq : 3≤q) (ho : ¬2∣q) :
    a (q/2)+q/2≤interior q z := by
  have hh := interior_pack hz (by omega : 0<q/2) (by omega : (1+1)*(q/2)≤q)
  rw [Nat.one_mul,Nat.one_mul,show q-1-q/2=q/2 by omega] at hh
  exact hh

theorem pack_product (hz : 1<z) (hq : 3≤q) (hp : IsPrime q)
    (hw : u*interior q z<a (2*q)) : u<Q 2 q*Q 2 (q/2) := by
  have ho := odd_prime_not_even hp hq
  have hh := interior_half hz hq ho
  have hg : a q≤Q 2 (q/2)*interior q z := by
    have ht := Nat.mul_le_mul_left (Q 2 (q/2)) hh
    rw [Nat.mul_add,quot, show 2*(q/2)=q-1 by omega] at ht
    have hu := Nat.mul_pos (q_pos (by decide : 0<2) (by omega : 0<q/2))
      (by omega : 0<q/2)
    rw [prime_step hp hq]
    omega
  apply Nat.lt_of_mul_lt_mul_right (a:=interior q z)
  rw [Nat.mul_assoc]
  rw [←quot] at hw
  exact Nat.lt_of_lt_of_le hw (Nat.mul_le_mul_left _ hg)

theorem Peak.pack_bound (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) :
    Q 2 z*(a (q/2)+q/2)<a (2*q) ∧ Q 2 z<Q 2 q*Q 2 (q/2) := by
  have ho := h.pair.odd
  have hq := h.pair.right.large
  have hi : 3≤q := by omega
  obtain ⟨_,_,_,_,_,hw⟩ := (h.crossing (by omega)).exact_half hb hs hf (by omega) he
  exact ⟨Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (interior_half (by omega) hi
    (odd_prime_not_even h.pair.right hi))) hw,pack_product (by omega) hi h.pair.right hw⟩

theorem Peak.pack_strict (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hh : Q 2 q*Q 2 (q/2)≤Q 2 z) : Q 2 z<Q 2 (z-1) := by
  exact Nat.lt_of_not_ge fun he=>Nat.not_le_of_lt (h.pack_bound hz hb hs hf he).2 hh

end A211384Rounding
#print axioms A211384Rounding.interior_half
#print axioms A211384Rounding.pack_product
#print axioms A211384Rounding.Peak.pack_bound
#print axioms A211384Rounding.Peak.pack_strict
