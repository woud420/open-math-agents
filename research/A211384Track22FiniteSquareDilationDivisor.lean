import A211384Track22FiniteSquareDilationSpacing

/-!
# Bounds for close odd divisors with no restriction on the two primes
-/
namespace A211384Rounding

open Finset
variable {x y i j k p n d b t u v r s m l M J A B C R N W H D : ℕ}


variable {q z : ℕ}

private theorem close_factor (hz : 1<z) (hu : z=r*u) (hv : z=s*v)
    (hr : ¬2∣r) (hs : ¬2∣s) (hl : r<s) (hh : s≤2*r) :
    1<r ∧ v+2≤u ∧ u≤2*v := by
  have hv' := Nat.pos_of_mul_pos_left (by omega : 0<s*v)
  have hi : v<u := by
    apply Nat.lt_of_mul_lt_mul_left (a:=r)
    exact Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right hl hv') (hv.symm.trans hu)
  have hm : u≤2*v := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<r)
    rw [Nat.mul_left_comm r 2 v,←Nat.mul_assoc 2 r,←hu,hv]
    exact Nat.mul_le_mul_right _ hh
  have he := congrArg (· % 2) (hu.symm.trans hv)
  rw [Nat.mul_mod,Nat.mul_mod s,show r%2=1 by omega,show s%2=1 by omega,Nat.one_mul,
    Nat.one_mul] at he
  exact ⟨by omega,by omega,hm⟩

/-- The cofactor difference is even, so the q-row always separates the
two samples by four places. This includes q=3 and neighbouring cofactors. -/
theorem Peak.dilation_divisor (h : Peak 2 q z) (hr : ¬2∣r) (hs : ¬2∣s)
    (ha : z=r*u) (hb : z=s*v) (hl : r<s) (hd : s≤2*r)
    (hh : 10≤H) (hk : k<2^H) (hu : 24*H≤k) (hx : 2^(k+20*H+6)≤q*v) :
    2^(k-24*H)<Q 2 z^(4*(20*H+1)) := by
  obtain ⟨hr',hi,hm⟩ := close_factor h.base ha hb hr hs hl hd
  have hq := h.pair.right.large
  have h₀ := Nat.mul_le_mul_left q hi
  have h₁ := Nat.mul_le_mul_left q hm
  rw [Nat.mul_add] at h₀
  rw [Nat.mul_left_comm] at h₁
  obtain ⟨hn,h₃⟩ := h.joint_low hr' hr ha
  obtain ⟨_,h₂⟩ := h.joint_low (by omega) hs hb
  rw [show 4*(20*H+1)=2*(2*(20*H+1)) by omega,Nat.pow_mul,Nat.pow_two]
  exact h.before.dilation_spacing hh hk hu hx (by omega) h₁ hn h₂ h₃

/-- No cutoff on the base or support is needed when the odd multiplier
is large in relation to the doubling quotient. -/
theorem Peak.dilation_sparse (h : Peak 2 q z)
    (hh : 10≤H) (hk : k<2^H) (hu : 24*H≤k)
    (hx : 2^(k+20*H+6)≤q) (hb : Q 2 z^(4*(20*H+1))≤2^(k-24*H)) :
    JointSparse z := by
  rintro r s ⟨u,ha⟩ ⟨v,hv⟩ hr hs hl
  have hz := h.base
  have hv' := Nat.pos_of_mul_pos_left (by omega : 0<s*v)
  exact Nat.lt_of_not_ge fun hd=>Nat.not_le_of_lt
    (h.dilation_divisor hr hs ha hv hl hd hh hk hu
      (Nat.le_trans hx (Nat.le_mul_of_pos_right q hv'))) hb

end A211384Rounding
#print axioms A211384Rounding.Peak.dilation_divisor
#print axioms A211384Rounding.Peak.dilation_sparse
