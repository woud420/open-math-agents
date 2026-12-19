import A211384Track22JointManyLongCost

/-!
# The combined allowance for all deletion quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A H : Nat} {l : List Nat}

theorem many_large_pos (hb : 0<b) (hd : 0<H) (m : Nat) : 0<manyLarge b H m :=
  Nat.mul_pos (Nat.pow_pos hb) hd

theorem many_large_base (hb : 0<b) (H m : Nat) : manyBase b H≤manyLarge b H m :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_of_le (by decide : 1<2) (by omega : 30≤m+30))))

set_option exponentiation.threshold 100000

theorem many_scaled_long (hb : 0<H) (hk : 1000000≤k)
    (hh : x^(2^14)≤H^(4*(10000*(k+1)+100))) : x^manyScale≤H^(3*manyScale*k) := by
  have he := Nat.pow_le_pow_left hh (2^16)
  rw [←Nat.pow_mul,←Nat.pow_add,←Nat.pow_mul] at he
  have hf : 4*(10000*(k+1)+100)*2^16≤3*manyScale*k := by
    clear hb hh he
    rw [show manyScale=2^14*2^16 by decide,←Nat.mul_assoc 3,
      Nat.mul_right_comm _ (2^16) k]
    rw [show 3*2^14=(49152:Nat) by decide]
    have hu : 4*(10000*(k+1)+100)≤49152*k := by
      rw [Nat.mul_add 4,←Nat.mul_assoc 4,Nat.mul_add]
      omega
    exact Nat.mul_le_mul_right _ hu
  rw [show (14:Nat)+16=30 by decide,←show manyScale=2^30 from rfl] at he
  exact Nat.le_trans he (Nat.pow_le_pow_right hb hf)

theorem ManyLayout.long (h : ManyLayout b p A l m) (hn : Prior n) (hh : 2*A<n)
    (hd : HighAt A d) (hb : 0<b) (hp : 0<p) (hk : 1000000≤k)
    (hu : p<2^(10000*(k+1)+100)) :
    ManyCharge A (manyLarge b (Q 2 d) l.length) (fee p (l.drop 30)) 1 (3*manyScale*k) 0 := by
  have hH := many_large_pos hb (q_pos (by decide : 0<2) (by have := hd.large;omega : 0<d)) l.length
  refine ⟨[],by simp,by simp,?_⟩
  rw [fee_nil,Nat.one_pow,Nat.one_mul,Nat.mul_one]
  by_cases he : 30≤l.length
  · exact many_scaled_long hH hk (h.long_cost hn hh hd hb hp (Nat.le_of_lt hu)
      (List.take_append_drop 30 l).symm (by rw [List.length_take];omega : 2*14+2≤_))
  rw [List.drop_eq_nil_of_le (by omega : l.length≤30),fee_nil,Nat.one_pow]
  exact Nat.pow_pos hH

theorem ManyLayout.combined (h : ManyLayout b p A l m) (hn : Prior n) (hh : 2*A<n)
    (hd : HighAt A d) (hb : 0<b) (hp : 0<p) (hk : 1000000≤k)
    (hu : p<2^(10000*(k+1)+100)) :
    ManyCharge A (manyLarge b (Q 2 d) l.length) (fee p l) 1 (9974*manyScale*k) 1830 := by
  have hs := h.short hn hh hd hb hp hk hu
  have hw : 0<manyBase b (Q 2 d) := Nat.mul_pos (Nat.pow_pos hb) (q_pos
    (by decide : 0<2) (by have := hd.large;omega))
  have ht := hs.cap hw (many_large_base hb _ l.length) (Nat.le_refl _) (Nat.le_refl _)
  have hv := ht.combine (h.long hn hh hd hb hp hk hu)
  rw [←five_fee_append,List.take_append_drop,Nat.one_mul,Nat.add_zero,
    ←Nat.add_mul,←Nat.add_mul] at hv
  exact hv

end A211384Rounding
#print axioms A211384Rounding.many_large_pos
#print axioms A211384Rounding.many_large_base
#print axioms A211384Rounding.many_scaled_long
#print axioms A211384Rounding.ManyLayout.long
#print axioms A211384Rounding.ManyLayout.combined
