import A211384Bit19Read

/-!
# The high bit of each counter certifies its upper bound
-/
namespace A211384Bit19
open A211384Short
set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option exponentiation.threshold 1024

variable {L : List Row} {x n k i j c b : ℕ}

theorem pad_counter (hx : x<base) (hi : i<k) (hj : j<17) :
    read base (x*(rep*pad k)) (17*i+j) = x := by
  have hw : x*rep<word :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (show x≤base-1 by omega)) (by decide)
  rw [←mul_assoc,←via_words _ _ _ hj,read_pad hw hi,pick_rep hx hj]

theorem counter_high (x u : ℕ) :
    x.testBit (40*u+39) = decide (549755813888 ≤ read base x u) := by
  rw [Nat.testBit_eq_decide_div_mod_eq,read_div,show base=2^40 by decide,pow_add,
    pow_mul,←Nat.div_div_eq_div_mul]
  norm_num
  omega

theorem packed_bound (h : clean L) (hs : bias L=b)
    (hl : b+totalCap L<549755813888) (hc : b+c<549755813888)
    (ho : ok L b n k c) (hi : i<k) (hj : j<17) :
    pick (pack (n+i) L) j ≤ b+c := by
  have h₀ : bias L+totalCap L<base := by unfold base;omega
  have hw : 549755813887-b-c<base := by unfold base;omega
  have h₁ (a : ℕ) (ha : a<17*k) :
      read base (vec n k L) a + read base ((549755813887-b-c)*(rep*pad k)) a < base := by
    have hi' : a/17<k := by omega
    have hj' : a%17<17 := by omega
    have hv := vec_read (n:=n) h h₀ hi' hj'
    have hp := pad_counter hw hi' hj'
    rw [Nat.div_add_mod] at hv hp
    rw [hv,hp]
    have := pack_read h h₀ (n+a/17) _ hj'
    unfold base
    omega
  unfold ok at ho
  simp only [beq_iff_eq] at ho
  have he := congrArg (fun x : ℕ => x.testBit (40*(17*i+j)+39)) ho
  rw [Nat.testBit_and,Nat.zero_testBit,counter_high,counter_high,
    pad_counter (by decide : 549755813888<base) hi hj,read_add h₁ _ (by omega),
    pad_counter hw hi hj,vec_read h h₀ hi hj] at he
  simp only [le_refl,decide_true,Bool.and_true,decide_eq_false_iff_not] at he
  omega

end A211384Bit19
#print axioms A211384Bit19.packed_bound
