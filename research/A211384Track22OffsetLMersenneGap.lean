import A211384Track22OffsetLMersenneLength

/-!
# An obstruction at the predecessor of a Mersenne index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem mersenne_gap_identity (hx : 3≤x) :
    2*(x*x)-2 = (x+1)*(2*(x-1)) ∧ 2*(x*x)-2=(x-1)*(2*(x+1)) := by
  have hl := Nat.le_mul_of_pos_left x (by omega : 0<x)
  have hh : (x+1)*(x-1)=x*x-1 := by
    rw [Nat.mul_sub_one, Nat.add_mul,Nat.one_mul];omega
  constructor
  · rw [Nat.mul_left_comm (x+1),hh];omega
  rw [Nat.mul_left_comm (x-1),Nat.mul_comm (x-1),hh];omega

/-- The two neighboring factors of an odd-exponent Mersenne predecessor
would transfer low quotients to two inputs exactly four apart. -/
theorem AboveTwo.mersenne_gap (hg : AboveTwo) (b : Nat) :
    ∃ t, ∀ n r, Prior n → t≤r → ¬2∣r → 2*(2^r-1)<n → b<Q 2 (2^r-2) := by
  obtain ⟨u,hu⟩ := hg.triples.isolated b
  refine ⟨2*u+12,?_⟩
  intro n r h hr ho hn
  let j := r/2
  let x := 2^j
  have hj : 2*j+1=r := by unfold j;omega
  have hx : u+5≤x := by unfold x;have := Nat.lt_two_pow_self (n:=j);omega
  have he : 2^r=2*(x*x) := by
    rw [←hj,Nat.pow_succ',Nat.mul_comm 2 j,Nat.pow_mul,Nat.pow_two]
  have hd : 2∣x := by
    have hd := Nat.pow_dvd_pow 2 (by omega : 1≤j)
    rwa [Nat.pow_one] at hd
  have hl := Nat.mul_le_mul_right x (by omega : 3≤x)
  have hh := mersenne_gap_identity (by omega : 3≤x)
  apply Nat.lt_of_not_ge
  intro hc
  have hf := h.scale twoPrime (by omega : 1<2*(x-1)) (by omega : 0<x+1)
    (.inr (by omega)) (by rw [←hh.1];omega)
  have hg' := h.scale twoPrime (by omega : 1<2*(x+1)) (by omega : 0<x-1)
    (.inr (by omega)) (by rw [←hh.2];omega)
  rw [←hh.1] at hf
  rw [←hh.2] at hg'
  rw [he] at hc
  exact hu n _ _ h (by omega) (by omega) (by omega) (by omega)
    (Nat.le_trans hf hc) (Nat.le_trans hg' hc)

theorem mersenne_mod15 (_hr : 1<r) (he : (2^r-1)%15=1) : r%4=1 := by
  have := Nat.lt_two_pow_self (n:=r)
  have hh : 2^(r%4)%15=2 := by
    rw [mersenne_mod (by decide : 1<15) (by decide : 2^4%15=1)];omega
  have : r%4=0 ∨ r%4=1 ∨ r%4=2 ∨ r%4=3 := by omega
  rcases this with h|h|h|h <;> rw [h] at hh <;> first | exact h | contradiction

end A211384Rounding
#print axioms A211384Rounding.mersenne_gap_identity
#print axioms A211384Rounding.AboveTwo.mersenne_gap
#print axioms A211384Rounding.mersenne_mod15
