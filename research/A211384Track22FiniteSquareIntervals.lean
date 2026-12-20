import A211384Track22FiniteSquareCostResult

/-!
# Simultaneous constant intervals without selecting primes

In the exact half case, both Q_k(x) and Q_(k/i)(ix) are
nonincreasing while kx is in the terminal block. If their rounded
values are constant, Q_i(x), their ratio, must be constant too.
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def MeshWindow (q z k x : Nat) :=
  2*q≤x ∧ q*(z-1)≤k*x ∧ k*x<q*z

theorem Peak.window_cost (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z<q) (hx : MeshWindow q z k x)
    (hi : 0 < i) (hd : i≤d) (hm : i∣k) (hu : 2*i≤k) :
    Q i x≤meshCharge z d := by
  obtain ⟨hl,ht,hy⟩ := hx
  have hp : 0<x := by omega
  apply Nat.le_of_mul_le_mul_right _ (positive hp)
  rw [quot]
  have hu' : 2≤k/i := (Nat.le_div_iff_mul_le hi).mpr hu
  apply h.pack_chain_from hz hb hs hf hq hu'
  · rw [←Nat.mul_assoc,Nat.div_mul_cancel hm]
    exact Nat.le_of_lt hy
  · omega
  have hw := Nat.lt_pow_succ_log_self (by decide : 1<2) d
  have h₁ := Nat.mul_le_mul_right i (by omega : k/i≤2*(k/i-1))
  rw [Nat.div_mul_cancel hm,Nat.mul_assoc,Nat.mul_comm _ i] at h₁
  have hn : q*z≤k*x+q := by rw [Nat.mul_sub,Nat.mul_one] at ht;omega
  have h₂ := Nat.mul_le_mul_left (2*(k/i-1)) (show i+1≤2^(Nat.log 2 d).succ by omega)
  rw [Nat.mul_succ,Nat.mul_assoc,Nat.mul_comm (k/i-1),Nat.mul_assoc 2 (k/i-1),
    Nat.mul_comm (k/i-1),←Nat.mul_assoc 2 (2^_),←Nat.pow_succ'] at h₂
  have h₃ := Nat.mul_le_mul_right x
    (by omega : k+1≤2^((Nat.log 2 d).succ).succ*(k/i-1))
  rw [Nat.succ_mul] at h₃
  exact Nat.le_trans (by omega) h₃

theorem Peak.window_order (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z)
    (hx : MeshWindow q z k x) (hy : MeshWindow q z k y) (hl : x≤y)
    (hi : 0 < i) (hd : i∣k) :
    Q (k/i) (i*y)≤Q (k/i) (i*x) := by
  apply h.pack_reverse hz hb hs hf he
  · rw [←Nat.mul_assoc,Nat.div_mul_cancel hd]
    exact hx.2.1
  · rw [←Nat.mul_assoc,Nat.div_mul_cancel hd]
    exact hy.2.2
  · exact Nat.mul_le_mul_left _ hl
  exact Nat.le_trans hy.1 (Nat.le_mul_of_pos_left _ hi)

theorem Peak.window_top (h : Peak 2 q z) (hx : MeshWindow q z k x)
    (hi : 0 < i) (hd : i∣k) :
    0<Q (k/i) (i*x) ∧ Q (k/i) (i*x)<Q z q := by
  obtain ⟨hl,ht,hy⟩ := hx
  have hv := h.pair.right.large
  have hz := h.base
  have hk : 0<k := Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le (Nat.mul_pos
    (by omega : 0<q) (by omega)) ht)
  have hu := Nat.div_mul_cancel hd
  have hm : q ≤ i*x := Nat.le_trans (by omega : q≤x) (Nat.le_mul_of_pos_left _ hi)
  refine ⟨q_pos (Nat.pos_of_mul_pos_right (by omega : 0<k/i*i)) (by omega),?_⟩
  apply Nat.lt_of_mul_lt_mul_right (a:=a (i*x))
  rw [quot,←Nat.mul_assoc,hu]
  have hx' := gap (Nat.le_of_lt hy)
  have hg := Nat.mul_le_mul_left (Q z q) (term_mono hm)
  rw [quot,Nat.mul_comm z q] at hg
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.window_cost
#print axioms A211384Rounding.Peak.window_order
#print axioms A211384Rounding.Peak.window_top
