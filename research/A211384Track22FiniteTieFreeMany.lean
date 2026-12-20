import A211384Track22FiniteTieFreeDescent

/-!
# The allowable earlier cutoff depends on the size of any proposed prime support
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_repeated (h : Prior n) (hw : 0<w) (hn : (6*w)^t<n) :
    (a w)^t≤3^t*a ((6*w)^t) := by
  induction t with
  | zero => rw [Nat.pow_zero,Nat.pow_zero,Nat.pow_zero];decide
  | succ t ih =>
    have hp : 0<6*w := by omega
    have hn' := Nat.pow_le_pow_right hp (Nat.le_succ t)
    have ih' := ih (Nat.lt_of_le_of_lt hn' hn)
    have ht := h.tie_rectangle hw (Nat.pow_pos hp (n:=t)) (by rwa [←Nat.pow_succ'])
    rw [Nat.pow_succ',@Nat.pow_succ' 3 t,@Nat.pow_succ' (6*w) t]
    apply Nat.le_trans (Nat.mul_le_mul_left _ ih')
    rw [Nat.mul_left_comm,Nat.mul_comm 3,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ht

theorem tie_dense_early_uniform (b c k : Nat) (hb : 3≤b) :
    ∃ r, ∀ n d u v w (S : Finset Nat), Prior n → r≤d →
      d≤2*u → 5*d≤6*v → v<n → a u*a v<c*d^k*modulus d →
      0<w → (6*w)^(8*S.card)≤d → (∀ t∈S, IsPrime t) →
      TiePriced d b S (fun _=>a w) := by
  obtain ⟨r,hr⟩ := tie_priced_uniform b c k 1 hb
  refine ⟨r+2,?_⟩
  intro n d u v w S h hd hu hv hn hc hw he hs
  let y := (6*w)^S.card
  have hh : y^8≤d := by unfold y;rw [←Nat.pow_mul,Nat.mul_comm S.card];exact he
  have hy : 0<y := Nat.pow_pos (by omega)
  have hv' : v^8>d := by
    have ht := Nat.mul_le_mul_right v (by omega : 2≤v)
    have hg := Nat.pow_le_pow_right (by omega : 0<v) (by decide : 2≤8)
    rw [Nat.pow_two] at hg
    omega
  have hn' : y<n := by
    by_contra! ht
    have := Nat.pow_le_pow_left (by omega : v≤y) 8
    omega
  have hp := h.tie_repeated hw hn'
  apply hr n d u v y S _ h (by omega) hu hv hn hc hy hh hs
    (fun t _=>positive hw)
  rw [Finset.prod_const,Nat.pow_one]
  have he' := Nat.le_trans (Nat.pow_le_pow_left (by omega : 3≤6*w) S.card)
    (Nat.le_trans (Nat.le_self_pow (by decide : (8:Nat)≠0) _) hh)
  exact Nat.le_trans hp (Nat.mul_le_mul_right _ he')

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_repeated
#print axioms A211384Rounding.tie_dense_early_uniform
