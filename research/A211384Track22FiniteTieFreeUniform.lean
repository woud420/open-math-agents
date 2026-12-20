import A211384Track22FiniteTieFreeTrace

/-!
# The shared allowance can be any polynomially bounded factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_fresh_uniform (b c k m : Nat) (hb : 3≤b) :
    ∃ w, ∀ n d u v j, Prior n → w≤d → d≤2*u → 5*d≤6*v → v<n →
      a u*a v<c*d^k*modulus d → 0<j → j≤d^m → TieFresh d b j := by
  let r := (Nat.factorial b).log2+1
  obtain ⟨w,hw⟩ := ratio_four_uniform c k
  obtain ⟨t,ht⟩ := tie_gap_uniform (c*Nat.factorial b) (k+(m+r))
  refine ⟨w+t+2,?_⟩
  intro n d u v j h hd hu hv hn hc hj hj'
  have hs := hw n d u v h (by omega) hu hv hn hc
  have hr := ht n d h (by omega)
  obtain ⟨p,x,rfl,hp⟩ := tie_least_exists (by omega : 1<d)
  have hp' := hp.1.large
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<p*x)
  have h₁ := tie_chain_power hx (Nat.le_of_lt (Nat.lt_log2_self (n:=Nat.factorial b)))
  have h₂ := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left x (by omega : 0<p)) r
  have h₃ := Nat.le_trans h₁ (Nat.mul_le_mul_left _ h₂)
  have h₄ := Nat.mul_le_mul_left (c*(p*x)^k) (Nat.mul_le_mul hj' h₃)
  rw [show c*(p*x)^k*((p*x)^m*(Nat.factorial b*(p*x)^r))=
      c*Nat.factorial b*(p*x)^(k+(m+r))
    by rw [Nat.pow_add (p*x) k, Nat.pow_add (p*x) m];ac_rfl] at h₄
  obtain ⟨l,hl⟩ := tie_free_exists hp.1 hx (Nat.factorial b) j
  exact hl.trace hp hx hb (hl.unrestricted hp hx hs hu hv hn h (hr.weaken h₄)
    (Nat.factorial_pos _) hj hc)

theorem tie_fresh_capital (b c k m : Nat) (hb : 3≤b) :
    ∃ w, ∀ n d u v, Prior n → w≤d → d≤2*u → 5*d≤6*v → v<n →
      a u*a v<c*d^k*modulus d → TieFresh d b (tieCapital b m d) := by
  let B := b.factorial^(m+1)
  let r := B.log2+1
  obtain ⟨w,hw⟩ := tie_fresh_uniform b c k (r+1) hb
  refine ⟨w+B+1,?_⟩
  intro n d u v h hd hu hv hn hc
  apply hw n d u v _ h (by omega) hu hv hn hc (tie_capital_pos ..)
  apply Nat.le_trans (tie_chain_power (by omega : 0<d)
    (Nat.le_of_lt (Nat.lt_log2_self (n:=B))))
  rw [@Nat.pow_succ' d r]
  exact Nat.mul_le_mul_right _ (by omega)

end A211384Rounding
#print axioms A211384Rounding.tie_fresh_uniform
#print axioms A211384Rounding.tie_fresh_capital
