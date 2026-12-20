import A211384Track22FiniteTieFreeEarlier

/-!
# Three distinct primes survive removing any factor as large as an earlier value
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_early_uniform (b c k m : Nat) (hb : 3≤b) :
    ∃ w, ∀ n d u v j y, Prior n → w≤d → d≤2*u → 5*d≤6*v → v<n →
      a u*a v<c*d^k*modulus d → 0<y → y^8≤d → 0<j → j≤d^m*a y → TieFresh d b j := by
  let r := (Nat.factorial b).log2+1
  obtain ⟨w,hw⟩ := ratio_four_uniform c k
  obtain ⟨t,ht⟩ := tie_earlier_gap (c*Nat.factorial b) (k+(m+r))
  refine ⟨w+t+2,?_⟩
  intro n d u v j y h hd hu hv hn hc hy he hj hj'
  have hs := hw n d u v h (by omega) hu hv hn hc
  have hr := ht n d y h (by omega) hy he
  obtain ⟨p,x,rfl,hp⟩ := tie_least_exists (by omega : 1<d)
  have hp' := hp.1.large
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<p*x)
  have h₁ := tie_chain_power hx (Nat.le_of_lt (Nat.lt_log2_self (n:=Nat.factorial b)))
  have h₂ := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left x (by omega : 0<p)) r
  have h₃ := Nat.le_trans h₁ (Nat.mul_le_mul_left _ h₂)
  have h₄ := Nat.mul_le_mul_left (c*(p*x)^k) (Nat.mul_le_mul hj' h₃)
  rw [show c*(p*x)^k*((p*x)^m*a y*(Nat.factorial b*(p*x)^r))=
      c*Nat.factorial b*(p*x)^(k+(m+r))*a y
    by rw [Nat.pow_add (p*x) k, Nat.pow_add (p*x) m];ac_rfl] at h₄
  obtain ⟨l,hl⟩ := tie_free_exists hp.1 hx (Nat.factorial b) j
  exact hl.trace hp hx hb (hl.unrestricted hp hx hs hu hv hn h (hr.weaken h₄)
    (Nat.factorial_pos _) hj hc)

theorem tie_early_quotient (c k m : Nat) :
    ∃ w, ∀ n p x u v j y, Prior n → TieLeast p (p*x) → w≤p*x → p*x≤2*u →
      5*(p*x)≤6*v → v<n → a u*a v<c*(p*x)^k*modulus (p*x) →
      0<y → y^8≤p*x → 0<j → j≤(p*x)^m*a y → ThreeDistinct (residual (K p x) j) := by
  obtain ⟨w,hw⟩ := tie_early_uniform 3 c k m (by decide)
  refine ⟨w+1,?_⟩
  intro n p x u v j y h hp hd hu hv hn hc hy he hj hj'
  exact (hw n _ u v j y h (by omega) hu hv hn hc hy he hj hj').triple hp
    (Nat.pos_of_mul_pos_left (by omega : 0<p*x))

end A211384Rounding
#print axioms A211384Rounding.tie_early_uniform
#print axioms A211384Rounding.tie_early_quotient
