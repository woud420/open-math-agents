import A211384Track22FiniteSpanGridCount

/-!
# Only logarithmically many distinct small odd divisors
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z B : Nat} {e : Finset Nat}

theorem span_grid_ft (hB : 2≤B) :
    ∃ j, 0<j ∧ 2^j≤B/2+1 ∧ B^2≤2^(2*j+4) := by
  let j := Nat.log 2 (B/2+1)
  have h₀ : 0<j := Nat.log_pos (by decide) (by omega)
  have h₁ : 2^j≤B/2+1 := Nat.pow_log_le_self _ (by omega)
  have h₂ : B/2+1<2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have h₃ : B≤2^(j+2) := by rw [Nat.pow_succ];omega
  refine ⟨j,h₀,h₁,?_⟩
  rw [show 2*j+4=(j+2)*2 by omega,Nat.pow_mul]
  exact Nat.pow_le_pow_left h₃ _

theorem span_grid_ft_count (h₀ : 0<k) (h₁ : 0<z)
    (h₂ : 2^k≤B/2+1) (h₃ : B≤z) :
    ∃ m, 3≤m ∧ z<(B/2+1)^(m+1) ∧ (2*k+4+1)*m≤21*(Nat.log 2 z+1) := by
  let l := Nat.log 2 z
  let m := max 3 (l/k)
  have h₅ : k≤l := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr
    (Nat.le_trans h₂ (by omega))
  refine ⟨m,by unfold m;omega,?_,?_⟩
  · apply Nat.lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1<2) z)
    apply Nat.le_trans _ (Nat.pow_le_pow_left h₂ _)
    rw [←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide)
      (Nat.le_trans (Nat.lt_mul_div_succ l h₀)
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right (le_max_right _ _) _)))
  have h₆ : k*m≤3*l := by
    unfold m
    rcases max_choice 3 (l/k) with he|he
    · rw [he,Nat.mul_comm k]
      exact Nat.mul_le_mul_left _ h₅
    rw [he,Nat.mul_comm k]
    exact Nat.le_trans (Nat.div_mul_le_self ..) (by omega)
  have h₇ := Nat.le_mul_of_pos_left m h₀
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc,Nat.one_mul]
  unfold l at *
  omega

theorem SpanFall.log (h : SpanFall q z) (hs : SmallFour z)
    (he : a (2*z)=modulus (2*z)) (hq : 24*B^4≤q)
    (hf : ∀ i∈e, SpanOddDiv z i ∧ i≤B^2) (hb : 2≤B) (hb' : B≤z) :
    e.card≤21*(Nat.log 2 z+1) := by
  obtain ⟨j,hj,hh,hc⟩ := span_grid_ft hb
  obtain ⟨k,hk,hg,h₀⟩ := span_grid_ft_count hj (by omega) hh hb'
  exact Nat.le_trans (h.cap hs he hq hf hc hk (by omega) (by omega) hg) h₀

end A211384Rounding
#print axioms A211384Rounding.span_grid_ft
#print axioms A211384Rounding.span_grid_ft_count
#print axioms A211384Rounding.SpanFall.log
