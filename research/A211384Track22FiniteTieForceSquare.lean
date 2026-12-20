import A211384Track22FiniteTieForceOdd

/-!
# A single weighted estimate for all allowed half deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_square_cost (h : Prior n) (hp : TieLeast p (p*x))
    (hx : 0<x) (hs : SmallFour (p*x)) (hu : p*x≤2*u) (hv : 5*(p*x)≤6*v)
    (hn : v<n) (hr : r∈x.primeFactors) (he : tieAllowed p x r) :
    a x*Q p (x/tieHalf x r)^2≤a u*a v := by
  let i := x/tieHalf x r
  let y := tieHalf x r
  have ht := tie_half_bounds hr
  have hr' := Nat.mem_primeFactors.mp hr
  have hr'' := prime_iff.mpr hr'.1
  have h₁ := hp.2 r ⟨hr'',Nat.dvd_mul_left_of_dvd hr'.2.1 _⟩
  have h₂ := he.1
  have h₃ : p<y := Nat.lt_of_lt_of_le (by omega : p<r) ht.1
  have h₄ : 1< i := tie_least_remainder hp.1 hr hs hx
  have h₅ : y*i=x := Nat.mul_div_cancel' ht.2.1
  have hp' := hp.1.large
  have h₆ := Nat.mul_le_mul_right x hp'
  by_cases hh : p*(tieStride p*i)≤v
  · exact Nat.mul_le_mul (term_mono (by omega)) (h.tie_double_cost hp.1 h₄ hh hn)
  have hh' : 5*y<6*tieStride p := by
    apply Nat.lt_of_mul_lt_mul_right (a:=i)
    apply Nat.lt_of_mul_lt_mul_left (a:=p)
    rw [Nat.mul_assoc 5,Nat.mul_assoc 6,Nat.mul_left_comm p 5,Nat.mul_left_comm p 6,h₅]
    omega
  have h₇ : p≠2 := by
    intro h₂'
    have := he.2.resolve_left (by omega)
    change 5≤y at this
    rw [h₂',show tieStride 2=3 by decide] at hh'
    omega
  rw [tieStride,if_neg h₇] at hh'
  have h₈ : 11≤p := by
    by_cases hd : p≤3
    · omega
    have := lane_small_prime hp.1 (by omega)
    have := lane_small_prime hr'' (by omega)
    have ht' : r≤y := ht.1
    omega
  have hi := h.tie_odd_same h₈ h₃ hh' h₄ (by rwa [h₅]) (by rwa [h₅]) hn
  rw [h₅,←Nat.mul_assoc (Q p i),←Nat.pow_two] at hi
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (positive (by omega)))) hi

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_square_cost
