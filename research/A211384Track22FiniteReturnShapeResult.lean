import A211384Track22FiniteReturnShapeLast

/-!
# Two prime deletions are forced into a short interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def ReturnNearPair (p z : Nat) := ∃ r∈z.primeFactors, ∃ t∈z.primeFactors,
  p<r ∧ r<t ∧ (t<2*p ∨
    (r+3=2*p ∧ t=2*p+1) ∨ (r+1=2*p ∧ t<3*p ∧ 2*p+3≤t))

theorem Peak.return_near_pair (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hp : ReturnRough p z 1)
    (hi : 5≤p) (hd : s∣Q p z) (ht : s.primeFactors.card≤2)
    (hb : Q p z≤6*s) : ReturnNearPair p z := by
  have hn := Nat.le_mul_of_pos_left z
    (Nat.mul_pos (by omega : 0<p) (Nat.zero_lt_of_lt h.pair.right.large))
  have hb' := h.modulus_square_high hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at hb'
  obtain ⟨r,hr,t,ht',hr',hlt,_,hl,h₁⟩ := h.return_pair_range hz hc hs hf hh hp (by omega) hd ht hb
  refine ⟨r,hr,t,ht',hr',hlt,?_⟩
  have hu := prime_iff.mpr (Nat.mem_primeFactors.mp hr).1
  have hv := prime_iff.mpr (Nat.mem_primeFactors.mp ht').1
  have ho := odd_prime_not_even hu (by omega)
  have ho' := odd_prime_not_even hv (by omega)
  have ho'' := odd_prime_not_even h.pair.left (by omega)
  have h₀ : ¬3∣r := by intro h;have := hu.factors 3 h;omega
  have h₄ : ¬3∣t := by intro h;have := hv.factors 3 h;omega
  have h₅ : ¬3∣p := by intro ht;have := h.pair.left.factors 3 ht;omega
  have h₂ : 4*(p*p)≤z := by
    have := hp.fourth (h.high_slot (by omega) hs hf hh).2.1 (by omega)
    rw [show p^4=p*p*(p*p) by ring] at this
    exact le_trans (Nat.mul_le_mul_right _ (by have := Nat.le_mul_of_pos_left p (by omega : 0<p);omega)) this
  by_contra! he
  have h₃ : Q p (z/r)*Q p (z/t)*a (z/(p-1)+1)*a (z/t)≤a (z-1)^2 := by
    by_cases h₇ : r+1=2*p
    · have h₈ : p%3=1 := by omega
      have h₉ : ¬3∣t := h₄
      have h₁₀ : t≠2*p+1 := by intro hh;rw [hh] at h₉;omega
      exact h.before.return_last_rise h.pair.left hi hr h₇ (by omega) h₂ hn
    exact h.before.return_rise_general h.pair.left hi hr hr' (by omega) h₂ hn (by omega)
  have hw := h.return_six_cut hz hc hs hf ht'
  apply Nat.not_lt_of_ge _ hb'
  exact le_trans (h.return_interp (by omega) (by omega)) (le_trans
    (Nat.mul_le_mul_right _ (le_trans h.loss.le (le_trans hb (Nat.mul_le_mul_left _ h₁))))
    (le_trans (le_of_eq (by ac_rfl : 6*(Q p (z/r)*Q p (z/t))*a (z/(p-1)+1)=
      Q p (z/r)*Q p (z/t)*a (z/(p-1)+1)*6)) (le_trans (Nat.mul_le_mul_left _ hw) h₃)))

theorem Peak.return_near_descent (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hh : a (z-1)<2*(slots p q z+1))
    (hp : ReturnRough p z 1) (hi : 5≤p) (hd : s∣Q p z) (ht : s.primeFactors.card≤2)
    (hb : Q p z≤6*s) (he : ¬ReturnNearPair p z) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  exact he (h.return_near_pair hz hc hs hf hh hp hi hd ht hb)

end A211384Rounding
#print axioms A211384Rounding.Peak.return_near_pair
#print axioms A211384Rounding.Peak.return_near_descent
