import A211384Track22FiniteLaneFour

/-!
# The earlier four-prime obstruction with no fixed bound on the large prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def LaneWitness (t x : Nat) :=
  ∃ d, 5*(t*x)<d ∧ d≤6*(t*x) ∧ SmallFour d ∧
    a (3*(t*x))*a (5*(t*x))<Q 2 (15*x)*d*modulus d

theorem lane_fifteen_uniform (x : Nat) :
    ∃ w, ∀ n t, Prior n → 5<t → 0<x → OddSupport 3 5 t x → 15*(t*x)<n →
      a (2*(15*(t*x)))=modulus (2*(15*(t*x))) →
      a (15*(t*x)-1)<2*Q 2 (15*(t*x)) → w≤t → LaneWitness t x := by
  obtain ⟨w,hw⟩ := doubling_bound (12*Q 2 (15*x))
  refine ⟨w+(648*(Q 2 (15*x)+1))^3,?_⟩
  intro n t h ht hx hc hn hm hu hl
  have hv := Nat.le_mul_of_pos_right t hx
  apply h.lane_fifteen_four ht hx hc hn hm hu (by omega)
  apply Nat.le_of_not_lt
  intro hh
  have := hw _ _ h (by omega) (Nat.le_of_lt hh)
  omega

theorem lane_fifteen_earlier (x : Nat) :
    ∃ w, ∀ q t, Peak 2 q (15*(t*x)) → 5<t → 0<x → OddSupport 3 5 t x →
      (test 2 q (15*(t*x))).oneSided (a (15*(t*x)-1)+2) →
      ¬JumpAlternative 2 q (15*(t*x)) → w≤t → ¬LaneWitness t x →
      FailedComposite 2 q (15*(t*x)) ∧ Earlier (2*q*(15*(t*x))) := by
  obtain ⟨w,hw⟩ := lane_fifteen_uniform x
  refine ⟨w,?_⟩
  intro q t h ht hx hc hs he hl hv
  have h₁ := Nat.le_mul_of_pos_right t hx
  have hz : 26≤15*(t*x) := by omega
  apply h.test_descent hz (Nat.not_prime_mul (by decide) (by omega))
  intro hf
  have hq := h.pair.right.large
  have hn := lt_index (by omega : 1<2*q) (by omega : 0<15*(t*x))
  have hm := (h.step_resets (by omega) (by omega) hs hf).2.1
  apply hv
  apply hw _ _ h.before ht hx hc hn hm _ hl
  have hg : G 2 q (15*(t*x))≤Q 2 (15*(t*x)) := Nat.le_of_dvd
    (q_pos (by decide) (by omega)) (Nat.gcd_dvd_left ..)
  exact Nat.lt_of_not_ge fun hh=>he (h.binary_alternative hz hs hf (by omega))

end A211384Rounding
#print axioms A211384Rounding.lane_fifteen_uniform
#print axioms A211384Rounding.lane_fifteen_earlier
