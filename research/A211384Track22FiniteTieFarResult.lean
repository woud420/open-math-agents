import A211384Track22FiniteTieFarWide

/-!
# A four-prime earlier obstruction with a uniform threshold
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_fifteen_four (h : Prior n) (ht : 200000000≤t) (hx : 0<x)
    (hn : 5*(t*x)<n) (hl : 5*(t*x)<d) (hd : d≤6*(t*x))
    (hu : a (3*(t*x))*a (5*(t*x))<Q 2 (15*x)*d*modulus d) : SmallFour d := by
  by_contra hh
  have he := h.tie_fifteen_three (by omega) hx hn hl hd hu
  obtain ⟨p,q,r,y,hp,hq,hr,hi,hj,hy,hc,rfl⟩ := three_without_four (by omega) he hh
  by_cases hv : q≤400
  · exact Nat.not_lt_of_ge (h.tie_fifteen_small ht hx hn hp hq hr hi hj hy hc hl hd hv) hu
  exact Nat.not_lt_of_ge (h.tie_fifteen_large (by omega) hx hn hp hq hr hi hj hy hc hd
    (by omega)) hu

theorem Prior.tie_fifteen_uniform (h : Prior n) (ht : 200000000≤t) (hx : 0<x)
    (hc : OddSupport 3 5 t x) (hn : 15*(t*x)<n)
    (hm : a (2*(15*(t*x)))=modulus (2*(15*(t*x))))
    (hu : a (15*(t*x)-1)<2*Q 2 (15*(t*x))) : LaneWitness t x := by
  obtain ⟨d,hd,hj,_,he⟩ := h.tie_fifteen_interval (by omega) hx hc hn hm hu
  exact ⟨d,hd,hj,h.tie_fifteen_four ht hx (by omega) hd hj he,he⟩

theorem Peak.tie_fifteen_earlier (h : Peak 2 q (15*(t*x))) (ht : 200000000≤t)
    (hx : 0<x) (hc : OddSupport 3 5 t x)
    (hs : (test 2 q (15*(t*x))).oneSided (a (15*(t*x)-1)+2))
    (he : ¬JumpAlternative 2 q (15*(t*x))) (hv : ¬LaneWitness t x) :
    FailedComposite 2 q (15*(t*x)) ∧ Earlier (2*q*(15*(t*x))) := by
  have h₁ := Nat.le_mul_of_pos_right t hx
  have hz : 26≤15*(t*x) := by omega
  apply h.test_descent hz (Nat.not_prime_mul (by decide) (by omega))
  intro hf
  have hq := h.pair.right.large
  have hn := lt_index (by omega : 1<2*q) (by omega : 0<15*(t*x))
  have hm := (h.step_resets (by omega) (by omega) hs hf).2.1
  apply hv
  apply h.before.tie_fifteen_uniform ht hx hc hn hm
  have hg : G 2 q (15*(t*x))≤Q 2 (15*(t*x)) := Nat.le_of_dvd
    (q_pos (by decide) (by omega)) (Nat.gcd_dvd_left ..)
  exact Nat.lt_of_not_ge fun hh=>he (h.binary_alternative hz hs hf (by omega))

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_fifteen_four
#print axioms A211384Rounding.Prior.tie_fifteen_uniform
#print axioms A211384Rounding.Peak.tie_fifteen_earlier
