import A211384Track22FiniteOrbitLocalBinaryTrim

/-!
# Descent after taking the full factor at the exact half-index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_local_binary_descent (h : Peak p q (2*x)) (hz : 27≤2*x)
    (hc : ¬Nat.Prime (2*x))
    (hs : (test p q (2*x)).oneSided (a (2*x-1)+2))
    (hh : a (2*x-1)<2*(slots p q (2*x)+1))
    (hi : 3≤ i) (hp : 32*(2*i)^2≤p) (hq : 32*(2*i)^2≤q)
    (hw : 8*(2*i)≤2*x-1) (hl : i*(2*x-1)≤d) (hu : d≤2*i*(2*x-1))
    (hm : q*x=m*d) (ho : ¬2∣m)
    (ht : trimFuel q (2*x) x<a (2*x-1)^(i-3)*Nat.gcd (a (q*x)) (a (2*x))) :
    FailedComposite p q (2*x) ∧ Earlier (p*q*(2*x)) := by
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨ha,_,hb⟩ := h.step_resets (by omega) (by omega) hs hf
  have h₀ := h.modulus_square_high hz hs hf hh
  rw [←ha] at h₀
  exact not_lt_of_ge (h.orbit_local_binary_trim hi hp hq (by omega : 2*x-1<2*x)
    (by rw [show 2*x-(2*x-1)=1 by omega,Nat.mul_one];exact hw)
    hl hu hm ho h₀.le hb) ht

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_local_binary_descent
