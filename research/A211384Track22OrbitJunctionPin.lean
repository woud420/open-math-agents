import A211384Track22OrbitJunctionPrime

/-!
# Two consecutive prime steps force a second exact relation between earlier terms
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_junction_pin (hj : 1<j) (hq : IsPrime q) (hr : 3≤q)
    (he : q=2*j+1) (hl : d=3*j+2) (hs : a (2*d)=a (2*d-1)+1)
    (hu : Q 2 (3*j)≤Q 2 d) (hv : Q 3 q≤Q 3 (q-1))
    (hm : Q 3 (q-1)≤a (q-1)) (ha : a d=a (3*j)+3) (hd : IsPrime d)
    (ht : Q 2 j≤Q 2 (3*j)) :
    a d+a j=3*a q ∧ ¬IsPrime j ∧ ¬7∣j ∧ ¬9∣j ∧ ¬7∣d-1 ∧ ¬8∣d-1 := by
  obtain ⟨h₀,_,h₁,h₂,_,_,h₄⟩ := orbit_junction_prime hj hq hr he hl hs hu hv hm ha hd ht
  have h₆ : a (3*j)%3=1 := (orbit_junction_mod_half hd (by omega) hl ha).1
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have hh := congrArg (fun u => u*a j) h₁
    change (Q 3 j+1)*a j=3*Q 2 j*a j at hh
    rw [Nat.succ_mul,quot,Nat.mul_assoc,quot] at hh
    rw [ha,prime_step hq hr,show q-1=2*j by omega]
    omega
  · intro hx
    have := (orbit_junction_odd hl hs).2.2.2.1
    have hz := divides (by omega : 2∣j-1)
    rw [show a 2=3 by decide] at hz
    rw [prime_step hx (by omega)] at h₀
    omega
  · intro hx
    have := Nat.dvd_trans (show 3∣a 21 by decide +kernel) (divides (by omega : 21∣3*j))
    omega
  · intro hx
    have := Nat.dvd_trans (show 3∣a 27 by decide +kernel) (divides (by omega : 27∣3*j))
    omega
  · intro hx
    have := (orbit_junction_odd hl hs).2.2.1
    have := Nat.dvd_trans (show 4∣a 28 by decide +kernel) (divides (by omega : 28∣2*(d-1)))
    omega
  intro hx
  have := Nat.dvd_trans (show 4∣a 16 by decide +kernel) (divides (by omega : 16∣2*(d-1)))
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_junction_pin
