import A211384Track21InteriorSum

/-!
# No aligned step with the cube of the odd upper cofactor in the width

More generally, write q−p=(l+1)sd with all primes in s dividing l+1.
The row at l+1 is constant on [lsd,(l+1)sd]. Every x≤ sd has a
multiple there. Hence the quotient at x is at most V+1.
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple A211384Reflect19 A211384Direct20
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {n p q r d u x y t i j l V s : ℕ}


theorem scale_odd (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p=(l+1)*(s*d)) (ho : ¬2∣l+1)
    (hf : ∀ r, r.Prime → r∣s → r∣l+1) : s≤4*l := by
  by_contra! hh
  have hs : ¬2∣s := fun ha => ho (hf 2 Nat.prime_two ha)
  obtain ⟨hd,hb,g,hw⟩ := round_pair h he ht ho hs hf
  have hl := g.height
  have h₀ := Nat.mul_le_mul_right d hh
  have h₁ := Nat.mul_le_mul_left (l+1) h₀
  rw [←ht] at h₁
  have h₂ : q-p< n := by have := h.limits.2.2;omega
  apply cross_excluded he g (h₁.trans_lt h₂) (fun x hx hx' => hw x hx (hx'.trans h₀))
  obtain ⟨m,hm⟩ := (show 2∣l by omega)
  have h₃ := mult_lower (show 0<2*d by omega) m
  have h₄ := Nat.mul_le_mul h₃ hb
  have h₅ : V=mult m (2*d)*mult 2 d := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ (show 0< d by omega))
    rw [←g.low,←mult_eq,mul_assoc,←mult_eq,←mult_eq,hm,mul_comm 2 m,mul_assoc]
  omega

theorem cube_excluded (h : Aligned n p q l V) (he : ¬Decrease n)
    (ho : ¬2∣l+1) : ¬(l+1)^3∣q-p := by
  rintro ⟨d,hd⟩
  rw [pow_succ',mul_assoc] at hd
  have h₀ := scale_odd h he hd ho (fun _ hr hh => hr.dvd_of_dvd_pow hh)
  have hl := h.limits.2.1
  nlinarith only [hl,h₀]

end A211384Track20
#print axioms A211384Track20.scale_odd
#print axioms A211384Track20.cube_excluded
