import A211384Track22InterpPackMiddle

/-!
# Restrictions on odd prime divisors at a first small quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def PackLimit (x : Nat) := ∀ d y, 1<d → ¬2∣d → x=d*y → y≤95

theorem PackLimit.odd (h : PackLimit x) (hl : 2388≤x) (ho : ¬2∣x) :
    modulus x≤a 95*a 95 := by
  by_cases hp : IsPrime x
  · have ht : modulus x∣1 := by
      apply (part_spec ..).mpr
      intro d _ hd hh
      have he := (hp.factors d hh).resolve_right (by omega)
      rw [he,show a 1=1 by decide]
      exact Nat.dvd_refl _
    have := Nat.eq_one_of_dvd_one ht
    have ha := positive (by decide : 0<95)
    have := Nat.mul_pos ha ha
    omega
  obtain ⟨r,y,hr,he,hy,_⟩ := big_factor (by omega : 1<x) hp
  have h₁ := h r y hr.large (by intro hh; exact ho (Nat.dvd_trans hh ⟨y,he⟩)) he
  have h₂ := h y r hy (by intro hh;exact ho (Nat.dvd_trans hh ⟨r,by rwa [Nat.mul_comm]⟩))
    (by rwa [Nat.mul_comm])
  have h₃ : IsPrime y := by
    apply Classical.byContradiction
    intro hc
    obtain ⟨s,z,hs,hz,hz',hm⟩ := big_factor hy hc
    have h₄ : x=s*(r*z) := by rw [he,hz,Nat.mul_left_comm]
    have h₅ := h s (r*z) hs.large (by intro hh;exact ho (Nat.dvd_trans hh ⟨r*z,h₄⟩)) h₄
    have h₆ : s≤9 := by
      apply Nat.le_of_not_lt
      intro hu
      have hh := Nat.le_of_mul_le_mul_right (by rwa [←hz] : s*z≤z*z) (by omega : 0<z)
      have := Nat.mul_le_mul (by omega : 10≤s) (by omega : 10≤z)
      omega
    have := Nat.mul_le_mul h₆ h₅
    omega
  rw [he]
  exact Nat.le_trans (semi_mod hr h₃) (Nat.mul_le_mul (term_mono h₂) (term_mono h₁))

theorem PackLimit.small (h : PackLimit (2*v)) (hr : IsPrime r) (ho : r≠2)
    (he : v=r*x) : x<48 := by
  have hi := odd_prime_not_even hr (by have := hr.large;omega)
  have := h r (2*x) hr.large hi (by rw [he,Nat.mul_left_comm])
  omega

theorem PackLimit.two (h : PackLimit (2*v)) (hl : 1194≤v)
    (hr : IsPrime r) (ho : r≠2) (he : v=r*x)
    (hp : IsPrime p) (hi : p≠2) (hh : v=p*y) (hd : r≠p) :
    v=r*p := by
  have hx := h.small hr ho he
  have hy := h.small hp hi hh
  have hc := hr.coprime_of_not_dvd
    (fun hf=>hd ((hp.factors r hf).resolve_left (by have := hr.large;omega)))
  obtain ⟨d,ht⟩ := hc.dvd_of_dvd_mul_left (show r∣p*y from ⟨x,hh.symm.trans he⟩)
  have hf : v=r*(p*d) := by rw [hh,ht,Nat.mul_left_comm]
  have hg := Nat.mul_left_cancel (by have := hr.large;omega : 0<r) (he.symm.trans hf)
  have hu := Nat.mul_le_mul (by omega : x≤47) (by omega : y≤47)
  have hv : x*y=v*d := by rw [ht,he];ac_rfl
  have hd' : d=1 := by
    have := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
    have := Nat.pos_of_mul_pos_left (by omega : 0<p*d)
    have := Nat.mul_le_mul_right d hl
    omega
  rwa [hd',Nat.mul_one] at hf

end A211384Rounding
#print axioms A211384Rounding.PackLimit.odd
#print axioms A211384Rounding.PackLimit.small
#print axioms A211384Rounding.PackLimit.two
