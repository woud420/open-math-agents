import A211384Track22RecoverTest

/-!
# Testing both residues at two prime successors by the preceding quotients
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem semi_cover (hp : IsPrime p) (hq : IsPrime q) (hu : a p ∣ u) (hv : a q ∣ u) :
    modulus (p*q) ∣ u := by
  have hl := hp.large
  have hr := hq.large
  by_contra hn
  obtain ⟨r,y,hr',he,hh⟩ := missing_modulus hn
  by_cases hc : r=p
  · subst r
    have := Nat.mul_left_cancel (by omega : 0<p) he
    exact hh (by rw [←this];exact hv)
  have ht := (hr'.coprime_of_not_dvd fun h => hc
    ((hp.factors r h).resolve_left (by have := hr'.large;omega))).dvd_of_dvd_mul_left
      (show r∣p*q from ⟨y,he⟩)
  have := (hq.factors r ht).resolve_left (by have := hr'.large;omega)
  subst r
  rw [Nat.mul_comm p q] at he
  have := Nat.mul_left_cancel (by omega : 0<q) he
  exact hh (by rw [←this];exact hu)

theorem prime_before_modulus (hp : IsPrime p) (hx : 2 ≤ x)
    (hi : (x+1).Prime) (hc : a p ≤ Q p x) :
    modulus (p*(x+1)) ∣ a (p*x)+a p ↔ a (x+1) ∣ Q p x-a p := by
  have ht := prime_step (prime_iff.mpr hi) (by omega)
  rw [Nat.add_sub_cancel] at ht
  have hu := in_modulus hp.large (by omega : 0 < x+1)
  have hh : Q p x*a (x+1)=a (p*x)+a p+(Q p x-a p) := by
    rw [ht,Nat.mul_add,quot,Nat.mul_one]
    omega
  have hv : a (x+1) ∣ a (p*x)+a p+(Q p x-a p) := by rw [←hh];exact Nat.dvd_mul_left ..
  constructor
  · intro h
    exact (Nat.dvd_add_right (hu.trans h)).mp hv
  intro h
  exact semi_cover hp (prime_iff.mpr hi)
    (Nat.dvd_add (divides (Nat.dvd_mul_right p x)) (dvd_refl _))
    ((Nat.dvd_add_left h).mp hv)

theorem prime_before_pair (hx : 73 ≤ x) (hi : x.Prime) (hr : 2*r=x-1) (hk : 3*k=x-1)
    (hp : (r+1).Prime) (hq : (k+1).Prime)
    (h₂ : 3 ≤ Q 2 r) (h₃ : 4 ≤ Q 3 k) :
    a (x+1) = a (x-1)+3 ∧ a (x+2) = a (x+1)+1 ↔
    a (r+1) ∣ Q 2 r-3 ∧ a (k+1) ∣ Q 3 k-4 := by
  have hh := prime_before_modulus twoPrime (by omega) hp (by rwa [clock_2])
  have ht := prime_before_modulus threePrime (by omega) hq (by rwa [clock_3])
  rw [show 2*(r+1)=x+1 by omega,hr,clock_2] at hh
  rw [show 3*(k+1)=x+2 by omega,hk,clock_3] at ht
  rw [residue_pair (by omega) hi (by omega),hh,ht]

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.semi_cover
#print axioms A211384Rounding.LastFall.prime_before_modulus
#print axioms A211384Rounding.LastFall.prime_before_pair
