import A211384ProngPreceding

/-!
# A lower bound on the earlier doubling quotient

In the adjacent small-rise case, a(d)<K whenever at least three
multiples of d lie in the closed half interval.  The same conclusion
holds at any proper divisor of j from an interior multiple.
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 1800000

theorem crowd {p j d x y z : ℕ} (hp : p.Prime) (hj₀ : 5≤j)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (hw : a (p*(p-1))+a p=a (p^2))
    (hne : mult 2 (p*j)≠mult 2 (p*j+j))
    (hs : scale p*(a (p*j+j)-a (p*j))≤2*a j^2)
    (hs' : a (p*j+j)-a (p*j)≤a (p-1))
    (hx : d∣x) (hy : d∣y) (hz : d∣z)
    (h₁ : p*j≤x) (h₂ : x<y) (h₃ : y<z) (h₄ : z≤p*j+j) :
    a d<mult 2 j := by
  obtain ⟨h₅,h₆,_⟩ := bracket hp (by omega) hu hj hw hne hs hs'
  have h₇ : a (p-1)=mult 2 j*a j := by rw [hj];exact mult_eq ..
  rw [OMA.A211384.prime_increment p (by omega) hp,h₇] at h₅
  rw [h₇] at h₆
  obtain ⟨t,ht,ht',h⟩ := interior hp hj₀ hu hj hw hne hs hs' (h₁.trans_lt h₂) (h₃.trans_le h₄)
  rcases h with h|h
  · have h₈ := increasing.monotone h₁
    have h₉ := Nat.le_of_dvd (Nat.sub_pos_of_lt (increasing h₂))
      (Nat.dvd_sub (term_dvd hy) (term_dvd hx))
    omega
  have h₈ := increasing.monotone h₄
  have h₉ := Nat.le_of_dvd (Nat.sub_pos_of_lt (increasing h₃))
    (Nat.dvd_sub (term_dvd hz) (term_dvd hy))
  omega

theorem lower {p j d : ℕ} (hp : p.Prime) (hj₀ : 5≤j)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (hw : a (p*(p-1))+a p=a (p^2))
    (hne : mult 2 (p*j)≠mult 2 (p*j+j))
    (hs : scale p*(a (p*j+j)-a (p*j))≤2*a j^2)
    (hs' : a (p*j+j)-a (p*j)≤a (p-1))
    (hd : 0<d) (hd' : d<j) (hm : d∣j ∨ 3*d≤j) :
    a d<mult 2 j := by
  rcases hm with h|h
  · have h' := dvd_mul_of_dvd_right h p
    exact crowd hp hj₀ hu hj hw hne hs hs' h' (dvd_add h' (dvd_refl d))
      (dvd_add h' h) le_rfl (by omega) (by omega) le_rfl
  let x := d*(p*j/d+1)
  have h₁ : p*j<x := Nat.lt_mul_div_succ _ hd
  have h₂ : x≤p*j+d := by
    unfold x
    rw [mul_add,mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) d
  have h₃ : d∣x := dvd_mul_right ..
  exact crowd hp hj₀ hu hj hw hne hs hs' h₃ (dvd_add h₃ (dvd_refl d))
    (dvd_add (dvd_add h₃ (dvd_refl d)) (dvd_refl d))
    h₁.le (by omega) (by omega) (by omega)

#print axioms crowd
#print axioms lower
end A211384Prong
