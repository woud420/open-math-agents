import A211384Track22FiniteEndThirdTiny
import A211384Track22Raise

/-!
# A common divisor across the two semiprime indices
-/
namespace A211384Rounding

variable {q r s t n : Nat}

theorem end_triple_face (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t) (hi : r<s)
    (ha : a (r*s)∣Nat.lcm (a r) (a s)) (hz : a (r*(s*t))=modulus (r*(s*t))) :
    Face r s t := by
  have hc : ¬ThreeDistinct (r*(s*1)) := by
    rw [Nat.mul_one]
    rintro ⟨i,j,k,hi',hj',hk',hij,hik,hjk,h₁,h₂,h₃⟩
    have := prime_two_factors hi' hr hs h₁
    have := prime_two_factors hj' hr hs h₂
    have := prime_two_factors hk' hr hs h₃
    omega
  rw [show r*(s*t)=t*(r*(s*1)) by rw [Nat.mul_one];ac_rfl] at hz
  rw [end_third_modulus ht hr hs hi (by decide) hc,Nat.mul_one,Nat.mul_one,
    show t*(r*s)=r*(s*t) by ac_rfl] at hz
  have hd : a (r*s)∣L r s t := Nat.dvd_trans ha (Nat.lcm_dvd
    (Nat.dvd_trans (divides (Nat.dvd_mul_right ..)) (Nat.dvd_lcm_left ..))
    (Nat.dvd_trans (divides (Nat.dvd_mul_right ..)) (Nat.dvd_lcm_right ..)))
  rwa [Nat.lcm_eq_left hd] at hz

theorem end_triple_common (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t) (hi : r<s)
    (h : Prior n) (hn : r*(s*t)<n) (ha : a (r*s)∣Nat.lcm (a r) (a s))
    (hz : a (r*(s*t))=modulus (r*(s*t))) (hg : G r s (r*t)=1) :
    Nat.gcd (a (r*(r*t))) (a (s*t))=a t := by
  obtain ⟨he,_,_,hf⟩ := (end_triple_face hr hs ht hi ha hz).tie h hr hs (by omega) ht.large hn
  rw [G,hf] at hg
  have hc : Nat.Coprime (Q r (r*t)*Q r t) (Q s t) := Nat.Coprime.mul_left hg he
  rw [←quot r (r*t),←quot r t,←quot s t,←Nat.mul_assoc,Nat.gcd_mul_right,hc,Nat.one_mul]

theorem Widest.end_six_common (hw : Widest 2 q (2*(3*t))) (h : Peak 2 q (2*(3*t)))
    (ht : IsPrime t) (hl : 3<q) (hj : JumpThree 2 q (2*(3*t))) :
    Nat.gcd (a (2*(2*t))) (a (3*t))=a t ∧ 2∣a t ∧ ¬8∣a t := by
  have ht' := ht.large
  have hd := lt_index (by omega : 1<2*q) (by omega : 0<2*(3*t))
  obtain ⟨hg,_,_,ha,_⟩ := hw.end_six h ht hl hj
  have he := end_triple_common twoPrime threePrime ht (by decide) h.before hd
    (by decide +kernel) (reset_large (by omega) hj.1) hg
  refine ⟨he,?_,fun hv => ha (Nat.dvd_trans hv (divides
    (Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..))))⟩
  rw [←he,←Nat.mul_assoc 2 2]
  exact Nat.dvd_gcd
    (Nat.dvd_trans (by decide : 2∣a (2*2)) (divides (Nat.dvd_mul_right ..)))
    (Nat.dvd_trans (by decide : 2∣a 3) (divides (Nat.dvd_mul_right ..)))

theorem end_even_prime (ht : IsPrime t) (hl : 3<t) (ha : 2∣a t) : t%12=11 := by
  have hf := prime_step ht (by omega)
  have h₀ := odd_prime_not_even ht (by omega)
  have h₁ : ¬3∣t := fun hd => by have := ht.factors _ hd; omega
  have h₂ : ¬3∣t-1 := fun hd => by
    have := Nat.dvd_trans (by decide : 2∣a 3) (divides hd)
    omega
  have h₃ : ¬4∣t-1 := fun hd => by
    have := Nat.dvd_trans (by decide : 2∣a 4) (divides hd)
    omega
  have h₄ : t%4=3 := by omega
  have h₅ : t%3=2 := by omega
  have h₆ : t%12%4=3 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 4∣12)]
  have h₇ : t%12%3=2 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 3∣12)]
  have hh := Nat.mod_lt t (by decide : 0<12)
  generalize t%12=k at h₆ h₇ hh ⊢
  have hk : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 := by omega
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem Widest.end_six_residue (hw : Widest 2 q (2*(3*t))) (h : Peak 2 q (2*(3*t)))
    (ht : IsPrime t) (hl : 3<q) (hj : JumpThree 2 q (2*(3*t))) :
    t%12=11 := by
  have ht' := ht.large
  apply end_even_prime ht _ (hw.end_six_common h ht hl hj).2.1
  have hf := hj.1
  rcases (by omega : t=2 ∨ t=3 ∨ 3<t) with rfl|rfl|ht''
  · exact False.elim ((by decide +kernel : ¬2*a (2*(3*2)-1)<a (2*(3*2))) hf)
  · exact False.elim ((by decide +kernel : ¬2*a (2*(3*3)-1)<a (2*(3*3))) hf)
  exact ht''

end A211384Rounding
#print axioms A211384Rounding.end_triple_face
#print axioms A211384Rounding.end_triple_common
#print axioms A211384Rounding.Widest.end_six_common
#print axioms A211384Rounding.end_even_prime
#print axioms A211384Rounding.Widest.end_six_residue
