import A211384CompositeCross

/-!
# The first Pell solution at q=2p−1

Rounding across q to 2p gives an increment at most 3X.
This removes the large option, leaving a(q)=4Y+1, a(2p)=6X.
The latter option requires both a doubling factor of four and
a doubling factor of six at consecutive inputs.
-/

namespace A211384Composite
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC Filter

set_option maxHeartbeats 2100000
set_option exponentiation.threshold 2000

variable {p q : ℕ}

theorem twice_width (hp : p.Prime) (hp₃ : 3≤p) :
    a (2*p) ≤ a (2*p-1)+3*a p := by
  have h₀ : (2*p).properDivisors.lcm a ∣ 3*a p := by
    apply Finset.lcm_dvd
    intro d hd
    obtain ⟨⟨m,hm⟩,hlt⟩ := Nat.mem_properDivisors.mp hd
    have hdm : p ∣ d*m := hm ▸ dvd_mul_left ..
    rcases hp.dvd_mul.mp hdm with h|h
    · obtain ⟨r,rfl⟩ := h
      have hr : r*m=2 := by
        apply Nat.eq_of_mul_eq_mul_left hp.pos
        rw [←mul_assoc,←hm,Nat.mul_comm]
      rcases (Nat.dvd_prime Nat.prime_two).mp (show r∣2 from ⟨m,hr.symm⟩) with h|h
      · rw [h,mul_one]; exact dvd_mul_left ..
      rw [h,mul_comm p 2] at hlt
      exact (lt_irrefl _ hlt).elim
    obtain ⟨r,rfl⟩ := h
    have hr : d*r=2 := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [mul_left_comm,←hm,Nat.mul_comm]
    have h₂ := term_dvd (show d∣2 from ⟨r,hr.symm⟩)
    rw [show a 2=3 by decide] at h₂
    exact h₂.trans (dvd_mul_right ..)
  rw [recurrence (2*p) (by omega),add_mul,one_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self ..)
    (Nat.le_of_dvd (Nat.mul_pos (by decide) (pos _ hp.pos)) h₀)

theorem not_large_twice (hp : p.Prime) (hp₀ : 13≤p) (hq : q.Prime)
    (he : q=2*p-1) (hA : a (p*q)=a p*(4*a (p-1)+1)^2) :
    a q ≠ a p*(4*a (p-1)+1) := by
  intro hZ
  have hx := OMA.A211384.prime_increment p (by omega) hp
  have hy := (show 12≤p-1 by omega).trans (increasing.id_le (p-1))
  obtain ⟨_,r,_,_,_,_,h₀,_,hr⟩ := crossing_pell (m:=2) hx (by omega) rfl
    (by omega) (by decide) (by omega) rfl hq hZ hA
  have h₁ := twice_width hp (by omega)
  rw [←he,hZ,h₀,mul_add,mul_comm 3] at h₁
  have h₂ : r≤3 := Nat.le_of_mul_le_mul_left (by omega : a p*r ≤ a p*3) (pos _ hp.pos)
  have h₃ := Nat.pow_le_pow_left (show r+1≤4 by omega) 2
  rcases hr with hr|hr <;> omega

theorem twice_options :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ q : ℕ, q.Prime → q=2*p-1 →
      a (p*q) = a (p*q-1)+1 →
      mass (a (p*q)*a (p*q-1)) (a p*a (p-1)) 3 ^ 1000 ≤ a (p*q) →
      SquareQuotients (a (p*q)) (a (p*q-1)) (a p) (a (p-1)) →
        a q=4*a (p-1)+1 ∧ a (2*(p-1))=4*a (p-1) ∧ a (2*p)=6*a p := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp mixed_sqrt
  filter_upwards [eventually_ge_atTop (2^1601),mixed_options,eventual_unit,eventually_ge_atTop N,
    eventually_ge_atTop 13] with p h₂ hw hw' hn hp₀ hp q hq he hu hm hs
  have h₀ : q-1=2*(p-1) := by omega
  have hd : p-1∣q-1 := by rw [h₀];exact dvd_mul_left ..
  have h₁ := (hw hp 2 q (by decide) (by omega) (by omega) hq (by omega) hd hu hm).2 hs
  have h₃ : p-1∣p*q-1 := by
    rw [show p*q-1=(p-1)*q+(q-1) by
      rw [Nat.sub_mul,one_mul]
      have := Nat.le_mul_of_pos_left q hp.pos
      omega]
    exact dvd_add (dvd_mul_right ..) hd
  have h₄ : (a p)^3≤a (p*q) := by
    have h := hN q (by omega) 2 p (by decide) (by omega) hp (by omega)
      (by omega) hq (by omega) hd hu
    have hx := OMA.A211384.prime_increment p (by omega) hp
    have hl : 1≤(a p).sqrt := by
      rw [Nat.le_sqrt]
      norm_num
      omega
    rw [pow_succ']
    exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)) h
  have hA := ((hw' hp _ (dvd_mul_right ..) h₃ hu h₄ hm).2 hs).1
  have h₅ := (h₁.resolve_right (not_large_twice hp (by omega) hq he hA)).2
  have h₆ := OMA.A211384.prime_increment q (by omega) hq
  rw [h₀,h₅] at h₆
  refine ⟨h₅,by omega,?_⟩
  have h₇ : 3∣a (p-1) := by
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
    exact (show 3∣a 2 by decide).trans (term_dvd (show 2∣p-1 by omega))
  have h₈ := OMA.A211384.prime_increment p (by omega) hp
  obtain ⟨b,hb⟩ := term_dvd (dvd_mul_left p 2)
  have h₉ := (show 3∣a 2 by decide).trans (term_dvd (dvd_mul_right 2 p))
  rw [hb] at h₉
  have hb₃ := (Nat.prime_three.dvd_mul.mp h₉).resolve_left (by omega)
  have h₁₀ := twice_width hp (by omega)
  have h₁₁ := increasing (show q<2*p by omega)
  rw [←he,h₅,hb] at h₁₀
  rw [h₅,hb] at h₁₁
  have h₁₂ := increasing.id_le p
  have hb₁ : 3<b := by
    by_contra! h
    have h₁₃ := Nat.mul_le_mul_left (a p) h
    have h₁₄ : 4*a (p-1)+1 < a p*3 := h₁₁.trans_le h₁₃
    have h₁₅ : 13 ≤ a p := hp₀.trans h₁₂
    clear * - h₈ h₁₄ h₁₅
    omega
  have hb₂ : b≤7 := Nat.le_of_mul_le_mul_left (by omega : a p*b≤a p*7) (pos _ hp.pos)
  rw [hb,show b=6 by omega,mul_comm]

end A211384Composite

#print axioms A211384Composite.twice_options
