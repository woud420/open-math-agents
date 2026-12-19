import A211384Track22InterpShiftTwentyNine

/-!
# No small multiplier at an odd semiprime above 105
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
theorem shift_odd_data : a 29=313 ∧ 7*(a 11*a 29)<a 106 ∧ 7*(a 29*a 29)<a 172 := by
  decide +kernel

theorem Prior.shift_odd_semi (h : Prior n) (hp : IsPrime p) (hq : IsPrime q)
    (hl : 106≤p*q) (ho : ¬2∣p*q) (hn : p*q<n) : 7<multiplier (p*q) := by
  have hp' := hp.large
  have hq' := hq.large
  have hh : ∀ r s, IsPrime r → IsPrime s → r≤s → p*q=r*s →
      7*modulus (p*q)<a (p*q) := by
    intro r s hr hs hle he
    have h₀ := hr.large
    have h₁ := hs.large
    have h₂ : 3≤r := by
      by_cases hh : r=2
      · rw [hh] at he;omega
      omega
    by_cases ht : r=3
    · subst r
      rw [he] at hn hl ⊢
      have hm := semi_mod threePrime hs
      rw [show a 3=4 by decide] at hm
      have hq' := Nat.mul_le_mul_right (a s) (h.shift_twentyNine (by omega : 24≤s) hn)
      rw [quot] at hq'
      have := positive (by omega : 0<s)
      omega
    by_cases ht : 30≤s
    · have hspos := positive (by omega : 0<s)
      have h₃ := odd_prime_not_even hr h₂
      have h₄ := Nat.mul_le_mul_right s (by omega : 4≤r)
      have ha := Nat.mul_le_mul_right (a s) (h.shift_twelve (by omega : 29≤s) (by omega))
      have hb := Nat.mul_le_mul_right (a (2*s)) (h.shift_twelve (by omega : 29≤2*s) (by omega))
      rw [quot] at ha hb
      have h₅ := term_mono (by omega : 2*(2*s)≤p*q)
      by_cases hu : r≤7
      · have hm := semi_mod hr hs
        have ha' := term_mono hu
        rw [show a 7=13 by decide] at ha'
        have := Nat.mul_le_mul_right (a s) ha'
        rw [←he] at hm
        omega
      by_cases hu : r≤13
      · have hx := Nat.mul_le_mul_right s (by omega : 8≤r)
        have hc := Nat.mul_le_mul_right (a (2*(2*s)))
          (h.shift_twelve (by omega : 29≤2*(2*s)) (by omega))
        rw [quot] at hc
        have hd := term_mono (by omega : 2*(2*(2*s))≤p*q)
        have hm := semi_mod hr hs
        have he' := term_mono hu
        rw [show a 13=25 by decide] at he'
        have he'' := Nat.mul_le_mul_right (a s) he'
        rw [←he] at hm
        omega
      by_cases hu : r≤29
      · have h₀ : 16≤r := by
          have hh : r≠15 := by
            intro hu
            have := hr.factors 3 (by rw [hu];decide)
            omega
          omega
        have hx := Nat.mul_le_mul_right s h₀
        have hc := Nat.mul_le_mul_right (a (2*(2*s)))
          (h.shift_twelve (by omega : 29≤2*(2*s)) (by omega))
        have hd := Nat.mul_le_mul_right (a (2*(2*(2*s))))
          (h.shift_twelve (by omega : 29≤2*(2*(2*s))) (by omega))
        rw [quot] at hc hd
        have hg := term_mono (by omega : 2*(2*(2*(2*s)))≤p*q)
        have hm := semi_mod hr hs
        have he' := term_mono hu
        obtain ⟨hm',_,_⟩ := shift_odd_data
        rw [hm'] at he'
        have he'' := Nat.mul_le_mul_right (a s) he'
        rw [←he] at hm
        omega
      rw [he]
      exact Nat.lt_of_not_ge (fun hx=>h.no_semi hr hs h₂ hle (by omega)
        (fun y hy hn=>h.shift_twelve hy hn : Lower n 2 29 12) (by omega) (by decide) (by omega))
    have hm := semi_mod hr hs
    rw [←he] at hm
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hm)
    obtain ⟨_,ha,hb⟩ := shift_odd_data
    by_cases hv : r≤11
    · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul (term_mono hv)
        (term_mono (by omega : s≤29)))) (Nat.lt_of_lt_of_le ha (term_mono hl))
    have h₃ := odd_prime_not_even hr h₂
    by_cases hy : r≤13
    · have hg := Nat.mul_le_mul (by omega : 13≤r) (by omega : 13≤s)
      rw [←he] at hg
      obtain ⟨_,_,_,_,_,hx,_⟩ := shift_three_data
      by_cases hf : s≤23
      · have := term_mono (by omega : 142≤p*q)
        have ha' := Nat.mul_le_mul (term_mono (by omega : r≤14)) (term_mono hf)
        omega
      have hg' := Nat.mul_le_mul (by omega : 13≤r) (by omega : 24≤s)
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (term_mono (by omega : r≤29)) (term_mono (by omega : s≤29))))
        (Nat.lt_of_lt_of_le hb (term_mono (by omega)))
    have hg := Nat.mul_le_mul (by omega : 14≤r) (by omega : 14≤s)
    rw [←he] at hg
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (term_mono (by omega : r≤29)) (term_mono (by omega : s≤29))))
      (Nat.lt_of_lt_of_le hb (term_mono (by omega)))
  apply Nat.lt_of_mul_lt_mul_right (a:=modulus (p*q))
  rw [multiplier_eq (by omega)]
  rcases Nat.le_total p q with he|he
  · exact hh p q hp hq he rfl
  exact hh q p hq hp he (Nat.mul_comm ..)

end A211384Rounding
#print axioms A211384Rounding.shift_odd_data
#print axioms A211384Rounding.Prior.shift_odd_semi
