import A211384Track22InterpShiftOdd

/-!
# Large odd semiprimes with least factor at least five
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.shift_expensive (h : Prior n) (hp : IsPrime p) (hq : IsPrime q)
    (hl : 30≤p) (he : p≤q) (hn : p*q<n) : 20*(a p*a q)<a (p*q) := by
  have hh := h.doubled hp hq (by omega) he hn
    (fun y hy hn=>h.shift_twelve hy hn : Lower n 2 29 12) (by omega)
  have hg : ∀ r, IsPrime r → 30≤r → 29*a r≤30*a (r-1) := by
    intro r hr hr'
    have := above (by omega : 1<r-1)
    rw [prime_step hr (by omega)]
    omega
  have hv := Nat.mul_le_mul (hg p hp hl) (hg q hq (by omega))
  rw [Nat.mul_mul_mul_comm 12] at hh
  rw [Nat.mul_mul_mul_comm 29,Nat.mul_mul_mul_comm 30] at hv
  rw [Nat.mul_comm _ 6] at hh
  omega

theorem Prior.shift_middle (h : Prior n) (hl : 29≤q) (hp : 5≤p) (hn : p*q<n)
    (hu : p≤29) : 20*(a p*a q)<a (p*q) := by
  have h₀ := Nat.mul_le_mul_right q hp
  have h₁ := Nat.mul_le_mul_right (a q) (h.shift_twelve hl (by omega))
  have h₂ := Nat.mul_le_mul_right (a (2*q)) (h.shift_twelve (by omega : 29≤2*q) (by omega))
  rw [quot] at h₁ h₂
  have h₃ := term_mono (by omega : 2*(2*q)≤p*q)
  have h₄ := positive (by omega : 0<q)
  by_cases he : p≤5
  · have ha := term_mono he
    rw [show a 5=7 by decide] at ha
    have := Nat.mul_le_mul_right (a q) ha
    omega
  have h₅ := Nat.mul_le_mul_right q (by omega : 6≤p)
  have h₆ := Nat.mul_le_mul_right (a (2*q)) (h.shift_twentyNine (by omega : 24≤2*q) (by omega))
  rw [quot] at h₆
  have h₇ := term_mono (by omega : 3*(2*q)≤p*q)
  by_cases ht : p≤7
  · have ha := term_mono ht
    rw [show a 7=13 by decide] at ha
    have := Nat.mul_le_mul_right (a q) ha
    omega
  have h₈ := Nat.mul_le_mul_right q (by omega : 8≤p)
  have h₉ := Nat.mul_le_mul_right (a (2*(2*q))) (h.shift_twelve (by omega : 29≤2*(2*q)) (by omega))
  rw [quot] at h₉
  have h₁₀ := term_mono (by omega : 2*(2*(2*q))≤p*q)
  by_cases ht : p≤17
  · have ha := term_mono ht
    rw [show a 17=73 by decide] at ha
    have := Nat.mul_le_mul_right (a q) ha
    omega
  have h₁₁ := Nat.mul_le_mul_right q (by omega : 16≤p)
  have h₁₂ := Nat.mul_le_mul_right (a (2*(2*(2*q))))
    (h.shift_twelve (by omega : 29≤2*(2*(2*q))) (by omega))
  rw [quot] at h₁₂
  have h₁₃ := term_mono (by omega : 2*(2*(2*(2*q)))≤p*q)
  have ha := term_mono hu
  obtain ⟨ht,_,_⟩ := shift_odd_data
  rw [ht] at ha
  have := Nat.mul_le_mul_right (a q) ha
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.shift_expensive
#print axioms A211384Rounding.Prior.shift_middle
