import A211384Track22FiniteEndSmallTwo

/-!
# An earlier modulus with at least three distinct primes
-/
namespace A211384Rounding

variable {x n d u v : Nat}

theorem Prior.small_three (h : Prior n) (hi : 1<d) (hd : d≤2*u)
    (he : 5*d≤6*v) (hv : 58≤v) (hn : v<n)
    (hu : a u*a v<d*modulus d) : ThreeDistinct d := by
  apply Classical.byContradiction
  intro hc
  rcases one_or_two hi with ⟨p,y,hp,hy,rfl,hy'⟩|⟨p,q,y,hp,hq,hl,hy,rfl⟩
  · have hh := Nat.mul_le_mul_right y hp.large
    rw [←pitch hp.large hy,modulus_repeated hp hy hy',Nat.one_mul] at hu
    have hg := Nat.mul_le_mul_right (a (v/2)) (h.shift_twelve (by omega : 29≤v/2) (by omega))
    rw [quot] at hg
    have ha := term_mono (by omega : 2*(v/2)≤v)
    have hb := above (by omega : 1<v/2)
    have hf : p*y≤a v := by omega
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul hf (term_mono (by omega : y≤u)))
      (Nat.le_of_eq (Nat.mul_comm ..))) hu
  exact Nat.not_lt_of_ge (h.small_two hp hq hl hy hc hd he hv hn) hu

theorem Prior.small_thirty_three (h : Prior n) (hx : 6≤x) (hn : 30*x<n)
    (hc : ThreePrimesOnly 2 3 5 x) (hm : a (2*(30*x))=modulus (2*(30*x)))
    (hu : a (30*x-1)<2*Q 2 (30*x)) :
    ∃ d, 10*x<d ∧ d≤12*x ∧ a (6*x)*a (10*x)<d*modulus d ∧ ThreeDistinct d := by
  obtain ⟨d,hd,hv,hh⟩ := small_thirty_modulus (by omega) hc hm hu
  exact ⟨d,hd,hv,hh,h.small_three (by omega) (by omega) (by omega)
    (by omega) (by omega) hh⟩

theorem Prior.small_105_three (h : Prior n) (hx : 5≤x) (hn : 105*x<n)
    (hc : ThreePrimesOnly 3 5 7 x) (hh : 2*a (105*x-1)<a (105*x))
    (hm : a (2*(105*x))=modulus (2*(105*x)))
    (hu : a (105*x-1)<2*Q 2 (105*x)) :
    ∃ d, 14*x<d ∧ d≤15*x ∧ a (10*x)*a (14*x)<d*modulus d ∧ ThreeDistinct d := by
  obtain ⟨d,hd,hv,hr⟩ := h.small_105_modulus (by omega) hn hc hh hm hu
  exact ⟨d,hd,hv,hr,h.small_three (by omega) (by omega) (by omega)
    (by omega) (by omega) hr⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.small_three
#print axioms A211384Rounding.Prior.small_thirty_three
#print axioms A211384Rounding.Prior.small_105_three
