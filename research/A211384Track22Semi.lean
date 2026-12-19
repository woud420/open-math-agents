import A211384Track22Offset

/-!
# Excluding semiprimes from the start of a low interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem prime_ratio (hp : IsPrime p) (hl : 3≤p) : 3*a p≤4*a (p-1) := by
  have hh := term_mono (by omega : 2≤p-1)
  rw [show a 2=3 by decide] at hh
  rw [prime_step hp hl]
  omega

theorem Prior.expensive (h : Prior n) (hp : IsPrime p) (hq : IsPrime q) (hh : 3≤p)
    (hl : p≤q) (hn : p*q<n) (hb : Lower n 2 t b) (ht : t≤p-1) (hk : 11≤b) :
    b*(a p*a q)<a (p*q) := by
  have he := h.doubled hp hq hh hl hn hb ht
  have hg := Nat.mul_le_mul (prime_ratio hp hh) (prime_ratio hq (by omega))
  rw [Nat.mul_mul_mul_comm 3,Nat.mul_mul_mul_comm 4] at hg
  rw [Nat.mul_mul_mul_comm b] at he
  have hi := Nat.mul_le_mul_left (b*b) hg
  rw [Nat.mul_left_comm (b*b) (3*3),Nat.mul_left_comm (b*b) (4*4)] at hi
  have hm := Nat.mul_le_mul_left (a p*a q) (Nat.mul_le_mul_left b hk)
  rw [Nat.mul_comm (a p*a q),Nat.mul_comm (a p*a q),Nat.mul_comm b 11,
    Nat.mul_assoc 11] at hm
  omega

theorem semi_mod (hp : IsPrime p) (hq : IsPrime q) : modulus (p*q)≤a p*a q := by
  have hl := hp.large
  have hr := hq.large
  apply Nat.le_of_dvd (Nat.mul_pos (positive (by omega)) (positive (by omega)))
  apply Classical.byContradiction
  intro hn
  obtain ⟨r,y,hr',he,hh⟩ := missing_modulus hn
  by_cases hv : r=p
  · subst r
    have := Nat.mul_left_cancel (by omega : 0<p) he
    exact hh (by rw [←this];exact Nat.dvd_mul_left ..)
  have ht := (hr'.coprime_of_not_dvd fun h => hv
    ((hp.factors r h).resolve_left (by have := hr'.large;omega))).dvd_of_dvd_mul_left
      (show r∣p*q from ⟨y,he⟩)
  have := (hq.factors r ht).resolve_left (by have := hr'.large;omega)
  subst r
  rw [Nat.mul_comm p q] at he
  have := Nat.mul_left_cancel (by omega : 0<q) he
  exact hh (by rw [←this];exact Nat.dvd_mul_right ..)

theorem Prior.no_semi (h : Prior n) (hp : IsPrime p) (hq : IsPrime q) (hh : 3≤p)
    (hl : p≤q) (hn : p*q<n) (hb : Lower n 2 t b) (ht : t≤p-1) (hk : 11≤b) :
    ¬a (p*q)≤b*modulus (p*q) :=
  fun hm => Nat.not_le_of_lt (h.expensive hp hq hh hl hn hb ht hk)
    (Nat.le_trans hm (Nat.mul_le_mul_left b (semi_mod hp hq)))

end A211384Rounding
#print axioms A211384Rounding.prime_ratio
#print axioms A211384Rounding.Prior.expensive
#print axioms A211384Rounding.semi_mod
#print axioms A211384Rounding.Prior.no_semi
