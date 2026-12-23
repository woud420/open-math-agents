import A211384Track22ActualShiftReplay

/-!
# Bounding a fall at a prime times a prime using the inner quotient
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem drop_relative (hp : 0 < p) (hi : 3 ≤ i)
    (hu : c ≤ Q p (i-1)) (hd : Q p i < c) :
    (c-Q p i)*a i < c*(a i-a (i-1)) := by
  have hh := cost hp hi hu (Nat.le_refl _)
  have hv := positive hp
  rw [Nat.sub_mul,Nat.mul_sub]
  have ht := Nat.mul_le_mul_right (a i) hd.le
  omega

theorem semi_drop (hp : 0 < p) (hr : r.Prime) (hs : s.Prime)
    (hu : c ≤ Q p (r*s-1)) (hd : Q p (r*s) < c) :
    (c-Q p (r*s))*Q r s < c*a r := by
  have hi := Nat.mul_le_mul hr.two_le hs.two_le
  have hh := drop_relative hp (by omega : 3 ≤ r*s) hu hd
  have hv := (step_le (by omega : 3 ≤ r*s)).trans
    (Nat.add_le_add_left (semi_mod (prime_iff.mpr hr) (prime_iff.mpr hs)) _)
  have ht := hh.trans_le (Nat.mul_le_mul_left c
    (show a (r*s)-a (r*s-1) ≤ a r*a s by omega))
  rw [←quot r s,←Nat.mul_assoc,←Nat.mul_assoc] at ht
  exact Nat.lt_of_mul_lt_mul_right ht

theorem binary_exception (hs : s.Prime) (hc : 9 ≤ c)
    (hu : c ≤ Q 2 (2*s-1)) (hd : Q 2 (2*s) < c) (hh : c ≤ Q 2 s) :
    c ≤ Q 2 (2*s)+2 ∧ Q 2 (2*s-1) ≤ Q 2 (2*s)+3 ∧
    (c-Q 2 (2*s))*Q 2 s < 3*c ∧
    (Q 2 (2*s)+3 = Q 2 (2*s-1) → Q 2 s < Q 2 (2*s-1) ∧ Q 2 s ≤ c+1) := by
  have hx := semi_drop (by decide : 0 < 2) Nat.prime_two hs hu hd
  have hy := semi_drop (by decide : 0 < 2) Nat.prime_two hs
    (Nat.le_refl _) (hd.trans_le hu)
  rw [show a 2=3 by decide,Nat.mul_comm _ 3] at hx hy
  have hg : c ≤ Q 2 (2*s)+2 := by
    by_contra! h
    exact hx.not_ge (Nat.mul_le_mul (by omega) hh)
  have hl : Q 2 (2*s-1) ≤ Q 2 (2*s) + 3 := by
    by_contra! h
    have ht := Nat.mul_le_mul_left (Q 2 (2*s-1)-Q 2 (2*s)) hh
    have hm := Nat.mul_le_mul_right (c-3)
      (show 4 ≤ Q 2 (2*s-1)-Q 2 (2*s) by omega)
    rw [Nat.mul_sub (Q 2 (2*s-1)-Q 2 (2*s)),Nat.mul_comm _ 3] at hm
    omega
  refine ⟨hg,hl,hx,?_⟩
  intro h
  rw [show Q 2 (2*s-1)-Q 2 (2*s)=3 by omega] at hy
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.drop_relative
#print axioms A211384Rounding.LastFall.semi_drop
#print axioms A211384Rounding.LastFall.binary_exception
