import A211384Track22FaceRepeat

/-!
# Choosing a maximal decrease with a base divisible by three primes when possible
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

def PreferThree (p q z : Nat) :=
  ∀ i j d, Peak i j d → i*j*d=p*q*z → ThreeDistinct d → ThreeDistinct z

theorem prefer_three (h : ¬Prior n) :
    ∃ p q z, Peak p q z ∧ PreferThree p q z ∧ p≤q ∧ p*q*z<n := by
  obtain ⟨i,j,d,hi,hj⟩ := peak_exists h
  have he : ∃ p q z, Peak p q z ∧ PreferThree p q z ∧ p*q*z=i*j*d := by
    by_cases hh : ∃ p q z, Peak p q z ∧ p*q*z=i*j*d ∧ ThreeDistinct z
    · obtain ⟨p,q,z,hp,ht,hg⟩ := hh
      exact ⟨p,q,z,hp,fun _ _ _ _ _ _=>hg,ht⟩
    exact ⟨i,j,d,hi,fun p q z hp ht hg=>False.elim (hh ⟨p,q,z,hp,ht,hg⟩),rfl⟩
  obtain ⟨p,q,z,hp,ht,hg⟩ := he
  rcases Nat.le_total p q with hl|hl
  · exact ⟨p,q,z,hp,ht,hl,by omega⟩
  exact ⟨q,p,z,hp.symm,by rwa [PreferThree,Nat.mul_comm q p],hl,by rw [Nat.mul_comm q p];omega⟩

theorem face_three (hp : IsPrime p) (hq : IsPrime q) (hx : 1<x)
    (hi : p≠q) (hu : ¬p∣x) (hv : ¬q∣x) : ThreeDistinct (p*q*x) := by
  obtain ⟨t,ht,hd⟩ := prime_factor hx
  exact ⟨p,q,t,hp,hq,ht,hi,fun he=>hu (he.symm ▸ hd),fun he=>hv (he.symm ▸ hd),
    Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..),
    Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_right ..),
    Nat.dvd_trans hd (Nat.dvd_mul_left ..)⟩

theorem FaceCase.nonflat (k : FaceCase p q r s x) (h : Peak p q (r*(s*x)))
    (hh : PreferThree p q (r*(s*x))) (hc : ¬ThreeDistinct (r*(s*x)))
    (hu : ¬p∣x) (hv : ¬q∣x) :
    a (p*q*x)*(value p q (r*x)*value p q (s*x)) ≤
      value p q x*(a (p*q*(r*x))*a (p*q*(s*x))) → p=q := by
  intro he
  exact Classical.byContradiction fun ht=>hc (hh _ _ _ (k.exchange h he) (by ac_rfl)
    (face_three h.pair.left h.pair.right k.positive ht hu hv))

theorem FaceCase.strict (k : FaceCase p q r s x) (h : Peak p q (r*(s*x)))
    (hh : PreferThree p q (r*(s*x))) (hc : ¬ThreeDistinct (r*(s*x)))
    (hu : ¬p∣x) (hv : ¬q∣x) : Q p x<Q p (q*x) := by
  have hx := k.positive
  have hs := lt_index k.right.large (by omega : 0<x)
  have ha := h.face_prior hx (Nat.lt_trans hs (lt_index k.left.large (by omega)))
  by_cases he : p=q
  · subst q
    exact k.repeat_strict h
  apply Nat.lt_of_mul_lt_mul_right (a:=a (q*x))
  rw [quot,←Nat.mul_assoc p q x]
  apply Nat.lt_of_le_of_ne ha
  intro ht
  exact hc (hh _ _ _ (k.flat h ht.symm).2.2 (by ac_rfl)
    (face_three h.pair.left h.pair.right hx he hu hv))

theorem FaceCase.strict_comparison (k : FaceCase p q r s x) (h : Peak p q (r*(s*x)))
    (hh : PreferThree p q (r*(s*x))) (hc : ¬ThreeDistinct (r*(s*x)))
    (hu : ¬p∣x) (hv : ¬q∣x) (hi : p≠q) :
    value p q x*(a (p*q*(r*x))*a (p*q*(s*x))) <
      a (p*q*x)*(value p q (r*x)*value p q (s*x)) :=
  Nat.lt_of_not_ge fun he=>hi (k.nonflat h hh hc hu hv he)

end A211384Rounding
#print axioms A211384Rounding.prefer_three
#print axioms A211384Rounding.face_three
#print axioms A211384Rounding.FaceCase.nonflat
#print axioms A211384Rounding.FaceCase.strict
#print axioms A211384Rounding.FaceCase.strict_comparison
