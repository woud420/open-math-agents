import A211384Track22OriginRung
import A211384Track22Missing

/-!
# Passing three exact resets to a cover of the top modulus
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def RungCover (z v b : Nat) :=
  ∀ s i, IsPrime s → z=s*i → a (v*i)∣b

theorem RungCover.down (h : RungCover z (p*v) b) : RungCover z v b := by
  intro s i hs he
  exact Nat.dvd_trans (divides (by rw [Nat.mul_assoc];exact Nat.dvd_mul_left .. :
    v*i∣p*v*i)) (h s i hs he)

theorem RungCover.close (h : RungCover z v b)
    (hv : ∀ s i, IsPrime s → v=s*i → a (i*z)∣b) : modulus (v*z)∣b := by
  apply Classical.byContradiction
  intro he
  obtain ⟨s,y,hs,hy,hh⟩ := missing_modulus he
  have hs' := hs.large
  apply hh
  by_cases hu : s∣v
  · obtain ⟨i,hi⟩ := hu
    rw [hi,Nat.mul_assoc] at hy
    rw [←Nat.mul_left_cancel (by omega : 0<s) hy]
    exact hv s i hs hi
  obtain ⟨i,hi⟩ := (hs.coprime_of_not_dvd hu).dvd_of_dvd_mul_left (show s∣v*z from ⟨y,hy⟩)
  rw [hi,Nat.mul_left_comm] at hy
  rw [←Nat.mul_left_cancel (by omega : 0<s) hy]
  exact h s i hs hi

theorem RungCover.one (h : RungCover z p b) (hp : IsPrime p)
    (hz : a z=modulus z) (ha : a (p*z)=modulus (p*z)) : a (p*z)∣b := by
  rw [ha]
  apply h.close
  intro s i hs he
  have hs' := hs.large
  have h₁ := (hp.factors s ⟨i,he⟩).resolve_left (by omega)
  have h₂ := Nat.mul_left_cancel (by omega : 0<s)
    (show s*i=s*1 by rw [←he,h₁,Nat.mul_one])
  rw [h₂,Nat.one_mul,hz]
  have ht : RungCover z 1 b := (show RungCover z (p*1) b by rwa [Nat.mul_one]).down
  rw [←Nat.one_mul z]
  apply ht.close
  intro s i hs he
  have := Nat.le_of_dvd (by decide : 0<1) (show s∣1 from ⟨i,he⟩)
  have := hs.large
  omega

theorem RungCover.pair (h : RungCover z (p*q) b) (hp : IsPrime p) (hq : IsPrime q)
    (hz : a z=modulus z) (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z)) :
    modulus (p*q*z)∣b := by
  apply h.close
  intro s i hs he
  have hs' := hs.large
  by_cases ht : s=p
  · subst s
    rw [←Nat.mul_left_cancel (by omega : 0<p) he]
    exact h.down.one hq hz hb
  have hu := (hs.coprime_of_not_dvd (fun hh=>ht
    ((hp.factors s hh).resolve_left (by omega)))).dvd_of_dvd_mul_left
    (show s∣p*q from ⟨i,he⟩)
  have hv := (hq.factors s hu).resolve_left (by omega)
  subst s
  rw [Nat.mul_comm p q] at he h
  rw [←Nat.mul_left_cancel (by omega : 0<q) he]
  exact h.down.one hp hz ha

end A211384Rounding
#print axioms A211384Rounding.RungCover.down
#print axioms A211384Rounding.RungCover.close
#print axioms A211384Rounding.RungCover.one
#print axioms A211384Rounding.RungCover.pair
