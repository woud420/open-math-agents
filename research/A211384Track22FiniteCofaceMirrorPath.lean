import A211384Track22FiniteCofaceMirrorMeet
import A211384Track22FiniteGreedyOriginForkResult

/-!
# Locating the common gain at the deletion of two distinct primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem MirrorClash.collision (h : MirrorClash x y b t) (ht : IsPrime t)
    (hn : 0<p*p*z) (hx : x∣p*p*z) (hy : y∣p*p*z) :
    OriginAnyCollision p z b := by
  obtain ⟨u,v,k,hu,hv,h₁,h₂,h₃,_,h₄,h₅,hk,hb,h₆,h₇⟩ := h
  have hd := Nat.dvd_trans h₁ hx
  have hl := Nat.lt_of_le_of_ne (Nat.le_of_dvd hn hd)
    (fun he=>h₅ (he.symm ▸ Nat.dvd_trans h₃ hy))
  exact ⟨u,hd,hl,v,t,k,⟨hv,Nat.dvd_trans h₃ hy,h₅,h₄⟩,ht,hk,hb,h₇,h₆⟩

theorem mirror_intersection (hp : IsPrime p) (hr : r∈tailFront p z)
    (hs : s∈tailFront p z) (hne : r≠s) :
    let i := z/r
    let j := z/s
    let u := Nat.gcd i j
    Nat.gcd (p*u) i=u ∧ Nat.gcd (p*u) j=u ∧ z=r*s*u := by
  obtain ⟨hr',_,hpr⟩ := Finset.mem_filter.mp hr
  obtain ⟨hs',_,hps⟩ := Finset.mem_filter.mp hs
  obtain ⟨fr,hrd,_⟩ := Nat.mem_primeFactors.mp hr'
  obtain ⟨fs,hsd,_⟩ := Nat.mem_primeFactors.mp hs'
  obtain ⟨w,hw⟩ := ((Nat.coprime_primes fr fs).mpr hne).mul_dvd_of_dvd_of_dvd hrd hsd
  have hi : z/r=s*w := by rw [hw,Nat.mul_assoc,Nat.mul_div_cancel_left _ fr.pos]
  have hj : z/s=r*w := by
    rw [hw,Nat.mul_comm r s,Nat.mul_assoc,Nat.mul_div_cancel_left _ fs.pos]
  dsimp only
  rw [hi,hj,Nat.gcd_mul_right,((Nat.coprime_primes fs fr).mpr hne.symm).gcd_eq_one,
    Nat.one_mul,Nat.gcd_mul_right,Nat.gcd_mul_right,
    ((Nat.coprime_primes (prime_iff.mp hp) fs).mpr hps.symm).gcd_eq_one,
    ((Nat.coprime_primes (prime_iff.mp hp) fr).mpr hpr.symm).gcd_eq_one,Nat.one_mul]
  exact ⟨rfl,rfl,hw⟩

end A211384Rounding
#print axioms A211384Rounding.MirrorClash.collision
#print axioms A211384Rounding.mirror_intersection
