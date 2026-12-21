import A211384Track22FiniteGreedyOriginWideManyPack

/-!
# Dropping pair intersections and admitting composite deletions above p to the two thirds
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {L K : Finset Nat}

structure OriginManyRows (p z i : Nat) (L : Finset Nat) : Prop where
  row : ∀ r∈L,0<r ∧ r<p*p*z ∧ r∣p*p*z
  gain : ∀ r∈L,a z^i*a (p*z)≤a (z-1)^i*a r
  three : ∀ r∈L,∀ s∈L,∀ t∈L,r≠s → r≠t → s≠t → Nat.gcd (Nat.gcd r s) t<z

def OriginManyDeletes (p z : Nat) (K : Finset Nat) :=
  (∀ r∈K,1<r ∧ 3*r≤p ∧ r∣z) ∧
  (∀ r∈K,∀ s∈K,∀ t∈K,r≠s → r≠t → s≠t → p*p<Nat.lcm (Nat.lcm r s) t)

theorem origin_many_fraction (hz : 0<z) (hh : 3≤K.card) (h : OriginManyDeletes p z K) :
    p*p<z := by
  obtain ⟨r,hr,s,hs,t,ht,hrs,hrt,hst⟩ := Finset.two_lt_card.mp hh
  exact lt_of_lt_of_le (h.2 _ hr _ hs _ ht hrs hrt hst) (Nat.le_of_dvd hz (Nat.lcm_dvd
    (Nat.lcm_dvd (h.1 _ hr).2.2 (h.1 _ hs).2.2) (h.1 _ ht).2.2))

theorem origin_many_interval (he : ∀ r∈K,∀ s∈K,r≠s → Nat.Coprime r s)
    (hr : ∀ r∈K,1<r ∧ 3*r≤p ∧ r∣z ∧ p*p<r^3) :
    OriginManyDeletes p z K := by
  refine ⟨fun r h=>⟨(hr _ h).1,(hr _ h).2.1,(hr _ h).2.2.1⟩,?_⟩
  intro r h₁ s h₂ t h₃ hrs hrt hst
  rw [(he _ h₁ _ h₂ hrs).lcm_eq_mul,((he _ h₁ _ h₃ hrt).mul_left (he _ h₂ _ h₃ hst)).lcm_eq_mul]
  apply (Nat.pow_lt_pow_iff_left (by decide : 3≠0)).mp
  rw [show (p*p)^3=(p*p)*(p*p)*(p*p) by ring,Nat.mul_pow,Nat.mul_pow]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt
    (hr _ h₁).2.2.2 (hr _ h₂).2.2.2) (hr _ h₃).2.2.2

end A211384Rounding
#print axioms A211384Rounding.origin_many_fraction
#print axioms A211384Rounding.origin_many_interval
