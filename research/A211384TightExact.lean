import A211384TightPacking
import A211384BoxProducts

/-!
# Exact squares and primes in a divided interval

If a(p²)=a(p)², the total width from p(p−1) through p²−1 is at most a(p)−1.
Thus every prime t with p(p−1)≤i(t−1)<it<p² gives an unchanged
multiplier, divisible by a(i). When i=j², the divisor count argument can
force a factor of j. The left and right ends need not be multiples of i.
-/

namespace A211384Product.Exact
open Finset SuperGrowth OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open Packing
set_option maxHeartbeats 1400000

variable {p u v i j t c : ℕ}

theorem start (hp : p.Prime) (hp' : 3≤p) (he : a (p^2)=(a p)^2) :
    a ((p-1)*p) = a (p-1)*a p := by
  have hx := OMA.A211384.prime_increment p hp' hp
  have hy := pos (by omega : 0<p-1)
  have hd := A211384BoxProducts.product_dvd hp' hp (dvd_refl (p-1))
  rw [mul_comm (a p)] at hd
  have h₀ := Nat.mul_lt_mul_of_pos_right (by omega : p-1<p) hp.pos
  rw [←sq] at h₀
  have h₁ := increasing h₀
  rw [he,sq] at h₁
  obtain ⟨r,hr⟩ := hd
  have hr₀ : 0<r := Nat.pos_of_mul_pos_left (hr ▸ pos (Nat.mul_pos (by omega : 0<p-1) hp.pos)
    : 0<a (p-1)*a p*r)
  rw [hr,mul_right_comm] at h₁
  have h₂ := Nat.lt_of_mul_lt_mul_right h₁
  have h₃ : r≤1 := by
    by_contra! h
    have := Nat.mul_le_mul_left (a (p-1)) h
    omega
  rw [hr,show r=1 by omega,mul_one]

theorem narrow (hp : p.Prime) (hp' : 3≤p) (he : a (p^2)=(a p)^2)
    (hu : p≤u) (hu' : (p-1)*p ≤ i*u) (hv' : i*v<p^2) :
    a (i*v) ≤ a (i*u)+a u ∧ a (i*v) ≤ (a u)^2 := by
  have h₀ := increasing.monotone hu'
  rw [start hp hp' he] at h₀
  have h₁ := increasing hv'
  rw [he] at h₁
  have h₂ := increasing.monotone hu
  refine ⟨?_,h₁.le.trans (Nat.pow_le_pow_left h₂ _)⟩
  rw [sq,OMA.A211384.prime_increment p hp' hp,add_mul,one_mul] at h₁
  rw [OMA.A211384.prime_increment p hp' hp] at h₀ h₂
  omega

theorem single (hp : p.Prime) (hp' : 3≤p) (he : a (p^2)=(a p)^2)
    (hi : 0 < i) (hu : p≤u) (hu' : (p-1)*p ≤ i*u) (hv' : i*v<p^2)
    (ht : t.Prime) (ht₁ : u<t) (ht₂ : t≤v) :
    Q i t = Q i (t-1) ∧ a i ∣ Q i t ∧ a i*a t < (a p)^2 := by
  obtain ⟨hw,hsize⟩ := narrow hp hp' he hu hu' hv'
  obtain ⟨hq,hd⟩ := prime_stable (by omega) hi hw hsize ht ht₁ ht₂
  refine ⟨hq,hd,?_⟩
  have h := Nat.mul_le_mul_right (a t) (Nat.le_of_dvd (qpos hi ht.pos) hd)
  rw [mul_Q] at h
  rw [←he]
  exact h.trans_lt (increasing ((Nat.mul_le_mul_left _ ht₂).trans_lt hv'))

theorem repeated (hp : p.Prime) (hp' : 3≤p) (he : a (p^2)=(a p)^2)
    (hj : 2≤j) (hu : p≤u) (hu' : (p-1)*p≤j*j*u) (hv' : j*j*v<p^2)
    {S : Finset ℕ} (hS : ∀ t∈S, t.Prime ∧ u<t ∧ t≤v)
    (hq : (Q j j).Prime) (hc : (a j).Coprime (Q j j))
    (hcard : #(a (j*j)).divisors * (j-1) < #S) :
    j*a (j*j) ≤ Q (j*j) u ∧ j*a (j*j)*a u < (a p)^2 := by
  obtain ⟨hw,hsize⟩ := narrow hp hp' he hu hu' hv'
  have h := prime_square (by omega) hj hw hsize hS hq hc hcard
  refine ⟨h,?_⟩
  have h₀ := Nat.mul_le_mul_right (a u) h
  rw [mul_Q] at h₀
  obtain ⟨t,ht⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt hcard)
  rw [←he]
  exact h₀.trans_lt (increasing ((Nat.mul_le_mul_left _
    ((hS t ht).2.1.trans_le (hS t ht).2.2).le).trans_lt hv'))

theorem from_lower (hp : p.Prime) (hp' : 3≤p) (he : a (p^2)=(a p)^2)
    (hi : p-1=i*c) : Q i (c*p) * Q c p = a (p-1) ∧ a c ∣ Q c p := by
  have h₁ := A211384BoxProducts.product_dvd hp' hp (show c ∣ p-1 from ⟨i,by rw [hi,mul_comm]⟩)
  rw [←mul_Q c,mul_comm (a p)] at h₁
  refine ⟨?_,Nat.dvd_of_mul_dvd_mul_right (pos hp.pos) h₁⟩
  apply Nat.eq_of_mul_eq_mul_right (pos hp.pos)
  rw [mul_assoc,mul_Q,mul_Q,←mul_assoc,←hi,start hp hp' he]

theorem factor (hp : p.Prime) (hp' : 3≤p) (he : a (p^2)=(a p)^2)
    (hi : p-1=i*c) (ht : t.Prime) (ht₁ : c*p<t) (ht₂ : t≤c*p+c) :
    a i * a c ≤ a (p-1) ∧ a i * Q c p ≤ a (p-1) := by
  have h₀ : 0 < i*c := by omega
  have hi' := Nat.pos_of_mul_pos_right h₀
  have hc := Nat.pos_of_mul_pos_left h₀
  have h₁ : i*(c*p+c)<p^2 := by
    rw [mul_add,←mul_assoc,←hi,Nat.sub_mul,one_mul,sq]
    have := Nat.le_mul_of_pos_left p hp.pos
    omega
  have h₂ := Nat.le_mul_of_pos_left p hc
  have h₃ : (p-1)*p ≤ i*(c*p) := by rw [←mul_assoc,hi]
  have hd := (single hp hp' he hi' h₂ h₃ h₁ ht ht₁ ht₂).2.1
  obtain ⟨hw,_⟩ := narrow hp hp' he h₂ h₃ h₁
  have hq := (Nat.le_of_dvd (qpos hi' ht.pos) hd).trans
    (decreasing hw le_rfl ht₁.le ht₂)
  obtain ⟨h₄,h₅⟩ := from_lower hp hp' he hi
  exact ⟨(Nat.mul_le_mul hq (Nat.le_of_dvd (qpos hc hp.pos) h₅)).trans h₄.le,
    (Nat.mul_le_mul_right _ hq).trans h₄.le⟩

end A211384Product.Exact
#print axioms A211384Product.Exact.repeated
#print axioms A211384Product.Exact.factor
