import A211384GreedyCrossLift

/-!
# Reverse alignment and consecutive endpoint quotients

Assume n=kq, n−1=(k+1)p, a(n)=U a(q) and a(n−1)=(U+1)a(p).
The two preceding multiples lie two indices apart. The next multiples
coincide. Each gives a transfer under one inequality on a quotient.
-/

namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 1500000

variable {k p q : ℕ}

private theorem reverse_indices (hk : 2≤k) (hp : 3≤p) (he : k*q-1=(k+1)*p) :
    p<q ∧ (k+1)*(p-1)+2=k*(q-1) ∧ (k+1)*(p+1)=k*(q+1) ∧
    k*(q-1)<k*q-1 := by
  have h₀ := Nat.le_mul_of_pos_left p (by omega : 0<k)
  rw [add_mul,one_mul] at he
  have hpq : p<q := Nat.lt_of_mul_lt_mul_left (show k*p<k*q by omega)
  have h₁ := Nat.le_mul_of_pos_right k (by omega : 0<p)
  rw [Nat.mul_sub,Nat.mul_sub,mul_one,mul_one,mul_add,mul_add,mul_one,mul_one,
    add_mul,one_mul]
  omega

/-- The earlier multiplier at q−1 can never exceed U. -/
theorem reverse_previous (hk : 2≤k) (hp : 3≤p) (he : k*q-1=(k+1)*p)
    (hm : mult (k+1) p=mult k q+1) :
    mult k (q-1) ≤ mult k q := by
  obtain ⟨hpq,_,_,hi⟩ := reverse_indices hk hp he
  have ht := increasing hi
  rw [he,mult_eq,mult_eq (k+1),hm] at ht
  have h₀ := increasing.monotone (show p≤q-1 by omega)
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right
    ((Nat.mul_le_mul_left _ h₀).trans_lt ht))

theorem reverse_transfer (hk : 2≤k) (hp : 3≤p) (he : k*q-1=(k+1)*p)
    (hu : Bad (k*q)) (hm : mult (k+1) p=mult k q+1)
    (hs : a p=a (p-1)+1) (hl : mult (k+1) p≤mult (k+1) (p-1)) :
    a q=a (q-1)+1 := by
  obtain ⟨hpq,hi,_,_⟩ := reverse_indices hk hp he
  have h₀ := increasing (show (k+1)*(p-1)<(k+1)*(p-1)+1 by omega)
  have h₁ := increasing (show (k+1)*(p-1)+1<k*(q-1) by omega)
  have h₂ := Nat.mul_le_mul_right (a (p-1)) hl
  have h₃ := Nat.mul_le_mul_right (a (q-1)) (reverse_previous hk hp he hm)
  have h₄ := hu.2.2.2.2
  rw [mult_eq,he,mult_eq,hs,mul_add,mul_one] at h₄
  rw [mult_eq] at h₀
  rw [mult_eq k] at h₁
  have h₅ := increasing (show q-1<q by omega)
  have h₆ := mult_lower (by omega : 0<q) k
  by_contra! hh
  have h₇ := Nat.mul_le_mul_left (mult k q) (show a (q-1)+2≤a q by omega)
  rw [mul_add,mul_comm _ 2] at h₇
  omega

theorem reverse_descent (hk : 2≤k) (hp : 3≤p) (he : k*q-1=(k+1)*p)
    (hu : Bad (k*q)) (hm : mult (k+1) p=mult k q+1)
    (hs : a p=a (p-1)+1) (hl : mult (k+1) p≤mult (k+1) (p-1))
    (hq : 26≤q) (hc : ¬q.Prime) : Bad q ∧ Earlier (k*q) := by
  have hb : Bad q := ⟨by omega,hc,by omega,by omega,reverse_transfer hk hp he hu hm hs hl⟩
  exact ⟨hb,q,by simpa using Nat.mul_lt_mul_of_pos_right hk (by omega : 0<q),hb⟩

private theorem reverse_identity (he : k*q-1=(k+1)*p)
    (hu : Bad (k*q)) (hm : mult (k+1) p=mult k q+1) :
    mult k q*a q=mult k q*a p+a p+1 := by
  have h := hu.2.2.2.2
  rwa [mult_eq,he,mult_eq,hm,add_mul,one_mul] at h

theorem reverse_not_primes (hp : 3≤p) (hq : 3≤q) (he : k*q-1=(k+1)*p)
    (hu : Bad (k*q)) (hm : mult (k+1) p=mult k q+1)
    (hp' : p.Prime) (hq' : q.Prime) : False := by
  have h : ∀ t : ℕ, 3≤t → t.Prime → 3∣a (t-1) := by
    intro t ht ht'
    obtain ⟨u,hu⟩ := ht'.odd_of_ne_two (by omega)
    exact (by decide : 3∣a 2).trans (term_dvd (by omega))
  have h₀ := h p hp hp'
  have h₁ := h q hq hq'
  have h₂ := dvd_mul_of_dvd_right h₀ (mult k q)
  have h₃ := dvd_mul_of_dvd_right h₁ (mult k q)
  have h₄ := reverse_identity he hu hm
  rw [OMA.A211384.prime_increment p hp hp',OMA.A211384.prime_increment q hq hq',
    mul_add,mul_one,mul_add,mul_one] at h₄
  omega

/-- A least bad index with p prime forces a drop, hence a large greedy cost. -/
theorem reverse_drop (hk : 2≤k) (hp : 3≤p) (he : k*q-1=(k+1)*p)
    (hu : Bad (k*q)) (hm : mult (k+1) p=mult k q+1)
    (hp' : p.Prime) (hq : 26≤q) (hmin : ¬Earlier (k*q)) :
    mult (k+1) (p-1) ≤ mult k q ∧
      a p+mult k q ≤ a (k*q-1)-a ((k+1)*(p-1)) ∧
      a p+mult k q ≤ cost ((k+1)*(p-1)) (k+1) := by
  have hs := OMA.A211384.prime_increment p hp hp'
  have h₀ : mult (k+1) (p-1) ≤ mult k q := by
    by_contra! hh
    exact hmin (reverse_descent hk hp he hu hm hs (by omega) hq
      (reverse_not_primes hp (by omega) he hu hm hp')).2
  have h₁ := Nat.mul_le_mul_right (a (p-1)) h₀
  have h₂ : a (k*q-1)=mult k q*a (p-1)+mult k q+a p := by
    rw [he,mult_eq,hm,add_mul,one_mul]
    nth_rw 1 [hs]
    rw [mul_add,mul_one]
  have h₃ := mult_eq (k+1) (p-1)
  have h₄ : 2≤(k+1)*(p-1) := by
    have := Nat.le_mul_of_pos_right (k+1) (by omega : 0<p-1)
    omega
  have h₅ := cost_bound h₄ (k+1)
  rw [←Nat.mul_succ,show (p-1).succ=p by omega,←he] at h₅
  exact ⟨h₀,by omega,by omega⟩


/-- The equal index on the other side of the unit step gives a second
transfer. A nonincreasing multiplier from q to q+1 suffices. -/
theorem reverse_next (hk : 2≤k) (hp : 3≤p) (he : k*q-1=(k+1)*p)
    (hu : Bad (k*q)) (hm : mult (k+1) p=mult k q+1)
    (hs : a (q+1)=a q+1) (hl : mult k (q+1)≤mult k q) :
    a (p+1)=a p+1 ∧ mult k (q+1)=mult k q ∧
      mult (k+1) (p+1)=mult (k+1) p := by
  obtain ⟨hpq,_,heq,_⟩ := reverse_indices hk hp he
  have h₀ := reverse_identity he hu hm
  have h₁ := increasing hpq
  have h₂ := Nat.mul_le_mul_left (mult k q) (show a p+1≤a q by omega)
  rw [mul_add,mul_one] at h₂
  have h₃ : mult k (q+1)=mult k q := by
    have h₄ := increasing (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self q)
      (by omega : 0<k))
    rw [mult_eq k q,mult_eq k (q+1),hs,mul_add,mul_one] at h₄
    by_contra! h
    have h₅ := Nat.mul_le_mul_right (a q) (show mult k (q+1)+1≤mult k q by omega)
    rw [add_mul,one_mul] at h₅
    omega
  have h₄ : mult (k+1) (p+1)*a (p+1)=mult k q*a (q+1) := by
    rw [←mult_eq,heq,mult_eq,h₃]
  have h₅ := increasing (show p+1<q+1 by omega)
  have h₆ : mult k q < mult (k+1) (p+1) := by
    have := Nat.mul_lt_mul_of_pos_left h₅ ((show 0<k by omega).trans_le
      (mult_lower (by omega : 0<q) k))
    rw [←h₄] at this
    exact Nat.lt_of_mul_lt_mul_right this
  have h₇ : mult (k+1) (p+1)*a (p+1)=(mult k q+1)*(a p+1) := by
    rw [h₄,hs,mul_add,mul_one,h₀,add_mul,mul_add,mul_one,one_mul]
    omega
  have h₈ := increasing (Nat.lt_succ_self p)
  have h₉ : a (p+1)=a p+1 := by
    apply Nat.le_antisymm _ h₈
    apply Nat.le_of_mul_le_mul_left _ (show 0<mult k q+1 by omega)
    exact (Nat.mul_le_mul_right _ h₆).trans h₇.le
  rw [h₉] at h₇
  exact ⟨h₉,h₃,(Nat.eq_of_mul_eq_mul_right (by omega : 0<a p+1) h₇).trans hm.symm⟩

theorem reverse_next_descent (hk : 2≤k) (hp : 25≤p) (he : k*q-1=(k+1)*p)
    (hu : Bad (k*q)) (hm : mult (k+1) p=mult k q+1)
    (hs : a (q+1)=a q+1) (hl : mult k (q+1)≤mult k q)
    (hc : ¬(p+1).Prime) : Bad (p+1) ∧ Earlier (k*q) := by
  have hj := (reverse_next hk (by omega) he hu hm hs hl).1
  have hpq := (reverse_indices hk (by omega) he).1
  have hb : Bad (p+1) := ⟨by omega,hc,by omega,by omega,by simpa using hj⟩
  have ht := Nat.mul_le_mul_right q hk
  exact ⟨hb,p+1,by omega,hb⟩


/-- A prime at q+1 forces k=q, hence p=q−1. The cross-product
bound then forces a unit step at q, which is even. -/
theorem reverse_next_prime (hk : 2≤k) (hp : 25≤p) (he : k*q-1=(k+1)*p)
    (hu : Bad (k*q)) (hm : mult (k+1) p=mult k q+1)
    (hq : (q+1).Prime) : Bad q ∧ Earlier (k*q) := by
  obtain ⟨hpq,_,heq,_⟩ := reverse_indices hk (by omega) he
  have h₀ : k*(q-p)=p+1 := by
    rw [Nat.mul_sub]
    rw [add_mul,one_mul] at he
    omega
  have h₁ : (k+1)*(q-p)=q+1 := by rw [add_mul,one_mul,h₀];omega
  have h₂ := ((Nat.dvd_prime hq).mp (show k+1∣q+1 from ⟨q-p,h₁.symm⟩)).resolve_left (by omega)
  have h₃ : k=q := by omega
  have h₄ : q=p+1 := by
    subst k
    have h' := Nat.le_mul_of_pos_left q (by omega : 0<q)
    have := Nat.le_mul_of_pos_right q (by omega : 0<q-p)
    omega
  obtain ⟨_,_,_,_,_,_,_,_,h₅⟩ := cross_lift (by omega : 0<q)
    (by omega : 0<p) hpq (dvd_mul_left q k)
    (by rw [he];exact dvd_mul_left ..) hu
  rw [←h₃] at h₅
  have h₆ : a p+1≤mult k q := by
    rw [h₃] at h₅ ⊢
    rw [mult_eq,mul_comm (a q)] at h₅
    exact Nat.le_of_mul_le_mul_right h₅ (pos _ (by omega))
  have h₇ := reverse_identity he hu hm
  have h₈ := increasing hpq
  have h₉ : a q=a p+1 := by
    by_contra! h'
    have := Nat.mul_le_mul_left (mult k q) (show a p+2≤a q by omega)
    rw [mul_add,mul_comm _ 2] at this
    omega
  obtain ⟨u,hu'⟩ := hq.odd_of_ne_two (by omega)
  have h₁₀ : ¬q.Prime := by
    intro h
    obtain ⟨v,hv⟩ := h.odd_of_ne_two (by omega)
    omega
  have hb : Bad q := ⟨by omega,h₁₀,by omega,by omega,by rwa [show q-1=p by omega]⟩
  have ht := Nat.mul_le_mul_right q hk
  exact ⟨hb,q,by omega,hb⟩

end A211384Greedy

#print axioms A211384Greedy.reverse_transfer
#print axioms A211384Greedy.reverse_descent
#print axioms A211384Greedy.reverse_drop
#print axioms A211384Greedy.reverse_next
#print axioms A211384Greedy.reverse_next_descent
#print axioms A211384Greedy.reverse_next_prime
