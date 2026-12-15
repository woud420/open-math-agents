import A211384ProngInterior

/-!
# A lower bound on the jump at j=(p−1)/2

At a nonconstant small rise, the multiple (p+3)(j−1) sits strictly
inside the half interval.  Reducing both endpoint intervals modulo
a(j−1) gives a(j−1) ≤ K D(D+1), D=a(j)−a(j−1).  Consequently
H≤D(D+1)+1 whenever D is small relative to K.
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 1800000

theorem prior_bound {Z D K t n : ℕ} (hd : 0<D) (ht : 0<t) (ht' : t<K)
    (hn : Z∣n)
    (h : n=(Z+D)*(K*(Z+D)+1)+t ∨ n+t=K*(Z+D)*(Z+D+1)) :
    Z≤K*D*(D+1) := by
  have h₀ := Nat.le_mul_of_pos_right K hd
  have h₁ := Nat.le_mul_of_pos_left D (show 0<K by omega)
  have h₂ : K*D*(D+1)=K*D*D+K*D := by ring
  rcases h with h|h
  · rw [h,show (Z+D)*(K*(Z+D)+1)+t=Z*(K*(Z+2*D)+1)+(K*D*D+D+t) by ring] at hn
    have h₃ := (Nat.dvd_add_right (dvd_mul_right ..)).mp hn
    have h₄ := Nat.le_of_dvd (show 0<K*D*D+D+t by omega) h₃
    have h₅ : D+t≤K*D := by
      have h₆ := Nat.mul_le_mul_left (K-1) (show 1≤D by omega)
      rw [mul_one,Nat.sub_mul,one_mul] at h₆
      omega
    omega
  rw [show K*(Z+D)*(Z+D+1)=Z*(K*(Z+2*D+1))+K*D*(D+1) by ring] at h
  have h₃ : t<K*D*(D+1) := by omega
  have h₄ : n=Z*(K*(Z+2*D+1))+(K*D*(D+1)-t) := by omega
  rw [h₄] at hn
  have h₅ := (Nat.dvd_add_right (dvd_mul_right ..)).mp hn
  exact (Nat.le_of_dvd (Nat.sub_pos_of_lt h₃) h₅).trans (Nat.sub_le ..)

theorem prior {p j : ℕ} (hp : p.Prime) (hj₀ : 5≤j)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (hw : a (p*(p-1))+a p=a (p^2))
    (hne : mult 2 (p*j)≠mult 2 (p*j+j))
    (hs : scale p*(a (p*j+j)-a (p*j))≤2*a j^2)
    (hs' : a (p*j+j)-a (p*j)≤a (p-1)) :
    let D := a j-a (j-1)
    let K := mult 2 j
    a (j-1)≤K*D*(D+1) := by
  intro D K
  obtain ⟨hl,hr⟩ := before_index hj₀ hj (by omega)
  obtain ⟨t,ht,ht',ht''⟩ := interior hp hj₀ hu hj hw hne hs hs' hl hr
  have hd := increasing (show j-1<j by omega)
  apply prior_bound (Nat.sub_pos_of_lt hd) ht ht' (term_dvd (dvd_mul_left (j-1) (p+3)))
  rw [Nat.add_sub_of_le hd.le]
  exact ht''

theorem not_prime {p j : ℕ} (hp : p.Prime) (hj₀ : 25≤j)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (hw : a (p*(p-1))+a p=a (p^2))
    (hne : mult 2 (p*j)≠mult 2 (p*j+j))
    (hs : scale p*(a (p*j+j)-a (p*j))≤2*a j^2)
    (hs' : a (p*j+j)-a (p*j)≤a (p-1)) :
    ¬j.Prime := by
  intro hq
  have h₀ := prior hp (by omega) hu hj hw hne hs hs'
  have h₁ := OMA.A211384.prime_increment j (by omega) hq
  dsimp only at h₀
  rw [h₁,Nat.add_sub_cancel_left,mul_one] at h₀
  have h₂ := prime_multiple hq (by omega)
  have h₃ := (bracket hp (by omega) hu hj hw hne hs hs').2.2.2.2
  have h₄ := (scale_eq hp (by omega) hu).1
  have h₅ := dvd_mul_of_dvd_left h₂ (scale p)
  have h₆ := (show 3∣a 2 by decide).trans (term_dvd (show 2∣j-1 by
    obtain ⟨t,ht⟩ := hq.odd_of_ne_two (by omega);omega))
  have h₇ : 3≤scale p := by omega
  have h₈ := Nat.mul_le_mul_left (mult 2 j-1) h₇
  rw [Nat.sub_mul _ _ 3,Nat.sub_mul _ _ (scale p),one_mul,one_mul] at h₈
  have := hj₀.trans (increasing.id_le j)
  omega

#print axioms prior
#print axioms not_prime
end A211384Prong
