import A211384ProngHalf

/-!
# Sharp half-interval test when a(p²)−a(p(p−1))=a(p)

The exceptional equal quotients divide gcd(K,H+1), not just K H.
Otherwise some individual step n satisfies H(a(n)−a(n−1))>a(j)².
No primality of (p+1)/2 or term factorization is needed.
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 1800000

theorem short {p j : ℕ} (hp : p.Prime) (hp₀ : 3≤p)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (hw : a (p*(p-1))+a p=a (p^2)) :
    let b := p*j
    let e := b+j
    let u := mult 2 b
    let v := mult 2 e
    let K := mult 2 j
    let H := scale p
    (u=v ∧ v∣K.gcd (H+1) ∧ 2≤v) ∨
      ∃ n, b<n ∧ n≤e ∧ v<mult 2 (n-1) ∧
        a j^2<H*(a n-a (n-1)) ∧ a j^2<H*M n ∧ a n≤v*M n ∧
        (∀ t, n≤t → t≤e → mult 2 t=v) := by
  intro b e u v K H
  have h₀ := OMA.A211384.prime_increment p hp₀ hp
  have h₁ := hu.2.2.2.2
  have h₂ := (scale_eq hp hp₀ hu).2
  have h₃ : a (p*(p-1))+a (p-1)=a (p^2-1) := by omega
  have h₄ : a (p*(p-1))=a (p-1)*(a p*scale p) := by
    rw [mul_add,mul_one] at h₂
    omega
  rcases half_jump hp hp₀ hu hj h₄ with ⟨h,h'⟩|h|h
  · left
    refine ⟨h,?_,mult_lower (by unfold e;omega) 2⟩
    have h₅ := top_dvd hp hp₀ hu hj
    have h₆ : v.Coprime H := by
      refine Nat.Coprime.of_dvd_left h₅ ?_
      rw [Nat.coprime_comm]
      exact Nat.Coprime.of_dvd_left (dvd_mul_left (scale p) (a p)) (by simp)
    exact h₆.dvd_of_dvd_mul_right h'
  · have h₅ := Nat.le_mul_of_pos_right p (by omega : 0<j)
    have := increasing (show p-1<p*j+j by omega)
    omega
  exact .inr h

theorem coprime_short {p j : ℕ} (hp : p.Prime) (hp₀ : 3≤p)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (hw : a (p*(p-1))+a p=a (p^2))
    (hc : (mult 2 j).Coprime (scale p+1)) :
    ∃ n, p*j<n ∧ n≤p*j+j ∧ a j^2<scale p*(a n-a (n-1)) ∧
      a j^2<scale p*M n ∧ a n≤mult 2 (p*j+j)*M n := by
  rcases short hp hp₀ hu hj hw with ⟨_,h,h'⟩|⟨n,hn,hn',_,h₁,h₂,h₃,_⟩
  · rw [hc.gcd_eq_one] at h
    have := Nat.eq_one_of_dvd_one h
    omega
  exact ⟨n,hn,hn',h₁,h₂,h₃⟩

#print axioms short
#print axioms coprime_short
end A211384Prong
