import A211384Joint

/-!
# A quotient rule at nearby primes without square equality

Write X = a(p) and a(p²) = X(H(X−1)+1). At a short interval, the
distance from a(p²) to a(p²−s²) is positive and smaller than X.
For p+s prime put V = a(p+s). If 2H(V−X) ≤ X, the two consecutive
quotients at the square offsets s² and (s−1)² differ by exactly H.
When p+2 is prime this also determines the quotient modulo four.
-/

namespace A211384QuotientDrop
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 1400000

private theorem drop {X V H A B C k u : ℕ} (hx : 2 ≤ X) (hV : X < V)
    (hH : 0 < H) (hA : A = X*(H*(X-1)+1))
    (hB : B = (V-1)*k) (hC : C = V*u)
    (hl : A < C+X) (hm : C < B) (hu : B < A)
    (hs : 2*H*(V-X) ≤ X) :
    k=u+H := by
  have ht : V-1+1=V := by omega
  have he : A+X*H = X*H*X+X := by
    rw [hA,mul_add,mul_one,← mul_assoc, Nat.mul_sub,mul_one]
    have := Nat.le_mul_of_pos_right (X*H) (by omega : 0 < X)
    omega
  have hlt : B < V*(H*(V-1)) := by
    have h₁ : X ≤ V-1 := by omega
    have h₂ : H*X ≤ H*(V-1) := Nat.mul_le_mul_left H h₁
    have h₃ : X ≤ X*H := Nat.le_mul_of_pos_right _ hH
    have h₄ : X*(H*X) ≤ V*(H*X) := Nat.mul_le_mul_right _ hV.le
    have h₅ := Nat.mul_le_mul_left V h₂
    rw [← mul_assoc] at h₄
    omega
  have hk : k < V*H := Nat.lt_of_mul_lt_mul_left
    (show (V-1)*k < (V-1)*(V*H) by
      rw [← hB,mul_comm (V-1),mul_assoc]
      exact hlt)
  have hc : (H-1)*(V-1)*V ≤ C := by
    have h₁ : H*(V-X)*(V+X-1) ≤ V*(V-1) := by
      calc
        _ ≤ H*(V-X)*(2*(V-1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2*H*(V-X)*(V-1) := by ring
        _ ≤ V*(V-1) := Nat.mul_le_mul_right _ (by omega)
    have h₂ : H*(V-X)*(V+X-1)+H*X*(X-1) = H*V*(V-1) := by
      obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ X by omega)
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hV.le
      simp only [Nat.add_sub_cancel_left,show 1+x+d+(1+x)-1 = 1+x+d+x by omega,
        show 1+x+d-1=x+d by omega]
      ring
    have h₃ : A = H*X*(X-1)+X := by rw [hA]; ring
    rw [mul_comm (H-1) (V-1),mul_assoc, mul_comm (V-1),Nat.sub_mul,one_mul,
      Nat.sub_mul]
    omega
  have hlower : (H-1)*(V-1) ≤ u := Nat.le_of_mul_le_mul_right
    (by rw [mul_comm u V,← hC]; exact hc) (by omega : 0 < V)
  have h₁ : u+H ≤ k := by
    by_contra! h
    have h₂ := Nat.mul_le_mul_left (V-1) (show k ≤ u+(H-1) by omega)
    rw [mul_add,mul_comm (V-1) (H-1),← hB,Nat.sub_mul,one_mul] at h₂
    have hvu := Nat.le_mul_of_pos_left u (show 0 < V by omega)
    omega
  have h₂ : k ≤ u+H := by
    by_contra! h
    have h₃ := Nat.mul_le_mul_left V (show u+H+1 ≤ k by omega)
    rw [mul_add,mul_add,mul_one,← hC] at h₃
    have h₄ : B+k = V*k := by rw [hB,← add_one_mul,ht]
    omega
  omega

theorem adjacent {p s H : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hH : 0 < H)
    (hA : a (p^2) = a p*(H*(a p-1)+1))
    (hshort : a (p^2) = a (p*(p-1))+a p)
    (hs : 2 ≤ s) (hs' : s^2 < p) (ht : (p+s).Prime)
    (hsize : 2*H*(a (p+s)-a p) ≤ a p) :
    ∃ u : ℕ, 0 < u ∧ a (p^2-s^2) = a (p+s)*u ∧
      a (p^2-(s-1)^2) = a (p+s-1)*(u+H) ∧ a (p-s) ∣ a (p+s)*u := by
  have hp2 : p ≤ p^2 := by nlinarith
  have hsp : s < p := by nlinarith
  have hs2 := Nat.pow_lt_pow_left (by omega : s-1 < s) (by decide : 2 ≠ 0)
  have hs0 : 0 < (s-1)^2 := pow_pos (by omega) _
  have hd : p+s ∣ p^2-s^2 := by
    rw [Nat.pow_two_sub_pow_two]
    exact dvd_mul_right ..
  have he : p+s-1 ∣ p^2-(s-1)^2 := by
    rw [Nat.pow_two_sub_pow_two,show p+s-1=p+(s-1) by omega]
    exact dvd_mul_right ..
  have hi := increasing (show p*(p-1) < p^2-s^2 by rw [Nat.mul_sub,mul_one,← sq]; omega)
  have hj := increasing (show p^2-s^2 < p^2-(s-1)^2 by omega)
  have hk := increasing (show p^2-(s-1)^2 < p^2 by omega)
  have hV := increasing (show p < p+s by omega)
  have hx := hp.two_le.trans (increasing.id_le p)
  obtain ⟨u,hu⟩ := term_dvd hd
  obtain ⟨k,hk'⟩ := term_dvd he
  have h₁ : a (p+s-1)=a (p+s)-1 := by
    rw [OMA.A211384.prime_increment _ (by omega) ht,Nat.add_sub_cancel]
  have h₂ := drop hx hV hH hA (h₁ ▸ hk' : a (p^2-(s-1)^2)=(a (p+s)-1)*k)
    hu (by omega) hj hk hsize
  have h₃ := Nat.pos_of_mul_pos_left (show 0 < a (p+s)*u by omega)
  exact ⟨u,h₃,hu,by rwa [← h₂],by rw [← hu]; apply term_dvd; rw [Nat.pow_two_sub_pow_two]; exact dvd_mul_left ..⟩

theorem twin {p H : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hH : 0 < H)
    (hA : a (p^2) = a p*(H*(a p-1)+1))
    (hshort : a (p^2) = a (p*(p-1))+a p)
    (ht : (p+2).Prime) (hsize : 2*H*(a (p+2)-a p) ≤ a p) :
    ∃ u : ℕ, 0 < u ∧ 4 ∣ u ∧ a (p^2-4) = a (p+2)*u ∧
      a (p^2-1) = a (p+1)*(u+H) := by
  obtain ⟨u,hu,h₁,h₂,hd⟩ := adjacent hp (by omega) hH hA hshort
    (by decide : 2 ≤ 2) (by omega) ht hsize
  norm_num only [show (2:ℕ)^2=4 by decide,show (2:ℕ)-1=1 by decide,one_pow,
    show p+2-1=p+1 by omega] at h₁ h₂
  have h₃ : 3 ∣ p+1 := by
    have ha : ¬ 3 ∣ p := fun h => by have := (Nat.dvd_prime hp).mp h; omega
    have hb : ¬ 3 ∣ p+2 := fun h => by have := (Nat.dvd_prime ht).mp h; omega
    omega
  have h₄ : 4 ∣ a (p-2) := (show 4 ∣ a 3 by decide).trans
    (term_dvd (by omega : 3 ∣ p-2))
  have h₅ : 4 ∣ a (p+1) := (show 4 ∣ a 3 by decide).trans (term_dvd h₃)
  have h₆ := OMA.A211384.prime_increment (p+2) (by omega) ht
  rw [show p+2-1=p+1 by omega] at h₆
  have hcop : (4:ℕ).Coprime (a (p+2)) := by
    rw [h₆]
    exact ((Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _))).of_dvd_left h₅
  exact ⟨u,hu,hcop.dvd_of_dvd_mul_left (h₄.trans hd),h₁,h₂⟩

end A211384QuotientDrop
