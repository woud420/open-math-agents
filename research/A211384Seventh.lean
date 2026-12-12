import A211384Successor

/-!
# A seventh-power estimate on the jump at p+1

Set X = a(p), D = a(p+1) − X and G = gcd(X,D). The quotient m
in m(X+D) = G(D²−1) is integral. Both G³ and X are powers of two.
The smaller divides mD+G, which gives a second lower bound on D.
-/

namespace A211384Seventh
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

private theorem quotient {X D : ℕ} (hX : 0 < X) (hD : 1 < D)
    (hd : X+D ∣ D*(D^2-1)) :
    let G := X.gcd D
    ∃ m : ℕ, 0 < m ∧ m*(X+D) = G*(D^2-1) := by
  let G := X.gcd D
  have hg : 0 < G := Nat.gcd_pos_of_pos_left _ hX
  have h₁ : X+D ∣ X*(D^2-1) := by
    apply (Nat.dvd_add_left hd).mp
    rw [← add_mul]
    exact dvd_mul_right ..
  have h₂ := Nat.dvd_gcd h₁ hd
  rw [Nat.gcd_mul_right] at h₂
  obtain ⟨m,hm⟩ := h₂
  refine ⟨m,?_,by rw [mul_comm,← hm]⟩
  have h := Nat.mul_pos hg (Nat.sub_pos_of_lt (one_lt_pow₀ hD (by decide : 2 ≠ 0)))
  unfold G at h
  rw [hm] at h
  exact Nat.pos_of_mul_pos_left h

private theorem compare {X D G m C : ℕ} (hg : 0 < G) (hd : G ∣ D)
    (hm : m*(X+D) = G*(D^2-1)) (hD : 1 < D)
    (hc : C ∣ X) (hc' : C ∣ G^3) :
    C*X < G*(D^3+X) := by
  have hd' : C ∣ G*D^2 := by
    rw [pow_succ'] at hc'
    exact hc'.trans (mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd hd _))
  rw [mul_add,Nat.mul_sub,mul_one] at hm
  have hpos : G ≤ G*D^2 := Nat.le_mul_of_pos_right _ (by positivity)
  have he : m*X + (m*D+G) = G*D^2 := by omega
  have h : C ∣ m*D+G := (Nat.dvd_add_right (dvd_mul_of_dvd_right hc m)).mp (he.symm ▸ hd')
  have hle := Nat.le_of_dvd (show 0 < m*D+G by omega) h
  have hl : m*X < G*D^2 := by omega
  calc
    _ ≤ (m*D+G)*X := Nat.mul_le_mul_right X hle
    _ = m*X*D+G*X := by ring
    _ < G*D^2*D+G*X := Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hl (by omega)) _
    _ = G*(D^3+X) := by ring

theorem bound {t X D : ℕ} (ht : X=2^t) (hD : 1 < D)
    (hd : X+D ∣ D*(D^2-1)) : X^3 < 2*D^7 := by
  let G := X.gcd D
  have hX : 0 < X := ht ▸ by positivity
  have hg : 0 < G := Nat.gcd_pos_of_pos_left _ hX
  have hgd : G ∣ D := Nat.gcd_dvd_right ..
  have hgx : G ∣ X := Nat.gcd_dvd_left ..
  obtain ⟨m,hm,he⟩ := quotient hX hD hd
  change m*(X+D) = G*(D^2-1) at he
  have hx : X < G*D^2 := by
    have h := Nat.le_mul_of_pos_left (X+D) hm
    rw [he,Nat.mul_sub,mul_one] at h
    omega
  have hdc := Nat.le_of_dvd (Nat.mul_pos (show 0 < D by omega)
    (Nat.sub_pos_of_lt (one_lt_pow₀ hD (by decide : 2 ≠ 0)))) hd
  rw [Nat.mul_sub,mul_one,← pow_succ'] at hdc
  change X+D ≤ D^3-D at hdc
  have hd3 : D^3+X < 2*D^3 := by omega
  rw [ht] at hgx
  obtain ⟨s,_,hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hgx
  change G = 2^s at hs
  rcases le_total (s*3) t with ht3|ht3
  · have hc : G^3 ∣ X := by rw [hs,ht,← pow_mul]; exact pow_dvd_pow 2 ht3
    have h := compare hg hgd he hD hc dvd_rfl
    have h₁ : G^2*X < 2*D^3 := by
      apply Nat.lt_of_mul_lt_mul_left (a:=G)
      rw [← mul_assoc,← pow_succ']
      exact h.trans (Nat.mul_lt_mul_of_pos_left hd3 hg)
    calc
      X^3 = X^2*X := by ring
      _ ≤ (G*D^2)^2*X := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx.le _)
      _ = G^2*X*D^4 := by ring
      _ < 2*D^3*D^4 := Nat.mul_lt_mul_of_pos_right h₁ (by positivity)
      _ = 2*D^7 := by ring
  · have hc : X ∣ G^3 := by rw [ht,hs,← pow_mul]; exact pow_dvd_pow 2 ht3
    have h := compare hg hgd he hD dvd_rfl hc
    have h₁ := Nat.le_of_dvd (show 0 < D by omega) hgd
    calc
      X^3 = X*X*X := by ring
      _ < G*(D^3+X)*X := Nat.mul_lt_mul_of_pos_right h hX
      _ ≤ D*(2*D^3)*D^3 := Nat.mul_le_mul (Nat.mul_le_mul h₁ hd3.le) (by omega)
      _ = 2*D^7 := by ring

theorem jump {p t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ht : a p=2^t)
    (hv : IsPrimePow (a (3*p^2))) (hsmall : a (3*p^2)≤8*(a p)^3) :
    (a p)^3 < 2*(a (p+1) - a p)^7 ∧
    (a p)^3 < 2*(A211384Research.modulus (p+1))^7 := by
  obtain ⟨h₁,_,h₂,h₃,_⟩ := A211384Successor.jump hp hp5 ht hv hsmall
  have hd := A211384Prefix.increasing (show p < p+1 by omega)
  have h : (a p)^3 < 2*(a (p+1) - a p)^7 := by
    apply bound ht (by omega)
    rwa [Nat.add_sub_of_le hd.le]
  have hu := A211384Research.step_bound (p+1) (by omega)
  rw [Nat.add_sub_cancel] at hu
  exact ⟨h,h.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))⟩

end A211384Seventh
