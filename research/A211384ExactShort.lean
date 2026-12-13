import A211384ExactLattice

/-!
# A lower bound on the short-interval multiplier from j p + 1

Write p−1 = i j, a(jp) = kX, Y = a(p−1), X = Y+1. Suppose the unit
step at p² has a(p(p−1)) = HXY and a(p²−1) = HXY + Y. Put
D = a(jp+1)−a(jp). Either H D > k², or H D < k and k ∣ (Y/a(i)) H D.
If jp+1 is prime, this forces k ∣ (Y/a(i)) H whenever H ≤ k².
-/

namespace A211384ExactShort
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 1800000

private theorem arithmetic {X Y k h r Z D V v H : ℕ}
    (hx : X = Y+1) (hy : 0 < Y) (hk : 0 < k) (hH : 0 < H)
    (hr : Y*H = k*r) (hh : Y = Z*h) (hz : 0 < Z)
    (hd : 0 < D) (hs : H*D ≤ k^2)
    (hv : V = (k*X+D)*v)
    (hl : Y*H*X < V) (hu : V < Y*H*X+Y) (hdiv : Z ∣ V) :
    V = Y*H*X+r*D ∧ H*D < k ∧ k ∣ h*(H*D) := by
  have hr₀ : 0 < r := Nat.pos_of_mul_pos_left (hr ▸ Nat.mul_pos hy hH : 0 < k*r)
  have he : Y*H*X = k*X*r := by rw [hr]; ring
  have h₁ : v ≤ r := by
    by_contra! hn
    have h₀ := Nat.mul_le_mul_left (k*X) (show r+1 ≤ v by omega)
    rw [mul_add,mul_one,← he] at h₀
    have h₂ := Nat.mul_le_mul_right v (show k*X ≤ k*X+D by omega)
    have h₃ := Nat.le_mul_of_pos_left X hk
    omega
  have h₂ : r ≤ v := by
    by_contra! hn
    have h₀ := Nat.mul_le_mul_left (k*X) (show v+1 ≤ r by omega)
    rw [mul_add,mul_one,← he] at h₀
    have h₃ := Nat.mul_le_mul hs h₁
    have h₄ : D*v ≤ k*Y := by
      apply Nat.le_of_mul_le_mul_left _ hH
      calc H*(D*v) = H*D*v := by ring
           _ ≤ k^2*r := h₃
           _ = k*(k*r) := by ring
           _ = H*(k*Y) := by rw [← hr]; ring
    have h₅ := Nat.mul_le_mul_left k (show Y ≤ X by omega)
    rw [add_mul] at hv
    omega
  have hv' : V = Y*H*X+r*D := by
    rw [hv,add_mul,le_antisymm h₁ h₂,← he,mul_comm D]
  have h₃ : H*D < k := by
    apply Nat.lt_of_mul_lt_mul_left (a:=r)
    calc r*(H*D) = r*D*H := by ring
         _ < Y*H := Nat.mul_lt_mul_of_pos_right (by omega) hH
         _ = r*k := by rw [hr,mul_comm k]
  refine ⟨hv',h₃,?_⟩
  have hdiv' : Z ∣ r*D := by
    rw [hv'] at hdiv
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (show Z ∣ Y from ⟨h,hh⟩) H) X)).mp hdiv
  obtain ⟨z,hz'⟩ := hdiv'
  refine ⟨z, Nat.eq_of_mul_eq_mul_left hz ?_⟩
  rw [← mul_assoc,← hh,← mul_assoc,hr,mul_assoc,hz',mul_left_comm]

theorem gap {p i j k H : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hij : p-1 = i*j) (hj : 2 ≤ j) (hH : 0 < H)
    (hl : a (p*(p-1)) = a (p-1)*H*a p)
    (hu : a (p^2-1) = a (p-1)*H*a p + a (p-1))
    (hk : a (j*p) = k*a p)
    (hs : H*(a (j*p+1)-a (j*p)) ≤ k^2) :
    let D := a (j*p+1)-a (j*p)
    H*D < k ∧ k ∣ (a (p-1)/a i)*(H*D) := by
  have hi := Nat.pos_of_mul_pos_right (show 0 < i*j by omega)
  have hy := positive (p-1) (by omega)
  have hk₀ := Nat.pos_of_mul_pos_right
    (show 0 < k*a p by rw [← hk]; exact positive _ (Nat.mul_pos (by omega) hp.pos))
  have h₁ : a (i*(j*p)) = a (p-1)*H*a p := by
    rw [← mul_assoc,← hij,mul_comm (p-1),hl]
  have h₂ : a (i*(j*p+j)) = a (p-1)*H*a p + a (p-1) := by
    have hb : i*(j*p+j) = p^2-1 := by
      rw [mul_add,←mul_assoc,← hij,Nat.sub_mul,one_mul,sq]
      have := Nat.le_mul_of_pos_left p hp.pos
      omega
    rw [hb,hu]
  have hdk : k ∣ a (p-1)*H := by
    have hd := term_dvd (dvd_mul_left (j*p) i)
    rw [h₁,hk] at hd
    exact Nat.dvd_of_mul_dvd_mul_right (positive _ hp.pos) hd
  have hdi := term_dvd (show i ∣ p-1 from ⟨j,hij⟩)
  have h₃ := increasing (show j*p < j*p+1 by omega)
  have h₄ := increasing (Nat.mul_lt_mul_of_pos_left (show j*p < j*p+1 by omega) hi)
  have h₅ := increasing (Nat.mul_lt_mul_of_pos_left (show j*p+1 < j*p+j by omega) hi)
  obtain ⟨v,hv⟩ := term_dvd (dvd_mul_left (j*p+1) i)
  have hv' : a (i*(j*p+1)) = (k*a p + (a (j*p+1)-a (j*p)))*v := by
    rw [show k*a p + (a (j*p+1)-a (j*p)) = a (j*p+1) by omega]
    exact hv
  exact (arithmetic (OMA.A211384.prime_increment p hp3 hp) hy hk₀ hH
    (Nat.mul_div_cancel' hdk).symm (Nat.mul_div_cancel' hdi).symm
    (positive _ hi) (Nat.sub_pos_of_lt h₃) hs hv' (h₁ ▸ h₄) (h₂ ▸ h₅)
    (term_dvd (dvd_mul_right ..))).2

theorem prime {p i j k H : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hij : p-1 = i*j) (hj : 2 ≤ j) (hH : 0 < H)
    (hl : a (p*(p-1)) = a (p-1)*H*a p)
    (hu : a (p^2-1) = a (p-1)*H*a p + a (p-1))
    (hk : a (j*p) = k*a p) (ht : (j*p+1).Prime) :
    k^2 < H ∨ (H < k ∧ k ∣ (a (p-1)/a i)*H) := by
  have h₀ := Nat.le_mul_of_pos_left p (show 0 < j by omega)
  have h₁ := OMA.A211384.prime_increment _ (by omega) ht
  rw [Nat.add_sub_cancel] at h₁
  have h₂ : a (j*p+1)-a (j*p) = 1 := by omega
  rcases lt_or_ge (k^2) H with h|h
  · exact Or.inl h
  have h₃ := gap hp hp3 hij hj hH hl hu hk (by rw [h₂,mul_one]; exact h)
  right
  simpa only [h₂,mul_one] using h₃

end A211384ExactShort
