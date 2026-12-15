import A211384DilationExchange

/-!
# A strict quotient test using only the first half of the terms
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {x y u v i j P n m d H b t z : ℕ}

private theorem factor_choice (h : FirstBelow u v P) (hp : 1<P) :
    ∃ m d, u=m*d ∧ 2≤d ∧ ((m.Prime ∧ 3≤m) ∨ m=4) := by
  obtain ⟨hu,hc⟩ := (h.threshold.dropAt hp).composite
  by_cases h₀ : ∃ p : ℕ, p.Prime ∧ p∣u ∧ p≠2
  · obtain ⟨p,hp,⟨d,hd⟩,he⟩ := h₀
    have hd' : 0<d := Nat.pos_of_mul_pos_left (hd ▸ h.left)
    have hd₁ : d≠1 := by
      rintro rfl
      rw [mul_one] at hd
      exact hc (hd.symm ▸ hp)
    have := hp.two_le
    exact ⟨p,d,hd,by omega,.inl ⟨hp,by omega⟩⟩
  have h₁ : u=2^u.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro p hp' hd
    exact of_not_not fun hn => h₀ ⟨p,hp',hd,hn⟩
  have h₂ : u≠4 := by
    intro h₂
    have hh := (h.threshold.retains (show u=2*2 by omega) (by decide)).1
    exact (show ¬3≤mult 2 2 by decide) hh
  generalize u.primeFactorsList.length=k at h₁
  obtain ⟨e,he⟩ : ∃ e, k=e+3 := by
    have h₃ : 3≤k := by
      by_contra! hh
      interval_cases k <;> norm_num at h₁ <;> omega
    exact ⟨k-3,by omega⟩
  rw [he,pow_add] at h₁
  exact ⟨4,2*2^e,by rw [h₁];ring, Nat.le_mul_of_pos_right _ (by positivity),.inr rfl⟩

def SeparatedDrop (n : ℕ) : Prop :=
  ∃ m d v : ℕ, ((m.Prime ∧ 3≤m) ∨ m=4) ∧ 2≤d ∧ m*d≤v ∧ m*d*v<n ∧
    mult m v < mult m d ∧ mult d v < mult d m

theorem FirstBelow.sharp (h : FirstBelow u v P) (hp : 1<P) (hn : u*v<n) :
    SeparatedDrop n := by
  obtain ⟨m,d,hm,hd,hh⟩ := factor_choice h hp
  have h₀ : 2≤m := by rcases hh with h'|h' <;> omega
  exact ⟨m,d,v,hh,hd,hm ▸ h.order,hm ▸ hn,h.exchange hm h₀,
    h.exchange (hm.trans (mul_comm ..)) hd⟩

theorem LightPair.sharp (h : LightPair x y) (hn : x*y≤n) : SeparatedDrop n := by
  obtain ⟨i,j,hi,hj,hh⟩ := h.threshold
  obtain ⟨u,v,hl,h₀⟩ := hh.toBelow.first_product
  exact h₀.sharp h.jump (hl.trans_lt ((Nat.mul_lt_mul_of_pos_right hi hh.right).trans_le
    ((Nat.mul_le_mul_left _ hj.le).trans hn)))

theorem sharp_descent (hu : Bad n) (hx : 2≤x) (hy : 26≤y) (hc : ¬y.Prime)
    (ht : t<x) (hz : z<y) (hxy : x*y≤n)
    (ha : a n=(a x).lcm (a y)*H)
    (hb : b∣a (n-1)) (h₁ : b∣a t) (h₂ : b∣a z)
    (hs : (a x-a t)*(a y-a z)*H<(a x).gcd (a y)+b)
    (hcheck : ¬SeparatedDrop n) :
    Bad y ∧ Earlier n := by
  rcases corner_drop hu hx hy hc ht hz hxy ha hb h₁ h₂ hs with h|⟨hp,i,j,hi,hj,hh,_⟩
  · exact h
  obtain ⟨u,v,hl,h₀⟩ := hh.toBelow.first_product
  exact (hcheck (h₀.sharp hp (hl.trans_lt ((Nat.mul_lt_mul_of_pos_right hi hh.right).trans_le
    ((Nat.mul_le_mul_left _ hj.le).trans hxy))))).elim

end A211384Global
#print axioms A211384Global.FirstBelow.sharp
#print axioms A211384Global.LightPair.sharp
#print axioms A211384Global.sharp_descent
