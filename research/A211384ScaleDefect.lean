import A211384ScaleDensity

/-!
# The first failure of the lower product bound needs a large increment

Fix an odd prime p. If d<p is minimal with a(dp)<a(d)a(p),
set K=a(d), G=a(d)−a(d−1), u=K−a(dp)/a(p) and
b=K−a(d(p−1))/a(p−1). Then 1≤u<b≤G−1 and K divides u b.
Any prime power dividing K divides u or b, hence is at most G−1.
In particular K≤(G−1)(G−2). Neither a bad index nor any alignment
assumption is needed.
-/

namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

variable {d p q j : ℕ}

theorem defect_dvd (hp : 3≤p) (hp' : p.Prime) (d : ℕ) :
    a d∣(a d-mult d p)*(a d-mult d (p-1)) := by
  have h₀ : a d∣mult d p*mult d (p-1) := by
    rw [←row_identity hp hp']
    exact dvd_mul_left ..
  rw [Nat.sub_mul,Nat.mul_sub (mult d p)]
  exact Nat.dvd_sub (dvd_mul_right ..) (Nat.dvd_sub (dvd_mul_left ..) h₀)

theorem first_defect (hd : 2≤d) (hp : 3≤p) (hp' : p.Prime) (hl : d<p)
    (hs : mult d p < a d) (ha : a (d-1)≤mult (d-1) p) :
    let u := a d-mult d p
    let b := a d-mult d (p-1)
    let G := a d-a (d-1)
    0<u ∧ u<b ∧ b+1≤G ∧ a d∣u*b ∧ a d ≤ (G-2)*(G-1) := by
  intro u b G
  have h₀ := product_step hd hp hp' hl hs
  have h₁ := predecessor_order hd hl.le
  have h₂ : 0<u ∧ u<b ∧ b+1≤G := by unfold u b G;omega
  have h₃ : a d∣u*b := defect_dvd hp hp' _
  have h₄ := Nat.le_of_dvd (Nat.mul_pos h₂.1 (h₂.1.trans h₂.2.1)) h₃
  exact ⟨h₂.1,h₂.2.1,h₂.2.2,h₃,h₄.trans (Nat.mul_le_mul (by omega) (by omega))⟩

theorem first_power (hd : 2≤d) (hp : 3≤p) (hp' : p.Prime) (hl : d<p)
    (hs : mult d p < a d) (ha : a (d-1)≤mult (d-1) p)
    (hq : q.Prime) (hj : q^j ∣ a d) :
    q^j+1≤a d-a (d-1) := by
  obtain ⟨h₀,h₁,h₂,_⟩ := first_defect hd hp hp' hl hs ha
  have hx : q^j∣mult d p*a p := by
    rw [←mult_eq];exact hj.trans (term_dvd (dvd_mul_right ..))
  have hz : q^j∣mult d (p-1)*a (p-1) := by
    rw [←mult_eq];exact hj.trans (term_dvd (dvd_mul_right ..))
  by_cases h : q∣a p
  · have h₃ : ¬q∣a (p-1) := by
      intro h'
      have h₄ := Nat.dvd_sub h h'
      rw [OMA.A211384.prime_increment _ hp hp',Nat.add_sub_cancel_left] at h₄
      exact hq.not_dvd_one h₄
    have h₄ := ((hq.coprime_iff_not_dvd.mpr h₃).pow_left j).dvd_of_dvd_mul_right hz
    have := Nat.le_of_dvd (h₀.trans h₁) (Nat.dvd_sub hj h₄)
    omega
  have h₃ := ((hq.coprime_iff_not_dvd.mpr h).pow_left j).dvd_of_dvd_mul_right hx
  have := Nat.le_of_dvd h₀ (Nat.dvd_sub hj h₃)
  omega

theorem defect_source (hd : 0<d) (hp : 3≤p) (hp' : p.Prime) (hl : d<p)
    (hs : mult d p < a d) :
    ∃ i, 2 ≤ i ∧ i≤d ∧ mult i p<a i ∧ a (i-1)≤mult (i-1) p ∧
      a i ≤ (M i-2)*(M i-1) ∧
      ∀ q j, q.Prime → q^j∣a i → q^j+1≤M i := by
  have h : ∃ i, 0 < i ∧ mult i p<a i := ⟨d,hd,hs⟩
  let i := Nat.find h
  obtain ⟨hi,hi'⟩ := Nat.find_spec h
  change 0 < i at hi
  change mult i p<a i at hi'
  have h₀ : i≤d := Nat.find_min' h ⟨hd,hs⟩
  have h₁ : 3 ≤ i := by
    by_contra! h'
    interval_cases i
    · have := mult_lower hp'.pos 1
      rw [show a 1=1 by decide] at hi'
      omega
    · have h₂ := product_step (by decide : 2≤2) hp hp' (by omega)
        (by simpa using hi')
      have h₃ := mult_lower (by omega : 0<p-1) 2
      rw [show a 2=3 by decide] at hi'
      omega
  have h₂ : a (i-1)≤mult (i-1) p := by
    by_contra! h'
    exact Nat.find_min h (show i-1 < i by omega) ⟨by omega,h'⟩
  obtain ⟨_,_,_,_,h₃⟩ := first_defect (by omega : 2 ≤ i) hp hp' (by omega) hi' h₂
  have h₄ := greedy i h₁
  refine ⟨i,by omega,h₀,hi',h₂,h₃.trans (Nat.mul_le_mul (by omega) (by omega)),?_⟩
  intro q j hq hj
  exact (first_power (by omega) hp hp' (by omega) hi' h₂ hq hj).trans h₄

end A211384Global
#print axioms A211384Global.defect_source
