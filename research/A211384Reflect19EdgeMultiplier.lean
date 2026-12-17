import A211384Reflect19EdgeRow

/-!
# A bound for the earlier greedy multiplier with an unrestricted cofactor

Let 2d−1=pq, with p prime and q−1 | p−1. In the exceptional case,
write g=gcd(a(p),a(q)), b=a(2d−1)/lcm(a(p),a(q)), G=a(q)−a(q−1).
Then 3g+a(q−1) ≤ 3bG. This bounds a(q)/M(q) by 3b−2 even for
composite q. In particular b=1 forces a(q)=M(q).
-/

namespace A211384Reflect19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Edge
set_option maxHeartbeats 2500000

variable {n p q x b m X Y Z U G K T r l d : ℕ}


variable {H J W V s t : ℕ}

theorem edge_alignment (hd : 3≤d) (hu : Bad (2*d)) (hv : mult 2 d=2)
    (ha : a d=2*a (d-1)+1)
    (hp : p.Prime) (he : 2*d-1=p*q) (hq : 3≤q)
    (h₁ : q-1∣p-1)
    (hb : a (2*d-1)=(a p).lcm (a q)*b) :
    let g := (a p).gcd (a q)
    let G := a q-a (q-1)
    3*g+a (q-1)≤3*b*G := by
  intro g G
  have h₀ := edge_row_bound hd hu hv ha hp he hq h₁
  have h₂ := (edge_row hd hu hv ha hp he h₁ dvd_rfl).1
  have h₃ := Nat.gcd_mul_lcm (a p) (a q)
  have h₄ : g*mult q p=b*a q := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ hp.pos)
    unfold g
    rw [mul_assoc,←mult_eq,mul_comm q,←he,hb,←mul_assoc,h₃]
    ring
  have h₅ := increasing (show q-1<q by omega)
  have h₈ := increasing.monotone (show 2≤q-1 by omega)
  have h₉ : 3≤a (q-1) := (by decide : 3≤a 2).trans h₈
  have h₁₀ : 0<g := Nat.gcd_pos_of_pos_left _ (pos _ hp.pos)
  have h₁₁ : 0<G := Nat.sub_pos_of_lt h₅
  have h₁₂ : a (q-1)+G=a q := Nat.add_sub_of_le h₅.le
  have h₁₃ : 3*a q<4*G*a (q-1) := by
    rcases (show a (q-1)=3 ∨ 4≤a (q-1) by omega) with h|h
    · have hq' : 3<q := by
        by_contra! h
        have hq'' : q=3 := by omega
        have := (show 4∣a 3 by decide).trans (term_dvd (show 3∣2*d-1 by
          rw [he,hq''];exact dvd_mul_left ..))
        have hh := (exact_before hd hu hv ha).2.2.2.2
        omega
      have := increasing.monotone (show 3≤q-1 by omega)
      have : 4≤a (q-1) := (by decide : 4≤a 3).trans this
      omega
    nlinarith only [h,h₁₁,h₁₂]
  have h₁₄ : 0<b := Nat.pos_of_mul_pos_right
    (show 0<b*a q by rw [←h₄];exact Nat.mul_pos h₁₀ ((show 0<q by omega).trans_le (mult_lower hp.pos q)))
  have h₁₅ : g<b*G := by
    apply Nat.lt_of_mul_lt_mul_right (a:=3*mult q p)
    have hh : 3*a q<G*(3*mult q p) := by
      have hh := Nat.mul_lt_mul_of_pos_left h₀ h₁₁
      nlinarith only [hh,h₁₃]
    rw [mul_left_comm g 3,h₄,mul_assoc b,mul_left_comm 3]
    exact Nat.mul_lt_mul_of_pos_left hh h₁₄
  have h₁₆ := dvd_mul_of_dvd_right h₂ g
  rw [←mul_assoc,mul_comm g 3,mul_assoc 3,Nat.mul_sub,mul_one,h₄] at h₁₆
  have h₁₇ := Nat.dvd_sub h₁₆ (dvd_mul_left (a (q-1)) (3*b))
  have h₁₈ : b*(a (q-1)+G)=b*a (q-1)+b*G := mul_add ..
  rw [h₁₂] at h₁₈
  rw [show 3*(b*a q-g)-3*b*a (q-1)=3*b*G-3*g by rw [mul_assoc,mul_assoc];omega] at h₁₇
  rw [mul_assoc] at h₁₇ ⊢
  have := Nat.le_of_dvd (show 0<3*(b*G)-3*g by omega) h₁₇
  omega


theorem multiplier_limit (hd : 3≤d) (hu : Bad (2*d)) (hv : mult 2 d=2)
    (ha : a d=2*a (d-1)+1)
    (hp : p.Prime) (he : 2*d-1=p*q) (hq : 3≤q)
    (h₁ : q-1∣p-1)
    (hb : a (2*d-1)=(a p).lcm (a q)*b)
    (ht : a q=M q*t) :
    t+2≤3*b ∧ (b=1 → a q=M q) := by
  have h₀ := edge_alignment hd hu hv ha hp he hq h₁ hb
  have h₂ := greedy _ hq
  have h₃ := Nat.gcd_pos_of_pos_left (a q) (pos _ hp.pos)
  have h₄ := (exact_before hd hu hv ha).2.2.2.2.2.2
  have h₅ : t∣a (2*d-1) := (show t∣a q by rw [ht];exact dvd_mul_left ..).trans
    (term_dvd (by rw [he];exact dvd_mul_left ..))
  have h₇ : ¬2∣t := fun h => absurd (Nat.eq_one_of_dvd_coprimes h₄
    (h.trans h₅) (show 2∣6 by decide)) (by decide)
  have h₈ : ¬3∣t := fun h => absurd (Nat.eq_one_of_dvd_coprimes h₄
    (h.trans h₅) (show 3∣6 by decide)) (by decide)
  have h₉ : ¬2∣b := fun h => absurd (Nat.eq_one_of_dvd_coprimes h₄
    (h.trans (by rw [hb];exact dvd_mul_left ..)) (show 2∣6 by decide)) (by decide)
  have h₁₀ := Nat.mul_le_mul_left (3*b) h₂
  have h₁₁ : t+2≤3*b := by
    by_contra! hh
    have : 3*b+1≤t := by omega
    have h := Nat.mul_le_mul_left (M q) this
    rw [mul_add,mul_one,mul_comm (M q) (3*b),←ht] at h
    dsimp only at h₀
    omega
  exact ⟨h₁₁,fun hh => by rw [ht,show t=1 by omega,mul_one]⟩

end A211384Reflect19
#print axioms A211384Reflect19.edge_alignment
#print axioms A211384Reflect19.multiplier_limit
