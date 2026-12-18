import A211384Reflect19Comparable
import A211384TenthSample

/-!
# A macroscopic interval of large doubling quotients

When q≤3p/2 and q≥2^127, the doubling quotient is at least 39
throughout [(q−1)/2, 51q/100] at a semiprime jump just before
a unit step. No hypothesis on prior counterexamples is needed.
-/

namespace A211384Reflect19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Edge
set_option maxHeartbeats 2500000

variable {n p q x b m X Y Z U G K T r l d : ℕ}


variable {i t y : ℕ}

theorem half_window (hn : 4≤n) (hu : a n=a (n-1)+1) (h₆ : 6∣a n)
    (hj : 5*a (n-2)<4*a (n-1))
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q) (ho : p≤q)
    (ht : q<t) (ht' : t.Prime) (hz : t*t≤2*(p*q))
    (hi : q-1≤2*i) (hi' : 2*i<t) : 39≤ mult 2 i := by
  have h₀ := hq.two_le
  have h₁ := ht'.eq_two_or_odd.resolve_left (by omega)
  have h₂ : 2*((t-1)/2)=t-1 := by omega
  have h₃ : (t-1)/2∣t-1 := ⟨2,by omega⟩
  have h₄ : (t-1)/2*t≤n-2 := by
    have h := Nat.mul_lt_mul_of_pos_right (show 2*((t-1)/2)<t by omega) ht'.pos
    rw [mul_assoc] at h;omega
  exact through_half hn hu h₆ hj hp hq he ho ht.le ht' h₃ (by omega)
    h₄ (by omega) hi

theorem broad_window (hn : 4≤n) (hu : a n=a (n-1)+1) (h₆ : 6∣a n)
    (hj : 5*a (n-2)<4*a (n-1))
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q) (ho : p≤q)
    (hs : 2^127≤q) (hy : q≤y) (hy' : 50*y^2≤81*(p*q)) :
    ∀ i, q-1≤2*i → 2*i≤y+200000 → 39≤ mult 2 i := by
  obtain ⟨f,hf⟩ := A211384Tenth.many (hs.trans hy)
  have h₀ : ∀ j : Fin 100001, y+2*j.val<f j := by
    intro j
    obtain ⟨j,hj⟩ := j
    induction j with
    | zero => simpa using (hf ⟨0,hj⟩).2.1
    | succ j ih =>
      let l : Fin 100001 := ⟨j,by omega⟩
      let r : Fin 100001 := ⟨j+1,hj⟩
      have hh := (hf r).1.eq_two_or_odd.resolve_left (by
        have := (hf r).2.1;have := hq.two_le;omega)
      have hh' := (hf l).1.eq_two_or_odd.resolve_left (by
        have := (hf l).2.1;have := hq.two_le;omega)
      have := f.strictMono (show l<r by simp [l,r])
      have h : y+2*j<f l := ih l.isLt
      change y+2*(j+1)<f r
      omega
  let j : Fin 100001 := ⟨100000,by decide⟩
  have h₁ := h₀ j
  change y+2*100000<f j at h₁
  have h₂ := Nat.pow_le_pow_left (hf j).2.2.le 2
  rw [mul_pow,mul_pow] at h₂
  have h₃ : f j*f j≤2*(p*q) := by rw [←sq];norm_num at h₂;omega
  intro i hi hi'
  exact half_window hn hu h₆ hj hp hq he ho (hy.trans_lt (hf j).2.1) (hf j).1 h₃ hi (by omega)

theorem comparable_window (hn : 4≤n) (hu : a n=a (n-1)+1) (h₆ : 6∣a n)
    (hj : 5*a (n-2)<4*a (n-1))
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q) (ho : p≤q)
    (hs : 2^127≤q) (hh : 2*q≤3*p) :
    ∀ i, q-1≤2*i → 100*i≤51*q → 39≤ mult 2 i := by
  intro i hi hi'
  apply broad_window hn hu h₆ hj hp hq he ho hs (show q≤51*q/50 by omega) _ i hi (by omega)
  have h₀ := Nat.mul_le_mul_right q hh
  have h₁ := Nat.pow_le_pow_left (show 50*(51*q/50)≤51*q by omega) 2
  rw [mul_pow,mul_pow] at h₁
  nlinarith only [h₀,h₁,Nat.zero_le (q*q)]

end A211384Reflect19
#print axioms A211384Reflect19.half_window
#print axioms A211384Reflect19.broad_window
#print axioms A211384Reflect19.comparable_window
