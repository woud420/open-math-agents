import A211384Edge18Seven
import A211384Low18Sixteen

/-!
# The simultaneous losses at both first crossings
-/
namespace A211384Edge18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 4800
variable {N n p q r d u v z m x y t k C H i B : ℕ}

variable (h : A211384Six18.window 0 15000)
include h

theorem front (hn : 7≤n) (hv : mult 2 n=2) (he : ¬Earlier (2*n)) :
    ∃ d, 2500000<d ∧ d≤n ∧ Failure 2 7 3 d ∧ mult 2 d=2 ∧
      TwoLoss 64 3 d ∧
      ((Failure 2 8 4 d ∧ a d=M d ∧ 2*a (d-1)<a d ∧ TwoLoss 81 4 d) ∨
        ∃ m, 2500000< m ∧ m<d ∧ Failure 2 8 4 m ∧ mult 2 m=3 ∧
          TwoLoss 16 4 m ∧ (TwoLoss 121 4 m ∨
            ∃ q : ℕ, q.Prime ∧ (m=16*q ∨ m=32*q ∨ m=49*q ∨ m=64*q ∨ m=81*q))) := by
  obtain ⟨d,hd,hf⟩ := failure (H:=7) (k:=2) (C:=3) hn (by omega)
  have h₀ := hf.start
  have h₁ := hf.low
  have h₂ := mult_lower (show 0<d by omega) 2
  have hvd : mult 2 d=2 := by omega
  have hd₀ := low_double h₀ hvd
  have hw := hf.prior (d-1) (by omega) (by omega)
  have he' : ¬Earlier (2*d) := fun ⟨i,hi,hb⟩ => he ⟨i,by omega,hb⟩
  have hj := joint64 (by omega) hvd hw he'
  refine ⟨d,hd₀,hd,hf,hvd,hf.both (by decide) hj,?_⟩
  obtain ⟨m,hm,hl⟩ := first_below (show 155≤d by omega) (by omega)
  have hm₀ := hl.large
  have h₃ : Failure 2 8 4 m := ⟨by omega,by have := hl.2.1;omega,fun _ hx hy => before_low hl hx hy⟩
  rcases hm.eq_or_lt with e|e
  · subst m
    have hx := h₃.floor (z:=d-1) (by omega) (by omega)
    have hy := increasing (show 2*(d-1)<2*d by omega)
    rw [mult_eq 2 d,hvd] at hy
    have hg := greedy d (by omega)
    rcases (drop_two (by omega) hvd hw).2.1 with hh|hh
    · exact .inl ⟨h₃,hh,by omega,h₃.both (by decide) (joint81 hl hvd he')⟩
    omega
  have h₄ := hf.prior m (by omega) e
  have h₅ := hl.2.1
  have hem : ¬Earlier (2*m) := fun ⟨i,hi,hb⟩ => he' ⟨i,by omega,hb⟩
  refine .inr ⟨m,hm₀,e,h₃,by omega,h₃.both (by decide) (enlarged h hl hem),?_⟩
  exact (joint121 h hl hem).imp_left (h₃.both (by decide))

theorem small_odd (hl : FirstLow d) (ho : ¬2∣d) (h₇ : ¬49∣d) (h₃ : ¬81∣d)
    (he : ¬Earlier (2*d)) : TwoLoss 121 4 d := by
  have hh := hl.large
  have hf : Failure 2 8 4 d := ⟨by omega,by have := hl.2.1;omega,fun _ hx hy => before_low hl hx hy⟩
  rcases joint121 h hl he with hs|⟨q,hq,h'⟩
  · exact hf.both (by decide) hs
  rcases h' with h'|h'|h'|h'|h' <;> omega

theorem odd_triple (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p≠q) (hpr : p≠r) (hqr : q≠r) (ho : ¬2∣p*q*r)
    (hl : FirstLow (p*q*r)) (he : ¬Earlier (2*(p*q*r))) :
    TwoLoss 121 4 (p*q*r) := by
  have aux {s : ℕ} (hs : s.Prime) : ¬s*s ∣ p*q*r := by
    intro hd
    have hv := hs.dvd_mul.mp ((dvd_mul_right s s).trans hd)
    have h₁ : ∀ {u : ℕ}, u.Prime → s∣u → s=u :=
      fun {u} hu hu' => (Nat.prime_dvd_prime_iff_eq hs hu).mp hu'
    rcases hv with hv|hv
    · rcases hs.dvd_mul.mp hv with hv|hv
      · rw [←h₁ hp hv,mul_assoc] at hd
        rcases hs.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left hs.pos hd) with hq'|hr'
        · exact hpq ((h₁ hp hv).symm.trans (h₁ hq hq'))
        · exact hpr ((h₁ hp hv).symm.trans (h₁ hr hr'))
      rw [mul_comm p q,←h₁ hq hv,mul_assoc] at hd
      rcases hs.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left hs.pos hd) with hp'|hr'
      · exact hpq ((h₁ hp hp').symm.trans (h₁ hq hv))
      · exact hqr ((h₁ hq hv).symm.trans (h₁ hr hr'))
    rw [mul_comm (p*q),←h₁ hr hv] at hd
    rcases hs.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left hs.pos hd) with hp'|hq'
    · exact hpr ((h₁ hp hp').symm.trans (h₁ hr hv))
    · exact hqr ((h₁ hq hq').symm.trans (h₁ hr hv))
  exact small_odd h hl ho (aux (by decide : Nat.Prime 7))
    (fun hh => aux Nat.prime_three ((by decide : 3*3∣81).trans hh)) he

end A211384Edge18
#print axioms A211384Edge18.front
#print axioms A211384Edge18.small_odd
#print axioms A211384Edge18.odd_triple
