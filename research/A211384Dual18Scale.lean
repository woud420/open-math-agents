import A211384Dual18Bridge

/-!
# Forcing a large gain at a squarefree odd triple

All three deletion quotients divide a single product of three gains
times two. If there is no earlier threshold crossing then two of the
quotients exceed the wide floor and the last meets the odd floor.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}

theorem threshold {K B : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp₀ : 3≤p) (ho : p<q) (ho' : q<r)
    (hv : mult 2 (p*q*r)=2) (he : ¬EitherCross (p*q*r))
    (hb : B≤ mult 2 (p*q)) (hk : 2*K^3<2^36*2^36*B) :
    Grows (p*q*r) (K+1) := by
  have hp' : ¬2∣p := by have := hp.eq_two_or_odd;omega
  have hq' : ¬2∣q := by have := hq.eq_two_or_odd;omega
  have hr' : ¬2∣r := by have := hr.eq_two_or_odd;omega
  have h₀ : ¬2∣p*q*r := by simp [Nat.prime_two.dvd_mul,hp',hq',hr']
  have h₁ := Nat.mul_le_mul hp₀ (show 3≤q by omega)
  have hn := Nat.mul_le_mul h₁ hr.two_le
  have h₂ := low_double (by omega) hv
  obtain ⟨ha,hj⟩ := joint_top h₂ h₀ hv he
  have h₃ := joint_large hp hq hr ho ho' hj
  have h₄ := Nat.mul_le_mul_right r ho.le
  have h₅ := prior_big he h₃ (by rw [mul_right_comm];simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt (Nat.mul_pos hp.pos hr.pos))
  have h₆ := prior_big he (h₃.trans h₄) (by rw [mul_assoc];simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.mul_pos hq.pos hr.pos))
  have hd : a (2*(p*q*r)) ∣ 2*M (p*q*r) := by rw [mult_eq 2,hv,ha]
  have hu := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (by decide : 0<2) (gain_pos (Nat.mul_pos hq.pos hr.pos) (p*r)))
    (gain_pos (Nat.mul_pos hq.pos hr.pos) (p*q)))
    (gain_pos (Nat.mul_pos hp.pos hr.pos) (p*q))) (upper_triple hp hq hr hd).2
  by_contra hs
  obtain ⟨hg,hi,hj⟩ := gain_ceiling hp hq hr ho.ne ho'.ne (ho.trans ho').ne
    (by omega) (by omega) (by omega) hs
  exact hk.not_ge ((Nat.mul_le_mul (Nat.mul_le_mul h₆ h₅) hb).trans (hu.trans
    ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hg) hi) hj).trans_eq (by ring))))

theorem threshold_or_earlier (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp₀ : 3≤p) (ho : p<q) (ho' : q<r) (hv : mult 2 (p*q*r)=2) :
    EitherCross (p*q*r) ∨ Grows (p*q*r)
      (if 12000≤p*q then 54542684831 else 24196933) := by
  by_cases he : EitherCross (p*q*r)
  · exact .inl he
  right
  have h₀ := Nat.mul_le_mul hp₀ (show 3≤q by omega)
  split
  · rename_i hx
    have ht := prior_big he hx (by
      simpa using Nat.mul_lt_mul_of_pos_left hr.one_lt (Nat.mul_pos hp.pos hq.pos))
    exact threshold (K:=54542684830) hp hq hr hp₀ ho ho' hv he ht (by decide)
  rename_i hx
  have hp' : ¬2∣p := by have := hp.eq_two_or_odd;omega
  have hq' : ¬2∣q := by have := hq.eq_two_or_odd;omega
  have ht := odd_six_start (x:=p*q) (by omega) (by simp [Nat.prime_two.dvd_mul,hp',hq'])
    (by omega)
  exact threshold (K:=24196932) hp hq hr hp₀ ho ho' hv he ht (by decide)

end A211384Dual18
#print axioms A211384Dual18.threshold_or_earlier
