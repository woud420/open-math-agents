import A211384Odd20Growth

namespace A211384Odd20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
variable {d p q r t k x y z i u v m n : ℕ}

/-- Least common multiple of 1 through 330. -/
private def cap : ℕ :=
  85399328107677691294708007846681129019458037832075373899027306021179027537042822352038761526755772257061185320906491084795169236814806048000

private theorem cap_dvd (hi : 0< i) (hu : i≤330) : i ∣ cap := by
  exact (by decide +kernel : ∀ y : Fin 331, 0<y.val → y.val ∣ cap) ⟨i,by omega⟩ hi

structure Joint (d p q r i : ℕ) : Prop extends Transfer d p q r i where
  survives : r^i∣shared d p q
  size : 330<r^i

/-- A common multiple for the ordinary and doubled row, and the probe.
Its size still leaves enough room for the entire initial lcm. -/
private def probe (d p : ℕ) := mult 2 (d/p)*a (strideHalf p*(d/p))

private theorem probe_bounds (h : Bounded d) (hv : mult 2 d=2) (hw : 2< mult 2 (d-1))
    (hp : p∈d.primeFactors) :
    0<probe d p ∧ a (2*(d/p))∣probe d p ∧ cap*probe d p<M d := by
  have hd := h.size
  have hx := row_pos hp
  have hp' := (Nat.prime_of_mem_primeFactors hp).two_le
  have h₁ := Nat.mul_pos (show 0<strideHalf p by unfold strideHalf;omega) hx
  have h₂ := (by decide : 0<2).trans_le (mult_lower hx 2)
  refine ⟨Nat.mul_pos h₂ (pos _ h₁),?_,?_⟩
  · rw [mult_eq 2 (d/p)]
    exact Nat.mul_dvd_mul_left _ (term_dvd (dvd_mul_left ..))
  have h₃ := Nat.mul_le_mul_right (d/p) (show 2*strideHalf p≤p by unfold strideHalf;omega)
  rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp),mul_assoc] at h₃
  have h₄ := large_growth h.earlier hd h₁ (by omega)
  have h₅ : cap*mult 2 (d/p)≤d^11 :=
    (Nat.mul_le_mul_left _ (h.rows p hp).2).trans ((by decide +kernel : cap*6≤6250005000000^11).trans
      (Nat.pow_le_pow_left hd.le _))
  have h₆ := Nat.mul_le_mul_right (a (strideHalf p*(d/p))) h₅
  rw [mul_assoc] at h₆
  rw [mul_assoc,mult_eq 2 d,hv] at h₄
  unfold probe
  rcases (drop_two (by omega) hv hw).2.1 with hh|hh <;> omega

/-- Choose any row reaching the top at r. The same prime power survives
on that row, even when the top valuation is attained more than once. -/
theorem choose_prime (h : Bounded d) (hv : mult 2 d=2) (hw : 2< mult 2 (d-1))
    (hp : p∈d.primeFactors) :
    ∃ r i : ℕ, r.Prime ∧ ∀ q∈d.primeFactors, (a (d/q)).factorization r=(M d).factorization r →
      Joint d p q r i := by
  have hd := h.size
  have hm := modulus_pos (show 3≤d by omega)
  obtain ⟨hx,hx',hs⟩ := probe_bounds h hv hw hp
  have hc : 0<cap := by decide
  have h₀ : ¬M d∣cap*probe d p := fun ht => hs.not_ge (Nat.le_of_dvd (Nat.mul_pos hc hx) ht)
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at h₀
  push Not at h₀
  obtain ⟨r,j,hr,hj,hj'⟩ := h₀
  have h₁ := (hr.pow_dvd_iff_le_factorization hm.ne').mp hj
  have h₂ := (hr.pow_dvd_iff_le_factorization (Nat.mul_pos hc hx).ne').not.mp hj'
  rw [Nat.factorization_mul hc.ne' hx.ne',Finsupp.add_apply] at h₂
  let i := (M d).factorization r-(probe d p).factorization r
  have hi : ¬r^i∣cap := by
    rw [hr.pow_dvd_iff_le_factorization hc.ne']
    unfold i
    omega
  have hu : 330<r^i := lt_of_not_ge (fun hle => hi (cap_dvd (pow_pos hr.pos _) hle))
  refine ⟨r,i,hr,?_⟩
  intro q hq hq'
  have hy := pos _ (row_pos hq)
  have hr₀ := (hr.pow_dvd_iff_le_factorization (missing_pos (probe d p) hy).ne').mpr
    (show i≤(missing (a (d/q)) (probe d p)).factorization r by
      rw [val_missing hy hx,hq'])
  have h₃ (z : ℕ) (hz : z∣probe d p) : r^i∣missing (a (d/q)) z :=
    hr₀.trans ((lift_iff hy).mp (((lift_iff hy).mpr (dvd_refl _)).trans
      (Nat.mul_dvd_mul_right hz _)))
  have h₄ := (h₃ _ hx').trans (shared_dvd hp hq)
  have hs' : p≠q := by
    rintro rfl
    have h₅ := (h₃ (a (d/p)) ((term_dvd (dvd_mul_left ..)).trans hx'))
    rw [missing,Nat.gcd_self,Nat.div_self hy] at h₅
    have := Nat.le_of_dvd (by decide : 0<1) h₅
    omega
  have ht : a (2*d) ∣ 4*M d := by
    rw [mult_eq 2 d,hv]
    rcases (drop_two (by omega) hv hw).2.1 with hh|hh
    · rw [hh];exact ⟨2,by ring⟩
    rw [hh];exact dvd_of_eq (by ring)
  have h₅ := (term_dvd (Nat.mul_dvd_mul_left 2
    (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq)))).trans ht
  have h₆ := (Nat.factorization_le_iff_dvd (pos _ (Nat.mul_pos (by decide : 0<2)
    (row_pos hq))).ne' (Nat.mul_pos (by decide : 0<4) hm).ne').mpr h₅ r
  have h₇ := (by decide : 0<2).trans_le (mult_lower (row_pos hq) 2)
  rw [mult_eq,Nat.factorization_mul h₇.ne' hy.ne',Nat.factorization_mul (by decide : (4:ℕ)≠0)
    hm.ne',Finsupp.add_apply,Finsupp.add_apply,hq'] at h₆
  exact ⟨⟨hp,hq,hs',hr,by omega,h₃ _ (dvd_mul_left ..),hq',by omega⟩,h₄,hu⟩
end A211384Odd20
#print axioms A211384Odd20.choose_prime
