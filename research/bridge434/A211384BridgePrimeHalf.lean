import A211384BridgeHalf

/-!
# A prime upper-half value forces a large product at multiplicity five

The greedy increment j=a(p+1)−a(p−1) satisfies a(p+1) ≤ H j².
When p+1=2q and q is prime, j ≤ 4a(q). In the exceptional case this
makes a(q) too large to be squarefree and coprime to a(p−1).
-/

namespace A211384Bridge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC Filter
set_option maxHeartbeats 2200000

theorem increment_cost {Y X H P j : ℕ}
    (hx : X=Y+1) (hh : 1<H) (hj : P=Y+j) (hp : X<P)
    (hd : P ∣ Y*(X*H+1)) : P≤H*j^2 := by
  have h₁ : P ∣ j*(X*H+1) := by
    apply (Nat.dvd_add_right hd).mp
    rw [←add_mul,←hj]
    exact dvd_mul_right ..
  have h₂ : P ∣ j*H*j-j*(H+1) := by
    have h₃ : j*H*j-j*(H+1) = j*H*P-j*(X*H+1) := by
      rw [←Nat.add_sub_add_right (j*H*j) (j*H*Y) (j*(H+1))]
      congr 1
      · rw [hj];ring
      rw [hx];ring
    rw [h₃]
    exact Nat.dvd_sub (dvd_mul_left ..) h₁
  have h₃ : j*(H+1)<j*H*j := by
    linarith only [Nat.mul_le_mul_left (j*H) (show 2≤j by omega),
      Nat.mul_le_mul_left j (show 2≤H by omega),show 0<j by omega]
  exact (Nat.le_of_dvd (Nat.sub_pos_of_lt h₃) h₂).trans
    ((Nat.sub_le _ _).trans (by ring_nf;exact le_rfl))

theorem square_increment {p H : ℕ} (hp : p.Prime) (hp₀ : 3≤p) (hh : 1<H)
    (hb : a (p^2-1)=a (p-1)*(a p*H+1)) :
    a (p+1)≤H*(a (p+1)-a (p-1))^2 := by
  apply increment_cost (OMA.A211384.prime_increment p hp₀ hp) hh _
    (increasing (show p<p+1 by omega))
  · rw [←hb]
    exact term_dvd (show p+1 ∣ p^2-1 by
      rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
      exact dvd_mul_right ..)
  exact (Nat.add_sub_of_le (increasing.monotone (by omega))).symm

theorem Early.half_lower {p H q : ℕ} (hp : Early p H) (hp' : p.Prime) (hq : q.Prime)
    (hq₀ : 3≤q) (hpq : p+1=2*q) (hb : a (p^2-1)=a (p-1)*(a p*H+1))
    (hl : 100000*L 2≤L H) :
    (a p)^33 < (a q)^100 := by
  obtain ⟨_,_,_,_,_,z⟩ := hp.twist
  have h₀ := square_increment hp' (by omega) z.hh hb
  have hx := OMA.A211384.prime_increment p (by omega) hp'
  have hq₂ := A211384ABC.pos q hq.pos
  have h₁ : a (p+1)≤a (p-1)+4*a q := by
    have h₂ : a (p+1)≤a p+3*a q := by
      apply le_trans _ (Nat.add_le_add_left (half_pair_modulus hq) (a p))
      rw [←hpq,recurrence (p+1) (by omega),Nat.add_sub_cancel,add_mul,one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
    omega
  have h₂ := A211384ABC.pos p hp'.pos
  have h₃ := lmono h₂ ((increasing (show p<p+1 by omega)).le.trans
    (h₀.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (show a (p+1)-a (p-1)≤4*a q by omega) 2))))
  have hH := Nat.lt_trans Nat.zero_lt_one z.hh
  rw [lmul hH (by positivity),lpow,lmul (by decide) hq₂,
    show L 4=2*L 2 by simpa using lpow 2 2] at h₃
  norm_num at h₃
  by_contra! h
  have h₄ := lmono (pow_pos hq₂ 100) h
  rw [lpow,lpow] at h₄
  norm_num at h₄
  linarith only [h₃,h₄,hp.upper,hl,lpos z.hh]

theorem prime_half :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2)=a (p^2-1)+1 →
      ∀ q : ℕ, q.Prime → p+1=2*q → (a q).Prime → large_five p := by
  filter_upwards [early_half,early_avoid,eventually_ge_atTop 5] with p he ha hp₀ hp hu q hq hpq hE
  by_contra h
  obtain ⟨H,h₀,hb,_,hl⟩ := (ha hp hu).resolve_left h
  have h₁ := h₀.half_lower hp hq (by omega) hpq hb hl
  have h₂ := ((he hp hu q hq hpq).resolve_left h).2.2.2 hE
  have h₃ := Nat.pow_lt_pow_left h₂ (by decide : 3≠0)
  rw [←pow_mul,←pow_mul] at h₃
  exact h₁.not_ge ((Nat.pow_le_pow_right hE.pos (by decide : 100≤40*3)).trans
    (h₃.le.trans (Nat.pow_le_pow_right (A211384ABC.pos p hp.pos) (by decide))))

#print axioms prime_half

end A211384Bridge
