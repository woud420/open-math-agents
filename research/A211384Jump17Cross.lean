import A211384Jump17Reset

/-!
# It is enough to test two crossings on prime dilations

Only the first crossing below either explicit bound matters. At this first
index every admissible prime deletion with large enough base is a witness.
The test at scale 3 uses terms strictly below 3N/2.
-/
namespace A211384Jump17
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple
set_option maxHeartbeats 500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y k C H : ℕ}

structure Failure (k H C d : ℕ) : Prop where
  start : H≤d
  low : mult k d < C
  prior : ∀ i, H ≤ i → i < d → C ≤ mult k i

def Witness (k H C d : ℕ) : Prop :=
  ∃ q z : ℕ, q.Prime ∧ (k=3 ∨ q≠2) ∧ H≤z ∧ d=q*z ∧
    mult k d < C ∧ C ≤ mult k z

def Cross (N : ℕ) : Prop :=
  (∃ d, 2500000<d ∧ d<N ∧ Failure 2 12000 (2^36) d ∧ Witness 2 12000 (2^36) d) ∨
  (∃ d, 1664100<d ∧ 2*d<N ∧ Failure 3 48000 (2^128) d ∧ Witness 3 48000 (2^128) d)

theorem failure (hn : H≤n) (hu : mult k n < C) : ∃ d, d≤n ∧ Failure k H C d := by
  classical
  have hh : ∃ i, H ≤ i ∧ mult k i < C := ⟨n,hn,hu⟩
  let d := Nat.find hh
  have hd : H ≤ d ∧ mult k d < C := Nat.find_spec hh
  refine ⟨d,Nat.find_min' hh ⟨hn,hu⟩,hd.1,hd.2,?_⟩
  intro i hi hl
  exact le_of_not_gt (fun h => Nat.find_min hh hl ⟨hi,h⟩)

theorem Failure.exposed (hf : Failure k H C d) (hp : q.Prime)
    (ho : k=3 ∨ q≠2) (hz : H≤z) (hd : d=q*z) (hd₀ : 0<d) : Witness k H C d := by
  have hz' := Nat.pos_of_mul_pos_left (show 0<q*z by omega)
  have hl : z<d := by rw [hd];simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hz'
  exact ⟨q,z,hp,ho,hz,hd,hf.low,hf.prior z hz hl⟩

theorem Failure.step (hf : Failure k H C d) (hk : 0 < k)
    (hn : 3≤d) (hd : H<d) : a d < C*M d := by
  have h₁ := Nat.mul_le_mul_right (a (d-1)) (hf.prior (d-1) (by omega) (by omega))
  have h₂ := Nat.mul_le_mul_right (a d) hf.low
  have h₃ := increasing (Nat.mul_lt_mul_of_pos_left (show d-1<d by omega) hk)
  have h₄ := Nat.mul_le_mul_left C (greedy d hn)
  rw [←mult_eq] at h₁
  rw [Nat.succ_mul,←mult_eq] at h₂
  rw [Nat.mul_sub] at h₄
  omega

theorem three_cross (hn : 48000≤n) (hl : 2*n<N) (hu : mult 3 n<2^128) : Cross N := by
  obtain ⟨d,hd,hf⟩ := failure (H:=48000) (C:=2^128) (k:=3) hn hu
  have hd₀ : 1664100<d := lt_of_not_ge fun hh => hf.low.not_ge (high_seed (d:=d) hf.start hh)
  refine .inr ⟨d,hd₀,by omega,hf,?_⟩
  by_contra hw
  have ha : ∀ p ∈ d.primeFactors, d/p<48000 := by
    intro p hp
    obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    by_contra! hy
    exact hw (hf.exposed hpr (.inl rfl) hy (Nat.mul_div_cancel' hpd).symm (by omega))
  have hs : a d < 2^128*M d := hf.step (by decide) (by omega) (by omega)
  have h := hs.trans_le ((Nat.mul_le_mul_left (2^128) (bound_modulus hd₀ ha)).trans high_ratio)
  exact h.not_ge (increasing.monotone hd₀.le)

private theorem semi {b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp' : p ≤ b) (hq' : q ≤ b) : M (p*q) ≤ a b^3 := by
  have h := Nat.le_of_dvd (Nat.mul_pos (pos _ hp.pos) (pos _ hq.pos))
    ((semi_upper hp hq).trans (Nat.lcm_dvd_mul ..))
  have h₀ := h.trans (Nat.mul_le_mul (increasing.monotone hp') (increasing.monotone hq'))
  rw [←sq] at h₀
  exact h₀.trans (Nat.pow_le_pow_right (pos b (hp.pos.trans_le hp')) (by decide))

theorem two_cross (hn : 12000≤n) (hl : n<N) (hu : mult 2 n<2^36) : Cross N := by
  obtain ⟨d,hd,hf⟩ := failure (H:=12000) (C:=2^36) (k:=2) hn hu
  have hd₀ : 2500000<d := lt_of_not_ge fun hh => hf.low.not_ge (wide_seed (d:=d) hf.start hh)
  by_cases hw : Witness 2 12000 (2^36) d
  · exact .inl ⟨d,hd₀,by omega,hf,hw⟩
  have ha : ∀ q z : ℕ, q.Prime → q≠2 → d=q*z → z<12000 := by
    intro q z hq hr hz
    by_contra! hs
    exact hw (hf.exposed hq (.inr hr) hs hz (by omega))
  have hs : a d < 2^36*M d := hf.step (by decide) (by omega) (by omega)
  rcases high_modulus hd₀ ha with ⟨m,hm,hb⟩|⟨p,q,hp,hq,hp₀,hq₀,hh⟩|hp
  · apply three_cross (n:=m) (by omega) (by omega)
    have h₁ := increasing (show 3*m < 2*d by omega)
    have h₂ := Nat.mul_le_mul_right (a d) hf.low
    rw [mult_eq 3] at h₁
    rw [Nat.succ_mul,←mult_eq] at h₂
    apply Nat.lt_of_mul_lt_mul_right (a:=a m)
    omega
  · have hh' := semi (b:=48000) hp hq (by omega) (by omega)
    rw [←hh] at hh'
    have h₁ := (Nat.mul_le_mul_left (2^128) hh').trans high_ratio
    have h₂ := increasing (show 1664100<d by omega)
    omega
  have h₁ := OMA.A211384.prime_increment d (by omega) hp
  have h₂ := increasing.monotone (show 12000≤d-1 by omega)
  have h₃ : 2^36 ≤ a 12000 := by rw [←table_eq _ (by decide) (by decide)];decide +kernel
  have h₄ := Nat.mul_le_mul_right (a (d-1)) (hf.prior (d-1) (by omega) (by omega))
  have h₅ := Nat.mul_le_mul_right (a d) hf.low
  rw [←mult_eq] at h₄
  rw [Nat.succ_mul,←mult_eq] at h₅
  have := increasing (show 2*(d-1)<2*d by omega)
  omega

end A211384Jump17
#print axioms A211384Jump17.Failure.step
#print axioms A211384Jump17.three_cross
#print axioms A211384Jump17.two_cross
