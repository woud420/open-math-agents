import A211384SplitEarlier

/-!
# Both factors of XH+1 must be large for a small earlier modulus

This uses only terms through q or at proper divisors of p+1 in
the bound. The common factor is also constrained at exact squares.
-/

namespace A211384Split
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2400000

private theorem lcm_dvd_of_cofactors {n b : ℕ} (h : ∀ p ∈ n.primeFactors, a (n/p) ∣ b)
    (hn : 0 < n) : n.properDivisors.lcm a ∣ b := by
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨⟨c,hc⟩,hlt⟩ := Nat.mem_properDivisors.mp hd
  have hc1 : c ≠ 1 := by rintro rfl; simp_all
  obtain ⟨p, hpr, t, ht⟩ := Nat.exists_prime_and_dvd hc1
  have heq : n = (d*t)*p := by rw [hc, ht]; ac_rfl
  have hpm : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr,heq ▸ dvd_mul_left _ _,hn.ne'⟩
  refine dvd_trans (term_dvd ?_) (h p hpm)
  rw [heq, Nat.mul_div_cancel _ hpr.pos]
  exact dvd_mul_right _ _

def gapDivisor (q r : ℕ) := if r=2 then q/r else 2*(q/r)

def gapModulus (q : ℕ) := q.primeFactors.lcm (fun r => a (gapDivisor q r))

theorem gap_divisors {q W : ℕ} (hq : 0<q)
    (hw : ∀ r ∈ q.primeFactors, a (gapDivisor q r) ∣ W) :
    q.properDivisors.lcm a ∣ (a q).gcd W ∧
    (2*q).properDivisors.lcm a ∣ (a q).lcm W := by
  constructor
  · refine lcm_dvd_of_cofactors ?_ hq
    intro r hr
    obtain ⟨_,hd,_⟩ := Nat.mem_primeFactors.mp hr
    refine Nat.dvd_gcd (term_dvd (Nat.div_dvd_of_dvd hd)) ((term_dvd ?_).trans (hw r hr))
    unfold gapDivisor
    split
    · exact dvd_rfl
    exact dvd_mul_left ..
  apply lcm_dvd_of_cofactors _ (by positivity)
  intro r hr
  by_cases h : r=2
  · rw [h,Nat.mul_div_cancel_left _ (by decide : 0<2)]
    exact Nat.dvd_lcm_left ..
  rw [Nat.primeFactors_mul (by decide) hq.ne',Nat.prime_two.primeFactors,
    Finset.mem_union,Finset.mem_singleton] at hr
  have hr₁ := hr.resolve_left h
  obtain ⟨hpr,⟨t,ht⟩,_⟩ := Nat.mem_primeFactors.mp hr₁
  have he : 2*q/r=gapDivisor q r := by
    rw [gapDivisor,if_neg h,ht,mul_left_comm,Nat.mul_div_cancel_left _ hpr.pos,
      Nat.mul_div_cancel_left _ hpr.pos]
  rw [he]
  exact (hw r hr₁).trans (Nat.dvd_lcm_right ..)

theorem predecessor {p q V W : ℕ} (hp : p.Prime) (hq : 3≤q) (he : p+1=2*q)
    (hv : a (p^2-1)=a (p-1)*V) (hw : 0<W)
    (hw' : ∀ r ∈ q.primeFactors, a (gapDivisor q r) ∣ W) :
    let U := V.gcd (a (p+1))
    a p ≤ 20*U^3*W^2 ∧
      (∀ H : ℕ, 2≤H → V=a p*H+1 → a p ≤ 20*(V/U)^3*W^2) := by
  intro U
  obtain ⟨h₀,h₁⟩ := gap_divisors (by omega : 0<q) hw'
  have hf := pos (q-1) (by omega)
  have hE := pos q (by omega)
  have hg := Nat.gcd_pos_of_pos_left W hE
  obtain ⟨M,hM⟩ := Nat.dvd_lcm_left (a q) W
  have hm := Nat.pos_of_mul_pos_left (show 0<a q*M by rw [←hM];exact Nat.lcm_pos hE hw)
  have he' : (a q).gcd W*M=W := by
    apply Nat.eq_of_mul_eq_mul_left hE
    rw [mul_left_comm,←hM,Nat.gcd_mul_lcm]
  have h₂ : a q-a (q-1)≤(a q).gcd W := by
    refine le_trans ?_ (Nat.le_of_dvd hg h₀)
    apply Nat.sub_le_iff_le_add.mpr
    rw [add_comm _ (a (q-1))]
    rw [recurrence q hq,add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  have h₃ : a (p+1)≤a p+M*a q := by
    have hh := Nat.le_of_dvd (Nat.lcm_pos hE hw) h₁
    rw [hM,mul_comm (a q),←he] at hh
    refine le_trans ?_ (Nat.add_le_add_left hh _)
    rw [recurrence (p+1) (by omega),Nat.add_sub_cancel,add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  obtain ⟨K,hK⟩ := term_dvd (show q-1∣p-1 from ⟨2,by omega⟩)
  rw [mul_comm] at hK
  have hk : 2≤K := by
    have := increasing (show q-1<p-1 by omega)
    exact Nat.lt_of_mul_lt_mul_right (show 1*a (q-1)<K*a (q-1) by omega)
  have h₄ := increasing (show q-1<q by omega)
  have h₅ := Nat.sub_pos_of_lt h₄
  have h₆ := (Nat.add_sub_of_le h₄.le).symm
  have h₇ : a p=K*a (q-1)+1 := by rw [OMA.A211384.prime_increment _ (by omega) hp,hK]
  have h₈ := increasing (Nat.lt_succ_self p)
  have h₉ := term_dvd (show q∣p+1 by rw [he];exact dvd_mul_left ..)
  have h₁₀ : a (p+1) ∣ a (p-1)*V := by
    rw [←hv]
    exact term_dvd (show p+1∣p^2-1 by
      rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
      exact dvd_mul_right ..)
  have h₁₁ : a (p+1) ∣ K*a (q-1)*U := by
    unfold U
    rw [←hK,←Nat.gcd_mul_left]
    exact Nat.dvd_gcd h₁₀ (dvd_mul_left ..)
  have grow (N : ℕ) (h : a p≤20*N^3*M^2*(a q-a (q-1))) :
      a p≤20*N^3*W^2 := by
    have hg' := h₂.trans (Nat.le_self_pow (by decide : 2≠0) _)
    refine h.trans ((Nat.mul_le_mul_left _ hg').trans_eq ?_)
    rw [mul_assoc,←mul_pow,mul_comm M,he']
  constructor
  · exact grow U (inherited hk hf h₅ h₆ h₇ h₈ h₉
      (Nat.gcd_pos_of_pos_right _ (pos (p+1) (by omega))) h₃ h₁₁)
  intro H hh hh'
  have ht : a p*H+1=V/U*U := hh'.symm.trans (Nat.div_mul_cancel (Nat.gcd_dvd_left ..)).symm
  exact grow _ (complementary hk hf h₅ h₆ h₇ h₈ h₉ hh h₃ ht (Nat.gcd_dvd_right ..))

#print axioms predecessor
end A211384Split
