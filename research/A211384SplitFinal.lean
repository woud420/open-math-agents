import A211384SplitScale

/-!
# The complementary factor of the upper half term

If V is a prime power and H is small then E has a large
coprime factor s. This same s divides the doubling ratio K
of the predecessor.
-/

namespace A211384Split
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2400000

theorem large_cofactor {p q H r e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq₅ : 5≤q) (he : p+1=2*q) (hv : a (p^2-1)=a (p-1)*(a p*H+1))
    (hh : 0<H) (hF : 33*H≤a (q-1))
    (hr : r.Prime) (h : a p*H+1=r^e) :
    2∣H ∧ ∃ f s K, 0<f ∧ 1<s ∧ s.Coprime r ∧ a q=s*r^f ∧
      a (p-1)=K*a (q-1) ∧ s∣K ∧ a (q-1)≤4*s^3*(H+1) := by
  have hq' := pos _ hq.pos
  obtain ⟨_,hg⟩ := pair_six hp hq hq₅ he
  obtain ⟨hpar,_⟩ := power_parity hp hq hq₅ he hv hr h
  have hr' := shares_half hp hq hq₅ he hv hh hF hr h
  let f := (a q).factorization r
  have hf : 0<f := (hr.pow_dvd_iff_le_factorization hq'.ne').mp (show r^1 ∣ a q by simpa using hr')
  let s := a q/r^f
  have hE : a q=s*r^f := (Nat.div_mul_cancel (Nat.ordProj_dvd _ _)).symm
  have hc : s.Coprime r := (hr.coprime_iff_not_dvd.mpr (by
    intro hd
    have h₁ : r^(f+1)∣a q := by rw [hE,pow_succ,mul_comm];exact Nat.mul_dvd_mul hd dvd_rfl
    have h₂ := (hr.pow_dvd_iff_le_factorization hq'.ne').mp h₁
    exact (Nat.not_succ_le_self f) h₂)).symm
  have hs : 1<s := by
    have := Nat.pos_of_mul_pos_right (show 0<s*r^f by omega)
    by_contra! hn
    exact not_both hp hq hq₅ he hv hh hF hr h hr
      (show a q=r^f by simpa [show s=1 by omega] using hE)
  have hx := OMA.A211384.prime_increment p (by omega) hp
  obtain ⟨K,hK⟩ := term_dvd (show q-1∣p-1 from ⟨2,by omega⟩)
  rw [mul_comm] at hK
  have hk := Nat.pos_of_mul_pos_right (show 0<K*a (q-1) by rw [←hK];exact pos _ (by omega))
  have h₄ := term_dvd (show p+1∣p^2-1 by
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
    exact dvd_mul_right ..)
  rw [hv] at h₄
  have h₅ := size_pair hx (increasing (Nat.lt_succ_self p))
    (pair_round hp hq hq₅ he).2 (by omega) h₄
  rw [h,hg] at h₅
  refine ⟨hpar,f,s,K,hf,hs,hc,hE,hK,?_,
    scale hr.one_lt hf (hg.symm.trans hE) hs hc hk hh (by rw [←hK,←hx,h]) h₅⟩
  have he' : s∣a q := ⟨_,hE⟩
  have hd := he'.trans ((term_dvd (show q∣p+1 by rw [he];exact dvd_mul_left ..)).trans h₄)
  rw [hK,h] at hd
  have h₆ : (a q).Coprime (a (q-1)) := by rw [hg,Nat.coprime_self_add_left];simp
  exact (h₆.of_dvd_left he').dvd_of_dvd_mul_right ((hc.pow_right e).dvd_of_dvd_mul_right hd)

#print axioms large_cofactor
end A211384Split
