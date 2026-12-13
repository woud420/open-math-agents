import A211384FreeResidue

/-!
# The half-scale interval before an unrestricted prime square

Write c=(p−1)/2, X=a(p), Y=a(p−1), F=a(c), C=a(cp), M=a(c(p+1)).
If B=a(p²−1)=RM=Y(XH+1) then Y divides M, so R and H are coprime.
Both R(M−C) and Y are congruent modulo XF. Equality forces the full
interval to be short and both doubling ratios to agree. Otherwise the
half-scale width already costs at least (Y+XF)/R.
-/

namespace A211384LowHalf
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 1300000

private theorem strip {p c : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hc : c ∣ p-1) : a p*a c ∣ a (c*p) := by
  have h : (a p).Coprime (a (p-1)) := by
    rw [OMA.A211384.prime_increment _ hp3 hp,Nat.coprime_self_add_left]
    exact Nat.coprime_one_left _
  exact (h.of_dvd_right (term_dvd hc)).mul_dvd_of_dvd_of_dvd
    (term_dvd (dvd_mul_left ..)) (term_dvd (dvd_mul_right ..))

theorem width {p c R H : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hc : c ∣ p-1) (hB : a (p^2-1) = a (p-1)*(a p*H+1))
    (hR : a (p^2-1) = R*a (c*(p+1))) :
    let C := a (c*p)
    let M := a (c*(p+1))
    R*(M-C) = a (p-1) ∨ a (p-1)+a p*a c ≤ R*(M-C) := by
  intro C M
  have h₀ : 0 < c := Nat.pos_of_dvd_of_pos hc (by omega)
  have h₁ : C < M := increasing (Nat.mul_lt_mul_of_pos_left (by omega) h₀)
  have h₂ := positive _ (show 0 < p^2-1 by
    have : 9 ≤ p^2 := by nlinarith
    omega)
  have hr : 0 < R := Nat.pos_of_mul_pos_right (hR ▸ h₂)
  have hpos : 0 < R*(M-C) := Nat.mul_pos hr (by omega)
  have hdiv : a p*a c ∣ a (p-1)*(a p*H) := by
    rw [mul_left_comm]
    exact Nat.mul_dvd_mul dvd_rfl (dvd_mul_of_dvd_left (term_dvd hc) _)
  have hd' : a p*a c ∣ R*C := dvd_mul_of_dvd_right (strip hp hp3 hc) _
  have hsum : R*C + R*(M-C) = a (p-1)*(a p*H) + a (p-1) := by
    rw [← mul_add,Nat.add_sub_of_le h₁.le,← hR,hB,mul_add,mul_one]
  have he : R*(M-C) ≡ a (p-1) [MOD a p*a c] :=
    Nat.ModEq.add_left_cancel (hd'.modEq_zero_nat.trans hdiv.modEq_zero_nat.symm)
      (by rw [hsum])
  have hy : a (p-1) < a p*a c :=
    (increasing (show p-1 < p by omega)).trans_le (Nat.le_mul_of_pos_right _ (positive _ h₀))
  by_cases hh : R*(M-C) < a (p-1)+a p*a c
  · exact Or.inl (le_antisymm (he.le_of_lt_add hh) (he.symm.le_of_lt_add (by omega)))
  exact Or.inr (by omega)

private theorem divide {X Y R S C H L : ℕ}
    (hx : 0 < X) (hy : 0 < Y) (hh : 0 < H) (hl : 0 < L) (hle : L ≤ H)
    (h₁ : R*C = Y*(X*H)) (h₂ : S*C = Y*(X*L)) (hcop : R.Coprime H) :
    H = L ∧ R = S := by
  have he : R*L = S*H := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hy hx)
    calc
      _ = R*(Y*(X*L)) := by ring
      _ = S*(Y*(X*H)) := by rw [← h₂,← h₁]; ring
      _ = _ := by ring
  have hd : H ∣ L := hcop.symm.dvd_of_dvd_mul_left (by rw [he]; exact dvd_mul_left ..)
  have ht := le_antisymm (Nat.le_of_dvd hl hd) hle
  rw [← ht] at he
  exact ⟨ht,Nat.eq_of_mul_eq_mul_right hh he⟩

theorem half {p c R S : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hc : p-1 = 2*c)
    (hu : a (p^2) = a (p^2-1)+1)
    (hR : a (p^2-1) = R*a (c*(p+1)))
    (hS : a (p*(p-1)) = S*a (c*p)) :
    let C := a (c*p)
    let M := a (c*(p+1))
    (a (p^2) = a (p*(p-1))+a p ∧ R = S ∧ R*(M-C) = a (p-1) ∧
      R ∣ a (p-1) / a c) ∨
    a (p-1)+a p*a c ≤ R*(M-C) := by
  intro C M
  have hd : c ∣ p-1 := by rw [hc]; exact dvd_mul_left ..
  have h₀ : 0 < c := by omega
  have h₁ : C < M := increasing (Nat.mul_lt_mul_of_pos_left (by omega) h₀)
  obtain ⟨L,w,hL,hC,hB,hW,_⟩ := A211384SquareInterval.decomposition hp hp3 hu
  rcases width hp hp3 hd hB hR with h|h
  · left
    have hy := positive _ (by omega : 0 < p-1)
    have hyd : p-1 ∣ c*(p+1) := by
      refine ⟨c+1,?_⟩
      rw [show p+1=2*(c+1) by omega,hc]
      ring
    obtain ⟨m,hm⟩ := term_dvd hyd
    have hr : R ∣ a p*(L+w)+1 := by
      apply Nat.dvd_of_mul_dvd_mul_left hy
      rw [← hB,hR,hm,mul_left_comm R,← mul_assoc]
      exact dvd_mul_right (a (p-1)*R) m
    have hcop : R.Coprime (L+w) := by
      apply Nat.Coprime.of_dvd_left hr
      rw [Nat.coprime_mul_right_add_left]
      exact Nat.coprime_one_left _
    have hh : R*C = a (p-1)*(a p*(L+w)) := by
      apply Nat.add_right_cancel (m:=a (p-1))
      conv_lhs => rw [← h]
      rw [← mul_add,Nat.add_sub_of_le h₁.le,← hR,hB,mul_add,mul_one]
    have hs' : S*C = a (p-1)*(a p*L) := hS.symm.trans hC
    obtain ⟨he,hs⟩ := divide (positive _ hp.pos) hy (by omega) hL (by omega) hh hs' hcop
    rw [show w=0 by omega,mul_zero,zero_add,mul_one] at hW
    refine ⟨hW,hs,h,?_⟩
    have hc' : a c ∣ M-C :=
      Nat.dvd_sub (term_dvd (dvd_mul_right ..)) (term_dvd (dvd_mul_right ..))
    obtain ⟨j,hj⟩ := hc'
    change R*(M-C) = _ at h
    rw [← h,hj,mul_left_comm,Nat.mul_div_cancel_left _ (positive c h₀)]
    exact dvd_mul_right ..
  exact Or.inr h

end A211384LowHalf
