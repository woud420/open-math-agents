import A211384ScalePair

/-!
# An integer ratio on consecutive rows

For p an odd prime, U_i=a(ip)/a(p) and B_i=a(i(p−1))/a(p−1),
the integer R_i=U_i B_i/a(i) is positive. If
U_i(a(i)−a(i−1))≤a(i), then R_i≥R_{i−1}+1.
Indeed U_i/a(i)≥U_{i−1}/a(i−1), and B_i>B_{i−1}.
-/

namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

variable {d p r : ℕ}

def rowRatio (d p : ℕ) := mult d p*mult d (p-1)/a d

theorem row_identity (hp : 3≤p) (hp' : p.Prime) (d : ℕ) :
    rowRatio d p*a d = mult d p*mult d (p-1) := by
  apply Nat.div_mul_cancel
  have h₀ := dvd_mul_of_dvd_left (term_dvd (dvd_mul_right d p)) (mult d (p-1))
  have h₁ := dvd_mul_of_dvd_left (term_dvd (dvd_mul_right d (p-1))) (mult d p)
  rw [mult_eq d p,mul_right_comm] at h₀
  rw [mult_eq d (p-1),mul_right_comm,mul_comm (mult d (p-1))] at h₁
  have h₂ := Nat.dvd_sub h₀ h₁
  rwa [OMA.A211384.prime_increment _ hp hp',mul_add,mul_one,Nat.add_sub_cancel_left] at h₂

theorem row_pos (hp : 3≤p) (hp' : p.Prime) (hd : 0<d) :
    0<rowRatio d p := by
  apply Nat.pos_of_mul_pos_right (b:=a d)
  rw [row_identity hp hp']
  exact Nat.mul_pos (hd.trans_le (mult_lower hp'.pos _))
    (hd.trans_le (mult_lower (by omega) _))

theorem mult_increasing (hp : 0<p) : StrictMono (fun i => mult i p) := by
  intro i j hij
  have h := increasing (Nat.mul_lt_mul_of_pos_right hij hp)
  rw [mult_eq i,mult_eq j] at h
  exact Nat.lt_of_mul_lt_mul_right h

theorem ratio_step (hp : 3≤p) (hp' : p.Prime) (hd : 2≤d)
    (hs : mult d p*(a d-a (d-1))≤a d) :
    rowRatio (d-1) p<rowRatio d p := by
  have h₀ := mult_increasing hp'.pos (show d-1<d by omega)
  have h₁ := mult_increasing (by omega : 0<p-1) (show d-1<d by omega)
  change mult (d-1) p < mult d p at h₀
  change mult (d-1) (p-1) < mult d (p-1) at h₁
  have h₂ := Nat.mul_le_mul_right (a d) h₀
  rw [Nat.succ_mul] at h₂
  rw [Nat.mul_sub] at hs
  have h₃ : mult (d-1) p*a d≤mult d p*a (d-1) := by omega
  have h₄ := (show 0<d by omega).trans_le (mult_lower hp'.pos _)
  have h₅ := (Nat.mul_le_mul_right (mult (d-1) (p-1)) h₃).trans_lt
    (Nat.mul_lt_mul_of_pos_left h₁ (Nat.mul_pos h₄ (pos (d-1) (by omega))))
  apply Nat.lt_of_mul_lt_mul_right (a:=a (d-1))
  apply Nat.lt_of_mul_lt_mul_right (a:=a d)
  rw [mul_right_comm (rowRatio d p),row_identity hp hp',row_identity hp hp',
    mul_right_comm (mult (d-1) p),mul_right_comm (mult d p)]
  exact h₅

theorem ratio_chain (hp : 3≤p) (hp' : p.Prime) (hr : 0<r) (hl : r≤d)
    (hs : ∀ i, r < i → i ≤ d → mult i p*(a i-a (i-1))≤a i) :
    rowRatio r p+(d-r)≤rowRatio d p := by
  induction d with
  | zero => omega
  | succ d ih =>
    rcases hl.eq_or_lt with h|h
    · rw [h,Nat.sub_self,add_zero]
    have h₀ := ih (by omega) (fun i hi h' => hs i hi (by omega))
    have h₁ := ratio_step hp hp' (by omega : 2≤d+1) (hs _ h le_rfl)
    rw [Nat.add_sub_cancel] at h₁
    omega

end A211384Global
#print axioms A211384Global.row_identity
#print axioms A211384Global.ratio_chain
