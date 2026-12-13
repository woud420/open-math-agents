import A211384LowGap

/-!
# A direct lower bound on the cofactor of an outside prime power

Choose a divisor d of p²−1 and an index b<d dividing p−1. Write
Y=a(b), P=a(d), D=P−Y, J=a(p−1)/Y and V=a(p²−1)/a(p−1)=r^e t.
Since P divides YJV, write P=r^i S with i≤e and S dividing YJt.
Then S also divides DJt. Reducing t^i P^e = S^e V^i modulo Y gives
a lower bound on t, valid whenever JD≥3. In particular the pairs
(b,d)=(p−1,p+1) and ((p−1)/2,(p+1)/2) give different bounds.
-/

namespace A211384LowBound
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

private theorem unequal {Y P D H V i e J : ℕ} (hy : 0 < Y)
    (hD : 3 ≤ J*D) (hJ : 0 < J) (hp : P = Y+D) (hh : 0 < H)
    (hv : V = (J*Y+1)*H+1) (he : 0 < e) (hi : i ≤ e)
    (hl : (D*J)^e < Y) : P^e*(H+1)^i ≠ D^e*V^i := by
  have hp' : 0 < P := by omega
  have hD' : 0 < D := Nat.pos_of_mul_pos_left (by omega : 0 < J*D)
  have htop : V < J*P*(H+1) := by
    rw [hp,hv]
    nlinarith [Nat.mul_le_mul_right H hD]
  rcases eq_or_lt_of_le hi with rfl|hlt
  · have h : P*(H+1) < D*V := by
      rw [hp,hv]
      have h₁ := Nat.mul_le_mul_right H hD
      have h₂ := Nat.mul_lt_mul_of_pos_left (show H+1 < J*D*H by omega) hy
      nlinarith only [h₂]
    rw [← mul_pow,← mul_pow]
    exact (Nat.pow_lt_pow_left h he.ne').ne
  have hd : (D*J)^e < P^(e-i) := lt_of_lt_of_le (show (D*J)^e < P by omega)
    (Nat.le_self_pow (by omega) _)
  have h : D^e*V^i < P^(e-i)*(P*(H+1))^i := by
    calc
      _ ≤ D^e*(J*P*(H+1))^i := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left htop.le i)
      _ = D^e*J^i*(P*(H+1))^i := by rw [mul_assoc J,mul_pow J]; ring
      _ ≤ (D*J)^e*(P*(H+1))^i := by
        rw [mul_pow D]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hJ hi))
      _ < _ := Nat.mul_lt_mul_of_pos_right hd (by positivity)
  rw [mul_pow,← mul_assoc,← pow_add,Nat.sub_add_cancel hi] at h
  exact h.ne'

theorem bound {Y P D H V r e t J : ℕ} (hy : 0 < Y)
    (hD : 3 ≤ J*D) (hp : P = Y+D) (hh : 0 < H)
    (hv : V = (J*Y+1)*H+1) (hr : r.Prime) (he : 0 < e)
    (ht : V = r^e*t) (hJ : 0 < J) (hd : P ∣ Y*(J*V)) :
    Y ≤ (D*(J*t))^e * (H+1)^e := by
  have hp' : 0 < P := by omega
  have hD' : 0 < D := Nat.pos_of_mul_pos_left (by omega : 0 < J*D)
  have ht' : 0 < t := Nat.pos_of_mul_pos_left (show 0 < r^e*t by omega)
  rw [ht,mul_left_comm J,mul_left_comm Y] at hd
  have hjt := Nat.mul_pos hJ ht'
  obtain ⟨i,S,hi,hS,hSt⟩ := A211384LowGap.factor hr hp' hd
  have hSd : S ∣ D*(J*t) := by
    have h : S ∣ P*(J*t) := dvd_mul_of_dvd_left (by rw [hS]; exact dvd_mul_left ..) _
    rwa [hp,add_mul,Nat.dvd_add_right hSt] at h
  have hs := Nat.le_of_dvd (Nat.mul_pos (show 0 < D by omega) hjt) hSd
  have hm : P ≡ D [MOD Y] := by rw [hp]; simp [Nat.ModEq]
  have hn : V ≡ H+1 [MOD Y] := by
    rw [hv]
    simpa using (((dvd_mul_left Y J).modEq_zero_nat.add_right 1).mul_right H).add_right 1
  have heq : t^i*P^e = S^e*V^i := by
    rw [hS,ht,mul_pow (r^i),mul_pow (r^e),← pow_mul,← pow_mul,mul_comm i e]
    ring
  have h₁ := (hm.pow e).mul_left (t^i)
  rw [heq] at h₁
  have h₂ := h₁.symm.trans ((hn.pow i).mul_left (S^e))
  by_contra! hl
  have h₃ : (D*(J*t))^e < Y := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) hl
  have h₄ : (D*J)^e < Y :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ ht')) _).trans_lt h₃
  have h₅ : t^i*D^e < Y := by
    rw [mul_comm]
    rw [mul_pow] at h₃
    exact (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right ht' hi).trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hJ) _))).trans_lt h₃
  have h₆ : S^e*(H+1)^i < Y := (Nat.mul_le_mul (Nat.pow_le_pow_left hs _)
    (Nat.pow_le_pow_right (by positivity) hi)).trans_lt hl
  have h₇ := h₂.eq_of_lt_of_lt h₅ h₆
  apply unequal hy hD hJ hp hh hv he hi h₄
  apply Nat.eq_of_mul_eq_mul_left (pow_pos ht' i)
  calc
    _ = t^i*P^e*(H+1)^i := by ring
    _ = S^e*(H+1)^i*V^i := by rw [heq]; ring
    _ = _ := by rw [← h₇]; ring

theorem earlier {p b d J H V r e t : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hb : 0 < b) (hbd : b < d)
    (hd : d ∣ p^2-1) (hJ : a (p-1) = J*a b) (hD : 3 ≤ J*(a d-a b))
    (hB : a (p^2-1) = a (p-1)*V) (hV : V = a p*H+1) (hh : 0 < H)
    (hr : r.Prime) (he : 0 < e) (ht : V = r^e*t) :
    a b ≤ ((a d-a b)*J*t*(H+1))^e := by
  have hpos := positive _ (by omega : 0 < p-1)
  rw [hJ] at hpos
  have hv' : V = (J*a b+1)*H+1 := by
    rw [hV,OMA.A211384.prime_increment p hp3 hp,hJ]
  have hd' := term_dvd hd
  rw [hB,hJ,mul_comm J,mul_assoc] at hd'
  have hi := increasing hbd
  rw [mul_pow,mul_assoc (a d-a b)]
  exact bound (positive _ hb) hD (by omega) hh hv' hr he ht
    (Nat.pos_of_mul_pos_right hpos) hd'

theorem six {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1)
    (hr : r.Prime) (ho : ¬ r ∣ a p*a (p-1)) (hd : r ∣ a (p^2-1))
    (hm : (a (p^2)*a (p^2-1)).factorization r ≤ 6) :
    let e := (a (p^2)*a (p^2-1)).factorization r
    ∃ H t : ℕ, 0 < H ∧ a (p^2-1) = a (p-1)*(a p*H+1) ∧
      a p*H+1 = r^e*t ∧ ¬r ∣ t ∧
      a (p-1) ≤ ((a (p+1)-a (p-1))*t*(H+1))^e ∧
      ∀ b d J : ℕ, 0 < b → b < d → d ∣ p^2-1 →
        a (p-1) = J*a b → 3 ≤ J*(a d-a b) →
        a b ≤ ((a d-a b)*J*t*(H+1))^6 := by
  intro e
  obtain ⟨L,w,hL,_,hb,_,_⟩ := A211384SquareInterval.decomposition hp (by omega) hu
  have hh : 0 < L+w := by omega
  obtain ⟨t,he,ht,ht',_⟩ := A211384LowPredecessor.extract (by omega) hu hb hr ho hd
  refine ⟨L+w,t,hh,hb,ht,ht',?_,?_⟩
  · have hx := OMA.A211384.prime_increment p (by omega) hp
    have hgap := (A211384SquareInterval.successor hp (by omega) hh hb).1
    have hd' : p+1 ∣ p^2-1 := by
      rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
      exact dvd_mul_right ..
    have hbound := earlier hp (by omega) (b:=p-1) (by omega) (by omega) hd'
      (one_mul _).symm (by omega) hb rfl hh hr he ht
    simpa only [mul_one] using hbound
  intro b d J hb' hbd hd' hJ hD
  have hbound := earlier hp (by omega) hb' hbd hd' hJ hD hb rfl hh hr he ht
  have ht₀ : 0 < t := Nat.pos_of_mul_pos_left (show 0 < r^e*t by rw [← ht]; omega)
  have hpos : 0 < (a d-a b)*J := by rw [mul_comm]; omega
  exact hbound.trans (Nat.pow_le_pow_right (by positivity) hm)

end A211384LowBound
