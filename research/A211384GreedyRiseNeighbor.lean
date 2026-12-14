import A211384GreedyRiseBound

/-!
# A divisibility obstruction at the right neighbor in the exceptional case
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem special_neighbor {p : ℕ} (hp : p.Prime) (hp₀ : 41≤p) (hs : special p) :
    let Y := a (p-1)
    let P := a (p+1)
    let D := P-Y
    ∃ e, 18∣e ∧ Y=e^2 ∧ 0<e ∧ 2≤D ∧ P∣D*(2*D+e-2) := by
  intro Y P D
  obtain ⟨e,he,h₀,_,_,hb⟩ := hs
  have hx := OMA.A211384.prime_increment p (by omega) hp
  have h₁ := increasing (show p<p+1 by omega)
  have h₂ := pos (p-1) (by omega)
  have h₃ : 0<e := by by_contra! h;rw [show e=0 by omega] at h₀;norm_num at h₀;omega
  have h₄ : 2≤D := by unfold D P Y;omega
  have h₅ : P=Y+D := by unfold D P Y;omega
  have h₆ : P∣a (p^2-1) := term_dvd (by
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
    exact dvd_mul_right ..)
  have h₇ : 2*D+e-2+2=2*D+e := by omega
  have h₈ : a (p^2-1)+P*(2*D+e-2)=D*(2*D+e-2)+P*(2*Y) := by
    change a (p^2-1)+Y*e=Y*(2*a p) at hb
    change a p=Y+1 at hx
    rw [hx] at hb
    rw [h₅]
    nlinarith only [hb,congrArg (fun t => Y*t) h₇]
  refine ⟨e,he,h₀,h₃,h₄,?_⟩
  exact (Nat.dvd_add_left (dvd_mul_right P _)).mp (by rw [←h₈];exact dvd_add h₆ (dvd_mul_right ..))

theorem twice_neighbor {e D : ℕ} (he : 18∣e) (he₀ : 0<e) (hd : 2≤D)
    (hb : e^2+D∣D*(2*D+e-2)) : 2*(e^2+D)≤D*(2*D+e-2) := by
  have h₀ : 18≤e := Nat.le_of_dvd he₀ he
  have h₁ := Nat.mul_pos (by omega : 0<D) (show 0<2*D+e-2 by omega)
  obtain ⟨t,ht⟩ := hb
  have h₂ := Nat.pos_of_mul_pos_left (show 0<(e^2+D)*t by omega)
  have h₃ : t≠1 := by
    intro h
    rw [h,mul_one] at ht
    have h₄ : 2*D+e-2+2=2*D+e := by omega
    have h₅ : (2*D-e)*(D+e)=3*D := by
      have h₅ : e≤2*D := by
        by_contra! hn
        nlinarith [congrArg (fun t => D*t) h₄]
      rw [Nat.sub_mul]
      have : 2*D*(D+e)=e*(D+e)+3*D := by nlinarith [congrArg (fun t => D*t) h₄]
      omega
    by_cases h : 2*D≤e
    · rw [Nat.sub_eq_zero_of_le h,zero_mul] at h₅;omega
    have h₆ := Nat.mul_le_mul_right (D+e) (show 2≤2*D-e by omega)
    have h₇ : D<e := by
      by_contra! h
      nlinarith [congrArg (fun t => D*t) h₄]
    omega
  rw [ht,mul_comm 2]
  exact Nat.mul_le_mul_left _ (by omega)

#print axioms special_neighbor
#print axioms twice_neighbor
end A211384Greedy
