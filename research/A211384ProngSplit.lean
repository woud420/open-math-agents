import A211384ProngMidpoint

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 1800000

theorem split_arith {K F H t : ℕ} (hk : 12≤K)
    (hK : K*H=F+H+2) (ht : 0<t) (ht' : t<K)
    (hf : K+1∣F) (hh : K+1∣2*(H+1))
    (hd : F∣(H+2)*t ∨ F∣(H+1)*t) :
    (K=H ∧ t+2=K) ∨ (K=2*H+1 ∧ t+3=K) := by
  have h₀ := Nat.le_of_dvd (by omega : 0<2*(H+1)) hh
  have h₁ : 5≤H := by omega
  have h₂ : 2*H+2*K+4<F := by nlinarith [Nat.mul_le_mul hk h₁, Nat.mul_le_mul_left H hk, Nat.mul_le_mul_left K h₁]
  rcases hd with h|h
  · have h₃ := dvd_mul_of_dvd_right (hf.trans h) 2
    rw [←mul_assoc,show 2*(H+2)=2*(H+1)+2 by omega,add_mul,
      Nat.dvd_add_right (dvd_mul_of_dvd_left hh t)] at h₃
    have h₄ := Nat.eq_of_dvd_of_lt_two_mul (by omega : 2*t≠0) h₃ (by omega)
    have h₅ := dvd_mul_of_dvd_right h 2
    rw [mul_left_comm,h₄,show (H+2)*(K+1)=F+(2*H+2*K+4) by nlinarith,
       Nat.dvd_add_right (dvd_refl _)] at h₅
    exact False.elim (h₂.not_ge (Nat.le_of_dvd (by omega) h₅))
  have h₃ := Nat.eq_of_dvd_of_lt_two_mul (by positivity : (H+1)*t≠0) h
    (by nlinarith [Nat.mul_le_mul_left (H+1) ht'.le])
  have h₄ : (H+1)*(K-1-t)=K+1 := by
    rw [Nat.mul_sub,Nat.mul_sub,mul_one,h₃,add_mul,mul_comm H,one_mul]
    omega
  rw [←h₄,mul_comm 2] at hh
  have h₅ := Nat.dvd_of_mul_dvd_mul_left (by omega : 0<H+1) hh
  have h₆ := Nat.le_of_dvd (by decide : 0<2) h₅
  have h₇ : K-1-t≠0 := by intro hz;rw [hz,mul_zero] at h₄;omega
  rcases (show K-1-t=1 ∨ K-1-t=2 by omega) with he|he <;> rw [he] at h₄ <;> omega

theorem split_pair {p j : ℕ} (hp : p.Prime) (hj₀ : 25≤j)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (hw : a (p*(p-1))+a p=a (p^2))
    (hne : mult 2 (p*j)≠mult 2 (p*j+j))
    (hs : scale p*(a (p*j+j)-a (p*j))≤2*a j^2)
    (hs' : a (p*j+j)-a (p*j)≤a (p-1))
    (hq : (j+1).Prime) :
    let K := mult 2 j
    let L := mult 2 (j+1)
    let H := scale p
    L=K ∨ (L=K+1 ∧ ((K=H ∧ a (j/2)∣K-2) ∨ (K=2*H+1 ∧ a (j/2)∣K-3))) := by
  intro K L H
  rcases pair hp hj₀ hu hj hw hne hs hs' hq with he|⟨he,hf,hh,_⟩
  · exact .inl he
  rw [he] at hf hh
  have h₀ : 2∣j := by obtain ⟨i,hi⟩ := hq.odd_of_ne_two (by omega);omega
  obtain ⟨t,ht,ht',ha,hd⟩ := midpoint hp hj₀ hu hj hw hne hs hs' h₀
  have hk : 12≤mult 2 j := le_trans (by decide +kernel : 12≤a 8)
    (lower hp (by omega) hu hj hw hne hs hs' (by decide) (by omega) (.inr (by omega))).le
  obtain ⟨_,_,_,_,hK⟩ := bracket hp (by omega) hu hj hw hne hs hs'
  refine .inr ⟨he,?_⟩
  rcases split_arith hk hK ht ht' hf hh hd with ⟨h,h'⟩|⟨h,h'⟩
  · exact .inl ⟨h,by rw [show K-2=t by unfold K;omega];exact ha⟩
  exact .inr ⟨h,by rw [show K-3=t by unfold K;omega];exact ha⟩

#print axioms split_pair
end A211384Prong
