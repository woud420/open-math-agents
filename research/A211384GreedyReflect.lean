import A211384GreedySides

/-!
# A large earlier increment at every odd reflected offset
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem reflection {p s : ℕ} (hs : 3≤s) (hs₁ : Odd s) (hp : Odd p) (hl : s^2<p) :
    ∃ n, p*(p-1)<2*n ∧ 2*n<p^2-1 ∧ p-s∣n ∧ p+s∣n := by
  have hs₂ : s<p := by nlinarith
  obtain ⟨u,hu⟩ : 2∣p-s := by
    obtain ⟨r,hr⟩ := hs₁
    obtain ⟨t,ht⟩ := hp
    omega
  obtain ⟨v,hv⟩ : 2∣p+s := by
    obtain ⟨r,hr⟩ := hs₁
    obtain ⟨t,ht⟩ := hp
    omega
  have h : 2*((p-s)*v)=p^2-s^2 := by
    rw [Nat.pow_two_sub_pow_two,hv];ring
  have h' : p*(p-1)=p^2-p := by rw [Nat.mul_sub,mul_one,sq]
  have hs₃ : 1<s^2 := by nlinarith
  have hp₂ : p≤p^2 := by nlinarith
  refine ⟨(p-s)*v,by omega,by omega,dvd_mul_right ..,u,?_⟩
  rw [hu,hv];ring

theorem reflected_divisors {p j D s : ℕ} (hp : p.Prime) (hp₀ : 3≤p)
    (he : p-1=2*j) (hu : Bad (p^2)) (ha : a (p^2)=a p^2)
    (hD : 5≤D) (hy : a (p-1)=(D+1)*(D-2))
    (h₀ : mult 2 (p*j)=D+1) (h₁ : mult 2 (p*j+j)=D)
    (hx : a (p*j)=(D-2)*a p) (hz : a (p*j+j)=(D-1)*a (p-1))
    (hs : 3≤s) (hs₁ : Odd s) (hl : s^2<p) :
    let R := (a (p-s)).lcm (a (p+s))
    let x := (D-2)*a p
    let y := (D-1)*a (p-1)
    ∃ z, R∣z ∧ x<z ∧ z<y ∧ (z<x+(D-2) ∨ y≤z+(D-2)) := by
  obtain ⟨n,hn,hn',hl',hr'⟩ := reflection hs hs₁ (hp.odd_of_ne_two (by omega)) hl
  obtain ⟨hb,ht,_⟩ := half_indices hp₀ he
  have h₂ := OMA.A211384.prime_increment p hp₀ hp
  have h₃ : a (p^2-1)=a (p-1)*(a p+1) := by
    have h₄ := hu.2.2.2.2
    rw [ha,h₂] at h₄
    rw [h₂];nlinarith only [h₄]
  have h₄ := increasing (show p*j<n by omega)
  have h₅ := increasing (show n<p*j+j by omega)
  have h₆ := middle_bound hb ht hp₀ (exact_start hp hp₀ ha) h₃ h₀ h₁
    (by omega) (show p*j≤n by omega) (by omega)
  have h₇ := increasing (show 2*n<p^2-1 by omega)
  rw [hx] at h₄
  rw [hz] at h₅
  refine ⟨a n,Nat.lcm_dvd (term_dvd hl') (term_dvd hr'),h₄,h₅,?_⟩
  rcases h₆ with ⟨ha',_⟩|⟨_,ha'⟩
  · left
    rw [mult_eq 2 n,ha',h₃,mul_add,mul_one] at h₇
    have h₁₃ := exact_start hp hp₀ ha
    rw [←hb,mult_eq 2 (p*j),h₀,hx] at h₁₃
    rw [←h₁₃,hy,←mul_add] at h₇
    exact Nat.lt_of_mul_lt_mul_left h₇
  right
  have h₁₃ : a (p-1)/D≤D-2 := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0<D)).mpr
    rw [hy,Nat.succ_mul,Nat.succ_mul,mul_comm D];omega
  rw [hz] at ha'
  omega

theorem reflected {p j D s : ℕ} (hp : p.Prime) (hp₀ : 3≤p)
    (he : p-1=2*j) (hu : Bad (p^2)) (ha : a (p^2)=a p^2)
    (hD : 5≤D) (hy : a (p-1)=(D+1)*(D-2))
    (h₀ : mult 2 (p*j)=D+1) (h₁ : mult 2 (p*j+j)=D)
    (hx : a (p*j)=(D-2)*a p) (hz : a (p*j+j)=(D-1)*a (p-1))
    (hs : 3≤s) (hs₁ : Odd s) (hl : s^2<p) :
    D≤a p-a (p-s) := by
  obtain ⟨z,ht,h₄,h₅,h₆⟩ :=
    reflected_divisors hp hp₀ he hu ha hD hy h₀ h₁ hx hz hs hs₁ hl
  have h₂ := OMA.A211384.prime_increment p hp₀ hp
  have hs₂ : s<p := by nlinarith
  have h₉ := increasing.monotone (show p-s+3≤p by omega)
  have h₁₀ := increasing (show p-s<p-s+1 by omega)
  have h₁₁ := increasing (show p-s+1<p-s+2 by omega)
  have h₁₂ := increasing (show p-s+2<p-s+3 by omega)
  have h₃ : a p-1=a (p-1) := by omega
  rw [←h₃] at h₅ h₆
  exact lower_side hD (show a p=(D+1)*(D-2)+1 by omega) (by omega) h₄ h₅ h₆
    ((Nat.dvd_lcm_left ..).trans ht)

#print axioms reflected_divisors
#print axioms reflected
end A211384Greedy
