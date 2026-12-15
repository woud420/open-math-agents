import A211384ProngPlateau

/-!
# The quotient difference on an arbitrary prime crossing

Under a final width X, every t>p prime gives at a crossing
kt<(k+1)(t−1) two quotients U,U+c with 1≤c≤H.
Write Z=a(t−1). The two terms are U Z+U and U Z+c Z.
On a common doubling plateau d with k even one has d²∣c U Z.
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem center_bound {U V X Y Z H : ℕ} (h₀ : X=Y+1) (h₁ : X≤Z)
    (h₂ : U*(Z+1)<V*Z) (h₃ : V*Z≤U*(Z+1)+Y)
    (h₄ : U*(Z+1)<X*(Y*H+1)) :
    U<V ∧ V-U≤H ∧ U<(V-U)*Z := by
  have h₅ : U<V := Nat.lt_of_mul_lt_mul_right
    (show U*Z<V*Z by rw [mul_add,mul_one] at h₂;omega)
  have h₆ : U<Y*H+1 := Nat.lt_of_mul_lt_mul_left
    (show X*U<X*(Y*H+1) by
      rw [mul_comm X U]
      exact (Nat.mul_le_mul_left _ (show X≤Z+1 by omega)).trans_lt h₄)
  have h₇ : V-U≤H := by
    by_contra! h
    have h₈ := Nat.mul_le_mul (show H+1≤V-U by omega) h₁
    rw [Nat.sub_mul,add_mul,one_mul,h₀,mul_add,mul_one,mul_comm H] at h₈
    rw [mul_add,mul_one] at h₃
    omega
  rw [mul_add,mul_one] at h₂
  exact ⟨h₅,h₇,by rw [Nat.sub_mul];omega⟩

theorem center {p t k m l d : ℕ} (hp : p.Prime) (hp₀ : 3≤p)
    (hu : Bad (p^2)) (ht : t.Prime)
    (hw : a (p*(p-1))+a p=a (p^2)) (hpt : p<t)
    (hl : p*(p-1)≤k*t) (hm : k*t<(k+1)*(t-1))
    (hr : (k+1)*(t-1)<p^2)
    (he : 2∣k) (hm' : k*t=2*m) (hℓ : (k+1)*(t-1)=2*l)
    (hd : mult 2 m=d) (hd' : mult 2 l=d) :
    let U := mult k t
    let V := mult (k+1) (t-1)
    let Z := a (t-1)
    U<V ∧ V-U≤ scale p ∧ U<(V-U)*Z ∧ d^2∣(V-U)*(U*Z) ∧
    a (k*t)=U*Z+U ∧ a ((k+1)*(t-1))=U*Z+(V-U)*Z := by
  intro U V Z
  have h₀ := OMA.A211384.prime_increment t (by omega) ht
  have h₁ := OMA.A211384.prime_increment p hp₀ hp
  have h₂ := (scale_eq hp hp₀ hu).2
  have h₃ := hu.2.2.2.2
  have h₄ : a (p^2)=a p*(a (p-1)*scale p+1) := by
    rw [h₃,h₂,h₁];ring
  have h₅ := increasing.monotone hl
  have h₆ := increasing hm
  have h₇ := increasing hr
  have h₈ : a (k*t)=U*(Z+1) := by unfold U Z;rw [←h₀,mult_eq]
  have h₉ : a ((k+1)*(t-1))=V*Z := mult_eq ..
  rw [h₈,h₉] at h₆
  rw [h₈] at h₅
  rw [h₉] at h₇
  obtain ⟨h₁₀,h₁₁,h₁₂⟩ := center_bound (U:=U) (V:=V) (H:=scale p) h₁
    (increasing.monotone (show p≤t-1 by omega)) h₆ (by unfold Z at *;omega)
    (by unfold Z at *;omega)
  have h₁₃ : d∣U := by
    obtain ⟨r,hr'⟩ := he
    have h₁₄ : m=r*t := by rw [hr',mul_assoc] at hm';omega
    have h₁₅ := term_dvd (show t∣m by rw [h₁₄];exact dvd_mul_left ..)
    apply Nat.dvd_of_mul_dvd_mul_right (pos _ ht.pos)
    unfold U
    rw [←mult_eq,hm',mult_eq 2,hd]
    exact mul_dvd_mul dvd_rfl h₁₅
  have h₁₄ : d∣(V-U)*Z := by
    rw [Nat.sub_mul]
    apply Nat.dvd_sub _ (dvd_mul_of_dvd_left h₁₃ Z)
    rw [←h₉,hℓ,mult_eq 2,hd']
    exact dvd_mul_right ..
  refine ⟨h₁₀,h₁₁,h₁₂,?_,by rw [h₈,mul_add,mul_one],?_⟩
  · rw [sq,mul_left_comm];exact mul_dvd_mul h₁₃ h₁₄
  rw [h₉,Nat.sub_mul,Nat.add_sub_of_le (Nat.mul_le_mul_right _ h₁₀.le)]

#print axioms center
end A211384Prong
