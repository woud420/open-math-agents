import A211384ProngSharp

/-!
# A crossing where the endpoint has a known doubling quotient

At a bad prime square p² with final width X=a(p), let t>p be prime
and p(p−1)≤kt<(k+1)(t−1)<p². If a(p²)≤a(t)² the two quotients
are consecutive. For k odd the second one inherits the full doubling
quotient from the half-index (k+1)(t−1)/2. Any divisor it has in
common with a(k) must divide a(t), and so be coprime to a(t−1).
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem consecutive {p t k : ℕ} (ht : t.Prime) (hp : 3≤p)
    (hw : a (p*(p-1))+a p=a (p^2))
    (hs : a (p^2)≤a t^2)
    (hpt : p<t) (hl : p*(p-1)≤k*t)
    (hm : k*t<(k+1)*(t-1)) (hr : (k+1)*(t-1)<p^2) :
    ∃ u, a (k*t)=a t*u ∧ a ((k+1)*(t-1))=a (t-1)*(u+1) := by
  have h₀ := OMA.A211384.prime_increment t (by omega) ht
  have h₁ := increasing.monotone hl
  have h₂ := increasing hm
  have h₃ := increasing hr
  have h₄ := increasing.monotone (show p≤t-1 by omega)
  obtain ⟨u,hh⟩ := term_dvd (dvd_mul_left t k)
  obtain ⟨v,hv⟩ := term_dvd (dvd_mul_left (t-1) (k+1))
  have h₅ : u<a t := Nat.lt_of_mul_lt_mul_left (show a t*u<a t*a t by
    rw [←hh,←sq];omega)
  have h₆ : u<v := Nat.lt_of_mul_lt_mul_left (show a (t-1)*u<a (t-1)*v by
    rw [←hv];exact (Nat.mul_le_mul_right _ (by omega : a (t-1)≤a t)).trans_lt (hh ▸ h₂))
  rw [h₀,add_mul,one_mul] at hh
  have h₇ : v<u+2 := Nat.lt_of_mul_lt_mul_left (show a (t-1)*v<a (t-1)*(u+2) by
    rw [mul_add];omega)
  rw [show v=u+1 by omega] at hv
  refine ⟨u,?_,hv⟩
  rwa [h₀,add_mul,one_mul]

theorem even_end {p t k m : ℕ} (hp : 3≤p) (ht : t.Prime)
    (hw : a (p*(p-1))+a p=a (p^2))
    (hs : a (p^2)≤a t^2)
    (hpt : p<t) (hl : p*(p-1)≤k*t)
    (hm : k*t<(k+1)*(t-1)) (hr : (k+1)*(t-1)<p^2)
    (he : k+1=2*m) :
    (mult 2 (m*(t-1))).gcd (a k) ∣ a t := by
  obtain ⟨u,h,h'⟩ := consecutive ht hp hw hs hpt hl hm hr
  let v := mult 2 (m*(t-1))
  rw [he,mul_assoc,mult_eq 2,mul_comm (a (t-1))] at h'
  have h₀ : v*a (m*(t-1))=(u+1)*a (t-1) := h'
  have h₁ : v∣u+1 := by
    apply Nat.dvd_of_mul_dvd_mul_right (pos _ (by omega : 0<t-1))
    rw [←h₀]
    exact mul_dvd_mul dvd_rfl (term_dvd (dvd_mul_left ..))
  have h₂ : a k ∣ a t*u := by rw [←h];exact term_dvd (dvd_mul_right ..)
  have h₃ := dvd_mul_of_dvd_right ((Nat.gcd_dvd_left v (a k)).trans h₁) (a t)
  rw [mul_add,mul_one] at h₃
  exact (Nat.dvd_add_right ((Nat.gcd_dvd_right ..).trans h₂)).mp h₃

#print axioms consecutive
#print axioms even_end
end A211384Prong
