import A211384ProngFirstBox

/-!
# A crossing inside an initial scaled step forces an earlier large modulus

When c divides j, put i=j/c and s=cp+1. If a prime crossing with
k divisible by four fits inside [2b,2b+2i], the step at s must be
composite. More precisely a(s−1)<u M(s), where u is the first doubling
quotient in the half interval. This needs no bound on the drop size.
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem initial_step {p j k t c i : ℕ} (hp : p.Prime) (hj₀ : 3≤j)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (ha : a (p^2)=a p^2)
    (hne : mult 2 (p*j)≠mult 2 (p*j+j))
    (hs' : a (p*j+j)-a (p*j)≤a (p-1))
    (ht : t.Prime) (hpt : p<t)
    (hl : p*(p-1)<k*t) (hm : k*t<(k+1)*(t-1))
    (hk : 4∣k) (hc : j=c*i)
    (hr : (k+1)*(t-1)≤p*(p-1)+2*i) :
    let u := mult 2 (p*j)
    let s := c*p+1
    ¬s.Prime ∧ a (c*p)<u*(a s-a (c*p)) ∧ a (c*p)<u*M s := by
  intro u s
  have hp₀ : 3≤p := by omega
  obtain ⟨hb,he,_⟩ := half_indices hp₀ hj
  have h₀ : 0<c*i := by omega
  have h₁ := Nat.pos_of_mul_pos_right h₀
  have h₂ := Nat.pos_of_mul_pos_left h₀
  have h₃ : i≤j := hc.symm ▸ Nat.le_mul_of_pos_left i h₁
  have h₄ : p<s := Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ h₁)
  have h₅ : i*(s-1)=p*j := by unfold s;rw [Nat.add_sub_cancel,hc];ring
  have h₆ : i*s=p*j+i := by unfold s;rw [hc];ring
  have h₇ : 2∣t-1 := by obtain ⟨m,hm⟩ := ht.odd_of_ne_two (by omega);omega
  obtain ⟨l,hl'⟩ := dvd_mul_of_dvd_right h₇ (k+1)
  have h₈ := initial_box hp hj₀ hu hj ha hne hs' ht hpt hl hm (by omega) hk hl'
  have h₉ : mult 2 (i*s)≤ mult 2 l := by
    have h₁₀ : l≤ i*s := by omega
    rcases h₁₀.eq_or_lt with h|h
    · rw [h]
    apply narrow_decrease h _ (by decide) (by omega)
    have h₁₁ := increasing (show 2*(i*s)<p^2 by omega)
    have h₁₂ := increasing (show p*(p-1)<2*l by omega)
    have h₁₃ := increasing (show p< i*s by
      have := Nat.le_mul_of_pos_right p (by omega : 0<j);omega)
    have h₁₄ : a (p*(p-1))+a p=a (p^2) := by
      rw [ha,exact_start hp hp₀ ha,OMA.A211384.prime_increment p hp₀ hp];ring
    omega
  have h₁₀ : u≤a (p-1) := by
    obtain ⟨_,hd,_⟩ := limits hp hp₀ hu hj
      (show a (p*(p-1))=a (p-1)*(a p*1) by rw [mul_one,exact_start hp hp₀ ha])
    rw [mul_one] at hd
    have h₁₁ := mult_lower (by omega : 0<j) 2
    have h₁₂ : a (p-1)=mult 2 j*a j := by rw [hj];exact mult_eq ..
    exact (Nat.le_of_dvd (by omega : 0< mult 2 j) hd).trans (h₁₂ ▸
      Nat.le_mul_of_pos_right _ (pos _ (by omega)))
  have h₁₁ := increasing (show p-1<s-1 by omega)
  have h₁₂ := increasing (show p-1<s by omega)
  obtain ⟨_,hh,_,hpr⟩ := aligned_jump (b:=p*j) (e:=p*j+j) (i:=i) (t:=s)
    (by have := Nat.le_mul_of_pos_right p (by omega : 0<j);omega)
    (by omega) h₅.ge (by omega) (by omega) (by rw [h₅];omega)
  have h₁₃ := hh.trans_le (Nat.mul_le_mul_right _
    (show mult 2 (i*s)≤u from (h₉.trans_lt h₈).le))
  have h₁₄ := h₁₃.trans_le (Nat.mul_le_mul_left _ (greedy s (by omega)))
  have h₁₅ : s-1=c*p := by unfold s;omega
  rw [h₁₅] at h₁₃ h₁₄
  exact ⟨hpr ((h₉.trans_lt h₈).le.trans (h₁₀.trans h₁₁.le)),h₁₃,h₁₄⟩

#print axioms initial_step
end A211384Prong
