import A211384ProngBoxes

/-!
# Two disjoint prime crossings exclude the short exact case

A crossing for t is [kt,(k+1)(t−1)] within the last p indices before p²,
with k a multiple of four. Each crossing has to go from quotient g+3
to quotient g+2. Two disjoint crossings are therefore impossible.
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem box_drop {p j g t k : ℕ} (hp : p.Prime) (hp₀ : 3≤p)
    (hu : Bad (p^2)) (hj : p-1=2*j) (ha : a (p^2)=a p^2)
    (hg : 3∣g) (hg₀ : 3≤g)
    (hy : a (p-1)=g*(g+3))
    (hx : a (p*j)=g*a p) (hz : a (p*j+j)=g*((g+2)^2-1))
    (h₀ : mult 2 (p*j)=g+3) (h₁ : mult 2 (p*j+j)=g+2)
    (ht : t.Prime) (hpt : p<t)
    (hl : p*(p-1)≤k*t) (hm : k*t<(k+1)*(t-1))
    (hr : (k+1)*(t-1)<p^2) (hk : 4∣k) :
    ∃ m l, k*t=2*m ∧ (k+1)*(t-1)=2*l ∧ mult 2 m=g+3 ∧ mult 2 l=g+2 := by
  have h₂ := OMA.A211384.prime_increment p hp₀ hp
  have h₃ : a (p^2-1)=a (p-1)*(a p+1) := by
    have h₄ := hu.2.2.2.2
    rw [ha,h₂] at h₄
    rw [h₂];nlinarith only [h₄]
  have hw : a (p*(p-1))+a p=a (p^2) := by
    rw [ha,exact_start hp hp₀ ha,h₂];ring
  have hs : a (p^2)≤a t^2 := by rw [ha];exact Nat.pow_le_pow_left (increasing hpt).le _
  obtain ⟨r,hk'⟩ : 2∣k := by omega
  have hr' : 2∣r := by omega
  have hkt : k*t=2*(r*t) := by rw [hk',mul_assoc]
  have ht' : 2∣t-1 := by obtain ⟨m,hm⟩ := ht.odd_of_ne_two (by omega);omega
  obtain ⟨l,hℓ⟩ := dvd_mul_of_dvd_right ht' (k+1)
  refine ⟨r*t,l,hkt,hℓ,?_⟩
  obtain ⟨hb,he,_⟩ := half_indices hp₀ hj
  let b := p*j
  let e := b+j
  have h₄ : b≤r*t := by unfold b;omega
  have h₅ : r*t<l := by omega
  have h₆ : l≤e := by unfold e b;omega
  have h₇ : p≤b := Nat.le_mul_of_pos_right p (by omega)
  have h₈ : a (2*e)≤a (2*b)+a b := by
    have := increasing (show p-1<b by omega)
    change 2*e=p^2-1 at he
    change 2*b=p*(p-1) at hb
    have hhh := hu.2.2.2.2
    rw [he,hb];omega
  have h₉ : mult 2 l≤ mult 2 (r*t) := by
    apply narrow_decrease h₅ _ (by decide) (by omega)
    have h₉' := increasing.monotone (Nat.mul_le_mul_left 2 h₄)
    have h₉'' := increasing.monotone (Nat.mul_le_mul_left 2 h₆)
    have := increasing.monotone (h₄.trans h₅.le)
    omega
  have h₁₀ := middle_bound hb he hp₀ (exact_start hp hp₀ ha) h₃ h₀ h₁
    (by omega) h₄ (h₅.le.trans h₆)
  have h₁₁ := middle_bound hb he hp₀ (exact_start hp hp₀ ha) h₃ h₀ h₁
    (by omega) (h₄.trans h₅.le) h₆
  have h₁₂ : mult 2 l≠mult 2 (r*t) := by
    intro heq
    obtain ⟨w,q,hw₀,hw',he',he''⟩ := box_residue hp₀ ht hw hs hpt hl hm hr hk' hr' hℓ rfl heq
    have h₁₃ := increasing (h₅.trans_le h₆)
    have h₁₄ := increasing (show p-1<t by omega)
    have h₁₅ : w≤g := by
      have h₁₆ : a (p*j+j)=(g+1)*a (p-1) := by
        rw [hz,hy,show (g+2)^2=g^2+4*g+3+1 by ring,Nat.add_sub_cancel];ring
      by_contra! h
      have h₁₇ := Nat.mul_le_mul (show g+1≤w by omega) h₁₄.le
      change a (r*t)<a (p*j+j) at h₁₃
      rw [h₁₆,he',mul_comm (a t)] at h₁₃
      omega
    apply short_box (q:=q) (z:=a (r*t)) hg hw' hw₀ h₁₅
    rcases h₁₀ with ⟨h',h⟩|⟨h',h⟩
    · left
      have h₁₆ : b<r*t := by
        rcases h₄.eq_or_lt with h₁₇|h₁₇
        · change p*j=r*t at h₁₇
          have h₁₈ : t∣p*j := by rw [h₁₇];exact dvd_mul_left ..
          rcases ht.dvd_mul.mp h₁₈ with h'|h'
          · have := Nat.le_of_dvd hp.pos h';omega
          have := Nat.le_of_dvd (by omega : 0<j) h';omega
        exact h₁₇
      have h₁₇ := increasing h₁₆
      change a (p*j)<a (r*t) at h₁₇
      rw [hx,h₂,hy] at h₁₇
      rw [hx,h₂,hy,Nat.mul_div_cancel _ (by omega : 0<g+3)] at h
      rw [h'] at he''
      exact ⟨he'',h₁₇,h⟩
    right
    have h₁₆ : a (p-1)/(g+2)≤g := by
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul (by omega : 0<g+2)).mpr
      rw [hy];nlinarith
    change a (r*t)<a (p*j+j) at h₁₃
    rw [hz] at h₁₃ h
    rw [h'] at he''
    exact ⟨he'',h₁₃,by omega⟩
  rcases h₁₀ with h|h <;> rcases h₁₁ with h'|h' <;> have := h.1 <;> have := h'.1 <;> omega

#print axioms box_drop
end A211384Prong
