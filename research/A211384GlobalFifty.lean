import A211384GlobalAmplify

/-!
# An improved alignment and the strict threshold fifty

If 2q≤3p, the early multiple b from GlobalLink satisfies
2(k−l)b≤5(n−1). Otherwise a grid of two, three or four suffices.
The bound a(10x)≥21a(x) fills the range of scales from 30 to 35.
-/

namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Adjacent
set_option maxHeartbeats 4000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 20000

private theorem compose {r s B C : ℕ} (hr : Scale r B) (hs : Scale s C)
    (h : 0<s) : Scale (r*s) (B*C) := by
  intro x hx
  rw [mul_assoc,mul_assoc]
  exact (Nat.mul_le_mul_left _ (hs _ hx)).trans (hr _ (Nat.mul_pos h hx))

private theorem extend {s C r D : ℕ} (hs : Scale s C)
    (h : s≤r) (hl : D+s≤C+r) : Scale r D := by
  intro x hx
  have h₀ : ∀ t, mult s x+t≤ mult (s+t) x := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have h' := increasing
        (Nat.mul_lt_mul_of_pos_right (show s+t<s+t.succ by omega) hx)
      rw [mult_eq,mult_eq (s+t.succ)] at h'
      have := Nat.lt_of_mul_lt_mul_right h'
      exact Nat.succ_le_of_lt (ih.trans_lt this)
  have h₁ := h₀ (r-s)
  rw [Nat.add_sub_of_le h] at h₁
  have h₂ := hs x hx
  rw [mult_eq] at h₂ ⊢
  have := Nat.le_of_mul_le_mul_right h₂ (pos _ hx)
  exact Nat.mul_le_mul_right _ (by omega)

theorem ten : Scale 10 21 := by
  intro x hx
  rw [mult_eq]
  apply Nat.mul_le_mul_right
  by_contra! h
  let f := fun i => mult i x
  have hm : StrictMono f := by
    intro i j hij
    have ht := increasing (Nat.mul_lt_mul_of_pos_right hij hx)
    rw [mult_eq,mult_eq j] at ht
    exact Nat.lt_of_mul_lt_mul_right ht
  have hd : ∀ {i j : ℕ}, i∣j → f i∣f j := by
    intro i j hij
    have ht := term_dvd (Nat.mul_dvd_mul_right hij x)
    rw [mult_eq,mult_eq j] at ht
    exact Nat.dvd_of_mul_dvd_mul_right (pos _ hx) ht
  have hs : ∀ {i C}, Scale i C → C≤f i := by
    intro i C hi
    have ht := hi x hx
    rw [mult_eq] at ht
    exact Nat.le_of_mul_le_mul_right ht (pos _ hx)
  have h₁ : 4≤f 3 := hs (fun _ h => triple h)
  have h₂ : 4*f 3≤f 9 := scale_mult hx (by decide : 0<3) (show Scale 3 4 from fun _ h => triple h)
  have h₃ := hm (by decide : 9<10)
  change f 10<21 at h
  have h₄ : f 3=4 := by omega
  have h₅ := hd (by decide : 3∣9)
  rw [h₄] at h₅
  have h₆ : f 9=16 := by omega
  have h₇ := hm (by decide : 8<9)
  have h₈ : 2*f 4≤f 8 := scale_mult hx (by decide : 0<4) (show Scale 2 2 by
    intro z hz
    rw [mult_eq]
    exact Nat.mul_le_mul_right _ (mult_lower hz 2))
  have h₉ : 6≤f 4 := hs four
  have h₁₀ : 2≤f 2 := mult_lower hx 2
  have h₁₁ := hm (by decide : 2<3)
  have h₁₂ := hd (by decide : 2∣4)
  have h₁₃ : f 4=6 := by
    by_contra! h'
    rw [show f 4=7 by omega] at h₁₂
    exact ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp h₁₂).elim (by omega) (by omega)
  have h₁₄ := hd (by decide : 4∣8)
  have h₁₅ := hd (by decide : 3∣6)
  rw [h₁₃] at h₁₄
  rw [h₄] at h₁₅
  have h₁₆ := hm (by decide : 6<8)
  have h₁₇ := hm (by decide : 5<6)
  have h₁₈ : 7≤f 5 := hs five
  have h₁₉ := hd (by decide : 5∣10)
  rw [show f 5=7 by omega] at h₁₉
  omega

theorem two_fifths {s D : ℕ} (h : 20≤ s) (hD : 2*D≤5*s+4) : Scale s D := by
  have h₀ : Scale 3 4 := fun _ h => triple h
  have h₁ : Scale 2 2 := by
    intro x hx
    rw [mult_eq]
    exact Nat.mul_le_mul_right _ (mult_lower hx 2)
  by_cases hs : s<30
  · exact extend twenty h (by omega)
  by_cases ht : s<36
  · exact extend (compose h₀ ten (by decide)) (by omega) (by omega)
  by_cases hu : s<40
  · exact extend (compose (compose h₀ h₀ (by decide)) four (by decide)) (by omega) (by omega)
  by_cases hv : s<60
  · exact extend (compose h₁ twenty (by decide)) (by omega) (by omega)
  exact extend (scaled_linear (show 60≤ s by omega)) le_rfl (by omega)

theorem closer {p q k l n U V s C : ℕ} (hp : 0<p) (hpq : p<q) (hu : Bad n)
    (ha : a n=a p*U) (hb : a (n-1)=a q*V)
    (hn : n=k*p) (hn' : n-1=l*q) (h : q<2*p)
    (hs : Scale s C) (h₀ : 5*s≤2*(k-l)) :
    V+C<U := by
  have h₁ : 0<l := Nat.pos_of_mul_pos_right (by rw [←hn'];have := hu.1;omega)
  have h₂ : k≤2*l := by
    have := Nat.mul_lt_mul_of_pos_left h h₁
    rw [←hn',←mul_assoc,mul_comm l 2] at this
    exact Nat.le_of_mul_le_mul_right (by omega : k*p≤2*l*p) hp
  by_cases h₃ : 3*((p+1)/2)≤q
  · have h₄ : 2*s≤l := by omega
    have h₅ : s*(2*(3*((p+1)/2)))<n := by
      rw [←mul_assoc,mul_comm s]
      exact (Nat.mul_le_mul h₄ h₃).trans_lt (by rw [←hn'];have := hu.1;omega)
    simpa only [mul_one] using grid (d:=1) hp hpq hu ha hb hs
      (by omega : p≤2*((p+1)/2)) h₃ h₅
  by_cases hsmall : 3*p<2*q
  · have h₄ : 3≤p := by omega
    have h₅ : 2*q=3*p+1 := by omega
    have h₆ := congrArg (fun z => l*z) h₅
    change l*(2*q)=l*(3*p+1) at h₆
    rw [mul_add,mul_one,mul_left_comm,mul_left_comm l 3,←hn'] at h₆
    by_cases h₇ : p=7
    · subst p
      have h₈ : q=11 := by omega
      subst q
      have h₉ : 4*s≤l := by omega
      have h₁₀ : s*(4*(5*2))<n := by
        rw [←mul_assoc,mul_comm s]
        exact (Nat.mul_le_mul h₉ (by omega : 5*2≤11)).trans_lt (by rw [←hn'];have := hu.1;omega)
      simpa only [mul_one] using grid (d:=1) hp hpq hu ha hb hs
        (by decide : 7≤4*2) (by omega : 5*2≤11) h₁₀
    have h₈ : 4*((p+2)/3)≤q := by
      by_cases h' : 13≤p
      · omega
      have : p≤12 := by omega
      interval_cases p <;> omega
    have h₉ : 3*s≤l := by
      by_contra! h'
      have h₁₀ : 11*l+1≤6*k := by omega
      have h₁₁ := Nat.mul_le_mul_right p h₁₀
      rw [add_mul,one_mul,mul_assoc 11,mul_assoc 6,←hn] at h₁₁
      have h₁₂ := Nat.mul_le_mul_left l h₄
      rw [mul_comm l 3] at h₁₂
      have : 2≤l := by omega
      omega
    have h₁₀ : s*(3*(4*((p+2)/3)))<n := by
      rw [←mul_assoc,mul_comm s]
      exact (Nat.mul_le_mul h₉ h₈).trans_lt (by rw [←hn'];have := hu.1;omega)
    simpa only [mul_one] using grid (d:=1) hp hpq hu ha hb hs
      (by omega : p≤3*((p+2)/3)) h₈ h₁₀
  obtain ⟨u,m,_,_,h₄,h₅,h₆,_⟩ := early_indices hp hpq hn hn' hu.1
  have h₇ : k≤l+l/2 := by
    have h' : 2*q≤3*p := by omega
    have h'' := Nat.mul_le_mul_left l h'
    rw [←mul_assoc,←mul_assoc l 3,mul_comm l 2,mul_comm l 3,
      mul_assoc 2,mul_assoc 3,←hn'] at h''
    have ht : 2*k≤3*l := by
      by_cases ht : 2<p
      · by_contra! he
        have hz := Nat.mul_le_mul_right p he
        rw [Nat.succ_mul,mul_assoc,mul_assoc 2,←hn] at hz
        omega
      have : p=2 := by omega
      omega
    omega
  have h₈ : 5*(s*m)≤5*l := by
    have := Nat.mul_le_mul_right m h₀
    rw [mul_assoc,mul_assoc 2] at this
    omega
  have h₉ := Nat.le_of_mul_le_mul_left h₈ (by decide : 0<5)
  have h₁₀ : s*((m+1-1)*((m+1)*u))<n := by
    rw [Nat.add_sub_cancel,←mul_assoc]
    exact (Nat.mul_le_mul h₉ h₅).trans_lt (by rw [←hn'];have := hu.1;omega)
  simpa only [mul_one] using grid hp hpq hu ha hb hs h₄ h₅ h₁₀

theorem fifty {p q k l n U V : ℕ} (hp : 0<p) (hpq : p<q) (hu : Bad n)
    (ha : a n=a p*U) (hb : a (n-1)=a q*V)
    (hn : n=k*p) (hn' : n-1=l*q) (hd : 50≤k-l) :
    V+(k-l)<U := by
  have h₀ := two_fifths (show 20≤2*(k-l)/5 by omega)
    (show 2*(k-l)≤5*(2*(k-l)/5)+4 by omega)
  by_cases h : q<2*p
  · exact closer hp hpq hu ha hb hn hn' h h₀ (by omega)
  have h₁ : 2*a p≤a q := by
    have h₁ := Nat.mul_le_mul_right (a p) (mult_lower hp 2)
    rw [←mult_eq] at h₁
    exact h₁.trans (increasing.monotone (le_of_not_gt h))
  have h₂ := hu.2.2.2.2
  have h₃ : 2*V<U := by
    apply Nat.lt_of_mul_lt_mul_left (a:=a p)
    rw [←mul_assoc,mul_comm (a p)]
    exact (Nat.mul_le_mul_right V h₁).trans_lt (by omega)
  have h₄ : 2*k≤U := by
    apply Nat.le_of_mul_le_mul_right _ (pos p hp)
    rw [mul_comm U,←ha,hn]
    exact two_fifths (by omega) (by omega) p hp
  omega

theorem best_power {p q k l n U V : ℕ} (hp : 0<p) (hpq : p<q) (hu : Bad n)
    (ha : a n=a p*U) (hb : a (n-1)=a q*V) (hn : n=k*p) (hn' : n-1=l*q) :
    (k-l)^186<5^186*(U-V)^133 := by
  by_cases h : k-l<3
  · have h₀ : V<U := quotient_gap (d:=0) hp hpq hu ha hb (by simp)
    exact (Nat.pow_lt_pow_left (by omega : k-l<5) (by decide : 186≠0)).trans_le
      (Nat.le_mul_of_pos_right _ (pow_pos (Nat.sub_pos_of_lt h₀) _))
  let s := 2*(k-l)/5
  have hs : 0<s := by unfold s;omega
  obtain ⟨C,hC,h₀⟩ := scaled_power hs
  have h₁ : V+C<U := by
    by_cases h' : q<2*p
    · exact closer hp hpq hu ha hb hn hn' h' hC (by unfold s;omega)
    have h₂ : 2*a p≤a q := by
      have h₁ := Nat.mul_le_mul_right (a p) (mult_lower hp 2)
      rw [←mult_eq] at h₁
      exact h₁.trans (increasing.monotone (le_of_not_gt h'))
    have h₃ := hu.2.2.2.2
    have h₄ : 2*V<U := by
      apply Nat.lt_of_mul_lt_mul_left (a:=a p)
      rw [←mul_assoc,mul_comm (a p)]
      exact (Nat.mul_le_mul_right V h₂).trans_lt (by omega)
    have h₅ : 2*C≤U := by
      apply Nat.le_of_mul_le_mul_right _ (pos p hp)
      rw [mul_comm U,←ha,hn,mul_assoc]
      have h₆ := Nat.mul_le_mul_right (a (s*p)) (mult_lower (Nat.mul_pos hs hp) 2)
      rw [←mult_eq] at h₆
      apply ((Nat.mul_le_mul_left 2 (hC p hp)).trans h₆).trans
      rw [←mul_assoc]
      exact increasing.monotone (Nat.mul_le_mul_right _ (by unfold s;omega))
    omega
  apply Nat.lt_of_mul_lt_mul_left (a:=2^186)
  rw [←mul_pow,mul_left_comm]
  apply (Nat.pow_lt_pow_left (show 2*(k-l)<5*(s+1) by unfold s;omega)
    (by decide : 186≠0)).trans_le
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (h₀.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))

#print axioms best_power
#print axioms ten
#print axioms two_fifths
#print axioms closer
#print axioms fifty
end A211384Global
