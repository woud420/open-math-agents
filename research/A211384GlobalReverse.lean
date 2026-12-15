import A211384GlobalFifty

/-!
# Effective estimates in the reverse orientation

Write n−1=kp, n=lq with p<q, U=a(n−1)/a(p), V=a(n)/a(q).
The scale s=⌊2(k−l)/5⌋ gives U−V > C if a(sx)≥Ca(x) for
all positive x and C≥2. Equality would force successive earlier terms,
hence q=p+1. Then the stronger scale 2s is available.
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Adjacent
set_option maxHeartbeats 3500000

private theorem rev_grid {p q n U V s C m u : ℕ} (hp : 2≤p) (hpq : p<q) (hu : Bad n)
    (ha : a (n-1)=a p*U) (hb : a n=a q*V) (hs : Scale s C)
    (hm : p≤ m*u) (hj : (m+1)*u≤q) (hl : s*(m*((m+1)*u))≤n) :
    V+C≤U ∧ (V+C=U → 1<C → a q=a p+1) := by
  have h₀ : 0< m*u := by omega
  have h₁ := Nat.pos_of_mul_pos_right h₀
  have h₂ := Nat.pos_of_mul_pos_left h₀
  have h₃ : 0< m*((m+1)*u) := by positivity
  have hd : m*u∣m*((m+1)*u) := by rw [mul_left_comm];exact dvd_mul_left ..
  obtain ⟨e,he⟩ := term_dvd hd
  obtain ⟨f,hf⟩ := term_dvd (dvd_mul_left ((m+1)*u) m)
  have hf₀ := Nat.pos_of_mul_pos_left (by rw [←hf];exact pos _ h₃ : 0<a ((m+1)*u)*f)
  have hi := increasing (Nat.mul_lt_mul_of_pos_right (show m< m+1 by omega) h₂)
  have hef : f<e := Nat.lt_of_mul_lt_mul_left (show a (m*u)*f<a (m*u)*e by
    rw [←he,hf];exact Nat.mul_lt_mul_of_pos_right hi hf₀)
  have h₄ := Nat.mul_le_mul_left C (Nat.mul_le_mul (increasing.monotone hm) hef)
  have h₅ := Nat.mul_le_mul_right f (increasing.monotone hj)
  have h₆ := (hs _ h₃).trans (increasing.monotone hl)
  rw [←he,mul_left_comm C,Nat.mul_succ] at h₄
  have hp' : p≤a p := increasing.id_le p
  have h₇ := hu.2.2.2.2
  have h₈ : C*f+C≤U := by
    by_contra! h'
    have h₉ := Nat.mul_le_mul_left (a p) h'
    rw [Nat.mul_succ] at h₉
    omega
  have h₉ := Nat.mul_le_mul (increasing.monotone hm) hef
  rw [←he,hf,Nat.mul_succ] at h₉
  have h₁₀ : a p≤f*(a q-a p) := by
    have h' := Nat.mul_le_mul_right f (increasing.monotone hm)
    rw [mul_comm,Nat.sub_mul]
    omega
  have h₁₁ := Nat.mul_le_mul_left C h₁₀
  rw [←mul_assoc] at h₁₁
  by_cases hu' : V+C<U
  · exact ⟨hu'.le,fun h => (hu'.ne h).elim⟩
  have h₁₃ : C*f≤V := by omega
  have h₁₄ := Nat.mul_le_mul_right (a q-a p) h₁₃
  have h₁₅ : a p*V+C*a p≤a q*V := by
    rw [Nat.mul_sub V] at h₁₄
    have h₁₆ := Nat.mul_le_mul_left V (increasing hpq).le
    rw [mul_comm V (a q),mul_comm V (a p)] at h₁₄ h₁₆
    omega
  have h₁₆ : V+C≤U := by
    by_contra! h'
    have h₁₇ := Nat.mul_le_mul_left (a p) h'
    rw [Nat.mul_succ,mul_add,mul_comm (a p) C] at h₁₇
    omega
  refine ⟨h₁₆,?_⟩
  intro heq hc
  have h₁₇ : V*(a q-a p)=C*a p+1 := by
    rw [←heq,mul_add,mul_comm (a p) C] at ha
    rw [Nat.mul_sub,mul_comm V (a q),mul_comm V (a p)]
    omega
  have h₁₈ : f*(a q-a p)=a p := by
    by_contra! h'
    have ht := Nat.mul_le_mul_left C (show a p+1≤f*(a q-a p) by omega)
    rw [Nat.mul_succ,←mul_assoc] at ht
    omega
  have h₁₉ := Nat.dvd_sub (dvd_mul_left (a q-a p) V)
    (dvd_mul_of_dvd_right (show a q-a p∣a p from ⟨f,by rw [mul_comm,h₁₈]⟩) C)
  rw [h₁₇,Nat.add_sub_cancel_left,Nat.dvd_one] at h₁₉
  omega

private theorem rev_near {p q k l n U V s C : ℕ} (hp : 2≤p) (hpq : p<q)
    (hu : Bad n) (ha : a (n-1)=a p*U) (hb : a n=a q*V)
    (hn : n-1=k*p) (hn' : n=l*q) (h : q<2*p) (hk : l<k)
    (hs : Scale s C) (h₀ : 5*s≤2*(k-l)) :
    V+C≤U ∧ (V+C=U → 1<C → a q=a p+1) := by
  have h₁ : 0<l := Nat.pos_of_mul_pos_right (by rw [←hn'];have := hu.1;omega)
  have h₂ : k≤2*l := by
    have := Nat.mul_lt_mul_of_pos_left h h₁
    rw [←hn',←mul_assoc,mul_comm l 2] at this
    exact Nat.le_of_mul_le_mul_right (by omega : k*p≤2*l*p) (by omega)
  by_cases h₃ : 3*((p+1)/2)≤q
  · have h₄ : 2*s≤l := by omega
    exact rev_grid hp hpq hu ha hb hs (by omega : p≤2*((p+1)/2)) h₃ (by
      rw [←mul_assoc,mul_comm s,hn']; exact Nat.mul_le_mul h₄ h₃)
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
      exact rev_grid hp hpq hu ha hb hs (by decide : 7≤4*2) (by decide : 5*2≤11) (by
        rw [←mul_assoc,mul_comm s,hn'];exact Nat.mul_le_mul h₉ (by decide))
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
      omega
    exact rev_grid hp hpq hu ha hb hs (by omega : p≤3*((p+2)/3)) h₈ (by
      rw [←mul_assoc,mul_comm s,hn'];exact Nat.mul_le_mul h₉ h₈)
  have h₇ : 2*k≤3*l := by
    have h' : 2*q≤3*p := by omega
    have h'' := Nat.mul_le_mul_left l h'
    rw [mul_left_comm,mul_left_comm l 3,←hn'] at h''
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<p)
    rw [mul_assoc,←hn,mul_assoc]
    omega
  let u := (q-p+1)/2
  have h₈ : 0<u := by unfold u;omega
  let m := (p-1)/u+1
  have h₉ := Nat.lt_div_mul_add (a:=p-1) h₈
  have h₁₀ := Nat.div_mul_le_self (p-1) u
  have h₁₁ : p≤ m*u ∧ (m+1)*u≤q := by
    have h' := (show 2*u≤q-p+1 by unfold u;omega)
    unfold m
    simp only [add_mul,one_mul]
    omega
  have h₁₂ : (k-l)*m≤2*l+(k-l) := by
    have h' := Nat.mul_le_mul_left l (show q-p≤2*u by unfold u;omega)
    have h'' : (k-l)*(p-1)≤l*(q-p) := by
      rw [Nat.mul_sub,mul_one,Nat.sub_mul,←hn,Nat.mul_sub,←hn']
      omega
    rw [←mul_assoc,mul_comm l 2] at h'
    have he := Nat.mul_le_mul_left (k-l) h₁₀
    rw [←mul_assoc] at he
    have he' := Nat.le_of_mul_le_mul_right (he.trans (h''.trans h')) h₈
    unfold m
    rw [mul_add,mul_one]
    exact Nat.add_le_add_right he' _
  have h₁₃ : 5*(s*m)≤5*l := by
    have := Nat.mul_le_mul_right m h₀
    rw [mul_assoc,mul_assoc 2] at this
    omega
  have h₁₄ := Nat.le_of_mul_le_mul_left h₁₃ (by decide : 0<5)
  exact rev_grid hp hpq hu ha hb hs h₁₁.1 h₁₁.2 (by
    rw [←mul_assoc,hn'];exact Nat.mul_le_mul h₁₄ h₁₁.2)

theorem reverse_scale {p q k l n U V s C : ℕ} (hp : 2≤p) (hpq : p<q)
    (hu : Bad n) (ha : a (n-1)=a p*U) (hb : a n=a q*V)
    (hn : n-1=k*p) (hn' : n=l*q) (hs₀ : 0<s)
    (hs : Scale s C) (h₀ : 5*s≤2*(k-l)) :
    V+C≤U ∧ (1<C → V+C<U) := by
  by_cases h : q<2*p
  · obtain ⟨h₁,h₂⟩ := rev_near hp hpq hu ha hb hn hn' h (by omega) hs h₀
    refine ⟨h₁,?_⟩
    intro hc
    by_contra! h'
    have h₃ := h₂ (by omega) hc
    have h₄ : q=p+1 := by
      by_contra! ht
      have := increasing (show p+1<q by omega)
      have := increasing (show p<p+1 by omega)
      omega
    have h₅ : Scale (2*s) (2*C) := by
      intro x hx
      have h₆ := Nat.mul_le_mul_right (a (s*x)) (mult_lower (Nat.mul_pos hs₀ hx) 2)
      rw [←mult_eq] at h₆
      rw [mul_assoc,mul_assoc]
      exact (Nat.mul_le_mul_left 2 (hs _ hx)).trans h₆
    have h₆ := rev_grid hp hpq hu ha hb h₅ (m:=p) (u:=1)
      (by omega) (by omega) (by
        rw [mul_one,←h₄,←mul_assoc,hn']
        apply Nat.mul_le_mul_right
        have := Nat.mul_le_mul_right p (show 2*s≤k-l by omega)
        rw [Nat.sub_mul,←hn] at this
        rw [h₄,mul_add,mul_one] at hn'
        omega)
    omega
  have h₁ : 2*a p≤a q := by
    have h₁ := Nat.mul_le_mul_right (a p) (mult_lower (by omega : 0<p) 2)
    rw [←mult_eq] at h₁
    exact h₁.trans (increasing.monotone (le_of_not_gt h))
  have h₂ := hu.2.2.2.2
  have h₃ : 2*V≤U := by
    by_contra! h'
    have h₄ := Nat.mul_le_mul_left (a p) h'
    rw [Nat.mul_succ,←mul_assoc,mul_comm (a p) 2] at h₄
    have := Nat.mul_le_mul_right V h₁
    have hp' : p≤a p := increasing.id_le p
    omega
  have h₄ : 2*C<U := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a p)
    rw [mul_comm U,←ha,hn,mul_assoc]
    have h₅ := Nat.mul_le_mul_right (a (s*p)) (mult_lower (by positivity : 0<s*p) 2)
    rw [←mult_eq] at h₅
    apply ((Nat.mul_le_mul_left 2 (hs p (by omega))).trans h₅).trans_lt
    rw [←mul_assoc]
    exact increasing (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
  omega

theorem reverse_fifty {p q k l n U V : ℕ} (hp : 2≤p) (hpq : p<q)
    (hu : Bad n) (ha : a (n-1)=a p*U) (hb : a n=a q*V)
    (hn : n-1=k*p) (hn' : n=l*q) (hd : 50≤k-l) :
    V+(k-l)<U := by
  have h₀ := two_fifths (show 20≤2*(k-l)/5 by omega)
    (show 2*(k-l)≤5*(2*(k-l)/5)+4 by omega)
  exact (reverse_scale hp hpq hu ha hb hn hn' (by omega) h₀ (by omega)).2 (by omega)

theorem reverse_power {p q k l n U V : ℕ} (hp : 2≤p) (hpq : p<q)
    (hu : Bad n) (ha : a (n-1)=a p*U) (hb : a n=a q*V)
    (hn : n-1=k*p) (hn' : n=l*q) (hk : 2≤k) :
    (k-l)^186<5^186*(U-V)^133 := by
  have h₀ : V<U := by
    have h₁ := hu.2.2.2.2
    have h₂ := increasing hpq
    have h₃ := Nat.pos_of_mul_pos_left (show 0<a q*V by
      rw [←hb];exact pos _ (by have := hu.1;omega))
    have h₄ : V≤U := by
      have := Nat.mul_lt_mul_of_pos_right h₂ h₃
      exact Nat.le_of_mul_le_mul_left (by omega : a p*V≤a p*U) (pos _ (by omega))
    by_contra! h'
    have h₅ := Nat.dvd_sub (show U∣a n by rw [hb,show U=V by omega];exact dvd_mul_left ..)
      (show U∣a (n-1) by rw [ha];exact dvd_mul_left ..)
    rw [show a n-a (n-1)=1 by omega,Nat.dvd_one] at h₅
    have h₆ := increasing (show p<n-1 from by
      rw [hn]
      simpa using Nat.mul_lt_mul_of_pos_right hk (by omega : 0<p))
    rw [ha,h₅,mul_one] at h₆
    omega
  by_cases h : k-l<3
  · exact (Nat.pow_lt_pow_left (by omega : k-l<5) (by decide : 186≠0)).trans_le
      (Nat.le_mul_of_pos_right _ (pow_pos (Nat.sub_pos_of_lt h₀) _))
  let s := 2*(k-l)/5
  have hs : 0<s := by unfold s;omega
  obtain ⟨C,hC,h₁⟩ := scaled_power hs
  have h₂ := (reverse_scale hp hpq hu ha hb hn hn' hs hC (by unfold s;omega)).1
  apply Nat.lt_of_mul_lt_mul_left (a:=2^186)
  rw [←mul_pow,mul_left_comm]
  apply (Nat.pow_lt_pow_left (show 2*(k-l)<5*(s+1) by unfold s;omega)
    (by decide : 186≠0)).trans_le
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (h₁.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))

#print axioms reverse_scale
#print axioms reverse_fifty
#print axioms reverse_power
end A211384Global
