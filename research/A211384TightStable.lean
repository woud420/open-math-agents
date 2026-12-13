import A211384TightAmplification

/-!
# A common multiplier on nested intervals

If Q(j,t) and Q(lj,t) remain unchanged from t−1 to t, the multiplier
for l is fixed at *every integer* in [j(t−1),jt], provided Q(lj,t)
is less than a(t−1). The j positive increments, multiplied by this
constant, all have a(l) as a divisor.
-/

namespace A211384Product
open Finset SuperGrowth OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 1400000

variable {j k l t u v m : ℕ}

private theorem pos (hn : 0<j) : 0<a j := hn.trans_le (increasing.id_le _)

private theorem qpos (hj : 0<j) (ht : 0<t) : 0<Q j t := by
  exact Nat.pos_of_mul_pos_right (show 0<Q j t*a t by rw [mul_Q];exact pos (Nat.mul_pos hj ht))

theorem fixed (hj : 0<j) (ht : 3≤t) (he : a t=a (t-1)+1)
    (h₁ : Q j t = Q j (t-1)) (h₂ : Q (l*j) t = Q (l*j) (t-1))
    (h₃ : Q (l*j) t < a (t-1)) (hm : Q (l*j) t = m * Q j t) :
    ∀ i, j*(t-1) ≤ i → i ≤ j*t → a (l*i)=m*a i := by
  have h₀ : 0<t-1 := by omega
  have hl : a (l*(j*(t-1)))=m*a (j*(t-1)) := by
    rw [←mul_assoc,←mul_Q,←h₂,hm,mul_assoc, h₁,mul_Q]
  have hu : a (l*(j*t))=m*a (j*t) := by
    rw [←mul_assoc,←mul_Q,hm,mul_assoc,mul_Q]
  have hΔ : a (l*(j*t))=a (l*(j*(t-1)))+Q (l*j) t := by
    rw [←mul_assoc,←mul_assoc,←mul_Q,←mul_Q (l*j),←h₂,he,mul_add,mul_one]
  intro i hi hi'
  have hh := increasing.monotone hi
  have hh' := increasing.monotone hi'
  have h₄ := increasing.monotone (Nat.mul_le_mul_left l hi)
  have h₅ := increasing.monotone (Nat.mul_le_mul_left l hi')
  have h₆ := h₃.trans_le (increasing.monotone (Nat.le_mul_of_pos_left (t-1) hj))
  have h₇ := pos (Nat.mul_pos hj h₀)
  have h₈ := Nat.mul_le_mul_left m hh
  have h₉ := Nat.mul_le_mul_left m hh'
  have h₁₀ := mul_Q l i
  rcases lt_trichotomy (Q l i) m with h|h|h
  · have hh₁ := Nat.mul_le_mul_right (a i) (show Q l i+1≤m by omega)
    rw [add_mul,one_mul] at hh₁
    omega
  · rw [←h,←h₁₀]
  have hh₁ := Nat.mul_le_mul_right (a i) (show m+1≤Q l i by omega)
  rw [add_mul,one_mul] at hh₁
  omega

private theorem many {X Y : ℕ} (hg : 0<Y)
    (h : ∀ i, u≤ i → i ≤ u+j → X∣Y*a i) :
    j*X≤(Y.gcd X)*(a (u+j)-a u) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h₀ := ih (fun i hi hi' => h i hi (by omega))
    have h₁ : X∣Y*(a (u+(j+1))-a (u+j)) := by
      rw [Nat.mul_sub]
      exact Nat.dvd_sub (h _ (by omega) le_rfl) (h _ (by omega) (by omega))
    have h₂ := Nat.dvd_gcd h₁ (dvd_mul_right X (a (u+(j+1))-a (u+j)))
    rw [Nat.gcd_mul_right] at h₂
    have h₃ := increasing (by omega : u+j<u+(j+1))
    have h₄ := increasing.monotone (by omega : u≤u+j)
    have h₅ := Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hg)
      (Nat.sub_pos_of_lt h₃)) h₂
    rw [Nat.succ_mul,show a (u+(j+1))-a u =
      a (u+j)-a u + (a (u+(j+1))-a (u+j)) by omega,mul_add]
    exact Nat.add_le_add h₀ h₅

theorem denominator (hj : 0<j) (hl : 0<l) (ht : 3≤t) (he : a t=a (t-1)+1)
    (h₁ : Q j t = Q j (t-1)) (h₂ : Q (l*j) t = Q (l*j) (t-1))
    (h₃ : Q (l*j) t < a (t-1)) :
    ∃ m, l≤m ∧ Q (l*j) t = m*Q j t ∧ j*a l ≤ Nat.gcd m (a l)*Q j t := by
  let m := Q l (j*t)
  have ht₀ : 0<t := by omega
  have hm : Q (l*j) t = m*Q j t := by
    apply Nat.eq_of_mul_eq_mul_right (pos ht₀)
    rw [mul_assoc,mul_Q,mul_Q,mul_assoc]
    exact (mul_Q l _).symm
  have hx : l≤m := by
    apply Nat.le_of_mul_le_mul_right _ (pos (Nat.mul_pos hj ht₀))
    unfold m
    rw [mul_Q]
    have hpos := Nat.mul_pos hj ht₀
    clear h₁ h₂ h₃ hm hl
    induction l with
    | zero => simp
    | succ l ih =>
      have h₀ := ih.trans_lt (increasing (Nat.mul_lt_mul_of_pos_right
        (Nat.lt_succ_self l) hpos))
      rw [←mul_Q (l+1)] at h₀ ⊢
      exact Nat.mul_le_mul_right _ (Nat.lt_of_mul_lt_mul_right h₀)
  refine ⟨m,hx,hm,?_⟩
  have hv : j*(t-1)+j=j*t := by rw [← Nat.mul_succ, show (t-1).succ=t by omega]
  have hu := many (j:=j) (u:=j*(t-1)) (hl.trans_le hx) (by
    intro i hi hi'
    rw [hv] at hi'
    rw [← fixed hj ht he h₁ h₂ h₃ hm i hi hi']
    exact term_dvd (dvd_mul_right ..))
  rw [hv,←mul_Q,←mul_Q j,←h₁,he,mul_add,mul_one,Nat.add_sub_cancel_left] at hu
  exact hu

theorem alternative (hu : 2≤u) (huv : u≤v) (hj : 2≤j) (hl : 2≤l)
    (hw : (l*j-1)*(v-u)≤u) {S : Finset ℕ} (hS : ∀ t∈S, t.Prime ∧ u<t ∧ t≤v) :
    (#S+2)*a u ≤ a (l*j*v) ∨
    ∃ r s m : ℕ, a j*r*a u ≤ a (j*v) ∧ a (l*j)*s*a u ≤ a (l*j*v) ∧
      l≤m ∧ m*(a j*r) = a (l*j)*s ∧
      j ≤ (a j*r).gcd (Q j l*s) ∧ j ≤ (Nat.gcd (a j) (Q j l))*(r*s) := by
  by_cases h : (#S+2)*a u ≤ a (l*j*v)
  · exact .inl h
  right
  have hl' : 0<l := by omega
  have hj' : 0<j := by omega
  have hk : 4≤l*j := Nat.mul_le_mul hl hj
  have hc : #S ≤ v-u := by
    rw [← Nat.card_Ioc]
    exact card_le_card (fun t ht => mem_Ioc.mpr (hS t ht).2)
  have hu' : #S+2 ≤ a u := by
    have := (Nat.mul_le_mul_right (v-u) (show 3≤l*j-1 by omega)).trans hw
    exact le_trans (show #S+2 ≤ u by omega) (increasing.id_le u)
  have hn : ¬ ∀ t∈S, ∃ i, 2 ≤ i ∧ i≤l*j ∧ a (i*(t-1))+a u≤a (i*t) := by
    intro hh
    exact h ((count (by omega : 0<u) (fun t ht => (hS t ht).2) hw hh).resolve_right
      (by omega))
  push Not at hn
  obtain ⟨t,ht,h₀⟩ := hn
  obtain ⟨htp,ht₁,ht₂⟩ := hS t ht
  have he := OMA.A211384.prime_increment t (by omega) htp
  have ha := increasing ht₁
  have hq {i : ℕ} (hi : i≤l*j) : Q i t < a (t-1) := by
    have h₁ : Q i t*a t < (#S+2)*a t := by
      rw [mul_Q]
      exact ((increasing.monotone (Nat.mul_le_mul hi ht₂)).trans_lt
        (lt_of_not_ge h)).trans_le (Nat.mul_le_mul_left _ ha.le)
    exact (Nat.lt_of_mul_lt_mul_right h₁).trans_le (hu'.trans
      (increasing.monotone (show u≤t-1 by omega)))
  have hs (i : ℕ) (hi : 2 ≤ i) (hi' : i≤l*j) :=
    stable (by omega : 0 < i) (by omega : 3≤t) he (hq hi')
      ((h₀ i hi hi').trans (Nat.add_lt_add_left ha _))
  have h₁ := hs j hj (Nat.le_mul_of_pos_left _ hl')
  have h₂ := hs (l*j) (by omega) le_rfl
  obtain ⟨m,hm,h₃,h₄⟩ := denominator hj' hl' (by omega) he h₁.1 h₂.1 (hq le_rfl)
  have ho := htp.pos
  have h₇ : a j ∣ Q j t := h₁.2
  have hw' : Q j t*a u ≤ a (j*v) := by
    exact (Nat.mul_le_mul_left _ ha.le).trans
      ((mul_Q j _).le.trans (increasing.monotone (Nat.mul_le_mul_left _ ht₂)))
  have hw'' : Q (l*j) t*a u ≤ a (l*j*v) := by
    exact (Nat.mul_le_mul_left _ ha.le).trans
      ((mul_Q (l*j) _).le.trans (increasing.monotone (Nat.mul_le_mul_left _ ht₂)))
  obtain ⟨r,hr⟩ := h₇
  obtain ⟨s,hs'⟩ := h₂.2
  refine ⟨r,s,m,by rwa [←hr],by rwa [←hs'], hm,by rw [←hr,←hs',h₃],?_⟩
  have h₈ : Q (l*j) t = a l * (Q j l*s) := by
    rw [←mul_assoc,mul_comm (a l),mul_Q,mul_comm j];exact hs'
  have h₉ : j ≤ Nat.gcd (a j*r) (Q j l*s) := by
    rw [←hr]
    apply Nat.le_of_mul_le_mul_right _ (pos hl')
    rw [←Nat.gcd_mul_right,mul_comm (Q j l*s),←h₈,h₃,Nat.gcd_comm,
      mul_comm (Q j t),Nat.gcd_mul_right]
    exact h₄
  refine ⟨h₉,h₉.trans ?_⟩
  have hr' : 0<r := Nat.pos_of_mul_pos_left (hr ▸ qpos hj' ho : 0<a j*r)
  have hs₀ : 0<s := Nat.pos_of_mul_pos_left (hs' ▸ qpos (Nat.mul_pos hl' hj') ho :
    0<a (l*j)*s)
  apply Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (pos hj'))
    (Nat.mul_pos hr' hs₀))
  rw [←Nat.gcd_mul_right]
  apply Nat.dvd_gcd
  · rw [← mul_assoc]
    exact (Nat.gcd_dvd_left ..).trans (dvd_mul_right ..)
  rw [mul_comm r s,←mul_assoc]
  exact (Nat.gcd_dvd_right ..).trans (dvd_mul_right ..)

theorem scaled (hu : 2≤u) (huv : u≤v) (hj : 2≤j) (hl : 2≤l)
    (hw : (l*j-1)*(v-u)≤u) {S : Finset ℕ} (hS : ∀ t∈S, t.Prime ∧ u<t ∧ t≤v) :
    (#S+2)*a u ≤ a (l*j*v) ∨ j*a j*a (l*j)*a u^2 ≤
      Nat.gcd (a j) (Q j l)*a (j*v)*a (l*j*v) := by
  refine (alternative hu huv hj hl hw hS).imp_right ?_
  rintro ⟨r,s,m,hr,hs,_,_,_,h₁⟩
  calc
    _ ≤ (Nat.gcd (a j) (Q j l)*(r*s))*a j*a (l*j)*a u^2 := by gcongr
    _ = Nat.gcd (a j) (Q j l)*(a j*r*a u)*(a (l*j)*s*a u) := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) hs

private theorem arith {A B r s m : ℕ} (hj : 2≤j) (hA : 0<A)
    (hp : B.Prime) (hc : A.Coprime B)
    (hm : j≤m) (he : m*(A*r)=A*B*s) (hd : j≤(A*r).gcd (B*s)) : j≤s := by
  have he' : m*r=B*s := by
    apply Nat.eq_of_mul_eq_mul_left hA
    rw [mul_left_comm,he,mul_assoc]
  by_cases h : B ∣ r
  · have h₀ : 0<r := by
      by_contra! hr
      rw [show r = 0 by omega,mul_zero] at he'
      rw [show r = 0 by omega,mul_zero,←he'] at hd
      simp at hd
      omega
    have h₁ := Nat.mul_le_mul hm (Nat.le_of_dvd h₀ h)
    rw [he',mul_comm B s] at h₁
    exact Nat.le_of_mul_le_mul_right h₁ hp.pos
  have hc' := hc.mul_left (hp.coprime_iff_not_dvd.mpr h).symm
  have hd' : (A*r).gcd (B*s) ∣ s :=
    (hc'.of_dvd_left (Nat.gcd_dvd_left ..)).dvd_of_dvd_mul_left (Nat.gcd_dvd_right ..)
  have hs : 0<s := by
    by_contra! hs
    rw [show s = 0 by omega,mul_zero] at he'
    have hr := (Nat.mul_eq_zero.mp he').resolve_left (by omega)
    simp [hr,show s=0 by omega] at hd
    omega
  exact hd.trans (Nat.le_of_dvd hs hd')

theorem prime_factor (hu : 2≤u) (huv : u≤v) (hj : 2≤j)
    (hw : (j*j-1)*(v-u)≤u) {S : Finset ℕ} (hS : ∀ t∈S, t.Prime ∧ u<t ∧ t≤v)
    (hp : (Q j j).Prime) (hc : (a j).Coprime (Q j j)) :
    min (j*a (j*j)) (#S+2) * a u ≤ a (j*j*v) := by
  rcases alternative hu huv hj hj hw hS with h|⟨r,s,m,_,hs,hm,he,hd,_⟩
  · exact (Nat.mul_le_mul_right _ (min_le_right ..)).trans h
  have he' : m*(a j*r) = a j*Q j j*s := by rw [mul_comm (a j) (Q j j),mul_Q];exact he
  have h := arith hj (pos (by omega)) hp hc hm he' hd
  exact (Nat.mul_le_mul_right _ (min_le_left ..)).trans
    ((Nat.mul_le_mul_right _ ((mul_comm j _).le.trans (Nat.mul_le_mul_left _ h))).trans hs)

end A211384Product

#print axioms A211384Product.prime_factor
