import A211384AdjacentSquare
import A211384ScaleTransfer

/-!
# Alignment in both orientations, with no primality assumptions
-/
namespace A211384Adjacent
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem reverse_link {n p q k l : ℕ} (hp : 2≤p) (hpq : p<q)
    (hn : n=k*q) (hn' : n-1=l*p) (hl : k+2≤l) :
    ∃ x y b, p≤x ∧ x<y ∧ y≤q ∧ 0<b ∧ b≤n ∧ x∣b ∧ y∣b := by
  let u := (q-p+1)/2
  let m := (p-1)/u+1
  have hu : 0<u := by unfold u;omega
  have h₀ := Nat.mul_le_mul_right p hl
  rw [add_mul,←hn'] at h₀
  have h₁ : k*q≤k*(p+2*u) := Nat.mul_le_mul_left _ (by unfold u;omega)
  rw [mul_add,mul_left_comm k 2,←hn] at h₁
  have hm : m≤k := (Nat.div_lt_iff_lt_mul hu).mpr (by omega)
  have h₂ := Nat.lt_div_mul_add (a:=p-1) hu
  have h₃ := Nat.div_mul_le_self (p-1) u
  have h₄ : p≤m*u ∧ (m+1)*u≤q := by
    unfold m
    simp only [add_mul,one_mul]
    have : 2*u≤q-p+1 := by unfold u;omega
    omega
  have h₅ : m*((m+1)*u)≤n := (Nat.mul_le_mul hm h₄.2).trans_eq hn.symm
  have hm₀ : 0<m := Nat.succ_pos _
  refine ⟨_,_,_,h₄.1,Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self m) hu,h₄.2,
    by positivity,h₅,?_,dvd_mul_left ..⟩
  rw [mul_left_comm]
  exact dvd_mul_left ..


theorem reverse_alignment {n p q k l U : ℕ} (hp : 2≤p) (hpq : p<q)
    (hu : Bad n) (hn : n=k*q) (hn' : n-1=l*p) (hk : 2≤k)
    (ha : a n=a q*U) (hb : a (n-1)=a p*(U+1)) : l=k+1 := by
  have h₀ := Nat.mul_le_mul_left k (show p+1≤q by omega)
  rw [mul_add,mul_one,←hn] at h₀
  have h₁ : k<l := Nat.lt_of_mul_lt_mul_right (show k*p<l*p by omega)
  by_contra! h
  obtain ⟨x,y,b,hx,hy,hy',hb₀,hl,hd,he⟩ := reverse_link hp hpq hn hn' (by omega)
  by_cases h₂ : b<n-1
  · have he' := reverse_interval hp hpq hu ha hb hx hy hy' hb₀ h₂ hd he
    exact h (reverse_square hp hpq hu ha hb hn hn' he').2.2.2.2
  have h₃ := hu.2.2.2.2
  have h₄ := increasing.monotone hx
  have h₅ := increasing.monotone hy'
  have h₆ := increasing hy
  obtain ⟨i,hi⟩ := term_dvd hd
  obtain ⟨j,hj⟩ := term_dvd he
  have hj₀ : 0<j := Nat.pos_of_mul_pos_left (by rw [←hj];exact pos _ hb₀)
  have h₇ : j< i := Nat.lt_of_mul_lt_mul_left (show a x*j<a x*i by
    rw [←hi,hj];exact Nat.mul_lt_mul_of_pos_right h₆ hj₀)
  have hp₀ : p≤a p := increasing.id_le p
  have hq₀ : q≤a q := increasing.id_le q
  have h₈ := Nat.mul_le_mul_right i h₄
  have h₉ := Nat.mul_le_mul_right j h₅
  have h₁₀ := increasing.monotone hl
  have h₁₁ := increasing.monotone (show n-1≤b by omega)
  have h₁₂ : i≤U+1 := by
    by_contra! h'
    have := Nat.mul_le_mul_left (a p) h'
    rw [Nat.mul_succ] at this
    omega
  have h₁₃ : U≤j := by
    by_contra! h'
    have := Nat.mul_le_mul_left (a q) h'
    rw [Nat.mul_succ] at this
    omega
  have h₁₄ : 2≤U := by
    have hh := increasing (show q<n by rw [hn];nlinarith)
    by_contra! h'
    have := Nat.mul_le_mul_left (a q) (show U≤1 by omega)
    rw [mul_one] at this
    omega
  rcases (show b=n ∨ b=n-1 by omega) with hb'|hb'
  · rw [hb',show i=U+1 by omega] at hi
    have := Nat.dvd_sub (show U+1∣a n by rw [hi];exact dvd_mul_left ..)
      (show U+1∣a (n-1) by rw [hb];exact dvd_mul_left ..)
    rw [show a n-a (n-1)=1 by omega,Nat.dvd_one] at this
    omega
  rw [hb',show j=U by omega] at hj
  have := Nat.dvd_sub (show U∣a n by rw [ha];exact dvd_mul_left ..)
    (show U∣a (n-1) by rw [hj];exact dvd_mul_left ..)
  rw [show a n-a (n-1)=1 by omega,Nat.dvd_one] at this
  omega

theorem transfer {n p q k l U : ℕ} (hp : 3≤p) (hpq : p<q)
    (hu : Bad n) (hn : n=k*p) (hn' : n-1=l*q)
    (ha : a n=a p*(U+1)) (hb : a (n-1)=a q*U)
    (hs : a p=a (p-1)+1) :
    k=l+1 ∧ a q=a (q-1)+1 ∧
      (26≤q → ¬q.Prime → Bad q ∧ Earlier n) := by
  have h := any_alignment (by omega) hpq hu hn hn' ha hb rfl
  have h₀ := hu.1
  have hl := Nat.pos_of_mul_pos_right (by omega : 0<l*q)
  have h₁ : k*p-1=(k-1)*q := by rw [←hn,h, Nat.add_sub_cancel];exact hn'
  have h₂ : mult k p=mult (k-1) q+1 := by
    unfold mult
    rw [←h₁,←hn,ha,hb,Nat.mul_div_cancel_left _ (pos _ (by omega)),
      Nat.mul_div_cancel_left _ (pos _ (by omega))]
  rw [hn] at hu ⊢
  exact ⟨h,(consecutive_transfer (by omega) hp h₁ hu h₂ hs).1,
    consecutive_descent (by omega) hp h₁ hu h₂ hs⟩

#print axioms transfer
#print axioms reverse_link
#print axioms reverse_alignment
end A211384Adjacent
