import A211384GlobalTriple

/-!
# A single early common multiple

For p<q and q<2p, put t=q−p and d=k−l. Consecutive multiples
of ⌈t/2⌉ furnish a common multiple b in the sense of the reciprocal
gap estimate, satisfying d b ≤ 3(n−1). Thus a scale up to d/3
can amplify the quotient gap.
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Adjacent
set_option maxHeartbeats 2500000

theorem amplify {p q n U V b d s C : ℕ} (hp : 0<p) (hpq : p<q) (hu : Bad n)
    (ha : a n=a p*U) (hb : a (n-1)=a q*V) (hs : Scale s C)
    (h : d*a p*a q ≤ a b*(a q-a p)) (h₀ : 0<b) (hl : s*b<n) :
    V+C*d<U := by
  apply quotient_gap hp hpq hu ha hb
  have h₁ := Nat.mul_le_mul_left C h
  have h₂ := (hs b h₀).trans (increasing.monotone (show s*b≤n-1 by omega))
  rw [←mul_assoc,←mul_assoc,←mul_assoc C (a b)] at h₁
  exact h₁.trans (Nat.mul_le_mul_right _ h₂)

theorem grid {p q n U V d s C u m : ℕ} (hp : 0<p) (hpq : p<q) (hu : Bad n)
    (ha : a n=a p*U) (hb : a (n-1)=a q*V) (hs : Scale s C)
    (hm : p≤ m*u) (hj : (m+d)*u≤q) (hl : s*((m+d-1)*((m+d)*u))<n) :
    V+C*d<U := by
  have h₀ := hp.trans_le hm
  have h₁ := Nat.pos_of_mul_pos_right h₀
  have h₂ := Nat.pos_of_mul_pos_left h₀
  by_cases hd : d=0
  · rw [hd,mul_zero]; exact quotient_gap hp hpq hu ha hb (by simp)
  have h₃ : 0< m+d-1 := by omega
  apply amplify hp hpq hu ha hb hs _ (by positivity) hl
  have h₄ := chain (n:=(m+d-1)*((m+d)*u)+1) h₁ h₂ d (by omega)
  rw [Nat.add_sub_cancel] at h₄
  exact widen (pos _ h₀) (pos _ (by positivity)) (increasing.monotone hm)
    (increasing.monotone hj) h₄

theorem early_indices {p q k l n : ℕ} (hp : 0<p) (hpq : p<q)
    (hn : n=k*p) (hn' : n-1=l*q) (hn₀ : 1<n) :
    ∃ u m, 0<u ∧ 0< m ∧ p≤ m*u ∧ (m+1)*u≤q ∧
      (k-l)*m≤2*l+(k-l) ∧ m*((m+1)*u)*(k-l)≤(2*l+(k-l))*q := by
  let u := (q-p+1)/2
  have h₀ : 0<u := by unfold u;omega
  let m := (p-1)/u+1
  have h₁ : 0< m := Nat.succ_pos _
  have h₂ := Nat.lt_div_mul_add (a:=p-1) h₀
  have h₃ := Nat.div_mul_le_self (p-1) u
  have h₄ : p≤ m*u ∧ (m+1)*u≤q := by
    have h := (show 2*u≤q-p+1 by unfold u;omega)
    unfold m
    simp only [add_mul,one_mul]
    omega
  have h₅ : l<k := by
    by_contra! h
    have := Nat.mul_le_mul h hpq.le
    omega
  have h₆ : (k-l)*(p-1)≤l*(q-p) := by
    rw [Nat.mul_sub,mul_one,Nat.sub_mul,←hn,Nat.mul_sub,←hn']
    omega
  have h₇ : (k-l)*m≤2*l+(k-l) := by
    have h₈ := Nat.mul_le_mul_left l (show q-p≤2*u by unfold u;omega)
    rw [←mul_assoc,mul_comm l 2] at h₈
    have h₉ := Nat.mul_le_mul_left (k-l) h₃
    rw [←mul_assoc] at h₉
    have h₁₀ := Nat.le_of_mul_le_mul_right (h₉.trans (h₆.trans h₈)) h₀
    unfold m
    rw [mul_add,mul_one]
    exact Nat.add_le_add_right h₁₀ _
  refine ⟨u,m,h₀,h₁,h₄.1,h₄.2,h₇,?_⟩
  rw [mul_comm _ (k-l),←mul_assoc]
  exact Nat.mul_le_mul h₇ h₄.2

theorem half_link {p q k l n U V s C : ℕ} (hp : 0<p) (hpq : p<q) (hu : Bad n)
    (ha : a n=a p*U) (hb : a (n-1)=a q*V)
    (hn : n=k*p) (hn' : n-1=l*q) (h : q<2*p) (hs : Scale s C)
    (h₀ : 3*s≤k-l) : V+C<U := by
  obtain ⟨u,m,_,_,h₃,h₄,h₅,_⟩ := early_indices hp hpq hn hn' hu.1
  have h₇ : k≤2*l := by
    have hl : 0<l := Nat.pos_of_mul_pos_right (by rw [←hn'];have := hu.1;omega)
    have := Nat.mul_lt_mul_of_pos_left h hl
    rw [←hn',←mul_assoc,mul_comm l 2] at this
    exact Nat.le_of_mul_le_mul_right (by omega : k*p≤2*l*p) hp
  have h₈ : 3*(s*m)≤3*l := by
    have := Nat.mul_le_mul_right m h₀
    rw [mul_assoc] at this
    omega
  have h₉ := Nat.le_of_mul_le_mul_left h₈ (by decide : 0<3)
  have h₁₀ : s*((m+1-1)*((m+1)*u))<n := by
    rw [Nat.add_sub_cancel,←mul_assoc]
    exact (Nat.mul_le_mul h₉ h₄).trans_lt (by rw [←hn'];have := hu.1;omega)
  simpa only [mul_one] using grid hp hpq hu ha hb hs h₃ h₄ h₁₀

#print axioms early_indices
#print axioms half_link
end A211384Global
