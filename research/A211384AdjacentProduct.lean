import A211384AdjacentLarge

/-!
# The cofactor gap for small divisors at a least counterexample

Before a least counterexample, each pair of steps between consecutive
even indices past 25 contributes at least three. If the intervening
odd index is a multiple of three, the two increments are at least
two each and their sum is divisible by three, so it is at least six.

At a bad index n write X=a(p), Y=a(q), A=UX, A−1=VY
with p dividing n and q dividing n−1, p<q. Each positive multiple
of pq below n accounts for at least one copy of Y−X in U−V.
Together with the interval bound this gives U−V≥k−l for n=kp,
n−1=lq with pq<n.
-/
namespace A211384Adjacent
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem even_jump {i n : ℕ} (hmin : ¬Earlier n) (hi : 26≤ i) (hl : i<n) (he : 2∣ i) :
    a (i-1)+2≤a i := by
  have := increasing (show i-1< i by omega)
  by_contra! h
  exact hmin (earlier_even hi hl he (by omega))

theorem pair {i n : ℕ} (hmin : ¬Earlier n) (hi : 26≤ i) (hl : i+2<n) (he : 2∣ i) :
    a i+3≤a (i+2) ∧ (3∣ i+1 → a i+6≤a (i+2)) := by
  have h₀ := increasing (show i< i+1 by omega)
  have h₁ := even_jump hmin (by omega : 26≤ i+2) hl (by omega)
  rw [show i+2-1=i+1 by omega] at h₁
  refine ⟨by omega,?_⟩
  intro hd
  have h₂ : a i+2≤a (i+1) := by
    by_contra! h
    have h₃ : ¬(i+1).Prime := fun hp =>
      ((Nat.dvd_prime hp).mp hd).elim (by omega) (by omega)
    exact hmin ⟨i+1,by omega,by omega,h₃,by omega,by omega,by rw [Nat.add_sub_cancel];omega⟩
  have h₄ := (show 3∣a 2 by decide).trans (term_dvd he)
  have h₅ := (show 3∣a 2 by decide).trans (term_dvd (by omega : 2∣ i+2))
  omega

theorem block {i n : ℕ} (hmin : ¬Earlier n) (hi : 26≤ i) (hl : i+6<n) (he : 2∣ i) :
    a i+12≤a (i+6) := by
  obtain ⟨h₀,h₁⟩ := pair hmin hi (by omega) he
  obtain ⟨h₂,h₃⟩ := pair hmin (by omega : 26≤ i+2) (by omega) (by omega)
  obtain ⟨h₄,h₅⟩ := pair hmin (by omega : 26≤ i+4) (by omega) (by omega)
  rw [show i+2+2=i+4 by omega] at h₂ h₃
  rw [show i+4+2=i+6 by omega] at h₄ h₅
  have h : 3∣ i+1 ∨ 3∣ i+2+1 ∨ 3∣ i+4+1 := by
    have h' : i%3=0 ∨ i%3=1 ∨ i%3=2 := by omega
    rcases h' with h'|h'|h' <;> omega
  rcases h with h|h|h
  · have := h₁ h
    omega
  · have := h₃ h
    omega
  · have := h₅ h
    omega

theorem five {i n : ℕ} (hmin : ¬Earlier n) (hi : 26≤ i) (hl : i+5<n) (he : 2∣ i) :
    a i+8≤a (i+5) := by
  obtain ⟨h₀,h₁⟩ := pair hmin hi (by omega) he
  obtain ⟨h₂,h₃⟩ := pair hmin (by omega : 26≤ i+2) (by omega) (by omega)
  rw [show i+2+2=i+4 by omega] at h₂ h₃
  have h₄ := increasing (show i+4< i+5 by omega)
  have h : 3∣ i+1 ∨ 3∣ i+2+1 ∨ 3∣ i+5 := by
    have h' : i%3=0 ∨ i%3=1 ∨ i%3=2 := by omega
    rcases h' with h'|h'|h' <;> omega
  rcases h with h|h|h
  · have := h₁ h
    omega
  · have := h₃ h
    omega
  have h₅ : ¬(i+5).Prime := fun hp => ((Nat.dvd_prime hp).mp h).elim (by omega) (by omega)
  by_contra! h'
  exact hmin ⟨i+5,hl,by omega,h₅,by omega,by omega,by rw [show i+5-1=i+4 by omega];omega⟩

theorem start_even {i n : ℕ} (hmin : ¬Earlier n) (hi : 26≤ i) (he : 2∣ i)
    (d : ℕ) (hl : i+d<n) : a i+2*d≤a (i+d)+2 := by
  induction d using Nat.strong_induction_on generalizing i with
  | h d ih =>
    by_cases hd' : 6≤d
    · have h₀ := ih (d-6) (by omega) (by omega : 26≤ i+6) (by omega) (by omega)
      have h₁ := block hmin hi (by omega) he
      rw [show i+6+(d-6)=i+d by omega] at h₀
      omega
    have h : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    · simp
    · have := increasing (show i< i+1 by omega)
      omega
    · have := (pair hmin hi hl he).1
      omega
    · have := (pair hmin hi (by omega) he).1
      have h₀ := increasing (show i+2< i+3 by omega)
      omega
    · have := (pair hmin hi (by omega) he).1
      have h₀ := (pair hmin (by omega : 26≤ i+2) (by omega) (by omega)).1
      rw [show i+2+2=i+4 by omega] at h₀
      omega
    · have := five hmin hi hl he
      omega

theorem sharp {n p q : ℕ} (hmin : ¬Earlier n) (hp : 25≤p) (hpq : p<q) (hq : q<n) :
    a p+2*(q-p)≤a q+2 := by
  let i := p+p%2
  have h₀ : 26≤ i ∧ i≤q ∧ 2∣ i := by unfold i;omega
  have h₁ : a p+2*(i-p)≤a i := by
    by_cases h : p=i
    · rw [h];simp
    have h' := even_jump hmin h₀.1 (by omega) h₀.2.2
    have hi : i=p+1 := by unfold i;omega
    rw [show i-1=p by omega] at h'
    omega
  have h₂ := start_even hmin h₀.1 h₀.2.2 (q-i) (by omega)
  rw [Nat.add_sub_of_le h₀.2.1] at h₂
  unfold i at *
  omega

theorem copies {n p q m : ℕ} (hu : Bad n) (hp : 0<p) (hq : 0<q)
    (hd : p∣n) (he : q∣n-1) :
    ∃ c, m≤c ∧ a (m*(p*q))=c*(a p*a q) := by
  have h₀ : (a n).Coprime (a (n-1)) := by rw [hu.2.2.2.2];simp
  have h₁ := (h₀.of_dvd_left (term_dvd hd)).of_dvd_right (term_dvd he)
  obtain ⟨z,hz⟩ := h₁.mul_dvd_of_dvd_of_dvd
    (term_dvd (dvd_mul_right p q)) (term_dvd (dvd_mul_left q p))
  have h₂ : 0<z := Nat.pos_of_mul_pos_left (by rw [←hz];exact pos _ (Nat.mul_pos hp hq))
  have h₃ := mult_lower (Nat.mul_pos hp hq) m
  refine ⟨mult m (p*q)*z,h₃.trans (Nat.le_mul_of_pos_right _ h₂),?_⟩
  rw [mult_eq,hz];ring

theorem common_gap {p q n U V m : ℕ} (hp : 0<p) (hpq : p<q) (hu : Bad n)
    (ha : a n=a p*U) (hb : a (n-1)=a q*V) (hd : p∣n) (he : q∣n-1)
    (hl : m*(p*q)<n) : V+m*(a q-a p)<U := by
  have hq : 0<q := hp.trans hpq
  obtain ⟨c,hc,heq⟩ := copies (m:=m) hu hp hq hd he
  have h₀ := increasing hl
  have h₁ := hu.2.2.2.2
  have h₂ : c*a p≤V := by
    apply Nat.le_of_mul_le_mul_left _ (pos _ hq)
    rw [←hb,show a q*(c*a p)=c*(a p*a q) by ring,←heq]
    omega
  have h₃ : V+c*(a q-a p)<U := by
    have h₄ := increasing hpq
    have h₅ := Nat.mul_le_mul_right (V-c*a p) h₄.le
    rw [Nat.mul_sub,Nat.mul_sub] at h₅
    have h₆ := Nat.mul_le_mul_left (a p) h₂
    have h₇ := Nat.mul_le_mul_left (a q) h₂
    have h₈ := Nat.mul_le_mul_left c h₄.le
    have h₉ := Nat.mul_le_mul_left (a p) h₈
    apply Nat.lt_of_mul_lt_mul_left (a:=a p)
    rw [Nat.mul_sub,mul_add,Nat.mul_sub]
    rw [show a q*(c*a p)=a p*(c*a q) by ring] at h₅ h₇
    omega
  exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _) h₃

theorem remainder_bound {p q k l m : ℕ} (hpq : p+2≤q)
    (hn : k*p=l*q+1) (hm : l<(m+1)*p) :
    k≤l+m*(q-p)+(q-p-1) := by
  have h₀ := Nat.mul_le_mul_right (q-p) (show l+1≤(m+1)*p by omega)
  have h₁ : l*(q-p)+l*p=l*q := by rw [←mul_add,Nat.sub_add_cancel (by omega)]
  have h₂ : (m+1)*p*(q-p) = m*(q-p)*p+(q-p)*p := by ring
  rw [add_mul,one_mul,h₂] at h₀
  by_contra! h
  have h₃ := Nat.mul_le_mul_right p (show l+m*(q-p)+(q-p)≤k by omega)
  rw [add_mul,add_mul,hn] at h₃
  omega

open A211384GreedyTable.Fifth

set_option maxRecDepth 48000
set_option maxHeartbeats 30000000

theorem finite_rate {p q : ℕ} (hp : 0<p) (hq : q≤26) (hpq : p+2≤q) :
    a p+2*(q-p)≤a q+2 ∨
      (a p+2*(q-p)≤a q+3 ∧ a p+q-p+1≤a q) := by
  have hc : ∀ i j : Fin 27, 0< i.val → i.val+2≤ j.val →
      table5 i.val+2*(j.val-i.val)≤table5 j.val+2 ∨
      (table5 i.val+2*(j.val-i.val)≤table5 j.val+3 ∧
      table5 i.val+j.val-i.val+1≤table5 j.val) := by decide +kernel
  have h := hc ⟨p,by omega⟩ ⟨q,by omega⟩ hp hpq
  change table5 p+2*(q-p)≤table5 q+2 ∨
      (table5 p+2*(q-p)≤table5 q+3 ∧ table5 p+q-p+1≤table5 q) at h
  rwa [table_eq p hp (by omega),table_eq q (by omega) (by omega)] at h

theorem long_rate {p q n : ℕ} (hp : 0<p) (hp' : p<25) (hq : 26<q)
    (hmin : ¬Earlier n) (hqn : q<n) : a p+2*(q-p)≤a q+2 := by
  have hc : ∀ i : Fin 25, 0< i.val → table5 i.val+2*(26-i.val)≤table5 26 :=
    by decide +kernel
  have h : table5 p+2*(26-p)≤table5 26 := hc ⟨p,hp'⟩ hp
  rw [table_eq p hp (by omega),table_eq 26 (by decide) (by decide)] at h
  have h₀ := sharp hmin (show 25≤26 by decide) hq hqn
  omega

theorem full_product_gap {p q k l n U V : ℕ} (hp : 0<p) (hpq : p<q) (hu : Bad n)
    (ha : a n=a p*U) (hb : a (n-1)=a q*V) (hn : n=k*p) (hn' : n-1=l*q)
    (hmin : ¬Earlier n) (hl : p*q<n) : V+(k-l)≤U := by
  have h₀ : k*p=l*q+1 := by rw [←hn,←hn'];have := hu.1;omega
  have h₁ : p≤l := Nat.le_of_mul_le_mul_right (by omega : p*q≤l*q) (by omega)
  let m := l/p
  have h₂ : 1≤m := (Nat.le_div_iff_mul_le (by omega : 0<p)).mpr (by omega)
  have h₃ : l<(m+1)*p := by
    rw [add_mul,one_mul]
    exact Nat.lt_div_mul_add (a:=l) (by omega)
  have h₄ : m*(p*q)<n := by
    rw [←mul_assoc]
    have := Nat.mul_le_mul_right q (Nat.div_mul_le_self l p)
    unfold m
    omega
  have h₅ := common_gap (by omega : 0<p) hpq hu ha hb
    (by rw [hn];exact dvd_mul_left ..) (by rw [hn'];exact dvd_mul_left ..) h₄
  rcases (show p+1≤q by omega).eq_or_lt with h|h
  · have h₆ : k≤l+m+1 := by
      by_contra! h'
      have h₇ := Nat.mul_le_mul_right p (show l+(m+1)+1≤k by omega)
      rw [add_mul,add_mul,one_mul,h₀,←h,mul_add,mul_one] at h₇
      omega
    have h₈ := Nat.le_mul_of_pos_right m (Nat.sub_pos_of_lt (increasing hpq))
    omega
  have h₆ := remainder_bound (by omega : p+2≤q) h₀ h₃
  have h₇ : a p+2*(q-p)≤a q+2 ∨
      (q≤26 ∧ a p+2*(q-p)≤a q+3 ∧ a p+q-p+1≤a q) := by
    by_cases hq : q≤26
    · exact (finite_rate hp hq (by omega)).imp_right (fun h' => ⟨hq,h'⟩)
    left
    have hqn := (Nat.le_mul_of_pos_left _ hp).trans_lt hl
    by_cases hp' : 25≤p
    · exact sharp hmin hp' hpq hqn
    exact long_rate hp (by omega) (by omega) hmin hqn
  rcases h₇ with h₇|⟨hq,hr,hs⟩
  · have h₈ := Nat.mul_le_mul_left m (show q-p+(q-p-2)≤a q-a p by omega)
    rw [mul_add] at h₈
    have := Nat.le_mul_of_pos_left (q-p-2) h₂
    omega
  have h₈ : 5000000<n := by by_contra! h';exact bounded n h' hu
  have h₉ : 26≤m := by
    by_contra! h'
    have h₁₀ := h₃.trans_le (Nat.mul_le_mul (by omega : m+1≤26) (by omega : p≤25))
    have := Nat.mul_le_mul h₁₀.le hq
    omega
  have h₁₀ := Nat.mul_le_mul_left m (show q-p+1≤a q-a p by omega)
  rw [mul_add,mul_one] at h₁₀
  omega

#print axioms sharp
#print axioms common_gap
#print axioms full_product_gap
end A211384Adjacent
