import A211384Reflect19UnitGrowth

/-!
# An ordinary prime-count bound after either factor of the predecessor

At a large semiprime jump before a unit step, the primes t in
[q,(pq−1)/(p−1)] must all give a rise of the quotient at scale
p−1. This gives a bound depending on p alone. Composite t with
small enough jumps contribute in exactly the same way.
-/

namespace A211384Reflect19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Edge
set_option maxHeartbeats 2500000

variable {n p q x b m X Y Z U G K T r l d : ℕ}


variable {s t k h i j : ℕ}

theorem row_event (hs : 0<s) (ht : 2 ≤ t)
    (hv : mult s t*(a t-a (t-1))<a s) :
    a (s*(t-1))+a t ≤ a (s*t) := by
  have h₀ := increasing (Nat.mul_lt_mul_of_pos_left (show t-1<t by omega) hs)
  have h₁ := Nat.dvd_sub (term_dvd (dvd_mul_right s t)) (term_dvd (dvd_mul_right s (t-1)))
  have h₂ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₀) h₁
  rw [mult_eq s t,mult_eq s (t-1)] at h₂ h₀ ⊢
  rw [Nat.mul_sub] at hv
  have h₃ : mult s (t-1) < mult s t := by
    by_contra! hh
    have := Nat.mul_le_mul_right (a (t-1)) hh
    omega
  have h₄ := Nat.mul_le_mul_right (a t) h₃
  rw [Nat.succ_mul] at h₄
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ (increasing.monotone (by omega))) _).trans h₄

theorem event_sum (hs : 0<s) (hq : 2≤q) (f : Fin k ↪o ℕ)
    (hf : ∀ i, q ≤ f i ∧ f i ≤ h ∧ mult s (f i)*(a (f i)-a (f i-1))<a s) :
    a (s*(q-1))+k*a q≤a (s*h) ∨ k=0 := by
  have h₀ (i : Fin k) :
      a (s*(q-1))+(i.val+1)*a q≤a (s*f i) := by
    obtain ⟨i,hi⟩ := i
    induction i with
    | zero =>
      have h := hf ⟨0,hi⟩
      have hh := row_event hs (hq.trans h.1) h.2.2
      change a (s*(q-1))+(0+1)*a q≤a (s*f ⟨0,hi⟩)
      rw [zero_add,one_mul]
      exact (Nat.add_le_add (increasing.monotone (Nat.mul_le_mul_left _
        (Nat.sub_le_sub_right h.1 1))) (increasing.monotone h.1)).trans hh
    | succ i ih =>
      let j : Fin k := ⟨i+1,hi⟩
      let b : Fin k := ⟨i,by omega⟩
      have h := hf j
      have hh := row_event hs (hq.trans h.1) h.2.2
      have he := f.strictMono (show b<j by simp [b,j])
      have hx := increasing.monotone (Nat.mul_le_mul_left s (show f b ≤ f j-1 by omega))
      have hy := ih (by omega)
      change a (s*(q-1))+(i+1+1)*a q≤a (s*f j)
      rw [Nat.succ_mul,←add_assoc]
      exact (Nat.add_le_add (hy.trans hx) (increasing.monotone h.1)).trans hh
  by_cases hk : k=0
  · exact .inr hk
  let i : Fin k := ⟨k-1,by omega⟩
  have hy := (h₀ i).trans (increasing.monotone (Nat.mul_le_mul_left s (hf i).2.1))
  rw [show i.val+1=k by unfold i;dsimp;omega] at hy
  exact .inl hy

theorem budget (hn : 4≤n) (hu : a n=a (n-1)+1) (h₆ : 6∣a n)
    (hj : 5*a (n-2)<4*a (n-1))
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q)
    (hs : 0<s) (hz : s*h≤n-2)
    (f : Fin k ↪o ℕ)
    (hf : ∀ i, q ≤ f i ∧ f i ≤ h ∧
      4*a p*(a (f i)-a (f i-1))≤5*(a p).gcd (a q)*a s) :
    5*k < 4*mult p q ∧ 5*(a p).gcd (a q)*k < 4*a p := by
  have h₀ := (reset_of_jump hn hu h₆ hj).1
  rw [he] at h₀
  have h₁ := (semi_exact hp hq h₀).2
  have hm := hp.pos.trans_le (mult_lower hq.pos p)
  have hg := Nat.gcd_pos_of_pos_left (a q) (pos _ hp.pos)
  have h₂ : 5*a (s*h)<4*mult p q*a q := by
    rw [mul_assoc,←mult_eq,←he]
    exact (Nat.mul_le_mul_left 5 (increasing.monotone hz)).trans_lt hj
  have h₃ (i : Fin k) :
      q ≤ f i ∧ f i ≤ h ∧ mult s (f i)*(a (f i)-a (f i-1))<a s := by
    obtain ⟨hl,hh,hb⟩ := hf i
    have hx := (Nat.mul_le_mul_left 5
      (increasing.monotone (Nat.mul_le_mul_left s hh))).trans_lt h₂
    rw [mult_eq s (f i),←mul_assoc] at hx
    have hy := Nat.lt_of_mul_lt_mul_right
      ((Nat.mul_le_mul_left (5*mult s (f i)) (increasing.monotone hl)).trans_lt hx)
    have hw : 4*mult p q*(a (f i)-a (f i-1))≤5*a s := by
      apply Nat.le_of_mul_le_mul_left _ hg
      rw [mul_left_comm _ 5,←mul_assoc _ _ (a s)]
      convert hb using 1
      nlinarith only [congrArg (fun x => 4*x*(a (f i)-a (f i-1))) h₁]
    have hu' := Nat.mul_lt_mul_of_pos_right hy
      (Nat.sub_pos_of_lt (increasing (show f i-1<f i by have := hq.pos;omega)))
    rw [mul_assoc 5] at hu'
    exact ⟨hl,hh,Nat.lt_of_mul_lt_mul_left (hu'.trans_le hw)⟩
  have h₄ : 5*k<4*mult p q := by
    rcases event_sum hs hq.two_le f h₃ with hh|hh
    · apply Nat.lt_of_mul_lt_mul_right (a:=a q)
      rw [mul_assoc 5]
      exact (Nat.mul_le_mul_left 5 (Nat.le_of_add_left_le hh)).trans_lt h₂
    omega
  have h₅ := Nat.mul_lt_mul_of_pos_left h₄ hg
  refine ⟨h₄,?_⟩
  rw [mul_left_comm _ 4] at h₅
  nlinarith only [h₅,h₁]


theorem short_budget (hn : 4≤n) (hu : a n=a (n-1)+1) (h₆ : 6∣a n)
    (hj : 5*a (n-2)<4*a (n-1))
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q)
    (hz : (p-1)*h≤n-2)
    (f : Fin k ↪o ℕ)
    (hf : ∀ i, q ≤ f i ∧ f i ≤ h ∧ a (f i)-a (f i-1)≤6) :
    25*k < 4*a p := by
  obtain ⟨hg,hx,_⟩ := all_splits hn hu h₆ hj hp hq he
  have hp₀ : 3≤p := by
    have h : ¬2∣p := fun hh => by
      have := (show 3∣a 2 by decide).trans (term_dvd (show 2∣n-1 by
        rw [he];exact dvd_mul_of_dvd_left hh q));omega
    have := hp.two_le
    omega
  have h₀ := OMA.A211384.prime_increment p hp₀ hp
  have h₁ := budget hn hu h₆ hj hp hq he (by omega : 0<p-1) hz f (by
    intro i
    obtain ⟨hl,hh,ha⟩ := hf i
    have h₂ := Nat.mul_le_mul_right (a (p-1)) (show 25≤5*(a p).gcd (a q) by omega)
    have h₃ := Nat.mul_le_mul_left (4*a p) ha
    exact ⟨hl,hh,by omega⟩)
  have := Nat.mul_le_mul_right k (show 25≤5*(a p).gcd (a q) by omega)
  omega

theorem prime_budget (hn : 4≤n) (hu : a n=a (n-1)+1) (h₆ : 6∣a n)
    (hj : 5*a (n-2)<4*a (n-1))
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q)
    (hz : (p-1)*h≤n-2)
    (f : Fin k ↪o ℕ)
    (hf : ∀ i, q ≤ f i ∧ f i ≤ h ∧ (f i).Prime) :
    25*k < 4*a p := by
  have hq₀ : 3≤q := by
    have h : ¬2∣q := fun hh => by
      have := (show 3∣a 2 by decide).trans (term_dvd (show 2∣n-1 by
        rw [he];exact dvd_mul_of_dvd_right hh p));omega
    have := hq.two_le
    omega
  apply short_budget hn hu h₆ hj hp hq he hz f
  intro i
  obtain ⟨hl,hh,ha⟩ := hf i
  exact ⟨hl,hh,by rw [OMA.A211384.prime_increment _ (hq₀.trans hl) ha];omega⟩

end A211384Reflect19
#print axioms A211384Reflect19.row_event
#print axioms A211384Reflect19.event_sum
#print axioms A211384Reflect19.budget
#print axioms A211384Reflect19.short_budget
#print axioms A211384Reflect19.prime_budget
