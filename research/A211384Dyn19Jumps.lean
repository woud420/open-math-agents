import A211384Edge18Supply

/-!
# A rise in the tripling quotient or a fall in the doubling quotient

At a prime t set r=(3t−1)/2. If a(r)−a(r−1) is at least C, and
a(r)≤C a(m), then either the doubling quotient falls at r, or
the tripling quotient rises at t. Charge a(m) for each event to the
increase in a(2r)+a(3t)−Q₂(r)a(m). The two summands let the estimate
count rises and falls even when they alternate.
-/

namespace A211384Dyn19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge18
set_option maxHeartbeats 3000000
variable {m z k C r t x y : ℕ}

theorem difference (hm : 2≤ m) (_hc : 0<C) (hp : t.Prime)
    (hl : m<t) (hr : 2*r=3*t-1)
    (hd : C∣a r) (hd' : C∣a (r-1)) (hb : a r≤C*a m)
    (hu : mult 2 (r-1)≤ mult 2 r) :
    a (3*(t-1))+a m≤a (3*t) := by
  have hr' : 2*(r-1)=3*(t-1) := by omega
  have ha := increasing (show r-1<r by omega)
  have hs := Nat.le_of_dvd (Nat.sub_pos_of_lt ha) (Nat.dvd_sub hd hd')
  have h₀ := increasing.monotone (show m≤t-1 by omega)
  have h₁ : mult 3 (t-1)≤ mult 2 (r-1)*C := by
    apply Nat.le_of_mul_le_mul_right _ (pos (t-1) (by omega))
    rw [←mult_eq,←hr',mult_eq 2,mul_assoc]
    exact Nat.mul_le_mul_left _ (ha.le.trans (hb.trans (Nat.mul_le_mul_left C h₀)))
  have h₂ := increasing (show 2*r<3*t by omega)
  have h₃ := OMA.A211384.prime_increment _ (by omega) hp
  have h₄ : mult 3 (t-1)< mult 3 t := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a t)
    rw [←mult_eq]
    apply lt_of_le_of_lt _ h₂
    calc
      _ = mult 3 (t-1)*a (t-1)+mult 3 (t-1) := by rw [h₃,mul_add,mul_one]
      _ ≤ mult 2 (r-1)*a (r-1)+mult 2 (r-1)*C := by
        rw [←mult_eq,←mult_eq,hr']
        exact Nat.add_le_add_left h₁ _
      _ ≤ mult 2 r*a r := by rw [←mul_add];exact Nat.mul_le_mul hu (by omega)
      _ = a (2*r) := (mult_eq ..).symm
  have := Nat.mul_le_mul_right (a (t-1)) h₄
  rw [Nat.succ_mul,←mult_eq] at this
  have h₅ := Nat.mul_le_mul_left (mult 3 t) (show a (t-1)≤a t by omega)
  rw [←mult_eq] at h₅
  omega

theorem charge_monotone (hm : m≤x) (hxy : x≤y) :
    a (2*x)+mult 2 y*a m ≤ a (2*y)+mult 2 x*a m := by
  rcases le_total (mult 2 y) (mult 2 x) with h|h
  · exact Nat.add_le_add (increasing.monotone (by omega)) (Nat.mul_le_mul_right _ h)
  have h₀ := Nat.mul_le_mul_left (mult 2 y-mult 2 x) (increasing.monotone hm)
  rw [Nat.sub_mul,Nat.sub_mul,←mult_eq] at h₀
  have := Nat.mul_le_mul_right (a m) h
  have h₁ := Nat.mul_le_mul_left (mult 2 y) (increasing.monotone hxy)
  rw [←mult_eq] at h₁
  have := increasing.monotone (show 2*x≤2*y by omega)
  omega

theorem charge_step (hm : 2≤ m) (hc : 0<C) (hp : t.Prime)
    (hl : m<t) (hr : 2*r=3*t-1)
    (hd : C∣a r) (hd' : C∣a (r-1)) (hb : a r≤C*a m) :
    2*a (2*(r-1))+a m+mult 2 r*a m ≤ a (2*r)+a (3*t)+mult 2 (r-1)*a m := by
  rcases lt_or_ge (mult 2 r) (mult 2 (r-1)) with h|h
  · have h₀ := Nat.mul_le_mul_right (a m) h
    rw [Nat.succ_mul] at h₀
    have := increasing (show 2*(r-1)<2*r by omega)
    have := increasing (show 2*r<3*t by omega)
    omega
  have h₀ := difference hm hc hp hl hr hd hd' hb h
  have := charge_monotone (by omega : m≤r-1) (by omega : r-1≤r)
  rw [show 3*(t-1)=2*(r-1) by omega] at h₀
  omega

theorem jumps (hm : 2≤ m) (hc : 0<C) (hk : 0<k)
    (f : Fin k ↪o ℕ)
    (hf : ∀ i, (f i).Prime ∧ m<f i ∧ 3*f i<z ∧
      C∣a ((3*f i-1)/2) ∧ C∣a ((3*f i-1)/2-1) ∧ a ((3*f i-1)/2)≤C*a m) :
    k*a m<2*a z := by
  let row (i : Fin k) := (3*f i-1)/2
  have hr (i : Fin k) : 2*row i=3*f i-1 := by
    obtain ⟨hp,hl,_⟩ := hf i
    have := hp.eq_two_or_odd.resolve_left (by omega)
    unfold row
    omega
  have ht (i : Fin k) :
      (i.val+1)*a m+mult 2 (row i)*a m ≤ a (2*row i)+a (3*f i) := by
    obtain ⟨i,hi⟩ := i
    induction i with
    | zero =>
      let j : Fin k := ⟨0,hi⟩
      obtain ⟨hp,hl,_,hd,hd',hb⟩ := hf j
      have := charge_step hm hc hp hl (hr j) hd hd' hb
      have := hr j
      have h₀ := Nat.mul_le_mul_left (mult 2 (row j-1))
        (increasing.monotone (show m≤row j-1 by omega))
      rw [←mult_eq] at h₀
      change (0+1)*a m+mult 2 (row j)*a m ≤ a (2*row j)+a (3*f j)
      omega
    | succ i ih =>
      let j : Fin k := ⟨i+1,hi⟩
      let b : Fin k := ⟨i,by omega⟩
      obtain ⟨hp,hl,_,hd,hd',hb⟩ := hf j
      have := charge_step hm hc hp hl (hr j) hd hd' hb
      have := hr j
      have := hr b
      have := (hf b).2.1
      have hf₁ := f.strictMono (show b<j by simp [b,j])
      have hf₂ := (hf b).1.eq_two_or_odd.resolve_left (by omega)
      have hf₃ := hp.eq_two_or_odd.resolve_left (by omega)
      have := charge_monotone (by omega : m≤row b) (by omega : row b≤row j-1)
      have := increasing.monotone (show 3*f b≤2*(row j-1) by omega)
      have hh := ih (by omega)
      change (i+1)*a m+mult 2 (row b)*a m ≤ a (2*row b)+a (3*f b) at hh
      change (i+1+1)*a m+mult 2 (row j)*a m ≤ a (2*row j)+a (3*f j)
      rw [Nat.succ_mul]
      omega
  let i : Fin k := ⟨k-1,by omega⟩
  have h₀ := ht i
  rw [show i.val+1=k by change k-1+1=k;omega] at h₀
  have := hr i
  have := (hf i).2.1
  have := increasing (show 2*row i<3*f i by omega)
  have := increasing (hf i).2.2.1
  omega

end A211384Dyn19
#print axioms A211384Dyn19.jumps
