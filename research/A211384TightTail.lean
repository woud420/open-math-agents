import A211384TightExact
import A211384TightSextic

/-!
# A gap after every prime at the half scale

Put c=(p−1)/2. Under the exact-square hypothesis the doubling
quotient at cp+c divides a(p)+1, hence it cannot be divisible by 3.
At each prime t in (cp,cp+c] the quotient is divisible by 3.
The forced drop is paid for by growth from t to cp+c.
-/

namespace A211384Product.Exact
open SuperGrowth OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open Packing
set_option maxHeartbeats 1800000

variable {p c t : ℕ}

theorem finish (hp : p.Prime) (hp' : 3≤p) (he : a (p^2)=(a p)^2)
    (hi : p-1=2*c) :
    a (2*(c*p+c))=a (p-1)*(a p+1) ∧ Q 2 (c*p+c) ∣ a p+1 := by
  have hx := OMA.A211384.prime_increment p hp' hp
  have hy := pos (show 0<p-1 by omega)
  have hu : 2*(c*p+c)=(p-1)*(p+1) := by rw [hi];ring
  have h₀ : (p-1)*(p+1)<p^2 := by
    rw [mul_add,mul_one,Nat.sub_mul,one_mul,sq]
    have := Nat.le_mul_of_pos_left p hp.pos
    omega
  have hd := term_dvd (dvd_mul_right (p-1) (p+1))
  have h₁ := increasing h₀
  rw [he,sq,hx,add_mul,one_mul] at h₁
  have h₂ := increasing (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self p)
    (by omega : 0<p-1))
  rw [start hp hp' he] at h₂
  have h₃ : a ((p-1)*(p+1))=a (p-1)*(a p+1) := by
    obtain ⟨r,hr⟩ := hd
    have hr' : a p<r := Nat.lt_of_mul_lt_mul_left (by rwa [hr] at h₂)
    have h₄ := Nat.mul_le_mul_left (a (p-1)) (show a p+1≤r from hr')
    rw [mul_add,mul_one,←hr,hx] at h₄
    rw [mul_add (a (p-1)) (a p) 1,mul_one,hx]
    omega
  refine ⟨hu ▸ h₃,?_⟩
  have h₄ : p-1 ∣ c*p+c := ⟨c+1,by rw [show p=2*c+1 by omega];simp;ring⟩
  apply Nat.dvd_of_mul_dvd_mul_right hy
  rw [mul_comm (a p+1),←h₃,←hu,←mul_Q 2]
  exact Nat.mul_dvd_mul dvd_rfl (term_dvd h₄)

theorem tail (hp : p.Prime) (hp' : 3≤p) (he : a (p^2)=(a p)^2)
    (hi : p-1=2*c) (ht : t.Prime) (ht₁ : c*p<t) (ht₂ : t≤c*p+c) :
    Q c p^2 < a (c*p+c)-a t ∧
    a c^2 < a (c*p+c)-a t := by
  have hc : 0<c := by omega
  have h₁ : 2*(c*p+c)<p^2 := by
    rw [mul_add,←mul_assoc,←hi,Nat.sub_mul,one_mul,sq]
    have := Nat.le_mul_of_pos_left p hp.pos
    omega
  have h₂ := Nat.le_mul_of_pos_left p hc
  have h₃ : (p-1)*p ≤ 2*(c*p) := by rw [←mul_assoc,hi]
  have hd := (single hp hp' he (by decide : 0<2) h₂ h₃ h₁ ht ht₁ ht₂).2.1
  rw [show a 2=3 by decide] at hd
  have hw := (narrow hp hp' he h₂ h₃ h₁).1
  obtain ⟨_,hd'⟩ := finish hp hp' he hi
  have hd₀ : 3 ∣ a (p-1) := (show 3 ∣ a 2 by decide).trans (term_dvd ⟨c,hi⟩)
  have hx := OMA.A211384.prime_increment p hp' hp
  have hm : Q 2 (c*p+c)<Q 2 t := by
    refine lt_of_le_of_ne (decreasing hw ht₁.le ht₂ le_rfl) (fun h => ?_)
    rw [h] at hd'
    have := hd.trans hd'
    omega
  have ht₃ : t<c*p+c := lt_of_le_of_ne ht₂ (fun h => by rw [h] at hm; omega)
  have h₄ := Nat.mul_le_mul_right (a t) hm
  rw [Nat.succ_mul,mul_Q] at h₄
  have h₅ := increasing (Nat.mul_lt_mul_of_pos_left ht₃ (by decide : 0<2))
  rw [←mul_Q 2 (c*p+c)] at h₅
  have h₇ := increasing ht₁
  rw [←mul_Q c] at h₇
  obtain ⟨h₈,h₉⟩ := from_lower hp hp' he hi
  have hq := decreasing hw le_rfl ht₁.le ht₂
  have h₁₀ := Nat.mul_le_mul_right (Q c p) (hm.le.trans hq)
  rw [h₈] at h₁₀
  have h₁₁ : Q c p*a p < Q 2 (c*p+c)*(a (c*p+c)-a t) := by
    rw [Nat.mul_sub]
    omega
  have h₁₂ := Nat.mul_lt_mul_of_pos_left h₁₁ (qpos hc hp.pos)
  rw [←mul_assoc,←sq,←mul_assoc,mul_comm (Q c p) (Q 2 _)] at h₁₂
  have h₁₄ : Q c p^2 < a (c*p+c)-a t := by
    rw [mul_comm (Q c p^2)] at h₁₂
    exact Nat.lt_of_mul_lt_mul_left (h₁₂.trans_le
      (Nat.mul_le_mul_right _ (h₁₀.trans (by omega : a (p-1)≤a p))))
  have h₁₅ := Nat.le_of_dvd (qpos hc hp.pos) h₉
  exact ⟨h₁₄,(Nat.pow_le_pow_left h₁₅ 2).trans_lt h₁₄⟩


theorem large_modulus (hp : p.Prime) (hp' : 3≤p) (he : a (p^2)=(a p)^2)
    (hi : p-1=2*c) (ht : t.Prime) (ht₁ : c*p<t) (ht₂ : t≤c*p+c) :
    ∃ n : ℕ, t<n ∧ n≤c*p+c ∧ Q c p ^ 2 <
      (c*p+c-t)*n.properDivisors.lcm a := by
  have h₀ := (tail hp hp' he hi ht ht₁ ht₂).1
  have h₁ : 3≤t := by
    have := Nat.le_mul_of_pos_left p (by omega : 0<c)
    omega
  by_contra! hn
  let w := c*p+c-t
  have h₂ (n : ℕ) (hl : t≤n) (hu : n≤c*p+c) :
      w*(a n-a t) ≤ (n-t)*Q c p^2 := by
    induction n, hl using Nat.le_induction with
    | base => simp
    | succ n h ih =>
      have h₃ := hn (n+1) (by omega) hu
      have h₄ := recurrence (n+1) (by omega)
      rw [Nat.add_sub_cancel,add_mul,one_mul] at h₄
      have h₅ := Nat.div_mul_le_self (a n) ((n+1).properDivisors.lcm a)
      have h₆ := increasing.monotone h
      have h₇ := Nat.mul_le_mul_left w (show a (n+1)-a t ≤
          a n-a t + (n+1).properDivisors.lcm a by omega)
      rw [mul_add] at h₇
      rw [show n+1-t=n-t+1 by omega,add_mul,one_mul]
      exact h₇.trans (Nat.add_le_add (ih (by omega)) h₃)
  have h₃ : 0<w := by
    unfold w
    have hne : t≠c*p+c := by intro h; rw [h] at h₀; omega
    omega
  exact h₀.not_ge (Nat.le_of_mul_le_mul_left (h₂ _ ht₂ le_rfl) h₃)

theorem power_tail (hp : p.Prime) (he : a (p^2)=(a p)^2)
    (hi : p-1=2*c) (hc : 23940≤c) (ht : t.Prime) (ht₁ : c*p<t) (ht₂ : t≤c*p+c) :
    c^12 < a (c*p+c)-a t ∧
      ∃ n : ℕ, t<n ∧ n≤c*p+c ∧ c^11 < n.properDivisors.lcm a := by
  have h₀ : c^12 ≤ a c^2 := by
    rw [show 12=6*2 by decide,pow_mul]
    exact Nat.pow_le_pow_left (Sextic.power hc).le _
  refine ⟨h₀.trans_lt (tail hp (by omega) he hi ht ht₁ ht₂).2,?_⟩
  obtain ⟨n,h₁,h₂,h₃⟩ := large_modulus hp (by omega) he hi ht ht₁ ht₂
  have h₄ := Nat.le_of_dvd (qpos (by omega : 0<c) hp.pos) (from_lower hp (by omega) he hi).2
  have h₅ := (h₀.trans (Nat.pow_le_pow_left h₄ 2)).trans_lt (h₃.trans_le
    (Nat.mul_le_mul_right _ (by omega : c*p+c-t ≤ c)))
  rw [show 12=11+1 by decide,pow_succ'] at h₅
  exact ⟨n,h₁,h₂,Nat.lt_of_mul_lt_mul_left h₅⟩

end A211384Product.Exact
#print axioms A211384Product.Exact.tail
#print axioms A211384Product.Exact.power_tail
