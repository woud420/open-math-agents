import A211384GreedyMixedJump

/-!
# Multiplication intervals inside a tight index

Let r*p*y divide a tight n, with r<p and p prime. The terms at multiples
of r are exact products a(r)a(i) throughout (p−1)y ≤ i ≤ py. Thus a
single prime i in the open interval congruent to 1 modulo r−1
gives strict descent whenever r is an odd prime.
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem flat_mult {r L U c b d : ℕ} (hd : d≤b)
    (hl : a L=b*c) (hu : a U=(b+1)*c)
    (h₀ : a (r*L)=d*a L) (h₁ : a (r*U)=d*a U)
    {i : ℕ} (hi : L≤ i) (hj : i≤U) : a (r*i)=d*a i := by
  rcases hi.eq_or_lt with h|h
  · rwa [←h]
  rcases hj.eq_or_lt with h'|h'
  · rwa [h']
  have h₂ := increasing h
  have h₃ := increasing h'
  have h₄ := increasing.monotone (Nat.mul_le_mul_left r hi)
  have h₅ := increasing.monotone (Nat.mul_le_mul_left r hj)
  rw [h₀,mult_eq r i] at h₄
  rw [h₁,mult_eq r i] at h₅
  have h₆ : a U=a L+c := by rw [hu,hl,add_mul,one_mul]
  have h₇ : d*c≤a L := by rw [hl]; exact Nat.mul_le_mul_right c hd
  have low : d≤mult r i := by
    by_contra! h''
    have h₈ := Nat.mul_le_mul_right (a i) h''
    rw [Nat.succ_mul] at h₈
    have h₉ := Nat.mul_le_mul_left d h₃.le
    rw [h₆,mul_add] at h₉
    omega
  have high : mult r i≤d := by
    by_contra! h''
    have h₈ := Nat.mul_le_mul_right (a i) h''
    rw [Nat.succ_mul] at h₈
    have h₉ := Nat.mul_le_mul_left d h₂.le
    rw [h₆,mul_add] at h₅
    omega
  rw [mult_eq,le_antisymm high low]

theorem stable {r p y n i : ℕ} (h : Tight n) (hp : p.Prime) (hr : r<p)
    (hd : r*(p*y)∣n) (hl : (p-1)*y≤ i) (hu : i≤p*y) :
    a (r*i)=a r*a i := by
  have hd' : p*(r*y)∣n := by rwa [mul_left_comm]
  have hd'' : p*y∣n := (dvd_mul_left ..).trans hd
  have h₀ := (h.prime hp ((dvd_mul_right ..).trans hd'')).2.2
  have h₁ := h.last hp hd''
  have h₂ : a (p*y)=(a (p-1)+1)*a y := by rw [h.mul hd'',h₀]
  have h₃ : a (r*((p-1)*y))=a r*a ((p-1)*y) := by
    rw [mul_left_comm,h.last hp hd',h.mul ((dvd_mul_left ..).trans hd'),h₁,mul_left_comm]
  exact flat_mult
    (increasing.monotone (by omega : r≤p-1)) h₁ h₂ h₃ (h.mul hd) hl hu

theorem prime_inside {r p y n i : ℕ} (h : Tight n) (hr : r.Prime)
    (hp : p.Prime) (hrp : r<p) (hd : r*(p*y)∣n)
    (hl : (p-1)*y< i) (hu : i<p*y) (hi : i.Prime) (he : r-1∣i-1) :
    Bad (r*i) ∧ Earlier n := by
  have h₀ := (h.prime hr ((dvd_mul_right ..).trans hd)).1
  have h₁ := Nat.pos_of_dvd_of_pos hd (by have := h.bad.1;omega)
  have h₂ := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left h₁)
  have h₃ := Nat.le_mul_of_pos_right (p-1) h₂
  have h₄ : r< i := by omega
  have h₅ := stable h hp hrp hd hl.le hu.le
  have h₆ := product_unit hi hr h₀ h₄ he h₅
  have h₇ := Nat.mul_lt_mul_of_pos_left hu hr.pos
  have h₈ := Nat.le_of_dvd (show 0<n by have := h.bad.1;omega) hd
  have h₉ : r<r*i := by simpa using Nat.mul_lt_mul_of_pos_left hi.one_lt hr.pos
  have hc : ¬(r*i).Prime :=
    fun h' => ((Nat.dvd_prime h').mp (dvd_mul_right ..)).elim (by omega) (by omega)
  have he₀ : r*i≠10 := by nlinarith
  have he₁ : r*i≠25 := by
    intro h'
    have hm : r∣5 := hr.dvd_of_dvd_pow (n:=2)
      (by rw [show 5^2=25 by decide,←h'];exact dvd_mul_right ..)
    have : r=5 := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hm).resolve_left (by omega)
    subst r
    omega
  have hb : Bad (r*i) := ⟨by omega,hc,he₀,he₁,h₆⟩
  exact ⟨hb,r*i,by omega,hb⟩

#print axioms stable
#print axioms prime_inside
end A211384Global
