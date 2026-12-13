import A211384TightExact
import A211384TightSexticSeeds

/-!
# Exact-square restrictions using interior terms

For a prime in a divided interval, the common multiplier on the
endpoints must also pay for every interior jump. A common factor of
the terms at two indices in the crossing gives a lower bound. At the
half scale a single congruence class of primes forces 552515043.
-/

namespace A211384Product.Exact
open Finset SuperGrowth OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open Packing
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

variable {p u v i j t c : ℕ}

theorem interior (hp : p.Prime) (hp' : 3≤p) (he : a (p^2)=(a p)^2)
    (hi : 0 < i) (hu : p≤u) (hu' : (p-1)*p ≤ i*u) (hv' : i*v<p^2)
    (ht : t.Prime) (ht₁ : u<t) (ht₂ : t≤v)
    {x y : ℕ} (hx : i*(t-1)≤x) (hy : y ≤ i*t) (hxy : x<y) :
    (a x).gcd (a y) + (i-(y-x)) ≤ Q i t ∧ Q i t ≤ Q i u := by
  obtain ⟨hq,_⟩ := single hp hp' he hi hu hu' hv' ht ht₁ ht₂
  obtain ⟨hw,_⟩ := narrow hp hp' he hu hu' hv'
  refine ⟨?_,decreasing hw le_rfl ht₁.le ht₂⟩
  have aux {r s : ℕ} (h : r≤s) : a r+(s-r)≤a s := by
    induction s, h using Nat.le_induction with
    | base => simp
    | succ z h ih =>
      have := increasing (by omega : z<z+1)
      omega
  have h₁ := aux hx
  have h₂ := aux hy
  have h₃ := Nat.le_of_dvd (Nat.sub_pos_of_lt (increasing hxy))
    (Nat.dvd_sub (Nat.gcd_dvd_right (a x) (a y)) (Nat.gcd_dvd_left ..))
  have h₄ := mul_Q i t
  have h₅ := mul_Q i (t-1)
  rw [←hq] at h₅
  rw [OMA.A211384.prime_increment t (by omega) ht,mul_add,mul_one] at h₄
  rw [Nat.mul_sub,mul_one] at hx h₁ h₅
  have := Nat.le_mul_of_pos_right i ht.pos
  have := increasing hxy
  omega

theorem divided (hp : p.Prime) (hp' : 3≤p) (he : a (p^2)=(a p)^2)
    (hi : p-1=i*c) (ht : t.Prime) (ht₁ : c*p<t) (ht₂ : t≤c*p+c) :
    Q c p ^ 2 * (Q i (c*p) % a i) < a t - a (c*p) := by
  have h₀ : 0 < i*c := by omega
  have hi' := Nat.pos_of_mul_pos_right h₀
  have hc := Nat.pos_of_mul_pos_left h₀
  have h₁ : i*(c*p+c)<p^2 := by
    rw [mul_add,←mul_assoc,←hi,Nat.sub_mul,one_mul,sq]
    have := Nat.le_mul_of_pos_left p hp.pos
    omega
  have h₂ := Nat.le_mul_of_pos_left p hc
  have h₃ : (p-1)*p ≤ i*(c*p) := by rw [←mul_assoc,hi]
  have hd := (single hp hp' he hi' h₂ h₃ h₁ ht ht₁ ht₂).2.1
  obtain ⟨hw,_⟩ := narrow hp hp' he h₂ h₃ h₁
  have hq := decreasing hw le_rfl ht₁.le ht₂
  have h₄ := (from_lower hp hp' he hi).1
  have h₅ : Q i t + Q i (c*p) % a i ≤ Q i (c*p) := by
    obtain ⟨r,hr⟩ := hd
    have h₆ := Nat.mul_le_mul_left (a i) (Nat.le_div_iff_mul_le (pos hi') |>.mpr
      (show r*a i ≤ Q i (c*p) by rw [mul_comm,←hr]; exact hq))
    rw [hr]
    have := Nat.div_add_mod (Q i (c*p)) (a i)
    omega
  have he' := increasing (Nat.mul_lt_mul_of_pos_left ht₁ hi')
  rw [←mul_Q i,←mul_Q i] at he'
  have h₆ := (Nat.mul_le_mul_right (a (c*p)) h₅).trans_lt he'
  rw [add_mul] at h₆
  have h₇ := Nat.mul_lt_mul_of_pos_left (show Q i (c*p)%a i*a (c*p) <
      Q i t * (a t-a (c*p)) by rw [Nat.mul_sub];omega) (qpos hc hp.pos)
  rw [←mul_assoc (Q c p) (Q i t)] at h₇
  have h₈ := (Nat.mul_le_mul_left (Q c p) hq).trans
    ((mul_comm _ _).le.trans h₄.le)
  have h₉ := h₇.trans_le (Nat.mul_le_mul_right _
    (h₈.trans (increasing (by omega : p-1<p)).le))
  apply Nat.lt_of_mul_lt_mul_left (a:=a p)
  refine lt_of_eq_of_lt ?_ h₉
  rw [←mul_Q c]
  ring

theorem half (hp : p.Prime) (hp' : 3≤p) (he : a (p^2)=(a p)^2)
    (hi : p-1=2*c) (ht : t.Prime) (ht₁ : c*p<t) (ht₂ : t≤c*p+c)
    (hr : t % 338580 = 325661) :
    552515043 * Q c p ≤ a (p-1) ∧ 552515043*a c ≤ a (p-1) := by
  have hc : 0<c := by omega
  have h₁ : 2*(c*p+c)<p^2 := by
    rw [mul_add,←mul_assoc,←hi,Nat.sub_mul,one_mul,sq]
    have := Nat.le_mul_of_pos_left p hp.pos
    omega
  have h₂ := Nat.le_mul_of_pos_left p hc
  have h₃ : (p-1)*p ≤ 2*(c*p) := by rw [←mul_assoc,hi]
  obtain ⟨hm,hq⟩ := interior hp hp' he (by decide : 0<2) h₂ h₃ h₁ ht ht₁ ht₂
    (x:=2*(t-1)) (y:=2*t-1) le_rfl (by omega) (by omega)
  have hd := (single hp hp' he (by decide : 0<2) h₂ h₃ h₁ ht ht₁ ht₂).2.1
  rw [show a 2=3 by decide] at hd
  have htab := Table.tabulated (by decide) Sextic.tableOK
  have h₄ : 552515040 ∣ a 760 := by rw [←htab _ (by decide) (by decide)];decide +kernel
  have h₅ : 552515040 ∣ a 891 := by rw [←htab _ (by decide) (by decide)];decide +kernel
  have h₆ := Nat.dvd_gcd (h₄.trans (term_dvd (by omega : 760 ∣ 2*(t-1))))
    (h₅.trans (term_dvd (by omega : 891 ∣ 2*t-1)))
  have h₇ := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _
    (pos (by omega : 0<2*(t-1)))) h₆
  have h₈ : 552515043 ≤ Q 2 (c*p) := by omega
  obtain ⟨h₉,h₁₀⟩ := from_lower hp hp' he hi
  exact ⟨(Nat.mul_le_mul_right _ h₈).trans h₉.le,
    (Nat.mul_le_mul h₈ (Nat.le_of_dvd (qpos hc hp.pos) h₁₀)).trans h₉.le⟩


/-- For the factor 361, a count of 109 primes suffices. -/
theorem nineteen (hp : p.Prime) (hp' : 3≤p) (he : a (p^2)=(a p)^2)
    (hu : p≤u) (hu' : (p-1)*p≤361*u) (hv' : 361*v<p^2)
    {S : Finset ℕ} (hS : ∀ t∈S, t.Prime ∧ u<t ∧ t≤v)
    (hcard : 109 ≤ #S) :
    1206577273 ≤ Q 361 u ∧ 1206577273*a u < (a p)^2 := by
  have htab := Table.tabulated (by decide) Sextic.tableOK
  have h : a 19 = 121 ∧ a (19*19) = 63504067 := by
    rw [←htab _ (by decide) (by decide), ←htab _ (by decide) (by decide)]
    decide +kernel
  have hQ : Q 19 19 = 524827 := by rw [Q,h.1,h.2]
  have hpr : Nat.Prime 524827 := by norm_num
  have hd : #(a (19*19)).divisors ≤ 6 := by
    rw [h.2,show 63504067=121*524827 by decide]
    apply (divisors_bound (by decide) (by decide)).trans
    rw [hpr.divisors]
    decide +kernel
  have h₀ := repeated hp hp' he (by decide : 2≤19) hu hu' hv' hS
    (by rw [hQ];exact hpr) (by rw [h.1,hQ];decide) (by omega)
  rwa [show 19*a (19*19)=1206577273 by rw [h.2]] at h₀

theorem at_divisor (hp : p.Prime) (hp' : 3≤p) (he : a (p^2)=(a p)^2)
    (hi : p-1=361*c) {S : Finset ℕ} (hS : ∀ t∈S, t.Prime ∧ c*p<t ∧ t≤c*p+c)
    (hcard : 109 ≤ #S) :
    1206577273 * Q c p ≤ a (p-1) ∧ 1206577273*a c ≤ a (p-1) := by
  have hc : 0<c := by omega
  have h₁ : 361*(c*p+c)<p^2 := by
    rw [mul_add,←mul_assoc,←hi,Nat.sub_mul,one_mul,sq]
    have := Nat.le_mul_of_pos_left p hp.pos
    omega
  have h₂ := Nat.le_mul_of_pos_left p hc
  have h₃ : (p-1)*p ≤ 361*(c*p) := by rw [←mul_assoc,hi]
  have h₈ := (nineteen hp hp' he h₂ h₃ h₁ hS hcard).1
  obtain ⟨h₉,h₁₀⟩ := from_lower hp hp' he hi
  exact ⟨(Nat.mul_le_mul_right _ h₈).trans h₉.le,
    (Nat.mul_le_mul h₈ (Nat.le_of_dvd (qpos hc hp.pos) h₁₀)).trans h₉.le⟩

end A211384Product.Exact
#print axioms A211384Product.Exact.half
#print axioms A211384Product.Exact.divided
#print axioms A211384Product.Exact.at_divisor
