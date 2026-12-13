import A211384ShiftBox

/-!
# Covering a crossing near any endpoint

This generalizes the four-prime argument in A211384BoxSequence.
Use n² = M+s and primes t with s ≤ n² mod t. The quotients
floor(n²/t) still give the two multiples defining each crossing.
Their distances below M decrease by exactly s.
-/

namespace A211384Shift
open Filter SuperGrowth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

set_option maxHeartbeats 1800000

private theorem positive (n : ℕ) (hn : 0 < n) : 0 < a n :=
  (Nat.zero_le (a 0)).trans_lt (increasing hn)

structure Pair (M W p t d e : ℕ) : Prop where
  prime : t.Prime
  large : p < t
  left : M-W ≤ d
  ordered : d < e
  right : e ≤ M
  first : t-1 ∣ d
  second : t ∣ e

theorem width {M W p t d e B : ℕ} (hp : 2 ≤ p) (h : Pair M W p t d e)
    (hB : B ≤ a (t-1)) (hA : a M ≤ B^2) (hW : a M-a (M-W) ≤ B) :
    a t * (a e - a d) = a e := by
  have ht := OMA.A211384.prime_increment _ (by have := h.large; omega) h.prime
  have h₁ := increasing.monotone h.left
  have h₂ := increasing h.ordered
  have h₃ := increasing.monotone h.right
  have h₀ := positive t h.prime.pos
  obtain ⟨u,hu⟩ := term_dvd h.first
  obtain ⟨v,hv⟩ := term_dvd h.second
  have hv₀ := Nat.pos_of_mul_pos_left (show 0 < a t*v by omega)
  have hvB : v < B := by
    by_contra! hn
    have hs := Nat.mul_lt_mul_of_pos_right (show B < a t by omega) hv₀
    have hh := Nat.mul_le_mul_left B hn
    rw [sq B] at hA
    omega
  have hve : v = u := by
    rcases lt_trichotomy u v with hlt|hmid|hgt
    · have hh := Nat.mul_le_mul_left (a (t-1)) (show u+1 ≤ v by omega)
      rw [Nat.mul_succ,← hu] at hh
      rw [ht,add_mul,one_mul] at hv
      omega
    · exact hmid.symm
    · have hh := Nat.mul_le_mul_left (a (t-1)) (show v+1 ≤ u by omega)
      rw [Nat.mul_succ,← hu] at hh
      rw [ht,add_mul,one_mul] at hv
      omega
  rw [← hve] at hu
  have hd : a e - a d = v := by rw [ht,add_mul,one_mul] at hv; omega
  rw [hd,← hv]

theorem compare {M W p t d e u j k B : ℕ} (hp : 2 ≤ p)
    (ht : Pair M W p t d e) (hu : Pair M W p u j k) (h : 2*t ≤ u)
    (hB : B ≤ a (t-1)) (hA : a M ≤ B^2) (hW : a M-a (M-W) ≤ B) :
    3*(a k-a j) ≤ a e-a d := by
  have hx := width hp ht hB hA hW
  have hy := width hp hu (hB.trans (increasing.monotone (by omega))) hA hW
  have h₀ := increasing (show t-1 < t by have := ht.large; omega)
  have h₁ := increasing.monotone ht.left
  have h₂ := increasing.monotone hu.right
  have h₃ := increasing ht.ordered
  have h₅ := (A211384Box.double_prime ht.prime (by have := ht.large; omega)).trans
    (increasing.monotone h)
  by_contra! hn
  have h₆ := Nat.mul_le_mul_left (a t) (show a e-a d+1 ≤ 3*(a k-a j) by omega)
  rw [mul_add,mul_one,hx,← mul_assoc,mul_comm (a t) 3] at h₆
  have h₇ := Nat.mul_le_mul_right (a k-a j) h₅
  omega

theorem cover {M W p t d e u j k v l m w r s B : ℕ} (hp : 2 ≤ p)
    (ht : Pair M W p t d e) (hu : Pair M W p u j k) (hv : Pair M W p v l m) (hw : Pair M W p w r s)
    (hj : j ≤ d) (hl : l < k) (hr : r ≤ m) (he : e ≤ s)
    (htu : 2*t ≤ u) (htv : 2*t ≤ v) (htw : 2*t ≤ w)
    (hB : B ≤ a (t-1)) :
    B^2 < a M ∨ B < a M-a (M-W) := by
  by_contra! hn
  have h₁ := compare hp ht hu htu hB hn.1 hn.2
  have h₂ := compare hp ht hv htv hB hn.1 hn.2
  have h₃ := compare hp ht hw htw hB hn.1 hn.2
  have h₄ := increasing.monotone hj
  have h₅ := increasing hl
  have h₆ := increasing.monotone hr
  have h₇ := increasing.monotone he
  have h₈ := increasing ht.ordered
  omega

private theorem quotient {p t a b c d k : ℕ} (hp : 0 < p) (ht : 0 < t)
    (hc : 0 < c) (hk : 0 < k)
    (h₁ : a*(k*p) ≤ b*t) (h₂ : c*t ≤ d*(k*p)) :
    a*(k*(p^2/t)) ≤ b*p ∧ c*p < d*(k*(p^2/t)+k) := by
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hp
    calc
      a*(k*(p^2/t))*p = a*(k*p)*(p^2/t) := by ring
      _ ≤ b*t*(p^2/t) := Nat.mul_le_mul_right _ h₁
      _ ≤ b*p*p := by
        rw [mul_assoc,mul_assoc b p p,← sq]
        exact Nat.mul_le_mul_left b (Nat.mul_div_le _ _)
  · have hd : 0 < d := Nat.pos_of_mul_pos_right ((Nat.mul_pos hc ht).trans_le h₂)
    suffices c*p*t < d*(k*(p^2/t)+k)*t from Nat.lt_of_mul_lt_mul_right this
    calc
      c*p*t = c*t*p := by ring
      _ ≤ d*(k*p)*p := Nat.mul_le_mul_right p h₂
      _ = (d*k)*p^2 := by ring
      _ < (d*k)*((p^2/t+1)*t) :=
        Nat.mul_lt_mul_of_pos_left ((Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self _)) (Nat.mul_pos hd hk)
      _ = d*(k*(p^2/t)+k)*t := by ring

def gap (n s t : ℕ) := n^2%t-s

theorem pair {M W n s t : ℕ} (ht : t.Prime) (hlt : n < t)
    (he : n^2 = M+s) (hs : s ≤ n^2%t)
    (h₀ : 0 < n^2/t) (h₁ : gap n s t + n^2/t ≤ W) :
    Pair M W n t (M-(gap n s t + n^2/t)) (M-gap n s t) := by
  have h := Nat.div_add_mod (n^2) t
  have h₂ := Nat.le_mul_of_pos_left (n^2/t) ht.pos
  unfold gap at *
  have hd : M-(n^2%t-s + n^2/t) = (t-1)*(n^2/t) := by
    rw [Nat.sub_mul,one_mul]
    omega
  have hf : M-(n^2%t-s) = t*(n^2/t) := by omega
  exact ⟨ht,hlt,by omega,by omega,by omega,
    by rw [hd]; exact dvd_mul_right ..,by rw [hf]; exact dvd_mul_right ..⟩

theorem shifted {k : ℕ} (hk : 4 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ M W s : ℕ, s ≤ 2*n → n^2 = M+s → 2*n ≤ k*W →
      a (k*n)^2 < a M ∨ a (k*n) < a M - a (M-W) := by
  filter_upwards [translated (B:=10) (C:=11) (L:=4) (U:=9) hk
      (by decide) (by decide) (by decide) (by decide),
    translated (B:=22) (C:=23) (L:=70) (U:=75) hk
      (by decide) (by decide) (by decide) (by decide),
    translated (B:=22) (C:=23) (L:=33) (U:=40) hk
      (by decide) (by decide) (by decide) (by decide),
    translated (B:=22) (C:=23) (L:=1) (U:=3) hk
      (by decide) (by decide) (by decide) (by decide),
    eventually_ge_atTop (100*k)] with n ht hu hv hw hn M W s hs he hwid
  obtain ⟨t,pt,tl,th,trl,trh,ts⟩ := ht s hs
  obtain ⟨u,pu,ul,uh,url,urh,us⟩ := hu s hs
  obtain ⟨v,pv,vl,vh,vrl,vrh,vs⟩ := hv s hs
  obtain ⟨w,pw,wl,wh,wrl,wrh,ws⟩ := hw s hs
  have hn₀ : 0 < n := by omega
  have hk₀ : 0 < k := by omega
  have hn₂ := Nat.mul_le_mul_right n hk
  obtain ⟨ht₅,ht₆⟩ := quotient hn₀ pt.pos (by decide : 0 < 10) hk₀
    (by omega : 1*(k*n) ≤ 1*t) th
  obtain ⟨hu₅,hu₆⟩ := quotient hn₀ pu.pos (by decide : 0 < 10) hk₀ ul.le uh
  obtain ⟨hv₅,hv₆⟩ := quotient hn₀ pv.pos (by decide : 0 < 10) hk₀ vl.le vh
  obtain ⟨hw₅,hw₆⟩ := quotient hn₀ pw.pos (by decide : 0 < 10) hk₀ wl.le wh
  have pos {x : ℕ} (hx : 0 < k*x) : 0 < x := Nat.pos_of_mul_pos_left hx
  have le {x y : ℕ} (hxy : k*x ≤ k*y) : x ≤ y := Nat.le_of_mul_le_mul_left hxy hk₀
  have htW : gap n s t + n^2/t ≤ W := le (by rw [gap,mul_add]; omega)
  have huW : gap n s u + n^2/u ≤ W := le (by rw [gap,mul_add]; omega)
  have hvW : gap n s v + n^2/v ≤ W := le (by rw [gap,mul_add]; omega)
  have hwW : gap n s w + n^2/w ≤ W := le (by rw [gap,mul_add]; omega)
  have h₁ : gap n s t + n^2/t ≤ gap n s u + n^2/u := le (by unfold gap; rw [mul_add,mul_add]; omega)
  have h₂ : gap n s u < gap n s v + n^2/v := Nat.lt_of_mul_lt_mul_left
    (show k*(gap n s u) < k*(gap n s v+n^2/v) by unfold gap; rw [mul_add]; omega)
  have h₃ : gap n s v ≤ gap n s w + n^2/w := le (by unfold gap; rw [mul_add]; omega)
  have h₄ : gap n s w ≤ gap n s t := le (by unfold gap; omega)
  have h₅ : gap n s v + n^2/v ≤ M := by
    have := Nat.div_add_mod (n^2) v
    have := Nat.le_mul_of_pos_left (n^2/v) pv.pos
    unfold gap
    omega
  exact cover (by omega : 2 ≤ n)
    (pair pt (by omega) he ts (pos (by omega)) htW)
    (pair pu (by omega) he us (pos (by omega)) huW)
    (pair pv (by omega) he vs (pos (by omega)) hvW)
    (pair pw (by omega) he ws (pos (by omega)) hwW)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (increasing.monotone (by omega))

end A211384Shift
