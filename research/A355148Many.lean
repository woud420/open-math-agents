import Mathlib

/-!
# Arbitrarily many decompositions in OEIS A355148

The next three definitions are reproduced from @jagraj28's statement in
https://github.com/lefttosolve2/open-math-agents/blob/399367a70/statements/oeis-a355148.lean
under Apache 2.0. This file needs only Mathlib.
-/

namespace OMA.S_oeis_a355148

/-- `m` is a `d`-digit decimal palindrome (no leading zero). -/
abbrev IsDPal (d m : ℕ) : Prop :=
  (Nat.digits 10 m).length = d ∧ (Nat.digits 10 m).reverse = Nat.digits 10 m

/-- Unordered decompositions `N = p * q`, `p ≤ q`, into two `d`-digit palindromes. -/
def decomps (d N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc (10 ^ (d - 1)) (10 ^ d - 1)) ×ˢ (Finset.Icc (10 ^ (d - 1)) (10 ^ d - 1))).filter
    (fun pq => pq.1 ≤ pq.2 ∧ IsDPal d pq.1 ∧ IsDPal d pq.2 ∧ pq.1 * pq.2 = N)

/-- `N` has `2d` digits and is the concatenation of two `d`-digit palindromes. -/
abbrev IsConcat (d N : ℕ) : Prop :=
  1 ≤ d ∧ (Nat.digits 10 N).length = 2 * d ∧ IsDPal d (N / 10 ^ d) ∧ IsDPal d (N % 10 ^ d)


end OMA.S_oeis_a355148

/-!
For every K, infinitely many concatenations in A355148 have at least K
different unordered decompositions. The construction starts from the example
153535351846464648 in https://oeis.org/A355148 and does not assert exact multiplicity.

At odd width d = 2 r + 3 take N = 152 (10^(d-1)-1) (10^d-1) / 99.
Its high and low blocks begin 15353... and 84646... . For each odd m = 2 k + 1
such that m divides d and m+1 divides d-1, use the larger factor formed
by repeating the length m palindrome 8080...8 exactly d/m times.
The smaller factor has outer digits 1. Inside them, repeat a length m
block separated by 2s. That block is 7 if m = 1, and 8 followed by m-2
nines and another 8 otherwise. Their values are evaluated in the integers
after clearing the geometric series denominators.

Different m give different smaller factors. Squaring d preserves all
previously admissible m and adds m = d, since d+1 divides d²-1.
The proof starts at d = 3 and iterates this operation.
-/
namespace PalProducts

open OMA.S_oeis_a355148

def val (L : List ℕ) : ℤ := ((Nat.ofDigits 10 L : ℕ) : ℤ)
def valid (L : List ℕ) := ∀ i ∈ L, i < 10
def symm (L : List ℕ) := L.reverse = L
def rep (L : List ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => L ++ rep L n

theorem rep_len (L : List ℕ) (n : ℕ) : (rep L n).length = L.length*n := by
  induction n with
  | zero => simp [rep]
  | succ n ih => simp [rep, ih, Nat.mul_succ, add_comm]

theorem rep_rev (L : List ℕ) (n : ℕ) : (rep L n).reverse = rep L.reverse n := by
  have hv (S : List ℕ) (k : ℕ) : rep S k ++ S = S ++ rep S k := by
    induction k with
    | zero => simp [rep]
    | succ k ih => simp [rep, ih]
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [rep, List.reverse_append, ih, hv, rep]

theorem rep_ok {L : List ℕ} (h : valid L) (n : ℕ) : valid (rep L n) := by
  induction n with
  | zero => simp [valid, rep]
  | succ n ih =>
    intro i hi
    rw [rep,List.mem_append] at hi
    exact hi.elim (h i) (ih i)

theorem val_app (L M : List ℕ) : val (L ++ M) = val L + 10^L.length * val M := by
  simp [val, Nat.ofDigits_append]

theorem val_cons (a : ℕ) (L : List ℕ) : val (a :: L) = a + 10 * val L := by
  simp [val, Nat.ofDigits_cons]

theorem rep_eq (L : List ℕ) (n : ℕ) :
    ((10:ℤ)^L.length-1) * val (rep L n) = val L * (10^(L.length*n)-1) := by
  induction n with
  | zero => simp [rep,val]
  | succ n ih =>
    rw [rep, val_app, Nat.mul_succ, pow_add]
    linear_combination (10:ℤ)^L.length * ih

theorem from_list {L : List ℕ} {a d : ℕ} (hl : L.length = d) (hs : symm L)
    (hv : valid L) (ha : L.head? = some a) (hn : a ≠ 0) :
    IsDPal d (Nat.ofDigits 10 L) := by
  have hne (h : L ≠ []) : L.getLast h ≠ 0 := by
    have hr : L.reverse.head? = some a := by rw [show L.reverse = L from hs, ha]
    rw [List.head?_reverse, List.getLast?_eq_some_getLast h] at hr
    exact (Option.some.inj hr).symm ▸ hn
  rw [IsDPal,Nat.digits_ofDigits _ (by decide) L hv hne]
  exact ⟨hl,hs⟩

def inside (c : ℕ) (L : List ℕ) (k : ℕ) := L ++ rep (c::L) k
def wrap (b c : ℕ) (L : List ℕ) (k : ℕ) := b :: (inside c L k ++ [b])

theorem inside_succ (c : ℕ) (L : List ℕ) (k : ℕ) :
    inside c L (k+1) = L ++ c :: inside c L k := by simp [inside, rep]

theorem inside_rev (c : ℕ) {L : List ℕ} (hs : symm L) (k : ℕ) :
    symm (inside c L k) := by
  have hv (t : ℕ) : inside c L (t+1) = inside c L t ++ c :: L := by
    induction t with
    | zero => simp [inside,rep]
    | succ t ih =>
      rw [inside_succ]
      conv_rhs => rw [inside_succ]
      rw [ih]; simp
  induction k with
  | zero => simpa [inside,rep]
  | succ k ih =>
    unfold symm at *
    rw [inside_succ, List.reverse_append, List.reverse_cons, ih, hs, ← inside_succ, hv]
    simp

def width (m k : ℕ) := (m+1)*(k+1) + 1

theorem wrap_pal {b c : ℕ} {L : List ℕ} (hb : b ≠ 0) (hl : b < 10) (hc : c < 10)
    (hs : symm L) (hv : valid L) (k : ℕ) :
    IsDPal (width L.length k) (Nat.ofDigits 10 (wrap b c L k)) := by
  refine from_list (a:=b) ?_ ?_ ?_ rfl hb
  · simp [wrap,inside,rep_len,width,Nat.mul_succ]; omega
  · have h := inside_rev c hs k
    unfold symm at *
    simp [wrap,h]
  · have hc' : valid (c::L) := by simpa [valid] using And.intro hc hv
    have hr := rep_ok hc' k
    intro i hi
    simp only [wrap,inside,List.mem_cons,List.mem_append,List.not_mem_nil, or_false] at hi
    rcases hi with rfl | (h | h) | rfl
    · exact hl
    · exact hv i h
    · exact hr i h
    · exact hl

theorem wrap_eq (b c : ℕ) (L : List ℕ) (k : ℕ) :
    ((10:ℤ)^(L.length+1)-1) * val (wrap b c L k) =
      ((c:ℤ)-b + 10*val L + b*10^(L.length+1)) * 10^((L.length+1)*(k+1)) +
        ((b:ℤ)-c)*10^(L.length+1) - b - 10*val L := by
  have h := rep_eq (c::L) k
  rw [List.length_cons, val_cons] at h
  rw [wrap, val_cons, val_app, inside, val_app, List.length_append, rep_len, List.length_cons]
  rw [show val [b] = b by simp [val, Nat.ofDigits_singleton], Nat.mul_succ,
    pow_add, pow_add]
  linear_combination (10:ℤ)^(L.length+1) * h

theorem pal_range {d p : ℕ} (hd : 1 ≤ d) (h : IsDPal d p) :
    10^(d-1) ≤ p ∧ p < 10^d := by
  have hp : p ≠ 0 := by
    intro h0
    have hx := h.1
    simp [h0] at hx
    omega
  have ha := Nat.base_pow_length_digits_le 10 p (by decide) hp
  have hb := Nat.lt_base_pow_length_digits (m:=p) (by decide : 1 < 10)
  rw [h.1] at ha hb
  have he : (10:ℕ)^d = 10^(d-1) * 10 := by rw [← pow_succ, Nat.sub_add_cancel hd]
  rw [he] at ha
  exact ⟨by omega,hb⟩

def upper (r : ℕ) := (Nat.ofDigits 10 (wrap 1 3 [5] r) : ℕ)
def lower (r : ℕ) := (Nat.ofDigits 10 (wrap 8 6 [4] r) : ℕ)
def total (r : ℕ) := lower r + 10^(2*r+3) * upper r

theorem upper_pal (r : ℕ) : IsDPal (2*r+3) (upper r) := by
  rw [show 2*r+3 = width [5].length r by simp [width]; omega]
  exact wrap_pal (c:=3) (b:=1) (by decide) (by decide) (by decide)
    (by decide : [5].reverse = [5]) (by simp [valid]) _

theorem lower_pal (r : ℕ) : IsDPal (2*r+3) (lower r) := by
  rw [show 2*r+3 = width [4].length r by simp [width]; omega]
  exact wrap_pal (c:=6) (b:=8) (by decide) (by decide) (by decide)
    (by decide : [4].reverse = [4]) (by simp [valid]) _

theorem total_concat (r : ℕ) : IsConcat (2*r+3) (total r) := by
  let d := 2*r+3
  have u := upper_pal r
  have l := lower_pal r
  obtain ⟨hu,hu'⟩ := pal_range (by omega) u
  obtain ⟨_,hl⟩ := pal_range (by omega) l
  rw [IsConcat,total, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hl, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]
  refine ⟨by omega,?_,u,l⟩
  have low : 10^(2*d-1) ≤ lower r + 10^d * upper r := by
    rw [show 2*d-1 = d+(d-1) by dsimp [d]; omega, pow_add]
    exact (Nat.mul_le_mul_left _ hu).trans (Nat.le_add_left _ _)
  have high : lower r + 10^d * upper r < 10^(2*d) := by
    rw [two_mul, pow_add 10 d d]
    calc
      _ < 10^d*(upper r+1) := by rw [Nat.mul_succ,add_comm (lower r)]; exact Nat.add_lt_add_left hl _
      _ ≤ _ := Nat.mul_le_mul_left _ hu'
  have ne : lower r + 10^d * upper r ≠ 0 := (lt_of_lt_of_le (by positivity) low).ne'
  rw [Nat.length_digits _ _ (by decide) ne]
  have h1 := Nat.le_log_of_pow_le (by decide : 1 < 10) low
  have h2 := Nat.log_lt_of_lt_pow ne high
  exact (show ∀ m : ℕ, 2*d-1 ≤ m → m < 2*d → m+1 = 2*d by dsimp [d]; omega) _ h1 h2

theorem total_eq (r : ℕ) :
    99*(total r:ℤ) = 152*((10:ℤ)^(2*r+2)-1)*(10^(2*r+3)-1) := by
  have hu := wrap_eq 1 3 [5] r
  have hl := wrap_eq 8 6 [4] r
  norm_num only [List.length_cons,List.length_nil, show val [5] = 5 by decide,
    show val [4] = 4 by decide, Nat.cast_ofNat, Nat.cast_one] at hu hl
  change _ * ((lower r + 10^(2*r+3) * upper r : ℕ):ℤ) = _
  push_cast
  change 99 * (val (wrap 8 6 [4] r) + 10^(2*r+3) * val (wrap 1 3 [5] r)) = _
  linear_combination hl + (10:ℤ)^(2*r+3) * hu

def core : ℕ → List ℕ
  | 0 => [7]
  | k+1 => 8 :: (List.replicate (2*k+1) 9 ++ [8])

theorem core_length (k : ℕ) : (core k).length = 2*k+1 := by
  cases k <;> simp [core]; omega

theorem core_valid (k : ℕ) : valid (core k) := by
  cases k with
  | zero => simp [valid,core]
  | succ k =>
    intro i hi
    simp [core,List.mem_replicate] at hi
    omega

theorem core_symm (k : ℕ) : symm (core k) := by
  cases k <;> simp [symm,core]

theorem core_val (k : ℕ) : 10*val (core k) = 9*(10:ℤ)^(2*k+1)-20 := by
  have nines (t : ℕ) : val (List.replicate t 9) = 10^t - 1 := by
    induction t with
    | zero => simp [val]
    | succ t ih => rw [List.replicate_succ, val_cons, ih, pow_succ]; norm_num; ring
  cases k with
  | zero => decide
  | succ k =>
    rw [core,val_cons,val_app,nines,List.length_replicate,show val [8] = 8 by decide]
    norm_num
    ring

def small (k t : ℕ) := (Nat.ofDigits 10 (wrap 1 2 (core k) t) : ℕ)
def block (k : ℕ) := 8 :: rep [0,8] k
def large (k u : ℕ) := (Nat.ofDigits 10 (rep (block k) (u+1)) : ℕ)

theorem small_pal (k t : ℕ) : IsDPal ((2*k+2)*(t+1)+1) (small k t) := by
  have h := wrap_pal (b:=1) (c:=2) (by decide) (by decide) (by decide)
    (core_symm k) (core_valid k) t
  rwa [core_length, width] at h

theorem small_eq (k t : ℕ) :
    (10^(2*k+2)-1)*(small k t:ℤ) =
    19*(10^(2*k+1)-1)*(10^((2*k+2)*(t+1))-1) := by
  have h := wrap_eq 1 2 (core k) t
  rw [core_length] at h
  norm_num only [Nat.cast_one,Nat.cast_ofNat] at h
  change (10^(2*k+2)-1)*val (wrap 1 2 (core k) t) = _
  linear_combination h + ((10:ℤ)^((2*k+2)*(t+1)) - 1) * core_val k

theorem block_len (k : ℕ) : (block k).length = 2*k+1 := by
  simp [block, rep_len]

theorem block_eq (k : ℕ) : 99*val (block k) = 8*(10^(2*k+2)-1) := by
  have h := rep_eq [0,8] k
  norm_num only [List.length_cons,List.length_nil,show val [0,8] = 80 by decide] at h
  rw [block,val_cons]
  norm_num
  linear_combination 10*h

theorem block_pal (k : ℕ) : symm (block k) := by
  have h := inside_rev 0 (show symm [8] by rfl) k
  simpa only [inside,List.singleton_append,block] using h

theorem large_pal (k u : ℕ) : IsDPal ((2*k+1)*(u+1)) (large k u) := by
  refine from_list (a:=8) ?_ ?_ ?_ rfl (by decide)
  · rw [rep_len,block_len]
  · unfold symm
    rw [rep_rev,show (block k).reverse = block k from block_pal _]
  · apply rep_ok
    have h := rep_ok (show valid [0,8] by simp [valid]) k
    simpa [valid,block] using h

theorem large_eq (k u : ℕ) :
    99*(10^(2*k+1)-1)*(large k u:ℤ) =
    8*(10^(2*k+2)-1)*(10^((2*k+1)*(u+1))-1) := by
  have h := rep_eq (block k) (u+1)
  rw [block_len] at h
  change 99 * _ * val (rep (block k) (u+1)) = _
  linear_combination 99*h + ((10:ℤ)^((2*k+1)*(u+1))-1) * block_eq k

private theorem comparison {x A p q N : ℤ} (hx : 1 < x) (hA : 1 < A)
    (hs : (10*x-1)*p = 19*(x-1)*(A-1))
    (hl : 99*(x-1)*q = 8*(10*x-1)*(10*A-1))
    (hn : 99*N = 152*(A-1)*(10*A-1)) :
    p < q ∧ p*q = N := by
  have ha : 0 < x-1 := by omega
  have hb : 0 < 10*x-1 := by omega
  constructor
  · have hp : p < 2*A := by
      apply lt_of_mul_lt_mul_left _ hb.le
      rw [hs]
      nlinarith [mul_pos ha (show 0 < A-1 by omega)]
    have hq : 2*A < q := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ 99*(x-1) by omega)
      rw [hl]
      nlinarith [mul_pos ha (show 0 < A-1 by omega)]
    exact hp.trans hq
  · apply mul_left_cancel₀ (show (10*x-1)*(99*(x-1)) ≠ 0 by positivity)
    calc
      _ = ((10*x-1)*p) * (99*(x-1)*q) := by ring
      _ = _ := by rw [hs,hl]; linear_combination -(10*x-1)*(x-1)*hn

private theorem different {x y A p : ℤ} (hA : 1 < A)
    (hs : (10*x-1)*p = 19*(x-1)*(A-1))
    (ht : (10*y-1)*p = 19*(y-1)*(A-1)) : x = y := by
  have h : 171 * (A-1) * (x-y) = 0 := by
    linear_combination (10*x-1)*ht - (10*y-1)*hs
  have hne : 171 * (A-1) ≠ 0 := by
    have : 0 < A-1 := by omega
    positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hne)

def fits (d k : ℕ) : Prop := 2*k+1 ∣ d ∧ 2*k+2 ∣ d-1

theorem construction (r k : ℕ) (h : fits (2*r+3) k) :
    ∃ z ∈ decomps (2*r+3) (total r),
      (10*10^(2*k+1)-1)*(z.1:ℤ) = 19*(10^(2*k+1)-1)*(10^(2*r+2)-1) := by
  obtain ⟨⟨u,hu⟩,⟨t,ht⟩⟩ := h
  change 2*r+2 = (2*k+2)*t at ht
  cases u with
  | zero => simp at hu
  | succ u =>
    cases t with
    | zero => simp at ht
    | succ t =>
      have hs := small_eq k t
      have hl := large_eq k u
      have hn := total_eq r
      rw [← ht, show 2*k+2 = (2*k+1)+1 by omega, pow_succ 10 (2*k+1),
        mul_comm _ 10] at hs
      rw [← hu, pow_succ 10 (2*k+1), mul_comm _ 10, pow_succ 10 (2*r+2), mul_comm _ 10] at hl
      rw [pow_succ 10 (2*r+2), mul_comm _ 10] at hn
      have hx : 1 < (10:ℤ)^(2*k+1) := one_lt_pow₀ (by decide) (by omega)
      have hA : 1 < (10:ℤ)^(2*r+2) := one_lt_pow₀ (by decide) (by omega)
      obtain ⟨hle,heq⟩ := comparison hx hA hs hl hn
      have hp := small_pal k t
      have hq := large_pal k u
      rw [← ht] at hp
      rw [← hu] at hq
      refine ⟨(small k t,large k u), Finset.mem_filter.mpr ⟨?_,?_,hp,hq,?_⟩,hs⟩
      · exact Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨(pal_range (by omega) hp).1,Nat.le_sub_one_of_lt (pal_range (by omega) hp).2⟩,
           Finset.mem_Icc.mpr ⟨(pal_range (by omega) hq).1,Nat.le_sub_one_of_lt (pal_range (by omega) hq).2⟩⟩
      · exact_mod_cast hle.le
      · exact_mod_cast heq

theorem count_lower (r : ℕ) (s : Finset ℕ) (hf : ∀ k ∈ s, fits (2*r+3) k) :
    s.card ≤ (decomps (2*r+3) (total r)).card := by
  classical
  choose! f hmem heq using fun k hk => construction r k (hf k hk)
  apply Finset.card_le_card_of_injOn f hmem
  intro i hi j hj hij
  have ht := heq i hi
  rw [hij] at ht
  have hA : 1 < (10:ℤ)^(2*r+2) := one_lt_pow₀ (by decide) (by omega)
  have h := different hA ht (heq j hj)
  have := (pow_right_strictMono₀ (by decide : (1:ℤ) < 10)).injective h
  omega

/-- Squaring the width keeps every eligible odd block, and admits the old width itself. -/
theorem extend (r : ℕ) (s : Finset ℕ) (hf : ∀ k ∈ s, fits (2*r+3) k)
    (hb : ∀ k ∈ s, 2*k+1 < 2*r+3) :
    ∃ t : ℕ, 2*t+3 = (2*r+3)^2 ∧ r < t ∧
      ∃ S : Finset ℕ, S.card = s.card+1 ∧
        (∀ k ∈ S, fits (2*t+3) k) ∧ ∀ k ∈ S, 2*k+1 < 2*t+3 := by
  let t := 2*r^2+6*r+3
  have ht : 2*t+3 = (2*r+3)^2 := by unfold t; ring
  have hgt : r < t := by unfold t; omega
  have hr : r+1 ∉ s := fun h => by have := hb _ h; omega
  have he : 2*t+3-1 = (2*r+2)*(2*r+4) := by
    rw [show 2*t+3-1 = 2*t+2 by omega]
    unfold t; ring
  refine ⟨t,ht,hgt,insert (r+1) s,Finset.card_insert_of_notMem hr,?_,?_⟩
  · intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · rw [fits, he, ht]
      refine ⟨?_,?_⟩
      · rw [show 2*(r+1)+1 = 2*r+3 by omega,sq]
        exact dvd_mul_right ..
      · rw [show 2*(r+1)+2 = 2*r+4 by omega]
        exact dvd_mul_left ..
    · obtain ⟨ha,hb⟩ := hf k hk
      rw [fits, he, ht, sq]
      exact ⟨ha.trans (dvd_mul_right ..), hb.trans (dvd_mul_right ..)⟩
  · intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · omega
    · have := hb k hk
      omega

theorem supply (n : ℕ) : ∃ r : ℕ, n ≤ r+1 ∧
    ∃ s : Finset ℕ, s.card = n+1 ∧
      (∀ k ∈ s, fits (2*r+3) k) ∧ ∀ k ∈ s, 2*k+1 < 2*r+3 := by
  induction n with
  | zero => exact ⟨0,by decide,{0},rfl,by simp [fits],by simp⟩
  | succ n ih =>
    obtain ⟨r,hr,s,hs,hf,hb⟩ := ih
    obtain ⟨t,_,ht,S,hS,H⟩ := extend r s hf hb
    exact ⟨t,by omega,S,by omega,H⟩

/-- Every prescribed lower bound for the number of decompositions occurs infinitely often. -/
theorem arbitrarily_many (K : ℕ) :
    Set.Infinite {N : ℕ | ∃ d : ℕ, IsConcat d N ∧ K ≤ (decomps d N).card} := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨r,hr,s,hc,hf,_⟩ := supply (K+B)
  have h := count_lower r s hf
  refine ⟨total r,⟨2*r+3,total_concat r,by omega⟩,?_⟩
  obtain ⟨hu,_⟩ := pal_range (by omega) (upper_pal r)
  have h1 : 1 ≤ upper r := le_trans (by exact Nat.one_le_pow _ _ (by decide)) hu
  have hh := Nat.lt_two_pow_self (n:=B)
  have h2 : 2^B ≤ (10:ℕ)^(2*r+3) :=
    (Nat.pow_le_pow_left (by decide : 2 ≤ 10) B).trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact (hh.trans_le h2).trans_le (le_trans
    (Nat.le_mul_of_pos_right _ h1) (Nat.le_add_left _ _))

#print axioms arbitrarily_many

/-- For widths 3p with p prime and p = 3 modulo 4, p greater than 3,
the construction yields precisely two choices of block length. -/
theorem two_blocks {p : ℕ} (hp : p.Prime) (h3 : 3 < p) (h4 : p % 4 = 3) (k : ℕ) :
    fits (3*p) k ↔ k = 0 ∨ k = 1 := by
  constructor
  · rintro ⟨hu,hv⟩
    obtain ⟨x,y,hx,hy,h⟩ := Nat.dvd_mul.mp hu
    rcases (Nat.dvd_prime hp).mp hy with rfl|ey
    · rcases (Nat.dvd_prime Nat.prime_three).mp hx with h₁|h₁ <;> simp [h₁] at h <;> omega
    · subst y
      rcases (Nat.dvd_prime Nat.prime_three).mp hx with rfl|rfl
      · simp at h
        have hd : p+1 ∣ 4 := by
          have hbase : p+1 ∣ 3*(p+1) := dvd_mul_left ..
          have hv' : p+1 ∣ 3*p-1 := by rwa [show p+1 = 2*k+2 by omega]
          have := Nat.dvd_sub hbase hv'
          rwa [show 3*(p+1)-(3*p-1)=4 by omega] at this
        have := Nat.le_of_dvd (by decide) hd
        omega
      · have := Nat.le_of_dvd (by omega : 0 < 3*p-1) hv
        omega
  · rintro (rfl|rfl) <;> rw [fits] <;> constructor
    · exact one_dvd _
    · omega
    · exact dvd_mul_right ..
    · omega

theorem infinitely_many_two_blocks :
    Set.Infinite {d : ℕ | (∃ r, d = 2*r+3) ∧ (∀ k, fits d k ↔ k = 0 ∨ k = 1)} := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨p,hp,hpr,h4⟩ := Nat.forall_exists_prime_gt_and_modEq (B+3)
    (by decide : (4:ℕ) ≠ 0) (by decide : Nat.Coprime 3 4)
  have he : p % 4 = 3 := h4
  exact ⟨3*p,⟨⟨(3*p-3)/2,by omega⟩,two_blocks hpr (by omega) he⟩,by omega⟩

#print axioms infinitely_many_two_blocks

/-- A converse only on the widths with two eligible blocks would suffice.
Only the shape of the smaller factor needs to be recognized. -/
theorem exact_if_recognized
    (recognize : ∀ r p : ℕ, p.Prime → 3 < p → p % 4 = 3 → 2*r+3 = 3*p →
      ∀ z ∈ decomps (2*r+3) (total r), ∃ k, fits (2*r+3) k ∧
        (10*10^(2*k+1)-1)*(z.1:ℤ) = 19*(10^(2*k+1)-1)*(10^(2*r+2)-1)) :
    Set.Infinite {N : ℕ | ∃ d : ℕ, IsConcat d N ∧ (decomps d N).card = 2} := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨p,hp,hpr,h4⟩ := Nat.forall_exists_prime_gt_and_modEq (B+3)
    (by decide : (4:ℕ) ≠ 0) (by decide : Nat.Coprime 3 4)
  let r := (3*p-3)/2
  have hr : 2*r+3 = 3*p := by change p % 4 = 3 at h4; unfold r; omega
  have hf : ∀ k, fits (2*r+3) k ↔ k = 0 ∨ k = 1 := by
    rw [hr]
    exact two_blocks hpr (by omega) h4
  refine ⟨total r,⟨2*r+3,total_concat r,?_⟩,?_⟩
  · have low := count_lower r {0,1} (by simp [hf])
    have card : ({0,1} : Finset ℕ).card = 2 := by decide
    rw [card] at low
    refine le_antisymm ?_ low
    rw [← card]
    choose! f hfit heq using recognize r p hpr (by omega) h4 hr
    apply Finset.card_le_card_of_injOn f
    · intro z hz
      simpa using (hf _).mp (hfit z hz)
    · intro x hx y hy hxy
      have hl := heq x hx
      rw [hxy] at hl
      have hpw : 0 < (10:ℤ)^(2*f y+1) := by positivity
      have hne : (10*10^(2*f y+1)-1:ℤ) ≠ 0 := by omega
      have he : x.1 = y.1 := by exact_mod_cast mul_left_cancel₀ hne (hl.trans (heq y hy).symm)
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      have hxpos := (pal_range (by omega) hx'.2.1).1
      have hxne : y.1 ≠ 0 := by rw [← he]; exact (lt_of_lt_of_le (by positivity) hxpos).ne'
      have hprod := hx'.2.2.2.trans hy'.2.2.2.symm
      rw [he] at hprod
      exact Prod.ext he (mul_left_cancel₀ hxne hprod)
  · obtain ⟨hu,_⟩ := pal_range (by omega) (upper_pal r)
    have h1 : 1 ≤ upper r := le_trans (by exact Nat.one_le_pow _ _ (by decide)) hu
    have hh := Nat.lt_two_pow_self (n:=B)
    have h2 : 2^B ≤ (10:ℕ)^(2*r+3) :=
      (Nat.pow_le_pow_left (by decide : 2 ≤ 10) B).trans (Nat.pow_le_pow_right (by decide) (by omega))
    exact (hh.trans_le h2).trans_le (le_trans
      (Nat.le_mul_of_pos_right _ h1) (Nat.le_add_left _ _))

#print axioms exact_if_recognized

end PalProducts
