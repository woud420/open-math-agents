import A211384Offset19Promotion

/-!
# What the high row forces on all subsequent doubling quotients
-/
namespace A211384Offset19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
open A211384Bit19
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

structure Tail (m r : ℕ) : Prop where
  large : 2^128≤ m
  inside : 3*m≤2*r
  left : 52*a m<a (2*r)
  right : a (4*m)≤56*a m
  low : mult 2 r≤12

theorem HighRow.tail (h : HighRow t r) (hr : 2*r=3*t-1) (hm : 2^128≤ m)
    (hl : m<t) (h₄ : a (4*m)≤56*a m) : Tail m r := by
  obtain ⟨hy,hz,hD⟩ := h
  have ha := increasing hl
  rw [mult_eq 3 t,hy] at hz
  refine ⟨hm,by omega,?_,h₄,by omega⟩
  rw [hr]
  omega

theorem Tail.thin (h : Tail m r) (hx : r≤x) (hxy : x≤y) (hy : y≤2*m) (hQ : mult 2 x≤12) :
    mult 2 y≤ mult 2 x := by
  have h₀ := h.left.trans_le (increasing.monotone (show 2*r≤2*x by omega))
  have h₁ := (increasing.monotone (show 2*y≤4*m by omega)).trans h.right
  by_contra! ha
  have h₂ := Nat.mul_le_mul_right (a x) (show mult 2 x+1≤ mult 2 y by omega)
  have h₃ := Nat.mul_le_mul_left (mult 2 y) (increasing.monotone hxy)
  have h₄ := Nat.mul_le_mul_right (a x) hQ
  rw [Nat.succ_mul,←mult_eq] at h₂
  rw [←mult_eq 2 y] at h₃
  rw [←mult_eq 2 x] at h₄
  omega

theorem Tail.down (h : Tail m r) (hx : r≤x) (hxy : x≤y) (hy : y≤2*m) :
    mult 2 y≤ mult 2 x := by
  have h₀ := h.thin (x:=r) (y:=x) le_rfl hx (by omega) h.low
  exact h.thin hx hxy hy (h₀.trans h.low)

theorem Tail.low_at (h : Tail m r) (hx : r≤x) (hy : x≤2*m) :
    mult 2 x≤12 := (h.down le_rfl hx hy).trans h.low

theorem Tail.floor (h : Tail m r) (hx : r≤x) (hy : 5*x≤9*m)
    (he : ¬ManyBefore (4*m) 100000) : 6≤ mult 2 x := by
  have hm := h.large
  have hr := h.inside
  have hd := h.left.trans_le (increasing.monotone (show 2*r≤2*x by omega))
  have hb := h.right
  by_contra! hh
  have h₀ := Nat.mul_le_mul_right (a x) (show mult 2 x≤5 by omega)
  rw [←mult_eq] at h₀
  exact he (many_doubles (m:=x) (by norm_num at hm;omega) (by omega) (by omega) (by omega)).before

theorem Tail.six (h : Tail m r) (hx : r≤x) (hy : 5*x≤9*m)
    (he : ¬ManyBefore (4*m) 100000) (hr : mult 2 r=6) : mult 2 x=6 :=
  le_antisymm ((h.down le_rfl hx (by omega)).trans_eq hr) (h.floor hx hy he)

theorem Tail.steady (h : Tail m r) (hp : p.Prime) (hl : r<p) (hu : p≤2*m) :
    mult 2 (p-1)=mult 2 p := by
  have hm := h.large
  have hr := h.inside
  have hp' : 20≤p := by norm_num at hm;omega
  have h₀ := h.down (show r≤p-1 by omega) (by omega) hu
  have h₁ := h.low_at hl.le hu
  have h₂ := increasing (show 2*(p-1)<2*p by omega)
  rw [mult_eq 2 (p-1),mult_eq 2 p,OMA.A211384.prime_increment p (by omega) hp,mul_add,mul_one] at h₂
  have h₃ : p-1≤a (p-1) := increasing.id_le (p-1)
  by_contra! he
  have := Nat.mul_le_mul_right (a (p-1)) (show mult 2 p+1≤ mult 2 (p-1) by omega)
  rw [Nat.succ_mul] at this
  omega

theorem Tail.omit (h : Tail m r) (hp : p.Prime) (hl : r<p) (hu : p≤2*m) :
    ¬ mult 2 p∣a (2*p-1) := by
  have hm := h.large
  have hr := h.inside
  have hp' : 20≤p := by norm_num at hm;omega
  have hx := increasing (show 2*(p-1)<2*p-1 by omega)
  have hy := increasing (show 2*p-1<2*p by omega)
  rw [mult_eq 2 (p-1),h.steady hp hl hu] at hx
  rw [mult_eq 2 p,OMA.A211384.prime_increment p (by omega) hp,mul_add,mul_one] at hy
  intro hd
  have h₀ := Nat.le_of_dvd (Nat.sub_pos_of_lt hx) (Nat.dvd_sub hd (dvd_mul_right _ _))
  omega

theorem Tail.residues (h : Tail m r) (hp : p.Prime) (hl : r<p) (hu : p≤2*m) :
    p%33≠17 ∧ (p%21=11 ∨ p%27=14 → mult 2 p=9 ∧ 9≤ mult 2 r) := by
  have hm := h.large
  have hr := h.inside
  have hv := h.low_at hl.le hu
  have h₀ := prime_multiple hp (by norm_num at hm;omega)
  have h₁ := mult_lower hp.pos 2
  have h₂ := h.omit hp hl hu
  have h₃ : mult 2 p=3 ∨ mult 2 p=6 ∨ mult 2 p=9 ∨ mult 2 p=12 := by omega
  constructor
  · intro hs
    have h₄ := (by decide +kernel : 36∣a 33).trans (term_dvd (show 33∣2*p-1 by omega))
    apply h₂
    exact dvd_trans (by rcases h₃ with h|h|h|h <;> rw [h] <;> decide) h₄
  intro hs
  have h₄ : 12∣a (2*p-1) := by
    rcases hs with h|h
    · exact (by decide +kernel : 12∣a 21).trans (term_dvd (by omega))
    exact (by decide +kernel : 12∣a 27).trans (term_dvd (by omega))
  have h₅ : mult 2 p=9 := by
    by_contra! hh
    apply h₂
    exact dvd_trans (by rcases h₃ with h|h|h|h <;> first | omega | (rw [h] <;> decide)) h₄
  exact ⟨h₅,h₅.symm.le.trans (h.down le_rfl hl.le hu)⟩

theorem tail64 (hq : q.Prime) (hv : mult 2 (64*q)=2) (hw : 2< mult 2 (64*q-1))
    (hb : balanced t) (hp : t.Prime) (ht : t%32=11) (hl : 32*q<t) (hu : 5*t<6*(32*q))
    (hr : 2*r=3*t-1) (hd : 2*d∣t-1) (hd' : 1<d) (hd'' : d<1063) :
    ManyBefore (128*q) 100000 ∨ HighRow t r ∧ Tail (32*q) r := by
  rcases promote64 hq hv hw hb hp ht hl hu hr hd hd' hd'' with he|he
  · exact .inl he
  refine .inr ⟨he,he.tail hr (row64 hq hv hw).1.le hl ?_⟩
  have h₂ := (at64 A211384Bit19.four hq hv hw).2.1
  rw [show 4*(32*q)=2*(64*q) by omega,mult_eq 2 (64*q),hv,h₂]
  omega

end A211384Offset19
#print axioms A211384Offset19.Tail.down
#print axioms A211384Offset19.Tail.six
#print axioms A211384Offset19.Tail.residues
#print axioms A211384Offset19.tail64
