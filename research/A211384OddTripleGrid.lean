import A211384OddTripleUniform

/-!
# At least 100001 primes in both intervals force simultaneous drops
-/

namespace A211384OddTriple.Weighted

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
open A211384Drop A211384Short
set_option maxHeartbeats 3000000

variable {p q r n u v R k b : ℕ}

variable {m l x y d N : ℕ}

variable {s t z B e : ℕ}

theorem Base.drops (h : Base p q r B)
    (ha : mult p r ≤ B*mult p (5*r)) (hb : mult p r ≤ B*mult p (7*r))
    (hg : (4*part p q r)^2*B^4*a ((5*p)*r) <
      shared p q r ^ 2 * a ((45*p/4+1)*r)) :
    Drops p q r B 5 ∨ Drops p q r B 7 := by
  by_contra! he
  exact hg.not_ge (h.cross ha hb he.1 he.2)

theorem near_many (hp : 2^127 ≤ p) :
    ∃ f : Fin 100001 ↪o ℕ, ∀ i, Near p (f i) := by
  obtain ⟨f,hf⟩ := A211384Tenth.many (show 2^127≤45*p/28 by omega)
  refine ⟨f,fun i => ?_⟩
  obtain ⟨ha,hb,hc⟩ := hf i
  exact ⟨ha,by omega,by omega⟩

theorem top_many (hq : 7*2^127 ≤ q) (hl : l=5 ∨ l=7) :
    ∃ f : Fin 100001 ↪o ℕ, ∀ i, Top q l (f i) := by
  obtain ⟨f,hf⟩ := A211384Tenth.many (show 2^127≤q/l by rcases hl with rfl|rfl <;> omega)
  refine ⟨f,fun i => ?_⟩
  obtain ⟨ha,hb,hc⟩ := hf i
  rcases hl with rfl|rfl <;> exact ⟨ha,by omega,by omega⟩

theorem rectangle (h : Base p q r B) (hp : 2^127≤p) (hq : 7*2^127≤q)
    (ha : mult p r ≤ B*mult p (5*r)) (hb : mult p r ≤ B*mult p (7*r))
    (hg : (4*part p q r)^2*B^4*a ((5*p)*r) <
      shared p q r ^ 2 * a ((45*p/4+1)*r)) :
    ∃ (l : ℕ) (f g : Fin 100001 ↪o ℕ), (l=5 ∨ l=7) ∧
      (∀ i, Near p (f i)) ∧ (∀ j, Top q l (g j)) ∧
      ∀ i j, f i*(g j*(l*r)) < 2*(p*q*r) ∧
        B*mult (f i) (g j*(l*r)) < mult (f i) (l*r) ∧
        B*mult (g j) (f i*(l*r)) < mult (g j) (l*r) ∧
        B*(a (f i*(g j*(l*r)))/M (f i*(g j*(l*r)))) < shared (f i) (g j) (l*r) := by
  obtain ⟨l,hl,hd⟩ : ∃ l, (l=5 ∨ l=7) ∧ Drops p q r B l := by
    rcases h.drops ha hb hg with he|he
    · exact ⟨5,.inl rfl,he⟩
    exact ⟨7,.inr rfl,he⟩
  obtain ⟨f,hf⟩ := near_many hp
  obtain ⟨g,hg⟩ := top_many hq hl
  refine ⟨l,f,g,hl,hf,hg,fun i j => ?_⟩
  have hh := hd _ _ (hf i) (hg j)
  have hl₀ : 0<l := by omega
  obtain ⟨h₁,_,h₂⟩ := big_common (hf i).1 (hg j).1 (Nat.mul_pos hl₀ h.hr.pos) hh
  refine ⟨?_,hh,h₂,h₁⟩
  have hs := Nat.mul_lt_mul_of_pos_right (hf i).2.2 (Nat.mul_pos hl₀ (hg j).1.pos)
  have ht := Nat.mul_lt_mul_of_pos_left (hg j).2.2 h.hp.pos
  rw [←mul_assoc (f i),←mul_assoc (f i*g j),←mul_assoc 2]
  exact Nat.mul_lt_mul_of_pos_right (by nlinarith only [hs,ht]) h.hr.pos

theorem Base.forced (h : Base p q r B) (hp : 2^127≤p) (hq : 7*2^127≤q)
    (ha : mult p r ≤ B*mult p (5*r)) (hb : mult p r ≤ B*mult p (7*r))
    (he : ¬Earlier (2*(p*q*r)))
    (hc : (4*part p q r)^2*B^4 ≤ 6*shared p q r^2) :
    Drops p q r B 5 ∨ Drops p q r B 7 := by
  have hm : 2^127≤5*p*r :=
    (show 2^127≤5*p by omega).trans (Nat.le_mul_of_pos_right _ h.hr.pos)
  have hu : (45*p/4+1)*r ≤ 2*(p*q*r) := by
    rw [←mul_assoc 2]
    apply Nat.mul_le_mul_right
    have h₀ := Nat.mul_le_mul_left p (show 10≤q by omega)
    omega
  have hd : 9*(5*p*r)≤4*((45*p/4+1)*r) := by
    rw [←mul_assoc,←mul_assoc 4]
    exact Nat.mul_le_mul_right _ (by omega)
  have hh := two_ninth hm hd hu he
  have hs : 0<shared p q r :=
    Nat.gcd_pos_of_pos_left _ (h.hp.pos.trans_le (mult_lower h.hr.pos p))
  apply h.drops ha hb
  apply (Nat.mul_le_mul_right _ hc).trans_lt
  rw [mul_comm 6, mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left hh (Nat.pow_pos hs)

end A211384OddTriple.Weighted
#print axioms A211384OddTriple.Weighted.rectangle
#print axioms A211384OddTriple.Weighted.Base.forced
