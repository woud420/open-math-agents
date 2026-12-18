import A211384Odd21Endpoint

namespace A211384Odd21
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
variable {d p q r t k x y z i u v m n : ℕ}


private theorem tail_props (l : List ℕ) (hl : ∀ p∈l, p.Prime ∧ 3≤p) :
    0<l.prod ∧ ¬2∣l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨hp,hp'⟩ := hl p (by simp)
    obtain ⟨hx,ho⟩ := ih (fun q hq => hl q (by simp [hq]))
    rw [List.prod_cons]
    exact ⟨Nat.mul_pos hp.pos hx,fun h => ho ((Nat.prime_two.dvd_mul.mp h).resolve_left
      (by have := hp.eq_two_or_odd;omega))⟩

theorem chain (he : ¬Decrease n) (hx : 2237≤x) (ho : ¬2∣x)
    (l : List ℕ) (hl : ∀ p∈l, p.Prime ∧ 3≤p) (hu : x*l.prod≤n) :
    (2^14)^l.length * a x * (l.map a).prod ≤ a (x*l.prod) ∧
    16383^l.length * (l.map a).prod * surplus (primeLinks x) ≤
      surplus (pack l ++ primeLinks x) := by
  induction l with
  | nil => simp [pack]
  | cons p l ih =>
    obtain ⟨hp,hp'⟩ := hl p (by simp)
    have ht : ∀ q∈l, q.Prime ∧ 3≤q := fun q hq => hl q (by simp [hq])
    obtain ⟨hy,ho'⟩ := tail_props l ht
    rw [List.prod_cons,show x*(p*l.prod)=x*l.prod*p by ring] at hu ⊢
    have hv := hx.trans (Nat.le_mul_of_pos_right _ hy)
    have hg := prime_large he hv
      (fun h => (Nat.prime_two.dvd_mul.mp h).elim ho ho') hp hp' hu
    obtain ⟨ha,hb⟩ := ih ht ((Nat.le_mul_of_pos_right _ hp.pos).trans hu)
    rw [List.length_cons,List.map_cons,List.prod_cons,pow_succ,pow_succ]
    constructor
    · calc
        _ = 2^14*((2^14)^l.length*a x*(l.map a).prod)*a p := by ring
        _ ≤ 2^14*a (x*l.prod)*a p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ha)
        _ ≤ _ := hg.le
    have h₁ : A211384Greedy.index (pack l ++ primeLinks x)=x*l.prod := by
      have h₂ : A211384Greedy.index (pack l)=l.prod := by
        simp [A211384Greedy.index,pack,List.map_map,Function.comp_def]
      change (List.map Prod.fst (pack l ++ primeLinks x)).prod = _
      rw [List.map_append,List.prod_append]
      change A211384Greedy.index (pack l) * A211384Greedy.index (primeLinks x) = _
      rw [h₂,index_primeLinks (by omega : x≠0),mul_comm]
    have h₂ : 16383*a p ≤ mult p (x*l.prod)-a (p-1) := by
      rw [mul_comm (x*l.prod) p,mult_eq p,mul_right_comm (2^14)] at hg
      have h₃ := Nat.lt_of_mul_lt_mul_right hg
      rw [OMA.A211384.prime_increment p hp' hp] at h₃ ⊢
      omega
    rw [show pack (p::l)=(p,p-1)::pack l by rfl,List.cons_append,surplus,h₁]
    calc
      _ = (16383*a p)*(16383^l.length*(l.map a).prod*surplus (primeLinks x)) := by ring
      _ ≤ _ := Nat.mul_le_mul h₂ hb

end A211384Odd21
#print axioms A211384Odd21.chain
