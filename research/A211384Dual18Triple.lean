import A211384Dual18Previous

/-!
# Earlier quotient four runs forced by the triple alternative
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}


theorem rearrange (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hx : x∈(p*q*r).primeFactors) (hy : y∈(p*q*r).primeFactors)
    (hv : v∈(p*q*r).primeFactors) (hxy : x≠y) (hxv : x≠v) (hyv : y≠v) :
    p*q*r=x*y*v := by
  rw [Nat.primeFactors_mul (Nat.mul_pos hp.pos hq.pos).ne' hr.ne_zero,
    Nat.primeFactors_mul hp.ne_zero hq.ne_zero,hp.primeFactors,hq.primeFactors,hr.primeFactors]
    at hx hy hv
  simp only [Finset.mem_union,Finset.mem_singleton] at hx hy hv
  rcases hx with (hx|hx)|hx <;> rcases hy with (hy|hy)|hy <;>
    rcases hv with (hv|hv)|hv <;> subst x <;> subst y <;> subst v <;>
    first | contradiction | ac_rfl

def Triple (p q r : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ r.Prime ∧ 3≤p ∧ 3≤q ∧ 3≤r ∧
  p≠q ∧ p≠r ∧ q≠r ∧ 2500000<q*r ∧ 2500000<p*r ∧ 2500000<p*q ∧
  Ladder (q*r) (p*r) (p*q) ∧ Previous (q*r) (p*r) (p*q) ∧
  6≤ mult 2 ((q*r-1)/2)

theorem first_triple (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hf : A211384Jump17.Failure 2 8 4 (p*q*r)) (hv : mult 2 (p*q*r)=2)
    (he : ¬Earlier (2*(p*q*r))) (hs : ¬Grows (p*q*r) 7) :
    ∃ i j k, p*q*r=i*j*k ∧ Triple i j k := by
  obtain ⟨ho,_,hb,i,hi,j,hj,k,hk,hij,hik,hjk,h⟩ := sharp hf hv he hs
  have hh := rearrange hp hq hr hi hj hk hij hik hjk
  have h₀ (u) (hu : u∈(p*q*r).primeFactors) : u.Prime ∧ 3≤u := by
    obtain ⟨hup,hud,_⟩ := Nat.mem_primeFactors.mp hu
    have h₂ : u≠2 := fun e => ho (e ▸ hud)
    exact ⟨hup,by have := hup.two_le;omega⟩
  obtain ⟨hi',hi₀⟩ := h₀ i hi
  obtain ⟨hj',hj₀⟩ := h₀ j hj
  obtain ⟨hk',hk₀⟩ := h₀ k hk
  have h₁ : p*q*r/i=j*k := by rw [hh,mul_assoc,Nat.mul_div_cancel_left _ hi'.pos]
  have h₂ : p*q*r/j=i*k := by rw [hh,mul_right_comm,Nat.mul_div_cancel _ hj'.pos]
  have h₃ : p*q*r/k=i*j := by rw [hh,Nat.mul_div_cancel _ hk'.pos]
  have h₄ := (hb i hi).1
  have h₅ := (hb j hj).1
  have h₆ := (hb k hk).1
  rw [h₁] at h₄
  rw [h₂] at h₅
  rw [h₃] at h₆
  rw [h₁,h₂,h₃] at h
  rw [hh] at hf ho
  have h₇ := h.previous hi' hj' hk' hi₀ hj₀ hk₀ hf
  exact ⟨i,j,k,hh,hi',hj',hk',hi₀,hj₀,hk₀,hij,hik,hjk,h₄,h₅,h₆,h,h₇,
    h₇.half (by omega) (fun hd => ho (by rw [mul_assoc];exact dvd_mul_of_dvd_right hd _))⟩

end A211384Dual18
#print axioms A211384Dual18.first_triple
