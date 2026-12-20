import A211384Track22FiniteSpanGridSelect

/-!
# A geometric upper limit on the prime cutoff
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat} {z b : Nat}

theorem Prior.span_grid_precharge (h : Prior n) (hp : SpanTariff p b)
    (hl : ∀ i∈l,y≤ i) (hy : 1<y) (hh : y≤k) (hn : k<n)
    (hu : p*(b*spanCharge p l)≤k) :
    fee p l*a y≤a k := by
  have fp : IsPrime p := by rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact twoPrime;exact threePrime
  have he : p=2 ∧ b=2 ∨ p≠2 ∧ b=1 := by unfold SpanTariff at hp;omega
  have hp' := fp.large
  have hr : 0<b := by omega
  induction l generalizing k with
  | nil =>
    rw [fee_nil,Nat.one_mul]
    exact term_mono hh
  | cons d l ih =>
    have hd := hl d (.head _)
    obtain ⟨u,hv,ho,h₁,h₂⟩ := span_raise_prime (by omega : 1<d) he (p*(b*spanCharge p l))
    have h₃ := Nat.le_trans hd (Nat.le_mul_of_pos_left d hv)
    rw [spanCharge,Nat.mul_add,Nat.mul_left_comm b p,Nat.add_comm] at hu
    have h₄ := Nat.le_trans (Nat.mul_le_mul_left p h₂) hu
    have h₅ := Nat.le_mul_of_pos_left (u*d) (by omega : 0<p)
    have h₆ := ih (fun _ hi=>hl _ (.tail _ hi)) h₃ (by omega) h₁
    have h₇ := h.scale fp (by omega : 1<d) hv ho (by omega)
    rw [fee_cons,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul h₇ h₆) (by rw [quot];exact term_mono h₄)

theorem Prior.span_grid_choice (h : Prior n) (hz : 0<z) (hx : 0<x)
    (ht : 1<t) (hl : z≤t^k) (hp : SpanTariff p b)
    (hh : l.Pairwise (· > ·)) (hf : ∀ i∈l, ∃ p, Factor z p ∧ x=p*i)
    (hy : 1<y) (hu : y≤x) (he : ∀ i∈l,y≤ i) (hn : x<n) :
    ∃ l' : List Nat, l'⊆l ∧ l'.Pairwise (· > ·) ∧ SpanSet z x (6^k*t) l' ∧
      ∃ m,y≤m ∧ m≤max y (x/t) ∧ (∀ i∈l', m≤ i) ∧ fee p l*a y≤fee p l'*a m := by
  obtain ⟨B,front,tail,hb,hb',rfl,hm,h₂⟩ := span_grid_small_first hx hp hz hl ht hh hf
  obtain ⟨ho,_,_⟩ := List.pairwise_append.mp hh
  have ha : ∀ i∈tail, y≤ i := fun _ hi=>he _ (List.mem_append.mpr (.inr hi))
  let m := max y (x/B)
  have h₃ : ∀ i∈front, m≤ i := by
    intro i hi
    obtain ⟨r,fr,hr,hi'⟩ := hm i hi
    have h₀ := fr.prime.large
    have h₄ : x/B≤x/r := Nat.div_le_div_left hr (by omega)
    have h₅ : x/r=i := by rw [hi',Nat.mul_div_cancel_left _ (by omega)]
    have := he _ (List.mem_append.mpr (.inl hi))
    unfold m
    omega
  have h₆ := Nat.div_le_self x B
  have h₇ : x/B≤x/t := Nat.div_le_div_left hb (by omega)
  have hn' : m≤x := by unfold m;omega
  refine ⟨front,fun _ hi=>List.mem_append.mpr (.inl hi),ho,?_,
    m,le_max_left _ _,by unfold m;omega,h₃,?_⟩
  · intro i hi
    obtain ⟨r,fr,hr,hi'⟩ := hm i hi
    exact ⟨r,fr,by omega,hi'⟩
  rw [span_fee_append,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (h.span_grid_precharge hp ha hy (le_max_left _ _)
    (by omega) (Nat.le_trans h₂ (le_max_right _ _)))

end A211384Rounding
#print axioms A211384Rounding.Prior.span_grid_precharge
#print axioms A211384Rounding.Prior.span_grid_choice
