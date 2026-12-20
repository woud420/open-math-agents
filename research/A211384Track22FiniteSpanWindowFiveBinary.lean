import A211384Track22FiniteSpanWindowFiveOddHigh

/-!
# Four binary shifts at primes above thirty
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat} {b : Nat}

theorem Prior.span_five_binary_full (h : Prior n) (hp : IsPrime p)
    (hb : p=2 ∧ b=2 ∨ p≠2 ∧ b=1)
    (hs : SpanFiveSkip (((b+1)*p)^4) (d::l)) (ho : (d::l).Pairwise (· > ·))
    (hd : 1<d) (hn : d<n) (hl : ∀ i∈l, 1< i)
    (hf : ∀ front : List Nat, front.length≤3 → front ⊆ l → front.Pairwise (· > ·) →
      ∀ u, 1<u → u≤d → (∀ i∈front, u≤ i) → m*(fee p front*a u)≤k) :
    m*(fee p l*a 2)≤k := by
  obtain ⟨front,tail,u,rfl,ha,hu,hd',hi,hj⟩ := hs.split ho
  have h₁ := List.pairwise_append.mp (List.pairwise_cons.mp ho).2
  have h₂ : 1<u := by
    rcases List.mem_cons.mp hu with rfl|hu
    · exact hd
    exact hl u (List.mem_append.mpr (.inl hu))
  have h₃ := h.span_charge_list hp hb (fun _ hh=>hl _ (List.mem_append.mpr (.inr hh)))
    h₂ (by omega) hj
  rw [span_fee_append,Nat.mul_assoc (fee ..)]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₃)) (hf front ha
    (fun _ he=>List.mem_append.mpr (.inl he)) h₁.1 u h₂ hd' hi)

theorem Prior.span_five_binary_price (h : Prior n) (hn : x<n) (hd : 1<d)
    (ht : 31*d≤x) (ho : (d::l).Pairwise (· > ·)) (hm : l.length≤3)
    (hu : 1<u) (hu' : u≤d) (hv : ∀ i∈l, u≤ i) :
    Q 2 d*(fee 2 l*a u)≤a (x-1) := by
  have h₁ := List.pairwise_reverse.mpr (show List.Pairwise (fun u v=>v<u) (d::l) from ho)
  have h₂ : ∀ i∈(d::l).reverse, u≤ i := by
    intro i hi
    rcases List.mem_cons.mp (List.mem_reverse.mp hi) with rfl|hi
    · exact hu'
    exact hv i hi
  have h₃ : ∀ i∈(d::l).reverse, 2*(2^(0+(d::l).reverse.length)-1)*i≤x-1 := by
    intro i hi
    have h₄ : i≤d := by
      rcases List.mem_cons.mp (List.mem_reverse.mp hi) with rfl|hi
      · exact Nat.le_refl _
      exact ((List.pairwise_cons.mp ho).1 i hi).le
    rw [List.length_reverse,List.length_cons,Nat.zero_add]
    have h₅ := Nat.pow_le_pow_right (by decide : 0<2) (by omega : l.length+1≤4)
    exact Nat.le_trans (Nat.mul_le_mul_right i (by omega : 2*(2^(l.length+1)-1)≤30)) (by omega)
  have h₆ := h.grid_collect h₁ hu h₂ (by omega : x-1<n) h₃
  have h₇ := h₆.resolve_right (by simp)
  have h₈ : fee 2 (d::l).reverse=fee 2 (d::l) := by
    rw [fee,fee,List.map_reverse,List.prod_reverse]
  rw [h₈,fee_cons,Nat.mul_assoc,show gridStep 0=1 by decide,Nat.one_mul] at h₇
  exact h₇

end A211384Rounding
#print axioms A211384Rounding.Prior.span_five_binary_full
#print axioms A211384Rounding.Prior.span_five_binary_price
