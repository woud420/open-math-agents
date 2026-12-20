import A211384Track22FiniteSpanWindowFiveFront

/-!
# Reduction of a full product to at most four leading terms
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat} {b : Nat}

theorem Prior.span_five_window_full (h : Prior n) (hp : 0<p)
    (hb : p=4 ∧ b=2 ∨ ¬2∣p ∧ b=1)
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
  have h₃ := h.span_five_charge_list hp hb (fun _ hh=>hl _ (List.mem_append.mpr (.inr hh)))
    h₂ (by omega) hj
  rw [span_fee_append,Nat.mul_assoc (fee ..)]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₃)) (hf front ha
    (fun _ he=>List.mem_append.mpr (.inl he)) h₁.1 u h₂ hd' hi)
theorem SpanFourSet.five_skip (hl : SpanFourSet x y l) (hy : 0<y)
    (ht : ¬SpanFiveWindow b x) : SpanFiveSkip b l := by
  intro d hd i hi j hj k hk m hm h₁ h₂ h₃ h₄
  obtain ⟨p,fp,hp,ep⟩ := hl d hd
  obtain ⟨r,fr,_,er⟩ := hl i hi
  obtain ⟨s,fs,_,es⟩ := hl j hj
  obtain ⟨t,ft,_,et⟩ := hl k hk
  obtain ⟨u,fu,_,eu⟩ := hl m hm
  exact Nat.le_of_not_gt fun hh=>ht ⟨p,r,s,t,u,fp,fr,fs,ft,fu,hp,span_remove_lt hy ep er h₁,
    span_remove_lt hy er es h₂,span_remove_lt hy es et h₃,span_remove_lt hy et eu h₄,
    span_remove_gap hy ep eu (by omega)⟩

theorem SpanFiveWindow.weaken {c : Nat} (h : SpanFiveWindow b x) (hc : b≤c) :
    SpanFiveWindow c x := by
  obtain ⟨p,r,s,t,u,fp,fr,fs,ft,fu,hp,hr,hs,ht,hu,h₁⟩ := h
  exact ⟨p,r,s,t,u,fp,fr,fs,ft,fu,hp,hr,hs,ht,hu,Nat.lt_of_lt_of_le h₁
    (Nat.mul_le_mul_right _ hc)⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.span_five_window_full
#print axioms A211384Rounding.SpanFourSet.five_skip
#print axioms A211384Rounding.SpanFiveWindow.weaken
