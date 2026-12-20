import A211384Track22FiniteTieFreePrice

/-!
# Joint price bounds fail at three independent prime powers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TiePriced (d b : Nat) (S : Finset Nat) (g : Nat → Nat) :=
  ∃ (p x : Nat) (l : List Nat) (f t : Nat → Nat),
  d=p*x ∧ TieLeast p d ∧ TieThird p l ∧
  (∀ i∈l, Removed p x i ∧ f i∣i ∧ IsPrime (t i) ∧ t i∣multiplier (p*f i) ∧
    ∃ j, 0<j ∧ t i^j∣tieAt p x (f i) ∧ t i^j∣K p x ∧ (t i∈S → g (t i)<t i^j)) ∧
  (∀ i∈l, ∀ j∈l, i≠j →
    TieLargeMod p x b (f i) ∧ ¬f i∣j ∧ ¬f i∣f j ∧ t i≠t j ∧
    ∀ k, (x/j)^k∣x → (x/j)^k∣f i)

theorem TieFresh.priced {S : Finset Nat} {g : Nat → Nat}
    (h : TieFresh d b (tiePrimePrice S g)) (hd : 0<d) : TiePriced d b S g := by
  obtain ⟨p,x,l,f,t,rfl,hp,ht,hh,he⟩ := h
  refine ⟨p,x,l,f,t,rfl,hp,ht,?_,he⟩
  intro i hi
  obtain ⟨hv,hu,hr,hk,_,hm,_⟩ := hh i hi
  have hx := Nat.pos_of_mul_pos_left hd
  have hp' := hp.1.large
  have hi' := Nat.pos_of_dvd_of_pos hv.dvd hx
  have hf := Nat.pos_of_dvd_of_pos hu hi'
  have hf' := Nat.dvd_trans hu hv.dvd
  have hf'' := Nat.lt_of_le_of_lt (Nat.le_of_dvd hi' hu) (hv.lt hx)
  obtain ⟨j,hj,hh,hj'⟩ := tie_price_power hr (tie_at_pos (by omega) hf) hm
  exact ⟨hv,hu,hr,hk,j,hj',hj,Nat.dvd_trans hj (tie_at_K hp' hx hf hf'' hf'),hh⟩

theorem tie_priced_uniform (b c k m : Nat) (hb : 3≤b) :
    ∃ w, ∀ n d u v y (S : Finset Nat) (g : Nat → Nat), Prior n → w≤d →
      d≤2*u → 5*d≤6*v → v<n → a u*a v<c*d^k*modulus d →
      0<y → y^8≤d → (∀ t∈S, IsPrime t) → (∀ t∈S, 0<g t) →
      (∏ t ∈ S, g t)≤d^m*a y → TiePriced d b S g := by
  obtain ⟨w,hw⟩ := tie_early_uniform b c k m hb
  refine ⟨w+1,?_⟩
  intro n d u v y S g h hd hu hv hn hc hy he hs hg hh
  exact (hw n _ u v _ y h (by omega) hu hv hn hc hy he
    (tie_price_pos hs) (Nat.le_trans (tie_price_le hg) hh)).priced (by omega)

end A211384Rounding
#print axioms A211384Rounding.TieFresh.priced
#print axioms A211384Rounding.tie_priced_uniform
