import A211384Track22FiveAll

/-!
# Two low quotients with nearby odd divisors cannot be adjacent at large indices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem AboveTwo.clash (hg : AboveTwo) (b p q : Nat) (hp : 0<p) (hq : p<q)
    (hc : q<2*p) (ho : ¬2∣p) (ho' : ¬2∣q) :
    ∃ w, ∀ n x u v, Prior n → w≤x → 2*x<n →
      x-1≤u → u≤x → x-1≤v → v≤x → p∣u → q∣v → Q 2 u≤b → Q 2 v≤b → False := by
  obtain ⟨t,ht⟩ := hg.triples.isolated b
  let k := t+4*p+7
  refine ⟨q*k+1,?_⟩
  intro n x u v h hx hn hu hu' hv hv' hd he h₁ h₂
  have hh := Nat.mul_div_cancel' hd
  have hi := Nat.mul_div_cancel' he
  have hw : k≤v/q := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<q)).mpr
    rw [Nat.mul_comm]
    omega
  unfold k at hw
  have hs : v/q+4≤u/p := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [Nat.mul_comm,Nat.mul_add,Nat.mul_comm p 4]
    have := Nat.mul_le_mul_right (v/q) (show p+1≤q by omega)
    rw [Nat.add_mul,Nat.one_mul] at this
    omega
  have hl : u/p≤2*(v/q) := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [←Nat.mul_assoc,Nat.mul_comm p 2]
    have := Nat.mul_le_mul_right (v/q) (show q+1≤2*p by omega)
    rw [Nat.add_mul,Nat.one_mul] at this
    omega
  have hj := Nat.div_le_self u p
  exact ht n _ _ h (by omega) hs hl (by omega)
    (h.low_div he ho' (by omega) (by omega) h₂)
    (h.low_div hd ho (by omega) (by omega) h₁)

theorem AboveTwo.odd_clash (hg : AboveTwo) (b p q : Nat) (hp : 0<p) (hq : p<q)
    (hc : q<2*p) (ho : ¬2∣p) (ho' : ¬2∣q) :
    ∃ w, ∀ n x, Prior n → w≤x → 2*x<n → ¬2∣x → (3∣x ∨ 5∣x) → Q 2 x≤b →
      (p∣x ∨ p∣x-1) → (q∣x ∨ q∣x-1) → False := by
  obtain ⟨t,ht⟩ := hg.odd_small_back b
  obtain ⟨s,hs⟩ := hg.clash b p q hp hq hc ho ho'
  refine ⟨s+t,?_⟩
  intro n x h hx hn he hd hh hp' hq'
  have hl := Nat.le_trans (ht n x h (by omega) hn he hd hh) hh
  rcases hp' with hu|hu <;> rcases hq' with hv|hv <;>
    exact hs n x _ _ h (by omega) hn (by omega) (by omega) (by omega) (by omega) hu hv
      (by assumption) (by assumption)

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.clash
#print axioms A211384Rounding.AboveTwo.odd_clash
