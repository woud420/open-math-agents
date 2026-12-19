import A211384Track22FiniteAbsolute

/-!
# The earlier jump and the remaining finite set of least primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem finite_rise (b t c : Nat) (hc : 2≤c) :
    ∃ w, ∀ n x, Prior n → w≤x → 2*x<n → Q 2 x≤b →
      ∃ y, t≤y ∧ y≤x ∧ ¬2∣y ∧ y%3=1 ∧ PrimeWindow y ∧ Q 2 y≤c^7*b ∧
        a y=modulus y ∧ c*a (y-1)<a y := by
  obtain ⟨u,hu⟩ := finite_absolute (c^7*b) 1
  rcases above_or_bounded with hg|⟨v,hv⟩
  · obtain ⟨w,hw⟩ := hg.rise_large b (u+t+3) c hc
    refine ⟨w,?_⟩
    intro n x h hx hn he
    obtain ⟨y,hy,hl,ho,hr,hb,hm,hj⟩ := hw _ _ h hx hn he
    exact ⟨y,by omega,hl,ho,hr,hu n y ⟨h,⟨by omega,by omega,hb⟩,ho⟩ (by omega)
      hr (by omega),hb,hm,hj⟩
  exact ⟨v,fun n x h hx hn _=>by have := hv n h;omega⟩

theorem finite_rise_binary (b t c : Nat) (hc : 2≤c) :
    ∃ w, ∀ q z, Peak 2 q z → Q 2 z≤b → w≤q*z →
      ∃ y, t≤y ∧ y<q*z ∧ ¬2∣y ∧ y%3=1 ∧ PrimeWindow y ∧ Q 2 y≤c^7*b ∧
        a y=modulus y ∧ c*a (y-1)<a y := by
  obtain ⟨u,hu⟩ := finite_rise b t c hc
  rcases above_or_bounded with hg|⟨v,hv⟩
  · obtain ⟨w,hw⟩ := hg.triples.offset_binary_early b u
    refine ⟨w,?_⟩
    intro q z h hb hn
    obtain ⟨x,hx,hl,he⟩ := hw q z h hb hn
    obtain ⟨y,hy,hi,hr⟩ := hu _ _ h.before hx (by rw [Nat.mul_assoc];omega) he
    exact ⟨y,hy,by omega,hr⟩
  refine ⟨v+1,?_⟩
  intro q z h _ hn
  have := hv _ h.before
  rw [Nat.mul_assoc] at this
  omega

end A211384Rounding
#print axioms A211384Rounding.finite_rise
#print axioms A211384Rounding.finite_rise_binary
