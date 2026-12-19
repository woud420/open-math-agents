import A211384Track22OddFinite

/-!
# What a bounded doubling quotient forces before a first decrease
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem TripleGrowth.bounded_step (hg : TripleGrowth) (b t : Nat) :
    ∃ w, ∀ n x, Prior n → w≤x → 2*x<n → Q 2 x≤b →
      ∃ r u, IsPrime r ∧ r≠2 ∧ t≤u ∧ 1<u ∧ x-4<r*u ∧ r*u≤x ∧ Q 2 u≤Q 2 (r*u) ∧
        Q 2 (r*u)≤b ∧ a (r*u)<(b+1)*(a (r*u)-a (r*u-1)) := by
  obtain ⟨v,hv⟩ := hg ((b*b)*(b*b))
  obtain ⟨d,hd⟩ := hg.index (price (t+2) b)
  refine ⟨44+5*v+2*d,?_⟩
  intro n x h hx hl hc
  obtain ⟨r,u,hr,ho,ht,hm,hi,hw,ha⟩ := h.near_factor (by omega) hl hc
    (hv _ (by omega)) (fun y hy _ => Nat.le_of_lt (hd (y/2) (by omega)))
  exact ⟨r,u,hr,ho,by omega,by omega,hm,hi,h 2 r u ⟨twoPrime,hr,.inr ho⟩
    (by omega) (by rw [Nat.mul_assoc];omega),hw,ha⟩

def NoFlatSince (n t : Nat) :=
  ∀ r u, IsPrime r → r≠2 → 1<u → t≤u → 2*(r*u)<n → Q 2 u≠Q 2 (r*u)

theorem TripleGrowth.flat_bound (hg : TripleGrowth) (b t : Nat) :
    ∃ w, ∀ n x, Prior n → NoFlatSince n t → w≤x → 2*x<n → b≤Q 2 x := by
  induction b with
  | zero => exact ⟨0,fun _ _ _ _ _ _ => Nat.zero_le _⟩
  | succ b ih =>
    obtain ⟨w,hw⟩ := ih
    obtain ⟨v,hv⟩ := hg.bounded_step b (w+t)
    refine ⟨v,?_⟩
    intro n x h hf hx hl
    apply Nat.le_of_not_lt
    intro he
    obtain ⟨r,u,hr,ho,ht,hu,_,hi,hs,hd,_⟩ := hv n x h hx hl (by omega)
    have hh := lt_index hr.large (by omega : 0<u)
    have := hw n u h hf (by omega) (by omega)
    exact hf r u hr ho hu (by omega) (by omega) (by omega)

end A211384Rounding
#print axioms A211384Rounding.TripleGrowth.bounded_step
#print axioms A211384Rounding.TripleGrowth.flat_bound
