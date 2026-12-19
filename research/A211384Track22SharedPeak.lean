import A211384Track22FlatSet

/-!
# Two simultaneous earlier equalities below a first decrease of bounded base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem AboveTwo.shared_peak (hg : AboveTwo) (k t : Nat) :
    ∃ w, ∀ p q z, Peak p q z → p≤q → z≤k → w≤p*q*z →
      p=2 ∧ Shared (p*q*z) t (a (2*k)) := by
  obtain ⟨u,hu⟩ := hg.shared (a (2*k)) t
  obtain ⟨w,hw⟩ := hg.triples.flat_peak k u
  refine ⟨w,?_⟩
  intro p q z h hl hz hn
  obtain ⟨hp,r,x,hr,_,hx,ht,hi,_,hc,_⟩ := hw p q z h hl hz hn
  have := lt_index hr.large (by omega : 0<x)
  exact ⟨hp,hu _ x h.before ht (by omega) hc⟩

theorem AboveTwo.reduce_drop (hg : AboveTwo) (k t : Nat) :
    ∃ w, ∀ n, ¬Prior n →
      ∃ p q z, Peak p q z ∧ p≤q ∧ p*q*z<n ∧
        (p*q*z<w ∨ k<z ∨ (p=2 ∧ Shared (p*q*z) t (a (2*k)))) := by
  obtain ⟨w,hw⟩ := hg.shared_peak k t
  refine ⟨w,?_⟩
  intro n h
  obtain ⟨p,q,z,hp,hi⟩ := peak_exists h
  have hh : ∃ p q z, Peak p q z ∧ p≤q ∧ p*q*z<n := by
    rcases Nat.le_total p q with hl|hl
    · exact ⟨p,q,z,hp,hl,hi⟩
    exact ⟨q,p,z,hp.symm,hl,by rw [Nat.mul_comm q];exact hi⟩
  obtain ⟨u,v,x,hu,hv,hx⟩ := hh
  refine ⟨u,v,x,hu,hv,hx,?_⟩
  by_cases he : u*v*x<w
  · exact .inl he
  by_cases he' : k<x
  · exact .inr (.inl he')
  exact .inr (.inr (hw u v x hu hv (by omega) (by omega)))

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.shared_peak
#print axioms A211384Rounding.AboveTwo.reduce_drop
