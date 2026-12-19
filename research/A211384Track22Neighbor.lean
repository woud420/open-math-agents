import A211384Track22Split

/-!
# The odd prime cube obstruction from predecessor spacing
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem TripleGrowth.isolated (hg : TripleGrowth) (b : Nat) :
    ∃ t, ∀ n x y, Prior n → t≤x → x+4≤y → y≤2*x → 2*y<n →
      Q 2 x≤b → Q 2 y≤b → False := by
  obtain ⟨w,hw⟩ := hg ((b*b)*(b*b))
  refine ⟨40+5*w,?_⟩
  intro n x y h hx hl hu hn ha hb
  obtain ⟨v,hv,_,he⟩ := h.spacing (by omega) hl hu hn ha hb
  exact Nat.not_le_of_lt (hw v (by omega)) he

theorem square_lower (hp : 20≤p) : 20*p≤p^2 := by
  rw [Nat.pow_two]
  exact Nat.mul_le_mul_right _ hp

theorem Prior.square_neighbor (h : Prior n) (hp : IsPrime p) (hh : 20≤p)
    (hn : 2*p^2<n) (hc : Q 2 (p^2-1)≤b) (hr : p%12≠7) :
    ∃ x, (3*x=2*(p+1) ∨ x=2*(p-1)) ∧ Q 2 x≤b := by
  have ho := odd_prime_not_even hp (by omega)
  have ht : ¬3∣p := by
    intro hd
    rcases hp.factors 3 hd with hf|hf <;> omega
  by_cases he : 4∣p-1
  · have hu : ¬2∣((p+1)/2) := by omega
    have hv : p^2-1=2*((p+1)/2)*(p-1) := by
      rw [square_split hp.large,show 2*((p+1)/2)=p+1 by omega,Nat.mul_comm]
    exact ⟨2*(p-1),.inr rfl,h.split_two hu (by omega) (by omega) hv (by omega) hc⟩
  have hu : ¬2∣((p-1)/2) := by omega
  have hv : p^2-1=2*((p-1)/2)*(p+1) := by
    rw [square_split hp.large,show 2*((p-1)/2)=p-1 by omega]
  obtain ⟨y,hy,hz⟩ := h.split_six hu (by omega) (by omega) (by omega) hv (by omega) hc
  exact ⟨y,.inl hy,hz⟩

theorem Prior.cube_neighbor (h : Prior n) (hp : IsPrime p) (hh : 20≤p)
    (hn : 2*(p*p^2)<n) (hc : Q 2 (p*p^2-1)≤b) (hr : p%12=7) :
    ∃ x, 3*x=2*(p^2+p+1) ∧ Q 2 x≤b := by
  have hu : ¬2∣((p-1)/2) := by omega
  have hv : p*p^2-1=2*((p-1)/2)*(p^2+p+1) := by
    rw [cube_split hp.large,show 2*((p-1)/2)=p-1 by omega]
  exact h.split_six hu (by omega) (by omega) (cube_three (by omega)) hv (by omega) hc

end A211384Rounding
#print axioms A211384Rounding.TripleGrowth.isolated
#print axioms A211384Rounding.Prior.square_neighbor
#print axioms A211384Rounding.Prior.cube_neighbor
