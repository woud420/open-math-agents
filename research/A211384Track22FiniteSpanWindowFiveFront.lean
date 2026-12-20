import A211384Track22FiniteSpanWindowFiveCharge

/-!
# The first four deletions and a uniformly bounded tail
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat} {b : Nat}

theorem SpanFiveSkip.split (h : SpanFiveSkip (((b+1)*p)^4) (d::l))
    (ho : (d::l).Pairwise (· > ·)) :
    ∃ front tail : List Nat, ∃ u, l=front++tail ∧ front.length≤3 ∧ u∈d::front ∧
      u≤d ∧ (∀ i∈front, u≤ i) ∧ p*(b*spanCharge p tail)≤u := by
  by_cases he : p*(b*spanCharge p l)≤d
  · exact ⟨[],l,d,rfl,by simp,.head _,by simp,by simp,he⟩
  cases l with
  | nil => simp [spanCharge] at he
  | cons i l =>
    have hi := List.pairwise_cons.mp ho
    have h₁ := hi.1 i (.head _)
    by_cases hf : p*(b*spanCharge p l)≤ i
    · exact ⟨[i],l,i,rfl,by simp,.tail _ (.head _),h₁.le,by simp,hf⟩
    cases l with
    | nil => simp [spanCharge] at hf
    | cons j l =>
      have hj := List.pairwise_cons.mp hi.2
      have h₂ := hj.1 j (.head _)
      by_cases hg : p*(b*spanCharge p l)≤j
      · exact ⟨[i,j],l,j,rfl,by simp,.tail _ (.tail _ (.head _)),by omega,by simp;omega,hg⟩
      cases l with
      | nil => simp [spanCharge] at hg
      | cons k l =>
        have h₃ := (List.pairwise_cons.mp hj.2).1 k (.head _)
        exact ⟨[i,j,k],l,k,rfl,by simp,.tail _ (.tail _ (.tail _ (.head _))),by omega,
          by simp;omega,(((h.front ho).resolve_left he).resolve_left hf).resolve_left hg⟩

theorem Prior.span_five_charge_list (h : Prior n) (hp : 0<p)
    (he : p=4 ∧ b=2 ∨ ¬2∣p ∧ b=1)
    (hl : ∀ i∈l, 1< i) (hk : 1<k) (hn : k<n)
    (hh : p*(b*spanCharge p l)≤k) :
    fee p l*a 2≤a k := by
  induction l generalizing k with
  | nil =>
    rw [fee_nil,Nat.one_mul]
    exact term_mono hk
  | cons d l ih =>
    have hd := hl d (.head _)
    have hs : ∃ u, 0<u ∧ (¬2∣p ∨ ¬2∣u) ∧
        p*(b*spanCharge p l)≤u*d ∧ u*d≤p*(b*spanCharge p l)+b*d := by
      rcases he with ⟨rfl,rfl⟩|⟨he,rfl⟩
      · obtain ⟨u,hu,ho,h₁,h₂,_⟩ := span_raise_two hd (4*(2*spanCharge 4 l))
        exact ⟨u,hu,by omega,h₁,h₂⟩
      obtain ⟨u,hu,_,h₁,h₂,_⟩ := span_raise hd (by omega : p≠2) (p*(1*spanCharge p l))
      exact ⟨u,hu,.inl he,h₁,h₂⟩
    obtain ⟨u,hu,ho,h₁,h₂⟩ := hs
    have h₃ := Nat.lt_of_lt_of_le hd (Nat.le_mul_of_pos_left d hu)
    rw [spanCharge,Nat.mul_add,Nat.mul_left_comm b p,Nat.add_comm] at hh
    have h₄ := Nat.le_trans (Nat.mul_le_mul_left p h₂) hh
    have h₅ := Nat.le_mul_of_pos_left (u*d) hp
    have h₆ := ih (fun _ hi=>hl _ (.tail _ hi)) h₃ (by omega) h₁
    have h₇ := h.row hp hu hd ho (by omega)
    rw [fee_cons,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul h₇ h₆) (by rw [quot];exact term_mono h₄)

end A211384Rounding
#print axioms A211384Rounding.SpanFiveSkip.split
#print axioms A211384Rounding.Prior.span_five_charge_list
