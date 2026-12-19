import A211384Track22JointFivePlace

/-!
# Composing quotient bounds along a sorted list of low centers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A H : Nat}

def FiveRange (A b H j m t : Nat) :=
  ∀ x l, 2500000000≤x → j+1≤(x::l).length → (x::l).Pairwise (fun i k => 2*i≤k) →
    (∀ i∈x::l, i≤A ∧ Q 2 i≤b) →
    ∀ d, 1<d → t*x≤10000000*d → m*d≤2*x → Q m d≤b^(j+1)*H

theorem Prior.five_start (h : Prior n) (hn : 2*A<n)
    (hh : ∀ i, 1<i → i≤A → Q 2 i≤H) :
    FiveRange A b H 0 3 5000004 := by
  intro x l hx _ _ hc d hd ht hd'
  obtain ⟨ha,hc'⟩ := hc x (List.mem_cons_self ..)
  rw [Nat.pow_one]
  exact Nat.le_trans (h.fo_compress hd (by decide : 0<3)
    (by decide : 0<1) (.inl (by decide)) (by simp : d≤1*d) (by simpa using hd')
    (by omega : x≤2*d) (by omega) hc') (Nat.mul_le_mul_left _ (hh d hd (by omega)))

theorem FiveRange.push (hr : FiveRange A b H j m u)
    (h : Prior n) (hn : 2*A<n) (ho : ¬2∣m)
    (hw : m*u≤19997000) (hm : 1≤m) (hm' : m≤500)
    (he : 10000000+m≤m*t) (hl : 14998*t≥10000*u+30000) (hp : 0<p) :
    FiveRange A b H (j+1) p t := by
  intro x l hx hs hh hc d hd ht hd'
  cases l with
  | nil => simp at hs
  | cons y l =>
    have hv := (List.pairwise_cons.mp hh).1 y (List.mem_cons_self ..)
    obtain ⟨k,z,hk,hz,ht',hx',he',hu⟩ := five_route hx hv hw hm hm' he hl
    obtain ⟨ha,hb⟩ := hc x (List.mem_cons_self ..)
    have hy := hc y (by simp)
    have hi := hr y l (by omega) (by simp at hs ⊢;omega) (List.pairwise_cons.mp hh).2
      (fun i hi => hc i (List.mem_cons_of_mem _ hi)) _ (by
        have := Nat.le_mul_of_pos_left z hk;omega) hu he'
    have hg := h.row (by omega : 0<m) hk hz (.inl ho) (by have := hy.1;omega)
    rw [Nat.pow_succ',Nat.mul_assoc]
    have hv' : z≤d := by omega
    exact Nat.le_trans (h.fo_compress hd hp (by decide : 0<1)
      (.inr (by decide)) (by simpa using hv' : z≤1*d) (by simpa using hd') hx'
        (by omega) hb) (Nat.mul_le_mul_left _ (Nat.le_trans hg hi))

end A211384Rounding
#print axioms A211384Rounding.Prior.five_start
#print axioms A211384Rounding.FiveRange.push
