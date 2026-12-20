import A211384Track22FiniteTieBoostUniform

/-!
# Turning repeated odd factors into a projected chain
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_list_odd {l : List Nat} (h : ∀ i∈l, 3≤ i ∧ ¬2∣i)
    (hk : 4*k+1≤l.length) (hd : l.prod∣z) (hz : 0<z) :
    ∃ b u r, TieFlight b k u ∧ 0<b ∧ 3≤r ∧ ¬2∣r ∧ z=r*u := by
  induction k generalizing z l with
  | zero =>
    cases l with
    | nil => simp at hk
    | cons x xs =>
      obtain ⟨v,hv⟩ := hd
      rw [List.prod_cons,Nat.mul_assoc] at hv
      obtain ⟨hx,ho⟩ := h x (by simp)
      exact ⟨_,_,x,.start,Nat.pos_of_mul_pos_left (by rw [←hv];exact hz :
        0<x*(xs.prod*v)),hx,ho,hv⟩
  | succ k ih =>
    match l with
    | j::i::m::n::l =>
      obtain ⟨v,hv⟩ := hd
      simp only [List.prod_cons,Nat.mul_assoc] at hv
      have hh : 0<l.prod*v := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
        (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
        (by rw [←hv];exact hz : 0<j*(i*(m*(n*(l.prod*v))))))))
      simp only [List.length_cons] at hk
      obtain ⟨b,u,r,hw,hb,hr,ho,he⟩ := ih (l:=l) (fun x hx => h x (by simp [hx]))
        (by omega) (Nat.dvd_mul_right l.prod v) hh
      obtain ⟨hj,oj⟩ := h j (by simp)
      obtain ⟨hi,oi⟩ := h i (by simp)
      obtain ⟨hm,om⟩ := h m (by simp)
      obtain ⟨hn,on'⟩ := h n (by simp)
      have ht : 20≤ i*(m*n) := Nat.le_trans (by decide : 20≤3*(3*3))
        (Nat.mul_le_mul hi (Nat.mul_le_mul hm hn))
      have ha : ¬2∣i*(m*n) := fun h' => (Nat.prime_two.dvd_mul.mp h').elim oi
        (fun h'' => (Nat.prime_two.dvd_mul.mp h'').elim om on')
      exact ⟨_,_,_,.step hw ht ha hj oj,hb,hr,ho,by rw [hv,he];ac_rfl⟩
    | [] | [_] | [_,_] | [_,_,_] => simp at hk <;> omega

end A211384Rounding
#print axioms A211384Rounding.tie_list_odd
