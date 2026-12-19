import A211384Track22Many

/-!
# A uniform bound from square inequalities on prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem Removed.product (h : Removed p x d) (h' : Removed p x y) (hx : 0<x) (hl : d<y) :
    x≤d*y := by
  obtain ⟨r,s,t,_,_,_,_,ht,_,he,hx⟩ := h.common h' hx hl
  rw [hx,he]
  exact Nat.mul_le_mul_left d (Nat.le_mul_of_pos_right s ht)

theorem AboveTwo.deletion_size (hg : AboveTwo) (hpr : IsPrime p) (hq : 3≤p)
    (b D : Nat) (hp : 0<D) :
    ∃ w, ∀ x, DeletionBounds p x D → a (p*x)≤b*modulus (p*x) → x<w := by
  obtain ⟨u,hu⟩ := hg.count_deletions hq b D hp
  obtain ⟨v,hv⟩ := hg.quotients hq (b*D^u)
  let B := b*a (p*v)
  obtain ⟨w,hw⟩ := hg.quotients hq (B*D^u)
  obtain ⟨t,ht⟩ := hg.quotients hq (b+B)
  refine ⟨v*w+t+1,?_⟩
  intro x h hm
  obtain ⟨l,ho,hl⟩ := removals (p:=p) h.pos
  have he := deletion_bound hpr h.pos hl hm
  have ha : ∀ y∈l, Removed p x y := fun y hy => (hl y).mp hy
  have hh := h.links
  cases l with
  | nil =>
    rw [fee_nil,Nat.mul_one] at he
    have : x<t := Nat.lt_of_not_ge fun j => Nat.not_le_of_lt (ht x j) (by omega)
    omega
  | cons d l =>
    have hn := hu x d l h ho ha he
    have hd := ha d (.head _)
    have hj := Nat.le_trans (head_cost (by omega) hh h.pos ho ha he)
      (Nat.mul_le_mul_left b (Nat.pow_le_pow_right hp hn))
    have h₁ : d<v := Nat.lt_of_not_ge fun j => Nat.not_le_of_lt (hv d j) hj
    have h₂ := bounded_transfer (p:=p) (Nat.pos_of_dvd_of_pos hd.dvd h.pos)
      (Nat.le_of_lt h₁)
    rw [fee_cons,←Nat.mul_assoc] at he
    have hh' : Q p x≤B*fee p l :=
      Nat.le_trans he (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₂))
    cases l with
    | nil =>
      rw [fee_nil,Nat.mul_one] at hh'
      have : x<t := Nat.lt_of_not_ge fun j => Nat.not_le_of_lt (ht x j) (by omega)
      omega
    | cons y l =>
      obtain ⟨hl',ho'⟩ := List.pairwise_cons.mp ho
      have ha' := (List.forall_mem_cons.mp ha).2
      have hy := head_cost (by omega) hh h.pos ho' ha' hh'
      rw [List.length_cons] at hn
      have he' := Nat.le_trans hy (Nat.mul_le_mul_left B
        (Nat.pow_le_pow_right hp (by omega : l.length+1≤u)))
      have h₃ : y<w := Nat.lt_of_not_ge fun j => Nat.not_le_of_lt (hw y j) he'
      have := Nat.le_trans (hd.product (ha' y (.head _)) h.pos (hl' y (.head _)))
        (Nat.mul_le_mul (Nat.le_of_lt h₁) (Nat.le_of_lt h₃))
      omega


theorem all_links {D : Nat} (hx : 0<x)
    (hc : ∀ d, d∣x → Links p d D) : DeletionBounds p x D := by
  refine ⟨hx,hc x (Nat.dvd_refl _),?_⟩
  intro r e hr hn he
  exact hc _ he e _ ⟨r,hr,hn,rfl⟩ (.inr rfl)
    (lt_index hr.large (Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos he hx)))

theorem AboveTwo.three_all (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n x, LowThree n b x → a (3*x)≤b*modulus (3*x) → x<w := by
  obtain ⟨D,hp,_,hc⟩ := hg.links b
  obtain ⟨w,hw⟩ := hg.deletion_size threePrime (by decide) b D hp
  exact ⟨w,fun n x h => hw x (all_links h.pos fun d hd => hc n d (h.part hd))⟩

end A211384Rounding
#print axioms A211384Rounding.Removed.product
#print axioms A211384Rounding.AboveTwo.deletion_size
#print axioms A211384Rounding.all_links
#print axioms A211384Rounding.AboveTwo.three_all
