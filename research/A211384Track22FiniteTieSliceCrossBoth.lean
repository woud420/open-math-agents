import A211384Track22FiniteTieSliceCrossOdd

/-!
# Paying the first two deletions at a polynomially weighted modulus
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_pair_both (h : Prior n) (hp : TieLeast p (p*x))
    (hx : 0<x) (hi : Removed p x i) (hj : Removed p x j) (hl : j< i)
    (hu : p*x≤2*u) (hw : 5*(p*x)≤6*w) (hn : w<n) :
    a x*(Q p i*(Q p j*a j))≤a u*a w := by
  have hp' := hp.1.large
  have hv := Nat.mul_le_mul_right x hp'
  by_cases hh : p=2 ∨ p*(p*i)≤w
  · exact Nat.mul_le_mul (term_mono (by omega)) (h.tie_pair_top hp.1 hx hi hj hl hw hn hh)
  obtain ⟨r,hr,hr',he⟩ := hi
  have hr₁ := hp.2 r ⟨hr,Nat.dvd_mul_left_of_dvd ⟨i,he⟩ _⟩
  have hi' := Nat.pos_of_mul_pos_left (by omega : 0<r*i)
  have hj' := Nat.pos_of_dvd_of_pos hj.dvd hx
  have ht : 5*r<6*p := by
    apply Nat.lt_of_mul_lt_mul_right (a:=i)
    apply Nat.lt_of_mul_lt_mul_left (a:=p)
    rw [Nat.mul_assoc 5,Nat.mul_assoc 6,Nat.mul_left_comm p 5,Nat.mul_left_comm p 6,←he]
    omega
  have ht' : 11≤p := by
    by_cases he : p≤3
    · omega
    have := lane_small_prime hp.1 (by omega)
    have := lane_small_prime hr (by omega)
    omega
  rw [he] at hu hw ⊢
  exact h.tie_odd_pair ht' (by omega) ht (by omega) hl hu hw hn

variable {l : List Nat}

theorem TieGap.both (h : TieGap n d c) (hh : Prior n) (hp : IsPrime p)
    (hw : w<n) (hd : d≤w^6) (hl : ∀ i∈l, p≤ i ∧ d≤p*i*w)
    (ho : l.Pairwise (fun i j=>j< i ∧ d≤p*j*i))
    (hs : TieSparse p l) (ha : ∀ i∈l, p*i≤w)
    (ht : ∀ i∈l, ∀ j∈l, j< i → i<p*j → a x*(Q p i*(Q p j*a j))≤a u*a w)
    (hx : x≤u) :
    a x*(fee p l*c)≤a u*a w := by
  have hp' := hp.large
  cases l with
  | nil => rw [fee_nil,Nat.one_mul];exact Nat.mul_le_mul (term_mono hx) (h.1 w hw hd)
  | cons i l =>
    cases l with
    | nil =>
      rw [fee_cons,fee_nil,Nat.mul_one]
      apply Nat.mul_le_mul (term_mono hx)
      exact h.single hp' (hl i (.head _)).1 hw (ha i (.head _)) (hl i (.head _)).2
    | cons j l =>
      have ho' : (i::j::l).Pairwise (· > ·) := ho.imp fun hv=>hv.1
      have hr := ha i (.head _)
      obtain ⟨ho,hj⟩ := List.pairwise_cons.mp ho
      obtain ⟨hi,hl⟩ := List.forall_mem_cons.mp hl
      have hij := ho j (.head _)
      have hv := lt_index hp' (by have := hi.1;omega : 0< i)
      have hu : d≤ i^6 := Nat.le_trans hij.2 (Nat.le_trans
        (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_left p hij.1.le)
          (Nat.mul_le_mul_right _ hi.1)))
        (by rw [show i*i*i=i^3 by ring];exact Nat.pow_le_pow_right (by omega) (by decide)))
      by_cases he : p*j≤ i
      · have hh' : ∀ v∈j::l, p*v≤ i := by
          intro v h₁
          rcases List.mem_cons.mp h₁ with rfl|h₂
          · exact he
          exact Nat.le_trans (Nat.mul_le_mul_left p ((List.pairwise_cons.mp hj).1 _ h₂).1.le) he
        have h₀ := h.overlap hh hp (by omega : i<n) hu (fun v hv=>⟨(hl v hv).1,(ho v hv).2⟩)
          hj hs.tail (hs.allow ho' hh')
        rw [fee_cons,Nat.mul_assoc]
        apply Nat.mul_le_mul (term_mono hx)
        exact Nat.le_trans (Nat.mul_le_mul_left _ h₀) (by rw [quot];exact term_mono hr)
      have hh' := ht i (.head _) j (.tail _ (.head _)) hij.1 (by omega)
      obtain ⟨hj,ho⟩ := List.pairwise_cons.mp hj
      have hv' := (hl j (.head _)).1
      have hu' : d≤ j^6 := by
        apply Nat.le_trans hij.2
        apply Nat.le_trans (Nat.mul_le_mul
          (Nat.mul_le_mul_right _ hv') (Nat.le_trans (by omega : i≤p*j)
            (Nat.mul_le_mul_right _ hv')))
        rw [show j*j*(j*j)=j^4 by ring]
        exact Nat.pow_le_pow_right (by omega) (by decide)
      have hz := h.overlap hh hp (by omega : j<n) hu'
        (fun v hv=>⟨(hl v (.tail _ hv)).1,(hj v hv).2⟩)
        ho hs.tail.tail (hs.tail.allow (List.pairwise_cons.mp ho').2
          (fun _ hv=>tie_sparse_triple hs ho' hp (by omega) hv))
      rw [fee_cons,fee_cons,Nat.mul_assoc (Q p i),Nat.mul_assoc (Q p j)]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hz))) hh'

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_pair_both
#print axioms A211384Rounding.TieGap.both
