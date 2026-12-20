import A211384Track22FiniteSpanSparsePrime

/-!
# The exceptional pair or a cluster of three odd primes at any binary peak
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem span_removals (hx : 0<x) :
    ∃ l : List Nat, l.Pairwise (· > ·) ∧ ∀ d, d∈l ↔ Removed p x d := by
  obtain ⟨l,hl,ht⟩ := removals (p:=p) hx
  exact ⟨l.reverse,List.pairwise_reverse.mpr hl,fun _=>List.mem_reverse.trans (ht _)⟩

theorem Prior.span_sparse_binary (h : Prior n) (hx : 26≤x) (hn : x≤n)
    (hc : ¬IsPrime x) (hm : a (2*x)=modulus (2*x))
    (he : ¬(3∣x ∧ 5∣x)) (ht : ¬SpanDense x) :
    Q 2 x * a 2≤a (x-1) := by
  obtain ⟨l,ho,hl⟩ := span_removals (p:=2) (by omega : 0<x)
  have hj := deletion_bound twoPrime (by omega : 0<x) hl
    (by rw [Nat.one_mul];exact Nat.le_of_eq hm : a (2*x)≤1*modulus (2*x))
  rw [Nat.one_mul] at hj
  apply Nat.le_trans (Nat.mul_le_mul_right _ hj)
  apply h.span_sparse_list (span_sparse_dvd (by omega) ht (fun _ hd=>(hl _).mp hd))
    ho (by omega) (by omega)
  constructor
  · intro i hi
    obtain ⟨p,hp,hp',hp''⟩ := (hl _).mp hi
    have := hp.large
    have := Nat.pos_of_mul_pos_left (by omega : 0<p*i)
    have := Nat.mul_le_mul_right i (by omega : 3≤p)
    have : i≠1 := by intro hh;rw [hh,Nat.mul_one] at hp'';exact hc (hp''.symm ▸ hp)
    omega
  exact fun _ hi _ hj hh=>span_sparse_pair (by omega) ((hl _).mp hi) ((hl _).mp hj) hh he

theorem Peak.span_sparse_binary (h : Peak 2 q x) (hx : 26≤x)
    (hs : (test 2 q x).oneSided (a (x-1)+2))
    (hf : (test 2 q x).fits (a (x-1)+2))
    (hh : a (x-1)<2*(slots 2 q x+1)) :
    SpanDense x ∨ (3∣x ∧ 5∣x) := by
  have hc : ¬IsPrime x := by
    intro hp
    have := h.step_strict (by omega) (by omega) hs hf
    rw [prime_step hp (by omega)] at this
    have := positive (by omega : 0<x-1)
    omega
  have hn := Nat.le_mul_of_pos_left x (by have := h.pair.right.large;omega : 0<2*q)
  have hm := (h.step_resets (by omega) (by omega) hs hf).2.1
  have ha := Nat.le_trans (slot_gcd h).1 (slot_gcd h).2
  by_contra! he
  have ht := h.before.span_sparse_binary hx hn hc hm (by omega) he.1
  rw [show a 2=3 by decide,Nat.mul_comm _ 3] at ht
  omega

end A211384Rounding
#print axioms A211384Rounding.span_removals
#print axioms A211384Rounding.Prior.span_sparse_binary
#print axioms A211384Rounding.Peak.span_sparse_binary
