import A211384Track21InteriorFactorTable

/-!
# Certificates for bounds on small flat quotients

Write F(i)=a(it)/a(t). Each triple (x,y,z) with z>0 supplies
F(xz) F(yz) ≤ F(xyz) F(z). A triple (x,y,0) with x equal to one
of the factors r,s supplies F(xy) F(1) = F(x) F(y). A sorted
comparison of two lists of indices then verifies F(r)≤F(2)^d.
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple A211384Reflect19 A211384Direct20
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {n p q r d u x y t i j l V s : ℕ}


abbrev FactorRow := ℕ × ℕ × ℕ

private def lhs : List FactorRow → List ℕ
  | [] => []
  | (x,y,z)::xs => if z=0 then x*y :: 1 :: lhs xs else x*z :: y*z :: lhs xs

private def rhs : List FactorRow → List ℕ
  | [] => []
  | (x,y,z)::xs => if z=0 then x :: y :: rhs xs else x*y*z :: z :: rhs xs

private def rows (r s : ℕ) : List FactorRow → Bool
  | [] => true
  | (x,y,z)::xs => decide (0<x ∧ 0<y ∧
      ((z=0 ∧ (x=r ∧ y≤ s ∨ x=s ∧ y≤r)) ∨
       (0<z ∧ (¬2∣x ∨ ¬2∣y) ∧ x*y*z≤r*s))) && rows r s xs

private def factorBelow : List ℕ → List ℕ → Bool
  | [], [] => true
  | i::is, j::js => decide (i≤j) && factorBelow is js
  | _,_ => false

private def prod (t : ℕ) : List ℕ → ℕ
  | [] => 1
  | i::is => mult i t * prod t is

private theorem prod_perm {xs ys : List ℕ} (h : xs.Perm ys) :
    prod t xs=prod t ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [prod,prod,ih]
  | swap x y l => rw [prod,prod,prod,prod,mul_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem prod_rep (d : ℕ) (xs : List ℕ) :
    prod t (List.replicate d 2 ++ xs)=mult 2 t^d * prod t xs := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.replicate_succ,List.cons_append,prod,ih,pow_succ',mul_assoc]

private theorem prod_pad (ht : 0<t) (d : ℕ) (xs : List ℕ) :
    prod t (List.replicate d 1 ++ xs)=prod t xs := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h₁ : mult 1 t=1 := by rw [mult,one_mul,Nat.div_self (pos _ ht)]
    rw [List.replicate_succ,List.cons_append,prod,ih,h₁,one_mul]

private theorem prod_le (ht : 0<t) {xs ys : List ℕ} (h : factorBelow xs ys=true) :
    prod t xs ≤ prod t ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [factorBelow]
  | cons x xs ih =>
    cases ys with
    | nil => simp [factorBelow] at h
    | cons y ys =>
      rw [factorBelow,Bool.and_eq_true,decide_eq_true_eq] at h
      rw [prod,prod]
      refine Nat.mul_le_mul ?_ (ih h.2)
      apply Nat.le_of_mul_le_mul_right _ (pos _ ht)
      rw [←mult_eq,←mult_eq]
      exact increasing.monotone (Nat.mul_le_mul_right _ h.1)

private theorem prod_rows (he : ¬Decrease n) (ht : 1<t) (hn : r*s*t<n)
    (hf : ∀ x y, 0<y → (x=r ∧ y≤ s ∨ x=s ∧ y≤r) → mult (x*y) t=mult x t*mult y t)
    {xs : List FactorRow} (h : rows r s xs=true) :
    prod t (lhs xs) ≤ prod t (rhs xs) ∧ 0<prod t (rhs xs) := by
  have hp (i : ℕ) (hi : 0< i) : 0< mult i t :=
    Nat.pos_of_mul_pos_right (by rw [←mult_eq];exact pos _ (by positivity) :
      0< mult i t*a t)
  induction xs with
  | nil => simp [lhs,rhs,prod]
  | cons x xs ih =>
    obtain ⟨x,y,z⟩ := x
    rw [rows,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hx,hy,hz⟩,h⟩ := h
    obtain ⟨ih₁,ih₂⟩ := ih h
    rcases hz with ⟨rfl,hh⟩|⟨hz,ho,hu⟩
    · have h₁ : mult 1 t=1 := by rw [mult,one_mul,Nat.div_self (pos _ (by omega))]
      simp only [lhs,rhs,if_true,prod,hf x y hy hh,h₁,one_mul,mul_assoc]
      exact ⟨Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih₁),
        Nat.mul_pos (hp x hx) (Nat.mul_pos (hp y hy) ih₂)⟩
    have h₀ := A211384GrowthTriple.super he hx hy (by
      exact ht.trans_le (Nat.le_mul_of_pos_left _ hz) : 1<z*t) ho
      (by rw [←mul_assoc];exact (Nat.mul_le_mul_right _ hu).trans_lt hn)
    have h₁ : mult (x*z) t * mult (y*z) t ≤ mult (x*y*z) t * mult z t := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (pos _ (by omega : 0<t)) (pos _ (by omega : 0<t)))
      rw [mul_mul_mul_comm,mul_mul_mul_comm (mult (x*y*z) t),←mult_eq,←mult_eq,←mult_eq,←mult_eq]
      simpa only [mul_assoc] using h₀
    simp only [lhs,rhs,if_neg hz.ne',prod,←mul_assoc]
    exact ⟨Nat.mul_le_mul h₁ ih₁,Nat.mul_pos
      (Nat.mul_pos (hp _ (by positivity)) (hp _ hz)) ih₂⟩

def factorCheck (r s d : ℕ) (xs : List FactorRow) : Bool :=
  rows r s xs && factorBelow ((r :: (List.replicate (d-1) 1 ++ rhs xs)).insertionSort (·≤·))
    ((List.replicate d 2 ++ lhs xs).insertionSort (·≤·))

theorem factorCheck_sound (h : Aligned n p q l V) (he : ¬Decrease n)
    (ho : ¬2∣l) (hl : r*s=l) (hr : 2≤r) (hs : 2≤ s)
    {xs : List FactorRow} (hc : factorCheck r s d xs=true) :
    mult r (q-p)≤ mult 2 (q-p)^d := by
  have ht := h.grid_gap.1
  have hn := ((Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left l (Nat.succ_pos l))).trans_lt h.grid_gap.2)
  have hf (x y : ℕ) (hy : 0<y) (hh : x=r ∧ y≤ s ∨ x=s ∧ y≤r) :
      mult (x*y) (q-p)=mult x (q-p)*mult y (q-p) := by
    rcases hh with ⟨rfl,hh⟩|⟨rfl,hh⟩
    · exact (h.exact_prefix he ho hl hs hy hh).2.2
    exact (h.exact_prefix he ho ((mul_comm ..).trans hl) hr hy hh).2.2
  rw [factorCheck,Bool.and_eq_true] at hc
  obtain ⟨h₁,h₂⟩ := prod_rows he ht (by rw [hl];exact hn : r*s*(q-p)<n) hf hc.1
  have h₃ := prod_le (by omega : 0<q-p) hc.2
  rw [prod_perm (List.perm_insertionSort ..),prod_perm (List.perm_insertionSort ..),prod,prod_pad (by omega),prod_rep] at h₃
  exact Nat.le_of_mul_le_mul_right (h₃.trans (Nat.mul_le_mul_left _ h₁)) h₂

private def directRows (r : ℕ) : List FactorRow → Bool
  | [] => true
  | (x,_,z)::xs => decide (z=0 → x=r) && directRows r xs

def factorPrefix (r s d : ℕ) (xs : List FactorRow) : Bool :=
  factorCheck r s d xs && directRows r xs

theorem factorPrefix_mono {xs : List FactorRow}
    (hc : factorPrefix r u d xs=true) (hs : u≤ s) : factorCheck r s d xs=true := by
  rw [factorPrefix,Bool.and_eq_true,factorCheck,Bool.and_eq_true] at hc
  rw [factorCheck,Bool.and_eq_true]
  refine ⟨?_,hc.1.2⟩
  obtain ⟨⟨hh,hc'⟩,hd⟩ := hc
  clear hc'
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨x,y,z⟩ := x
    rw [rows,Bool.and_eq_true,decide_eq_true_eq] at hh ⊢
    rw [directRows,Bool.and_eq_true,decide_eq_true_eq] at hd
    refine ⟨⟨hh.1.1,hh.1.2.1,?_⟩,by apply ih <;> first | exact hh.2 | exact hd.2⟩
    rcases hh.1.2.2 with ⟨hz,hz'⟩|⟨hz,ho,hu⟩
    · exact .inl ⟨hz,.inl ⟨hd.1 hz,by have := hd.1 hz;rcases hz' with h|h <;> omega⟩⟩
    exact .inr ⟨hz,ho,hu.trans (Nat.mul_le_mul_left r hs)⟩

end A211384Track20
#print axioms A211384Track20.factorCheck_sound
#print axioms A211384Track20.factorPrefix_mono
