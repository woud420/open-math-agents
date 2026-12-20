import A211384Track22FiniteTieLiftCost

/-!
# An optimal family after charging an additional common quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_lift_ready (hx : 0<x) (hm : a (2*x)=modulus (2*x)) (q k b : Nat) :
    ∃ (m l : List Nat), m.Pairwise (· > ·) ∧ (∀ d∈m, Removed 2 x d) ∧
      TieLift x (tieShare 2 q x) k b m.length (tieCost 2 q x) l := by
  let y := tieShare 2 q x
  let f := tieCost 2 q x
  obtain ⟨l,hl⟩ := tie_basis_exists twoPrime hx hm (Q 2 x/y)
  let t := l.length
  let R := fun i => ∃ m : List Nat, m.length=i ∧ m.Pairwise (· > ·) ∧
    (∀ d∈m, Removed 2 x d) ∧ y*tieTax x k b m≤x^k*b^t*tieJoin f m
  have ho : l.reverse.Pairwise (· > ·) := List.pairwise_reverse.mpr hl.sorted
  have hd : ∀ d∈l.reverse, Removed 2 x d := fun d h=>hl.deleted d (List.mem_reverse.mp h)
  have hv : y∣tieJoin f l.reverse := by
    apply (hl.cost_lcm (by decide) hx).mpr
    exact fun d h=>(tie_join_dvd f).mp (Nat.dvd_refl _) _ (List.mem_reverse.mpr h)
  have hp : 0<tieJoin f l.reverse := tie_join_pos _ fun _ _=>tie_cost_pos (by decide) hx
  have he : ∃ i, R i := by
    refine ⟨_,l.reverse,rfl,ho,hd,?_⟩
    rw [tieTax,List.length_reverse,Nat.mul_comm y]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (tie_primes_bound hx ho hd) k)) (Nat.le_of_dvd hp hv)
  obtain ⟨_,⟨m,rfl,h₁,h₂,h₃⟩,h₄⟩ := least_of_exists he
  refine ⟨l.reverse,m,ho,hd,?_⟩
  rw [List.length_reverse]
  exact ⟨h₁,h₂,h₃,fun w hw hv hc=>Nat.le_of_not_lt (fun hh=>
    h₄ _ hh ⟨w,rfl,hw,hv,hc⟩)⟩

def TieLiftScale (n x k b t : Nat) :=
  6≤x ∧ x≤n ∧ ∀ v y, v<n → 0<y → x*y^3≤(2*v)^3 →
    3*x^k*b^t*a y≤a v

theorem tie_lift_uniform (k b : Nat) (hb : 0<b) (ho : ¬2∣b) :
    ∃ u, ∀ n x m l, Prior n → u≤x → x≤n → 1<m → m^12≤x →
      List.Pairwise (· > ·) l → (∀ d∈l, Removed 2 x d) →
      TieLiftScale n x k (Q b m) l.length := by
  obtain ⟨v,hv⟩ := tie_exponent_uniform b 12 hb
  obtain ⟨w,hw⟩ := tie_lift_growth k
  refine ⟨v+w^12+6,?_⟩
  intro n x m l h hx hn hm hm' hl hd
  obtain ⟨s,hs,hs'⟩ := least_of_exists (P:=fun i=>x< i^12)
    ⟨x+1,Nat.lt_of_lt_of_le (by omega : x<x+1)
      (Nat.le_self_pow (by decide : (12:Nat)≠0) _)⟩
  have hh : ∀ j, j^12≤x → j≤s-1 := by
    intro j hj
    by_contra! ht
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_left (by omega : s≤j) _) hj) hs
  have hu := hh m hm'
  refine ⟨by omega,hn,?_⟩
  intro d y hd' hy he
  exact hw n x (s-1) b l.length m d y h (hh w (by omega))
    (Nat.le_of_not_lt (hs' _ (by omega)))
    (Nat.le_trans (Nat.le_of_lt hs) (Nat.pow_le_pow_left (by omega) _))
    hb ho hm hu (hh _ (hv x l (by omega) hl hd)) hy he hd'

end A211384Rounding
#print axioms A211384Rounding.tie_lift_ready
#print axioms A211384Rounding.tie_lift_uniform
