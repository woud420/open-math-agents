import A211384Track22FiniteTieFundSplit

/-!
# Polynomial weights remain affordable beyond the exceptional small deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

def TieScale (n x k : Nat) :=
  6≤x ∧ x≤n ∧ (∀ v, v<n → x≤v^3 → 3*x^k≤a v) ∧
    (∀ v i, v<n → 0< i → x*(2*i)^3≤(2*v)^3 → 3*x^k*a (2*i)≤a v)

theorem tie_scale_uniform (k : Nat) :
    ∃ w, ∀ n x, Prior n → w≤x → x≤n → TieScale n x k := by
  obtain ⟨w,hw⟩ := ratio_cube 3 k
  obtain ⟨u,hu⟩ := prior_power_uniform 3 k
  refine ⟨w+u+6,?_⟩
  intro n x h hx hn
  exact ⟨by omega,hn,fun v hv ht=>hu n x v h (by omega)
    (Nat.le_trans ht (Nat.pow_le_pow_left (by omega) _)) hv,
    fun v i hv hi ht=>hw n x v (2*i) h (by omega) (by omega) ht hv⟩

theorem TieScale.bound (h : TieScale n x k) (f : Nat → Nat) (ho : l.Pairwise (· > ·))
    (hl : ∀ d∈l, Removed 2 x d) (hf : ∀ d∈l, f d≤Q 2 d)
    (hv : v=x-1 ∨ Removed 2 x v ∧ x≤v^3) :
    3*x^k*((tieTinyCost x k f l).map f).prod≤a v := by
  obtain ⟨hx,hn,h₁,h₂⟩ := h
  have h₃ : v<n ∧ x≤v^3 := by
    rcases hv with rfl|⟨hr,he⟩
    · have hx' := Nat.mul_le_mul_left (x-1) (by omega : 2≤x-1)
      have hu := Nat.pow_le_pow_right (by omega : 0<x-1) (by decide : 2≤3)
      rw [Nat.pow_two] at hu
      omega
    exact ⟨Nat.lt_of_lt_of_le (hr.lt (by omega)) hn,he⟩
  have ht : ∀ d∈tieTinyCost x k f l, d∈l ∧ d^3<x := by
    intro d hd
    obtain ⟨hd,he⟩ := List.mem_filter.mp hd
    exact ⟨hd,(of_decide_eq_true he).2⟩
  rcases tie_tiny_cost (by omega : 0<x) (l:=tieTinyCost x k f l) (ho.filter _)
    (fun d hd=>hl _ (ht _ hd).1) (fun d hd=>(ht d hd).2) with he|⟨d,he⟩
  · rw [he];simpa using h₁ v h₃.1 h₃.2
  obtain ⟨hd,hh⟩ := ht d (by rw [he];simp)
  have hd' := Nat.pos_of_dvd_of_pos (hl d hd).dvd (by omega : 0<x)
  have hi : f d≤a (2*d) := Nat.le_trans (hf d hd) (Nat.div_le_self ..)
  simp only [he,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Nat.mul_one]
  apply Nat.le_trans (Nat.mul_le_mul_left _ hi) (h₂ v d h₃.1 hd' ?_)
  rcases hv with rfl|⟨hv,hu⟩
  · exact tie_tiny_top hx hh
  exact tie_tiny_separated (by omega) (hl _ hd) hv
    (by intro hg;rw [hg] at hh;omega) hh

end A211384Rounding
#print axioms A211384Rounding.tie_scale_uniform
#print axioms A211384Rounding.TieScale.bound
