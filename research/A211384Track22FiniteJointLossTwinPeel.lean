import A211384Track22FiniteJointLossTwinShift

/-!
# Seven payments incorporating the larger common divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {e : Finset Nat}

theorem Prior.joint_twin_peel (h : Prior n) (hn : 15*x≤n) (hx : 100≤x)
    (he : JointFloor x 7 e) (ht : e.card≤7) :
    ∃ y₁ y₂ y₃ y₄ y₅ y₆ y₇,
      y₁*a (jointH x)≤a (5*x) ∧
      y₂*a (jointK x)≤a (3*x) ∧
      y₃*a x≤a (4*x) ∧
      y₄*a (x/8)≤a (x) ∧
      y₅*a (jointR x)≤a (2*jointH x) ∧
      y₆*a (x/9)≤a (jointK x) ∧
      y₇*a (x/11)≤a (jointR x) ∧
      (∏ r∈e,jointCharges x r)=y₁*(y₂*(y₃*(y₄*(y₅*(y₆*y₇))))) := by
  obtain ⟨y₁,e₁,he₁,ht₁,hy₁,hw₁⟩ := he.peel (k:=6) (c:=11) ht
    (fun _ hr hl=>(joint_next hr (by decide) (by decide) hl).2.1 rfl)
    (by unfold jointH;omega : jointH x≤5*x)
    (fun r hr=>by
      obtain ⟨hi,hf,hg⟩ := he.part hx hr
      exact (h.joint_outer hn hx hi hf).1 hg)
  obtain ⟨y₂,e₂,he₂,ht₂,hy₂,hw₂⟩ := he₁.peel (k:=5) (c:=13) ht₁
    (fun _ hr hl=>(joint_next hr (by decide) (by decide) hl).1)
    (by unfold jointK;omega : jointK x≤3*x)
    (fun r hr=>by
      obtain ⟨hi,hf,hg⟩ := he₁.part hx hr
      exact (h.joint_outer hn hx hi hf).2.1 hg)
  obtain ⟨y₃,e₃,he₃,ht₃,hy₃,hw₃⟩ := he₂.peel (k:=4) (c:=17) ht₂
    (fun _ hr hl=>(joint_next hr (by decide) (by decide) hl).2.2.1 rfl)
    (by omega : x≤4*x)
    (fun r hr=>by
      obtain ⟨hi,hf,hg⟩ := he₂.part hx hr
      exact (h.joint_twin_shift hn hx hi hf).1 hg)
  obtain ⟨y₄,e₄,he₄,ht₄,hy₄,hw₄⟩ := he₃.peel (k:=3) (c:=19) ht₃
    (fun _ hr hl=>(joint_next hr (by decide) (by decide) hl).1)
    (by omega : x/8≤x)
    (fun r hr=>by
      obtain ⟨hi,hf,hg⟩ := he₃.part hx hr
      exact (h.joint_inner hn hx hi hf).1 hg)
  obtain ⟨y₅,e₅,he₅,ht₅,hy₅,hw₅⟩ := he₄.peel (k:=2) (c:=23) ht₄
    (fun _ hr hl=>(joint_next hr (by decide) (by decide) hl).2.2.2 rfl)
    (by unfold jointR jointH;omega : jointR x≤2*jointH x)
    (fun r hr=>by
      obtain ⟨hi,hf,hg⟩ := he₄.part hx hr
      exact (h.joint_twin_shift hn hx hi hf).2.1 hg)
  obtain ⟨y₆,e₆,he₆,ht₆,hy₆,hw₆⟩ := he₅.peel (k:=1) (c:=27) ht₅
    (fun _ hr hl=>joint_next_27 hr hl)
    (by unfold jointK;omega : x/9≤jointK x)
    (fun r hr=>by
      obtain ⟨hi,hf,hg⟩ := he₅.part hx hr
      exact (h.joint_inner hn hx hi hf).2.2 hg)
  obtain ⟨y₇,e₇,_,ht₇,hy₇,hw₇⟩ := he₆.peel (k:=0) (c:=29) ht₆
    (fun _ hr hl=>(joint_next hr (by decide) (by decide) hl).1)
    (by unfold jointR;omega : x/11≤jointR x)
    (fun r hr=>by
      obtain ⟨hi,hf,hg⟩ := he₆.part hx hr
      exact (h.joint_twin_shift hn hx hi hf).2.2 hg)
  refine ⟨y₁,y₂,y₃,y₄,y₅,y₆,y₇,hy₁,hy₂,hy₃,hy₄,hy₅,hy₆,hy₇,?_⟩
  rw [hw₁,hw₂,hw₃,hw₄,hw₅,hw₆,hw₇,Finset.card_eq_zero.mp (by omega : e₇.card=0),
    Finset.prod_empty,Nat.mul_one]

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_twin_peel
