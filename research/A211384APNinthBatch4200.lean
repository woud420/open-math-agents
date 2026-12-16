import A211384APNinthData

/-!
# Checking both inequalities at denominator changes
-/
noncomputable section
namespace A211384AP.Ninth
set_option maxHeartbeats 40000000
set_option maxRecDepth 25000

theorem sample_4200 : ∀ n : Fin 100,
    passes (8*(4200+n.val)) && passes (9*(4200+n.val)) := by decide +kernel

theorem sample_4300 : ∀ n : Fin 100,
    passes (8*(4300+n.val)) && passes (9*(4300+n.val)) := by decide +kernel

theorem sample_4400 : ∀ n : Fin 100,
    passes (8*(4400+n.val)) && passes (9*(4400+n.val)) := by decide +kernel

theorem sample_4500 : ∀ n : Fin 100,
    passes (8*(4500+n.val)) && passes (9*(4500+n.val)) := by decide +kernel

theorem sample_4600 : ∀ n : Fin 100,
    passes (8*(4600+n.val)) && passes (9*(4600+n.val)) := by decide +kernel

theorem sample_4700 : ∀ n : Fin 100,
    passes (8*(4700+n.val)) && passes (9*(4700+n.val)) := by decide +kernel

theorem sample_4800 : ∀ n : Fin 100,
    passes (8*(4800+n.val)) && passes (9*(4800+n.val)) := by decide +kernel

end A211384AP.Ninth
#print axioms A211384AP.Ninth.sample_4200
