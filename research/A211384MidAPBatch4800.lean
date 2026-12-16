import A211384MidAPData

/-!
# Checking both inequalities at denominator changes
-/
noncomputable section
namespace A211384AP.MidAP
set_option maxHeartbeats 70000000
set_option maxRecDepth 25000

theorem sample_4800 : ∀ n : Fin 100,
    passes (9*(4800+n.val)) && passes (10*(4800+n.val)) := by decide +kernel

theorem sample_4900 : ∀ n : Fin 100,
    passes (9*(4900+n.val)) && passes (10*(4900+n.val)) := by decide +kernel

theorem sample_5000 : ∀ n : Fin 100,
    passes (9*(5000+n.val)) && passes (10*(5000+n.val)) := by decide +kernel

theorem sample_5100 : ∀ n : Fin 100,
    passes (9*(5100+n.val)) && passes (10*(5100+n.val)) := by decide +kernel

theorem sample_5200 : ∀ n : Fin 100,
    passes (9*(5200+n.val)) && passes (10*(5200+n.val)) := by decide +kernel

theorem sample_5300 : ∀ n : Fin 100,
    passes (9*(5300+n.val)) && passes (10*(5300+n.val)) := by decide +kernel

theorem sample_5400 : ∀ n : Fin 100,
    passes (9*(5400+n.val)) && passes (10*(5400+n.val)) := by decide +kernel

theorem sample_5500 : ∀ n : Fin 100,
    passes (9*(5500+n.val)) && passes (10*(5500+n.val)) := by decide +kernel

end A211384AP.MidAP
