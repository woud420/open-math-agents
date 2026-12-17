import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 142500 through 149999
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_4750 : window 4750 5 := by decide +kernel
private theorem sub_4755 : window 4755 5 := by decide +kernel
private theorem sub_4760 : window 4760 5 := by decide +kernel
private theorem sub_4765 : window 4765 5 := by decide +kernel
private theorem sub_4770 : window 4770 5 := by decide +kernel
private theorem sub_4775 : window 4775 5 := by decide +kernel
private theorem sub_4780 : window 4780 5 := by decide +kernel
private theorem sub_4785 : window 4785 5 := by decide +kernel
private theorem sub_4790 : window 4790 5 := by decide +kernel
private theorem sub_4795 : window 4795 5 := by decide +kernel
private theorem sub_4800 : window 4800 5 := by decide +kernel
private theorem sub_4805 : window 4805 5 := by decide +kernel
private theorem sub_4810 : window 4810 5 := by decide +kernel
private theorem sub_4815 : window 4815 5 := by decide +kernel
private theorem sub_4820 : window 4820 5 := by decide +kernel
private theorem sub_4825 : window 4825 5 := by decide +kernel
private theorem sub_4830 : window 4830 5 := by decide +kernel
private theorem sub_4835 : window 4835 5 := by decide +kernel
private theorem sub_4840 : window 4840 5 := by decide +kernel
private theorem sub_4845 : window 4845 5 := by decide +kernel
private theorem sub_4850 : window 4850 5 := by decide +kernel
private theorem sub_4855 : window 4855 5 := by decide +kernel
private theorem sub_4860 : window 4860 5 := by decide +kernel
private theorem sub_4865 : window 4865 5 := by decide +kernel
private theorem sub_4870 : window 4870 5 := by decide +kernel
private theorem sub_4875 : window 4875 5 := by decide +kernel
private theorem sub_4880 : window 4880 5 := by decide +kernel
private theorem sub_4885 : window 4885 5 := by decide +kernel
private theorem sub_4890 : window 4890 5 := by decide +kernel
private theorem sub_4895 : window 4895 5 := by decide +kernel
private theorem sub_4900 : window 4900 5 := by decide +kernel
private theorem sub_4905 : window 4905 5 := by decide +kernel
private theorem sub_4910 : window 4910 5 := by decide +kernel
private theorem sub_4915 : window 4915 5 := by decide +kernel
private theorem sub_4920 : window 4920 5 := by decide +kernel
private theorem sub_4925 : window 4925 5 := by decide +kernel
private theorem sub_4930 : window 4930 5 := by decide +kernel
private theorem sub_4935 : window 4935 5 := by decide +kernel
private theorem sub_4940 : window 4940 5 := by decide +kernel
private theorem sub_4945 : window 4945 5 := by decide +kernel
private theorem sub_4950 : window 4950 5 := by decide +kernel
private theorem sub_4955 : window 4955 5 := by decide +kernel
private theorem sub_4960 : window 4960 5 := by decide +kernel
private theorem sub_4965 : window 4965 5 := by decide +kernel
private theorem sub_4970 : window 4970 5 := by decide +kernel
private theorem sub_4975 : window 4975 5 := by decide +kernel
private theorem sub_4980 : window 4980 5 := by decide +kernel
private theorem sub_4985 : window 4985 5 := by decide +kernel
private theorem sub_4990 : window 4990 5 := by decide +kernel
private theorem sub_4995 : window 4995 5 := by decide +kernel

theorem sweep_19 : window 4750 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_4750 (window.add sub_4755 sub_4760))
    (window.add sub_4765 (window.add sub_4770 sub_4775)))
    (window.add (window.add sub_4780 (window.add sub_4785 sub_4790))
    (window.add sub_4795 (window.add sub_4800 sub_4805))))
    (window.add (window.add (window.add sub_4810 (window.add sub_4815 sub_4820))
    (window.add sub_4825 (window.add sub_4830 sub_4835)))
    (window.add (window.add sub_4840 (window.add sub_4845 sub_4850))
    (window.add (window.add sub_4855 sub_4860)
    (window.add sub_4865 sub_4870)))))
    (window.add (window.add (window.add (window.add sub_4875 (window.add sub_4880 sub_4885))
    (window.add sub_4890 (window.add sub_4895 sub_4900)))
    (window.add (window.add sub_4905 (window.add sub_4910 sub_4915))
    (window.add sub_4920 (window.add sub_4925 sub_4930))))
    (window.add (window.add (window.add sub_4935 (window.add sub_4940 sub_4945))
    (window.add sub_4950 (window.add sub_4955 sub_4960)))
    (window.add (window.add sub_4965 (window.add sub_4970 sub_4975))
    (window.add (window.add sub_4980 sub_4985)
    (window.add sub_4990 sub_4995))))))

end A211384AP19
#print axioms A211384AP19.sweep_19
