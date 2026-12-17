import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 262500 through 269999
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_8750 : window 8750 5 := by decide +kernel
private theorem sub_8755 : window 8755 5 := by decide +kernel
private theorem sub_8760 : window 8760 5 := by decide +kernel
private theorem sub_8765 : window 8765 5 := by decide +kernel
private theorem sub_8770 : window 8770 5 := by decide +kernel
private theorem sub_8775 : window 8775 5 := by decide +kernel
private theorem sub_8780 : window 8780 5 := by decide +kernel
private theorem sub_8785 : window 8785 5 := by decide +kernel
private theorem sub_8790 : window 8790 5 := by decide +kernel
private theorem sub_8795 : window 8795 5 := by decide +kernel
private theorem sub_8800 : window 8800 5 := by decide +kernel
private theorem sub_8805 : window 8805 5 := by decide +kernel
private theorem sub_8810 : window 8810 5 := by decide +kernel
private theorem sub_8815 : window 8815 5 := by decide +kernel
private theorem sub_8820 : window 8820 5 := by decide +kernel
private theorem sub_8825 : window 8825 5 := by decide +kernel
private theorem sub_8830 : window 8830 5 := by decide +kernel
private theorem sub_8835 : window 8835 5 := by decide +kernel
private theorem sub_8840 : window 8840 5 := by decide +kernel
private theorem sub_8845 : window 8845 5 := by decide +kernel
private theorem sub_8850 : window 8850 5 := by decide +kernel
private theorem sub_8855 : window 8855 5 := by decide +kernel
private theorem sub_8860 : window 8860 5 := by decide +kernel
private theorem sub_8865 : window 8865 5 := by decide +kernel
private theorem sub_8870 : window 8870 5 := by decide +kernel
private theorem sub_8875 : window 8875 5 := by decide +kernel
private theorem sub_8880 : window 8880 5 := by decide +kernel
private theorem sub_8885 : window 8885 5 := by decide +kernel
private theorem sub_8890 : window 8890 5 := by decide +kernel
private theorem sub_8895 : window 8895 5 := by decide +kernel
private theorem sub_8900 : window 8900 5 := by decide +kernel
private theorem sub_8905 : window 8905 5 := by decide +kernel
private theorem sub_8910 : window 8910 5 := by decide +kernel
private theorem sub_8915 : window 8915 5 := by decide +kernel
private theorem sub_8920 : window 8920 5 := by decide +kernel
private theorem sub_8925 : window 8925 5 := by decide +kernel
private theorem sub_8930 : window 8930 5 := by decide +kernel
private theorem sub_8935 : window 8935 5 := by decide +kernel
private theorem sub_8940 : window 8940 5 := by decide +kernel
private theorem sub_8945 : window 8945 5 := by decide +kernel
private theorem sub_8950 : window 8950 5 := by decide +kernel
private theorem sub_8955 : window 8955 5 := by decide +kernel
private theorem sub_8960 : window 8960 5 := by decide +kernel
private theorem sub_8965 : window 8965 5 := by decide +kernel
private theorem sub_8970 : window 8970 5 := by decide +kernel
private theorem sub_8975 : window 8975 5 := by decide +kernel
private theorem sub_8980 : window 8980 5 := by decide +kernel
private theorem sub_8985 : window 8985 5 := by decide +kernel
private theorem sub_8990 : window 8990 5 := by decide +kernel
private theorem sub_8995 : window 8995 5 := by decide +kernel

theorem sweep_35 : window 8750 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_8750 (window.add sub_8755 sub_8760))
    (window.add sub_8765 (window.add sub_8770 sub_8775)))
    (window.add (window.add sub_8780 (window.add sub_8785 sub_8790))
    (window.add sub_8795 (window.add sub_8800 sub_8805))))
    (window.add (window.add (window.add sub_8810 (window.add sub_8815 sub_8820))
    (window.add sub_8825 (window.add sub_8830 sub_8835)))
    (window.add (window.add sub_8840 (window.add sub_8845 sub_8850))
    (window.add (window.add sub_8855 sub_8860)
    (window.add sub_8865 sub_8870)))))
    (window.add (window.add (window.add (window.add sub_8875 (window.add sub_8880 sub_8885))
    (window.add sub_8890 (window.add sub_8895 sub_8900)))
    (window.add (window.add sub_8905 (window.add sub_8910 sub_8915))
    (window.add sub_8920 (window.add sub_8925 sub_8930))))
    (window.add (window.add (window.add sub_8935 (window.add sub_8940 sub_8945))
    (window.add sub_8950 (window.add sub_8955 sub_8960)))
    (window.add (window.add sub_8965 (window.add sub_8970 sub_8975))
    (window.add (window.add sub_8980 sub_8985)
    (window.add sub_8990 sub_8995))))))

end A211384AP19
#print axioms A211384AP19.sweep_35
