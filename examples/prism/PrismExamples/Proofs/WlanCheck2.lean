import PrismExamples.Proofs.WlanTable

/-! # wlan: the kernel's check of the abstract states, part 2 of 4

For `Proofs/Wlan.lean`: the table's rows 5 to 9 (`rows5` .. `rows9`), in slices of 100,
each its own kernel check (`decide +kernel`). The check is split over 4 files so that no one Lean process
holds the kernel's work for all of them. -/

namespace PrismExamples.Proofs.Wlan
open LeanFM.Probabilistic LeanFM.Probabilistic.Exact.Mdp PrismExamples.Wlan

theorem slice5_0 : ((rows5.drop 0).take 100).all rowOk = true := by decide +kernel
theorem slice5_1 : ((rows5.drop 100).take 100).all rowOk = true := by decide +kernel
theorem slice5_2 : ((rows5.drop 200).take 100).all rowOk = true := by decide +kernel
theorem slice5_3 : ((rows5.drop 300).take 100).all rowOk = true := by decide +kernel
theorem chunk5 : rows5.all rowOk = true :=
  all_of_drop (all_drop_step 0 100 slice5_0 (all_drop_step 100 100 slice5_1
    (all_drop_step 200 100 slice5_2 (all_drop_step 300 100 slice5_3 (all_drop_end 400 (by decide +kernel))))))

theorem slice6_0 : ((rows6.drop 0).take 100).all rowOk = true := by decide +kernel
theorem slice6_1 : ((rows6.drop 100).take 100).all rowOk = true := by decide +kernel
theorem slice6_2 : ((rows6.drop 200).take 100).all rowOk = true := by decide +kernel
theorem slice6_3 : ((rows6.drop 300).take 100).all rowOk = true := by decide +kernel
theorem chunk6 : rows6.all rowOk = true :=
  all_of_drop (all_drop_step 0 100 slice6_0 (all_drop_step 100 100 slice6_1
    (all_drop_step 200 100 slice6_2 (all_drop_step 300 100 slice6_3 (all_drop_end 400 (by decide +kernel))))))

theorem slice7_0 : ((rows7.drop 0).take 100).all rowOk = true := by decide +kernel
theorem slice7_1 : ((rows7.drop 100).take 100).all rowOk = true := by decide +kernel
theorem slice7_2 : ((rows7.drop 200).take 100).all rowOk = true := by decide +kernel
theorem slice7_3 : ((rows7.drop 300).take 100).all rowOk = true := by decide +kernel
theorem chunk7 : rows7.all rowOk = true :=
  all_of_drop (all_drop_step 0 100 slice7_0 (all_drop_step 100 100 slice7_1
    (all_drop_step 200 100 slice7_2 (all_drop_step 300 100 slice7_3 (all_drop_end 400 (by decide +kernel))))))

theorem slice8_0 : ((rows8.drop 0).take 100).all rowOk = true := by decide +kernel
theorem slice8_1 : ((rows8.drop 100).take 100).all rowOk = true := by decide +kernel
theorem slice8_2 : ((rows8.drop 200).take 100).all rowOk = true := by decide +kernel
theorem slice8_3 : ((rows8.drop 300).take 100).all rowOk = true := by decide +kernel
theorem chunk8 : rows8.all rowOk = true :=
  all_of_drop (all_drop_step 0 100 slice8_0 (all_drop_step 100 100 slice8_1
    (all_drop_step 200 100 slice8_2 (all_drop_step 300 100 slice8_3 (all_drop_end 400 (by decide +kernel))))))

theorem slice9_0 : ((rows9.drop 0).take 100).all rowOk = true := by decide +kernel
theorem slice9_1 : ((rows9.drop 100).take 100).all rowOk = true := by decide +kernel
theorem slice9_2 : ((rows9.drop 200).take 100).all rowOk = true := by decide +kernel
theorem slice9_3 : ((rows9.drop 300).take 100).all rowOk = true := by decide +kernel
theorem chunk9 : rows9.all rowOk = true :=
  all_of_drop (all_drop_step 0 100 slice9_0 (all_drop_step 100 100 slice9_1
    (all_drop_step 200 100 slice9_2 (all_drop_step 300 100 slice9_3 (all_drop_end 400 (by decide +kernel))))))

end PrismExamples.Proofs.Wlan
