import Mathlib

namespace Pantone

/- The two binomial ratios in the middle-valley conditional probability.
   n = (total signs) - 1, k = (number of runs) - 1. -/

theorem firstRunOne (n k : ℕ) (hk : k ≤ n) (hk0 : 0 < k) :
    ((n - 1).choose (k - 1) : ℝ) / (n.choose k : ℝ) =
      (k : ℝ) / (n : ℝ) := by
  have hn : 0 < n := lt_of_lt_of_le hk0 hk
  have hc : (n.choose k : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos hk)
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  apply (div_eq_div_iff hc hnr).2
  have h := Nat.add_one_mul_choose_eq (n-1) (k-1)
  have hn' : n - 1 + 1 = n := by omega
  have hk' : k - 1 + 1 = k := by omega
  rw [hn', hk'] at h
  exact_mod_cast (by simpa [mul_comm] using h : (n-1).choose (k-1) * n = k * n.choose k)

theorem firstRunTwo (n k : ℕ) (hk : k ≤ n - 1) (hk0 : 0 < k) :
    ((n - 2).choose (k - 1) : ℝ) / (n.choose k : ℝ) =
      ((n : ℝ) - k) * k / ((n : ℝ) * ((n : ℝ)-1)) := by
  have hn : 1 < n := by omega
  have hkn : k ≤ n := by omega
  have h1 := firstRunOne n k hkn hk0
  have h2 := Nat.choose_mul_succ_eq (n-2) (k-1)
  have hn' : n - 2 + 1 = n - 1 := by omega
  have hn'' : n - 1 - (k - 1) = n - k := by omega
  rw [hn', hn''] at h2
  have h2r := congrArg (fun x : ℕ => (x : ℝ)) h2
  push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hkn] at h2r
  have hc : (n.choose k : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos hkn)
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (by omega : 0 < n)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
  field_simp at h1 ⊢
  nlinarith only [h2r, h1, congrArg (fun x : ℝ => x * (k : ℝ)) h2r,
    congrArg (fun x : ℝ => x * ((n : ℝ) - k)) h1]

open Filter Topology

theorem twoSingletonLimit {u v r s : ℕ → ℝ}
    (hu : Tendsto (fun n => r n / u n) atTop (nhds (1/2 : ℝ)))
    (hv : Tendsto (fun n => s n / v n) atTop (nhds (1/2 : ℝ))) :
    Tendsto (fun n => (r n / u n) * (s n / v n)) atTop (nhds (1/4 : ℝ)) := by
  convert hu.mul hv using 1; norm_num

theorem lengthTwoLimit {v s : ℕ → ℝ}
    (hv : Tendsto v atTop atTop)
    (hs : Tendsto (fun n => s n / v n) atTop (nhds (1/2 : ℝ))) :
    Tendsto (fun n => (v n - s n) * s n / (v n * (v n - 1)))
      atTop (nhds (1/4 : ℝ)) := by
  have hi : Tendsto (fun n => (v n)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hv
  have hq : Tendsto (fun n => 1 - (v n)⁻¹) atTop (nhds (1 : ℝ)) := by
    convert tendsto_const_nhds.sub hi using 1; norm_num
  have hp : Tendsto (fun n => (1 - s n / v n) * (s n / v n))
      atTop (nhds (1/4 : ℝ)) := by
    convert (tendsto_const_nhds.sub hs).mul hs using 1; norm_num
  have ht := hp.div hq (by norm_num : (1 : ℝ) ≠ 0)
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards [hv.eventually_gt_atTop 1] with n hn
  have h0 : v n ≠ 0 := by linarith
  have h1 : v n - 1 ≠ 0 := by linarith
  change (1 - s n / v n) * (s n / v n) / (1 - (v n)⁻¹) = _
  have hz : 1 - (v n)⁻¹ ≠ 0 := by
    intro h
    have hh : (v n)⁻¹ = 1 := by linarith
    field_simp [h0] at hh
    linarith
  field_simp [h0, h1, hz]


end Pantone
