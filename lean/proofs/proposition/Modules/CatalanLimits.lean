import Modules.FiniteReduction

open Filter
open scoped BigOperators Topology

namespace Pantone

theorem catalan_pos' (n : ℕ) : 0 < catalan n := by
  have h := succ_mul_catalan_eq_centralBinom n
  have hp := Nat.centralBinom_pos n
  by_contra hn
  have hz : catalan n = 0 := by omega
  simp [hz] at h
  omega

theorem catalanReal_eq (n : ℕ) :
    (catalan n : ℝ) = (n.centralBinom : ℝ) / (n+1) := by
  have h : ((n : ℝ) + 1) * (catalan n : ℝ) = (n.centralBinom : ℝ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  apply (eq_div_iff (by positivity)).2
  linarith

theorem catalanRatio (n : ℕ) :
    (catalan n : ℝ) / (catalan (n+1) : ℝ) = ((n : ℝ)+2)/(4*(n : ℝ)+2) := by
  have h : ((n : ℝ)+1) * ((n+1).centralBinom : ℝ) =
      2 * (2*(n : ℝ)+1) * (n.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  have hp : (0 : ℝ) < (catalan (n+1) : ℝ) := by exact_mod_cast catalan_pos' (n+1)
  have hq : (0 : ℝ) < (n.centralBinom : ℝ) := by exact_mod_cast Nat.centralBinom_pos n
  rw [catalanReal_eq n, catalanReal_eq (n+1)]
  push_cast
  have hbin : (0 : ℝ) < ((n+1).centralBinom : ℝ) := by exact_mod_cast Nat.centralBinom_pos _
  field_simp [ne_of_gt hbin]
  nlinarith [h, congrArg (fun x : ℝ => x*((n : ℝ)+2)) h]

theorem inv_nat_succ_tendsto : Tendsto (fun n : ℕ => ((n : ℝ)+1)⁻¹) atTop (nhds 0) := by
  have h : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hh := tendsto_inv_atTop_zero.comp h
  change Tendsto (fun n : ℕ => (((n+1 : ℕ) : ℝ))⁻¹) atTop (nhds 0) at hh
  simpa only [Nat.cast_add,Nat.cast_one] using hh

theorem catalan_ratio_limit :
    Tendsto (fun n => (catalan n : ℝ) / catalan (n+1)) atTop (nhds (1/4 : ℝ)) := by
  have ht : Tendsto (fun n : ℕ => (4*(n : ℝ)+2)⁻¹) atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ : ℕ => (0 : ℝ))
      tendsto_const_nhds inv_nat_succ_tendsto
    · intro n
      positivity
    · intro n
      exact inv_anti₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have heq (n : ℕ) : ((n : ℝ)+2)/(4*(n : ℝ)+2) =
      1/4 + (3/2)*(4*(n : ℝ)+2)⁻¹ := by
    have h₂ : 4*(n : ℝ)+2 ≠ 0 := by positivity
    field_simp [h₂]
    ring
  simp_rw [catalanRatio,heq]
  convert (tendsto_const_nhds (x := (1/4 : ℝ))).add
    ((tendsto_const_nhds (x := (3/2 : ℝ))).mul ht) using 1
  norm_num

theorem centralBinom_sq_le (m : ℕ) :
    m.centralBinom ^ 2 ≤ (2*m).centralBinom := by
  change ((2*m).choose m)^2 ≤ (2*(2*m)).choose (2*m)
  rw [← Nat.sum_range_choose_sq (2*m)]
  exact Finset.single_le_sum (f := fun i => (Nat.choose (2*m) i)^2)
    (fun _ _ => Nat.zero_le _) ((show m ∈ Finset.range (2*m+1) from Finset.mem_range.mpr (by omega)))

theorem odd_correction_bound (m : ℕ) :
    (catalan m : ℝ)^2 / (catalan (2*m+1) : ℝ) ≤ 2/((m : ℝ)+1) := by
  have hbin : (m.centralBinom : ℝ)^2 ≤ ((2*m+1).centralBinom : ℝ) := by
    exact_mod_cast (centralBinom_sq_le m).trans (Nat.centralBinom_strictMono.monotone (by omega))
  have hp : (0 : ℝ) < ((2*m+1).centralBinom : ℝ) := by
    exact_mod_cast Nat.centralBinom_pos _
  rw [catalanReal_eq, catalanReal_eq]
  push_cast
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hbin (show 0 ≤ (m : ℝ)+1 by positivity)]

noncomputable def oddCorrection (n : ℕ) : ℝ :=
  if n % 2 = 0 then (catalan (n/2) : ℝ)^2 / catalan (n+1) else 0

theorem odd_correction_limit : Tendsto oddCorrection atTop (nhds 0) := by
  have h := (tendsto_const_nhds (x := (4 : ℝ))).mul inv_nat_succ_tendsto
  rw [mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun _ : ℕ => (0 : ℝ)) tendsto_const_nhds h
  · intro n
    unfold oddCorrection
    split <;> positivity
  · intro n
    unfold oddCorrection
    split
    · rename_i hn
      have he : n = 2*(n/2) := by omega
      have hb := odd_correction_bound (n/2)
      rw [← he] at hb
      refine hb.trans ?_
      have he' : (n : ℝ) = 2*((n/2 : ℕ) : ℝ) := by exact_mod_cast he
      change 2 / ((↑(n/2) : ℝ)+1) ≤ 4*((↑n : ℝ)+1)⁻¹
      rw [he']
      field_simp
      nlinarith
    · positivity

def FirstMomentCount : Prop :=
  ∀ n : ℕ, totalFixed (n+1) =
    2*(catalan n : ℝ) - if n % 2 = 0 then (catalan (n/2) : ℝ)^2 else 0

def CatalanCount : Prop := ∀ n : ℕ, (avoiders n).card = catalan n

theorem mean_limit_of_counts (hc : CatalanCount) (hm : FirstMomentCount) :
    Tendsto (fun n => totalFixed n / ((avoiders n).card : ℝ))
      atTop (nhds (1/2 : ℝ)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have hr := (tendsto_const_nhds (x := (2 : ℝ))).mul catalan_ratio_limit
  have ht := hr.sub odd_correction_limit
  have heq (n : ℕ) :
      totalFixed (n+1) / ((avoiders (n+1)).card : ℝ) =
      2*((catalan n : ℝ) / catalan (n+1)) - oddCorrection n := by
    rw [hc,hm,sub_div,mul_div_assoc]
    unfold oddCorrection
    split <;> simp_all
  simp_rw [heq]
  convert ht using 1
  norm_num

end Pantone
