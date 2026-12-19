import Modules.DyckMomentError

open Filter
open scoped Topology

namespace Pantone

def windowScale (n : ℕ) : ℕ := n.sqrt.sqrt.sqrt.sqrt

theorem le_windowScale (m n : ℕ) : m≤windowScale n ↔ m^16≤n := by
  unfold windowScale
  rw [Nat.le_sqrt',Nat.le_sqrt',Nat.le_sqrt',Nat.le_sqrt']
  simp only [←pow_mul]

theorem windowScale_lower (n : ℕ) : (windowScale n)^16≤n :=
  (le_windowScale _ _).mp le_rfl

theorem windowScale_upper (n : ℕ) : n<(windowScale n+1)^16 := by
  by_contra h
  have h' := (le_windowScale (windowScale n+1) n).mpr (by omega)
  omega

theorem windowScale_tendsto : Tendsto windowScale atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [eventually_ge_atTop (m^16)] with n hn
  exact (le_windowScale m n).mpr hn

theorem windowScale_real_tendsto : Tendsto (fun n => (windowScale n:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp windowScale_tendsto

theorem scaled_error_bound (n : ℕ) (hA : 16≤windowScale n) :
    |finiteProb (fun w : DyckN n => UpperEvent w ∧ LowerEvent w)-
      (1/4)*finiteProb (fun w : DyckN n => LowerEvent w)|≤
      16/(windowScale n:ℝ)+2000/(windowScale n:ℝ)^4+
      (6*2^32:ℝ)*(windowScale n:ℝ)^32*Real.exp (-(windowScale n:ℝ)) := by
  let A : ℝ := windowScale n
  let L : ℕ := (windowScale n)^4
  have hA' : 16≤A := by dsimp [A]; exact_mod_cast hA
  have hA0 : 0<A := by linarith
  have hL : (L:ℝ)=A^4 := by simp [L,A]
  have hlo : A^16≤(n:ℝ) := by
    dsimp [A]
    exact_mod_cast windowScale_lower n
  have hhi : (n:ℝ)+1≤(A+1)^16 := by
    dsimp [A]
    exact_mod_cast Nat.succ_le_of_lt (windowScale_upper n)
  have hL_le : L≤n := by
    have hpow : (windowScale n)^4 ≤ (windowScale n)^16 := by
      exact Nat.pow_le_pow_right (by omega) (by omega)
    exact hpow.trans (windowScale_lower n)
  have hL₀ : 1≤L := by dsimp [L]; exact Nat.one_le_pow 4 _ (by omega)
  have hn : 4≤n := by
    have hpow : (16:ℕ)^4≤ L := by dsimp [L]; exact Nat.pow_le_pow_left hA 4
    omega
  have hm := dyck_moment_error n L A hn hL_le hA' hL hL₀
  apply hm.trans
  have hA4 : 9≤A^4 := by
    have hpow : (16:ℝ)^4≤A^4 := by gcongr
    linarith
  have hsmall : 16*((4*(L+2)+1:ℕ):ℝ)^3/n≤2000/A^4 := by
    have hN : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
    have hA4pos : 0<A^4 := by positivity
    push_cast
    rw [hL]
    apply (div_le_div_iff₀ hN hA4pos).2
    have hc : 4*(A^4+2)+1≤5*A^4 := by linarith
    have hc' : (4*(A^4+2)+1)^3≤(5*A^4)^3 := by gcongr
    have hd := mul_le_mul_of_nonneg_right hc' (show 0≤16*A^4 by positivity)
    nlinarith only [hd,hlo]
  have hlarge : 6*(n:ℝ)*((n:ℝ)+1)*Real.exp (-A^2/4) ≤
      (6*2^32:ℝ)*A^32*Real.exp (-A) := by
    have hnn : (n:ℝ)≤(n:ℝ)+1 := by linarith
    have hmul : (n:ℝ)*((n:ℝ)+1)≤(A+1)^16*(A+1)^16 := by
      gcongr
      exact hnn.trans hhi
    have hpow : (A+1)^16*(A+1)^16=(A+1)^32 := by rw [←pow_add]
    rw [hpow] at hmul
    have hpow' : (A+1)^32≤(2*A)^32 := by
      apply pow_le_pow_left₀ (by positivity)
      linarith
    have he : Real.exp (-A^2/4)≤Real.exp (-A) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    calc
      _ = 6*((n:ℝ)*((n:ℝ)+1))*Real.exp (-A^2/4) := by ring
      _ ≤ 6*((2*A)^32)*Real.exp (-A) := by gcongr; exact hmul.trans hpow'
      _ = _ := by rw [mul_pow];ring
  change _≤16/A+2000/A^4+(6*2^32:ℝ)*A^32*Real.exp (-A)
  linarith only [hsmall,hlarge]

theorem scaled_bound_tendsto :
    Tendsto (fun n => 16/(windowScale n:ℝ)+2000/(windowScale n:ℝ)^4+
      (6*2^32:ℝ)*(windowScale n:ℝ)^32*Real.exp (-(windowScale n:ℝ))) atTop (nhds 0) := by
  have hA := windowScale_real_tendsto
  have hi := tendsto_inv_atTop_zero.comp hA
  have hi4 := hi.pow 4
  have h₁ := (tendsto_const_nhds (x:=(16:ℝ))).mul hi
  have h₂ := (tendsto_const_nhds (x:=(2000:ℝ))).mul hi4
  have h₃ := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 32).comp hA
  have h₄ := (tendsto_const_nhds (x:=(6*2^32:ℝ))).mul h₃
  have hh := (h₁.add h₂).add h₄
  simp only [mul_zero,zero_pow (by decide : (4:ℕ)≠0),zero_add] at hh
  convert hh using 1
  ext n
  simp only [Function.comp_apply,div_eq_mul_inv,inv_pow]
  ring

theorem dyck_moment_difference_limit :
    Tendsto (fun n => finiteProb (fun w : DyckN n => UpperEvent w ∧ LowerEvent w)-
      (1/4)*finiteProb (fun w : DyckN n => LowerEvent w)) atTop (nhds 0) := by
  have hup := scaled_bound_tendsto
  have hlo := hup.neg
  simp only [neg_zero] at hlo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup
  · filter_upwards [(tendsto_atTop.1 windowScale_tendsto) 16] with n hn
    exact (abs_le.mp (scaled_error_bound n hn)).1
  · filter_upwards [(tendsto_atTop.1 windowScale_tendsto) 16] with n hn
    exact (abs_le.mp (scaled_error_bound n hn)).2


end Pantone
