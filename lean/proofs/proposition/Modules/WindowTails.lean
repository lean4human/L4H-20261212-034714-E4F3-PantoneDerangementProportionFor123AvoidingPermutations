import Modules.ParityValleys

open DyckStep
open scoped Classical BigOperators

namespace Pantone

local instance : Fintype DyckStep := ⟨{U,D},by intro a;cases a <;> simp⟩

theorem valleyCount_tail (M : ℕ) (hM : 1≤M) (t : ℝ) (ht : 0≤t) :
    finiteProb (fun w : Fin M→DyckStep =>
      t≤|((valleyTimes (List.ofFn w)).card:ℝ)-((M:ℝ)-1)/4|) ≤
      2*Real.exp (-2*(t/2)^2/(M/2:ℕ)) +
      2*Real.exp (-2*(t/2)^2/((M-1)/2:ℕ)) := by
  let P := fun w : Fin M→DyckStep =>
    t/2≤|(pairValleyCount 0 (M/2) (by omega) w:ℝ)-(M/2:ℕ)/4|
  let Q := fun w : Fin M→DyckStep =>
    t/2≤|(pairValleyCount 1 ((M-1)/2) (by omega) w:ℝ)-((M-1)/2:ℕ)/4|
  have hsum : ((M/2:ℕ):ℝ)+(((M-1)/2:ℕ):ℝ)=(M:ℝ)-1 := by
    have h : M/2+(M-1)/2+1=M := by omega
    have h' : ((M/2:ℕ):ℝ)+(((M-1)/2:ℕ):ℝ)+1=(M:ℝ) := by exact_mod_cast h
    linarith
  apply (finiteProb_mono _ (fun w => P w∨Q w) ?_).trans
  · apply (finiteProb_union P Q).trans
    apply add_le_add
    · exact pairValley_tail M 0 (M/2) (by omega) (t/2) (by linarith)
    · exact pairValley_tail M 1 ((M-1)/2) (by omega) (t/2) (by linarith)
  · intro w hw
    rw [parity_valley_card hM] at hw
    push_cast at hw
    have he : (pairValleyCount 0 (M/2) (by omega) w:ℝ)+
        (pairValleyCount 1 ((M-1)/2) (by omega) w:ℝ)-((M:ℝ)-1)/4 =
      ((pairValleyCount 0 (M/2) (by omega) w:ℝ)-(M/2:ℕ)/4)+
        ((pairValleyCount 1 ((M-1)/2) (by omega) w:ℝ)-((M-1)/2:ℕ)/4) := by
        linarith
    rw [he] at hw
    by_contra h
    push Not at h
    have h₁ := (not_le.mp h.1)
    have h₂ := (not_le.mp h.2)
    change |(pairValleyCount 0 (M/2) (by omega) w:ℝ)-(M/2:ℕ)/4|<t/2 at h₁
    change |(pairValleyCount 1 ((M-1)/2) (by omega) w:ℝ)-((M-1)/2:ℕ)/4|<t/2 at h₂
    have hab := abs_add_le ((pairValleyCount 0 (M/2) (by omega) w:ℝ)-(M/2:ℕ)/4)
      ((pairValleyCount 1 ((M-1)/2) (by omega) w:ℝ)-((M-1)/2:ℕ)/4)
    linarith

theorem exponential_tail_comparison (A : ℝ) (r : ℕ) (hA : 16≤A)
    (hr₀ : 0<r) (hr : (r:ℝ)≤2*A^4) :
    Real.exp (-2*(A^3/2)^2/r) ≤ Real.exp (-A^2/4) := by
  have hA0 : 0<A := by linarith
  have hr' : 0<(r:ℝ) := by exact_mod_cast hr₀
  apply Real.exp_le_exp.mpr
  apply (div_le_iff₀ hr').2
  have h := mul_le_mul_of_nonneg_left hr (show 0≤A^2/4 by positivity)
  nlinarith only [h]

theorem bad_extended_tail (M : ℕ) (A : ℝ) (hA : 16≤A)
    (hM : (M:ℝ)=A^4+2) (hM₀ : 3≤M) :
    finiteProb (fun w : Fin M→DyckStep =>
      A^3≤|(signCount w:ℝ)-(M:ℝ)/2| ∨
      A^3≤|((valleyTimes (List.ofFn w)).card:ℝ)-((M:ℝ)-1)/4|) ≤
        6*Real.exp (-A^2/4) := by
  have hA0 : 0<A := by linarith
  have hMbound : (M:ℝ)≤2*A^4 := by
    have h₁ : 2≤A^4 := by
      have h₂ : (16:ℝ)^4≤A^4 := by gcongr
      linarith
    linarith
  have hR₀ : ((M/2:ℕ):ℝ)≤2*A^4 := by
    have h : ((M/2:ℕ):ℝ)≤M := by exact_mod_cast Nat.div_le_self M 2
    exact h.trans hMbound
  have hR₁ : (((M-1)/2:ℕ):ℝ)≤2*A^4 := by
    have h : (((M-1)/2:ℕ):ℝ)≤M := by exact_mod_cast (by omega : (M-1)/2≤M)
    exact h.trans hMbound
  have hE₀ := exponential_tail_comparison A (M/2) hA (by omega) hR₀
  have hE₁ := exponential_tail_comparison A ((M-1)/2) hA (by omega) hR₁
  have hE₂ : Real.exp (-2*(A^3)^2/M)≤Real.exp (-A^2/4) := by
    apply (Real.exp_le_exp.mpr ?_).trans (exponential_tail_comparison A M hA (by omega) hMbound)
    have h : 0<(M:ℝ) := by exact_mod_cast (by omega : 0<M)
    apply (div_le_div_iff_of_pos_right h).2
    nlinarith [sq_nonneg (A^3)]
  have hp := finiteProb_union (fun w : Fin M→DyckStep =>
    A^3≤|(signCount w:ℝ)-(M:ℝ)/2|) (fun w : Fin M→DyckStep =>
    A^3≤|((valleyTimes (List.ofFn w)).card:ℝ)-((M:ℝ)-1)/4|)
  apply hp.trans
  have hs := signCount_tail M (A^3) (by positivity)
  have hv := valleyCount_tail M (by omega) (A^3) (by positivity)
  linarith only [hs,hv,hE₀,hE₁,hE₂]


end Pantone
