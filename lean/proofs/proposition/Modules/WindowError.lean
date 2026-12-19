import Modules.WindowRatios

open DyckStep

namespace Pantone

theorem window_parameter_estimates (A M W R V : ℝ) (hA : 16≤A)
    (hM : M=A^4+2)
    (hW : |W-M/2|≤A^3) (hV : |V-(M-1)/4|≤A^3)
    (hR₁ : V≤R) (hR₂ : R≤V+1) :
    A^4/4+2≤W ∧ 2≤R ∧ R<W ∧
      |2*R-W-1|≤4*A^3 ∧ |W-2*R+2|≤4*A^3 := by
  have hA0 : 0≤A := by linarith
  have hA3 : 16≤A^3 := by
    calc
      16 ≤ A := hA
      _ ≤ A^3 := by nlinarith [sq_nonneg A, mul_nonneg (sq_nonneg A) (show 0≤A-1 by linarith)]
  have hA4 : 16*A^3≤A^4 := by
    nlinarith [mul_nonneg (show 0≤A-16 by linarith) (pow_nonneg hA0 3)]
  rw [abs_le] at hW hV
  refine ⟨by linarith,by linarith,by linarith,?_ ,?_⟩
  · rw [abs_le]
    constructor <;> linarith
  · rw [abs_le]
    constructor <;> linarith

theorem window_half_ratios (A W R : ℝ) (hA : 16≤A)
    (hW : A^4/4+2≤W) (hR : 2≤R) (hRW : R<W)
    (h₁ : |2*R-W-1|≤4*A^3) (h₂ : |W-2*R+2|≤4*A^3) :
    0≤(R-1)/(W-1) ∧ (R-1)/(W-1)≤1 ∧
      0≤(W-R)/(W-2) ∧ (W-R)/(W-2)≤1 ∧
      |(R-1)/(W-1)-1/2|≤8/A ∧ |(W-R)/(W-2)-1/2|≤8/A := by
  have hA0 : 0<A := by linarith
  have hA4 : 0<A^4 := pow_pos hA0 _
  have hW₁ : 0<W-1 := by linarith
  have hW₂ : 0<W-2 := by linarith
  refine ⟨div_nonneg (by linarith) hW₁.le,(div_le_iff₀ hW₁).2 (by linarith),
    div_nonneg (by linarith) hW₂.le,(div_le_iff₀ hW₂).2 (by linarith),?_,?_⟩
  · have he : (R-1)/(W-1)-1/2 = (2*R-W-1)/(2*(W-1)) := by
      field_simp
      ring
    rw [he,abs_div,abs_of_pos (show 0<2*(W-1) by positivity)]
    apply (div_le_iff₀ (by positivity : 0<2*(W-1))).2
    calc
      |2*R-W-1| ≤ 4*A^3 := h₁
      _ ≤ 16*(W-1)/A := (le_div_iff₀ hA0).2 (by nlinarith)
      _ = (8/A)*(2*(W-1)) := by ring
  · have he : (W-R)/(W-2)-1/2 = (W-2*R+2)/(2*(W-2)) := by
      field_simp
      ring
    rw [he,abs_div,abs_of_pos (show 0<2*(W-2) by positivity)]
    apply (div_le_iff₀ (by positivity : 0<2*(W-2))).2
    calc
      |W-2*R+2| ≤ 4*A^3 := h₂
      _ ≤ 16*(W-2)/A := (le_div_iff₀ hA0).2 (by nlinarith)
      _ = (8/A)*(2*(W-2)) := by ring

end Pantone

namespace Pantone

theorem product_half_error (A x y : ℝ) (hA : 16≤A)
    (hx₀ : 0≤x) (hx₁ : x≤1)
    (hx : |x-1/2|≤8/A) (hy : |y-1/2|≤8/A) :
    |x*y-1/4|≤16/A := by
  have hA0 : 0<A := by linarith
  have he : x*y-1/4=x*(y-1/2)+(1/2)*(x-1/2) := by ring
  rw [he]
  calc
    _ ≤ |x*(y-1/2)|+|(1/2:ℝ)*(x-1/2)| := abs_add_le _ _
    _ = x*|y-1/2|+(1/2)*|x-1/2| := by rw [abs_mul,abs_mul,abs_of_nonneg hx₀,abs_of_nonneg (by norm_num : 0≤(1/2:ℝ))]
    _ ≤ 1*(8/A)+(1/2)*(8/A) := by
      gcongr
    _ ≤ 16/A := by
      have hn : 0≤A⁻¹ := inv_nonneg.mpr hA0.le
      simp only [div_eq_mul_inv]
      nlinarith

theorem extended_counts_sum (a b : DyckStep) (u d : ℕ) :
    extendedU a b u+extendedD a b d=u+d+2 := by
  cases a <;> cases b <;> simp [extendedU,extendedD] <;> omega

theorem windowRatio_error (a b : DyckStep) (u d v : ℕ) (A : ℝ)
    (hA : 16≤A) (hM : (u:ℝ)+d+2=A^4+2)
    (hu : 0<u) (hd : 2<d) (hv : 1<v)
    (hU : |(extendedU a b u:ℝ)-((u:ℝ)+d+2)/2|≤A^3)
    (hV : |(v:ℝ)-(((u:ℝ)+d+2)-1)/4|≤A^3) :
    |(Nat.card {z : windowWordClass a b u d v // ValleyAt (a::z.1++[b]) 2}:ℝ) /
      (Nat.card (windowWordClass a b u d v):ℝ)-1/4|≤16/A := by
  let U' : ℝ := extendedU a b u
  let D' : ℝ := extendedD a b d
  let R' : ℝ := upRunNumber a v
  let S' : ℝ := downRunNumber b v
  let M : ℝ := (u:ℝ)+d+2
  have hadd : U'+D'=M := by
    dsimp [U',D',M]
    exact_mod_cast extended_counts_sum a b u d
  have hD : |D'-M/2|≤A^3 := by
    rw [show D'-M/2=-(U'-M/2) by linarith,abs_neg]
    exact hU
  have hR₁ : (v:ℝ)≤R' := by
    dsimp [R',upRunNumber]
    exact_mod_cast (show v≤v+if a=U then 1 else 0 by omega)
  have hR₂ : R'≤(v:ℝ)+1 := by
    dsimp [R',upRunNumber]
    cases a <;> simp
  have hS₁ : (v:ℝ)≤S' := by
    dsimp [S',downRunNumber]
    exact_mod_cast (show v≤v+if b=D then 1 else 0 by omega)
  have hS₂ : S'≤(v:ℝ)+1 := by
    dsimp [S',downRunNumber]
    cases b <;> simp
  have pU := window_parameter_estimates A M U' R' v hA hM hU hV hR₁ hR₂
  have pD := window_parameter_estimates A M D' S' v hA hM hD hV hS₁ hS₂
  have qU := window_half_ratios A U' R' hA pU.1 pU.2.1 pU.2.2.1 pU.2.2.2.1 pU.2.2.2.2
  have qD := window_half_ratios A D' S' hA pD.1 pD.2.1 pD.2.2.1 pD.2.2.2.1 pD.2.2.2.2
  have hU_nat : upRunNumber a v<extendedU a b u := by
    have h : (upRunNumber a v:ℝ)<(extendedU a b u:ℝ) := pU.2.2.1
    exact_mod_cast h
  have hD_nat : downRunNumber b v<extendedD a b d := by
    have h : (downRunNumber b v:ℝ)<(extendedD a b d:ℝ) := pD.2.2.1
    exact_mod_cast h
  have hr : 1≤upRunNumber a v := by
    unfold upRunNumber
    omega
  have hs : 1≤downRunNumber b v := by
    unfold downRunNumber
    omega
  have hU1 : 1≤extendedU a b u := by omega
  have hD1 : 1≤extendedD a b d := by omega
  cases a with
  | U =>
    rw [windowRatio_up b u d v hu hd hv hU_nat.le hD_nat.le]
    push_cast [Nat.cast_sub hr,Nat.cast_sub hs,Nat.cast_sub hU1,Nat.cast_sub hD1]
    change |(R'-1)/(U'-1)*((S'-1)/(D'-1))-1/4|≤16/A
    exact product_half_error A _ _ hA qU.1 qU.2.1 qU.2.2.2.2.1 qD.2.2.2.2.1
  | D =>
    rw [windowRatio_down b u d v hu hd hv hU_nat.le hD_nat]
    push_cast [Nat.cast_sub hs,Nat.cast_sub hD1]
    change |(D'-1-(S'-1))*(S'-1)/((D'-1)*(D'-1-1))-1/4|≤16/A
    have he : (D'-1-(S'-1))*(S'-1)/((D'-1)*(D'-1-1)) =
      (S'-1)/(D'-1)*((D'-S')/(D'-2)) := by
      have h1 : D'-1≠0 := by linarith [pD.2.1,pD.2.2.1]
      have h2 : D'-2≠0 := by linarith [pD.2.1,pD.2.2.1]
      have h3 : D'-1-1=D'-2 := by ring
      rw [h3]
      field_simp
      ring
    rw [he]
    exact product_half_error A _ _ hA qD.1 qD.2.1 qD.2.2.2.2.1 qD.2.2.2.2.2


end Pantone
