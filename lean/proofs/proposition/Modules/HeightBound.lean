import Modules.DyckSplit
import Modules.CatalanLimits

namespace Pantone

theorem middle_binomial_pair (n k l d e : ℕ) (hn : 4≤n)
    (hk : k=n-2) (hl : l=n+2) :
    (n:ℝ)*(k.choose d:ℝ)*(l.choose e:ℝ)≤2*4^n := by
  let b : ℝ := k.choose d
  let c : ℝ := l.choose e
  have h₁ := choose_square_bound k d
  have h₂ := choose_square_bound l e
  have hp := mul_le_mul h₁ h₂ (by positivity : 0≤((l:ℝ)+1)*c^2)
    (by positivity : 0≤2*(4:ℝ)^k)
  change (((k:ℝ)+1)*b^2)*(((l:ℝ)+1)*c^2)≤
    2*(4:ℝ)^k*(2*(4:ℝ)^l) at hp
  have hpow : (4:ℝ)^k*(4:ℝ)^l=((4:ℝ)^n)^2 := by
    rw [←pow_add,pow_two,←pow_add]
    congr 1
    omega
  have hpow' : 2*(4:ℝ)^k*(2*(4:ℝ)^l)=4*((4:ℝ)^n)^2 := by
    calc
      _=4*((4:ℝ)^k*(4:ℝ)^l) := by ring
      _=_ := by rw [hpow]
  rw [hpow'] at hp
  have hk' : (k:ℝ)=(n:ℝ)-2 := by
    rw [hk,Nat.cast_sub (by omega : 2≤n)]
    norm_num
  have hl' : (l:ℝ)=(n:ℝ)+2 := by exact_mod_cast hl
  have hn' : 4≤(n:ℝ) := by exact_mod_cast hn
  have hkl : (n:ℝ)^2≤((k:ℝ)+1)*((l:ℝ)+1) := by rw [hk',hl'];nlinarith
  have hmul := mul_le_mul_of_nonneg_right hkl (show 0≤b^2*c^2 by positivity)
  have hs : ((n:ℝ)*b*c)^2≤(2*4^n)^2 := by nlinarith only [hp,hmul]
  have hnon : 0≤(2:ℝ)*4^n := by positivity
  change (n:ℝ)*b*c≤2*4^n
  exact le_of_sq_le_sq hs hnon

theorem catalan_lower_exponential (n : ℕ) (hn : 4≤n) :
    (4:ℝ)^n≤(n:ℝ)*((n:ℝ)+1)*(catalan n:ℝ) := by
  have h := Nat.four_pow_lt_mul_centralBinom n hn
  rw [←succ_mul_catalan_eq_centralBinom] at h
  have hr : (4:ℝ)^n<(n:ℝ)*(((n:ℝ)+1)*(catalan n:ℝ)) := by exact_mod_cast h
  linarith

theorem middle_ballot_pair (n u d : ℕ) (hn : 4≤n)
    (hs : u+d=n-2) (hdu : d≤u) :
    (ballotCount u d:ℝ)*(ballotCount (n-d) (n-u):ℝ) /
      (catalan n:ℝ) ≤ 16*(((u-d:ℕ):ℝ)+1)^2/(n:ℝ) := by
  have hun : u≤n := by omega
  have hdn : d≤n := by omega
  let h : ℝ := (u-d:ℕ)
  let B₁ : ℝ := ballotCount u d
  let B₂ : ℝ := ballotCount (n-d) (n-u)
  let b₁ : ℝ := (u+d).choose d
  let b₂ : ℝ := ((n-d)+(n-u)).choose (n-u)
  have he₁ : ((u:ℝ)+1)*B₁=(h+1)*b₁ := by
    dsimp [h,B₁,b₁]
    exact_mod_cast ballotCount_product u d hdu
  have he₂ : (((n-d:ℕ):ℝ)+1)*B₂=(h+1)*b₂ := by
    have he := ballotCount_product (n-d) (n-u) (by omega)
    rw [show n-d-(n-u)=u-d by omega] at he
    dsimp [h,B₂,b₂]
    exact_mod_cast he
  have hpair := middle_binomial_pair n (u+d) ((n-d)+(n-u)) d (n-u) hn hs (by omega)
  change (n:ℝ)*b₁*b₂≤2*4^n at hpair
  have hnu : (n:ℝ)≤2*((u:ℝ)+1) := by
    have h : n≤2*(u+1) := by omega
    exact_mod_cast h
  have hnd : (n:ℝ)≤2*(((n-d:ℕ):ℝ)+1) := by
    have h : n≤2*(n-d+1) := by omega
    exact_mod_cast h
  have hmul := mul_le_mul hnu hnd (by positivity : 0≤(n:ℝ))
    (by positivity : 0≤2*((u:ℝ)+1))
  have hbound : (n:ℝ)^3*B₁*B₂≤8*(h+1)^2*4^n := by
    have ht := mul_le_mul_of_nonneg_right hmul
      (show 0≤(n:ℝ)*B₁*B₂ by positivity)
    have hp := congrArg₂ (· * ·) he₁ he₂
    have hp' := congrArg (fun x:ℝ => 4*(n:ℝ)*x) hp
    have hpair' := mul_le_mul_of_nonneg_left hpair (show 0≤4*(h+1)^2 by positivity)
    nlinarith only [ht,hp',hpair']
  have hcat := catalan_lower_exponential n hn
  have hcat' := mul_le_mul_of_nonneg_left hcat (show 0≤8*(h+1)^2 by positivity)
  have hn' : 4≤(n:ℝ) := by exact_mod_cast hn
  have hN : 0<(n:ℝ) := by linarith
  have hcatpos : 0<(catalan n:ℝ) := by exact_mod_cast catalan_pos' n
  change B₁*B₂/(catalan n:ℝ)≤16*(h+1)^2/(n:ℝ)
  apply (div_le_div_iff₀ hcatpos hN).2
  have hcancel : (n:ℝ)*B₁*B₂≤16*(h+1)^2*(catalan n:ℝ) := by
    apply (mul_le_mul_iff_left₀ (show 0<(n:ℝ)^2 by positivity)).mp
    have hh := mul_le_mul_of_nonneg_right (show (n:ℝ)+1≤2*(n:ℝ) by linarith)
      (show 0≤8*(h+1)^2*(n:ℝ)*(catalan n:ℝ) by positivity)
    nlinarith only [hbound,hcat',hh]
  linarith only [hcancel]


end Pantone
