import Modules.WindowValleyCounts
import Modules.RunComposition

open DyckStep

namespace Pantone

def extendedU (a b : DyckStep) (u : ℕ) :=
  u+(if a=U then 1 else 0)+(if b=U then 1 else 0)

def extendedD (a b : DyckStep) (d : ℕ) :=
  d+(if a=D then 1 else 0)+(if b=D then 1 else 0)

def upRunNumber (a : DyckStep) (v : ℕ) := v+if a=U then 1 else 0

def downRunNumber (b : DyckStep) (v : ℕ) := v+if b=D then 1 else 0

theorem windowWord_count_signs (a b : DyckStep) (u d v : ℕ)
    (hu : 0<u) (hd : 0<d) (hv : 0<v) :
    Nat.card (windowWordClass a b u d v) =
      (extendedU a b u-1).choose (upRunNumber a v-1) *
      (extendedD a b d-1).choose (downRunNumber b v-1) := by
  rw [windowWord_count a b u d v hu hd hv]
  cases a <;> cases b <;> simp [extendedU,extendedD,upRunNumber,downRunNumber,paddedU,paddedD]

theorem middleWord_count_signs (a b : DyckStep) (u d v : ℕ)
    (hu : 0<u) (hd : 2<d) (hv : 1<v) :
    Nat.card {z : windowWordClass a b u d v // ValleyAt (a::z.1++[b]) 2} =
      if a=U then
        (extendedU a b u-2).choose (upRunNumber a v-2) *
        (extendedD a b d-2).choose (downRunNumber b v-2)
      else
        (extendedU a b u-1).choose (upRunNumber a v-1) *
        (extendedD a b d-3).choose (downRunNumber b v-2) := by
  rw [middleWord_count a b u d v hu hd hv]
  cases a <;> cases b <;> simp [extendedU,extendedD,upRunNumber,downRunNumber,paddedU,paddedD]

theorem windowRatio_up (b : DyckStep) (u d v : ℕ)
    (hu : 0<u) (hd : 2<d) (hv : 1<v)
    (hU : upRunNumber U v ≤ extendedU U b u)
    (hD : downRunNumber b v ≤ extendedD U b d) :
    (Nat.card {z : windowWordClass U b u d v // ValleyAt (U::z.1++[b]) 2} : ℝ) /
        (Nat.card (windowWordClass U b u d v) : ℝ) =
      ((upRunNumber U v-1 : ℕ) : ℝ)/((extendedU U b u-1 : ℕ) : ℝ) *
      (((downRunNumber b v-1 : ℕ) : ℝ)/((extendedD U b d-1 : ℕ) : ℝ)) := by
  let x := extendedU U b u-1
  let y := extendedD U b d-1
  let r := upRunNumber U v-1
  let s := downRunNumber b v-1
  have hr : 0<r := by unfold r upRunNumber; simp; omega
  have hs : 0<s := by unfold s downRunNumber; omega
  have hrx : r≤x := by dsimp [r,x]; omega
  have hsy : s≤y := by dsimp [s,y]; omega
  rw [middleWord_count_signs U b u d v hu hd hv,windowWord_count_signs U b u d v hu (by omega) (by omega)]
  simp only [ite_true,Nat.cast_mul]
  change ((extendedU U b u-2).choose (upRunNumber U v-2) : ℝ) *
      ((extendedD U b d-2).choose (downRunNumber b v-2) : ℝ) /
        ((x.choose r : ℝ)*(y.choose s : ℝ)) = (r:ℝ)/x*((s:ℝ)/y)
  rw [show extendedU U b u-2=x-1 by dsimp [x];omega,
    show upRunNumber U v-2=r-1 by dsimp [r];omega,
    show extendedD U b d-2=y-1 by dsimp [y];omega,
    show downRunNumber b v-2=s-1 by dsimp [s];omega,
    ← div_mul_div_comm,firstRunOne x r hrx hr,firstRunOne y s hsy hs]

theorem windowRatio_down (b : DyckStep) (u d v : ℕ)
    (hu : 0<u) (hd : 2<d) (hv : 1<v)
    (hU : upRunNumber D v ≤ extendedU D b u)
    (hD : downRunNumber b v < extendedD D b d) :
    (Nat.card {z : windowWordClass D b u d v // ValleyAt (D::z.1++[b]) 2} : ℝ) /
        (Nat.card (windowWordClass D b u d v) : ℝ) =
      (((extendedD D b d-1 : ℕ) : ℝ)-((downRunNumber b v-1 : ℕ) : ℝ)) *
        ((downRunNumber b v-1 : ℕ) : ℝ) /
        (((extendedD D b d-1 : ℕ) : ℝ)*(((extendedD D b d-1 : ℕ) : ℝ)-1)) := by
  let x := extendedU D b u-1
  let y := extendedD D b d-1
  let r := upRunNumber D v-1
  let s := downRunNumber b v-1
  have hs : 0<s := by unfold s downRunNumber; omega
  have hrx : r≤x := by dsimp [r,x]; omega
  have hsy : s≤y-1 := by dsimp [s,y]; omega
  have hx : (x.choose r : ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt (Nat.choose_pos hrx)
  rw [middleWord_count_signs D b u d v hu hd hv,windowWord_count_signs D b u d v hu (by omega) (by omega)]
  simp only [show D≠U by decide,ite_false,Nat.cast_mul]
  change (x.choose r : ℝ)*((extendedD D b d-3).choose (downRunNumber b v-2):ℝ) /
    ((x.choose r : ℝ)*(y.choose s : ℝ)) = ((y:ℝ)-s)*s/((y:ℝ)*((y:ℝ)-1))
  rw [show extendedD D b d-3=y-2 by dsimp [y];omega,
    show downRunNumber b v-2=s-1 by dsimp [s];omega,
    ← div_mul_div_comm,div_self hx,one_mul,firstRunTwo y s hsy hs]


end Pantone
