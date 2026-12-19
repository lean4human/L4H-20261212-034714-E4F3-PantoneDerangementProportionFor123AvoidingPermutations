import Modules.WindowTails
import Modules.LowHeight

open DyckStep
open scoped Classical

namespace Pantone

local instance : Fintype DyckStep := ⟨{U,D},by intro a;cases a <;> simp⟩
local instance : Nonempty DyckStep := ⟨U⟩

def dyckFunction {n : ℕ} (w : DyckN n) (i : Fin (2*n)) : DyckStep :=
  w.1.toList[i.val]'(by rw [dyckN_length];exact i.isLt)

theorem dyckFunction_injective (n : ℕ) :
    Function.Injective (dyckFunction (n:=n)) := by
  intro w w' h
  apply Subtype.ext
  apply DyckWord.ext
  apply List.ext_getElem
  · rw [dyckN_length,dyckN_length]
  · intro i hi hi'
    have hj : i<2*n := by rwa [dyckN_length] at hi
    exact congrFun h ⟨i,hj⟩

def windowIndex (n k M : ℕ) (h : k+M≤2*n) (i : Fin M) : Fin (2*n) :=
  ⟨k+i.val,by have := i.isLt;omega⟩

theorem windowIndex_injective (n k M : ℕ) (h : k+M≤2*n) :
    Function.Injective (windowIndex n k M h) := by
  intro i j h'
  apply Fin.ext
  have he := congrArg Fin.val h'
  change k+i.val=k+j.val at he
  omega

abbrev extendedList {n : ℕ} (w : DyckN n) (k M : ℕ) :=
  (w.1.toList.drop k).take M

theorem extendedList_ofFn {n : ℕ} (w : DyckN n) (k M : ℕ) (h : k+M≤2*n) :
    List.ofFn (dyckFunction w ∘ windowIndex n k M h) = extendedList w k M := by
  have hlen : (extendedList w k M).length=M := by
    unfold extendedList
    rw [List.length_take,List.length_drop,dyckN_length,min_eq_left (by omega)]
  apply List.ext_getElem
  · rw [List.length_ofFn,hlen]
  · intro i hi hj
    simp only [List.getElem_ofFn,Function.comp_apply]
    change w.1.toList[k+i]'(by
      rw [dyckN_length]
      have h' := hi
      rw [List.length_ofFn] at h'
      omega) = _
    unfold extendedList
    rw [List.getElem_take,List.getElem_drop]

def BadExtended (A : ℝ) (M : ℕ) (w : List DyckStep) : Prop :=
  A^3≤|(w.count U:ℝ)-(M:ℝ)/2| ∨
  A^3≤|((valleyTimes w).card:ℝ)-((M:ℝ)-1)/4|

theorem badExtended_dyck_bound (n k M : ℕ) (A : ℝ) (hn : 4≤n)
    (hA : 16≤A) (hM : (M:ℝ)=A^4+2) (hM₀ : 3≤M) (hk : k+M≤2*n) :
    (Nat.card {w : DyckN n // BadExtended A M (extendedList w k M)}:ℝ) /
      (catalan n:ℝ) ≤ 6*(n:ℝ)*((n:ℝ)+1)*Real.exp (-A^2/4) := by
  let P := fun w : Fin M→DyckStep => BadExtended A M (List.ofFn w)
  have htail : finiteProb P≤6*Real.exp (-A^2/4) := by
    unfold P BadExtended
    simp_rw [←signCount_word]
    exact bad_extended_tail M A hA hM hM₀
  let Q := fun w : Fin (2*n)→DyckStep => P (w∘windowIndex n k M hk)
  have hprob : finiteProb Q=finiteProb P :=
    finiteProb_restrict (windowIndex n k M hk) (windowIndex_injective n k M hk) P
  let f : {w : DyckN n // BadExtended A M (extendedList w k M)} →
      {w : Fin (2*n)→DyckStep // Q w} := fun w => ⟨dyckFunction w.1,by
        change BadExtended A M (List.ofFn (dyckFunction w.1 ∘ windowIndex n k M hk))
        rw [extendedList_ofFn]
        exact w.2⟩
  have hf : Function.Injective f := by
    intro w w' he
    apply Subtype.ext
    exact dyckFunction_injective n (congrArg Subtype.val he)
  have hc := Nat.card_le_card_of_injective f hf
  have hcard : Nat.card (Fin (2*n)→DyckStep)=4^n := by
    rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,
      show Fintype.card DyckStep=2 by decide,pow_mul]
    norm_num
  have hq := hprob.trans_le htail
  unfold finiteProb at hq
  rw [hcard] at hq
  push_cast at hq
  have hpos : 0<(4:ℝ)^n := by positivity
  have hq' := (div_le_iff₀ hpos).mp hq
  have hc' : (Nat.card {w : DyckN n // BadExtended A M (extendedList w k M)}:ℝ)≤
      (Nat.card {w : Fin (2*n)→DyckStep // Q w}:ℝ) := by exact_mod_cast hc
  have hcat := catalan_lower_exponential n hn
  have he := mul_le_mul_of_nonneg_left hcat (show 0≤6*Real.exp (-A^2/4) by positivity)
  have hcatpos : 0<(catalan n:ℝ) := by exact_mod_cast catalan_pos' n
  apply (div_le_iff₀ hcatpos).2
  nlinarith only [hc',hq',he]


end Pantone
