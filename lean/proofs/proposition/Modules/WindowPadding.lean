import Modules.RunPairs

open DyckStep

namespace Pantone

def padFirst (a : DyckStep) : List DyckStep := if a=D then [U] else []
def padLast (b : DyckStep) : List DyckStep := if b=U then [D] else []
def padWindow (a b : DyckStep) (w : List DyckStep) :=
  padFirst a ++ w ++ padLast b

def unpadWindow (a b : DyckStep) (w : List DyckStep) :=
  let v := if a=D then w.tail else w
  if b=U then v.dropLast else v

theorem padWindow_unpad {a b : DyckStep} (w : List DyckStep) :
    unpadWindow a b (padWindow a b w) = w := by
  cases a <;> cases b <;> simp [padWindow,unpadWindow,padFirst,padLast]

theorem padWindow_head {a b : DyckStep} {w : List DyckStep} (h : w.head?=some a) :
    (padWindow a b w).head?=some U := by
  rcases List.head?_eq_some_iff.mp h with ⟨v,rfl⟩
  cases a <;> cases b <;> rfl

theorem padWindow_last {a b : DyckStep} {w : List DyckStep} (h : w.getLast?=some b) :
    (padWindow a b w).getLast?=some D := by
  unfold padWindow
  rw [List.getLast?_append,List.getLast?_append,h]
  cases a <;> cases b <;> rfl

theorem valleyTimes_singleton (a : DyckStep) : valleyTimes [a] = ∅ := by
  ext t
  rw [mem_valleyTimes]
  simp only [Finset.notMem_empty, iff_false]
  intro h
  have hl := valleyAt_lt_length h
  have hp := h.1
  simp at hl
  omega

@[simp] theorem valleyTimes_nil : valleyTimes [] = ∅ := by
  simp [valleyTimes]

theorem padWindow_valleys {a b : DyckStep} {w : List DyckStep}
    (ha : w.head?=some a) (hb : w.getLast?=some b) :
    (valleyTimes (padWindow a b w)).card = (valleyTimes w).card := by
  unfold padWindow
  rw [valleyTimes_append_card (padFirst a++w) (padLast b),
    valleyTimes_append_card (padFirst a) w]
  cases a <;> cases b <;>
    simp [padFirst,padLast,boundaryValley,ha,hb,valleyTimes_singleton]

theorem padWindow_counts (a b : DyckStep) (w : List DyckStep) :
    (padWindow a b w).count U = w.count U + if a=D then 1 else 0 := by
  cases a <;> cases b <;> simp [padWindow,padFirst,padLast,List.count_append]

theorem padWindow_counts_D (a b : DyckStep) (w : List DyckStep) :
    (padWindow a b w).count D = w.count D + if b=U then 1 else 0 := by
  cases a <;> cases b <;> simp [padWindow,padFirst,padLast,List.count_append]

end Pantone
