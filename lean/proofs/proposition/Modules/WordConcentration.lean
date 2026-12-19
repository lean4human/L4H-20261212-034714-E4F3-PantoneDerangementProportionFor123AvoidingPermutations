import Modules.FiniteRestriction
import Modules.ValleyCount

open DyckStep MeasureTheory
open scoped Classical BigOperators

namespace Pantone

local instance : Fintype DyckStep := ⟨{U,D},by intro a;cases a <;> simp⟩
local instance : MeasurableSpace DyckStep := ⊤
local instance : MeasurableSingletonClass DyckStep := ⟨by intro a; trivial⟩
local instance : Nonempty DyckStep := ⟨U⟩

theorem dyckStep_fintype_card : Fintype.card DyckStep=2 := by decide

noncomputable def signCount {M : ℕ} (w : Fin M→DyckStep) : ℕ :=
  (Finset.univ.filter (fun i => w i=U)).card

theorem signCount_word {M : ℕ} (w : Fin M→DyckStep) :
    signCount w=(List.ofFn w).count U := by
  induction M with
  | zero => simp [signCount]
  | succ M ih =>
    unfold signCount
    rw [List.ofFn_succ,Finset.card_eq_sum_ones,Finset.sum_filter,Fin.sum_univ_succ]
    have he := ih (fun i : Fin M => w i.succ)
    unfold signCount at he
    rw [Finset.card_eq_sum_ones,Finset.sum_filter] at he
    rw [he]
    by_cases hw : w 0=U <;> simp [hw,Nat.add_comm]

theorem signCount_tail (M : ℕ) (t : ℝ) (ht : 0≤t) :
    finiteProb (fun w : Fin M→DyckStep =>
      t≤|(signCount w:ℝ)-(M:ℝ)/2|) ≤ 2*Real.exp (-2*t^2/M) := by
  have h := finite_hoeffding (α:=DyckStep) {U} M t ht
  have hcard : (Finset.univ.filter (fun x : DyckStep => x=U)).card=1 := by
    have he : Finset.univ.filter (fun x : DyckStep => x=U)={U} := by ext x; simp
    rw [he,Finset.card_singleton]
  dsimp at h
  simp only [Set.mem_singleton_iff] at h
  rw [hcard,dyckStep_fintype_card] at h
  rw [finiteProb_filter]
  unfold signCount
  simpa [div_eq_mul_inv,mul_assoc] using h

def pairCoordinates (M a r : ℕ) (h : a+2*r≤M) :
    Fin r × Fin 2 → Fin M :=
  fun p => ⟨a+2*p.1.val+p.2.val,by have := p.1.isLt; have := p.2.isLt; omega⟩

theorem pairCoordinates_injective (M a r : ℕ) (h : a+2*r≤M) :
    Function.Injective (pairCoordinates M a r h) := by
  intro p q he
  have hv := congrArg Fin.val he
  change a+2*p.1.val+p.2.val=a+2*q.1.val+q.2.val at hv
  have hp := p.2.isLt
  have hq := q.2.isLt
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

def pairSuccess (p : Fin 2→DyckStep) : Prop := p 0=D ∧ p 1=U

theorem pairSuccess_card :
    (Finset.univ.filter pairSuccess).card=1 := by
  let f : Fin 2→DyckStep := fun i => if i=0 then D else U
  have he : Finset.univ.filter pairSuccess={f} := by
    ext g
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · intro hg
      funext i
      fin_cases i
      · exact hg.1
      · exact hg.2
    · intro h
      subst g
      simp [f,pairSuccess]
  rw [he,Finset.card_singleton]

noncomputable def pairValleyCount {M : ℕ} (a r : ℕ) (h : a+2*r≤M) (w : Fin M→DyckStep) : ℕ :=
  (Finset.univ.filter (fun i : Fin r => pairSuccess (fun j => w (pairCoordinates M a r h (i,j))))).card

theorem pairValley_tail (M a r : ℕ) (h : a+2*r≤M) (t : ℝ) (ht : 0≤t) :
    finiteProb (fun w : Fin M→DyckStep =>
      t≤|(pairValleyCount a r h w:ℝ)-(r:ℝ)/4|) ≤ 2*Real.exp (-2*t^2/r) := by
  let P := fun w : Fin r→Fin 2→DyckStep =>
    t≤|((Finset.univ.filter (fun i => pairSuccess (w i))).card:ℝ)-(r:ℝ)/4|
  have he := finiteProb_pairs r (pairCoordinates M a r h) (pairCoordinates_injective M a r h) P
  change finiteProb (fun w : Fin M→DyckStep =>
    t≤|(pairValleyCount a r h w:ℝ)-(r:ℝ)/4|)=finiteProb P at he
  rw [he,finiteProb_filter]
  have htail := finite_hoeffding (α:=Fin 2→DyckStep) {p | pairSuccess p} r t ht
  dsimp at htail
  rw [pairSuccess_card,Fintype.card_fun,dyckStep_fintype_card,Fintype.card_fin] at htail
  norm_num at htail
  simpa [P,div_eq_mul_inv,mul_assoc] using htail


end Pantone
