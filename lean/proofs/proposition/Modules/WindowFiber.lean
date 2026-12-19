import Modules.WindowKey
import Modules.FiberError

open DyckStep
open scoped Classical

namespace Pantone

def UpperEvent {n : ℕ} (w : DyckN n) : Prop := ValleyAt w.1.toList n

def LowerEvent {n : ℕ} (w : DyckN n) : Prop :=
  ∃ i : Fin n, i.rev ≤ i ∧ ((BJSData.dyckEquiv n).symm w).toPerm i=i.rev

abbrev KeyFiber (n L : ℕ) (k : WindowKey) := {w : DyckN n // makeWindowKey L w=k}

noncomputable def wordFiberEquiv {n : ℕ} (L : ℕ) (k : WindowKey)
    (hn : 2≤n) (hL : L≤n) (w : KeyFiber n L k)
    (hhigh : (k.left++[k.first]).count D+L≤(k.left++[k.first]).count U) :
    windowWordClass k.first k.last k.up k.down k.valleys ≃ KeyFiber n L k := by
  have hstat := makeWindowKey_stats L w.1 hn hL
  dsimp at hstat
  rw [w.2] at hstat
  have he := window_key_fiber_iff L w.1 k hn hL hstat.1 hstat.2.1
  let z := Classical.choose (he.mp w.2)
  have hz := Classical.choose_spec (he.mp w.2)
  let e := windowClassEquiv w.1 k.left k.right k.first k.last k.up k.down k.valleys
    z hz (by rw [←count_length z.1,z.2.1,z.2.2.1,hstat.2.1]; exact hhigh)
  let f : KeyFiber n L k ≃ dyckWindowClass n k.left k.right k.first k.last k.up k.down k.valleys :=
    Equiv.subtypeEquivRight (fun q => window_key_fiber_iff L q k hn hL hstat.1 hstat.2.1)
  exact e.trans f.symm

theorem wordFiberEquiv_word {n : ℕ} (L : ℕ) (k : WindowKey)
    (hn : 2≤n) (hL : L≤n) (w : KeyFiber n L k)
    (hhigh : (k.left++[k.first]).count D+L≤(k.left++[k.first]).count U)
    (z : windowWordClass k.first k.last k.up k.down k.valleys) :
    ((wordFiberEquiv L k hn hL w hhigh) z).1.1.toList =
      (k.left++[k.first])++z.1++(k.last::k.right) := by
  unfold wordFiberEquiv
  rfl

theorem lowerEvent_const {n L : ℕ} (k : WindowKey)
    (hn : 2≤n) (hL : L≤n) (w w' : KeyFiber n L k)
    (hh : (k.left++[k.first]).count D+2*L+3≤(k.left++[k.first]).count U) :
    LowerEvent w.1 ↔ LowerEvent w'.1 := by
  have hs := makeWindowKey_stats L w.1 hn hL
  dsimp at hs
  rw [w.2] at hs
  let x : dyckWindowClass n k.left k.right k.first k.last k.up k.down k.valleys :=
    ⟨w.1,(window_key_fiber_iff L w.1 k hn hL hs.1 hs.2.1).mp w.2⟩
  let y : dyckWindowClass n k.left k.right k.first k.last k.up k.down k.valleys :=
    ⟨w'.1,(window_key_fiber_iff L w'.1 k hn hL hs.1 hs.2.1).mp w'.2⟩
  have hp : (k.left++[k.first]).length=n-1 := by simp [hs.1]; omega
  have hc : (k.left++[k.first]).count D+2*(k.up+k.down)+3≤(k.left++[k.first]).count U := by
    rwa [hs.2.1]
  unfold LowerEvent
  constructor
  · rintro ⟨i,hi,he⟩
    exact ⟨i,hi,(dyckWindow_lowerAnti (by omega) k.left k.right k.first k.last k.up k.down k.valleys
      x y hp hc i hi).mp he⟩
  · rintro ⟨i,hi,he⟩
    exact ⟨i,hi,(dyckWindow_lowerAnti (by omega) k.left k.right k.first k.last k.up k.down k.valleys
      x y hp hc i hi).mpr he⟩

theorem goodFiber_ratio {n L : ℕ} (k : WindowKey) (A : ℝ)
    (hn : 2≤n) (hL : L≤n) (hA : 16≤A) (hLA : (L:ℝ)=A^4)
    (w : KeyFiber n L k) (hg : GoodWindowKey A L k) :
    |(Nat.card {q : KeyFiber n L k // UpperEvent q.1}:ℝ)/
      (Nat.card (KeyFiber n L k):ℝ)-1/4|≤16/A := by
  have hs := makeWindowKey_stats L w.1 hn hL
  dsimp at hs
  rw [w.2] at hs
  have hh := goodWindow_high A L k hg
  have hhigh : (k.left++[k.first]).count D+L≤(k.left++[k.first]).count U := by omega
  let e := wordFiberEquiv L k hn hL w hhigh
  have hpar := goodWindow_parameters A L k hA hLA hs.2.1 hg
  have hlen : 2≤L := by omega
  have he (z : windowWordClass k.first k.last k.up k.down k.valleys) :
      ValleyAt (k.first::z.1++[k.last]) 2 ↔ UpperEvent (e z).1 := by
    unfold UpperEvent
    rw [wordFiberEquiv_word L k hn hL w hhigh z]
    have hlen' : z.1.length=L := by rw [←count_length z.1,z.2.1,z.2.2.1,hs.2.1]
    exact (window_extended_valley_iff k.left z.1 k.right k.first k.last n hs.1 hn (by omega)).symm
  rw [←Nat.card_congr e,←Nat.card_congr (e.subtypeEquiv he)]
  have hM : (k.up:ℝ)+k.down+2=A^4+2 := by
    have h : (k.up:ℝ)+k.down=L := by exact_mod_cast hs.2.1
    linarith
  have hM' : (k.up:ℝ)+k.down=(L:ℝ) := by exact_mod_cast hs.2.1
  apply windowRatio_error k.first k.last k.up k.down k.valleys A hA hM hpar.1 hpar.2.1 hpar.2.2
  · rw [hM']
    exact hg.2.1.le
  · rw [hM',show ((L:ℝ)+2-1)/4=((L:ℝ)+1)/4 by ring]
    exact hg.2.2.le


end Pantone
