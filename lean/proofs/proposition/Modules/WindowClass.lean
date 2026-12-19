import Modules.WindowPadding

open DyckStep

namespace Pantone

abbrev windowWordClass (a b : DyckStep) (u d v : ℕ) :=
  {z : List DyckStep // z.count U=u ∧ z.count D=d ∧
    (valleyTimes (a::z++[b])).card=v}

abbrev dyckWindowClass (n : ℕ) (l r : List DyckStep) (a b : DyckStep) (u d v : ℕ) :=
  {w : DyckN n // ∃ z : windowWordClass a b u d v,
    w.1.toList=(l++[a])++z.1++(b::r)}

noncomputable def windowClassEquiv {n : ℕ} (w : DyckN n)
    (l r : List DyckStep) (a b : DyckStep) (u d v : ℕ)
    (z : windowWordClass a b u d v)
    (hw : w.1.toList=(l++[a])++z.1++(b::r))
    (hh : (l++[a]).count D + z.1.length ≤ (l++[a]).count U) :
    windowWordClass a b u d v ≃ dyckWindowClass n l r a b u d v := by
  let f : windowWordClass a b u d v → dyckWindowClass n l r a b u d v :=
    fun z' => by
      have hu : z.1.count U=z'.1.count U := z.2.1.trans z'.2.1.symm
      have hd : z.1.count D=z'.1.count D := z.2.2.1.trans z'.2.2.1.symm
      have hl := window_length_eq hu hd
      refine ⟨windowReplace w (l++[a]) z.1 z'.1 (b::r) hw hu hd (by omega),
        ⟨z',rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro z₁ z₂ h
    apply Subtype.ext
    have he := congrArg (fun w : dyckWindowClass n l r a b u d v =>
      w.1.1.toList) h
    change (l++[a])++z₁.1++(b::r) = (l++[a])++z₂.1++(b::r) at he
    rw [List.append_left_inj,List.append_right_inj] at he
    exact he
  · intro w'
    obtain ⟨z',hz'⟩ := w'.2
    refine ⟨z',?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply DyckWord.ext
    exact hz'.symm

theorem window_extended_valley_iff (l z r : List DyckStep) (a b : DyckStep)
    (n : ℕ) (h : l.length=n-2) (hn : 2≤n) (hz : 2≤z.length) :
    ValleyAt ((l++[a])++z++(b::r)) n ↔ ValleyAt (a::z++[b]) 2 := by
  rw [show (l++[a])++z++(b::r)=l++((a::z++[b])++r) by simp [List.append_assoc]]
  have hlt : l.length<n := by omega
  rw [valleyAt_append_right l _ n hlt,show n-l.length=2 by omega,
    valleyAt_append_left _ r 2 (by simp; omega)]

theorem dyckWindow_lowerAnti {n : ℕ} (hn : 0<n)
    (l r : List DyckStep) (a b : DyckStep) (u d v : ℕ)
    (w w' : dyckWindowClass n l r a b u d v)
    (hp : (l++[a]).length=n-1)
    (hh : (l++[a]).count D+2*(u+d)+3 ≤ (l++[a]).count U)
    (i : Fin n) (hi : i.rev ≤ i) :
    ((BJSData.dyckEquiv n).symm w.1).toPerm i=i.rev ↔
      ((BJSData.dyckEquiv n).symm w'.1).toPerm i=i.rev := by
  obtain ⟨z,hz⟩ := w.2
  obtain ⟨z',hz'⟩ := w'.2
  let x := (BJSData.dyckEquiv n).symm w.1
  let y := (BJSData.dyckEquiv n).symm w'.1
  have hx : (BJSData.dyckEquiv n x).1.toList=(l++[a])++z.1++(b::r) := by
    simp [x,hz]
  have hy : (BJSData.dyckEquiv n y).1.toList=(l++[a])++z'.1++(b::r) := by
    simp [y,hz']
  have hl : z.1.length=u+d := by
    rw [← count_length z.1,z.2.1,z.2.2.1]
  apply window_extended_anti_invariant hn x y l z.1 z'.1 r a b hx hy hp
    (z.2.1.trans z'.2.1.symm) (z.2.2.1.trans z'.2.2.1.symm)
    (by rwa [hl]) (z.2.2.2.trans z'.2.2.2.symm) i hi


end Pantone
