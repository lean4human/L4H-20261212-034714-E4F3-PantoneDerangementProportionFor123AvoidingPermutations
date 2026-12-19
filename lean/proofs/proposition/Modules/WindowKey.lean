import Modules.WindowError
import Modules.DyckTails

open DyckStep
open scoped Classical

namespace Pantone

structure WindowKey where
  left : List DyckStep
  right : List DyckStep
  first : DyckStep
  last : DyckStep
  up : ℕ
  down : ℕ
  valleys : ℕ
  deriving DecidableEq

def interiorWord (e : List DyckStep) := e.tail.dropLast

noncomputable def makeWindowKey {n : ℕ} (L : ℕ) (w : DyckN n) : WindowKey :=
  let e := extendedList w (n-2) (L+2)
  let z := interiorWord e
  ⟨w.1.toList.take (n-2),w.1.toList.drop (n+L),
    e.headD U,e.getLastD U,z.count U,z.count D,(valleyTimes e).card⟩

theorem extendedList_length {n : ℕ} (L : ℕ) (w : DyckN n)
    (hn : 2≤n) (hL : L≤n) :
    (extendedList w (n-2) (L+2)).length=L+2 := by
  rw [List.length_take,List.length_drop,dyckN_length,min_eq_left (by omega)]

theorem extendedWord_decomp (e : List DyckStep) (he : 2≤e.length) :
    e = e.headD U :: (interiorWord e ++ [e.getLastD U]) := by
  cases e with
  | nil => simp at he
  | cons a t =>
    have ht : t≠[] := by
      intro h
      simp [h] at he
    change a::t=a::(t.dropLast++[(a::t).getLastD U])
    have hlast : (a::t).getLastD U=t.getLast ht := by
      rw [List.getLastD_eq_getLast?,List.getLast?_cons_of_ne_nil ht,List.getLast?_eq_some_getLast ht]
      rfl
    rw [hlast,List.dropLast_concat_getLast ht]

theorem makeWindowKey_decomp {n : ℕ} (L : ℕ) (w : DyckN n)
    (hn : 2≤n) (hL : L≤n) :
    let key := makeWindowKey L w
    let z := interiorWord (extendedList w (n-2) (L+2))
    w.1.toList=(key.left++[key.first])++z++(key.last::key.right) ∧
      key.left.length=n-2 ∧ z.length=L ∧
      z.count U=key.up ∧ z.count D=key.down ∧
      (valleyTimes (key.first::z++[key.last])).card=key.valleys := by
  dsimp
  let e := extendedList w (n-2) (L+2)
  have he : e.length=L+2 := extendedList_length L w hn hL
  have hesplit := extendedWord_decomp e (by omega)
  have hall : w.1.toList=w.1.toList.take (n-2)++e++w.1.toList.drop (n+L) := by
    rw [show n+L=(n-2)+(L+2) by omega,←List.drop_drop]
    rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
  have hlen : (interiorWord e).length=L := by
    unfold interiorWord
    rw [List.length_dropLast,List.length_tail,he]
    omega
  refine ⟨?_,?_,hlen,rfl,rfl,?_⟩
  · change w.1.toList=(w.1.toList.take (n-2)++[e.headD U])++interiorWord e++
      (e.getLastD U::w.1.toList.drop (n+L))
    calc
      _ = w.1.toList.take (n-2)++e++w.1.toList.drop (n+L) := hall
      _ = _ := by
        have hh := congrArg (fun e' => w.1.toList.take (n-2)++e'++w.1.toList.drop (n+L)) hesplit
        simpa [List.append_assoc] using hh
  · change (w.1.toList.take (n-2)).length=n-2
    rw [List.length_take,dyckN_length,min_eq_left (by omega)]
  · change (valleyTimes (e.headD U::interiorWord e++[e.getLastD U])).card=(valleyTimes e).card
    exact congrArg (fun w => (valleyTimes w).card) hesplit.symm

theorem makeWindowKey_of_decomp {n : ℕ} (L : ℕ) (w : DyckN n)
    (l z r : List DyckStep) (a b : DyckStep)
    (hn : 2≤n) (hl : l.length=n-2) (hz : z.length=L)
    (hw : w.1.toList=(l++[a])++z++(b::r)) :
    makeWindowKey L w =
      ⟨l,r,a,b,z.count U,z.count D,(valleyTimes (a::z++[b])).card⟩ := by
  have hw' : w.1.toList=l++((a::z++[b])++r) := by simpa [List.append_assoc] using hw
  have hE : extendedList w (n-2) (L+2)=a::z++[b] := by
    unfold extendedList
    rw [hw',←hl,List.drop_append_length]
    have hlen : (a::z++[b]).length=L+2 := by simp [hz]
    rw [←hlen,List.take_append_length]
  have hleft : w.1.toList.take (n-2)=l := by rw [hw',←hl,List.take_append_length]
  have hright : w.1.toList.drop (n+L)=r := by
    rw [hw',show n+L=l.length+(a::z++[b]).length by simp [hl,hz];omega,
      ←List.drop_drop,List.drop_append_length,List.drop_append_length]
  unfold makeWindowKey
  simp only [hE,hleft,hright]
  have hlast : (a::z++[b]).getLastD U=b := by
    change (([a]++z)++[b]).getLastD U=b
    rw [List.getLastD_eq_getLast?,List.getLast?_append (l:=[a]++z) (l':=[b])]
    rfl
  have hint : interiorWord (a::z++[b])=z := by simp [interiorWord]
  rw [hlast,hint]
  rfl

theorem window_key_fiber_iff {n : ℕ} (L : ℕ) (w : DyckN n) (key : WindowKey)
    (hn : 2≤n) (hL : L≤n)
    (hleft : key.left.length=n-2) (hlen : key.up+key.down=L) :
    makeWindowKey L w=key ↔
      ∃ z : windowWordClass key.first key.last key.up key.down key.valleys,
        w.1.toList=(key.left++[key.first])++z.1++(key.last::key.right) := by
  constructor
  · intro he
    have h := makeWindowKey_decomp L w hn hL
    dsimp at h
    rw [he] at h
    exact ⟨⟨interiorWord (extendedList w (n-2) (L+2)),h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩,h.1⟩
  · rintro ⟨z,hz⟩
    have hlen' : z.1.length=L := by rw [←count_length z.1,z.2.1,z.2.2.1,hlen]
    rw [makeWindowKey_of_decomp L w _ z.1 _ _ _ hn hleft hlen' hz,
      z.2.1,z.2.2.1,z.2.2.2]


end Pantone

namespace Pantone

theorem extendedU_word (a b : DyckStep) (z : List DyckStep) :
    (a::z++[b]).count U = extendedU a b (z.count U) := by
  cases a <;> cases b <;> simp [extendedU,List.count_append]

theorem makeWindowKey_stats {n : ℕ} (L : ℕ) (w : DyckN n) (hn : 2≤n) (hL : L≤n) :
    let k := makeWindowKey L w
    k.left.length=n-2 ∧ k.up+k.down=L ∧
      (extendedList w (n-2) (L+2)).count U=extendedU k.first k.last k.up ∧
      (valleyTimes (extendedList w (n-2) (L+2))).card=k.valleys := by
  dsimp
  have h := makeWindowKey_decomp L w hn hL
  dsimp at h
  refine ⟨h.2.1,?_,?_,rfl⟩
  · rw [←h.2.2.2.1,←h.2.2.2.2.1,count_length,h.2.2.1]
  · let e := extendedList w (n-2) (L+2)
    have he : e.length=L+2 := extendedList_length L w hn hL
    have hesplit := extendedWord_decomp e (by omega)
    have hcount := congrArg (List.count U) hesplit
    exact hcount.trans (extendedU_word (e.headD U) (e.getLastD U) (interiorWord e))

def GoodWindowKey (A : ℝ) (L : ℕ) (k : WindowKey) : Prop :=
  k.left.count D+4*(L+2)<k.left.count U ∧
    |(extendedU k.first k.last k.up:ℝ)-((L:ℝ)+2)/2|<A^3 ∧
    |(k.valleys:ℝ)-((L:ℝ)+1)/4|<A^3

theorem goodWindow_key_iff {n : ℕ} (L : ℕ) (A : ℝ) (w : DyckN n)
    (hn : 2≤n) (hL : L≤n) :
    GoodWindowKey A L (makeWindowKey L w) ↔
      4*(L+2)<heightAt w (n-2) ∧ ¬BadExtended A (L+2) (extendedList w (n-2) (L+2)) := by
  have h := makeWindowKey_stats L w hn hL
  dsimp at h
  unfold GoodWindowKey BadExtended heightAt
  rw [←h.2.2.1,←h.2.2.2]
  push_cast
  push Not
  change ((w.1.toList.take (n-2)).count D+4*(L+2)<(w.1.toList.take (n-2)).count U ∧ _) ↔ _
  have hf : (w.1.toList.take (n-2)).count D+4*(L+2)<(w.1.toList.take (n-2)).count U ↔
      4*(L+2)<(w.1.toList.take (n-2)).count U-(w.1.toList.take (n-2)).count D := by omega
  rw [hf]
  have hv : ((L:ℝ)+2-1)/4=((L:ℝ)+1)/4 := by ring
  rw [hv]

theorem goodWindow_high (A : ℝ) (L : ℕ) (k : WindowKey) (h : GoodWindowKey A L k) :
    (k.left++[k.first]).count D+2*L+3≤(k.left++[k.first]).count U := by
  have hh := h.1
  cases ha : k.first <;> simp [List.count_append] <;> omega

theorem goodWindow_parameters (A : ℝ) (L : ℕ) (k : WindowKey)
    (hA : 16≤A) (hL : (L:ℝ)=A^4) (hlen : k.up+k.down=L)
    (h : GoodWindowKey A L k) :
    0<k.up ∧ 2<k.down ∧ 1<k.valleys := by
  have hA4 : (16:ℝ)^4≤A^4 := by gcongr
  have hA3 : 16≤A^3 := by
    have h' : (16:ℝ)^3≤A^3 := by gcongr
    linarith
  have hA43 : 16*A^3≤A^4 := by
    nlinarith [mul_nonneg (show 0≤A-16 by linarith) (show 0≤A^3 by positivity)]
  have hsum : (extendedU k.first k.last k.up:ℝ)+
      (extendedD k.first k.last k.down:ℝ)=(L:ℝ)+2 := by
    have hh := extended_counts_sum k.first k.last k.up k.down
    rw [hlen] at hh
    exact_mod_cast hh
  have hu := abs_lt.mp h.2.1
  have hv := abs_lt.mp h.2.2
  have hup : (extendedU k.first k.last k.up:ℝ)>3 := by linarith
  have hdown : (extendedD k.first k.last k.down:ℝ)>5 := by linarith
  have hval : (k.valleys:ℝ)>1 := by linarith
  have hu' : 3<extendedU k.first k.last k.up := by exact_mod_cast hup
  have hd' : 5<extendedD k.first k.last k.down := by exact_mod_cast hdown
  have hv' : 1<k.valleys := by exact_mod_cast hval
  unfold extendedU at hu'
  unfold extendedD at hd'
  have h1 : (if k.first=U then 1 else 0:ℕ)≤1 := by split <;> omega
  have h2 : (if k.last=U then 1 else 0:ℕ)≤1 := by split <;> omega
  have h3 : (if k.first=D then 1 else 0:ℕ)≤1 := by split <;> omega
  have h4 : (if k.last=D then 1 else 0:ℕ)≤1 := by split <;> omega
  omega

end Pantone
