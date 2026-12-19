import Modules.BJSData
import Modules.ValleyRuns

namespace Pantone

namespace BJSData

def upCoord {n : ℕ} (x : BJSData n) (k : ℕ) : ℕ :=
  if k=0 then 0 else if h : k ≤ x.positions.card then
    if hpos : 0 < k then (x.images.orderEmbOfFin x.card_eq.symm ⟨k-1,by omega⟩).val else 0
  else n

def downCoord {n : ℕ} (x : BJSData n) (k : ℕ) : ℕ :=
  if k=0 then 0 else if h : k ≤ x.positions.card then
    if hpos : 0 < k then (x.positions.orderEmbOfFin rfl ⟨k-1,by omega⟩).val+1 else 0
  else n

theorem upCoord_inside {n : ℕ} (x : BJSData n) {k : ℕ}
    (hk : 0<k) (hkr : k≤x.positions.card) :
    x.upCoord k = (x.images.orderEmbOfFin x.card_eq.symm ⟨k-1,by omega⟩).val := by
  simp [upCoord,ne_of_gt hk,hkr,hk]

theorem downCoord_inside {n : ℕ} (x : BJSData n) {k : ℕ}
    (hk : 0<k) (hkr : k≤x.positions.card) :
    x.downCoord k = (x.positions.orderEmbOfFin rfl ⟨k-1,by omega⟩).val+1 := by
  simp [downCoord,ne_of_gt hk,hkr,hk]

theorem coord_bounds {n : ℕ} (x : BJSData n) {k : ℕ}
    (hk : 0<k) (hkr : k≤x.positions.card) :
    0 < x.downCoord k ∧ x.downCoord k ≤ x.upCoord k ∧ x.upCoord k < n := by
  rw [upCoord_inside x hk hkr,downCoord_inside x hk hkr]
  have h := x.ordered ⟨k-1,by omega⟩
  have he := (x.images.orderEmbOfFin x.card_eq.symm ⟨k-1,by omega⟩).isLt
  change (x.positions.orderEmbOfFin rfl ⟨k-1,by omega⟩).val <
    (x.images.orderEmbOfFin x.card_eq.symm ⟨k-1,by omega⟩).val at h
  omega

theorem coords_down_le_up {n : ℕ} (x : BJSData n) (k : ℕ) :
    x.downCoord k ≤ x.upCoord k := by
  by_cases h : k=0
  · simp [upCoord,downCoord,h]
  · by_cases hk : k≤x.positions.card
    · exact (x.coord_bounds (by omega) hk).2.1
    · simp [upCoord,downCoord,h,hk]

theorem coords_strict {n : ℕ} (hn : 0<n) (x : BJSData n) {k l : ℕ}
    (hkl : k<l) (hl : l≤x.positions.card+1) :
    x.upCoord k < x.upCoord l ∧ x.downCoord k < x.downCoord l := by
  by_cases hk : k=0
  · subst k
    have hl0 : 0<l := hkl
    by_cases hli : l≤x.positions.card
    · have h := x.coord_bounds hl0 hli
      change 0 < x.upCoord l ∧ 0 < x.downCoord l
      omega
    · simp [upCoord,downCoord,ne_of_gt hl0,hli,hn]
  · have hk0 : 0<k := by omega
    have hki : k≤x.positions.card := by omega
    have hl0 : 0<l := by omega
    by_cases hli : l≤x.positions.card
    · rw [upCoord_inside x hk0 hki,upCoord_inside x hl0 hli,
        downCoord_inside x hk0 hki,downCoord_inside x hl0 hli]
      have hi : (⟨k-1,by omega⟩ : Fin x.positions.card) < ⟨l-1,by omega⟩ := by
        change k-1<l-1
        omega
      have hu := (x.images.orderEmbOfFin x.card_eq.symm).strictMono hi
      have hd := (x.positions.orderEmbOfFin rfl).strictMono hi
      exact ⟨hu,Nat.add_lt_add_right hd 1⟩
    · have h := x.coord_bounds hk0 hki
      simp only [upCoord,downCoord,ne_of_gt hl0,hli]
      change x.upCoord k<n ∧ x.downCoord k<n
      omega

def toRuns {n : ℕ} (x : BJSData n) : List Run :=
  if n=0 then [] else List.ofFn (fun i : Fin (x.positions.card+1) =>
    (x.upCoord (i.val+1)-x.upCoord i.val, x.downCoord (i.val+1)-x.downCoord i.val))

theorem toRuns_length {n : ℕ} (hn : 0<n) (x : BJSData n) :
    (x.toRuns).length=x.positions.card+1 := by simp [toRuns,ne_of_gt hn]

theorem toRuns_getElem {n : ℕ} (hn : 0<n) (x : BJSData n) {k : ℕ}
    (hk : k<x.toRuns.length) :
    x.toRuns[k] =
      (x.upCoord (k+1)-x.upCoord k,x.downCoord (k+1)-x.downCoord k) := by
  simp only [toRuns,ne_of_gt hn,ite_false,List.getElem_ofFn]

theorem upSum_take_succ (l : List Run) (k : ℕ) (hk : k<l.length) :
    upSum (l.take (k+1)) = upSum (l.take k) + l[k].1 := by
  rw [List.take_succ_eq_append_getElem hk]
  simp only [upSum,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]

theorem downSum_take_succ (l : List Run) (k : ℕ) (hk : k<l.length) :
    downSum (l.take (k+1)) = downSum (l.take k) + l[k].2 := by
  rw [List.take_succ_eq_append_getElem hk]
  simp only [downSum,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]

theorem toRuns_partial {n : ℕ} (hn : 0<n) (x : BJSData n) (k : ℕ)
    (hk : k≤x.positions.card+1) :
    upSum (x.toRuns.take k)=x.upCoord k ∧ downSum (x.toRuns.take k)=x.downCoord k := by
  induction k with
  | zero => simp [upSum,downSum,upCoord,downCoord]
  | succ k ih =>
    have h := ih (by omega)
    have hlt : k<x.toRuns.length := by rw [toRuns_length hn]; omega
    have hstr := x.coords_strict hn (show k<k+1 by omega) hk
    rw [upSum_take_succ _ _ hlt,downSum_take_succ _ _ hlt,
      toRuns_getElem hn x hlt,h.1,h.2]
    dsimp
    omega

theorem toRuns_valid {n : ℕ} (x : BJSData n) : ValidRuns n x.toRuns := by
  by_cases hn : n=0
  · simp [toRuns, hn,ValidRuns,PositiveRuns,upSum,downSum,RunBalance]
  · have hn' : 0<n := by omega
    have hlen := x.toRuns_length hn'
    have hp := x.toRuns_partial hn' (x.positions.card+1) le_rfl
    rw [List.take_of_length_le (by omega)] at hp
    have hu : x.upCoord (x.positions.card+1)=n := by simp [upCoord]
    have hd : x.downCoord (x.positions.card+1)=n := by simp [downCoord]
    refine ⟨?_,hp.1.trans hu,hp.2.trans hd,?_⟩
    · intro r hr
      obtain ⟨k,hk,he⟩ := List.mem_iff_getElem.mp hr
      rw [← he,toRuns_getElem hn' x hk]
      have h := x.coords_strict hn' (show k<k+1 by omega) (by omega)
      exact ⟨by dsimp; omega,by dsimp; omega⟩
    · intro k
      by_cases hk : k≤x.positions.card+1
      · have h := x.toRuns_partial hn' k hk
        rw [h.1,h.2]
        simpa using x.coords_down_le_up k
      · rw [List.take_of_length_le (by omega),hp.1,hp.2,hu,hd]

theorem partial_strict {rs : List Run} (hp : PositiveRuns rs) {i j : ℕ}
    (hij : i<j) (hj : j≤rs.length) :
    upSum (rs.take i) < upSum (rs.take j) ∧
      downSum (rs.take i) < downSum (rs.take j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hlt : j<rs.length := by omega
    have hpos := hp rs[j] (List.getElem_mem hlt)
    have hu := upSum_take_succ rs j hlt
    have hd := downSum_take_succ rs j hlt
    by_cases he : i=j
    · subst i
      omega
    · have h := ih (by omega) (by omega)
      omega

theorem valid_partial_bounds {n : ℕ} {rs : List Run} (h : ValidRuns n rs)
    {k : ℕ} (hk : 0<k) (hkl : k<rs.length) :
    0 < downSum (rs.take k) ∧
      downSum (rs.take k) ≤ upSum (rs.take k) ∧ upSum (rs.take k) < n := by
  have hz := partial_strict h.1 (show 0<k from hk) (by omega : k ≤ rs.length)
  have hf := partial_strict h.1 hkl (le_rfl : rs.length ≤ rs.length)
  rw [List.take_zero] at hz
  rw [List.take_length,h.2.1,h.2.2.1] at hf
  have hb := h.2.2.2 k
  have hzd : 0 < downSum (rs.take k) := hz.2
  exact ⟨hzd,by simpa using hb,hf.1⟩

theorem valid_nonempty {n : ℕ} {rs : List Run} (hn : 0<n) (h : ValidRuns n rs) :
    0 < rs.length := by
  by_contra hn'
  have hnil : rs=[] := List.length_eq_zero_iff.mp (by omega)
  have hsum := h.2.1
  simp [hnil,upSum] at hsum
  omega

def posEmb {n : ℕ} (rs : {rs : List Run // ValidRuns n rs}) :
    Fin (rs.1.length-1) ↪o Fin n :=
  OrderEmbedding.ofStrictMono
    (fun k => ⟨downSum (rs.1.take (k.val+1))-1,
      by have h := valid_partial_bounds rs.2 (show 0<k.val+1 by omega) (by have := k.isLt; omega); omega⟩)
    (by intro (i : Fin (rs.1.length-1)) (j : Fin (rs.1.length-1)) hij
        have h := partial_strict rs.2.1 (show i.val+1<j.val+1 by omega)
          (by have := j.isLt; omega : j.val+1≤rs.1.length)
        have hi := valid_partial_bounds rs.2 (k := i.val+1) (by omega) (by have := i.isLt; omega)
        change downSum (rs.1.take (i.val+1))-1 < downSum (rs.1.take (j.val+1))-1
        omega)

def imgEmb {n : ℕ} (rs : {rs : List Run // ValidRuns n rs}) :
    Fin (rs.1.length-1) ↪o Fin n :=
  OrderEmbedding.ofStrictMono
    (fun k => ⟨upSum (rs.1.take (k.val+1)),
      (valid_partial_bounds rs.2 (show 0<k.val+1 by omega) (by have := k.isLt; omega)).2.2⟩)
    (by intro (i : Fin (rs.1.length-1)) (j : Fin (rs.1.length-1)) hij
        have h := partial_strict rs.2.1 (show i.val+1<j.val+1 by omega)
          (by have := j.isLt; omega : j.val+1≤rs.1.length)
        exact h.1)

def posSet {n : ℕ} (rs : {rs : List Run // ValidRuns n rs}) : Finset (Fin n) :=
  Finset.univ.map (posEmb rs).toEmbedding

def imgSet {n : ℕ} (rs : {rs : List Run // ValidRuns n rs}) : Finset (Fin n) :=
  Finset.univ.map (imgEmb rs).toEmbedding

theorem posSet_card {n : ℕ} (rs : {rs : List Run // ValidRuns n rs}) :
    (posSet rs).card=rs.1.length-1 := by simp [posSet]
theorem imgSet_card {n : ℕ} (rs : {rs : List Run // ValidRuns n rs}) :
    (imgSet rs).card=rs.1.length-1 := by simp [imgSet]

theorem posEmb_eq {n : ℕ} (rs : {rs : List Run // ValidRuns n rs}) :
    (posEmb rs : Fin _ → Fin n) = (posSet rs).orderEmbOfFin (posSet_card rs) :=
  Finset.orderEmbOfFin_unique (posSet_card rs)
    (fun i => Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩) (posEmb rs).strictMono

theorem imgEmb_eq {n : ℕ} (rs : {rs : List Run // ValidRuns n rs}) :
    (imgEmb rs : Fin _ → Fin n) = (imgSet rs).orderEmbOfFin (imgSet_card rs) :=
  Finset.orderEmbOfFin_unique (imgSet_card rs)
    (fun i => Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩) (imgEmb rs).strictMono

def fromRuns {n : ℕ} (rs : {rs : List Run // ValidRuns n rs}) : BJSData n := by
  refine ⟨posSet rs,imgSet rs,(posSet_card rs).trans (imgSet_card rs).symm,?_⟩
  intro i
  let k : Fin (rs.1.length-1) := ⟨i.val,by rw [←posSet_card rs]; exact i.isLt⟩
  have hp := congrFun (posEmb_eq rs) k
  have hi := congrFun (imgEmb_eq rs) k
  change posEmb rs k = _ at hp
  change imgEmb rs k = _ at hi
  have hp' : posEmb rs k = (posSet rs).orderEmbOfFin rfl i := by
    rw [hp]
    simp only [Finset.orderEmbOfFin_apply]
    rfl
  have hi' : imgEmb rs k = (imgSet rs).orderEmbOfFin ((posSet_card rs).trans (imgSet_card rs).symm).symm i := by
    rw [hi]
    simp only [Finset.orderEmbOfFin_apply]
    rfl
  rw [←hp',←hi']
  have hb := valid_partial_bounds rs.2 (show 0<k.val+1 by omega) (by have := k.isLt; omega)
  change downSum (rs.1.take (k.val+1))-1 < upSum (rs.1.take (k.val+1))
  omega

theorem fromRuns_card {n : ℕ} (rs : {rs : List Run // ValidRuns n rs}) :
    (fromRuns rs).positions.card = rs.1.length-1 := posSet_card rs

theorem fromRuns_partial {n : ℕ} (hn : 0<n)
    (rs : {rs : List Run // ValidRuns n rs}) {k : ℕ} (hk : k≤rs.1.length) :
    (fromRuns rs).upCoord k = upSum (rs.1.take k) ∧
      (fromRuns rs).downCoord k = downSum (rs.1.take k) := by
  by_cases hk0 : k=0
  · subst k
    simp [upCoord,downCoord,upSum,downSum]
  · by_cases hkl : k=rs.1.length
    · have hkr : ¬k ≤ (fromRuns rs).positions.card := by
        rw [fromRuns_card]
        have h := valid_nonempty hn rs.2
        omega
      simp [upCoord,downCoord,hk0,hkr]
      rw [hkl,List.take_length,rs.2.2.1,rs.2.2.2.1]
      exact ⟨rfl,rfl⟩
    · have hkr : k ≤ (fromRuns rs).positions.card := by rw [fromRuns_card]; omega
      rw [upCoord_inside _ (by omega) hkr,downCoord_inside _ (by omega) hkr]
      let i : Fin (rs.1.length-1) := ⟨k-1,by omega⟩
      have hi := congrFun (imgEmb_eq rs) i
      have hp := congrFun (posEmb_eq rs) i
      change imgEmb rs i = _ at hi
      change posEmb rs i = _ at hp
      have hi' : imgEmb rs i =
          (fromRuns rs).images.orderEmbOfFin (fromRuns rs).card_eq.symm ⟨k-1,by omega⟩ := by
        rw [hi]
        simp only [Finset.orderEmbOfFin_apply]
        rfl
      have hp' : posEmb rs i =
          (fromRuns rs).positions.orderEmbOfFin rfl ⟨k-1,by omega⟩ := by
        rw [hp]
        simp only [Finset.orderEmbOfFin_apply]
        rfl
      rw [←hi',←hp']
      have hb := valid_partial_bounds rs.2 (show 0<k by omega) (show k<rs.1.length by omega)
      change upSum (rs.1.take (k-1+1)) = upSum (rs.1.take k) ∧
        downSum (rs.1.take (k-1+1))-1+1 = downSum (rs.1.take k)
      rw [show k-1+1=k by omega]
      omega

theorem toRuns_fromRuns {n : ℕ} (rs : {rs : List Run // ValidRuns n rs}) :
    (fromRuns rs).toRuns = rs.1 := by
  by_cases hn : n=0
  · have hnil : rs.1=[] := by
      by_contra h
      have hl : 0<rs.1.length := List.length_pos_of_ne_nil h
      have hp := partial_strict rs.2.1 hl (le_rfl : rs.1.length ≤ rs.1.length)
      rw [List.take_zero,List.take_length,rs.2.2.1] at hp
      omega
    simp [hn,hnil,toRuns]
  · have hn' : 0<n := by omega
    have hlen := valid_nonempty hn' rs.2
    apply List.ext_getElem
    · rw [toRuns_length hn',fromRuns_card]
      omega
    · intro k hkr hks
      rw [toRuns_getElem hn' _ hkr]
      have h := fromRuns_partial hn' rs (k:=k) (by omega)
      have h' := fromRuns_partial hn' rs (k:=k+1) (by omega)
      rw [h.1,h.2,h'.1,h'.2,upSum_take_succ rs.1 k hks,downSum_take_succ rs.1 k hks]
      simp

theorem fromRuns_toRuns {n : ℕ} (x : BJSData n) :
    fromRuns ⟨x.toRuns,x.toRuns_valid⟩ = x := by
  by_cases hn : n=0
  · subst n
    apply ext' <;> ext i <;> exact Fin.elim0 i
  · have hn' : 0<n := by omega
    let rs : {rs : List Run // ValidRuns n rs} := ⟨x.toRuns,x.toRuns_valid⟩
    let y := fromRuns rs
    have hlen : rs.1.length=x.positions.card+1 := x.toRuns_length hn'
    have hcard : y.positions.card=x.positions.card := by
      rw [fromRuns_card,hlen]
      omega
    have hcoords (k : ℕ) (hk : k≤x.positions.card+1) :
        y.upCoord k=x.upCoord k ∧ y.downCoord k=x.downCoord k := by
      have h := fromRuns_partial hn' rs (by omega : k≤rs.1.length)
      have h' := x.toRuns_partial hn' k hk
      exact ⟨h.1.trans h'.1,h.2.trans h'.2⟩
    have hup (i : Fin x.positions.card) :
        x.images.orderEmbOfFin x.card_eq.symm i =
          y.images.orderEmbOfFin (y.card_eq.symm.trans hcard) i := by
      let k := i.val+1
      have hk : 0<k := by omega
      have hkr : k≤x.positions.card := by have := i.isLt; omega
      have hkr' : k≤y.positions.card := by omega
      have h := (hcoords k (by omega)).1
      rw [upCoord_inside y hk hkr',upCoord_inside x hk hkr] at h
      apply Fin.ext
      simp only [Finset.orderEmbOfFin_apply] at h ⊢
      have hk1 : k-1=i.val := by simp [k]
      simpa only [Fin.getElem_fin,hk1] using h.symm
    have hdown (i : Fin x.positions.card) :
        x.positions.orderEmbOfFin rfl i = y.positions.orderEmbOfFin hcard i := by
      let k := i.val+1
      have hk : 0<k := by omega
      have hkr : k≤x.positions.card := by have := i.isLt; omega
      have hkr' : k≤y.positions.card := by omega
      have h := (hcoords k (by omega)).2
      rw [downCoord_inside y hk hkr',downCoord_inside x hk hkr] at h
      have hh := Nat.add_right_cancel h
      apply Fin.ext
      simp only [Finset.orderEmbOfFin_apply] at hh ⊢
      have hk1 : k-1=i.val := by simp [k]
      simpa only [Fin.getElem_fin,hk1] using hh.symm
    apply ext'
    · change y.positions=x.positions
      calc
        _ = Finset.univ.map (y.positions.orderEmbOfFin hcard).toEmbedding :=
          (Finset.map_orderEmbOfFin_univ y.positions hcard).symm
        _ = Finset.univ.map (x.positions.orderEmbOfFin rfl).toEmbedding := by
          ext i
          simp only [Finset.mem_map,Finset.mem_univ,true_and,RelEmbedding.coe_toEmbedding]
          simp_rw [hdown]
        _ = _ := Finset.map_orderEmbOfFin_univ x.positions rfl
    · change y.images=x.images
      calc
        _ = Finset.univ.map (y.images.orderEmbOfFin (y.card_eq.symm.trans hcard)).toEmbedding :=
          (Finset.map_orderEmbOfFin_univ y.images (y.card_eq.symm.trans hcard)).symm
        _ = Finset.univ.map (x.images.orderEmbOfFin x.card_eq.symm).toEmbedding := by
          ext i
          simp only [Finset.mem_map,Finset.mem_univ,true_and,RelEmbedding.coe_toEmbedding]
          simp_rw [hup]
        _ = _ := Finset.map_orderEmbOfFin_univ x.images x.card_eq.symm

def runEquiv (n : ℕ) : BJSData n ≃ {rs : List Run // ValidRuns n rs} where
  toFun x := ⟨x.toRuns,x.toRuns_valid⟩
  invFun := fromRuns
  left_inv := fromRuns_toRuns
  right_inv rs := Subtype.ext (toRuns_fromRuns rs)

noncomputable def dyckEquiv (n : ℕ) : BJSData n ≃ DyckN n :=
  (runEquiv n).trans (runDyckEquiv n)

theorem valley_iff_coord {n : ℕ} (hn : 0<n) (x : BJSData n) (t : ℕ) :
    ValleyAt (dyckEquiv n x).1.toList t ↔
      ∃ k, 0<k ∧ k≤x.positions.card ∧ x.upCoord k+x.downCoord k=t := by
  change ValleyAt (runsWord x.toRuns) t ↔ _
  rw [valleyAt_runsWord _ x.toRuns_valid.1, toRuns_length hn]
  constructor
  · rintro ⟨k,hk,hkl,hv⟩
    have h := x.toRuns_partial hn k (by omega)
    exact ⟨k,hk,by omega,by rw [←h.1,←h.2]; exact hv⟩
  · rintro ⟨k,hk,hkl,hv⟩
    have h := x.toRuns_partial hn k (by omega)
    exact ⟨k,hk,by omega,by rwa [h.1,h.2]⟩

theorem upper_coord_antidiagonal {n : ℕ} (hn : 0<n) (x : BJSData n) :
    ValleyAt (dyckEquiv n x).1.toList n ↔
      ∃ i : Fin n, i < x.toPerm i ∧ x.toPerm i=i.rev := by
  rw [valley_iff_coord hn x n]
  constructor
  · rintro ⟨k,hk,hkr,hval⟩
    rw [upCoord_inside x hk hkr,downCoord_inside x hk hkr] at hval
    let j : Fin x.positions.card := ⟨k-1,by omega⟩
    let i := x.positions.orderEmbOfFin rfl j
    have hi := x.positions.orderEmbOfFin_mem rfl j
    refine ⟨i,(x.toPerm_excedance i).mpr hi,?_⟩
    rw [toPerm_upper x hi]
    have hmatch : (x.upperMatch ⟨i,hi⟩ : Fin n) =
        x.images.orderEmbOfFin x.card_eq.symm j := by
      change (x.upperMatch (x.positions.orderIsoOfFin rfl j) : Fin n) = _
      simp [upperMatch,Finset.coe_orderIsoOfFin_apply]
    rw [hmatch]
    apply Fin.ext
    rw [Fin.val_rev]
    change (x.images.orderEmbOfFin x.card_eq.symm j).val =
      n-((x.positions.orderEmbOfFin rfl j).val+1)
    have he : (x.images.orderEmbOfFin x.card_eq.symm j).val +
        ((x.positions.orderEmbOfFin rfl j).val+1)=n := hval
    omega
  · rintro ⟨i,hie,hanti⟩
    have hi := (x.toPerm_excedance i).mp hie
    obtain ⟨j,hj⟩ := (x.positions.orderIsoOfFin rfl).surjective ⟨i,hi⟩
    let k := j.val+1
    have hk : 0<k := by omega
    have hkr : k≤x.positions.card := by have := j.isLt; omega
    refine ⟨k,hk,hkr,?_⟩
    rw [upCoord_inside x hk hkr,downCoord_inside x hk hkr]
    have hval : k-1=j.val := by simp [k]
    have he : (⟨k-1,by omega⟩ : Fin x.positions.card) = j := Fin.ext hval
    rw [he]
    have hmatch : (x.upperMatch ⟨i,hi⟩ : Fin n) =
        x.images.orderEmbOfFin x.card_eq.symm j := by
      rw [←hj]
      simp [upperMatch,Finset.coe_orderIsoOfFin_apply]
    have hid : x.positions.orderEmbOfFin rfl j=i := congrArg (fun a : x.positions => a.1) hj
    rw [←hmatch,hid,←toPerm_upper x hi,hanti,Fin.val_rev]
    have := i.isLt
    omega

end BJSData
end Pantone
