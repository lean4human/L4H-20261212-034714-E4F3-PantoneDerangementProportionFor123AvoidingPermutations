import Modules.ValleyCount
import Modules.CompositionCounts

open DyckStep

namespace Pantone

theorem runsWord_valley_card (rs : List Run) (hp : PositiveRuns rs) :
    (valleyTimes (runsWord rs)).card = rs.length-1 := by
  classical
  let f : Fin (rs.length-1) → ℕ := fun i =>
    upSum (rs.take (i.val+1)) + downSum (rs.take (i.val+1))
  have hf : Function.Injective f := by
    apply StrictMono.injective
    intro i j hij
    have hj := j.isLt
    have h := BJSData.partial_strict hp (i:=i.val+1) (j:=j.val+1)
      (by exact Nat.add_lt_add_right hij 1) (by omega)
    change upSum (rs.take (i.val+1)) + downSum (rs.take (i.val+1)) <
      upSum (rs.take (j.val+1)) + downSum (rs.take (j.val+1))
    omega
  have he : valleyTimes (runsWord rs) = Finset.univ.map ⟨f,hf⟩ := by
    ext t
    rw [mem_valleyTimes,valleyAt_runsWord rs hp,Finset.mem_map]
    constructor
    · rintro ⟨k,hk,hkl,rfl⟩
      refine ⟨⟨k-1,by omega⟩,Finset.mem_univ _,?_⟩
      change upSum (rs.take (k-1+1)) + downSum (rs.take (k-1+1)) = _
      rw [show k-1+1=k by omega]
    · rintro ⟨i,_,rfl⟩
      exact ⟨i.val+1,by omega,by have := i.isLt; omega,rfl⟩
  rw [he,Finset.card_map,Finset.card_univ,Fintype.card_fin]

def pairedRuns (u d r : ℕ) :=
  {rs : List Run // PositiveRuns rs ∧ upSum rs=u ∧ downSum rs=d ∧ rs.length=r}

def runPairEquiv (u d r : ℕ) :
    pairedRuns u d r ≃
      ({c : Composition u // c.length=r} × {c : Composition d // c.length=r}) where
  toFun rs :=
    (⟨⟨rs.1.map Prod.fst, by
      intro a ha
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
      exact (rs.2.1 p hp).1, rs.2.2.1⟩,by
        change (rs.1.map Prod.fst).length=r
        simpa using rs.2.2.2.2⟩,
     ⟨⟨rs.1.map Prod.snd, by
      intro a ha
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
      exact (rs.2.1 p hp).2, rs.2.2.2.1⟩,by
        change (rs.1.map Prod.snd).length=r
        simpa using rs.2.2.2.2⟩)
  invFun cs := by
    let a := cs.1.1.blocks
    let b := cs.2.1.blocks
    have ha : a.length=r := cs.1.2
    have hb : b.length=r := cs.2.2
    have hfst : (a.zip b).map Prod.fst = a := List.map_fst_zip (by omega)
    have hsnd : (a.zip b).map Prod.snd = b := List.map_snd_zip (by omega)
    refine ⟨a.zip b,?_,?_,?_,?_⟩
    · intro p hp
      have hp₁ := List.mem_map_of_mem (f:=Prod.fst) hp
      have hp₂ := List.mem_map_of_mem (f:=Prod.snd) hp
      rw [hfst] at hp₁
      rw [hsnd] at hp₂
      exact ⟨cs.1.1.blocks_pos hp₁,cs.2.1.blocks_pos hp₂⟩
    · simp [upSum,hfst,a]
    · simp [downSum,hsnd,b]
    · simp [List.length_zip,ha,hb]
  left_inv rs := by
    apply Subtype.ext
    change (rs.1.map Prod.fst).zip (rs.1.map Prod.snd)=rs.1
    rw [← List.unzip_fst, ← List.unzip_snd,List.zip_unzip]
  right_inv cs := by
    have hlen : cs.1.1.blocks.length = cs.2.1.blocks.length := cs.1.2.trans cs.2.2.symm
    apply Prod.ext
    · apply Subtype.ext
      apply Composition.ext
      exact List.map_fst_zip hlen.le
    · apply Subtype.ext
      apply Composition.ext
      exact List.map_snd_zip hlen.ge

def pairedWordClass (u d r : ℕ) :=
  {w : List DyckStep // w.head?=some U ∧ w.getLast?=some D ∧
    w.count U=u ∧ w.count D=d ∧ (valleyTimes w).card+1=r}

theorem runsWord_last {rs : List Run} (hp : PositiveRuns rs) (hne : rs≠[]) :
    (runsWord rs).getLast?=some D := by
  induction rs with
  | nil => contradiction
  | cons p rs ih =>
    have hd := (hp p (by simp)).2
    change (runWord p ++ runsWord rs).getLast?=some D
    by_cases h : rs=[]
    · subst rs
      simp [runWord,runsWord,List.getLast?_append,List.getLast?_replicate,hd.ne']
    · rw [List.getLast?_append,ih (fun a ha => hp a (by simp [ha])) h]
      rfl

noncomputable def pairedWordEquiv (u d r : ℕ) (hr : 0<r) :
    pairedRuns u d r ≃ pairedWordClass u d r := by
  let f : pairedRuns u d r → pairedWordClass u d r := fun rs => by
    have hne : rs.1≠[] := by
      intro h
      have hl := rs.2.2.2.2
      rw [h] at hl
      simp at hl
      omega
    have hc := runsWord_count rs.1
    refine ⟨runsWord rs.1,by simp [runsWord_head rs.2.1,hne],
      runsWord_last rs.2.1 hne,hc.1.trans rs.2.2.1,hc.2.trans rs.2.2.2.1,?_⟩
    rw [runsWord_valley_card rs.1 rs.2.1,rs.2.2.2.2]
    omega
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    apply Subtype.ext
    exact runsWord_injective _ _ a.2.1 b.2.1 (congrArg Subtype.val h)
  · intro w
    obtain ⟨rs,hp,he⟩ := positive_runs_exists w.1 w.2.1 w.2.2.1
    have hne : rs≠[] := by
      intro h
      have hw := w.2.1
      rw [← he,h] at hw
      simp [runsWord] at hw
    have hlen : 0<rs.length := List.length_pos_of_ne_nil hne
    have hcard := runsWord_valley_card rs hp
    rw [he] at hcard
    have hrw := w.2.2.2.2.2
    have hc := runsWord_count rs
    rw [he] at hc
    have h₁ := hc.1.symm.trans w.2.2.2.1
    have h₂ := hc.2.symm.trans w.2.2.2.2.1
    refine ⟨⟨rs,hp,h₁,h₂,by omega⟩,Subtype.ext he⟩

theorem pairedWord_count {u d r : ℕ} (hu : 0<u) (hd : 0<d) (hr : 0<r) :
    Nat.card (pairedWordClass u d r) =
      (u-1).choose (r-1) * (d-1).choose (r-1) := by
  rw [← Nat.card_congr (pairedWordEquiv u d r hr),Nat.card_congr (runPairEquiv u d r),
    Nat.card_prod,composition_count hu hr,composition_count hd hr]


end Pantone
