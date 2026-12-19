import Modules.WordConcentration

open DyckStep
open scoped Classical BigOperators

namespace Pantone

theorem pairValley_time_iff {M a r : ℕ} (h : a+2*r≤M)
    (w : Fin M→DyckStep) (i : Fin r) :
    ValleyAt (List.ofFn w) (a+2*i.val+1) ↔
      pairSuccess (fun j => w (pairCoordinates M a r h (i,j))) := by
  unfold ValleyAt pairSuccess
  have ht : a+2*i.val+1<M := by have := i.isLt; omega
  have hprev : a+2*i.val<M := by omega
  rw [show a+2*i.val+1-1=a+2*i.val by omega,
    List.getElem?_eq_getElem (by simpa using hprev),
    List.getElem?_eq_getElem (by simpa using ht)]
  simp only [List.getElem_ofFn,Option.some.injEq]
  have h0 : (⟨a+2*i.val, hprev⟩ : Fin M)=pairCoordinates M a r h (i,0) := by
    apply Fin.ext
    simp [pairCoordinates]
  have h1 : (⟨a+2*i.val+1, ht⟩ : Fin M)=pairCoordinates M a r h (i,1) := by
    apply Fin.ext
    simp [pairCoordinates]
  rw [h0,h1]
  simp

theorem parity_valley_card {M : ℕ} (hM : 1≤M) (w : Fin M→DyckStep) :
    (valleyTimes (List.ofFn w)).card =
      pairValleyCount 0 (M/2) (by omega) w +
      pairValleyCount 1 ((M-1)/2) (by omega) w := by
  let e₀ : Fin (M/2) ↪ ℕ := ⟨fun i => 0+2*i.val+1,by
    intro i j h; apply Fin.ext; change 0+2*i.val+1=0+2*j.val+1 at h; omega⟩
  let e₁ : Fin ((M-1)/2) ↪ ℕ := ⟨fun i => 1+2*i.val+1,by
    intro i j h; apply Fin.ext; change 1+2*i.val+1=1+2*j.val+1 at h; omega⟩
  let A := Finset.univ.filter (fun i : Fin (M/2) =>
    pairSuccess (fun j => w (pairCoordinates M 0 (M/2) (by omega) (i,j))))
  let B := Finset.univ.filter (fun i : Fin ((M-1)/2) =>
    pairSuccess (fun j => w (pairCoordinates M 1 ((M-1)/2) (by omega) (i,j))))
  have he : valleyTimes (List.ofFn w)=A.map e₀ ∪ B.map e₁ := by
    ext t
    rw [mem_valleyTimes,Finset.mem_union,Finset.mem_map,Finset.mem_map]
    constructor
    · intro hv
      have ht := valleyAt_lt_length hv
      rw [List.length_ofFn] at ht
      have ht0 := hv.1
      by_cases h : t%2=1
      · let i : Fin (M/2) := ⟨t/2,by omega⟩
        have hi : e₀ i=t := by change 0+2*(t/2)+1=t; omega
        refine Or.inl ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hi⟩
        apply (pairValley_time_iff (M:=M) (a:=0) (r:=M/2) (by omega) w i).mp
        change ValleyAt (List.ofFn w) (e₀ i)
        exact hi.symm ▸ hv
      · let i : Fin ((M-1)/2) := ⟨t/2-1,by omega⟩
        have hi : e₁ i=t := by change 1+2*(t/2-1)+1=t; omega
        refine Or.inr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hi⟩
        apply (pairValley_time_iff (M:=M) (a:=1) (r:=(M-1)/2) (by omega) w i).mp
        change ValleyAt (List.ofFn w) (e₁ i)
        exact hi.symm ▸ hv
    · rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
      · exact (pairValley_time_iff (M:=M) (a:=0) (r:=M/2) (by omega) w i).mpr
          (Finset.mem_filter.mp hi).2
      · exact (pairValley_time_iff (M:=M) (a:=1) (r:=(M-1)/2) (by omega) w i).mpr
          (Finset.mem_filter.mp hi).2
  have hdis : Disjoint (A.map e₀) (B.map e₁) := by
    apply Finset.disjoint_left.mpr
    intro t ht ht'
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp ht
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp ht'
    change 0+2*i.val+1=t at hi
    change 1+2*j.val+1=t at hj
    omega
  rw [he,Finset.card_union_of_disjoint hdis,Finset.card_map,Finset.card_map]
  rfl


end Pantone
