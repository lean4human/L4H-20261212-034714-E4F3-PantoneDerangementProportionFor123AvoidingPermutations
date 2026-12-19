import Modules.WindowClass

open DyckStep

namespace Pantone

theorem runsWord_second_D (r : Run) (rs : List Run)
    (hr : 0<r.1 ∧ 0<r.2) :
    (runsWord (r::rs))[1]?=some D ↔ r.1=1 := by
  have hl : 1 < (runWord r).length := by rw [runWord_length]; omega
  change (runWord r ++ runsWord rs)[1]?=some D ↔ _
  rw [List.getElem?_append_left hl,runWord_before_end hl]
  by_cases h : 1<r.1 <;> simp [h] <;> omega

theorem runsWord_first_valley (r : Run) (rs : List Run)
    (hr : 0<r.1 ∧ 0<r.2) (hp : PositiveRuns rs) (hne : rs≠[]) :
    ValleyAt (runsWord (r::rs)) (r.1+r.2) := by
  rw [valleyAt_runsWord _ (by
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact hr
    · exact hp a ha)]
  refine ⟨1,by omega,by have := List.length_pos_of_ne_nil hne; simp; omega,?_⟩
  simp [upSum,downSum]

theorem runsWord_valley_small (r : Run) (rs : List Run)
    (hp : PositiveRuns (r::rs)) (t : ℕ) (ht : t≤3) :
    ValleyAt (runsWord (r::rs)) t ↔ rs≠[] ∧ r.1+r.2=t := by
  have hr := hp r (by simp)
  constructor
  · intro h
    obtain ⟨k,hk,hkl,he⟩ := (valleyAt_runsWord _ hp t).mp h
    have hk1 : k=1 := by
      by_contra hk1
      have h := BJSData.partial_strict hp (i:=1) (j:=k) (by omega) (by omega)
      have hu : upSum ((r::rs).take 1)=r.1 := by simp [upSum]
      have hd : downSum ((r::rs).take 1)=r.2 := by simp [downSum]
      rw [hu,hd] at h
      omega
    subst k
    simp [upSum,downSum] at he
    exact ⟨fun heq => by simp [heq] at hkl,he⟩
  · rintro ⟨hne,rfl⟩
    exact runsWord_first_valley r rs hr (fun a ha => hp a (by simp [ha])) hne

theorem runsWord_valley_two_iff (r : Run) (rs : List Run)
    (hp : PositiveRuns (r::rs)) :
    ValleyAt (runsWord (r::rs)) 2 ↔ rs≠[] ∧ r.1=1 ∧ r.2=1 := by
  rw [runsWord_valley_small r rs hp 2 (by omega)]
  have hr := hp r (by simp)
  constructor
  · rintro ⟨hne,h⟩
    exact ⟨hne,by omega,by omega⟩
  · rintro ⟨hne,hu,hd⟩
    exact ⟨hne,by omega⟩

theorem runsWord_valley_three_iff (r : Run) (rs : List Run)
    (hp : PositiveRuns (r::rs)) (hup : r.1=1) :
    ValleyAt (runsWord (r::rs)) 3 ↔ rs≠[] ∧ r.2=2 := by
  rw [runsWord_valley_small r rs hp 3 (by omega)]
  constructor
  · rintro ⟨hne,h⟩
    exact ⟨hne,by omega⟩
  · rintro ⟨hne,h⟩
    exact ⟨hne,by omega⟩

theorem runsWord_penult_U (rs : List Run) (r : Run)
    (hr : 0<r.1 ∧ 0<r.2) :
    (runsWord (rs++[r]))[(runsWord (rs++[r])).length-2]?=some U ↔ r.2=1 := by
  have hl : 2 ≤ (runWord r).length := by rw [runWord_length]; omega
  have he : runsWord (rs++[r]) = runsWord rs ++ runWord r := by
    simp [runsWord,List.flatMap_append]
  rw [he,List.length_append,
    List.getElem?_append_right (by omega),
    show (runsWord rs).length+(runWord r).length-2-(runsWord rs).length=
      (runWord r).length-2 by omega,
    runWord_before_end (by omega)]
  rw [runWord_length]
  by_cases h : r.1+r.2-2<r.1 <;> simp [h] <;> omega

end Pantone
