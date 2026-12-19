import Modules.RunBoundary

open DyckStep

namespace Pantone

theorem prefix_suffix_split {α : Type} (w p q : List α)
    (hp : ∃ x, w=p++x) (hq : ∃ y, w=y++q)
    (hlen : p.length+q.length≤w.length) :
    ∃ z, w=p++z++q := by
  obtain ⟨x,hx⟩ := hp
  obtain ⟨y,hy⟩ := hq
  have hpy : p.length≤y.length := by
    rw [hy,List.length_append] at hlen
    omega
  have htake : y.take p.length=p := by
    have he := congrArg (List.take p.length) (hy.symm.trans hx)
    rwa [List.take_append_of_le_length hpy,List.take_append_length] at he
  refine ⟨y.drop p.length,?_⟩
  rw [hy]
  have hs : p++y.drop p.length=y := by
    conv_lhs => rw [← htake]
    rw [List.length_take,min_eq_left hpy,List.take_append_drop]
  rw [hs]

def paddedU (u : ℕ) (b : DyckStep) : ℕ := u+1+if b=U then 1 else 0
def paddedD (d : ℕ) (a : DyckStep) : ℕ := d+1+if a=D then 1 else 0

abbrev paddedRunsClass (a b : DyckStep) (u d v : ℕ) :=
  {rs : pairedRuns (paddedU u b) (paddedD d a) (v+1) //
      (a=D → (rs.1.map Prod.fst).head?=some 1) ∧
      (b=U → (rs.1.map Prod.snd).getLast?=some 1)}

theorem paddedWord_signs (a b : DyckStep) (z : List DyckStep) :
    (padWindow a b (a::z++[b])).count U = paddedU (z.count U) b ∧
    (padWindow a b (a::z++[b])).count D = paddedD (z.count D) a := by
  cases a <;> cases b <;> simp [padWindow,padFirst,padLast,paddedU,paddedD,List.count_append]

theorem paddedWord_prefix (a b : DyckStep) (z : List DyckStep) :
    ∃ r, padWindow a b (a::z++[b]) = (padFirst a++[a])++r := by
  exact ⟨z++[b]++padLast b,by simp [padWindow,List.append_assoc]⟩

theorem paddedWord_suffix (a b : DyckStep) (z : List DyckStep) :
    ∃ l, padWindow a b (a::z++[b]) = l++([b]++padLast b) := by
  exact ⟨padFirst a++[a]++z,by simp [padWindow,List.append_assoc]⟩

theorem paddedRuns_prefix (a : DyckStep) (rs : List Run) (hp : PositiveRuns rs)
    (hne : rs ≠ []) (hfirst : a=D → (rs.map Prod.fst).head?=some 1) :
    ∃ x, runsWord rs=(padFirst a++[a])++x := by
  cases a with
  | U =>
    have h := runsWord_head hp
    simp [hne] at h
    obtain ⟨t,ht⟩ := List.head?_eq_some_iff.mp h
    exact ⟨t,by simpa [padFirst] using ht⟩
  | D =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      have hu : r.1=1 := by simpa using hfirst rfl
      have hd := (hp r (by simp)).2
      obtain ⟨k,hk⟩ : ∃ k, r.2=k+1 := ⟨r.2-1,by omega⟩
      refine ⟨List.replicate k D++runsWord rs,?_⟩
      simp [runsWord,runWord,padFirst,hu,hk,List.replicate_succ]

theorem paddedRuns_suffix (b : DyckStep) (rs : List Run) (hp : PositiveRuns rs)
    (hne : rs ≠ []) (hlast : b=U → (rs.map Prod.snd).getLast?=some 1) :
    ∃ x, runsWord rs=x++([b]++padLast b) := by
  cases b with
  | D =>
    obtain ⟨t,ht⟩ := List.getLast?_eq_some_iff.mp (runsWord_last hp hne)
    exact ⟨t,by simpa [padLast] using ht⟩
  | U =>
    obtain ⟨l,r,hr⟩ : ∃ l r, rs=l++[r] := by
      exact ⟨rs.dropLast,rs.getLast hne,(List.dropLast_concat_getLast hne).symm⟩
    subst rs
    have hd : r.2=1 := by
      have h := hlast rfl
      simp [List.map_append,List.getLast?_append] at h
      exact h
    have hu := (hp r (by simp)).1
    obtain ⟨k,hk⟩ : ∃ k, r.1=k+1 := ⟨r.1-1,by omega⟩
    refine ⟨runsWord l++List.replicate k U,?_⟩
    simp [runsWord,List.flatMap_append,runWord,padLast,hd,hk,List.replicate_succ',List.append_assoc]

theorem paddedRuns_exists_window (a b : DyckStep) (u d v : ℕ) (rs : paddedRunsClass a b u d v) :
    ∃ z : windowWordClass a b u d v, runsWord rs.1.1=padWindow a b (a::z.1++[b]) := by
  have hne : rs.1.1≠[] := by
    intro h
    have hl := rs.1.2.2.2.2
    simp [h] at hl
  have hc := runsWord_count rs.1.1
  have hlen := runsWord_length_count rs.1.1
  rw [rs.1.2.2.1,rs.1.2.2.2.1] at hlen
  have hp := paddedRuns_prefix a rs.1.1 rs.1.2.1 hne rs.2.1
  have hq := paddedRuns_suffix b rs.1.1 rs.1.2.1 hne rs.2.2
  obtain ⟨z,hz⟩ := prefix_suffix_split _ _ _ hp hq (by
    cases a <;> cases b <;> simp [padFirst,padLast,paddedU,paddedD] at hlen ⊢ <;> omega)
  have he : runsWord rs.1.1=padWindow a b (a::z++[b]) := by
    simpa [padWindow,List.append_assoc] using hz
  have hs := paddedWord_signs a b z
  rw [he,hs.1,hs.2] at hc
  have hu : z.count U=u := by
    rw [rs.1.2.2.1] at hc
    cases b <;> simp [paddedU] at hc <;> omega
  have hd : z.count D=d := by
    rw [rs.1.2.2.2.1] at hc
    cases a <;> simp [paddedD] at hc <;> omega
  have hv := runsWord_valley_card rs.1.1 rs.1.2.1
  rw [rs.1.2.2.2.2,he,padWindow_valleys (by simp) (by
    change (([a]++z)++[b]).getLast?=some b
    rw [List.getLast?_append (l:=[a]++z) (l':=[b])]
    rfl)] at hv
  exact ⟨⟨z,hu,hd,by omega⟩,he⟩

end Pantone

namespace Pantone

theorem paddedWindow_last_sign (a b : DyckStep) (z : List DyckStep) :
    (a::z++[b]).getLast?=some b := by
  change (([a]++z)++[b]).getLast?=some b
  rw [List.getLast?_append (l:=[a]++z) (l':=[b])]
  rfl

theorem paddedWord_exists_runs (a b : DyckStep) (u d v : ℕ)
    (z : windowWordClass a b u d v) :
    ∃ rs : paddedRunsClass a b u d v, runsWord rs.1.1=padWindow a b (a::z.1++[b]) := by
  let w := padWindow a b (a::z.1++[b])
  have hfirst : (a::z.1++[b]).head?=some a := rfl
  have hlast := paddedWindow_last_sign a b z.1
  obtain ⟨rs,hp,he⟩ := positive_runs_exists w
    (padWindow_head hfirst) (padWindow_last hlast)
  have hne : rs≠[] := by
    intro h
    have hw : w.head?=some U := padWindow_head hfirst
    rw [←he,h] at hw
    simp [runsWord] at hw
  have hc := runsWord_count rs
  have hs := paddedWord_signs a b z.1
  rw [he] at hc
  change w.count U=paddedU (z.1.count U) b ∧
    w.count D=paddedD (z.1.count D) a at hs
  rw [z.2.1,z.2.2.1] at hs
  have hv := runsWord_valley_card rs hp
  rw [he] at hv
  have hv' : (valleyTimes w).card=v := by
    change (valleyTimes (padWindow a b (a::z.1++[b]))).card=v
    rw [padWindow_valleys hfirst hlast]
    exact z.2.2.2
  have hl : rs.length=v+1 := by
    rw [hv'] at hv
    have := List.length_pos_of_ne_nil hne
    omega
  refine ⟨⟨⟨rs,hp,hc.1.symm.trans hs.1,hc.2.symm.trans hs.2,hl⟩,?_,?_⟩,he⟩
  · intro ha
    subst a
    cases rs with
    | nil => contradiction
    | cons r rs =>
      have hu : (runsWord (r::rs))[1]?=some D := by
        rw [he]
        cases b <;> rfl
      have hh := (runsWord_second_D r rs (hp r (by simp))).mp hu
      simp [hh]
  · intro hb
    subst b
    obtain ⟨l,r,hr⟩ : ∃ l r, rs=l++[r] :=
      ⟨rs.dropLast,rs.getLast hne,(List.dropLast_concat_getLast hne).symm⟩
    subst rs
    have hu : (runsWord (l++[r]))[(runsWord (l++[r])).length-2]?=some U := by
      rw [he]
      obtain ⟨p,hp'⟩ := paddedWord_suffix a U z.1
      change w=p++[U,D] at hp'
      rw [hp',List.length_append,List.getElem?_append_right (by simp),show
        p.length+[U,D].length-2-p.length=0 by simp]
      rfl
    have h := (runsWord_penult_U l r (hp r (by simp))).mp hu
    simp [List.map_append,List.getLast?_append,h]

noncomputable def paddedRuns_window_equiv (a b : DyckStep) (u d v : ℕ) :
    paddedRunsClass a b u d v ≃ windowWordClass a b u d v := by
  let f : paddedRunsClass a b u d v → windowWordClass a b u d v :=
    fun rs => Classical.choose (paddedRuns_exists_window a b u d v rs)
  have hf (rs : paddedRunsClass a b u d v) :
      runsWord rs.1.1 = padWindow a b (a::(f rs).1++[b]) :=
    Classical.choose_spec (paddedRuns_exists_window a b u d v rs)
  apply Equiv.ofBijective f
  constructor
  · intro rs ts h
    apply Subtype.ext
    apply Subtype.ext
    apply runsWord_injective _ _ rs.1.2.1 ts.1.2.1
    rw [hf rs,hf ts,h]
  · intro z
    obtain ⟨rs,hrs⟩ := paddedWord_exists_runs a b u d v z
    refine ⟨rs,?_⟩
    apply Subtype.ext
    have h := (hf rs).symm.trans hrs
    have he := congrArg (unpadWindow a b) h
    rw [padWindow_unpad,padWindow_unpad] at he
    change a::((f rs).1++[b])=a::(z.1++[b]) at he
    exact (List.append_left_inj [b]).mp (List.cons.inj he).2


end Pantone

namespace Pantone

theorem paddedRuns_window_equiv_word (a b : DyckStep) (u d v : ℕ)
    (rs : paddedRunsClass a b u d v) :
    runsWord rs.1.1=padWindow a b (a::(paddedRuns_window_equiv a b u d v rs).1++[b]) :=
  Classical.choose_spec (paddedRuns_exists_window a b u d v rs)

end Pantone
