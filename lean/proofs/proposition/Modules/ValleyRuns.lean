import Modules.MidpointDyck

open DyckStep

namespace Pantone

abbrev Run := ℕ × ℕ

def runWord (r : Run) : List DyckStep :=
  List.replicate r.1 U ++ List.replicate r.2 D

def runsWord (rs : List Run) : List DyckStep :=
  rs.flatMap runWord

def PositiveRuns (rs : List Run) : Prop :=
  ∀ r ∈ rs, 0 < r.1 ∧ 0 < r.2

theorem split_initial_run {l : List DyckStep} {a : DyckStep}
    (h : l.head? = some a) :
    (∃ k, 0 < k ∧ l = List.replicate k a) ∨
    (∃ k r, 0 < k ∧ l = List.replicate k a ++ r ∧ r.head? = some (if a=U then D else U)) := by
  rcases List.eq_replicate_or_eq_replicate_append_cons l with he | ⟨k,b,he,hk⟩ |
    ⟨k,b,c,r,he,hk,hbc⟩
  · simp [he] at h
  · have hba : b = a := by
      cases k with
      | zero => omega
      | succ k => simpa [he,List.replicate_succ] using h
    exact Or.inl ⟨k,hk,hba ▸ he⟩
  · have hba : b = a := by
      cases k with
      | zero => omega
      | succ k => simpa [he,List.replicate_succ] using h
    subst b
    have hc : c = (if a=U then D else U) := by
      cases a <;> cases c <;> simp_all
    exact Or.inr ⟨k,c::r,hk,he,by simpa using congrArg some hc⟩

theorem positive_runs_exists (l : List DyckStep)
    (hfirst : l.head? = some U) (hlast : l.getLast? = some D) :
    ∃ rs : List Run, PositiveRuns rs ∧ runsWord rs = l := by
  rcases split_initial_run hfirst with ⟨u,hu,he⟩ | ⟨u,r,hu,he,hr⟩
  · have hn : l.getLast? = some U := by
      rw [he,List.getLast?_replicate]
      simp [hu.ne']
    rw [hn] at hlast
    contradiction
  · change r.head? = some D at hr
    have hrlast : r.getLast? = some D := by
      have hne : r ≠ [] := by
        intro hh
        simp [hh] at hr
      rw [he,List.getLast?_append] at hlast
      simpa [List.getLast?_eq_none_iff, hne] using hlast
    rcases split_initial_run hr with ⟨d,hd,hr'⟩ | ⟨d,t,hd,hr',ht⟩
    · exact ⟨[(u,d)], by simp [PositiveRuns,hu,hd], by simp [runsWord,runWord,he,hr']⟩
    · change t.head? = some U at ht
      have htl : t.getLast? = some D := by
        have hne : t ≠ [] := by
          intro hh
          simp [hh] at ht
        rw [hr',List.getLast?_append] at hrlast
        simpa [List.getLast?_eq_none_iff,hne] using hrlast
      have hshort : t.length < l.length := by
        rw [he,hr']
        simp
        omega
      obtain ⟨rest,hrest,hw⟩ := positive_runs_exists t ht htl
      refine ⟨(u,d)::rest,?_,?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨hu,hd⟩
        · exact hrest _ ha
      · change runWord (u,d) ++ runsWord rest = l
        rw [hw,he,hr']
        simp [runWord,List.append_assoc]
termination_by l.length

theorem runsWord_head {rs : List Run} (h : PositiveRuns rs) :
    (runsWord rs).head? = if rs = [] then none else some U := by
  cases rs with
  | nil => rfl
  | cons r rest =>
    have hr := (h r (by simp)).1
    have he : ∃ k, r.1 = k+1 := ⟨r.1-1,by omega⟩
    obtain ⟨k,hk⟩ := he
    simp [runsWord,runWord,hk,List.replicate_succ]

theorem initial_up_count (r : Run) (rest : List Run) (hd : 0 < r.2) :
    ((runsWord (r::rest)).takeWhile (· == U)).length = r.1 := by
  change (((List.replicate r.1 U ++ List.replicate r.2 D) ++ runsWord rest).takeWhile (· == U)).length = r.1
  rw [List.append_assoc]
  rw [List.takeWhile_append_of_pos (by simp)]
  obtain ⟨k,hk⟩ : ∃ k, r.2=k+1 := ⟨r.2-1,by omega⟩
  simp [hk,List.replicate_succ]

theorem initial_up_drop (r : Run) (rest : List Run) (hd : 0 < r.2) :
    (runsWord (r::rest)).dropWhile (· == U) = List.replicate r.2 D ++ runsWord rest := by
  change ((List.replicate r.1 U ++ List.replicate r.2 D) ++ runsWord rest).dropWhile (· == U) = _
  rw [List.append_assoc]
  rw [List.dropWhile_append_of_pos (by simp)]
  obtain ⟨k,hk⟩ : ∃ k, r.2=k+1 := ⟨r.2-1,by omega⟩
  simp [hk,List.replicate_succ]

theorem tail_takeWhile_down (rest : List Run) (h : PositiveRuns rest) :
    (runsWord rest).takeWhile (· == D) = [] := by
  cases rest with
  | nil => rfl
  | cons r rest =>
    have hr := (h r (by simp)).1
    obtain ⟨k,hk⟩ : ∃ k, r.1=k+1 := ⟨r.1-1,by omega⟩
    simp [runsWord,runWord,hk,List.replicate_succ]

theorem tail_dropWhile_down (rest : List Run) (h : PositiveRuns rest) :
    (runsWord rest).dropWhile (· == D) = runsWord rest := by
  cases rest with
  | nil => rfl
  | cons r rest =>
    have hr := (h r (by simp)).1
    obtain ⟨k,hk⟩ : ∃ k, r.1=k+1 := ⟨r.1-1,by omega⟩
    simp [runsWord,runWord,hk,List.replicate_succ]

theorem runsWord_injective (rs ts : List Run) (hrs : PositiveRuns rs)
    (hts : PositiveRuns ts) (he : runsWord rs = runsWord ts) : rs = ts := by
  induction rs generalizing ts with
  | nil =>
    cases ts with
    | nil => rfl
    | cons t ts =>
      have hh := runsWord_head hts
      rw [←he] at hh
      simp [runsWord] at hh
  | cons r rs ih =>
    cases ts with
    | nil =>
      have hh := runsWord_head hrs
      rw [he] at hh
      simp [runsWord] at hh
    | cons t ts =>
      have hr := hrs r (by simp)
      have ht := hts t (by simp)
      have hrs' : PositiveRuns rs := fun u hu => hrs u (by simp [hu])
      have hts' : PositiveRuns ts := fun u hu => hts u (by simp [hu])
      have h1 := congrArg (fun w => (w.takeWhile (· == U)).length) he
      rw [initial_up_count r rs hr.2,initial_up_count t ts ht.2] at h1
      have h2 := congrArg (fun w => w.dropWhile (· == U)) he
      rw [initial_up_drop r rs hr.2,initial_up_drop t ts ht.2] at h2
      have h3 := congrArg (fun w => (w.takeWhile (· == D)).length) h2
      simp only [List.takeWhile_append_of_pos (by simp : ∀ a ∈ List.replicate r.2 D, a == D),
        List.takeWhile_append_of_pos (by simp : ∀ a ∈ List.replicate t.2 D, a == D),
        tail_takeWhile_down rs hrs',tail_takeWhile_down ts hts',
        List.append_nil,List.length_replicate] at h3
      have hrt : r=t := Prod.ext h1 h3
      subst t
      rw [List.append_right_inj] at h2
      exact congrArg (List.cons r) (ih ts hrs' hts' h2)

@[simp] theorem count_U_D_replicate (n : ℕ) :
    (List.replicate n D).count U = 0 := by
  rw [List.count_replicate]
  rfl

@[simp] theorem count_D_U_replicate (n : ℕ) :
    (List.replicate n U).count D = 0 := by
  rw [List.count_replicate]
  rfl

def upSum (rs : List Run) : ℕ := (rs.map Prod.fst).sum
def downSum (rs : List Run) : ℕ := (rs.map Prod.snd).sum

theorem runsWord_count (rs : List Run) :
    (runsWord rs).count U = upSum rs ∧ (runsWord rs).count D = downSum rs := by
  induction rs with
  | nil => decide
  | cons r rs ih =>
    change (runWord r ++ runsWord rs).count U = _ ∧ (runWord r ++ runsWord rs).count D = _
    simp [List.count_append,runWord,upSum,downSum] at ih ⊢
    omega

def PrefixBalance (u d : ℕ) (w : List DyckStep) : Prop :=
  ∀ k, d + (w.take k).count D ≤ u + (w.take k).count U

theorem prefixBalance_append (u d : ℕ) (l r : List DyckStep) :
    PrefixBalance u d (l++r) ↔ PrefixBalance u d l ∧
      PrefixBalance (u+l.count U) (d+l.count D) r := by
  constructor
  · intro h
    constructor
    · intro k
      by_cases hk : k ≤ l.length
      · simpa [List.take_append_of_le_length hk] using h k
      · have ht := h l.length
        rw [List.take_append_length] at ht
        rwa [List.take_of_length_le (by omega)]
    · intro k
      have ht := h (l.length+k)
      rw [List.take_append,List.take_of_length_le (by omega),
        show l.length+k-l.length=k by omega] at ht
      simpa only [List.count_append,Nat.add_assoc] using ht
  · rintro ⟨hl,hr⟩ k
    by_cases hk : k ≤ l.length
    · rw [List.take_append_of_le_length hk]
      exact hl k
    · rw [List.take_append,List.take_of_length_le (by omega)]
      simpa only [List.count_append,Nat.add_assoc] using hr (k-l.length)

theorem prefixBalance_run (u d : ℕ) (r : Run) :
    PrefixBalance u d (runWord r) ↔ d ≤ u ∧ d+r.2 ≤ u+r.1 := by
  constructor
  · intro h
    have h₀ := h 0
    have hlast := h (runWord r).length
    rw [List.take_of_length_le le_rfl] at hlast
    exact ⟨by simpa using h₀,by simpa [runWord,List.count_append] using hlast⟩
  · rintro ⟨h₀,hlast⟩
    rw [runWord,prefixBalance_append]
    constructor
    · intro k
      simp [List.take_replicate]
      omega
    · intro k
      simp [List.take_replicate]
      omega

def RunBalance (u d : ℕ) (rs : List Run) : Prop :=
  ∀ k, d + downSum (rs.take k) ≤ u + upSum (rs.take k)

theorem runBalance_cons (u d : ℕ) (r : Run) (rs : List Run) :
    RunBalance u d (r::rs) ↔ d ≤ u ∧ RunBalance (u+r.1) (d+r.2) rs := by
  constructor
  · intro h
    refine ⟨by simpa [upSum,downSum] using h 0,?_⟩
    intro k
    simpa [upSum,downSum,List.take_succ_cons,Nat.add_assoc] using h (k+1)
  · rintro ⟨h₀,h⟩ k
    cases k with
    | zero => simpa [upSum,downSum] using h₀
    | succ k => simpa [upSum,downSum,List.take_succ_cons,Nat.add_assoc] using h k

theorem runsWord_balance (u d : ℕ) (rs : List Run) :
    PrefixBalance u d (runsWord rs) ↔ RunBalance u d rs := by
  induction rs generalizing u d with
  | nil => simp [PrefixBalance,RunBalance,runsWord,upSum,downSum]
  | cons r rs ih =>
    change PrefixBalance u d (runWord r ++ runsWord rs) ↔ _
    rw [prefixBalance_append,prefixBalance_run,runBalance_cons]
    have heq : (runWord r).count U = r.1 ∧ (runWord r).count D = r.2 := by simp [runWord,List.count_append]
    rw [heq.1,heq.2,ih]
    constructor
    · rintro ⟨⟨h₀,_⟩,h⟩
      exact ⟨h₀,h⟩
    · rintro ⟨h₀,h⟩
      exact ⟨⟨h₀,by simpa [upSum,downSum] using h 0⟩,h⟩

def ValidRuns (n : ℕ) (rs : List Run) : Prop :=
  PositiveRuns rs ∧ upSum rs = n ∧ downSum rs = n ∧ RunBalance 0 0 rs

def runsDyck {n : ℕ} (rs : {rs : List Run // ValidRuns n rs}) : DyckN n := by
  have h := rs.2
  have hc := runsWord_count rs.1
  have hb : PrefixBalance 0 0 (runsWord rs.1) := (runsWord_balance _ _ _).mpr h.2.2.2
  refine ⟨⟨runsWord rs.1,by rw [hc.1,hc.2,h.2.1,h.2.2.1],?_⟩,?_⟩
  · intro i
    simpa using hb i
  · exact hc.1.trans h.2.1

theorem runsDyck_bijective (n : ℕ) :
    Function.Bijective (runsDyck (n:=n)) := by
  constructor
  · intro a b h
    apply Subtype.ext
    apply runsWord_injective _ _ a.2.1 b.2.1
    exact congrArg (fun p : DyckN n => p.1.toList) h
  · intro p
    have hnon : ∃ rs : List Run, PositiveRuns rs ∧ runsWord rs = p.1.toList := by
      by_cases he : p.1=0
      · exact ⟨[],by simp [PositiveRuns],by change [] = p.1.toList; rw [he]; rfl⟩
      · have hfirst : p.1.toList.head? = some U := by
          rw [List.head?_eq_some_head (DyckWord.toList_ne_nil.mpr he),p.1.head_eq_U (DyckWord.toList_ne_nil.mpr he)]
        have hlast : p.1.toList.getLast? = some D := by
          rw [List.getLast?_eq_some_getLast (DyckWord.toList_ne_nil.mpr he),p.1.getLast_eq_D (DyckWord.toList_ne_nil.mpr he)]
        exact positive_runs_exists _ hfirst hlast
    obtain ⟨rs,hpos,he⟩ := hnon
    have hc := runsWord_count rs
    rw [he] at hc
    have hcu : upSum rs = n := hc.1.symm.trans p.2
    have hcd : downSum rs = n := hc.2.symm.trans (p.1.count_U_eq_count_D.symm.trans p.2)
    have hb : PrefixBalance 0 0 (runsWord rs) := by
      rw [he]
      intro i
      simpa using p.1.count_D_le_count_U i
    refine ⟨⟨rs,hpos,hcu,hcd,(runsWord_balance _ _ _).mp hb⟩,?_⟩
    apply Subtype.ext
    apply DyckWord.ext
    exact he

noncomputable def runDyckEquiv (n : ℕ) : {rs : List Run // ValidRuns n rs} ≃ DyckN n :=
  Equiv.ofBijective runsDyck (runsDyck_bijective n)

def ValleyAt (w : List DyckStep) (t : ℕ) : Prop :=
  0<t ∧ w[t-1]?=some D ∧ w[t]?=some U

theorem runWord_length (r : Run) : (runWord r).length = r.1+r.2 := by
  simp [runWord]

theorem runWord_before_end {r : Run} {t : ℕ} (ht : t < (runWord r).length) :
    (runWord r)[t]? = some (if t<r.1 then U else D) := by
  rw [runWord_length] at ht
  by_cases h : t<r.1
  · simp only [h,ite_eq_left,runWord]
    rw [List.getElem?_append_left (by simp; omega),List.getElem?_replicate_of_lt h]
  · simp only [h,ite_false,runWord]
    rw [List.getElem?_append_right (by simp; omega),List.length_replicate,
      List.getElem?_replicate_of_lt (by omega)]

theorem runsWord_first_step (rs : List Run) (h : PositiveRuns rs) :
    (runsWord rs)[0]? = if rs=[] then none else some U := by
  rw [←List.head?_eq_getElem?]
  exact runsWord_head h

theorem valleyAt_runsWord (rs : List Run) (h : PositiveRuns rs) (t : ℕ) :
    ValleyAt (runsWord rs) t ↔
      ∃ k, 0<k ∧ k<rs.length ∧ upSum (rs.take k)+downSum (rs.take k)=t := by
  induction rs generalizing t with
  | nil => simp [ValleyAt,runsWord]
  | cons r rs ih =>
    have hr := h r (by simp)
    have hrs : PositiveRuns rs := fun a ha => h a (by simp [ha])
    let L := (runWord r).length
    have hL : L=r.1+r.2 := runWord_length r
    change ValleyAt (runWord r ++ runsWord rs) t ↔ _
    rcases lt_trichotomy t L with ht | ht | ht
    · have hnval : ¬ ValleyAt (runWord r ++ runsWord rs) t := by
        rintro ⟨ht0,hD,hU⟩
        rw [List.getElem?_append_left (by omega),runWord_before_end (by omega)] at hD
        rw [List.getElem?_append_left ht,runWord_before_end ht] at hU
        by_cases hsmall : t < r.1
        · have hprev : t-1<r.1 := by omega
          simp [hprev] at hD
        · simp [hsmall] at hU
      constructor
      · exact fun hh => (hnval hh).elim
      · rintro ⟨k,hk,hkl,hval⟩
        cases k with
        | zero => omega
        | succ k =>
          simp only [List.take_succ_cons,upSum,downSum,List.map_cons,List.sum_cons] at hval
          omega
    · subst t
      have hprev : L-1<(runWord r).length := by omega
      have hD : (runWord r ++ runsWord rs)[L-1]?=some D := by
        rw [List.getElem?_append_left hprev,runWord_before_end hprev]
        have hh : ¬ L-1<r.1 := by omega
        simp [hh]
      have hU : (runWord r ++ runsWord rs)[L]? = if rs=[] then none else some U := by
        rw [List.getElem?_append_right le_rfl,Nat.sub_self,runsWord_first_step rs hrs]
      constructor
      · intro hh
        have hn : rs≠[] := by
          intro he
          have he' := hh.2.2
          rw [hU] at he'
          simp [he] at he'
        refine ⟨1,by omega,by have := List.length_pos_of_ne_nil hn; simp; omega,?_⟩
        simp [upSum,downSum,hL]
      · rintro ⟨k,hk,hkl,_⟩
        have hn : rs≠[] := by
          intro he
          simp [he] at hkl
          omega
        exact ⟨by omega,hD,by rw [hU]; simp [hn]⟩
    · have he : ValleyAt (runWord r ++ runsWord rs) t ↔ ValleyAt (runsWord rs) (t-L) := by
        unfold ValleyAt
        rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),
          show t-1-L=t-L-1 by omega]
        exact ⟨fun h => ⟨by omega,h.2⟩,fun h => ⟨by omega,h.2⟩⟩
      rw [he,ih hrs]
      constructor
      · rintro ⟨k,hk,hkl,hv⟩
        refine ⟨k+1,by omega,by simp; omega,?_⟩
        simp only [List.take_succ_cons,upSum,downSum,List.map_cons,List.sum_cons]
        unfold upSum downSum at hv
        omega
      · rintro ⟨k,hk,hkl,hv⟩
        cases k with
        | zero => omega
        | succ k =>
          simp only [List.take_succ_cons,upSum,downSum,List.map_cons,List.sum_cons] at hv
          have hk' : 0<k := by
            by_contra hn
            have hz : k=0 := by omega
            subst k
            simp at hv
            omega
          refine ⟨k,hk',by simp at hkl; omega,?_⟩
          unfold upSum downSum
          omega

theorem centeredPair_iff_valley {m : ℕ} (p : DyckN (m+1)) :
    CenteredPair p D U ↔ ValleyAt p.1.toList (m+1) := by
  constructor
  · rintro ⟨l,r,hlen,hword⟩
    refine ⟨by omega,?_,?_⟩
    · rw [hword,show m+1-1=m by omega,List.append_assoc,
        List.getElem?_append_right (by omega),hlen,Nat.sub_self]
      rfl
    · rw [hword,List.append_assoc,List.getElem?_append_right (by omega),
        hlen,show m+1-m=1 by omega]
      rfl
  · rintro ⟨_,hd,hu⟩
    have hl := dyckN_length p
    have hd' : m < p.1.toList.length := by omega
    have hu' : m+1 < p.1.toList.length := by omega
    rw [show m+1-1=m by omega,List.getElem?_eq_getElem hd'] at hd
    rw [List.getElem?_eq_getElem hu'] at hu
    refine ⟨p.1.toList.take m,p.1.toList.drop (m+2),by rw [List.length_take]; omega,?_⟩
    have hs := List.take_append_drop m p.1.toList
    rw [List.drop_eq_getElem_cons hd',List.drop_eq_getElem_cons hu'] at hs
    simp only [Option.some.injEq] at hd hu
    rw [hd,hu] at hs
    simpa [List.append_assoc] using hs.symm

end Pantone
