import Modules.BJSRuns

open DyckStep

namespace Pantone

def rankBelow {n : ℕ} (s : Finset (Fin n)) (i : Fin n) : ℕ :=
  (s.filter (· < i)).card

theorem rankBelow_orderEmb {n k : ℕ} (s : Finset (Fin n)) (h : s.card = k)
    (i : Fin k) : rankBelow s (s.orderEmbOfFin h i) = i.val := by
  have he : s.filter (· < s.orderEmbOfFin h i) =
      (Finset.Iio i).map (s.orderEmbOfFin h).toEmbedding := by
    ext a
    constructor
    · intro ha
      obtain ⟨j, hj⟩ := (s.orderIsoOfFin h).surjective
        ⟨a, (Finset.mem_filter.mp ha).1⟩
      have hja := congrArg Subtype.val hj
      change s.orderEmbOfFin h j = a at hja
      apply Finset.mem_map.mpr
      refine ⟨j, ?_, hja⟩
      rw [Finset.mem_Iio, ← (s.orderEmbOfFin h).lt_iff_lt, hja]
      exact (Finset.mem_filter.mp ha).2
    · intro ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp ha
      exact Finset.mem_filter.mpr ⟨s.orderEmbOfFin_mem h j,
        (s.orderEmbOfFin h).strictMono (Finset.mem_Iio.mp hj)⟩
  rw [rankBelow, he, Finset.card_map, Fin.card_Iio]

theorem rankBelow_compl {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    rankBelow s i + rankBelow sᶜ i = i.val := by
  unfold rankBelow
  rw [← Finset.card_union_of_disjoint]
  · convert Fin.card_Iio i using 1
    congr 1
    ext j
    simp
    tauto
  · exact Finset.disjoint_left.mpr (by
      intro j hj hj'
      exact (Finset.mem_compl.mp (Finset.mem_filter.mp hj').1)
        (Finset.mem_filter.mp hj).1)

namespace BJSData

theorem lowerMatch_iff_rank {n : ℕ} (x : BJSData n) {i j : Fin n}
    (hi : i ∉ x.positions) (hj : j ∉ x.images) :
    x.toPerm i = j ↔ rankBelow x.positionsᶜ i = rankBelow x.imagesᶜ j := by
  let I : ↥(x.positionsᶜ : Finset (Fin n)) := ⟨i, Finset.mem_compl.mpr hi⟩
  let J : ↥(x.imagesᶜ : Finset (Fin n)) := ⟨j, Finset.mem_compl.mpr hj⟩
  obtain ⟨a, ha⟩ := (x.positionsᶜ.orderIsoOfFin rfl).surjective I
  obtain ⟨b, hb⟩ := (x.imagesᶜ.orderIsoOfFin x.compl_card.symm).surjective J
  have ha' := congrArg Subtype.val ha
  have hb' := congrArg Subtype.val hb
  change x.positionsᶜ.orderEmbOfFin rfl a = i at ha'
  change x.imagesᶜ.orderEmbOfFin x.compl_card.symm b = j at hb'
  rw [← ha', ← hb', rankBelow_orderEmb, rankBelow_orderEmb]
  rw [toPerm_lower x (by rw [ha']; exact hi)]
  have hm : (x.lowerMatch (x.positionsᶜ.orderIsoOfFin rfl a) : Fin n) =
      x.imagesᶜ.orderEmbOfFin x.compl_card.symm a := by
    simp [lowerMatch]
  change (x.lowerMatch (x.positionsᶜ.orderIsoOfFin rfl a) : Fin n) =
    x.imagesᶜ.orderEmbOfFin x.compl_card.symm b ↔ a.val = b.val
  rw [hm]
  exact ⟨fun h => congrArg Fin.val ((x.imagesᶜ.orderEmbOfFin x.compl_card.symm).injective h),
    fun h => congrArg (x.imagesᶜ.orderEmbOfFin x.compl_card.symm) (Fin.ext h)⟩

end BJSData

theorem runsWord_length_count (rs : List Run) :
    (runsWord rs).length = upSum rs + downSum rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change (runWord r ++ runsWord rs).length = _
    rw [List.length_append, runWord_length, ih]
    simp [upSum, downSum]
    omega

theorem runsWord_splitAt (rs : List Run) (k : ℕ) :
    runsWord rs = runsWord (rs.take k) ++ runsWord (rs.drop k) := by
  unfold runsWord
  rw [← List.flatMap_append, List.take_append_drop]

theorem runsWord_prefix_counts (rs : List Run) (k : ℕ) :
    let t := upSum (rs.take k) + downSum (rs.take k)
    ((runsWord rs).take t).count U = upSum (rs.take k) ∧
      ((runsWord rs).take t).count D = downSum (rs.take k) := by
  dsimp
  rw [← runsWord_length_count (rs.take k), runsWord_splitAt rs k,
    List.take_append_length]
  exact runsWord_count (rs.take k)

namespace BJSData

theorem valley_iff_prefix_coord {n : ℕ} (hn : 0 < n) (x : BJSData n) (t : ℕ) :
    ValleyAt (dyckEquiv n x).1.toList t ↔
      ∃ k, 0 < k ∧ k ≤ x.positions.card ∧
        x.upCoord k + x.downCoord k = t ∧
        ((dyckEquiv n x).1.toList.take t).count U = x.upCoord k ∧
        ((dyckEquiv n x).1.toList.take t).count D = x.downCoord k := by
  constructor
  · intro hv
    obtain ⟨k, hk, hkr, ht⟩ := (valley_iff_coord hn x t).mp hv
    have hp := x.toRuns_partial hn k (by omega)
    have hc := runsWord_prefix_counts x.toRuns k
    dsimp at hc
    rw [hp.1, hp.2, ht] at hc
    exact ⟨k, hk, hkr, ht, hc⟩
  · rintro ⟨k, hk, hkr, ht, _⟩
    exact (valley_iff_coord hn x t).mpr ⟨k, hk, hkr, ht⟩

end BJSData
end Pantone

namespace Pantone
namespace BJSData

theorem lowerAnti_iff_of_ranks {n : ℕ} (x y : BJSData n) (i : Fin n)
    (hi : i.rev ≤ i)
    (hp : i ∈ x.positions ↔ i ∈ y.positions)
    (hq : i.rev ∈ x.images ↔ i.rev ∈ y.images)
    (hrp : rankBelow x.positions i = rankBelow y.positions i)
    (hrq : rankBelow x.images i.rev = rankBelow y.images i.rev) :
    x.toPerm i = i.rev ↔ y.toPerm i = i.rev := by
  have hxp : rankBelow x.positionsᶜ i = rankBelow y.positionsᶜ i := by
    have h₁ := rankBelow_compl x.positions i
    have h₂ := rankBelow_compl y.positions i
    omega
  have hxq : rankBelow x.imagesᶜ i.rev = rankBelow y.imagesᶜ i.rev := by
    have h₁ := rankBelow_compl x.images i.rev
    have h₂ := rankBelow_compl y.images i.rev
    omega
  by_cases hix : i ∈ x.positions
  · have hiy := hp.mp hix
    have hx := (x.toPerm_excedance i).mpr hix
    have hy := (y.toPerm_excedance i).mpr hiy
    exact ⟨fun h => (not_lt_of_ge hi (h ▸ hx)).elim,
      fun h => (not_lt_of_ge hi (h ▸ hy)).elim⟩
  · have hiy : i ∉ y.positions := fun h => hix (hp.mpr h)
    by_cases hjx : i.rev ∈ x.images
    · have hjy := hq.mp hjx
      have hx : x.toPerm i ∉ x.images := by
        rw [toPerm_lower x hix]
        exact Finset.mem_compl.mp (x.lowerMatch ⟨i, Finset.mem_compl.mpr hix⟩).2
      have hy : y.toPerm i ∉ y.images := by
        rw [toPerm_lower y hiy]
        exact Finset.mem_compl.mp (y.lowerMatch ⟨i, Finset.mem_compl.mpr hiy⟩).2
      exact ⟨fun h => (hx (h ▸ hjx)).elim, fun h => (hy (h ▸ hjy)).elim⟩
    · have hjy : i.rev ∉ y.images := fun h => hjx (hq.mpr h)
      rw [lowerMatch_iff_rank x hix hjx, lowerMatch_iff_rank y hiy hjy, hxp, hxq]

theorem pos_mem_iff_valley {n : ℕ} (hn : 0 < n) (x : BJSData n) (i : Fin n) :
    i ∈ x.positions ↔
      ∃ t, ValleyAt (dyckEquiv n x).1.toList t ∧
        ((dyckEquiv n x).1.toList.take t).count D = i.val+1 := by
  constructor
  · intro hi
    obtain ⟨j, hj⟩ := (x.positions.orderIsoOfFin rfl).surjective ⟨i, hi⟩
    let k := j.val+1
    have hk : 0 < k := by dsimp [k]; omega
    have hkr : k ≤ x.positions.card := by dsimp [k]; omega
    have hd : x.downCoord k = i.val+1 := by
      rw [downCoord_inside x hk hkr]
      have h := congrArg Subtype.val hj
      change x.positions.orderEmbOfFin rfl j = i at h
      simp [k, h]
    let t := x.upCoord k + x.downCoord k
    have hv : ValleyAt (dyckEquiv n x).1.toList t :=
      (valley_iff_coord hn x t).mpr ⟨k, hk, hkr, rfl⟩
    have hc := runsWord_prefix_counts x.toRuns k
    dsimp at hc
    have hp := x.toRuns_partial hn k (by omega)
    rw [hp.1, hp.2] at hc
    exact ⟨t, hv, hc.2.trans hd⟩
  · rintro ⟨t, hv, hd⟩
    obtain ⟨k, hk, hkr, _, _, hc⟩ := (valley_iff_prefix_coord hn x t).mp hv
    rw [hd, downCoord_inside x hk hkr] at hc
    let j : Fin x.positions.card := ⟨k-1, by omega⟩
    have hji : x.positions.orderEmbOfFin rfl j = i := by
      apply Fin.ext
      change i.val+1 = (x.positions.orderEmbOfFin rfl j).val+1 at hc
      omega
    rw [← hji]
    exact x.positions.orderEmbOfFin_mem rfl j

theorem img_mem_iff_valley {n : ℕ} (hn : 0 < n) (x : BJSData n) (i : Fin n) :
    i ∈ x.images ↔
      ∃ t, ValleyAt (dyckEquiv n x).1.toList t ∧
        ((dyckEquiv n x).1.toList.take t).count U = i.val := by
  constructor
  · intro hi
    obtain ⟨j, hj⟩ := (x.images.orderIsoOfFin x.card_eq.symm).surjective ⟨i, hi⟩
    let k := j.val+1
    have hk : 0 < k := by dsimp [k]; omega
    have hkr : k ≤ x.positions.card := by dsimp [k]; omega
    have hu : x.upCoord k = i.val := by
      rw [upCoord_inside x hk hkr]
      have h := congrArg Subtype.val hj
      change x.images.orderEmbOfFin x.card_eq.symm j = i at h
      simp [k, h]
    let t := x.upCoord k + x.downCoord k
    have hv : ValleyAt (dyckEquiv n x).1.toList t :=
      (valley_iff_coord hn x t).mpr ⟨k, hk, hkr, rfl⟩
    have hc := runsWord_prefix_counts x.toRuns k
    dsimp at hc
    have hp := x.toRuns_partial hn k (by omega)
    rw [hp.1, hp.2] at hc
    exact ⟨t, hv, hc.1.trans hu⟩
  · rintro ⟨t, hv, hu⟩
    obtain ⟨k, hk, hkr, _, hc, _⟩ := (valley_iff_prefix_coord hn x t).mp hv
    rw [hu, upCoord_inside x hk hkr] at hc
    let j : Fin x.positions.card := ⟨k-1, by omega⟩
    have hji : x.images.orderEmbOfFin x.card_eq.symm j = i := Fin.ext hc.symm
    rw [← hji]
    exact x.images.orderEmbOfFin_mem x.card_eq.symm j

end BJSData
end Pantone
