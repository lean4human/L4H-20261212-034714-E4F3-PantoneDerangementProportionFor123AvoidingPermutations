import Modules.WindowReplace

open DyckStep

namespace Pantone

noncomputable def valleyTimes (w : List DyckStep) : Finset ℕ := by
  classical
  exact (Finset.range w.length).filter (ValleyAt w)

theorem mem_valleyTimes {w : List DyckStep} {t : ℕ} :
    t ∈ valleyTimes w ↔ ValleyAt w t := by
  classical
  unfold valleyTimes
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun h => ⟨(List.getElem?_eq_some_iff.mp h.2.2).choose, h⟩⟩

namespace BJSData

theorem valley_card {n : ℕ} (hn : 0 < n) (x : BJSData n) :
    (valleyTimes (dyckEquiv n x).1.toList).card = x.positions.card := by
  classical
  let f : Fin x.positions.card → ℕ := fun j =>
    x.upCoord (j.val+1) + x.downCoord (j.val+1)
  have hf : Function.Injective f := by
    apply StrictMono.injective
    intro a b hab
    have h := x.coords_strict hn (k := a.val+1) (l := b.val+1)
      (by exact Nat.add_lt_add_right hab 1) (by have := b.isLt; omega)
    change x.upCoord (a.val+1) + x.downCoord (a.val+1) <
      x.upCoord (b.val+1) + x.downCoord (b.val+1)
    omega
  have he : valleyTimes (dyckEquiv n x).1.toList = Finset.univ.map ⟨f, hf⟩ := by
    ext t
    rw [mem_valleyTimes, valley_iff_coord hn x, Finset.mem_map]
    constructor
    · rintro ⟨k, hk, hkr, rfl⟩
      refine ⟨⟨k-1, by omega⟩, Finset.mem_univ _, ?_⟩
      change x.upCoord (k-1+1) + x.downCoord (k-1+1) = _
      rw [show k-1+1=k by omega]
    · rintro ⟨j, _, rfl⟩
      exact ⟨j.val+1, by omega, by have := j.isLt; omega, rfl⟩
  rw [he, Finset.card_map, Finset.card_univ, Fintype.card_fin]

end BJSData

theorem prefix_counts_at {w : List DyckStep} {t : ℕ} (ht : t ≤ w.length) :
    (w.take t).count U + (w.take t).count D = t := by
  rw [count_length, List.length_take, min_eq_left ht]

theorem window_affected_coords (p z q : List DyckStep) (n t : ℕ)
    (hp : p.length = n-1) (hn : 0 < n)
    (ht₁ : p.length ≤ t) (ht₂ : t ≤ p.length+z.length)
    (hh : p.count D + 2*z.length + 3 ≤ p.count U) :
    2*((p++z++q).take t).count D < n ∧
      n < 2*((p++z++q).take t).count U := by
  have h := window_prefix_high p z q t (z.length+3) ht₁ ht₂ (by omega)
  have htlen : t ≤ (p++z++q).length := by simp; omega
  have hc := prefix_counts_at htlen
  omega

theorem card_filter_ge_add_rank {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    (s.filter (i ≤ ·)).card + rankBelow s i = s.card := by
  classical
  unfold rankBelow
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext j
    simp
    exact ⟨fun h => h.elim And.left And.left, fun h => by
      rcases le_or_gt i j with hj | hj
      · exact Or.inl ⟨h, hj⟩
      · exact Or.inr ⟨h, hj⟩⟩
  · exact Finset.disjoint_left.mpr (by
      intro j hj hj'
      exact not_lt_of_ge (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hj').2)

theorem window_lowerAnti_invariant {n : ℕ} (hn : 0 < n) (x y : BJSData n)
    (p z z' q : List DyckStep)
    (hx : (BJSData.dyckEquiv n x).1.toList = p++z++q)
    (hy : (BJSData.dyckEquiv n y).1.toList = p++z'++q)
    (hp : p.length = n-1)
    (hu : z.count U = z'.count U) (hd : z.count D = z'.count D)
    (hh : p.count D + 2*z.length + 3 ≤ p.count U)
    (hc : (valleyTimes (p++z++q)).card = (valleyTimes (p++z'++q)).card)
    (i : Fin n) (hi : i.rev ≤ i) :
    x.toPerm i = i.rev ↔ y.toPerm i = i.rev := by
  have hlen := window_length_eq hu hd
  have hcard : x.positions.card = y.positions.card := by
    rw [← BJSData.valley_card hn x, ← BJSData.valley_card hn y, hx, hy, hc]
  have hival : n ≤ 2*i.val+1 := by
    change i.rev.val ≤ i.val at hi
    rw [Fin.val_rev] at hi
    have := i.isLt
    omega
  have hjval : 2*i.rev.val < n := by
    rw [Fin.val_rev]
    have := i.isLt
    omega
  have hpos : ∀ j : Fin n, i ≤ j → (j ∈ x.positions ↔ j ∈ y.positions) := by
    intro j hj
    rw [BJSData.pos_mem_iff_valley hn x, BJSData.pos_mem_iff_valley hn y, hx, hy]
    have hji : i.val ≤ j.val := hj
    constructor
    · rintro ⟨t, hv, ht⟩
      have hout : t < p.length ∨ p.length+z.length < t := by
        by_contra h
        push Not at h
        have hz := window_affected_coords p z q n t hp hn h.1 h.2 hh
        omega
      refine ⟨t, (window_valley_outside p z z' q hlen t hout).mp hv, ?_⟩
      rw [← window_prefix_count_outside p z z' q hu hd t (by omega) D]
      exact ht
    · rintro ⟨t, hv, ht⟩
      have hout : t < p.length ∨ p.length+z.length < t := by
        by_contra h
        push Not at h
        have hz := window_affected_coords p z' q n t hp hn h.1 (by omega) (by omega)
        omega
      refine ⟨t, (window_valley_outside p z z' q hlen t hout).mpr hv, ?_⟩
      rw [window_prefix_count_outside p z z' q hu hd t (by omega) D]
      exact ht
  have himg : ∀ j : Fin n, j ≤ i.rev → (j ∈ x.images ↔ j ∈ y.images) := by
    intro j hj
    rw [BJSData.img_mem_iff_valley hn x, BJSData.img_mem_iff_valley hn y, hx, hy]
    have hji : j.val ≤ i.rev.val := hj
    constructor
    · rintro ⟨t, hv, ht⟩
      have hout : t < p.length ∨ p.length+z.length < t := by
        by_contra h
        push Not at h
        have hz := window_affected_coords p z q n t hp hn h.1 h.2 hh
        omega
      refine ⟨t, (window_valley_outside p z z' q hlen t hout).mp hv, ?_⟩
      rw [← window_prefix_count_outside p z z' q hu hd t (by omega) U]
      exact ht
    · rintro ⟨t, hv, ht⟩
      have hout : t < p.length ∨ p.length+z.length < t := by
        by_contra h
        push Not at h
        have hz := window_affected_coords p z' q n t hp hn h.1 (by omega) (by omega)
        omega
      refine ⟨t, (window_valley_outside p z z' q hlen t hout).mpr hv, ?_⟩
      rw [window_prefix_count_outside p z z' q hu hd t (by omega) U]
      exact ht
  have hposRank : rankBelow x.positions i = rankBelow y.positions i := by
    have he : x.positions.filter (i ≤ ·) = y.positions.filter (i ≤ ·) := by
      ext j
      simp only [Finset.mem_filter]
      by_cases hj : i ≤ j
      · simp [hj, hpos j hj]
      · simp [hj]
    have h₁ := card_filter_ge_add_rank x.positions i
    have h₂ := card_filter_ge_add_rank y.positions i
    rw [he] at h₁
    omega
  have himgRank : rankBelow x.images i.rev = rankBelow y.images i.rev := by
    unfold rankBelow
    congr 1
    ext j
    simp only [Finset.mem_filter]
    by_cases hj : j < i.rev
    · simp [hj, himg j (le_of_lt hj)]
    · simp [hj]
  exact BJSData.lowerAnti_iff_of_ranks x y i hi (hpos i le_rfl)
    (himg i.rev le_rfl) hposRank himgRank

end Pantone
