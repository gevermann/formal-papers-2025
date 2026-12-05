module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Prosenjit Bose, Chaeyoon
   Chung, Jean-Lou De Carufel, John Iacono, Anil Maheshwari, Saeed Odak, Michiel Smid, Csaba D.
   Tóth, "Closest Pair Queries in Vertical Slabs and Tight Bounds on the Number of Possible
   Answers", arXiv:2502.17600, https://arxiv.org/abs/2502.17600. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17600.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Dimension Monotonicity and General-Position Perturbation (`arXiv:2502.17600`)

This module provides two structural tools supporting the lower-bound constructions of Section 3:

1. **Dimension monotonicity** (`maxClosestPairs_mono_dim`, `main.tex:509-511`): isometric
   embedding `ℝ^2 ↪ ℝ^d` (`d ≥ 2`) preserves first coordinates and Euclidean distances, so
   `f_2(n, m) ≤ f_d(n, m)`.
2. **Coordinate-2 perturbation** (`exists_generalPosition_card_slabClosestPairs_ge`): any finite
   planar set `S ⊆ ℝ^2` with distinct first coordinates can be perturbed arbitrarily slightly in
   its second coordinate to obtain distinct pairwise distances while preserving all first
   coordinates and every strictly unique slab closest pair.
-/

public section

namespace Papers.arxiv_2502_17600

/-! ### Dimension monotonicity: `f_2(n, m) ≤ f_d(n, m)` for `2 ≤ d` -/

/-- Isometric embedding `ℝ^2 ↪ ℝ^d` (`d ≥ 2`) padding trailing coordinates with `0`. -/
noncomputable def embedTwo {d : ℕ} (_hd : 2 ≤ d) (p : Point 2) : Point d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun j ↦
    if hj : j.val < 2 then p ⟨j.val, hj⟩ else 0

theorem firstCoord_embedTwo {d : ℕ} (hd : 2 ≤ d) (p : Point 2) :
    firstCoord (by omega : 0 < d) (embedTwo hd p) = firstCoord (by omega : 0 < 2) p := by
  simp [firstCoord_eq_coord, embedTwo]

theorem dist_embedTwo {d : ℕ} (hd : 2 ≤ d) (p q : Point 2) :
    dist (embedTwo hd p) (embedTwo hd q) = dist p q := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  have h0 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hsum : ∑ j : Fin d, dist (embedTwo hd p j) (embedTwo hd q j) ^ 2 =
      dist (p 0) (q 0) ^ 2 + dist (p 1) (q 1) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin d))]
    rw [← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨h0.symm, Finset.mem_univ (⟨1, by omega⟩ : Fin d)⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin d)).erase ⟨1, by omega⟩,
        dist (embedTwo hd p j) (embedTwo hd q j) ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_erase, Finset.mem_erase] at hj
      have hj2 : ¬ j.val < 2 := by
        intro hlt
        have : j.val = 0 ∨ j.val = 1 := by omega
        rcases this with h0' | h1'
        · exact hj.2.1 (Fin.ext h0')
        · exact hj.1 (Fin.ext h1')
      have hjeq : embedTwo hd p j = 0 ∧ embedTwo hd q j = 0 := by
        simp [embedTwo, show ¬ j.val ≤ 1 by omega]
      rw [hjeq.1, hjeq.2]
      simp
    rw [hrest, add_zero]
    simp [embedTwo]
  rw [hsum, Fin.sum_univ_two]

theorem embedTwo_injective {d : ℕ} (hd : 2 ≤ d) : Function.Injective (embedTwo hd) := by
  intro p q hpq
  have hdist : dist p q = 0 := by rw [← dist_embedTwo hd, hpq, dist_self]
  exact dist_eq_zero.mp hdist

/-- Lower bounds in `ℝ^2` lift directly to every dimension `d ≥ 2` (`main.tex:509-511`). -/
theorem maxClosestPairs_mono_dim {d : ℕ} (hd : 2 ≤ d) (n m : ℕ) :
    maxClosestPairs 2 (by omega) n m ≤ maxClosestPairs d (by omega) n m := by
  classical
  obtain ⟨S, hcard, hgp, heq⟩ :=
    exists_inGeneralPosition_card_eq_maxClosestPairs (by omega : 0 < 2) n m
  let T : Finset (Point d) := S.image (embedTwo hd)
  have hTcard : T.card = n := by
    rw [Finset.card_image_of_injective _ (embedTwo_injective hd), hcard]
  have hTgp : InGeneralPosition (by omega : 0 < d) T := by
    refine ⟨?_, ?_⟩
    · intro p hp q hq hpq
      rcases Finset.mem_image.mp hp with ⟨p', hp', rfl⟩
      rcases Finset.mem_image.mp hq with ⟨q', hq', rfl⟩
      rw [firstCoord_embedTwo, firstCoord_embedTwo]
      exact hgp.1 p' hp' q' hq' (fun h ↦ hpq (congrArg _ h))
    · intro p₁ hp₁ q₁ hq₁ p₂ hp₂ q₂ hq₂ h₁ h₂ hdist
      rcases Finset.mem_image.mp hp₁ with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_image.mp hq₁ with ⟨b₁, hb₁, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨a₂, ha₂, rfl⟩
      rcases Finset.mem_image.mp hq₂ with ⟨b₂, hb₂, rfl⟩
      rw [dist_embedTwo, dist_embedTwo] at hdist
      have hs := hgp.2 a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂
        (fun h ↦ h₁ (congrArg _ h)) (fun h ↦ h₂ (congrArg _ h)) hdist
      exact congrArg (Sym2.map (embedTwo hd)) hs
  have hTle : (slabClosestPairs (by omega : 0 < d) T m).card ≤ maxClosestPairs d (by omega) n m :=
    card_slabClosestPairs_le_maxClosestPairs (by omega : 0 < d) hTcard hTgp
  rw [← heq]
  by_cases hm0 : m = 0
  · subst hm0
    have h0 : (slabClosestPairs (by omega : 0 < 2) S 0).card ≤ 0 := by
      simpa using card_slabClosestPairs_le_choose (by omega : 0 < 2) S 0
    omega
  · have hm : 1 ≤ m := by omega
    obtain ⟨a, ha⟩ := exists_isSlabPartition (by omega : 0 < 2) hgp.1 hm
    have hslabOpen : ∀ x y : ℝ,
        slabPointsOpen (by omega : 0 < d) T x y =
          (slabPointsOpen (by omega : 0 < 2) S x y).image (embedTwo hd) := by
      intro x y
      ext u
      constructor
      · intro hu
        rcases (mem_slabPointsOpen (by omega)).mp hu with ⟨huT, h1, h2⟩
        rcases Finset.mem_image.mp huT with ⟨p, hpS, rfl⟩
        rw [firstCoord_embedTwo] at h1 h2
        exact Finset.mem_image.mpr ⟨p, (mem_slabPointsOpen (by omega)).mpr ⟨hpS, h1, h2⟩, rfl⟩
      · intro hu
        rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
        rcases (mem_slabPointsOpen (by omega)).mp hp with ⟨hpS, h1, h2⟩
        rw [mem_slabPointsOpen, firstCoord_embedTwo]
        exact ⟨Finset.mem_image_of_mem _ hpS, h1, h2⟩
    have haT : IsSlabPartition (by omega : 0 < d) T m a := by
      refine ⟨ha.1, fun i ↦ ?_⟩
      rw [hslabOpen, Finset.card_image_of_injective _ (embedTwo_injective hd), ha.2 i,
        hTcard, hcard]
    rw [slabClosestPairs_eq_with (by omega) hgp.1 hm ha]
    rw [slabClosestPairs_eq_with (by omega) hTgp.1 hm haT] at hTle
    have hmap_sub : (slabClosestPairsWith (by omega) S m a).image (Sym2.map (embedTwo hd)) ⊆
        slabClosestPairsWith (by omega) T m a := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
      rw [mem_slabClosestPairsWith] at he' ⊢
      rcases he' with ⟨i, j, hij, hcp⟩
      refine ⟨i, j, hij, ?_⟩
      rw [slabClosestPair_eq_some_iff] at hcp ⊢
      rcases hcp with ⟨p, hp, q, hq, hpq, rfl, hmin⟩
      rcases (mem_slabPoints (by omega)).mp hp with ⟨hpS, hp1, hp2⟩
      rcases (mem_slabPoints (by omega)).mp hq with ⟨hqS, hq1, hq2⟩
      refine ⟨embedTwo hd p, (mem_slabPoints (by omega)).mpr
          ⟨Finset.mem_image_of_mem _ hpS, by simpa [firstCoord_embedTwo] using hp1,
            by simpa [firstCoord_embedTwo] using hp2⟩,
        embedTwo hd q, (mem_slabPoints (by omega)).mpr
          ⟨Finset.mem_image_of_mem _ hqS, by simpa [firstCoord_embedTwo] using hq1,
            by simpa [firstCoord_embedTwo] using hq2⟩,
        fun h ↦ hpq (embedTwo_injective hd h), rfl, ?_⟩
      intro u hu v hv huv hne
      rcases (mem_slabPoints (by omega)).mp hu with ⟨huT, hu1, hu2⟩
      rcases (mem_slabPoints (by omega)).mp hv with ⟨hvT, hv1, hv2⟩
      rcases Finset.mem_image.mp huT with ⟨u', hu'S, rfl⟩
      rcases Finset.mem_image.mp hvT with ⟨v', hv'S, rfl⟩
      rw [firstCoord_embedTwo] at hu1 hu2 hv1 hv2
      rw [dist_embedTwo, dist_embedTwo]
      apply hmin u' ((mem_slabPoints (by omega)).mpr ⟨hu'S, hu1, hu2⟩)
        v' ((mem_slabPoints (by omega)).mpr ⟨hv'S, hv1, hv2⟩)
        (fun h ↦ huv (congrArg _ h))
      intro hsym
      exact hne (congrArg (Sym2.map (embedTwo hd)) hsym)
    have hcard_eq : ((slabClosestPairsWith (by omega) S m a).image
        (Sym2.map (embedTwo hd))).card = (slabClosestPairsWith (by omega) S m a).card :=
      Finset.card_image_of_injective _ (Sym2.map.injective (embedTwo_injective hd))
    exact le_trans (hcard_eq ▸ Finset.card_le_card hmap_sub) hTle

/-! ### Infinitesimal coordinate-2 perturbation to distinct pairwise distances -/

/-- Perturb a point `p ∈ ℝ^2` by adding `t` to its second coordinate, preserving `firstCoord`. -/
private noncomputable def shiftY (p : Point 2) (t : ℝ) : Point 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p 0, p 1 + t]

private theorem firstCoord_shiftY (p : Point 2) (t : ℝ) :
    firstCoord (by omega : 0 < 2) (shiftY p t) = firstCoord (by omega : 0 < 2) p := by
  simp [firstCoord_eq_coord, shiftY]

private theorem dist_shiftY_self (p : Point 2) (t : ℝ) :
    dist (shiftY p t) p = |t| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [shiftY, Real.sqrt_sq_eq_abs]

private theorem dist_sq_shiftY (p q : Point 2) (t : ℝ) :
    dist (shiftY p t) q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 + t - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [shiftY, Real.dist_eq]

/-- Any finite point set `S ⊆ ℝ^2` with distinct first coordinates admits an arbitrarily small
perturbation along coordinate 2 that preserves all first coordinates and achieves distinct
pairwise distances. -/
theorem exists_perturbation_distinct_dist {S : Finset (Point 2)}
    (hS : DistinctFirstCoord (by omega : 0 < 2) S) {η : ℝ} (hη : 0 < η) :
    ∃ f : Point 2 → Point 2,
      (∀ p ∈ S, firstCoord (by omega : 0 < 2) (f p) = firstCoord (by omega : 0 < 2) p) ∧
      (∀ p ∈ S, dist (f p) p < η) ∧
      Set.InjOn f S ∧
      InGeneralPosition (by omega : 0 < 2) (S.image f) := by
  classical
  suffices hstrong : ∀ T : Finset (Point 2), DistinctFirstCoord (by omega : 0 < 2) T →
      ∃ f : Point 2 → Point 2,
        (∀ p ∈ T, firstCoord (by omega : 0 < 2) (f p) = firstCoord (by omega : 0 < 2) p) ∧
        (∀ p ∈ T, dist (f p) p < η) ∧
        (∀ p ∈ T, ∀ q ∈ T, p ≠ q → (f p) 1 ≠ (f q) 1) ∧
        DistinctPairwiseDist (T.image f) by
    obtain ⟨f, hfc, hdist, _, hdpd⟩ := hstrong S hS
    have hinj : Set.InjOn f S := by
      intro p hp q hq hf
      by_contra hpq
      have h1 : firstCoord (by omega : 0 < 2) (f p) = firstCoord (by omega : 0 < 2) (f q) :=
        congrArg _ hf
      rw [hfc p hp, hfc q hq] at h1
      exact hS p hp q hq hpq h1
    refine ⟨f, hfc, hdist, hinj, ?_, hdpd⟩
    intro u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨q, hq, rfl⟩
    rw [hfc p hp, hfc q hq]
    exact hS p hp q hq (fun h ↦ huv (congrArg f h))
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨id, by simp, by simp, by simp, by intro _ h; simp at h⟩
  | @insert p T hpT ih =>
    intro hTp
    have hT : DistinctFirstCoord (by omega : 0 < 2) T := hTp.subset (Finset.subset_insert p T)
    obtain ⟨f, hfc, hdist, hY, hdpd⟩ := ih hT
    let Q := T.image f
    let badY : Set ℝ := ⋃ q ∈ Q, { q 1 - p 1 }
    let badEq : Set ℝ :=
      ⋃ q₁ ∈ Q, ⋃ q₂ ∈ Q, ⋃ q₃ ∈ Q,
        { t : ℝ | dist (shiftY p t) q₁ ^ 2 = dist q₂ q₃ ^ 2 }
    let badIso : Set ℝ :=
      ⋃ q₁ ∈ Q, ⋃ q₂ ∈ Q,
        if q₁ ≠ q₂ then { t : ℝ | dist (shiftY p t) q₁ ^ 2 = dist (shiftY p t) q₂ ^ 2 } else ∅
    have hfinY : badY.Finite :=
      Set.Finite.biUnion Q.finite_toSet fun _ _ ↦ Set.finite_singleton _
    have hfinEq : badEq.Finite := by
      refine Set.Finite.biUnion Q.finite_toSet fun q₁ _ ↦
        Set.Finite.biUnion Q.finite_toSet fun q₂ _ ↦
          Set.Finite.biUnion Q.finite_toSet fun q₃ _ ↦ ?_
      let c : ℝ := dist q₂ q₃ ^ 2 - (p 0 - q₁ 0) ^ 2
      have hsub : { t : ℝ | dist (shiftY p t) q₁ ^ 2 = dist q₂ q₃ ^ 2 } ⊆
          { q₁ 1 - p 1 + Real.sqrt c, q₁ 1 - p 1 - Real.sqrt c } := by
        intro t ht
        rw [Set.mem_ofPred_eq, dist_sq_shiftY] at ht
        have hsq : (p 1 + t - q₁ 1) ^ 2 = c := by dsimp [c]; linarith
        have hc0 : 0 ≤ c := by rw [← hsq]; positivity
        have hsq2 : (p 1 + t - q₁ 1) ^ 2 = Real.sqrt c ^ 2 := by
          rw [hsq, Real.sq_sqrt hc0]
        rw [Set.mem_insert_iff, Set.mem_singleton_iff]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq2 with hpos | hneg
        · left; linarith
        · right; linarith
      exact (Set.toFinite _).subset hsub
    have hfinIso : badIso.Finite := by
      refine Set.Finite.biUnion Q.finite_toSet fun q₁ hq₁ ↦
        Set.Finite.biUnion Q.finite_toSet fun q₂ hq₂ ↦ ?_
      split_ifs with hne
      · rcases Finset.mem_image.mp hq₁ with ⟨a₁, ha₁, rfl⟩
        rcases Finset.mem_image.mp hq₂ with ⟨a₂, ha₂, rfl⟩
        have ha12 : a₁ ≠ a₂ := fun h ↦ hne (congrArg f h)
        have hy12 : (f a₁) 1 ≠ (f a₂) 1 := hY a₁ ha₁ a₂ ha₂ ha12
        have hslope : (2 * ((f a₂) 1 - (f a₁) 1)) ≠ 0 := by
          intro h; apply hy12; linarith
        let num : ℝ := ((p 0 - (f a₂) 0) ^ 2 + (p 1 - (f a₂) 1) ^ 2) -
          ((p 0 - (f a₁) 0) ^ 2 + (p 1 - (f a₁) 1) ^ 2)
        have hsub : { t : ℝ | dist (shiftY p t) (f a₁) ^ 2 = dist (shiftY p t) (f a₂) ^ 2 } ⊆
            { num / (2 * ((f a₂) 1 - (f a₁) 1)) } := by
          intro t ht
          rw [Set.mem_ofPred_eq, dist_sq_shiftY, dist_sq_shiftY] at ht
          rw [Set.mem_singleton_iff, eq_div_iff hslope]
          dsimp only [num]
          linarith
        exact (Set.finite_singleton _).subset hsub
      · exact Set.finite_empty
    have hfin : (badY ∪ badEq ∪ badIso).Finite := (hfinY.union hfinEq).union hfinIso
    have hinf : (Set.Ioo (0 : ℝ) η).Infinite := Set.Ioo_infinite hη
    obtain ⟨t, htIoo, htNotBad⟩ := (hinf.sdiff hfin).nonempty
    have htY : t ∉ badY := fun h ↦ htNotBad (Or.inl (Or.inl h))
    have htEq : t ∉ badEq := fun h ↦ htNotBad (Or.inl (Or.inr h))
    have htIso : t ∉ badIso := fun h ↦ htNotBad (Or.inr h)
    let f' : Point 2 → Point 2 := Function.update f p (shiftY p t)
    have hf'_p : f' p = shiftY p t := Function.update_self p _ f
    have hf'_T : ∀ x ∈ T, f' x = f x := fun x hx ↦
      Function.update_of_ne (fun h : x = p ↦ hpT (h ▸ hx)) _ f
    have hY_p : ∀ x ∈ T, (shiftY p t) 1 ≠ (f x) 1 := by
      intro x hx heq
      apply htY
      refine Set.mem_iUnion₂.mpr ⟨f x, Finset.mem_image_of_mem f hx, ?_⟩
      simp only [Set.mem_singleton_iff, shiftY] at heq ⊢
      have h1 : p 1 + t = (f x) 1 := by simpa using heq
      linarith
    refine ⟨f', ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxT
      · rw [hf'_p, firstCoord_shiftY]
      · rw [hf'_T x hxT, hfc x hxT]
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxT
      · rw [hf'_p, dist_shiftY_self, abs_of_pos htIoo.1]
        exact htIoo.2
      · rw [hf'_T x hxT]; exact hdist x hxT
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hxT <;>
        rcases Finset.mem_insert.mp hy with rfl | hyT
      · exact absurd rfl hxy
      · rw [hf'_p, hf'_T y hyT]; exact hY_p y hyT
      · rw [hf'_T x hxT, hf'_p]; exact (hY_p x hxT).symm
      · rw [hf'_T x hxT, hf'_T y hyT]; exact hY x hxT y hyT hxy
    · have himg : (insert p T).image f' = insert (shiftY p t) Q := by
        ext u
        simp only [Finset.mem_image, Finset.mem_insert, Q]
        constructor
        · rintro ⟨x, rfl | hxT, rfl⟩
          · exact Or.inl hf'_p
          · exact Or.inr ⟨x, hxT, (hf'_T x hxT).symm⟩
        · rintro (rfl | ⟨x, hxT, rfl⟩)
          · exact ⟨p, Or.inl rfl, hf'_p⟩
          · exact ⟨x, Or.inr hxT, hf'_T x hxT⟩
      rw [himg]
      have hne_cross : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, ∀ q₃ ∈ Q,
          dist (shiftY p t) q₁ ≠ dist q₂ q₃ := by
        intro q₁ hq₁ q₂ hq₂ q₃ hq₃ heq
        apply htEq
        refine Set.mem_iUnion₂.mpr ⟨q₁, hq₁, Set.mem_iUnion₂.mpr
          ⟨q₂, hq₂, Set.mem_iUnion₂.mpr ⟨q₃, hq₃, ?_⟩⟩⟩
        rw [Set.mem_ofPred_eq, heq]
      have hne_iso : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ →
          dist (shiftY p t) q₁ ≠ dist (shiftY p t) q₂ := by
        intro q₁ hq₁ q₂ hq₂ hq12 heq
        apply htIso
        refine Set.mem_iUnion₂.mpr ⟨q₁, hq₁, Set.mem_iUnion₂.mpr ⟨q₂, hq₂, ?_⟩⟩
        rw [ite_eq_left hq12, Set.mem_ofPred_eq, heq]
      intro u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂ h₁ h₂ hd'
      rcases Finset.mem_insert.mp hu₁ with rfl | hu₁Q <;>
        rcases Finset.mem_insert.mp hv₁ with rfl | hv₁Q <;>
        rcases Finset.mem_insert.mp hu₂ with rfl | hu₂Q <;>
        rcases Finset.mem_insert.mp hv₂ with rfl | hv₂Q
      · exact absurd rfl h₁
      · exact absurd rfl h₁
      · exact absurd rfl h₁
      · exact absurd rfl h₁
      · exact absurd rfl h₂
      · by_cases hq : v₁ = v₂
        · subst hq; rfl
        · exfalso; exact hne_iso _ hv₁Q _ hv₂Q hq hd'
      · by_cases hq : v₁ = u₂
        · subst hq; rw [Sym2.eq_swap]
        · exfalso; exact hne_iso _ hv₁Q _ hu₂Q hq (by rw [dist_comm (shiftY p t) u₂]; exact hd')
      · exfalso; exact hne_cross _ hv₁Q _ hu₂Q _ hv₂Q hd'
      · exact absurd rfl h₂
      · by_cases hq : u₁ = v₂
        · subst hq; rw [Sym2.eq_swap]
        · exfalso; exact hne_iso _ hu₁Q _ hv₂Q hq (by rw [dist_comm]; exact hd')
      · by_cases hq : u₁ = u₂
        · subst hq; rfl
        · exfalso
          exact hne_iso _ hu₁Q _ hu₂Q hq (by rw [dist_comm, dist_comm (shiftY p t)]; exact hd')
      · exfalso; exact hne_cross _ hu₁Q _ hu₂Q _ hv₂Q (by rw [dist_comm]; exact hd')
      · exact absurd rfl h₂
      · exfalso; exact hne_cross _ hv₂Q _ hu₁Q _ hv₁Q hd'.symm
      · exfalso; exact hne_cross _ hu₂Q _ hu₁Q _ hv₁Q (by rw [dist_comm]; exact hd'.symm)
      · exact hdpd _ hu₁Q _ hv₁Q _ hu₂Q _ hv₂Q h₁ h₂ hd'

/-- If `S ⊆ ℝ^2` has distinct first coordinates and a family of slabs `(a_i, a_j)` each have a
strictly unique closest pair in `S`, then `S` can be perturbed in coordinate 2 to a general-position
point set `S'` with the same cardinality and at least as many distinct slab closest pairs. -/
theorem exists_generalPosition_card_slabClosestPairs_ge {S : Finset (Point 2)}
    (hS : DistinctFirstCoord (by omega : 0 < 2) S) {m : ℕ} (hm : 1 ≤ m)
    {a : Fin (m + 1) → ℝ} (ha : IsSlabPartition (by omega : 0 < 2) S m a)
    (W : Finset (Sym2 (Point 2)))
    (hW : ∀ e ∈ W, ∃ i j : Fin (m + 1), i < j ∧
      IsUniqueClosestPair (slabPoints (by omega : 0 < 2) S (a i) (a j)) e) :
    W.card ≤ maxClosestPairs 2 (by omega) S.card m := by
  classical
  let posDiffs : Finset ℝ :=
    ((S.offDiag ×ˢ S.offDiag).filter fun x ↦ dist x.1.1 x.1.2 < dist x.2.1 x.2.2).image
      fun x ↦ (dist x.2.1 x.2.2 - dist x.1.1 x.1.2) / 4
  let η : ℝ := if hne : posDiffs.Nonempty then min 1 (posDiffs.min' hne) else 1
  have hη_pos : 0 < η := by
    dsimp only [η]
    split_ifs with hne
    · refine lt_min zero_lt_one ?_
      rw [Finset.lt_min'_iff]
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      rw [Finset.mem_filter] at hx
      linarith
    · exact zero_lt_one
  have hη_le : ∀ p ∈ S, ∀ q ∈ S, ∀ u ∈ S, ∀ v ∈ S,
      p ≠ q → u ≠ v → dist p q < dist u v → 4 * η ≤ dist u v - dist p q := by
    intro p hp q hq u hu v hv hpq huv hlt
    have hmem : (dist u v - dist p q) / 4 ∈ posDiffs := by
      refine Finset.mem_image.mpr ⟨((p, q), (u, v)), ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag, Finset.mem_offDiag]
      exact ⟨⟨⟨hp, hq, hpq⟩, ⟨hu, hv, huv⟩⟩, hlt⟩
    have hne : posDiffs.Nonempty := ⟨_, hmem⟩
    have hle1 : η ≤ (dist u v - dist p q) / 4 := by
      dsimp only [η]
      rw [dite_eq_left hne]
      exact le_trans (min_le_right _ _) (Finset.min'_le _ _ hmem)
    linarith
  obtain ⟨f, hfc, hdist, hinj, hgp⟩ := exists_perturbation_distinct_dist hS hη_pos
  set S' : Finset (Point 2) := S.image f
  have hcardS' : S'.card = S.card := Finset.card_image_of_injOn hinj
  have hslabOpen : ∀ x y : ℝ,
      slabPointsOpen (by omega : 0 < 2) S' x y =
        (slabPointsOpen (by omega : 0 < 2) S x y).image f := by
    intro x y
    ext u
    constructor
    · intro hu
      rcases (mem_slabPointsOpen (by omega)).mp hu with ⟨huS', h1, h2⟩
      rcases Finset.mem_image.mp huS' with ⟨p, hpS, rfl⟩
      rw [hfc p hpS] at h1 h2
      exact Finset.mem_image.mpr ⟨p, (mem_slabPointsOpen (by omega)).mpr ⟨hpS, h1, h2⟩, rfl⟩
    · intro hu
      rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
      rcases (mem_slabPointsOpen (by omega)).mp hp with ⟨hpS, h1, h2⟩
      rw [mem_slabPointsOpen, hfc p hpS]
      exact ⟨Finset.mem_image_of_mem _ hpS, h1, h2⟩
  have ha' : IsSlabPartition (by omega : 0 < 2) S' m a := by
    refine ⟨ha.1, fun i ↦ ?_⟩
    rw [hslabOpen, Finset.card_image_of_injOn (hinj.mono fun p hp ↦
      ((mem_slabPointsOpen (by omega)).mp hp).1), ha.2 i, hcardS']
  have hsub : W.image (Sym2.map f) ⊆ slabClosestPairs (by omega : 0 < 2) S' m := by
    rw [slabClosestPairs_eq_with (by omega) hgp.1 hm ha']
    intro e' he'
    rcases Finset.mem_image.mp he' with ⟨e, heW, rfl⟩
    rcases hW e heW with ⟨i, j, hij, p, hp, q, hq, hpq, rfl, hmin⟩
    rw [mem_slabClosestPairsWith]
    refine ⟨i, j, hij, ?_⟩
    rw [slabClosestPair_eq_some_iff]
    rcases (mem_slabPoints (by omega)).mp hp with ⟨hpS, hp1, hp2⟩
    rcases (mem_slabPoints (by omega)).mp hq with ⟨hqS, hq1, hq2⟩
    refine ⟨f p, (mem_slabPoints (by omega)).mpr
        ⟨Finset.mem_image_of_mem f hpS, by rw [hfc p hpS]; exact hp1,
          by rw [hfc p hpS]; exact hp2⟩,
      f q, (mem_slabPoints (by omega)).mpr
        ⟨Finset.mem_image_of_mem f hqS, by rw [hfc q hqS]; exact hq1,
          by rw [hfc q hqS]; exact hq2⟩,
      fun h ↦ hpq (hinj hpS hqS h), rfl, ?_⟩
    intro u' hu' v' hv' huv' hne'
    rcases (mem_slabPoints (by omega)).mp hu' with ⟨huS', hu1, hu2⟩
    rcases (mem_slabPoints (by omega)).mp hv' with ⟨hvS', hv1, hv2⟩
    rcases Finset.mem_image.mp huS' with ⟨u, huS, rfl⟩
    rcases Finset.mem_image.mp hvS' with ⟨v, hvS, rfl⟩
    rw [hfc u huS] at hu1 hu2
    rw [hfc v hvS] at hv1 hv2
    have huv : u ≠ v := fun h ↦ huv' (congrArg f h)
    have hne : s(u, v) ≠ s(p, q) := fun h ↦ hne' (congrArg (Sym2.map f) h)
    have hlt : dist p q < dist u v :=
      hmin u ((mem_slabPoints (by omega)).mpr ⟨huS, hu1, hu2⟩)
        v ((mem_slabPoints (by omega)).mpr ⟨hvS, hv1, hv2⟩) huv hne
    have hgap := hη_le p hpS q hqS u huS v hvS hpq huv hlt
    have hfp : dist (f p) p < η := hdist p hpS
    have hfq : dist (f q) q < η := hdist q hqS
    have hfu : dist (f u) u < η := hdist u huS
    have hfv : dist (f v) v < η := hdist v hvS
    have h1 : dist (f p) (f q) ≤ dist (f p) p + dist p q + dist q (f q) := by
      calc dist (f p) (f q) ≤ dist (f p) q + dist q (f q) := dist_triangle _ _ _
        _ ≤ dist (f p) p + dist p q + dist q (f q) := by linarith [dist_triangle (f p) p q]
    have h2 : dist u v ≤ dist u (f u) + dist (f u) (f v) + dist (f v) v := by
      calc dist u v ≤ dist u (f v) + dist (f v) v := dist_triangle _ _ _
        _ ≤ dist u (f u) + dist (f u) (f v) + dist (f v) v := by
            linarith [dist_triangle u (f u) (f v)]
    rw [dist_comm q (f q)] at h1
    rw [dist_comm u (f u)] at h2
    linarith
  have hW_sub_S : ∀ e ∈ W, ∀ p ∈ e, p ∈ S := by
    intro e heW p hp
    rcases hW e heW with ⟨i, j, _, u, hu, v, hv, _, rfl, _⟩
    rw [Sym2.mem_iff] at hp
    rcases hp with rfl | rfl
    · exact slabPoints_subset (by omega) S (a i) (a j) hu
    · exact slabPoints_subset (by omega) S (a i) (a j) hv
  have hcardW : (W.image (Sym2.map f)).card = W.card := by
    rw [Finset.card_image_of_injOn]
    intro e₁ he₁ e₂ he₂ heq
    induction e₁ using Sym2.ind with
    | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with
      | _ x₂ y₂ =>
        have hx₁ : x₁ ∈ S := hW_sub_S _ he₁ x₁ (by simp)
        have hy₁ : y₁ ∈ S := hW_sub_S _ he₁ y₁ (by simp)
        have hx₂ : x₂ ∈ S := hW_sub_S _ he₂ x₂ (by simp)
        have hy₂ : y₂ ∈ S := hW_sub_S _ he₂ y₂ (by simp)
        have heq' : s(f x₁, f y₁) = s(f x₂, f y₂) := heq
        rw [Sym2.eq_iff] at heq'
        rcases heq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hinj hx₁ hx₂ h1, hinj hy₁ hy₂ h2]
        · rw [hinj hx₁ hy₂ h1, hinj hy₁ hx₂ h2, Sym2.eq_swap]
  calc
    W.card = (W.image (Sym2.map f)).card := hcardW.symm
    _ ≤ (slabClosestPairs (by omega : 0 < 2) S' m).card := Finset.card_le_card hsub
    _ ≤ maxClosestPairs 2 (by omega) S.card m :=
        card_slabClosestPairs_le_maxClosestPairs (by omega) hcardS' hgp

end Papers.arxiv_2502_17600
