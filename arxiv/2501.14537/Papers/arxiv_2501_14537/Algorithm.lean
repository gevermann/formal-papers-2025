module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans-Joachim Böckenhauer, Melvin Jahn,
   Dennis Komm, Moritz Stocker, "Forbidden Subgraph Problems with Predictions",
   arXiv:2501.14537, https://arxiv.org/abs/2501.14537. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2501_14537.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3: The Algorithm `Alg_p` and Competitive Bounds

This module formalizes Section 3 of Hans-Joachim Böckenhauer,
Melvin Jahn, Dennis Komm, and Moritz Stocker, *"Forbidden Subgraph Problems with Predictions"*
(`arXiv:2501.14537`).

## Main definitions

* `naiveAlg`: the advice-free `k`-competitive algorithm deleting every vertex of each intact
  induced copy of `H` (`main.tex:294-297`).
* `AlgPState`, `algPState`, `algP`: Definition 1, the prediction algorithm
  `Alg_p` for parameter `p ∈ [0, 1)`.
* `algOne`: the trusting algorithm `Alg_1` (`main.tex:490-500`).

## Main results

* `naiveAlg_isCompetitive`: `naiveAlg` is `k`-competitive for `k = |H|`.
* `algP_e_div_add_le` (Lemma 1): final counters satisfy
  `ẽ / (ẽ + d̃) ≤ p + 1 / (ẽ + d̃)` whenever `d̃ + ẽ > 0`.
* `algP_d_div_add_le` (Lemma 2): final counters satisfy
  `d̃ / (ẽ + d̃) ≤ (1 - p) + 1 / (ẽ + d̃)` whenever `d̃ + ẽ > 0`.
* `algP_isRWCompetitive` (Theorem 1): `Alg_p` is
  `(k - p * (k - 1), k + p / (1 - p))`-competitive for `k = |H|`.
* `algOne_isConsistent_one`, `algOne_not_isRobust`: `Alg_1` is `1`-consistent but not `w`-robust
  for any `w` when `H` is connected with `|H| > 1`.
-/

public section

namespace Papers.arxiv_2501_14537

open SimpleGraph

/-! ### Internal copy selection helper -/

section CopySelection

variable {W : Type*}

/-- If `S` is not an `H`-hitting set of `G`, there exists an intact induced copy `f : H ↪g G`
disjoint from `S`. -/
private theorem exists_intact_copy {H : SimpleGraph W} {n : ℕ} {G : SimpleGraph (Fin n)}
    {S : Finset (Fin n)} (hnot : ¬ IsHittingSet H G S) :
    ∃ f : H ↪g G, ∀ w : W, f w ∉ S := by
  rw [isHittingSet_iff_forall_embedding] at hnot
  push Not at hnot
  exact hnot

/-- The vertex finset of an induced copy `f : H ↪g G`. -/
private noncomputable def copyVerts [Fintype W] {H : SimpleGraph W} {n : ℕ}
    {G : SimpleGraph (Fin n)} (f : H ↪g G) : Finset (Fin n) :=
  Finset.univ.image f

private theorem card_copyVerts [Fintype W] {H : SimpleGraph W} {n : ℕ}
    {G : SimpleGraph (Fin n)} (f : H ↪g G) :
    (copyVerts f).card = Fintype.card W := by
  classical
  rw [copyVerts, Finset.card_image_of_injective _ f.injective, Finset.card_univ]

private theorem disjoint_copyVerts {H : SimpleGraph W} [Fintype W] {n : ℕ}
    {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {f : H ↪g G}
    (hf : ∀ w : W, f w ∉ S) : Disjoint (copyVerts f) S := by
  rw [Finset.disjoint_left]
  intro v hv
  classical
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv
  exact hf w

private theorem copyVerts_inter_hitting_nonempty {H : SimpleGraph W} [Fintype W] {n : ℕ}
    {G : SimpleGraph (Fin n)} {O : Finset (Fin n)} (hO : IsHittingSet H G O) (f : H ↪g G) :
    (copyVerts f ∩ O).Nonempty := by
  classical
  obtain ⟨w, hw⟩ := (isHittingSet_iff_forall_embedding H G O).mp hO f
  exact ⟨f w, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ w), hw⟩⟩

private theorem card_sdiff_lt_of_ssubset {n : ℕ} {S T : Finset (Fin n)} (h : S ⊂ T) :
    (Finset.univ \ T).card < (Finset.univ \ S).card := by
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.sdiff_subset_sdiff (Finset.Subset.refl _) h.subset, ?_⟩
  intro heq
  obtain ⟨x, hxT, hxS⟩ := Finset.exists_of_ssubset h
  have hmem : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS⟩
  rw [← heq] at hmem
  exact (Finset.mem_sdiff.mp hmem).2 hxT

/-- Map a finset along `Fin.castSucc`. -/
private def liftFinset {n : ℕ} (S : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  S.map Fin.castSuccEmb

private theorem mem_liftFinset_castSucc {n : ℕ} (S : Finset (Fin n)) (v : Fin n) :
    Fin.castSucc v ∈ liftFinset S ↔ v ∈ S := by
  simp [liftFinset]

private theorem card_liftFinset {n : ℕ} (S : Finset (Fin n)) :
    (liftFinset S).card = S.card :=
  Finset.card_map _

private theorem card_liftFinset_inter_restrict {n : ℕ} (S : Finset (Fin n))
    (O : Finset (Fin (n + 1))) :
    (liftFinset S ∩ O).card = (S ∩ restrictFinset (Nat.le_succ n) O).card := by
  classical
  have h : liftFinset S ∩ O = (S ∩ restrictFinset (Nat.le_succ n) O).map Fin.castSuccEmb := by
    ext x
    simp only [Finset.mem_inter, liftFinset, Finset.mem_map, Fin.castSuccEmb_apply,
      mem_restrictFinset]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hxO⟩
      exact ⟨v, ⟨hv, hxO⟩, rfl⟩
    · rintro ⟨v, ⟨hv, hvO⟩, rfl⟩
      exact ⟨⟨v, hv, rfl⟩, hvO⟩
  rw [h, Finset.card_map]

private theorem card_liftFinset_sdiff_restrict {n : ℕ} (S : Finset (Fin n))
    (O : Finset (Fin (n + 1))) :
    (liftFinset S \ O).card = (S \ restrictFinset (Nat.le_succ n) O).card := by
  classical
  have h : liftFinset S \ O = (S \ restrictFinset (Nat.le_succ n) O).map Fin.castSuccEmb := by
    ext x
    simp only [Finset.mem_sdiff, liftFinset, Finset.mem_map, Fin.castSuccEmb_apply,
      mem_restrictFinset]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hxO⟩
      exact ⟨v, ⟨hv, hxO⟩, rfl⟩
    · rintro ⟨v, ⟨hv, hvO⟩, rfl⟩
      exact ⟨⟨v, hv, rfl⟩, hvO⟩
  rw [h, Finset.card_map]

private theorem restrictFinset_adviceSet {n : ℕ} (u : Fin (n + 1) → Bool) :
    restrictFinset (Nat.le_succ n) (adviceSet u) = adviceSet (u ∘ Fin.castLE (Nat.le_succ n)) := by
  ext v
  simp

end CopySelection

/-! ### The naive `k`-competitive algorithm without advice -/

section NaiveAlgorithm

variable {W : Type*} [Fintype W] [Nonempty W]

private noncomputable def naiveCloseFuel (H : SimpleGraph W) {n : ℕ}
    (G : SimpleGraph (Fin n)) : ℕ → Finset (Fin n) → Finset (Fin n)
  | 0, S => S
  | fuel + 1, S => by
      classical
      exact if h : IsHittingSet H G S then S
      else
        let f := Classical.choose (exists_intact_copy h)
        naiveCloseFuel H G fuel (S ∪ copyVerts f)

omit [Nonempty W] in
private theorem naiveCloseFuel_subset (H : SimpleGraph W) {n : ℕ} (G : SimpleGraph (Fin n))
    (fuel : ℕ) (S : Finset (Fin n)) : S ⊆ naiveCloseFuel H G fuel S := by
  induction fuel generalizing S with
  | zero => exact Finset.Subset.refl S
  | succ fuel ih =>
    simp only [naiveCloseFuel]
    split_ifs with h
    · exact Finset.Subset.refl S
    · exact Finset.subset_union_left.trans (ih _)

private theorem naiveCloseFuel_isHittingSet (H : SimpleGraph W) {n : ℕ} (G : SimpleGraph (Fin n))
    (fuel : ℕ) (S : Finset (Fin n)) (hfuel : (Finset.univ \ S).card ≤ fuel) :
    IsHittingSet H G (naiveCloseFuel H G fuel S) := by
  induction fuel generalizing S with
  | zero =>
    have hS : S = Finset.univ := by
      rw [Nat.le_zero, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hfuel
      exact Finset.Subset.antisymm (Finset.subset_univ _) hfuel
    simpa [naiveCloseFuel, hS] using isHittingSet_univ H G
  | succ fuel ih =>
    simp only [naiveCloseFuel]
    split_ifs with h
    · exact h
    · classical
      have hf : ∀ w : W, (Classical.choose (exists_intact_copy h)) w ∉ S :=
        Classical.choose_spec (exists_intact_copy h)
      have hss : S ⊂ S ∪ copyVerts (Classical.choose (exists_intact_copy h)) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_union_left, fun heq ↦ ?_⟩
        let w₀ := Classical.arbitrary W
        have hmem : Classical.choose (exists_intact_copy h) w₀ ∈
            S ∪ copyVerts (Classical.choose (exists_intact_copy h)) :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ w₀))
        rw [← heq] at hmem
        exact hf w₀ hmem
      have hlt :
          (Finset.univ \ (S ∪ copyVerts (Classical.choose (exists_intact_copy h)))).card <
            (Finset.univ \ S).card :=
        card_sdiff_lt_of_ssubset hss
      exact ih _ (by omega)

omit [Nonempty W] in
private theorem naiveCloseFuel_card_le (H : SimpleGraph W) {n : ℕ} (G : SimpleGraph (Fin n))
    {O : Finset (Fin n)} (hO : IsHittingSet H G O) (fuel : ℕ) (S : Finset (Fin n))
    (hinv : S.card ≤ Fintype.card W * (S ∩ O).card) :
    (naiveCloseFuel H G fuel S).card ≤
      Fintype.card W * (naiveCloseFuel H G fuel S ∩ O).card := by
  induction fuel generalizing S with
  | zero => exact hinv
  | succ fuel ih =>
    simp only [naiveCloseFuel]
    split_ifs with h
    · exact hinv
    · classical
      let f := Classical.choose (exists_intact_copy h)
      have hf : ∀ w : W, f w ∉ S := Classical.choose_spec (exists_intact_copy h)
      have hdisj : Disjoint (copyVerts f) S := disjoint_copyVerts hf
      have hcard_union : (S ∪ copyVerts f).card ≤ S.card + Fintype.card W := by
        rw [Finset.card_union_of_disjoint hdisj.symm, card_copyVerts]
      obtain ⟨x, hx⟩ := copyVerts_inter_hitting_nonempty hO f
      have hxC : x ∈ copyVerts f := (Finset.mem_inter.mp hx).1
      have hxO : x ∈ O := (Finset.mem_inter.mp hx).2
      have hxS : x ∉ S := Finset.disjoint_left.mp hdisj hxC
      have hsub : insert x (S ∩ O) ⊆ (S ∪ copyVerts f) ∩ O := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hxC, hxO⟩
        · exact Finset.mem_inter.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hy').1, (Finset.mem_inter.mp hy').2⟩
      have hnotmem : x ∉ S ∩ O := fun hm ↦ hxS (Finset.mem_inter.mp hm).1
      have hinter : (S ∩ O).card + 1 ≤ ((S ∪ copyVerts f) ∩ O).card := by
        calc (S ∩ O).card + 1 = (insert x (S ∩ O)).card :=
              (Finset.card_insert_of_notMem hnotmem).symm
          _ ≤ ((S ∪ copyVerts f) ∩ O).card := Finset.card_le_card hsub
      refine ih (S ∪ copyVerts f) ?_
      calc (S ∪ copyVerts f).card ≤ S.card + Fintype.card W := hcard_union
        _ ≤ Fintype.card W * (S ∩ O).card + Fintype.card W := by omega
        _ = Fintype.card W * ((S ∩ O).card + 1) := by ring
        _ ≤ Fintype.card W * (((S ∪ copyVerts f) ∩ O).card) :=
              Nat.mul_le_mul_left _ hinter

private noncomputable def naiveRun (H : SimpleGraph W) :
    ∀ {n : ℕ}, SimpleGraph (Fin n) → Finset (Fin n)
  | 0, _ => ∅
  | n + 1, G =>
      let prev := naiveRun H (prefixGraph G (Nat.le_succ n))
      let lifted := liftFinset prev
      naiveCloseFuel H G (Finset.univ \ lifted).card lifted

omit [Nonempty W] in
private theorem naiveRun_mono_succ (H : SimpleGraph W) {n : ℕ} (G : SimpleGraph (Fin (n + 1)))
    (v : Fin n) (hv : v ∈ naiveRun H (prefixGraph G (Nat.le_succ n))) :
    Fin.castLE (Nat.le_succ n) v ∈ naiveRun H G := by
  simp only [naiveRun]
  apply naiveCloseFuel_subset
  exact (mem_liftFinset_castSucc _ v).mpr hv

omit [Nonempty W] in
private theorem naiveRun_mono (H : SimpleGraph W) {n m : ℕ} (h : n ≤ m)
    (G : SimpleGraph (Fin m)) (v : Fin n) (hv : v ∈ naiveRun H (prefixGraph G h)) :
    Fin.castLE h v ∈ naiveRun H G := by
  induction m with
  | zero =>
    obtain rfl : n = 0 := Nat.le_zero.mp h
    exact (Fin.elim0 v)
  | succ m ih =>
    by_cases hnm : n = m + 1
    · subst hnm
      simpa using hv
    · have hle : n ≤ m := Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne h hnm)
      have hv' : v ∈ naiveRun H (prefixGraph (prefixGraph G (Nat.le_succ m)) hle) := by
        rwa [prefixGraph_trans]
      have hstep := ih hle (prefixGraph G (Nat.le_succ m)) hv'
      exact naiveRun_mono_succ H G _ hstep

private theorem naiveRun_isHittingSet (H : SimpleGraph W) :
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)), IsHittingSet H G (naiveRun H G)
  | 0, G => by
    simp only [naiveRun]
    exact (isHittingSet_empty_iff H G).mpr isInducedFree_of_isEmpty
  | n + 1, G => naiveCloseFuel_isHittingSet H G _ _ le_rfl

omit [Nonempty W] in
private theorem naiveRun_card_le (H : SimpleGraph W) :
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (O : Finset (Fin n)),
      IsHittingSet H G O → (naiveRun H G).card ≤ Fintype.card W * (naiveRun H G ∩ O).card
  | 0, _, _, _ => by simp [naiveRun]
  | n + 1, G, O, hO => by
    simp only [naiveRun]
    have hprev := naiveRun_card_le H (prefixGraph G (Nat.le_succ n))
      (restrictFinset (Nat.le_succ n) O) (hO.restrict (Nat.le_succ n))
    refine naiveCloseFuel_card_le H G hO _ _ ?_
    rw [card_liftFinset, card_liftFinset_inter_restrict]
    exact hprev

/-- The naive deterministic online algorithm without advice (`main.tex:294-297`), which deletes
all vertices of each intact induced copy of `H` as it appears. -/
noncomputable def naiveAlg (H : SimpleGraph W) : OnlineAlg H where
  run := naiveRun H
  isHittingSet := naiveRun_isHittingSet H
  mono h G v hv := naiveRun_mono H h G v hv

/-- The naive algorithm is `k`-competitive for `k = |H|` (`main.tex:296`, Chen et al. 2021). -/
theorem naiveAlg_isCompetitive (H : SimpleGraph W) :
    IsCompetitive H (naiveAlg H) (Fintype.card W : ℝ) := by
  rw [isCompetitive_iff]
  refine ⟨0, le_rfl, fun {n} G ↦ ?_⟩
  obtain ⟨O, hO⟩ := exists_isOptimalSolution H G
  have hO_hit : IsHittingSet H G O := ((isOptimalSolution_iff H G O).mp hO).1
  have hO_card : O.card = optCost H G := ((isOptimalSolution_iff H G O).mp hO).2
  have hnat : (naiveAlg H).cost G ≤ Fintype.card W * optCost H G := by
    rw [OnlineAlg.cost_eq, ← hO_card]
    calc (naiveRun H G).card ≤ Fintype.card W * (naiveRun H G ∩ O).card :=
          naiveRun_card_le H G O hO_hit
      _ ≤ Fintype.card W * O.card :=
          Nat.mul_le_mul_left _ (Finset.card_le_card Finset.inter_subset_right)
  have hreal : ((naiveAlg H).cost G : ℝ) ≤ (Fintype.card W : ℝ) * (optCost H G : ℝ) := by
    exact_mod_cast hnat
  linarith

end NaiveAlgorithm

/-! ### Definition 1: Algorithm `Alg_p` -/

section AlgPDefinition

variable {W : Type*} [Fintype W] [Nonempty W]

/-- Internal state of `Alg_p` on an online graph prefix of `n` vertices: the set of deleted
vertices, disregard counter `d`, trust counter `e`, and whether Case 1 (an `H`-copy with no
advice-1 vertex) has already occurred. -/
@[ext]
structure AlgPState (n : ℕ) where
  /-- Vertices deleted so far. -/
  deleted : Finset (Fin n)
  /-- Counter `d`: number of Case-2 full-copy deletions disregarding advice. -/
  d : ℕ
  /-- Counter `e`: number of Case-3 single-vertex deletions following advice. -/
  e : ℕ
  /-- Flag recording whether Case 1 has revealed that the advice is incorrect. -/
  badAdvice : Bool

/-- Lift `AlgPState n` to `AlgPState (n + 1)` upon arrival of vertex `n`. -/
private def AlgPState.lift {n : ℕ} (s : AlgPState n) : AlgPState (n + 1) where
  deleted := liftFinset s.deleted
  d := s.d
  e := s.e
  badAdvice := s.badAdvice

/-- One copy-destruction step of `Alg_p` (Cases 1, 2, and 3 of Definition 1). -/
private noncomputable def algPOneStep (H : SimpleGraph W) (p : ℝ) {n : ℕ}
    (G : SimpleGraph (Fin n)) (u : Fin n → Bool) (s : AlgPState n)
    (hnot : ¬ IsHittingSet H G s.deleted) : AlgPState n := by
  classical
  let f := Classical.choose (exists_intact_copy hnot)
  let C := copyVerts f
  let C₁ := C.filter fun v ↦ u v = true
  exact
    if s.badAdvice then
      { deleted := s.deleted ∪ C, d := s.d, e := s.e, badAdvice := true }
    else if hC₁ : C₁.Nonempty then
      if ((s.e : ℝ) / ((s.e + s.d : ℕ) : ℝ) > p ∨ s.d = 0) then
        -- Case 2: delete all `k = |H|` vertices of `C` and increment `d`
        { deleted := s.deleted ∪ C, d := s.d + 1, e := s.e, badAdvice := false }
      else
        -- Case 3: delete the earliest-arriving vertex with advice `1` in `C` and increment `e`
        { deleted := insert (C₁.min' hC₁) s.deleted, d := s.d, e := s.e + 1, badAdvice := false }
    else
      -- Case 1: no vertex of `C` has advice `1`; enter bad-advice mode and delete all of `C`
      { deleted := s.deleted ∪ C, d := s.d, e := s.e, badAdvice := true }

/-- Iterate `algPOneStep` until `G - s.deleted` is `H`-free (bounded by `fuel`). -/
private noncomputable def algPCloseFuel (H : SimpleGraph W) (p : ℝ) {n : ℕ}
    (G : SimpleGraph (Fin n)) (u : Fin n → Bool) : ℕ → AlgPState n → AlgPState n
  | 0, s => s
  | fuel + 1, s => by
      classical
      exact if h : IsHittingSet H G s.deleted then s
      else algPCloseFuel H p G u fuel (algPOneStep H p G u s h)

/-- Execute `Alg_p` online prefix by prefix on `(G, u)` and return the final state
`(deleted, d̃, ẽ, badAdvice)`. -/
noncomputable def algPState (H : SimpleGraph W) (p : ℝ) :
    ∀ {n : ℕ}, SimpleGraph (Fin n) → (Fin n → Bool) → AlgPState n
  | 0, _, _ => ⟨∅, 0, 0, false⟩
  | n + 1, G, u =>
      let prev := algPState H p (prefixGraph G (Nat.le_succ n)) (u ∘ Fin.castLE (Nat.le_succ n))
      let lifted := prev.lift
      algPCloseFuel H p G u (Finset.univ \ lifted.deleted).card lifted

private theorem algPOneStep_ssubset (H : SimpleGraph W) (p : ℝ) {n : ℕ}
    (G : SimpleGraph (Fin n)) (u : Fin n → Bool) (s : AlgPState n)
    (hnot : ¬ IsHittingSet H G s.deleted) :
    s.deleted ⊂ (algPOneStep H p G u s hnot).deleted := by
  classical
  have hf : ∀ w : W, (Classical.choose (exists_intact_copy hnot)) w ∉ s.deleted :=
    Classical.choose_spec (exists_intact_copy hnot)
  have hdisj : Disjoint (copyVerts (Classical.choose (exists_intact_copy hnot))) s.deleted :=
    disjoint_copyVerts hf
  have hss_union : s.deleted ⊂ s.deleted ∪ copyVerts (Classical.choose (exists_intact_copy hnot)) :=
    by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_union_left, fun heq ↦ ?_⟩
      let w₀ := Classical.arbitrary W
      have hmem : Classical.choose (exists_intact_copy hnot) w₀ ∈
          s.deleted ∪ copyVerts (Classical.choose (exists_intact_copy hnot)) :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ w₀))
      rw [← heq] at hmem
      exact hf w₀ hmem
  unfold algPOneStep
  dsimp only
  split_ifs with h1 h2 h3
  · exact hss_union
  · exact hss_union
  · have hmemC : ((copyVerts (Classical.choose (exists_intact_copy hnot))).filter
        fun v ↦ u v = true).min' h2 ∈ copyVerts (Classical.choose (exists_intact_copy hnot)) :=
      (Finset.mem_filter.mp (Finset.min'_mem _ h2)).1
    have hnotmem : ((copyVerts (Classical.choose (exists_intact_copy hnot))).filter
        fun v ↦ u v = true).min' h2 ∉ s.deleted :=
      Finset.disjoint_left.mp hdisj hmemC
    exact Finset.ssubset_insert hnotmem
  · exact hss_union

private theorem algPCloseFuel_subset (H : SimpleGraph W) (p : ℝ) {n : ℕ}
    (G : SimpleGraph (Fin n)) (u : Fin n → Bool) (fuel : ℕ) (s : AlgPState n) :
    s.deleted ⊆ (algPCloseFuel H p G u fuel s).deleted := by
  induction fuel generalizing s with
  | zero => exact Finset.Subset.refl _
  | succ fuel ih =>
    simp only [algPCloseFuel]
    split_ifs with h
    · exact Finset.Subset.refl _
    · exact (algPOneStep_ssubset H p G u s h).subset.trans (ih _)

private theorem algPCloseFuel_isHittingSet (H : SimpleGraph W) (p : ℝ) {n : ℕ}
    (G : SimpleGraph (Fin n)) (u : Fin n → Bool) (fuel : ℕ) (s : AlgPState n)
    (hfuel : (Finset.univ \ s.deleted).card ≤ fuel) :
    IsHittingSet H G (algPCloseFuel H p G u fuel s).deleted := by
  induction fuel generalizing s with
  | zero =>
    have hS : s.deleted = Finset.univ := by
      rw [Nat.le_zero, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hfuel
      exact Finset.Subset.antisymm (Finset.subset_univ _) hfuel
    simpa [algPCloseFuel, hS] using isHittingSet_univ H G
  | succ fuel ih =>
    simp only [algPCloseFuel]
    split_ifs with h
    · exact h
    · have hlt := card_sdiff_lt_of_ssubset (algPOneStep_ssubset H p G u s h)
      exact ih _ (by omega)

private theorem algPState_isHittingSet (H : SimpleGraph W) (p : ℝ) :
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n → Bool),
      IsHittingSet H G (algPState H p G u).deleted
  | 0, G, _ => by
    simp only [algPState]
    exact (isHittingSet_empty_iff H G).mpr isInducedFree_of_isEmpty
  | n + 1, G, u => algPCloseFuel_isHittingSet H p G u _ _ le_rfl

private theorem algPState_mono_succ (H : SimpleGraph W) (p : ℝ) {n : ℕ}
    (G : SimpleGraph (Fin (n + 1))) (u : Fin (n + 1) → Bool) (v : Fin n)
    (hv : v ∈ (algPState H p (prefixGraph G (Nat.le_succ n))
      (u ∘ Fin.castLE (Nat.le_succ n))).deleted) :
    Fin.castLE (Nat.le_succ n) v ∈ (algPState H p G u).deleted := by
  simp only [algPState]
  apply algPCloseFuel_subset
  exact (mem_liftFinset_castSucc _ v).mpr hv

private theorem algPState_mono (H : SimpleGraph W) (p : ℝ) {n m : ℕ} (h : n ≤ m)
    (G : SimpleGraph (Fin m)) (u : Fin m → Bool) (v : Fin n)
    (hv : v ∈ (algPState H p (prefixGraph G h) (u ∘ Fin.castLE h)).deleted) :
    Fin.castLE h v ∈ (algPState H p G u).deleted := by
  induction m with
  | zero =>
    obtain rfl : n = 0 := Nat.le_zero.mp h
    exact Fin.elim0 v
  | succ m ih =>
    by_cases hnm : n = m + 1
    · subst hnm
      simpa using hv
    · have hle : n ≤ m := Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne h hnm)
      have hcomp : (u ∘ Fin.castLE (Nat.le_succ m)) ∘ Fin.castLE hle = u ∘ Fin.castLE h := by
        ext x
        rfl
      have hv' : v ∈ (algPState H p (prefixGraph (prefixGraph G (Nat.le_succ m)) hle)
          ((u ∘ Fin.castLE (Nat.le_succ m)) ∘ Fin.castLE hle)).deleted := by
        rwa [prefixGraph_trans, hcomp]
      exact algPState_mono_succ H p G u _ (ih hle _ _ hv')

/-- Definition 1: Algorithm `Alg_p` for parameter `p ∈ [0, 1)` solving the
Delayed `H`-Node-Deletion Problem with predictions. -/
noncomputable def algP (H : SimpleGraph W) (p : ℝ) : OnlinePredictionAlg H where
  run G u := (algPState H p G u).deleted
  isHittingSet G u := algPState_isHittingSet H p G u
  mono h G u v hv := algPState_mono H p h G u v hv

/-- The deletion set of `algP H p` is the `deleted` field of `algPState H p G u`. -/
@[simp]
theorem algP_run (H : SimpleGraph W) (p : ℝ) {n : ℕ} (G : SimpleGraph (Fin n))
    (u : Fin n → Bool) : (algP H p).run G u = (algPState H p G u).deleted := by
  rfl

/-- The cost of `algP H p` is `(algPState H p G u).deleted.card`. -/
@[simp]
theorem algP_cost (H : SimpleGraph W) (p : ℝ) {n : ℕ} (G : SimpleGraph (Fin n))
    (u : Fin n → Bool) : (algP H p).cost G u = (algPState H p G u).deleted.card := by
  rw [OnlinePredictionAlg.cost_eq, algP_run]

end AlgPDefinition

/-! ### Lemmas 1 and 2: Counter invariants -/

section CounterBounds

variable {W : Type*} [Fintype W]

/-- Inductive counter invariant linking `d` and `e` during execution of `Alg_p`. -/
private def CounterInv (p : ℝ) (d e : ℕ) : Prop :=
  (d = 0 → e = 0) ∧
    (0 < d + e →
      (e : ℝ) ≤ p * ((e + d : ℕ) : ℝ) + 1 ∧
      (d : ℝ) ≤ (1 - p) * ((e + d : ℕ) : ℝ) + 1)

private theorem counterInv_zero (p : ℝ) : CounterInv p 0 0 :=
  ⟨fun _ ↦ rfl, fun h ↦ by omega⟩

private theorem counterInv_step_d {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) {d e : ℕ}
    (hinv : CounterInv p d e) (hcond : (e : ℝ) / ((e + d : ℕ) : ℝ) > p ∨ d = 0) :
    CounterInv p (d + 1) e := by
  refine ⟨fun h ↦ by omega, fun _ ↦ ?_⟩
  by_cases hd0 : d = 0
  · subst hd0
    have he0 : e = 0 := hinv.1 rfl
    subst he0
    simp only [Nat.cast_zero, zero_add, Nat.cast_one, mul_one]
    constructor <;> linarith
  · have hpos_nat : 0 < d + e := by omega
    have hSpos : (0 : ℝ) < ((e + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < e + d)
    have hgt : (e : ℝ) / ((e + d : ℕ) : ℝ) > p := hcond.resolve_right hd0
    have he_gt : p * ((e + d : ℕ) : ℝ) < (e : ℝ) := (lt_div_iff₀ hSpos).mp hgt
    obtain ⟨he_le, _⟩ := hinv.2 hpos_nat
    have hcast : ((e + (d + 1) : ℕ) : ℝ) = ((e + d : ℕ) : ℝ) + 1 := by push_cast; ring
    have hsum : ((e + d : ℕ) : ℝ) = (e : ℝ) + (d : ℝ) := by push_cast; ring
    rw [hcast]
    constructor
    · nlinarith
    · push_cast
      nlinarith

private theorem counterInv_step_e {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) {d e : ℕ}
    (hinv : CounterInv p d e) (hcond : ¬ ((e : ℝ) / ((e + d : ℕ) : ℝ) > p ∨ d = 0)) :
    CounterInv p d (e + 1) := by
  push Not at hcond
  obtain ⟨hle_div, hd_ne⟩ := hcond
  have hpos_nat : 0 < d + e := by omega
  have hSpos : (0 : ℝ) < ((e + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < e + d)
  have he_le_pS : (e : ℝ) ≤ p * ((e + d : ℕ) : ℝ) := (div_le_iff₀ hSpos).mp hle_div
  obtain ⟨_, hd_le⟩ := hinv.2 hpos_nat
  refine ⟨fun hd0 ↦ absurd hd0 hd_ne, fun _ ↦ ?_⟩
  have hcast : (((e + 1) + d : ℕ) : ℝ) = ((e + d : ℕ) : ℝ) + 1 := by push_cast; ring
  have hsum : ((e + d : ℕ) : ℝ) = (e : ℝ) + (d : ℝ) := by push_cast; ring
  rw [hcast]
  constructor
  · push_cast
    nlinarith
  · nlinarith

private theorem algPOneStep_counterInv (H : SimpleGraph W) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n → Bool) (s : AlgPState n)
    (hnot : ¬ IsHittingSet H G s.deleted) (hinv : CounterInv p s.d s.e) :
    CounterInv p (algPOneStep H p G u s hnot).d (algPOneStep H p G u s hnot).e := by
  classical
  unfold algPOneStep
  dsimp only
  split_ifs with h1 h2 h3
  · exact hinv
  · exact counterInv_step_d hp0 hp1 hinv h3
  · exact counterInv_step_e hp0 hp1 hinv h3
  · exact hinv

private theorem algPCloseFuel_counterInv (H : SimpleGraph W) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n → Bool) (fuel : ℕ) (s : AlgPState n)
    (hinv : CounterInv p s.d s.e) :
    CounterInv p (algPCloseFuel H p G u fuel s).d (algPCloseFuel H p G u fuel s).e := by
  induction fuel generalizing s with
  | zero => exact hinv
  | succ fuel ih =>
    simp only [algPCloseFuel]
    split_ifs with h
    · exact hinv
    · exact ih _ (algPOneStep_counterInv H hp0 hp1 G u s h hinv)

private theorem algPState_counterInv (H : SimpleGraph W) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n → Bool),
      CounterInv p (algPState H p G u).d (algPState H p G u).e
  | 0, _, _ => counterInv_zero p
  | n + 1, G, u =>
    algPCloseFuel_counterInv H hp0 hp1 G u _ _
      (algPState_counterInv H hp0 hp1 (prefixGraph G (Nat.le_succ n))
        (u ∘ Fin.castLE (Nat.le_succ n)))

/-- **Lemma 1:** For parameter `p ∈ [0, 1)` and any online graph `G`
requiring at least one vertex deletion to become `H`-free, the final counters `d̃` and `ẽ` of
`Alg_p` satisfy `ẽ / (ẽ + d̃) ≤ p + 1 / (ẽ + d̃)` whenever `d̃ + ẽ > 0`. -/
theorem algP_e_div_add_le (H : SimpleGraph W) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n → Bool)
    (hpos : 0 < (algPState H p G u).d + (algPState H p G u).e) :
    ((algPState H p G u).e : ℝ) / ((algPState H p G u).e + (algPState H p G u).d : ℝ) ≤
      p + 1 / ((algPState H p G u).e + (algPState H p G u).d : ℝ) := by
  obtain ⟨he_le, _⟩ := (algPState_counterInv H hp0 hp1 G u).2 hpos
  have hSpos : (0 : ℝ) < ((algPState H p G u).e : ℝ) + ((algPState H p G u).d : ℝ) := by
    exact_mod_cast (by omega : 0 < (algPState H p G u).e + (algPState H p G u).d)
  rw [div_le_iff₀ hSpos]
  have h1 : (p + 1 / ((algPState H p G u).e + (algPState H p G u).d : ℝ)) *
      ((algPState H p G u).e + (algPState H p G u).d : ℝ) =
      p * ((algPState H p G u).e + (algPState H p G u).d : ℝ) + 1 := by
    field_simp
  rw [h1]
  simpa [Nat.cast_add] using he_le

/-- **Lemma 2:** For parameter `p ∈ [0, 1)` and any online graph `G`
requiring at least one vertex deletion to become `H`-free, the final counters `d̃` and `ẽ` of
`Alg_p` satisfy `d̃ / (ẽ + d̃) ≤ (1 - p) + 1 / (ẽ + d̃)` whenever `d̃ + ẽ > 0`. -/
theorem algP_d_div_add_le (H : SimpleGraph W) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n → Bool)
    (hpos : 0 < (algPState H p G u).d + (algPState H p G u).e) :
    ((algPState H p G u).d : ℝ) / ((algPState H p G u).e + (algPState H p G u).d : ℝ) ≤
      (1 - p) + 1 / ((algPState H p G u).e + (algPState H p G u).d : ℝ) := by
  obtain ⟨_, hd_le⟩ := (algPState_counterInv H hp0 hp1 G u).2 hpos
  have hSpos : (0 : ℝ) < ((algPState H p G u).e : ℝ) + ((algPState H p G u).d : ℝ) := by
    exact_mod_cast (by omega : 0 < (algPState H p G u).e + (algPState H p G u).d)
  rw [div_le_iff₀ hSpos]
  have h1 : ((1 - p) + 1 / ((algPState H p G u).e + (algPState H p G u).d : ℝ)) *
      ((algPState H p G u).e + (algPState H p G u).d : ℝ) =
      (1 - p) * ((algPState H p G u).e + (algPState H p G u).d : ℝ) + 1 := by
    field_simp
  rw [h1]
  simpa [Nat.cast_add] using hd_le

end CounterBounds

/-! ### Theorem 1: `(k - p(k - 1), k + p/(1 - p))`-competitiveness -/

section Competitiveness

variable {W : Type*} [Fintype W] [Nonempty W]

/-- Accounting invariant for `Alg_p` against any `H`-hitting set `O` and advice `u`. -/
private def AccountingInv (k : ℕ) {n : ℕ} (O : Finset (Fin n)) (u : Fin n → Bool)
    (s : AlgPState n) : Prop :=
  ∃ v : ℕ,
    s.d + v ≤ (s.deleted ∩ O).card ∧
    s.deleted.card ≤ s.e + (s.d + v) * k ∧
    s.d + s.e ≤ (s.deleted ∩ adviceSet u).card ∧
    (s.badAdvice = false →
      v = 0 ∧ (s.deleted \ adviceSet u).card ≤ s.d * (k - 1))

private theorem accountingInv_zero (k : ℕ) (O : Finset (Fin 0)) (u : Fin 0 → Bool) :
    AccountingInv k O u ⟨∅, 0, 0, false⟩ :=
  ⟨0, by simp, by simp, by simp, fun _ ↦ by simp⟩

private theorem accountingInv_lift (k : ℕ) {n : ℕ} (O : Finset (Fin (n + 1)))
    (u : Fin (n + 1) → Bool) (s : AlgPState n)
    (hinv : AccountingInv k (restrictFinset (Nat.le_succ n) O)
      (u ∘ Fin.castLE (Nat.le_succ n)) s) :
    AccountingInv k O u s.lift := by
  obtain ⟨v, hdv, hcard, hde, hgood⟩ := hinv
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · simpa only [AlgPState.lift, card_liftFinset_inter_restrict] using hdv
  · simpa only [AlgPState.lift, card_liftFinset] using hcard
  · simpa only [AlgPState.lift, card_liftFinset_inter_restrict, restrictFinset_adviceSet] using
      hde
  · intro hfalse
    obtain ⟨hv0, hdiff⟩ := hgood hfalse
    refine ⟨hv0, ?_⟩
    simpa only [AlgPState.lift, card_liftFinset_sdiff_restrict, restrictFinset_adviceSet] using
      hdiff

private theorem card_inter_union_ge_add_one {n : ℕ} {S C O : Finset (Fin n)}
    (hdisj : Disjoint C S) (hne : (C ∩ O).Nonempty) :
    (S ∩ O).card + 1 ≤ ((S ∪ C) ∩ O).card := by
  obtain ⟨x, hx⟩ := hne
  have hxC : x ∈ C := (Finset.mem_inter.mp hx).1
  have hxO : x ∈ O := (Finset.mem_inter.mp hx).2
  have hxS : x ∉ S := Finset.disjoint_left.mp hdisj hxC
  have hsub : insert x (S ∩ O) ⊆ (S ∪ C) ∩ O := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hxC, hxO⟩
    · exact Finset.mem_inter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hy').1, (Finset.mem_inter.mp hy').2⟩
  have hnot : x ∉ S ∩ O := fun hm ↦ hxS (Finset.mem_inter.mp hm).1
  calc (S ∩ O).card + 1 = (insert x (S ∩ O)).card := (Finset.card_insert_of_notMem hnot).symm
    _ ≤ ((S ∪ C) ∩ O).card := Finset.card_le_card hsub

omit [Nonempty W] in
private theorem algPOneStep_accountingInv (H : SimpleGraph W) (p : ℝ) {n : ℕ}
    (G : SimpleGraph (Fin n)) (u : Fin n → Bool) {O : Finset (Fin n)}
    (hO : IsHittingSet H G O) (s : AlgPState n)
    (hnot : ¬ IsHittingSet H G s.deleted)
    (hinv : AccountingInv (Fintype.card W) O u s) :
    AccountingInv (Fintype.card W) O u (algPOneStep H p G u s hnot) := by
  classical
  let f := Classical.choose (exists_intact_copy hnot)
  have hf : ∀ w : W, f w ∉ s.deleted := Classical.choose_spec (exists_intact_copy hnot)
  have hdisj : Disjoint (copyVerts f) s.deleted := disjoint_copyVerts hf
  have hCO : (copyVerts f ∩ O).Nonempty := copyVerts_inter_hitting_nonempty hO f
  have hcardC : (copyVerts f).card = Fintype.card W := card_copyVerts f
  obtain ⟨v, hdv, hcard, hde, hgood⟩ := hinv
  have hunion_card : (s.deleted ∪ copyVerts f).card = s.deleted.card + Fintype.card W := by
    rw [Finset.card_union_of_disjoint hdisj.symm, hcardC]
  have hunion_O : (s.deleted ∩ O).card + 1 ≤ ((s.deleted ∪ copyVerts f) ∩ O).card :=
    card_inter_union_ge_add_one hdisj hCO
  have hunion_adv_mono : (s.deleted ∩ adviceSet u).card ≤
      ((s.deleted ∪ copyVerts f) ∩ adviceSet u).card :=
    Finset.card_le_card (Finset.inter_subset_inter Finset.subset_union_left Finset.Subset.rfl)
  unfold algPOneStep
  dsimp only
  split_ifs with h1 h2 h3
  · -- Already in `badAdvice = true` mode: increment `v` by 1
    refine ⟨v + 1, ?_, ?_, ?_, fun h ↦ by simp at h⟩
    · change s.d + (v + 1) ≤ ((s.deleted ∪ copyVerts f) ∩ O).card
      omega
    · change (s.deleted ∪ copyVerts f).card ≤ s.e + (s.d + (v + 1)) * Fintype.card W
      rw [hunion_card]
      calc s.deleted.card + Fintype.card W ≤ s.e + (s.d + v) * Fintype.card W + Fintype.card W :=
            by omega
        _ = s.e + (s.d + (v + 1)) * Fintype.card W := by ring
    · change s.d + s.e ≤ ((s.deleted ∪ copyVerts f) ∩ adviceSet u).card
      exact hde.trans hunion_adv_mono
  · -- Case 2: `badAdvice = false`, `C₁` nonempty, increment `d` by 1
    have hbad_false : s.badAdvice = false := Bool.eq_false_iff.mpr h1
    obtain ⟨hv0, hdiff⟩ := hgood hbad_false
    have hCadv : (copyVerts f ∩ adviceSet u).Nonempty := by
      obtain ⟨x, hx⟩ := h2
      exact ⟨x, Finset.mem_inter.mpr
        ⟨(Finset.mem_filter.mp hx).1, (mem_adviceSet u x).mpr (Finset.mem_filter.mp hx).2⟩⟩
    have hunion_adv : (s.deleted ∩ adviceSet u).card + 1 ≤
        ((s.deleted ∪ copyVerts f) ∩ adviceSet u).card :=
      card_inter_union_ge_add_one hdisj hCadv
    have hCsdiff : (copyVerts f \ adviceSet u).card ≤ Fintype.card W - 1 := by
      obtain ⟨x, hx⟩ := hCadv
      have h1_le : 1 ≤ (copyVerts f ∩ adviceSet u).card := Finset.card_pos.mpr ⟨x, hx⟩
      have hsplit := Finset.card_sdiff_add_card_inter (copyVerts f) (adviceSet u)
      rw [hcardC] at hsplit
      omega
    refine ⟨v, ?_, ?_, ?_, fun _ ↦ ⟨hv0, ?_⟩⟩
    · change (s.d + 1) + v ≤ ((s.deleted ∪ copyVerts f) ∩ O).card
      omega
    · change (s.deleted ∪ copyVerts f).card ≤ s.e + ((s.d + 1) + v) * Fintype.card W
      rw [hunion_card]
      calc s.deleted.card + Fintype.card W ≤ s.e + (s.d + v) * Fintype.card W + Fintype.card W :=
            by omega
        _ = s.e + ((s.d + 1) + v) * Fintype.card W := by ring
    · change (s.d + 1) + s.e ≤ ((s.deleted ∪ copyVerts f) ∩ adviceSet u).card
      omega
    · change ((s.deleted ∪ copyVerts f) \ adviceSet u).card ≤ (s.d + 1) * (Fintype.card W - 1)
      have hsub : (s.deleted ∪ copyVerts f) \ adviceSet u =
          (s.deleted \ adviceSet u) ∪ (copyVerts f \ adviceSet u) :=
        Finset.union_sdiff_distrib s.deleted (copyVerts f) (adviceSet u)
      rw [hsub]
      calc ((s.deleted \ adviceSet u) ∪ (copyVerts f \ adviceSet u)).card
          ≤ (s.deleted \ adviceSet u).card + (copyVerts f \ adviceSet u).card :=
            Finset.card_union_le _ _
        _ ≤ s.d * (Fintype.card W - 1) + (Fintype.card W - 1) := by omega
        _ = (s.d + 1) * (Fintype.card W - 1) := by ring
  · -- Case 3: `badAdvice = false`, `C₁` nonempty, delete earliest advice-1 vertex, increment `e`
    have hbad_false : s.badAdvice = false := Bool.eq_false_iff.mpr h1
    obtain ⟨hv0, hdiff⟩ := hgood hbad_false
    set x := ((copyVerts f).filter fun v ↦ u v = true).min' h2
    have hx_mem : x ∈ (copyVerts f).filter fun v ↦ u v = true := Finset.min'_mem _ h2
    have hxC : x ∈ copyVerts f := (Finset.mem_filter.mp hx_mem).1
    have hx_adv : x ∈ adviceSet u := (mem_adviceSet u x).mpr (Finset.mem_filter.mp hx_mem).2
    have hxS : x ∉ s.deleted := Finset.disjoint_left.mp hdisj hxC
    refine ⟨v, ?_, ?_, ?_, fun _ ↦ ⟨hv0, ?_⟩⟩
    · change s.d + v ≤ (insert x s.deleted ∩ O).card
      exact hdv.trans (Finset.card_le_card
        (Finset.inter_subset_inter (Finset.subset_insert x s.deleted) Finset.Subset.rfl))
    · change (insert x s.deleted).card ≤ (s.e + 1) + (s.d + v) * Fintype.card W
      rw [Finset.card_insert_of_notMem hxS]
      omega
    · change s.d + (s.e + 1) ≤ (insert x s.deleted ∩ adviceSet u).card
      have hEq : insert x s.deleted ∩ adviceSet u = insert x (s.deleted ∩ adviceSet u) := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hy, hya⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hy, hya⟩
        · rintro (rfl | ⟨hy, hya⟩)
          · exact ⟨Or.inl rfl, hx_adv⟩
          · exact ⟨Or.inr hy, hya⟩
      have hnot : x ∉ s.deleted ∩ adviceSet u := fun hm ↦ hxS (Finset.mem_inter.mp hm).1
      rw [hEq, Finset.card_insert_of_notMem hnot]
      omega
    · change (insert x s.deleted \ adviceSet u).card ≤ s.d * (Fintype.card W - 1)
      have hEq : insert x s.deleted \ adviceSet u = s.deleted \ adviceSet u := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hy, hya⟩
          · exact (hya hx_adv).elim
          · exact ⟨hy, hya⟩
        · rintro ⟨hy, hya⟩
          exact ⟨Or.inr hy, hya⟩
      rw [hEq]
      exact hdiff
  · -- Case 1: `C₁` is empty; enter `badAdvice = true` mode and increment `v` by 1
    refine ⟨v + 1, ?_, ?_, ?_, fun h ↦ by simp at h⟩
    · change s.d + (v + 1) ≤ ((s.deleted ∪ copyVerts f) ∩ O).card
      omega
    · change (s.deleted ∪ copyVerts f).card ≤ s.e + (s.d + (v + 1)) * Fintype.card W
      rw [hunion_card]
      calc s.deleted.card + Fintype.card W ≤ s.e + (s.d + v) * Fintype.card W + Fintype.card W :=
            by omega
        _ = s.e + (s.d + (v + 1)) * Fintype.card W := by ring
    · change s.d + s.e ≤ ((s.deleted ∪ copyVerts f) ∩ adviceSet u).card
      exact hde.trans hunion_adv_mono

omit [Nonempty W] in
private theorem algPCloseFuel_accountingInv (H : SimpleGraph W) (p : ℝ) {n : ℕ}
    (G : SimpleGraph (Fin n)) (u : Fin n → Bool) {O : Finset (Fin n)}
    (hO : IsHittingSet H G O) (fuel : ℕ) (s : AlgPState n)
    (hinv : AccountingInv (Fintype.card W) O u s) :
    AccountingInv (Fintype.card W) O u (algPCloseFuel H p G u fuel s) := by
  induction fuel generalizing s with
  | zero => exact hinv
  | succ fuel ih =>
    simp only [algPCloseFuel]
    split_ifs with h
    · exact hinv
    · exact ih _ (algPOneStep_accountingInv H p G u hO s h hinv)

omit [Nonempty W] in
private theorem algPState_accountingInv (H : SimpleGraph W) (p : ℝ) :
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n → Bool) (O : Finset (Fin n)),
      IsHittingSet H G O → AccountingInv (Fintype.card W) O u (algPState H p G u)
  | 0, _, u, O, _ => accountingInv_zero (Fintype.card W) O u
  | n + 1, G, u, O, hO => by
    have hprev := algPState_accountingInv H p (prefixGraph G (Nat.le_succ n))
      (u ∘ Fin.castLE (Nat.le_succ n)) (restrictFinset (Nat.le_succ n) O) (hO.restrict _)
    exact algPCloseFuel_accountingInv H p G u hO _ _ (accountingInv_lift _ O u _ hprev)

omit [Nonempty W] in
/-- When `adviceSet u` hits every copy of `H` in `G`, `Alg_p` never enters `badAdvice = true`. -/
private theorem algPOneStep_badAdvice_false (H : SimpleGraph W) (p : ℝ) {n : ℕ}
    (G : SimpleGraph (Fin n)) (u : Fin n → Bool) (hadv : IsHittingSet H G (adviceSet u))
    (s : AlgPState n) (hnot : ¬ IsHittingSet H G s.deleted) (hfalse : s.badAdvice = false) :
    (algPOneStep H p G u s hnot).badAdvice = false := by
  classical
  have hC₁ : ((copyVerts (Classical.choose (exists_intact_copy hnot))).filter
      fun v ↦ u v = true).Nonempty := by
    obtain ⟨x, hx⟩ :=
      copyVerts_inter_hitting_nonempty hadv (Classical.choose (exists_intact_copy hnot))
    exact ⟨x, Finset.mem_filter.mpr
      ⟨(Finset.mem_inter.mp hx).1, (mem_adviceSet u x).mp (Finset.mem_inter.mp hx).2⟩⟩
  unfold algPOneStep
  dsimp only
  rw [hfalse]
  split_ifs <;> simp_all

omit [Nonempty W] in
private theorem algPCloseFuel_badAdvice_false (H : SimpleGraph W) (p : ℝ) {n : ℕ}
    (G : SimpleGraph (Fin n)) (u : Fin n → Bool) (hadv : IsHittingSet H G (adviceSet u))
    (fuel : ℕ) (s : AlgPState n) (hfalse : s.badAdvice = false) :
    (algPCloseFuel H p G u fuel s).badAdvice = false := by
  induction fuel generalizing s with
  | zero => exact hfalse
  | succ fuel ih =>
    simp only [algPCloseFuel]
    split_ifs with h
    · exact hfalse
    · exact ih _ (algPOneStep_badAdvice_false H p G u hadv s h hfalse)

omit [Nonempty W] in
private theorem algPState_badAdvice_false (H : SimpleGraph W) (p : ℝ) :
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n → Bool),
      IsHittingSet H G (adviceSet u) → (algPState H p G u).badAdvice = false
  | 0, _, _, _ => rfl
  | n + 1, G, u, hadv => by
    have hprev := algPState_badAdvice_false H p (prefixGraph G (Nat.le_succ n))
      (u ∘ Fin.castLE (Nat.le_succ n)) (by
        rw [← restrictFinset_adviceSet]
        exact hadv.restrict (Nat.le_succ n))
    exact algPCloseFuel_badAdvice_false H p G u hadv _ _ hprev

/-- When `u` is correct advice for `G`, `Alg_p` deletes at most
`(k - p * (k - 1)) * optCost H G + (k - 1)` vertices (for every correct advice `u`). -/
theorem algP_cost_le_of_isCorrectAdvice (H : SimpleGraph W) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n → Bool) (hu : IsCorrectAdvice H G u) :
    ((algP H p).cost G u : ℝ) ≤
      ((Fintype.card W : ℝ) - p * ((Fintype.card W : ℝ) - 1)) * (optCost H G : ℝ) +
        ((Fintype.card W : ℝ) - 1) := by
  set k : ℕ := Fintype.card W
  have hk1 : 1 ≤ k := Fintype.card_pos
  have hk1_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  obtain ⟨hadv_hit, hadv_card⟩ := (isOptimalSolution_iff H G (adviceSet u)).mp
    ((isCorrectAdvice_iff H G u).mp hu)
  set s := algPState H p G u
  have hbad : s.badAdvice = false := algPState_badAdvice_false H p G u hadv_hit
  obtain ⟨v, _, _, hde, hgood⟩ := algPState_accountingInv H p G u (adviceSet u) hadv_hit
  obtain ⟨_, hdiff⟩ := hgood hbad
  have hde_le : s.d + s.e ≤ optCost H G := by
    calc s.d + s.e ≤ (s.deleted ∩ adviceSet u).card := hde
      _ ≤ (adviceSet u).card := Finset.card_le_card Finset.inter_subset_right
      _ = optCost H G := hadv_card
  have hsplit : s.deleted.card =
      (s.deleted \ adviceSet u).card + (s.deleted ∩ adviceSet u).card :=
    (Finset.card_sdiff_add_card_inter s.deleted (adviceSet u)).symm
  have hdiff' : (s.deleted \ adviceSet u).card ≤ s.d * (k - 1) := hdiff
  have hcost_nat : s.deleted.card ≤ optCost H G + s.d * (k - 1) := by
    have hinter_le : (s.deleted ∩ adviceSet u).card ≤ optCost H G := by
      rw [← hadv_card]
      exact Finset.card_le_card Finset.inter_subset_right
    omega
  have hd_bound : (s.d : ℝ) ≤ (1 - p) * (optCost H G : ℝ) + 1 := by
    by_cases hpos : 0 < s.d + s.e
    · obtain ⟨_, hd_le⟩ := (algPState_counterInv H hp0 hp1 G u).2 hpos
      have hde_real : ((s.e + s.d : ℕ) : ℝ) ≤ (optCost H G : ℝ) := by
        exact_mod_cast (by omega : s.e + s.d ≤ optCost H G)
      nlinarith
    · have hd0 : s.d = 0 := by omega
      rw [hd0, Nat.cast_zero]
      have hnn : (0 : ℝ) ≤ (optCost H G : ℝ) := Nat.cast_nonneg _
      nlinarith
  have hcost_real : (s.deleted.card : ℝ) ≤
      (optCost H G : ℝ) + (s.d : ℝ) * ((k : ℝ) - 1) := by
    have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hk1
    have h := (Nat.cast_le (α := ℝ)).mpr hcost_nat
    push_cast at h
    rwa [hkm1] at h
  rw [algP_cost]
  nlinarith

/-- For arbitrary (possibly adversarial) advice `u`, `Alg_p` deletes at most
`(k + p / (1 - p)) * optCost H G + 1 / (1 - p)` vertices. -/
theorem algP_cost_le_robust (H : SimpleGraph W) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n → Bool) :
    ((algP H p).cost G u : ℝ) ≤
      ((Fintype.card W : ℝ) + p / (1 - p)) * (optCost H G : ℝ) + 1 / (1 - p) := by
  set k : ℕ := Fintype.card W
  obtain ⟨O, hO⟩ := exists_isOptimalSolution H G
  obtain ⟨hO_hit, hO_card⟩ := (isOptimalSolution_iff H G O).mp hO
  set s := algPState H p G u
  obtain ⟨v, hdv, hcard, _, _⟩ := algPState_accountingInv H p G u O hO_hit
  have hdv_le : s.d + v ≤ optCost H G := by
    calc s.d + v ≤ (s.deleted ∩ O).card := hdv
      _ ≤ O.card := Finset.card_le_card Finset.inter_subset_right
      _ = optCost H G := hO_card
  have h1mp : 0 < 1 - p := by linarith
  have he_bound : (s.e : ℝ) ≤ (p * (optCost H G : ℝ) + 1) / (1 - p) := by
    rw [le_div_iff₀ h1mp]
    by_cases hpos : 0 < s.d + s.e
    · obtain ⟨he_le, _⟩ := (algPState_counterInv H hp0 hp1 G u).2 hpos
      have hd_le_opt : (s.d : ℝ) ≤ (optCost H G : ℝ) := by
        exact_mod_cast (by omega : s.d ≤ optCost H G)
      have hcast : ((s.e + s.d : ℕ) : ℝ) = (s.e : ℝ) + (s.d : ℝ) := by push_cast; ring
      rw [hcast] at he_le
      nlinarith
    · have he0 : s.e = 0 := by omega
      rw [he0, Nat.cast_zero, zero_mul]
      have hnn : (0 : ℝ) ≤ (optCost H G : ℝ) := Nat.cast_nonneg _
      nlinarith
  have hdv_real : ((s.d + v : ℕ) : ℝ) ≤ (optCost H G : ℝ) := by exact_mod_cast hdv_le
  have hcard_real : (s.deleted.card : ℝ) ≤ (s.e : ℝ) + ((s.d + v : ℕ) : ℝ) * (k : ℝ) := by
    exact_mod_cast hcard
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  rw [algP_cost]
  calc (s.deleted.card : ℝ)
      ≤ (s.e : ℝ) + ((s.d + v : ℕ) : ℝ) * (k : ℝ) := hcard_real
    _ ≤ (p * (optCost H G : ℝ) + 1) / (1 - p) + (optCost H G : ℝ) * (k : ℝ) := by nlinarith
    _ = ((k : ℝ) + p / (1 - p)) * (optCost H G : ℝ) + 1 / (1 - p) := by
        field_simp
        ring

/-- **Theorem 1:** For parameter `p ∈ [0, 1)`, algorithm `Alg_p` is
`(k - p * (k - 1), k + p / (1 - p))`-competitive for `k = |H|`. -/
theorem algP_isRWCompetitive (H : SimpleGraph W) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    IsRWCompetitive H (algP H p)
      ((Fintype.card W : ℝ) - p * ((Fintype.card W : ℝ) - 1))
      ((Fintype.card W : ℝ) + p / (1 - p)) := by
  have hk1 : (1 : ℝ) ≤ (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos (α := W)
  have h1mp : 0 < 1 - p := by linarith
  rw [isRWCompetitive_iff]
  constructor
  · rw [isConsistent_iff]
    refine ⟨(Fintype.card W : ℝ) - 1, by linarith, fun {n} G ↦ ?_⟩
    obtain ⟨u, hu⟩ := exists_isCorrectAdvice H G
    exact ⟨u, hu, algP_cost_le_of_isCorrectAdvice H hp0 hp1 G u hu⟩
  · rw [isRobust_iff]
    exact ⟨1 / (1 - p), by positivity, fun {n} G u ↦ algP_cost_le_robust H hp0 hp1 G u⟩

/-- Upper bound on the consistency of `Alg_p`: `r_{Alg_p} ≤ k - p * (k - 1)`. -/
theorem algP_consistency_le (H : SimpleGraph W) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    consistency H (algP H p) ≤
      ENNReal.ofReal ((Fintype.card W : ℝ) - p * ((Fintype.card W : ℝ) - 1)) := by
  have hk1 : (1 : ℝ) ≤ (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos (α := W)
  have hr1 : 1 ≤ (Fintype.card W : ℝ) - p * ((Fintype.card W : ℝ) - 1) := by nlinarith
  exact consistency_le hr1 ((isRWCompetitive_iff _ _ _ _).mp (algP_isRWCompetitive H hp0 hp1)).1

/-- Upper bound on the robustness of `Alg_p`: `w_{Alg_p} ≤ k + p / (1 - p)`. -/
theorem algP_robustness_le (H : SimpleGraph W) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    robustness H (algP H p) ≤ ENNReal.ofReal ((Fintype.card W : ℝ) + p / (1 - p)) := by
  have hk1 : (1 : ℝ) ≤ (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos (α := W)
  have h1mp : 0 < 1 - p := by linarith
  have hfrac : 0 ≤ p / (1 - p) := div_nonneg hp0 h1mp.le
  exact robustness_le (by linarith)
    ((isRWCompetitive_iff _ _ _ _).mp (algP_isRWCompetitive H hp0 hp1)).2

end Competitiveness

/-! ### Algorithm `Alg_1` (`p = 1`, `main.tex:490-500`) -/

section AlgOne

variable {W : Type*} [Fintype W] [Nonempty W]

private noncomputable def algOneStep (H : SimpleGraph W) {n : ℕ}
    (G : SimpleGraph (Fin n)) (u : Fin n → Bool) (S : Finset (Fin n))
    (hnot : ¬ IsHittingSet H G S) : Finset (Fin n) := by
  classical
  let f := Classical.choose (exists_intact_copy hnot)
  let C := copyVerts f
  let C₁ := C.filter fun v ↦ u v = true
  exact if hC₁ : C₁.Nonempty then insert (C₁.min' hC₁) S else S ∪ C

private noncomputable def algOneCloseFuel (H : SimpleGraph W) {n : ℕ}
    (G : SimpleGraph (Fin n)) (u : Fin n → Bool) : ℕ → Finset (Fin n) → Finset (Fin n)
  | 0, S => S
  | fuel + 1, S => by
      classical
      exact if h : IsHittingSet H G S then S
      else algOneCloseFuel H G u fuel (algOneStep H G u S h)

private noncomputable def algOneRun (H : SimpleGraph W) :
    ∀ {n : ℕ}, SimpleGraph (Fin n) → (Fin n → Bool) → Finset (Fin n)
  | 0, _, _ => ∅
  | n + 1, G, u =>
      let prev := algOneRun H (prefixGraph G (Nat.le_succ n)) (u ∘ Fin.castLE (Nat.le_succ n))
      let lifted := liftFinset prev
      algOneCloseFuel H G u (Finset.univ \ lifted).card lifted

private theorem algOneStep_ssubset (H : SimpleGraph W) {n : ℕ} (G : SimpleGraph (Fin n))
    (u : Fin n → Bool) (S : Finset (Fin n)) (hnot : ¬ IsHittingSet H G S) :
    S ⊂ algOneStep H G u S hnot := by
  classical
  let f := Classical.choose (exists_intact_copy hnot)
  have hf : ∀ w : W, f w ∉ S := Classical.choose_spec (exists_intact_copy hnot)
  have hdisj : Disjoint (copyVerts f) S := disjoint_copyVerts hf
  unfold algOneStep
  dsimp only
  split_ifs with hC₁
  · have hmemC : ((copyVerts f).filter fun v ↦ u v = true).min' hC₁ ∈ copyVerts f :=
      (Finset.mem_filter.mp (Finset.min'_mem _ hC₁)).1
    exact Finset.ssubset_insert (Finset.disjoint_left.mp hdisj hmemC)
  · rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_union_left, fun heq ↦ ?_⟩
    let w₀ := Classical.arbitrary W
    have hmem : f w₀ ∈ S ∪ copyVerts f :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_univ w₀))
    rw [← heq] at hmem
    exact hf w₀ hmem

private theorem algOneCloseFuel_subset (H : SimpleGraph W) {n : ℕ} (G : SimpleGraph (Fin n))
    (u : Fin n → Bool) (fuel : ℕ) (S : Finset (Fin n)) :
    S ⊆ algOneCloseFuel H G u fuel S := by
  induction fuel generalizing S with
  | zero => exact Finset.Subset.refl _
  | succ fuel ih =>
    simp only [algOneCloseFuel]
    split_ifs with h
    · exact Finset.Subset.refl _
    · exact (algOneStep_ssubset H G u S h).subset.trans (ih _)

private theorem algOneCloseFuel_isHittingSet (H : SimpleGraph W) {n : ℕ} (G : SimpleGraph (Fin n))
    (u : Fin n → Bool) (fuel : ℕ) (S : Finset (Fin n))
    (hfuel : (Finset.univ \ S).card ≤ fuel) :
    IsHittingSet H G (algOneCloseFuel H G u fuel S) := by
  induction fuel generalizing S with
  | zero =>
    have hS : S = Finset.univ := by
      rw [Nat.le_zero, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hfuel
      exact Finset.Subset.antisymm (Finset.subset_univ _) hfuel
    simpa [algOneCloseFuel, hS] using isHittingSet_univ H G
  | succ fuel ih =>
    simp only [algOneCloseFuel]
    split_ifs with h
    · exact h
    · exact ih _ (by have := card_sdiff_lt_of_ssubset (algOneStep_ssubset H G u S h); omega)

private theorem algOneRun_isHittingSet (H : SimpleGraph W) :
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n → Bool), IsHittingSet H G (algOneRun H G u)
  | 0, G, _ => by
    simp only [algOneRun]
    exact (isHittingSet_empty_iff H G).mpr isInducedFree_of_isEmpty
  | n + 1, G, u => algOneCloseFuel_isHittingSet H G u _ _ le_rfl

private theorem algOneRun_mono_succ (H : SimpleGraph W) {n : ℕ} (G : SimpleGraph (Fin (n + 1)))
    (u : Fin (n + 1) → Bool) (v : Fin n)
    (hv : v ∈ algOneRun H (prefixGraph G (Nat.le_succ n)) (u ∘ Fin.castLE (Nat.le_succ n))) :
    Fin.castLE (Nat.le_succ n) v ∈ algOneRun H G u := by
  simp only [algOneRun]
  apply algOneCloseFuel_subset
  exact (mem_liftFinset_castSucc _ v).mpr hv

private theorem algOneRun_mono (H : SimpleGraph W) {n m : ℕ} (h : n ≤ m)
    (G : SimpleGraph (Fin m)) (u : Fin m → Bool) (v : Fin n)
    (hv : v ∈ algOneRun H (prefixGraph G h) (u ∘ Fin.castLE h)) :
    Fin.castLE h v ∈ algOneRun H G u := by
  induction m with
  | zero =>
    obtain rfl : n = 0 := Nat.le_zero.mp h
    exact Fin.elim0 v
  | succ m ih =>
    by_cases hnm : n = m + 1
    · subst hnm
      simpa using hv
    · have hle : n ≤ m := Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne h hnm)
      have hcomp : (u ∘ Fin.castLE (Nat.le_succ m)) ∘ Fin.castLE hle = u ∘ Fin.castLE h := by
        ext x
        rfl
      have hv' : v ∈ algOneRun H (prefixGraph (prefixGraph G (Nat.le_succ m)) hle)
          ((u ∘ Fin.castLE (Nat.le_succ m)) ∘ Fin.castLE hle) := by
        rwa [prefixGraph_trans, hcomp]
      exact algOneRun_mono_succ H G u _ (ih hle _ _ hv')

omit [Nonempty W] in
private theorem algOneCloseFuel_subset_adviceSet (H : SimpleGraph W) {n : ℕ}
    (G : SimpleGraph (Fin n)) (u : Fin n → Bool) (hadv : IsHittingSet H G (adviceSet u))
    (fuel : ℕ) (S : Finset (Fin n)) (hsub : S ⊆ adviceSet u) :
    algOneCloseFuel H G u fuel S ⊆ adviceSet u := by
  induction fuel generalizing S with
  | zero => exact hsub
  | succ fuel ih =>
    simp only [algOneCloseFuel]
    split_ifs with h
    · exact hsub
    · classical
      have hC₁ : ((copyVerts (Classical.choose (exists_intact_copy h))).filter
          fun v ↦ u v = true).Nonempty := by
        obtain ⟨x, hx⟩ :=
          copyVerts_inter_hitting_nonempty hadv (Classical.choose (exists_intact_copy h))
        exact ⟨x, Finset.mem_filter.mpr
          ⟨(Finset.mem_inter.mp hx).1, (mem_adviceSet u x).mp (Finset.mem_inter.mp hx).2⟩⟩
      refine ih _ ?_
      unfold algOneStep
      dsimp only
      split_ifs
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hyS
      · exact (mem_adviceSet u _).mpr (Finset.mem_filter.mp (Finset.min'_mem _ hC₁)).2
      · exact hsub hyS

omit [Nonempty W] in
private theorem algOneRun_subset_adviceSet (H : SimpleGraph W) :
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n → Bool),
      IsHittingSet H G (adviceSet u) → algOneRun H G u ⊆ adviceSet u
  | 0, _, _, _ => Finset.empty_subset _
  | n + 1, G, u, hadv => by
    have hprev := algOneRun_subset_adviceSet H (prefixGraph G (Nat.le_succ n))
      (u ∘ Fin.castLE (Nat.le_succ n)) (by
        rw [← restrictFinset_adviceSet]
        exact hadv.restrict (Nat.le_succ n))
    refine algOneCloseFuel_subset_adviceSet H G u hadv _ _ ?_
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    exact (mem_adviceSet u _).mpr ((mem_adviceSet _ v).mp (hprev hv))

/-- Algorithm `Alg_1` (`p = 1`, `main.tex:490-500`), which always trusts the advice by deleting a
single advice-1 vertex from each intact `H`-copy whenever one exists. -/
noncomputable def algOne (H : SimpleGraph W) : OnlinePredictionAlg H where
  run := algOneRun H
  isHittingSet := algOneRun_isHittingSet H
  mono h G u v hv := algOneRun_mono H h G u v hv

/-- `Alg_1` is `1`-consistent (`main.tex:491-492`). -/
theorem algOne_isConsistent_one (H : SimpleGraph W) :
    IsConsistent H (algOne H) 1 := by
  rw [isConsistent_iff]
  refine ⟨0, le_rfl, fun {n} G ↦ ?_⟩
  obtain ⟨u, hu⟩ := exists_isCorrectAdvice H G
  obtain ⟨hadv_hit, hadv_card⟩ := (isOptimalSolution_iff H G (adviceSet u)).mp
    ((isCorrectAdvice_iff H G u).mp hu)
  refine ⟨u, hu, ?_⟩
  have hle : (algOne H).cost G u ≤ optCost H G := by
    rw [OnlinePredictionAlg.cost_eq, ← hadv_card]
    exact Finset.card_le_card (algOneRun_subset_adviceSet H G u hadv_hit)
  have hreal : ((algOne H).cost G u : ℝ) ≤ (optCost H G : ℝ) := by exact_mod_cast hle
  linarith

/-- `Alg_1` achieves consistency `1`. -/
theorem algOne_consistency_eq_one (H : SimpleGraph W) :
    consistency H (algOne H) = 1 :=
  le_antisymm (by simpa using consistency_le le_rfl (algOne_isConsistent_one H))
    (one_le_consistency (algOne H))

/-- Sunflower graph on `Option (Fin m × {w : W // w ≠ w₀})` formed by `m` copies of `H` glued
solely at the center vertex `none` (corresponding to `w₀`). -/
private def sunflowerRaw (H : SimpleGraph W) (w₀ : W) (m : ℕ) :
    SimpleGraph (Option (Fin m × {w : W // w ≠ w₀})) where
  Adj a b := match a, b with
    | none, none => False
    | none, some (_, w) => H.Adj w₀ w.1
    | some (_, w), none => H.Adj w.1 w₀
    | some (j₁, w₁), some (j₂, w₂) => j₁ = j₂ ∧ H.Adj w₁.1 w₂.1
  symm := ⟨by
    rintro (_ | ⟨j₁, w₁⟩) (_ | ⟨j₂, w₂⟩) h
    · exact h
    · exact h.symm
    · exact h.symm
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (_ | ⟨j, w⟩) h
    · exact h
    · exact H.loopless.irrefl w.1 h.2⟩

/-- Induced embedding of `H` as the `j`-th petal of `sunflowerRaw H w₀ m`. -/
private noncomputable def sunflowerPetalEmb (H : SimpleGraph W) (w₀ : W) (m : ℕ) (j : Fin m) :
    H ↪g sunflowerRaw H w₀ m := by
  classical
  exact
    { toFun := fun w ↦ if hw : w = w₀ then none else some (j, ⟨w, hw⟩)
      inj' := by
        intro a b hab
        by_cases ha : a = w₀ <;> by_cases hb : b = w₀
        · exact ha.trans hb.symm
        · simp [ha, hb] at hab
        · simp [ha, hb] at hab
        · simp only [ha, hb, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq]
            at hab
          exact hab.2
      map_rel_iff' := by
        intro a b
        by_cases ha : a = w₀ <;> by_cases hb : b = w₀
        · subst ha hb
          simp [sunflowerRaw]
        · subst ha
          simp [hb, sunflowerRaw]
        · subst hb
          simp [ha, sunflowerRaw]
        · simp [ha, hb, sunflowerRaw] }

/-- For any connected `H` with `|H| > 1`, `Alg_1` is not `w`-robust for any `w`
(`main.tex:492-500`). -/
theorem algOne_not_isRobust (H : SimpleGraph W) (hconn : H.Connected)
    (hk : 1 < Fintype.card W) (w : ℝ) : ¬ IsRobust H (algOne H) w := by
  classical
  rw [isRobust_iff]
  rintro ⟨α, hα, hbound⟩
  let w₀ : W := Classical.arbitrary W
  obtain ⟨m, hm⟩ := exists_nat_gt (max w 0 + α)
  let V := Option (Fin m × {x : W // x ≠ w₀})
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let G : SimpleGraph (Fin n) := (sunflowerRaw H w₀ m).map e.toEmbedding
  let u : Fin n → Bool := fun v ↦ decide (v ≠ e none)
  let hmap_iso : sunflowerRaw H w₀ m ≃g G :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        exact SimpleGraph.map_adj_apply }
  -- Step 1: Deleting `{e none}` makes `G` `H`-free, so `optCost H G ≤ 1`.
  have hhit0 : IsHittingSet H G {e none} := by
    rw [isHittingSet_iff_forall_embedding]
    intro f
    by_contra hnone
    push Not at hnone
    let f' : H ↪g sunflowerRaw H w₀ m := hmap_iso.symm.toEmbedding.comp f
    have hnot_none : ∀ x : W, f' x ≠ none := by
      intro x hx
      have heq : f x = e none := by
        have h1 : e (e.symm (f x)) = e none := congrArg e hx
        simpa using h1
      exact hnone x (Finset.mem_singleton.mpr heq)
    have hsome : ∀ x : W, ∃ p : Fin m × {y : W // y ≠ w₀}, f' x = some p := fun x ↦
      Option.ne_none_iff_exists'.mp (hnot_none x)
    choose p hp using hsome
    have hwalk : ∀ {a b : W} (_ : H.Walk a b), (p a).1 = (p b).1 := by
      intro a b q
      induction q with
      | nil => rfl
      | @cons a b c hab _ ih =>
        have hadj : (sunflowerRaw H w₀ m).Adj (f' a) (f' b) := f'.map_adj_iff.mpr hab
        rw [hp a, hp b] at hadj
        exact hadj.1.trans ih
    have hsame_petal : ∀ x : W, (p x).1 = (p w₀).1 := fun x ↦
      (hconn x w₀).elim fun q ↦ hwalk q
    have hinj : Function.Injective (fun x : W ↦ (p x).2) := by
      intro x y hxy
      have hp_eq : p x = p y := Prod.ext ((hsame_petal x).trans (hsame_petal y).symm) hxy
      exact f'.injective ((hp x).trans ((congrArg some hp_eq).trans (hp y).symm))
    have hle := Fintype.card_le_of_injective _ hinj
    have hlt : Fintype.card {y : W // y ≠ w₀} < Fintype.card W := by
      have hcard_eq : Fintype.card {y : W // y = w₀} = 1 :=
        Fintype.card_unique
      have hcompl : Fintype.card {y : W // y ≠ w₀} =
          Fintype.card W - Fintype.card {y : W // y = w₀} :=
        Fintype.card_subtype_compl (fun y : W ↦ y = w₀)
      omega
    omega
  have hopt_le : optCost H G ≤ 1 := by
    calc optCost H G ≤ ({e none} : Finset _).card := optCost_le_of_isHittingSet hhit0
      _ = 1 := Finset.card_singleton _
  -- Step 2: `adviceSet u` hits every copy of `H` (since `|H| > 1`), so `Alg_1` never deletes
  -- `e none`.
  have hadv_hit : IsHittingSet H G (adviceSet u) := by
    rw [isHittingSet_iff_forall_embedding]
    intro f
    have hnt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp hk
    obtain ⟨w₁, w₂, hne⟩ := exists_pair_ne W
    by_cases h1 : f w₁ = e none
    · refine ⟨w₂, (mem_adviceSet u (f w₂)).mpr ?_⟩
      have h2 : f w₂ ≠ e none := fun h2 ↦ hne (f.injective (h1.trans h2.symm))
      simp [u, h2]
    · exact ⟨w₁, (mem_adviceSet u (f w₁)).mpr (by simp [u, h1])⟩
  have hnot0 : e none ∉ (algOne H).run G u := by
    intro hmem
    have hsub := algOneRun_subset_adviceSet H G u hadv_hit hmem
    simp [u] at hsub
  -- Step 3: Each petal `j` yields an induced copy of `H`, forcing a deletion in petal `j`.
  have hpetal : ∀ j : Fin m, ∃ v : Fin n,
      v ∈ (algOne H).run G u ∧ ∃ y : {x : W // x ≠ w₀}, e.symm v = some (j, y) := by
    intro j
    let emb : H ↪g G := hmap_iso.toEmbedding.comp (sunflowerPetalEmb H w₀ m j)
    obtain ⟨x, hx⟩ := (isHittingSet_iff_forall_embedding H G ((algOne H).run G u)).mp
      ((algOne H).isHittingSet G u) emb
    have hx_ne : x ≠ w₀ := by
      intro hxeq
      subst hxeq
      have : emb w₀ = e none := by simp [emb, sunflowerPetalEmb, hmap_iso]
      rw [this] at hx
      exact hnot0 hx
    refine ⟨emb x, hx, ⟨x, hx_ne⟩, ?_⟩
    have hemb : emb x = e (some (j, ⟨x, hx_ne⟩)) := by
      simp [emb, sunflowerPetalEmb, hmap_iso, hx_ne]
    rw [hemb, Equiv.symm_apply_apply]
  choose pick hpick_mem hpick_petal using hpetal
  have hpick_inj : Function.Injective pick := by
    intro j₁ j₂ heq
    obtain ⟨y₁, hy₁⟩ := hpick_petal j₁
    obtain ⟨y₂, hy₂⟩ := hpick_petal j₂
    rw [heq] at hy₁
    have hsome := hy₁.symm.trans hy₂
    exact (Prod.mk.inj (Option.some.inj hsome)).1
  have hcost_ge : m ≤ (algOne H).cost G u := by
    rw [OnlinePredictionAlg.cost_eq]
    calc m = (Finset.univ : Finset (Fin m)).card := (Finset.card_fin m).symm
      _ = (Finset.univ.image pick).card := (Finset.card_image_of_injective _ hpick_inj).symm
      _ ≤ ((algOne H).run G u).card := Finset.card_le_card (by
          intro v hv
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
          exact hpick_mem j)
  have hcost_real : (m : ℝ) ≤ ((algOne H).cost G u : ℝ) := by exact_mod_cast hcost_ge
  have hopt_real : (optCost H G : ℝ) ≤ 1 := by exact_mod_cast hopt_le
  have hopt_nn : (0 : ℝ) ≤ (optCost H G : ℝ) := Nat.cast_nonneg _
  have hb := hbound G u
  have hw_le : w * (optCost H G : ℝ) ≤ max w 0 := by
    calc w * (optCost H G : ℝ) ≤ max w 0 * (optCost H G : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left w 0) hopt_nn
      _ ≤ max w 0 * 1 := mul_le_mul_of_nonneg_left hopt_real (le_max_right w 0)
      _ = max w 0 := mul_one _
  linarith

end AlgOne

end Papers.arxiv_2501_14537
