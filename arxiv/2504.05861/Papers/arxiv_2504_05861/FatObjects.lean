module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Timothy M. Chan, Zhengcheng
   Huang, Shakhar Smorodinsky, Csaba D. Toth, "Sparse Bounded Hop-Spanners for Geometric
   Intersection Graphs", arXiv:2504.05861, https://arxiv.org/abs/2504.05861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05861.Defs

import Papers.arxiv_2504_05861.Elementary
import Papers.arxiv_2504_05861.AxisAlignedBoxes
import Papers.arxiv_2504_05861.FatObjectsQuadtree
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2: 2-Hop Spanners for Fat Objects and Fat Axis-Aligned Boxes (`arXiv:2504.05861`)

This module formalizes the master fat-object 2-hop spanner reductions, Theorem 3.5
(`thm:2hop:fat:general`), Theorem 3.9 (`thm:2hop:fatbox`), and fatness of Euclidean balls and
bounded-aspect-ratio axis-aligned boxes (`main.tex:656`).

## Main results

* `fat_objects_twoHopSpanner_of_superlinear`: generic superlinear reduction from one-sided-clique
  2-hop spanners to non-bipartite fat-object 2-hop spanners.
* `fat_objects_twoHopSpanner_of_polylog`: generic polylog reduction (adding one log factor).
* `thm_2hop_fat_general`: Theorem 3.5 (`thm:2hop:fat:general`).
* `thm_2hop_fatbox`: Theorem 3.9 (`thm:2hop:fatbox`).
* `isFatFamily_euclideanBalls`, `isFatFamily_boundedAspectBoxes`: fatness of balls and
  bounded-aspect-ratio axis-aligned boxes.
-/

public section

namespace Papers.arxiv_2504_05861

open SimpleGraph

/-- **Master Superlinear Fat-Object 2-Hop Reduction**: if every one-sided clique bipartite
intersection subproblem `(U, W)` of a `c`-fat family `V` in `ℝ^d` admits a 2-hop spanner of size
at most `A * (|U| + |W|)^β` (with `β > 1`, `A > 0`), then `intersectionGraph V` admits a 2-hop
spanner of size at most `C * n^β`, where `C` depends only on `d, c, β, A`. -/
theorem fat_objects_twoHopSpanner_of_superlinear (d c : ℕ) {β A : ℝ} (hβ : 1 < β) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (V : Fin n → Set (EuclideanSpace ℝ (Fin d))),
      IsFatFamily c (Set.range V) →
      (∀ (U W : Finset (Fin n)), (∃ q, ∀ u ∈ U, q ∈ V u) →
        ∃ H : SimpleGraph (U ⊕ W),
          IsHopSpanner (bipartiteWithClique fun (u : U) (w : W) ↦ (V u.1 ∩ V w.1).Nonempty) 2 H ∧
          (H.edgeSet.ncard : ℝ) ≤ A * ((U.card + W.card : ℕ) : ℝ) ^ β) →
      ∃ H : SimpleGraph (Fin n),
        IsHopSpanner (intersectionGraph V) 2 H ∧
        (H.edgeSet.ncard : ℝ) ≤ C * (n : ℝ) ^ β := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · -- `d = 0`: every nonempty object is `{0}`, so `intersectionGraph V` is complete.
    refine ⟨1, zero_lt_one, fun n V hfat _ ↦ ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨⊥, by rw [isHopSpanner_iff_walk]; exact ⟨bot_le, fun x ↦ Fin.elim0 x⟩,
        by simp [Real.zero_rpow (by linarith : β ≠ 0)]⟩
    · let u₀ : Fin n := ⟨0, hn⟩
      let H : SimpleGraph (Fin n) :=
        { Adj := fun x y ↦ x ≠ y ∧ (x = u₀ ∨ y = u₀)
          symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
          loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
      refine ⟨H, ?_, ?_⟩
      · rw [isHopSpanner_iff_walk]
        refine ⟨fun x y ⟨hne, _⟩ ↦ ?_, fun x y hxy ↦ ?_⟩
        · obtain ⟨px, hpx⟩ := (hfat.1 (V x) ⟨x, rfl⟩).1
          obtain ⟨py, hpy⟩ := (hfat.1 (V y) ⟨y, rfl⟩).1
          have heq : px = py := Subsingleton.elim px py
          exact ⟨hne, px, hpx, heq ▸ hpy⟩
        · by_cases hx : x = u₀
          · exact ⟨Walk.cons ⟨hxy.ne, Or.inl hx⟩ .nil, by simp⟩
          · by_cases hy : y = u₀
            · exact ⟨Walk.cons ⟨hxy.ne, Or.inr hy⟩ .nil, by simp⟩
            · exact ⟨Walk.cons ⟨hx, Or.inr rfl⟩ (Walk.cons ⟨Ne.symm hy, Or.inl rfl⟩ .nil),
                by simp⟩
      · have hsub : H.edgeSet ⊆
            ((Finset.univ : Finset (Fin n)).image (fun x ↦ s(u₀, x)) : Finset (Sym2 (Fin n))) := by
          intro e he
          induction e using Sym2.ind with
          | _ x y =>
            simp only [mem_edgeSet, Finset.mem_coe, Finset.mem_image, Finset.mem_univ,
              true_and] at he ⊢
            rcases he.2 with rfl | rfl
            · exact ⟨y, rfl⟩
            · exact ⟨x, Sym2.eq_swap⟩
        have hnc : H.edgeSet.ncard ≤ n := by
          calc H.edgeSet.ncard
              ≤ (((Finset.univ : Finset (Fin n)).image (fun x ↦ s(u₀, x)) :
                  Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))).ncard :=
                Set.ncard_le_ncard hsub (Finset.finite_toSet _)
            _ = ((Finset.univ : Finset (Fin n)).image (fun x ↦ s(u₀, x))).card :=
                Set.ncard_coe_finset _
            _ ≤ n := Finset.card_image_le.trans (by simp)
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hpow : (n : ℝ) ≤ (n : ℝ) ^ β := by
          simpa using Real.rpow_le_rpow_of_exponent_le hn1 hβ.le
        calc (H.edgeSet.ncard : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnc
          _ ≤ 1 * (n : ℝ) ^ β := by linarith
  · -- `d ≥ 1`: apply Chan's shifting lemma + quadtree centroid recursion!
    let Calign : ℕ := 4 * d + 2
    let Qmax : ℕ := 2 ^ d * c * Calign ^ d + 1
    let α : ℝ := ((2 ^ d : ℕ) : ℝ) / ((2 ^ d + 1 : ℕ) : ℝ)
    have hα_pos : 0 < α := by positivity
    have hα_lt1 : α < 1 := by
      dsimp only [α]
      rw [div_lt_one (by positivity)]
      exact_mod_cast (show 2 ^ d < 2 ^ d + 1 by omega)
    have hαpow_lt1 : α ^ (β - 1) < 1 := Real.rpow_lt_one hα_pos.le hα_lt1 (by linarith)
    let Bconst : ℝ := (Qmax : ℝ) * A * (2 : ℝ) ^ β
    let M : ℝ := Bconst / (1 - α ^ (β - 1))
    have hM_pos : 0 < M := div_pos (by positivity) (by linarith)
    refine ⟨((2 * d + 1 : ℕ) : ℝ) * M, by positivity, fun n V hfat horacle ↦ ?_⟩
    obtain ⟨x₀, R, hR_pos, τ, hin0, hshift_pair⟩ :=
      exists_chan_shifts hd V (fun i ↦ hfat.1 _ ⟨i, rfl⟩)
    -- For each shift `j : Fin (2*d + 1)`, build a 2-hop spanner for the subset of `Calign`-aligned
    -- objects under `affMap x₀ R (τ j)`.
    have hfor_shift : ∀ j : Fin (2 * d + 1),
        let S₀ : Finset (Fin n) :=
          Finset.univ.filter fun i ↦ IsAligned (Calign : ℝ) (affMap x₀ R (τ j) '' V i)
        ∃ Hj : SimpleGraph (Fin n),
          Hj ≤ intersectionGraph V ∧
          (Hj.edgeSet.ncard : ℝ) ≤ M * (S₀.card : ℝ) ^ β ∧
          ∀ u ∈ S₀, ∀ v ∈ S₀, (intersectionGraph V).Adj u v →
            ∃ p : Hj.Walk u v, p.length ≤ 2 := by
      intro j
      let Vj : Fin n → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦ affMap x₀ R (τ j) '' V i
      have hfat_j : IsFatFamily c (Set.range Vj) := by
        have hr : Set.range Vj = (fun u ↦ affMap x₀ R (τ j) '' u) '' Set.range V := by
          ext s; simp [Vj]
        rw [hr]
        exact isFatFamily_affMap_image x₀ (τ j) hR_pos hfat
      have hinter_iff : ∀ u v : Fin n, (Vj u ∩ Vj v).Nonempty ↔ (V u ∩ V v).Nonempty := by
        intro u v
        constructor
        · rintro ⟨_, ⟨x, hxu, rfl⟩, ⟨y, hyv, hy⟩⟩
          have hxy := affMap_injective x₀ (τ j) hR_pos hy
          exact ⟨x, hxu, hxy ▸ hyv⟩
        · rintro ⟨x, hxu, hxv⟩
          exact ⟨affMap x₀ R (τ j) x, ⟨x, hxu, rfl⟩, ⟨x, hxv, rfl⟩⟩
      -- Strong induction on `k = S.card` for `S ⊆ S₀`.
      have hind : ∀ (k : ℕ) (S : Finset (Fin n)),
          S.card = k →
          (∀ i ∈ S, IsAligned (Calign : ℝ) (Vj i)) →
          ∃ H : SimpleGraph (Fin n),
            H ≤ intersectionGraph V ∧
            (H.edgeSet.ncard : ℝ) ≤ M * (k : ℝ) ^ β ∧
            ∀ u ∈ S, ∀ v ∈ S, (intersectionGraph V).Adj u v →
              ∃ p : H.Walk u v, p.length ≤ 2 := by
        intro k
        induction k using Nat.strong_induction_on with
        | ind k ih =>
          intro S hkS hSalign
          by_cases hk2 : k < 2
          · refine ⟨⊥, bot_le,
              by simp only [edgeSet_bot, Set.ncard_empty, Nat.cast_zero]; positivity,
              fun u hu v hv huv ↦ ?_⟩
            have heq : u = v := Finset.card_le_one.mp (show S.card ≤ 1 by omega) u hu v hv
            exact (huv.ne heq).elim
          · push Not at hk2
            -- Apply quadtree centroid decomposition on the subtype `S` (or on `Vj` with `S`).
            -- Wait: `exists_quadtree_centroid_partition` takes `halign` on all `Fin n`!
            -- Simply reindex `Vj` on `Fin k` via `S.equivFin`!
            let e : S ≃ Fin k := S.equivFinOfCardEq hkS
            let W : Fin k → Set (EuclideanSpace ℝ (Fin d)) := fun idx ↦ Vj (e.symm idx).1
            have hWfat : IsFatFamily c (Set.range W) := by
              have hsub : Set.range W ⊆ Set.range Vj := by
                rintro _ ⟨idx, rfl⟩; exact ⟨(e.symm idx).1, rfl⟩
              exact ⟨fun u hu ↦ hfat_j.1 u (hsub hu), fun a ℓ hℓ ↦ by
                obtain ⟨Q, hQc, hQh⟩ := hfat_j.2 a ℓ hℓ
                exact ⟨Q, hQc, fun u hu ↦ hQh u (hsub hu)⟩⟩
            obtain ⟨partsIdx, Q, hQcard, hparts_ok, hparts_sum, hparts_cov⟩ :=
              exists_quadtree_centroid_partition hd (by omega : 1 ≤ Calign) W hWfat
                (fun idx ↦ hSalign (e.symm idx).1 (e.symm idx).2)
                (fun idx ↦ hin0 j (e.symm idx).1)
                Finset.univ (by simpa using hk2)
            -- Map each part back to `Finset (Fin n)`
            let toS : Finset (Fin k) → Finset (Fin n) := fun P ↦ P.image fun idx ↦ (e.symm idx).1
            have htoS_card : ∀ P : Finset (Fin k), (toS P).card = P.card := fun P ↦
              Finset.card_image_of_injective P (Subtype.val_injective.comp e.symm.injective)
            -- Recursive spanner for each part `P ∈ partsIdx`
            have hrec_part : ∀ P : Finset (Fin k), P ∈ partsIdx →
                ∃ HP : SimpleGraph (Fin n),
                  HP ≤ intersectionGraph V ∧
                  (HP.edgeSet.ncard : ℝ) ≤ M * (P.card : ℝ) ^ β ∧
                  ∀ u ∈ toS P, ∀ v ∈ toS P, (intersectionGraph V).Adj u v →
                    ∃ p : HP.Walk u v, p.length ≤ 2 := by
              intro P hP
              have hPle : (2 ^ d + 1) * P.card ≤ 2 ^ d * k := by
                simpa using (hparts_ok P hP).2
              have hPlt : P.card < k := by
                have h2d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
                nlinarith
              have halignP : ∀ i ∈ toS P, IsAligned (Calign : ℝ) (Vj i) := by
                intro i hi
                obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hi
                exact hSalign (e.symm idx).1 (e.symm idx).2
              exact ih P.card hPlt (toS P) (htoS_card P) halignP
            -- One-sided clique spanner for each `q ∈ Q`
            have hq_span : ∀ q : EuclideanSpace ℝ (Fin d),
                let Uq : Finset (Fin n) := S.filter fun i ↦ q ∈ Vj i
                ∃ Hq : SimpleGraph (Fin n),
                  Hq ≤ intersectionGraph V ∧
                  (Hq.edgeSet.ncard : ℝ) ≤ A * ((2 * k : ℕ) : ℝ) ^ β ∧
                  ∀ u ∈ Uq, ∀ v ∈ S, u ≠ v → (V u ∩ V v).Nonempty →
                    ∃ p : Hq.Walk u v, p.length ≤ 2 := by
              intro q
              let Uq : Finset (Fin n) := S.filter fun i ↦ q ∈ Vj i
              -- Find preimage `q'` of `q` under `affMap x₀ R (τ j)`
              let q' : EuclideanSpace ℝ (Fin d) := R • (q - τ j) + x₀
              have hq'_all : ∀ u ∈ Uq, q' ∈ V u := by
                intro u hu
                obtain ⟨x, hxu, hxq⟩ := (Finset.mem_filter.mp hu).2
                have hx_eq : x = q' := by
                  dsimp only [q'] at hxq ⊢
                  rw [affMap_eq_smul_add] at hxq
                  rw [← hxq, add_sub_cancel_right, smul_smul, mul_inv_cancel₀ hR_pos.ne',
                    one_smul, sub_add_cancel]
                exact hx_eq ▸ hxu
              obtain ⟨H₀, hH₀_span, hH₀_card⟩ := horacle Uq S ⟨q', hq'_all⟩
              obtain ⟨Hq, hHq_le, hHq_card, hHq_cov⟩ :=
                project_clique_twoHopSpanner V Uq S q' hq'_all hH₀_span
              refine ⟨Hq, hHq_le, ?_, hHq_cov⟩
              have hUq_le : Uq.card ≤ k :=
                (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq hkS
              have hcard_le : ((Uq.card + S.card : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by
                exact_mod_cast (show Uq.card + S.card ≤ 2 * k by omega)
              calc (Hq.edgeSet.ncard : ℝ)
                  ≤ (H₀.edgeSet.ncard : ℝ) := by exact_mod_cast hHq_card
                _ ≤ A * ((Uq.card + S.card : ℕ) : ℝ) ^ β := hH₀_card
                _ ≤ A * ((2 * k : ℕ) : ℝ) ^ β :=
                    mul_le_mul_of_nonneg_left
                      (Real.rpow_le_rpow (by positivity) hcard_le (by linarith)) hA.le
            -- Combine all recursive spanners + all `Q`-clique spanners via `List.foldr (· ⊔ ·) ⊥`.
            choose HqFn hHq_le hHq_card hHq_cov using hq_span
            let recList : List (SimpleGraph (Fin n)) :=
              partsIdx.attach.map fun ⟨P, hP⟩ ↦ Classical.choose (hrec_part P hP)
            let qList : List (SimpleGraph (Fin n)) := Q.toList.map HqFn
            let Htot : SimpleGraph (Fin n) := (recList ++ qList).foldr (· ⊔ ·) ⊥
            refine ⟨Htot, ?_, ?_, ?_⟩
            · refine foldr_sup_le_of_forall fun H hH ↦ ?_
              rw [List.mem_append] at hH
              rcases hH with h1 | h2
              · obtain ⟨⟨P, hP⟩, _, rfl⟩ := List.mem_map.mp h1
                exact (Classical.choose_spec (hrec_part P hP)).1
              · obtain ⟨q, _, rfl⟩ := List.mem_map.mp h2
                exact hHq_le q
            · -- Bound total edge count using `∑ |P|^β ≤ α^{β-1} k^β`!
              have hrec_sum : (((recList.map fun H ↦ H.edgeSet.ncard).sum : ℕ) : ℝ) ≤
                  M * α ^ (β - 1) * (k : ℝ) ^ β := by
                have hmap : (((recList.map fun H ↦ H.edgeSet.ncard).sum : ℕ) : ℝ) ≤
                    (partsIdx.map fun P ↦ M * (P.card : ℝ) ^ β).sum := by
                  have hle_list : ∀ L : List {P // P ∈ partsIdx},
                      (((L.map fun ⟨P, hP⟩ ↦
                        (Classical.choose (hrec_part P hP)).edgeSet.ncard).sum : ℕ) : ℝ) ≤
                      (L.map fun ⟨P, _⟩ ↦ M * (P.card : ℝ) ^ β).sum := by
                    intro L
                    induction L with
                    | nil => simp
                    | cons x rest ihL =>
                      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
                      exact add_le_add (Classical.choose_spec (hrec_part x.1 x.2)).2.1 ihL
                  have h1 := hle_list partsIdx.attach
                  have h2 : (partsIdx.attach.map fun ⟨P, _⟩ ↦ M * (P.card : ℝ) ^ β) =
                      (partsIdx.map fun P ↦ M * (P.card : ℝ) ^ β) := by
                    simp
                  have h3 : recList.map (fun H ↦ H.edgeSet.ncard) =
                      partsIdx.attach.map (fun ⟨P, hP⟩ ↦
                        (Classical.choose (hrec_part P hP)).edgeSet.ncard) := by
                    dsimp only [recList]; rw [List.map_map]; rfl
                  rw [h3, ← h2]; exact h1
                have hterm : ∀ P ∈ partsIdx,
                    M * (P.card : ℝ) ^ β ≤
                      M * (α * (k : ℝ)) ^ (β - 1) * (P.card : ℝ) := by
                  intro P hP
                  rcases Nat.eq_zero_or_pos P.card with h0 | hpos
                  · simp [h0, Real.zero_rpow (by linarith : β ≠ 0)]
                  · have hPle : (P.card : ℝ) ≤ α * (k : ℝ) := by
                      have hnat : (2 ^ d + 1) * P.card ≤ 2 ^ d * k := by
                        simpa using (hparts_ok P hP).2
                      have hcast : ((2 ^ d + 1 : ℕ) : ℝ) * (P.card : ℝ) ≤
                          ((2 ^ d : ℕ) : ℝ) * (k : ℝ) := by exact_mod_cast hnat
                      dsimp only [α]
                      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
                      linarith
                    have hsplit : (P.card : ℝ) ^ β =
                        (P.card : ℝ) ^ (β - 1) * (P.card : ℝ) := by
                      have := Real.rpow_add (by exact_mod_cast hpos : (0 : ℝ) < (P.card : ℝ))
                        (β - 1) 1
                      simpa [sub_add_cancel] using this
                    rw [hsplit]
                    have hpow := Real.rpow_le_rpow (by positivity) hPle (by linarith : 0 ≤ β - 1)
                    have h1 := mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg P.card)
                    have h2 := mul_le_mul_of_nonneg_left h1 hM_pos.le
                    simpa only [mul_assoc] using h2
                have hsum_le : (partsIdx.map fun P ↦ M * (P.card : ℝ) ^ β).sum ≤
                    M * (α * (k : ℝ)) ^ (β - 1) * ((partsIdx.map Finset.card).sum : ℝ) := by
                  have hgen : ∀ L : List (Finset (Fin k)),
                      (∀ P ∈ L, M * (P.card : ℝ) ^ β ≤
                        M * (α * (k : ℝ)) ^ (β - 1) * (P.card : ℝ)) →
                      (L.map fun P ↦ M * (P.card : ℝ) ^ β).sum ≤
                        M * (α * (k : ℝ)) ^ (β - 1) * ((L.map Finset.card).sum : ℝ) := by
                    intro L hL
                    induction L with
                    | nil => simp
                    | cons P rest ihL =>
                      simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
                      exact add_le_add (hL P (List.mem_cons_self ..))
                        (ihL fun P' hP' ↦ hL P' (List.mem_cons_of_mem _ hP'))
                  exact hgen partsIdx hterm
                have hparts_sum' : ((partsIdx.map Finset.card).sum : ℝ) ≤ (k : ℝ) := by
                  exact_mod_cast (by simpa using hparts_sum)
                calc (((recList.map fun H ↦ H.edgeSet.ncard).sum : ℕ) : ℝ)
                    ≤ (partsIdx.map fun P ↦ M * (P.card : ℝ) ^ β).sum := hmap
                  _ ≤ M * (α * (k : ℝ)) ^ (β - 1) * ((partsIdx.map Finset.card).sum : ℝ) := hsum_le
                  _ ≤ M * (α * (k : ℝ)) ^ (β - 1) * (k : ℝ) :=
                      mul_le_mul_of_nonneg_left hparts_sum' (by positivity)
                  _ = M * α ^ (β - 1) * ((k : ℝ) ^ (β - 1) * (k : ℝ)) := by
                      rw [Real.mul_rpow hα_pos.le (by positivity)]; ring
                  _ = M * α ^ (β - 1) * (k : ℝ) ^ β := by
                      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
                      have hspl := Real.rpow_add hk_pos (β - 1) 1
                      simpa [sub_add_cancel] using congrArg (fun z ↦ M * α ^ (β - 1) * z) hspl.symm
              have hq_sum : (((qList.map fun H ↦ H.edgeSet.ncard).sum : ℕ) : ℝ) ≤
                  Bconst * (k : ℝ) ^ β := by
                have hgen : ∀ L : List (EuclideanSpace ℝ (Fin d)),
                    (((L.map fun q ↦ (HqFn q).edgeSet.ncard).sum : ℕ) : ℝ) ≤
                      (L.length : ℝ) * (A * ((2 * k : ℕ) : ℝ) ^ β) := by
                  intro L
                  induction L with
                  | nil => simp
                  | cons q rest ihL =>
                    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
                      Nat.cast_one]
                    have := add_le_add (hHq_card q) ihL
                    linarith
                have h1 := hgen Q.toList
                have h2 : qList.map (fun H ↦ H.edgeSet.ncard) =
                    Q.toList.map (fun q ↦ (HqFn q).edgeSet.ncard) := by
                  dsimp only [qList]; rw [List.map_map]; rfl
                rw [h2]
                have hlen : (Q.toList.length : ℝ) ≤ (Qmax : ℝ) := by
                  rw [Finset.length_toList]; exact_mod_cast hQcard
                have h2k : ((2 * k : ℕ) : ℝ) ^ β = (2 : ℝ) ^ β * (k : ℝ) ^ β := by
                  rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (by positivity)]
                calc (((Q.toList.map fun q ↦ (HqFn q).edgeSet.ncard).sum : ℕ) : ℝ)
                    ≤ (Q.toList.length : ℝ) * (A * ((2 * k : ℕ) : ℝ) ^ β) := h1
                  _ ≤ (Qmax : ℝ) * (A * ((2 * k : ℕ) : ℝ) ^ β) :=
                      mul_le_mul_of_nonneg_right hlen (by positivity)
                  _ = Bconst * (k : ℝ) ^ β := by dsimp only [Bconst]; rw [h2k]; ring
              have htot_nat : Htot.edgeSet.ncard ≤
                  (recList.map fun H ↦ H.edgeSet.ncard).sum +
                  (qList.map fun H ↦ H.edgeSet.ncard).sum := by
                have := sup_list_edgeSet_ncard_le (recList ++ qList)
                simpa [Htot, List.map_append, List.sum_append] using this
              have hM_rec : M * α ^ (β - 1) + Bconst = M := by
                dsimp only [M]
                have hne : 1 - α ^ (β - 1) ≠ 0 := by linarith
                field_simp [hne]; ring
              calc (Htot.edgeSet.ncard : ℝ)
                  ≤ (((recList.map fun H ↦ H.edgeSet.ncard).sum : ℕ) : ℝ) +
                    (((qList.map fun H ↦ H.edgeSet.ncard).sum : ℕ) : ℝ) := by
                      exact_mod_cast htot_nat
                _ ≤ M * α ^ (β - 1) * (k : ℝ) ^ β + Bconst * (k : ℝ) ^ β :=
                    add_le_add hrec_sum hq_sum
                _ = (M * α ^ (β - 1) + Bconst) * (k : ℝ) ^ β := by ring
                _ = M * (k : ℝ) ^ β := by rw [hM_rec]
            · -- 2-hop coverage for every edge `(u, v)` in `S`
              intro u hu v hv huv
              let iu : Fin k := e ⟨u, hu⟩
              let iv : Fin k := e ⟨v, hv⟩
              have hWuv : (W iu ∩ W iv).Nonempty := by
                dsimp only [W, iu, iv]
                simp only [Equiv.symm_apply_apply]
                exact (hinter_iff u v).mpr huv.2
              rcases hparts_cov iu (Finset.mem_univ _) iv (Finset.mem_univ _) hWuv with
                ⟨P, hP, hiuP, hivP⟩ | ⟨q, hqQ, hqu | hqv⟩
              · have huP : u ∈ toS P := Finset.mem_image.mpr ⟨iu, hiuP, by simp [iu]⟩
                have hvP : v ∈ toS P := Finset.mem_image.mpr ⟨iv, hivP, by simp [iv]⟩
                obtain ⟨p, hp⟩ := (Classical.choose_spec (hrec_part P hP)).2.2 u huP v hvP huv
                have hmem : Classical.choose (hrec_part P hP) ∈ recList ++ qList :=
                  List.mem_append_left _ (List.mem_map.mpr ⟨⟨P, hP⟩, List.mem_attach _ _, rfl⟩)
                exact ⟨p.map (Hom.ofLE (mem_foldr_sup_le hmem)), by simpa using hp⟩
              · have hqu' : q ∈ Vj u := by simpa [W, iu] using hqu
                obtain ⟨p, hp⟩ := hHq_cov q u (Finset.mem_filter.mpr ⟨hu, hqu'⟩) v hv huv.ne huv.2
                have hmem : HqFn q ∈ recList ++ qList :=
                  List.mem_append_right _ (List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hqQ, rfl⟩)
                exact ⟨p.map (Hom.ofLE (mem_foldr_sup_le hmem)), by simpa using hp⟩
              · have hqv' : q ∈ Vj v := by simpa [W, iv] using hqv
                obtain ⟨p, hp⟩ :=
                  hHq_cov q v (Finset.mem_filter.mpr ⟨hv, hqv'⟩) u hu huv.ne.symm
                    (Set.inter_comm (V v) (V u) ▸ huv.2)
                have hmem : HqFn q ∈ recList ++ qList :=
                  List.mem_append_right _ (List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hqQ, rfl⟩)
                exact ⟨p.reverse.map (Hom.ofLE (mem_foldr_sup_le hmem)), by simpa using hp⟩
      let S₀ : Finset (Fin n) := Finset.univ.filter fun i ↦ IsAligned (Calign : ℝ) (Vj i)
      exact hind S₀.card S₀ rfl (fun i hi ↦ (Finset.mem_filter.mp hi).2)
    choose HjFn hHj_le hHj_card hHj_cov using hfor_shift
    let shiftList : List (SimpleGraph (Fin n)) :=
      (Finset.univ : Finset (Fin (2 * d + 1))).toList.map HjFn
    let Hfinal : SimpleGraph (Fin n) := shiftList.foldr (· ⊔ ·) ⊥
    refine ⟨Hfinal, ?_, ?_⟩
    · rw [isHopSpanner_iff_walk]
      refine ⟨foldr_sup_le_of_forall fun H hH ↦ ?_, fun u v huv ↦ ?_⟩
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hH
        exact hHj_le j
      · obtain ⟨j, hju, hjv⟩ := hshift_pair u v
        obtain ⟨p, hp⟩ := hHj_cov j u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hju⟩)
          v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hjv⟩) huv
        have hmem : HjFn j ∈ shiftList :=
          List.mem_map.mpr ⟨j, Finset.mem_toList.mpr (Finset.mem_univ j), rfl⟩
        exact ⟨p.map (Hom.ofLE (mem_foldr_sup_le hmem)), by simpa using hp⟩
    · have hsum_le : (((shiftList.map fun H ↦ H.edgeSet.ncard).sum : ℕ) : ℝ) ≤
          ((2 * d + 1 : ℕ) : ℝ) * M * (n : ℝ) ^ β := by
        have hgen : ∀ L : List (Fin (2 * d + 1)),
            (((L.map fun j ↦ (HjFn j).edgeSet.ncard).sum : ℕ) : ℝ) ≤
              (L.length : ℝ) * (M * (n : ℝ) ^ β) := by
          intro L
          induction L with
          | nil => simp
          | cons j rest ihL =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
            have hj_le : ((HjFn j).edgeSet.ncard : ℝ) ≤ M * (n : ℝ) ^ β := by
              have hS_le : (((Finset.univ.filter fun i : Fin n ↦
                  IsAligned (Calign : ℝ) (affMap x₀ R (τ j) '' V i)).card : ℕ) : ℝ) ≤ (n : ℝ) := by
                exact_mod_cast ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
              exact (hHj_card j).trans
                (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (by positivity) hS_le (by linarith)) hM_pos.le)
            linarith
        have h1 := hgen (Finset.univ : Finset (Fin (2 * d + 1))).toList
        have h2 : shiftList.map (fun H ↦ H.edgeSet.ncard) =
            (Finset.univ : Finset (Fin (2 * d +
              1))).toList.map (fun j ↦ (HjFn j).edgeSet.ncard) := by
          dsimp only [shiftList]; rw [List.map_map]; rfl
        rw [h2]
        have hlen : ((Finset.univ : Finset (Fin (2 * d + 1))).toList.length : ℝ) =
            ((2 * d + 1 : ℕ) : ℝ) := by
          rw [Finset.length_toList]; simp
        rw [hlen] at h1
        linarith
      calc (Hfinal.edgeSet.ncard : ℝ)
          ≤ (((shiftList.map fun H ↦ H.edgeSet.ncard).sum : ℕ) : ℝ) := by
            exact_mod_cast sup_list_edgeSet_ncard_le shiftList
        _ ≤ ((2 * d + 1 : ℕ) : ℝ) * M * (n : ℝ) ^ β := hsum_le

/-- Helper inequality: for `L ≥ 1` and any `m : ℕ`, `(L - 1) ^ (m + 1) + L ^ m ≤ L ^ (m + 1)`. -/
private lemma sub_one_pow_add_pow_le {L : ℝ} (hL : 1 ≤ L) (m : ℕ) :
    (L - 1) ^ (m + 1) + L ^ m ≤ L ^ (m + 1) := by
  have hgeom : L ^ (m + 1) - (L - 1) ^ (m + 1) =
      ∑ j ∈ Finset.range (m + 1), L ^ j * (L - 1) ^ (m - j) := by
    have := geom_sum₂_mul L (L - 1) (m + 1)
    have hsub : L - (L - 1) = 1 := by ring
    rw [hsub, mul_one] at this
    exact this.symm
  have hterm : L ^ m ≤ ∑ j ∈ Finset.range (m + 1), L ^ j * (L - 1) ^ (m - j) := by
    have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
    have hnn : ∀ j ∈ Finset.range (m + 1), 0 ≤ L ^ j * (L - 1) ^ (m - j) := fun j _ ↦
      mul_nonneg (pow_nonneg (by linarith) j) (pow_nonneg (by linarith) (m - j))
    have := Finset.single_le_sum hnn hmem
    simpa [Nat.sub_self] using this
  linarith

/-- **Master Polylog Fat-Object 2-Hop Reduction**: if every one-sided clique bipartite
intersection subproblem `(U, W)` of a `c`-fat family `V` in `ℝ^d` (`d ≥ 1`) admits a 2-hop spanner
of size at most `A * (|U| + |W|) * (Real.log (|U| + |W|) + 1)^m`, then `intersectionGraph V`
admits a 2-hop spanner of size at most `C * n * (Real.log n)^(m + 1)` (for all `n : ℕ`). -/
theorem fat_objects_twoHopSpanner_of_polylog (d c m : ℕ) (hd : 1 ≤ d) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (V : Fin n → Set (EuclideanSpace ℝ (Fin d))),
      IsFatFamily c (Set.range V) →
      (∀ (U W : Finset (Fin n)), (∃ q, ∀ u ∈ U, q ∈ V u) →
        ∃ H : SimpleGraph (U ⊕ W),
          IsHopSpanner (bipartiteWithClique fun (u : U) (w : W) ↦ (V u.1 ∩ V w.1).Nonempty) 2 H ∧
          (H.edgeSet.ncard : ℝ) ≤
            A * ((U.card + W.card : ℕ) : ℝ) *
              (Real.log ((U.card + W.card : ℕ) : ℝ) + 1) ^ m) →
      ∃ H : SimpleGraph (Fin n),
        IsHopSpanner (intersectionGraph V) 2 H ∧
        (H.edgeSet.ncard : ℝ) ≤ C * (n : ℝ) * (Real.log (n : ℝ)) ^ (m + 1) := by
  classical
  let Calign : ℕ := 4 * d + 2
  let Qmax : ℕ := 2 ^ d * c * Calign ^ d + 1
  let invα : ℝ := ((2 ^ d + 1 : ℕ) : ℝ) / ((2 ^ d : ℕ) : ℝ)
  have hinvα_gt1 : 1 < invα := by
    dsimp only [invα]
    rw [one_lt_div (by positivity)]
    exact_mod_cast (show 2 ^ d < 2 ^ d + 1 by omega)
  let logInvα : ℝ := Real.log invα
  have hlogInvα_pos : 0 < logInvα := Real.log_pos hinvα_gt1
  -- Define `L k = Real.log k / logInvα + 1`. Note `Real.log (2 * k) + 1 ≤ κ * L k` for `k ≥ 2`!
  let κ : ℝ := max (logInvα) (Real.log 2 + 1)
  have hκ_pos : 0 < κ := lt_of_lt_of_le hlogInvα_pos (le_max_left _ _)
  let M : ℝ := (Qmax : ℝ) * A * 2 * κ ^ m
  have hM_pos : 0 < M := by positivity
  -- Final constant converting `(Real.log n / logInvα + 1)^(m + 1)` to `C * (Real.log n)^(m + 1)`
  -- for `n ≥ 2`: `L n ≤ (1 / logInvα + 1 / Real.log 2) * Real.log n`.
  let μ : ℝ := 1 / logInvα + 1 / Real.log 2
  have hμ_pos : 0 < μ := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  refine ⟨((2 * d + 1 : ℕ) : ℝ) * M * μ ^ (m + 1), by positivity, fun n V hfat horacle ↦ ?_⟩
  by_cases hn2 : n < 2
  · refine ⟨⊥, ?_, ?_⟩
    · rw [isHopSpanner_iff_walk]
      refine ⟨bot_le, fun u v huv ↦ ?_⟩
      exfalso; exact huv.ne (Fin.ext (by omega))
    · simp only [edgeSet_bot, Set.ncard_empty, Nat.cast_zero]
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := by
        interval_cases n <;> simp
      positivity
  · push Not at hn2
    obtain ⟨x₀, R, hR_pos, τ, hin0, hshift_pair⟩ :=
      exists_chan_shifts hd V (fun i ↦ hfat.1 _ ⟨i, rfl⟩)
    let Lf : ℕ → ℝ := fun k ↦ Real.log (k : ℝ) / logInvα + 1
    have hLf_ge1 : ∀ k : ℕ, 1 ≤ k → 1 ≤ Lf k := fun k hk ↦ by
      have : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
      dsimp only [Lf]; linarith [div_nonneg this hlogInvα_pos.le]
    have hLf_mono : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → Lf a ≤ Lf b := fun {a b} ha hab ↦ by
      dsimp only [Lf]
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
      have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
      have hlog := Real.log_le_log ha_pos habR
      linarith [div_le_div_of_nonneg_right hlog hlogInvα_pos.le]
    have hfor_shift : ∀ j : Fin (2 * d + 1),
        let S₀ : Finset (Fin n) :=
          Finset.univ.filter fun i ↦ IsAligned (Calign : ℝ) (affMap x₀ R (τ j) '' V i)
        ∃ Hj : SimpleGraph (Fin n),
          Hj ≤ intersectionGraph V ∧
          (Hj.edgeSet.ncard : ℝ) ≤ M * (S₀.card : ℝ) * (Lf (max S₀.card 1)) ^ (m + 1) ∧
          ∀ u ∈ S₀, ∀ v ∈ S₀, (intersectionGraph V).Adj u v →
            ∃ p : Hj.Walk u v, p.length ≤ 2 := by
      intro j
      let Vj : Fin n → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦ affMap x₀ R (τ j) '' V i
      have hfat_j : IsFatFamily c (Set.range Vj) := by
        have hr : Set.range Vj = (fun u ↦ affMap x₀ R (τ j) '' u) '' Set.range V := by
          ext s; simp [Vj]
        rw [hr]; exact isFatFamily_affMap_image x₀ (τ j) hR_pos hfat
      have hinter_iff : ∀ u v : Fin n, (Vj u ∩ Vj v).Nonempty ↔ (V u ∩ V v).Nonempty := by
        intro u v
        constructor
        · rintro ⟨_, ⟨x, hxu, rfl⟩, ⟨y, hyv, hy⟩⟩
          exact ⟨x, hxu, (affMap_injective x₀ (τ j) hR_pos hy) ▸ hyv⟩
        · rintro ⟨x, hxu, hxv⟩
          exact ⟨affMap x₀ R (τ j) x, ⟨x, hxu, rfl⟩, ⟨x, hxv, rfl⟩⟩
      have hind : ∀ (k : ℕ) (S : Finset (Fin n)),
          S.card = k →
          (∀ i ∈ S, IsAligned (Calign : ℝ) (Vj i)) →
          ∃ H : SimpleGraph (Fin n),
            H ≤ intersectionGraph V ∧
            (H.edgeSet.ncard : ℝ) ≤ M * (k : ℝ) * (Lf (max k 1)) ^ (m + 1) ∧
            ∀ u ∈ S, ∀ v ∈ S, (intersectionGraph V).Adj u v →
              ∃ p : H.Walk u v, p.length ≤ 2 := by
        intro k
        induction k using Nat.strong_induction_on with
        | ind k ih =>
          intro S hkS hSalign
          by_cases hk2 : k < 2
          · refine ⟨⊥, bot_le, ?_, fun u hu v hv huv ↦ ?_⟩
            · have h1 := hLf_ge1 (max k 1) (le_max_right k 1)
              simp only [edgeSet_bot, Set.ncard_empty, Nat.cast_zero]
              positivity
            · exact (huv.ne (Finset.card_le_one.mp (show S.card ≤ 1 by omega) u hu v hv)).elim
          · push Not at hk2
            have hk_max : max k 1 = k := max_eq_left (by omega)
            let e : S ≃ Fin k := S.equivFinOfCardEq hkS
            let W : Fin k → Set (EuclideanSpace ℝ (Fin d)) := fun idx ↦ Vj (e.symm idx).1
            have hWfat : IsFatFamily c (Set.range W) := by
              have hsub : Set.range W ⊆ Set.range Vj := by
                rintro _ ⟨idx, rfl⟩; exact ⟨(e.symm idx).1, rfl⟩
              exact ⟨fun u hu ↦ hfat_j.1 u (hsub hu), fun a ℓ hℓ ↦ by
                obtain ⟨Q, hQc, hQh⟩ := hfat_j.2 a ℓ hℓ
                exact ⟨Q, hQc, fun u hu ↦ hQh u (hsub hu)⟩⟩
            obtain ⟨partsIdx, Q, hQcard, hparts_ok, hparts_sum, hparts_cov⟩ :=
              exists_quadtree_centroid_partition hd (by omega : 1 ≤ Calign) W hWfat
                (fun idx ↦ hSalign (e.symm idx).1 (e.symm idx).2)
                (fun idx ↦ hin0 j (e.symm idx).1)
                Finset.univ (by simpa using hk2)
            let toS : Finset (Fin k) → Finset (Fin n) := fun P ↦ P.image fun idx ↦ (e.symm idx).1
            have htoS_card : ∀ P : Finset (Fin k), (toS P).card = P.card := fun P ↦
              Finset.card_image_of_injective P (Subtype.val_injective.comp e.symm.injective)
            have hrec_part : ∀ P : Finset (Fin k), P ∈ partsIdx →
                ∃ HP : SimpleGraph (Fin n),
                  HP ≤ intersectionGraph V ∧
                  (HP.edgeSet.ncard : ℝ) ≤ M * (P.card : ℝ) * (Lf (max P.card 1)) ^ (m + 1) ∧
                  ∀ u ∈ toS P, ∀ v ∈ toS P, (intersectionGraph V).Adj u v →
                    ∃ p : HP.Walk u v, p.length ≤ 2 := by
              intro P hP
              have hPle : (2 ^ d + 1) * P.card ≤ 2 ^ d * k := by
                simpa using (hparts_ok P hP).2
              have hPlt : P.card < k := by
                have h2d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
                nlinarith
              refine ih P.card hPlt (toS P) (htoS_card P) fun i hi ↦ ?_
              obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hi
              exact hSalign (e.symm idx).1 (e.symm idx).2
            have hq_span : ∀ q : EuclideanSpace ℝ (Fin d),
                let Uq : Finset (Fin n) := S.filter fun i ↦ q ∈ Vj i
                ∃ Hq : SimpleGraph (Fin n),
                  Hq ≤ intersectionGraph V ∧
                  (Hq.edgeSet.ncard : ℝ) ≤ A * (2 * (k : ℝ)) * (κ * Lf k) ^ m ∧
                  ∀ u ∈ Uq, ∀ v ∈ S, u ≠ v → (V u ∩ V v).Nonempty →
                    ∃ p : Hq.Walk u v, p.length ≤ 2 := by
              intro q
              let Uq : Finset (Fin n) := S.filter fun i ↦ q ∈ Vj i
              let q' : EuclideanSpace ℝ (Fin d) := R • (q - τ j) + x₀
              have hq'_all : ∀ u ∈ Uq, q' ∈ V u := by
                intro u hu
                obtain ⟨x, hxu, hxq⟩ := (Finset.mem_filter.mp hu).2
                have hx_eq : x = q' := by
                  dsimp only [q'] at hxq ⊢
                  rw [affMap_eq_smul_add] at hxq
                  rw [← hxq, add_sub_cancel_right, smul_smul, mul_inv_cancel₀ hR_pos.ne',
                    one_smul, sub_add_cancel]
                exact hx_eq ▸ hxu
              obtain ⟨H₀, hH₀_span, hH₀_card⟩ := horacle Uq S ⟨q', hq'_all⟩
              obtain ⟨Hq, hHq_le, hHq_card, hHq_cov⟩ :=
                project_clique_twoHopSpanner V Uq S q' hq'_all hH₀_span
              refine ⟨Hq, hHq_le, ?_, hHq_cov⟩
              have hUq_le : Uq.card ≤ k :=
                (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq hkS
              have hsum_pos : 1 ≤ Uq.card + S.card := by omega
              have hsum_le : ((Uq.card + S.card : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
                exact_mod_cast (show Uq.card + S.card ≤ 2 * k by omega)
              have hlog_le : Real.log ((Uq.card + S.card : ℕ) : ℝ) + 1 ≤ κ * Lf k := by
                have h1 : Real.log ((Uq.card + S.card : ℕ) : ℝ) ≤ Real.log (2 * (k : ℝ)) :=
                  Real.log_le_log (by exact_mod_cast hsum_pos) hsum_le
                have h2 : Real.log (2 * (k : ℝ)) = Real.log 2 + Real.log (k : ℝ) :=
                  Real.log_mul (by norm_num) (by positivity)
                have hlogk_nn : 0 ≤ Real.log (k : ℝ) :=
                  Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
                have hκ1 : logInvα ≤ κ := le_max_left _ _
                have hκ2 : Real.log 2 + 1 ≤ κ := le_max_right _ _
                dsimp only [Lf]
                have h3 : Real.log (k : ℝ) ≤ κ * (Real.log (k : ℝ) / logInvα) := by
                  rw [mul_div_assoc', le_div_iff₀ hlogInvα_pos]
                  nlinarith
                linarith
              calc (Hq.edgeSet.ncard : ℝ)
                  ≤ (H₀.edgeSet.ncard : ℝ) := by exact_mod_cast hHq_card
                _ ≤ A * ((Uq.card + S.card : ℕ) : ℝ) *
                    (Real.log ((Uq.card + S.card : ℕ) : ℝ) + 1) ^ m := hH₀_card
                _ ≤ A * (2 * (k : ℝ)) * (κ * Lf k) ^ m := by
                    have hlog_nn : 0 ≤ Real.log ((Uq.card + S.card : ℕ) : ℝ) + 1 := by
                      have := Real.log_nonneg (by exact_mod_cast hsum_pos :
                        (1 : ℝ) ≤ ((Uq.card + S.card : ℕ) : ℝ))
                      linarith
                    exact mul_le_mul
                      (mul_le_mul_of_nonneg_left hsum_le hA.le)
                      (pow_le_pow_left₀ hlog_nn hlog_le m)
                      (pow_nonneg hlog_nn m) (by positivity)
            choose HqFn hHq_le hHq_card hHq_cov using hq_span
            let recList : List (SimpleGraph (Fin n)) :=
              partsIdx.attach.map fun ⟨P, hP⟩ ↦ Classical.choose (hrec_part P hP)
            let qList : List (SimpleGraph (Fin n)) := Q.toList.map HqFn
            let Htot : SimpleGraph (Fin n) := (recList ++ qList).foldr (· ⊔ ·) ⊥
            refine ⟨Htot, ?_, ?_, ?_⟩
            · refine foldr_sup_le_of_forall fun H hH ↦ ?_
              rw [List.mem_append] at hH
              rcases hH with h1 | h2
              · obtain ⟨⟨P, hP⟩, _, rfl⟩ := List.mem_map.mp h1
                exact (Classical.choose_spec (hrec_part P hP)).1
              · obtain ⟨q, _, rfl⟩ := List.mem_map.mp h2
                exact hHq_le q
            · -- Bound edge count using `Lf (P.card) ≤ Lf k - 1` and `sub_one_pow_add_pow_le`!
              rw [hk_max]
              have hLfk_ge1 : 1 ≤ Lf k := hLf_ge1 k (by omega)
              have hrec_sum : (((recList.map fun H ↦ H.edgeSet.ncard).sum : ℕ) : ℝ) ≤
                  M * (k : ℝ) * (Lf k - 1) ^ (m + 1) := by
                have hmap : (((recList.map fun H ↦ H.edgeSet.ncard).sum : ℕ) : ℝ) ≤
                    (partsIdx.map fun P ↦
                      M * (P.card : ℝ) * (Lf (max P.card 1)) ^ (m + 1)).sum := by
                  have hle_list : ∀ L : List {P // P ∈ partsIdx},
                      (((L.map fun ⟨P, hP⟩ ↦
                        (Classical.choose (hrec_part P hP)).edgeSet.ncard).sum : ℕ) : ℝ) ≤
                      (L.map fun ⟨P, _⟩ ↦
                        M * (P.card : ℝ) * (Lf (max P.card 1)) ^ (m + 1)).sum := by
                    intro L
                    induction L with
                    | nil => simp
                    | cons x rest ihL =>
                      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
                      exact add_le_add (Classical.choose_spec (hrec_part x.1 x.2)).2.1 ihL
                  have h1 := hle_list partsIdx.attach
                  have h2 : (partsIdx.attach.map fun ⟨P, _⟩ ↦
                        M * (P.card : ℝ) * (Lf (max P.card 1)) ^ (m + 1)) =
                      (partsIdx.map fun P ↦
                        M * (P.card : ℝ) * (Lf (max P.card 1)) ^ (m + 1)) := by
                    simp
                  have h3 : recList.map (fun H ↦ H.edgeSet.ncard) =
                      partsIdx.attach.map (fun ⟨P, hP⟩ ↦
                        (Classical.choose (hrec_part P hP)).edgeSet.ncard) := by
                    dsimp only [recList]; rw [List.map_map]; rfl
                  rw [h3, ← h2]; exact h1
                have hterm : ∀ P ∈ partsIdx,
                    M * (P.card : ℝ) * (Lf (max P.card 1)) ^ (m + 1) ≤
                      M * (Lf k - 1) ^ (m + 1) * (P.card : ℝ) := by
                  intro P hP
                  rcases Nat.eq_zero_or_pos P.card with h0 | hpos
                  · simp [h0]
                  · have hmaxP : max P.card 1 = P.card := max_eq_left hpos
                    rw [hmaxP]
                    have hPle : (P.card : ℝ) * invα ≤ (k : ℝ) := by
                      have hnat : (2 ^ d + 1) * P.card ≤ 2 ^ d * k := by
                        simpa using (hparts_ok P hP).2
                      have hcast : ((2 ^ d + 1 : ℕ) : ℝ) * (P.card : ℝ) ≤
                          ((2 ^ d : ℕ) : ℝ) * (k : ℝ) := by exact_mod_cast hnat
                      dsimp only [invα]
                      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
                      linarith
                    have hlogP : Real.log (P.card : ℝ) + logInvα ≤ Real.log (k : ℝ) := by
                      rw [← Real.log_mul (by exact_mod_cast hpos.ne') (by linarith)]
                      exact Real.log_le_log (by positivity) hPle
                    have hLfP : Lf P.card ≤ Lf k - 1 := by
                      dsimp only [Lf]
                      have : (Real.log (P.card : ℝ) + logInvα) / logInvα ≤
                          Real.log (k : ℝ) / logInvα :=
                        div_le_div_of_nonneg_right hlogP hlogInvα_pos.le
                      rw [add_div, div_self hlogInvα_pos.ne'] at this
                      linarith
                    have hLfP_nn : 0 ≤ Lf P.card := by linarith [hLf_ge1 P.card hpos]
                    have hpow := pow_le_pow_left₀ hLfP_nn hLfP (m + 1)
                    have hmul := mul_le_mul_of_nonneg_left hpow
                      (mul_nonneg hM_pos.le (Nat.cast_nonneg P.card))
                    linarith
                have hgen : ∀ L : List (Finset (Fin k)),
                    (∀ P ∈ L, M * (P.card : ℝ) * (Lf (max P.card 1)) ^ (m + 1) ≤
                      M * (Lf k - 1) ^ (m + 1) * (P.card : ℝ)) →
                    (L.map fun P ↦ M * (P.card : ℝ) * (Lf (max P.card 1)) ^ (m + 1)).sum ≤
                      M * (Lf k - 1) ^ (m + 1) * ((L.map Finset.card).sum : ℝ) := by
                  intro L hL
                  induction L with
                  | nil => simp
                  | cons P rest ihL =>
                    simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
                    exact add_le_add (hL P (List.mem_cons_self ..))
                      (ihL fun P' hP' ↦ hL P' (List.mem_cons_of_mem _ hP'))
                have hparts_sum' : ((partsIdx.map Finset.card).sum : ℝ) ≤ (k : ℝ) := by
                  exact_mod_cast (by simpa using hparts_sum)
                calc (((recList.map fun H ↦ H.edgeSet.ncard).sum : ℕ) : ℝ)
                    ≤ (partsIdx.map fun P ↦
                        M * (P.card : ℝ) * (Lf (max P.card 1)) ^ (m + 1)).sum := hmap
                  _ ≤ M * (Lf k - 1) ^ (m + 1) * ((partsIdx.map Finset.card).sum : ℝ) :=
                      hgen partsIdx hterm
                  _ ≤ M * (Lf k - 1) ^ (m + 1) * (k : ℝ) :=
                      mul_le_mul_of_nonneg_left hparts_sum'
                        (mul_nonneg hM_pos.le (pow_nonneg (by linarith) _))
                  _ = M * (k : ℝ) * (Lf k - 1) ^ (m + 1) := by ring
              have hq_sum : (((qList.map fun H ↦ H.edgeSet.ncard).sum : ℕ) : ℝ) ≤
                  M * (k : ℝ) * (Lf k) ^ m := by
                have hgen : ∀ L : List (EuclideanSpace ℝ (Fin d)),
                    (((L.map fun q ↦ (HqFn q).edgeSet.ncard).sum : ℕ) : ℝ) ≤
                      (L.length : ℝ) * (A * (2 * (k : ℝ)) * (κ * Lf k) ^ m) := by
                  intro L
                  induction L with
                  | nil => simp
                  | cons q rest ihL =>
                    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
                      Nat.cast_one]
                    have := add_le_add (hHq_card q) ihL
                    linarith
                have h1 := hgen Q.toList
                have h2 : qList.map (fun H ↦ H.edgeSet.ncard) =
                    Q.toList.map (fun q ↦ (HqFn q).edgeSet.ncard) := by
                  dsimp only [qList]; rw [List.map_map]; rfl
                rw [h2]
                have hlen : (Q.toList.length : ℝ) ≤ (Qmax : ℝ) := by
                  rw [Finset.length_toList]; exact_mod_cast hQcard
                calc (((Q.toList.map fun q ↦ (HqFn q).edgeSet.ncard).sum : ℕ) : ℝ)
                    ≤ (Q.toList.length : ℝ) * (A * (2 * (k : ℝ)) * (κ * Lf k) ^ m) := h1
                  _ ≤ (Qmax : ℝ) * (A * (2 * (k : ℝ)) * (κ * Lf k) ^ m) :=
                      mul_le_mul_of_nonneg_right hlen (by positivity)
                  _ = M * (k : ℝ) * (Lf k) ^ m := by
                      dsimp only [M]; rw [mul_pow]; ring
              have htot_nat : Htot.edgeSet.ncard ≤
                  (recList.map fun H ↦ H.edgeSet.ncard).sum +
                  (qList.map fun H ↦ H.edgeSet.ncard).sum := by
                have := sup_list_edgeSet_ncard_le (recList ++ qList)
                simpa [Htot, List.map_append, List.sum_append] using this
              calc (Htot.edgeSet.ncard : ℝ)
                  ≤ (((recList.map fun H ↦ H.edgeSet.ncard).sum : ℕ) : ℝ) +
                    (((qList.map fun H ↦ H.edgeSet.ncard).sum : ℕ) : ℝ) := by
                      exact_mod_cast htot_nat
                _ ≤ M * (k : ℝ) * (Lf k - 1) ^ (m + 1) + M * (k : ℝ) * (Lf k) ^ m :=
                    add_le_add hrec_sum hq_sum
                _ = M * (k : ℝ) * ((Lf k - 1) ^ (m + 1) + (Lf k) ^ m) := by ring
                _ ≤ M * (k : ℝ) * (Lf k) ^ (m + 1) :=
                    mul_le_mul_of_nonneg_left (sub_one_pow_add_pow_le hLfk_ge1 m) (by positivity)
            · intro u hu v hv huv
              let iu : Fin k := e ⟨u, hu⟩
              let iv : Fin k := e ⟨v, hv⟩
              have hWuv : (W iu ∩ W iv).Nonempty := by
                dsimp only [W, iu, iv]
                simp only [Equiv.symm_apply_apply]
                exact (hinter_iff u v).mpr huv.2
              rcases hparts_cov iu (Finset.mem_univ _) iv (Finset.mem_univ _) hWuv with
                ⟨P, hP, hiuP, hivP⟩ | ⟨q, hqQ, hqu | hqv⟩
              · have huP : u ∈ toS P := Finset.mem_image.mpr ⟨iu, hiuP, by simp [iu]⟩
                have hvP : v ∈ toS P := Finset.mem_image.mpr ⟨iv, hivP, by simp [iv]⟩
                obtain ⟨p, hp⟩ := (Classical.choose_spec (hrec_part P hP)).2.2 u huP v hvP huv
                have hmem : Classical.choose (hrec_part P hP) ∈ recList ++ qList :=
                  List.mem_append_left _ (List.mem_map.mpr ⟨⟨P, hP⟩, List.mem_attach _ _, rfl⟩)
                exact ⟨p.map (Hom.ofLE (mem_foldr_sup_le hmem)), by simpa using hp⟩
              · have hqu' : q ∈ Vj u := by simpa [W, iu] using hqu
                obtain ⟨p, hp⟩ := hHq_cov q u (Finset.mem_filter.mpr ⟨hu, hqu'⟩) v hv huv.ne huv.2
                have hmem : HqFn q ∈ recList ++ qList :=
                  List.mem_append_right _ (List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hqQ, rfl⟩)
                exact ⟨p.map (Hom.ofLE (mem_foldr_sup_le hmem)), by simpa using hp⟩
              · have hqv' : q ∈ Vj v := by simpa [W, iv] using hqv
                obtain ⟨p, hp⟩ :=
                  hHq_cov q v (Finset.mem_filter.mpr ⟨hv, hqv'⟩) u hu huv.ne.symm
                    (Set.inter_comm (V v) (V u) ▸ huv.2)
                have hmem : HqFn q ∈ recList ++ qList :=
                  List.mem_append_right _ (List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hqQ, rfl⟩)
                exact ⟨p.reverse.map (Hom.ofLE (mem_foldr_sup_le hmem)), by simpa using hp⟩
      let S₀ : Finset (Fin n) := Finset.univ.filter fun i ↦ IsAligned (Calign : ℝ) (Vj i)
      exact hind S₀.card S₀ rfl (fun i hi ↦ (Finset.mem_filter.mp hi).2)
    choose HjFn hHj_le hHj_card hHj_cov using hfor_shift
    let shiftList : List (SimpleGraph (Fin n)) :=
      (Finset.univ : Finset (Fin (2 * d + 1))).toList.map HjFn
    let Hfinal : SimpleGraph (Fin n) := shiftList.foldr (· ⊔ ·) ⊥
    refine ⟨Hfinal, ?_, ?_⟩
    · rw [isHopSpanner_iff_walk]
      refine ⟨foldr_sup_le_of_forall fun H hH ↦ ?_, fun u v huv ↦ ?_⟩
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hH
        exact hHj_le j
      · obtain ⟨j, hju, hjv⟩ := hshift_pair u v
        obtain ⟨p, hp⟩ := hHj_cov j u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hju⟩)
          v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hjv⟩) huv
        have hmem : HjFn j ∈ shiftList :=
          List.mem_map.mpr ⟨j, Finset.mem_toList.mpr (Finset.mem_univ j), rfl⟩
        exact ⟨p.map (Hom.ofLE (mem_foldr_sup_le hmem)), by simpa using hp⟩
    · have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hLfn_le : Lf n ≤ μ * Real.log (n : ℝ) := by
        dsimp only [Lf, μ]
        have h1 : 1 ≤ (1 / Real.log 2) * Real.log (n : ℝ) := by
          rw [one_div_mul_eq_div, le_div_iff₀ hlog2_pos, one_mul]; exact hlogn_ge
        have h2 : Real.log (n : ℝ) / logInvα = (1 / logInvα) * Real.log (n : ℝ) := by ring
        linarith
      have hLfn_nn : 0 ≤ Lf n := by linarith [hLf_ge1 n (by omega)]
      have hpow_le : (Lf n) ^ (m + 1) ≤ μ ^ (m + 1) * (Real.log (n : ℝ)) ^ (m + 1) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hLfn_nn hLfn_le (m + 1)
      have hsum_le : (((shiftList.map fun H ↦ H.edgeSet.ncard).sum : ℕ) : ℝ) ≤
          ((2 * d + 1 : ℕ) : ℝ) * M * μ ^ (m + 1) * (n : ℝ) * (Real.log (n : ℝ)) ^ (m + 1) := by
        have hgen : ∀ L : List (Fin (2 * d + 1)),
            (((L.map fun j ↦ (HjFn j).edgeSet.ncard).sum : ℕ) : ℝ) ≤
              (L.length : ℝ) * (M * (n : ℝ) * (Lf n) ^ (m + 1)) := by
          intro L
          induction L with
          | nil => simp
          | cons j rest ihL =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
            let Sj := Finset.univ.filter fun i : Fin n ↦
              IsAligned (Calign : ℝ) (affMap x₀ R (τ j) '' V i)
            have hSj_le : Sj.card ≤ n := by simpa using Finset.card_le_univ Sj
            have hmax_le : max Sj.card 1 ≤ n := max_le hSj_le (by omega)
            have hLf_le : Lf (max Sj.card 1) ≤ Lf n := hLf_mono (le_max_right _ _) hmax_le
            have hj_le : ((HjFn j).edgeSet.ncard : ℝ) ≤ M * (n : ℝ) * (Lf n) ^ (m + 1) := by
              have h1 := hHj_card j
              have h2 : M * (Sj.card : ℝ) * (Lf (max Sj.card 1)) ^ (m + 1) ≤
                  M * (n : ℝ) * (Lf n) ^ (m + 1) :=
                mul_le_mul
                  (mul_le_mul_of_nonneg_left (by exact_mod_cast hSj_le) hM_pos.le)
                  (pow_le_pow_left₀ (by linarith [hLf_ge1 (max Sj.card 1) (le_max_right _ _)])
                    hLf_le (m + 1))
                  (pow_nonneg (by linarith [hLf_ge1 (max Sj.card 1) (le_max_right _ _)]) _)
                  (by positivity)
              exact h1.trans h2
            linarith
        have h1 := hgen (Finset.univ : Finset (Fin (2 * d + 1))).toList
        have h2 : shiftList.map (fun H ↦ H.edgeSet.ncard) =
            (Finset.univ : Finset (Fin (2 * d +
              1))).toList.map (fun j ↦ (HjFn j).edgeSet.ncard) := by
          dsimp only [shiftList]; rw [List.map_map]; rfl
        rw [h2]
        have hlen : ((Finset.univ : Finset (Fin (2 * d + 1))).toList.length : ℝ) =
            ((2 * d + 1 : ℕ) : ℝ) := by
          rw [Finset.length_toList]; simp
        rw [hlen] at h1
        calc ((((Finset.univ : Finset (Fin (2 * d + 1))).toList.map fun j ↦
                (HjFn j).edgeSet.ncard).sum : ℕ) : ℝ)
            ≤ ((2 * d + 1 : ℕ) : ℝ) * (M * (n : ℝ) * (Lf n) ^ (m + 1)) := h1
          _ ≤ ((2 * d + 1 : ℕ) : ℝ) *
                (M * (n : ℝ) * (μ ^ (m + 1) * (Real.log (n : ℝ)) ^ (m + 1))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (by positivity)
          _ = ((2 * d + 1 : ℕ) : ℝ) * M * μ ^ (m + 1) * (n : ℝ) * (Real.log (n : ℝ)) ^ (m + 1) := by
              ring
      calc (Hfinal.edgeSet.ncard : ℝ)
          ≤ (((shiftList.map fun H ↦ H.edgeSet.ncard).sum : ℕ) : ℝ) := by
            exact_mod_cast sup_list_edgeSet_ncard_le shiftList
        _ ≤ ((2 * d + 1 : ℕ) : ℝ) * M * μ ^ (m + 1) * (n : ℝ) * (Real.log (n : ℝ)) ^ (m + 1) :=
            hsum_le

/-! ### 4. Theorem 3.5 (`thm:2hop:fat:general`) and Theorem 3.9 (`thm:2hop:fatbox`) -/

/-- **Theorem 3.5** (`thm:2hop:fat:general`, `main.tex:659-663`): let `V` be a set of `n` `c`-fat
objects in `ℝ^d` for constant `d`. Then the intersection graph of `V` has a 2-hop spanner with
`O_{d, c}(n^{3/2})` edges. -/
theorem thm_2hop_fat_general (d c : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (V : Fin n → Set (EuclideanSpace ℝ (Fin d))),
      IsFatFamily c (Set.range V) →
      ∃ H : SimpleGraph (Fin n),
        IsHopSpanner (intersectionGraph V) 2 H ∧
        (H.edgeSet.ncard : ℝ) ≤ C * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  obtain ⟨C, hC, hmaster⟩ :=
    fat_objects_twoHopSpanner_of_superlinear d c (β := (3 : ℝ) / 2) (A := 12)
      (by norm_num) (by norm_num)
  refine ⟨C, hC, fun n V hfat ↦ hmaster n V hfat fun U W _ ↦ ?_⟩
  simpa [Fintype.card_coe] using
    cor_easy_2hop (fun (u : U) (w : W) ↦ (V u.1 ∩ V w.1).Nonempty)

/-- **Theorem 3.9** (`thm:2hop:fatbox`, `main.tex:748-751`): for every `d ≥ 2`, the intersection
graph of `n` `c`-fat axis-aligned boxes in `ℝ^d` has a 2-hop spanner with
`O_{d, c}(n (log n)^{d + 1})` edges. -/
theorem thm_2hop_fatbox (d c : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (B : Fin n → AxisAlignedBox d),
      IsFatFamily c (Set.range fun i ↦ (B i).toSet) →
      ∃ H : SimpleGraph (Fin n),
        IsHopSpanner (intersectionGraph fun i ↦ (B i).toSet) 2 H ∧
        (H.edgeSet.ncard : ℝ) ≤ C * (n : ℝ) * (Real.log (n : ℝ)) ^ (d + 1) := by
  classical
  -- Construct the one-sided-clique 2-hop spanner oracle from `exists_biclique_cover_boxes`.
  let A : ℝ := 2 * (10 : ℝ) ^ d * ((2 * (d + 1) : ℕ) : ℝ) ^ d / (Real.log 2) ^ d + 1
  have hA_pos : 0 < A := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  obtain ⟨C, hC, hmaster⟩ :=
    fat_objects_twoHopSpanner_of_polylog d c d (by omega) hA_pos
  refine ⟨C, hC, fun n B hfat ↦ hmaster n (fun i ↦ (B i).toSet) hfat fun U W _ ↦ ?_⟩
  obtain ⟨cov, hcov_sub, hcov_hit, hcov_wt⟩ :=
    exists_biclique_cover_boxes d B B U W
  -- Lift each biclique `(A_i, B_i)` in `cov` to a star 2-hop spanner on `U ⊕ W`, plus a star on
  -- `U`.
  have hbiclique_span : ∀ p ∈ cov,
      ∃ Hp : SimpleGraph (U ⊕ W),
        Hp ≤ bipartiteWithClique (fun (u : U) (w : W) ↦ ((B u.1).toSet ∩ (B w.1).toSet).Nonempty) ∧
        Hp.edgeSet.ncard ≤ p.1.card + p.2.card ∧
        ∀ u : U, ∀ w : W, u.1 ∈ p.1 → w.1 ∈ p.2 →
          ∃ r : Hp.Walk (Sum.inl u) (Sum.inr w), r.length ≤ 2 := by
    intro p hp
    obtain ⟨hA_sub, hB_sub, hinter⟩ := hcov_sub p hp
    by_cases hAne : p.1.Nonempty
    · obtain ⟨u₀, hu₀⟩ := hAne
      let u₀' : U := ⟨u₀, hA_sub hu₀⟩
      let Hp : SimpleGraph (U ⊕ W) :=
        { Adj := fun x y ↦ match x, y with
            | Sum.inl u₁, Sum.inl u₂ =>
                u₁ ≠ u₂ ∧ u₁.1 ∈ p.1 ∧ u₂.1 ∈ p.1 ∧ (u₁ = u₀' ∨ u₂ = u₀')
            | Sum.inl u, Sum.inr w => u = u₀' ∧ w.1 ∈ p.2
            | Sum.inr w, Sum.inl u => u = u₀' ∧ w.1 ∈ p.2
            | Sum.inr _, Sum.inr _ => False
          symm := ⟨by
            rintro (u₁ | w₁) (u₂ | w₂) h
            · exact ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩
            · exact h
            · exact h
            · exact h⟩
          loopless := ⟨fun x h ↦ by
            cases x with
            | inl u => exact h.1 rfl
            | inr w => exact h⟩ }
      refine ⟨Hp, ?_, ?_, ?_⟩
      · rintro (u₁ | w₁) (u₂ | w₂) h
        · exact h.1
        · rw [h.1]; exact hinter u₀ hu₀ w₂.1 h.2
        · rw [h.1]; exact hinter u₀ hu₀ w₁.1 h.2
        · exact h.elim
      · have hsubE : Hp.edgeSet ⊆
            ((p.1.attach.image fun ⟨a, ha⟩ ↦ s(Sum.inl u₀', Sum.inl ⟨a, hA_sub ha⟩)) ∪
             (p.2.attach.image fun ⟨b, hb⟩ ↦ s(Sum.inl u₀', Sum.inr ⟨b, hB_sub hb⟩)) :
              Finset (Sym2 (U ⊕ W))) := by
          intro e he
          induction e using Sym2.ind with
          | _ x y =>
            simp only [mem_edgeSet, Finset.mem_coe, Finset.mem_union, Finset.mem_image,
              Finset.mem_attach, true_and, Subtype.exists] at he ⊢
            rcases x with u₁ | w₁ <;> rcases y with u₂ | w₂
            · rcases he.2.2.2 with rfl | rfl
              · exact Or.inl ⟨u₂.1, he.2.2.1, rfl⟩
              · exact Or.inl ⟨u₁.1, he.2.1, Sym2.eq_swap⟩
            · rw [he.1]; exact Or.inr ⟨w₂.1, he.2, rfl⟩
            · rw [he.1]; exact Or.inr ⟨w₁.1, he.2, Sym2.eq_swap⟩
            · exact he.elim
        let E1 : Finset (Sym2 (U ⊕ W)) :=
          p.1.attach.image fun ⟨a, ha⟩ ↦ s(Sum.inl u₀', Sum.inl ⟨a, hA_sub ha⟩)
        let E2 : Finset (Sym2 (U ⊕ W)) :=
          p.2.attach.image fun ⟨b, hb⟩ ↦ s(Sum.inl u₀', Sum.inr ⟨b, hB_sub hb⟩)
        calc Hp.edgeSet.ncard
            ≤ ((E1 ∪ E2 : Finset (Sym2 (U ⊕ W))) : Set (Sym2 (U ⊕ W))).ncard :=
              Set.ncard_le_ncard hsubE (Finset.finite_toSet _)
          _ = (E1 ∪ E2).card := Set.ncard_coe_finset _
          _ ≤ E1.card + E2.card := Finset.card_union_le _ _
          _ ≤ p.1.attach.card + p.2.attach.card :=
              Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ = p.1.card + p.2.card := by simp
      · intro u w hu hw
        by_cases heq : u = u₀'
        · subst heq
          exact ⟨Walk.cons (show Hp.Adj (Sum.inl u₀') (Sum.inr w) from ⟨rfl, hw⟩) .nil, by simp⟩
        · exact ⟨Walk.cons
            (show Hp.Adj (Sum.inl u) (Sum.inl u₀') from ⟨heq, hu, hu₀, Or.inr rfl⟩)
            (Walk.cons (show Hp.Adj (Sum.inl u₀') (Sum.inr w) from ⟨rfl, hw⟩) .nil), by simp⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hAne
      exact ⟨⊥, bot_le, by simp, fun u _ hu _ ↦ by simp [hAne] at hu⟩
  obtain ⟨Hcl, hHcl_span, hHcl_card⟩ := exists_twoHopSpanner_clique_left (U := U) (V := W)
  let bList : List (SimpleGraph (U ⊕ W)) :=
    cov.attach.map fun ⟨p, hp⟩ ↦ Classical.choose (hbiclique_span p hp)
  let H : SimpleGraph (U ⊕ W) := Hcl ⊔ bList.foldr (· ⊔ ·) ⊥
  refine ⟨H, ?_, ?_⟩
  · rw [isHopSpanner_iff_walk]
    refine ⟨sup_le ?_ (foldr_sup_le_of_forall fun Hp hHp ↦ ?_), fun x y hxy ↦ ?_⟩
    · exact hHcl_span.le.trans (by
        rintro (u₁ | w₁) (u₂ | w₂) h
        · exact h
        · exact h.elim
        · exact h.elim
        · exact h.elim)
    · obtain ⟨⟨p, hp⟩, _, rfl⟩ := List.mem_map.mp hHp
      exact (Classical.choose_spec (hbiclique_span p hp)).1
    · rcases x with u₁ | w₁ <;> rcases y with u₂ | w₂
      · obtain ⟨r, hr⟩ := (isHopSpanner_iff_walk.mp hHcl_span).2 (Sum.inl u₁) (Sum.inl u₂) hxy
        exact ⟨r.map (Hom.ofLE le_sup_left), by simpa using hr⟩
      · obtain ⟨p, hp, hu1, hw2⟩ := hcov_hit u₁.1 u₁.2 w₂.1 w₂.2 hxy
        obtain ⟨r, hr⟩ := (Classical.choose_spec (hbiclique_span p hp)).2.2 u₁ w₂ hu1 hw2
        have hmem : Classical.choose (hbiclique_span p hp) ∈ bList :=
          List.mem_map.mpr ⟨⟨p, hp⟩, List.mem_attach _ _, rfl⟩
        exact ⟨r.map (Hom.ofLE ((mem_foldr_sup_le hmem).trans le_sup_right)), by simpa using hr⟩
      · obtain ⟨p, hp, hu2, hw1⟩ := hcov_hit u₂.1 u₂.2 w₁.1 w₁.2 hxy
        obtain ⟨r, hr⟩ := (Classical.choose_spec (hbiclique_span p hp)).2.2 u₂ w₁ hu2 hw1
        have hmem : Classical.choose (hbiclique_span p hp) ∈ bList :=
          List.mem_map.mpr ⟨⟨p, hp⟩, List.mem_attach _ _, rfl⟩
        exact ⟨r.reverse.map (Hom.ofLE ((mem_foldr_sup_le hmem).trans le_sup_right)),
          by simpa using hr⟩
      · exact hxy.elim
  · -- Edge count bound: `≤ |U| + 10^d * 2*(|U|+|W|) * (Nat.log 2 (2*(|U|+|W|)) + d + 1)^d`
    set N := U.card + W.card
    have hb_sum : (bList.map fun Hp ↦ Hp.edgeSet.ncard).sum ≤
        (cov.map fun p ↦ p.1.card + p.2.card).sum := by
      have hgen : ∀ L : List {p // p ∈ cov},
          (L.map fun ⟨p, hp⟩ ↦ (Classical.choose (hbiclique_span p hp)).edgeSet.ncard).sum ≤
          (L.map fun ⟨p, _⟩ ↦ p.1.card + p.2.card).sum := by
        intro L
        induction L with
        | nil => simp
        | cons x rest ihL =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (Classical.choose_spec (hbiclique_span x.1 x.2)).2.1 ihL
      have h1 := hgen cov.attach
      have h2 : (cov.attach.map fun ⟨p, _⟩ ↦ p.1.card + p.2.card) =
          (cov.map fun p ↦ p.1.card + p.2.card) := by
        have hgen2 : ∀ L : List (Finset (Fin n) × Finset (Fin n)),
            (L.attach.map fun ⟨p, _⟩ ↦ p.1.card + p.2.card) =
            (L.map fun p ↦ p.1.card + p.2.card) := fun L ↦ by
          induction L with
          | nil => rfl
          | cons a t ih =>
            simp only [List.attach_cons, List.map_cons, List.map_map]
            exact congrArg (List.cons _) ih
        exact hgen2 cov
      have h3 : bList.map (fun Hp ↦ Hp.edgeSet.ncard) =
          cov.attach.map (fun ⟨p,
            hp⟩ ↦ (Classical.choose (hbiclique_span p hp)).edgeSet.ncard) := by
        dsimp only [bList]; rw [List.map_map]; rfl
      rw [h3, ← h2]; exact h1
    have hH_nat : H.edgeSet.ncard ≤
        U.card + 10 ^ d * (2 * N) * (Nat.log 2 (2 * N) + (d + 1)) ^ d := by
      calc H.edgeSet.ncard
          ≤ Hcl.edgeSet.ncard + (bList.foldr (· ⊔ ·) ⊥).edgeSet.ncard := edgeSet_ncard_sup_le _ _
        _ ≤ U.card + (bList.map fun Hp ↦ Hp.edgeSet.ncard).sum :=
            Nat.add_le_add (by simpa [Fintype.card_coe] using hHcl_card)
              (sup_list_edgeSet_ncard_le bList)
        _ ≤ U.card + 10 ^ d * (2 * N) * (Nat.log 2 (2 * N) + (d + 1)) ^ d :=
            Nat.add_le_add_left (hb_sum.trans hcov_wt) _
    rcases Nat.eq_zero_or_pos N with hN0 | hN_pos
    · have hU0 : U.card = 0 := by omega
      have hH0 : H.edgeSet.ncard = 0 := by rw [hN0, hU0] at hH_nat; simpa using hH_nat
      simp [hH0, hN0]
    · have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN_pos)
      have hnatlog : ((Nat.log 2 (2 * N) : ℕ) : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 + 1 := by
        have hpow : (2 : ℝ) ^ (Nat.log 2 (2 * N)) ≤ (2 * N : ℕ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        have hlog := Real.log_le_log (by positivity) hpow
        rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by positivity)]
          at hlog
        have hdiv : ((Nat.log 2 (2 * N) : ℕ) : ℝ) ≤
          (Real.log 2 + Real.log (N : ℝ)) / Real.log 2 := by
          rw [le_div_iff₀ hlog2_pos]; linarith
        rw [add_div, div_self hlog2_pos.ne'] at hdiv
        linarith
      have hbrack : ((Nat.log 2 (2 * N) + (d + 1) : ℕ) : ℝ) ≤
          ((2 * (d + 1) : ℕ) : ℝ) / Real.log 2 * (Real.log (N : ℝ) + 1) := by
        have hlog2_lt1 : Real.log 2 < 1 := by
          rw [Real.log_lt_iff_lt_exp (by norm_num)]
          linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
        have h1 : (1 : ℝ) ≤ 1 / Real.log 2 := by
          rw [le_div_iff₀ hlog2_pos, one_mul]; exact hlog2_lt1.le
        have h2 : (d : ℝ) + 2 ≤ ((2 * (d + 1) : ℕ) : ℝ) / Real.log 2 := by
          calc (d : ℝ) + 2 ≤ ((2 * (d + 1) : ℕ) : ℝ) := by push_cast; linarith
            _ = ((2 * (d + 1) : ℕ) : ℝ) * 1 := (mul_one _).symm
            _ ≤ ((2 * (d + 1) : ℕ) : ℝ) * (1 / Real.log 2) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = ((2 * (d + 1) : ℕ) : ℝ) / Real.log 2 := by ring
        have h3 : Real.log (N : ℝ) / Real.log 2 ≤
            ((2 * (d + 1) : ℕ) : ℝ) / Real.log 2 * Real.log (N : ℝ) := by
          rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hlog2_pos]
          have h2d1 : (1 : ℝ) ≤ ((2 * (d + 1) : ℕ) : ℝ) := by
            exact_mod_cast (show 1 ≤ 2 * (d + 1) by omega)
          calc Real.log (N : ℝ) = 1 * Real.log (N : ℝ) := (one_mul _).symm
            _ ≤ ((2 * (d + 1) : ℕ) : ℝ) * Real.log (N : ℝ) :=
                mul_le_mul_of_nonneg_right h2d1 hlogN_nn
        have h4 : ((2 * (d + 1) : ℕ) : ℝ) / Real.log 2 * (Real.log (N : ℝ) + 1) =
            ((2 * (d + 1) : ℕ) : ℝ) / Real.log 2 * Real.log (N : ℝ) +
            ((2 * (d + 1) : ℕ) : ℝ) / Real.log 2 := by ring
        have hcast : ((Nat.log 2 (2 * N) + (d + 1) : ℕ) : ℝ) =
            ((Nat.log 2 (2 * N) : ℕ) : ℝ) + (d : ℝ) + 1 := by push_cast; ring
        linarith
      have hpow_brack : (((Nat.log 2 (2 * N) + (d + 1) : ℕ) : ℝ)) ^ d ≤
          (((2 * (d + 1) : ℕ) : ℝ) ^ d / (Real.log 2) ^ d) * (Real.log (N : ℝ) + 1) ^ d := by
        rw [← div_pow, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hbrack d
      have hU_le : (U.card : ℝ) ≤ (N : ℝ) * (Real.log (N : ℝ) + 1) ^ d := by
        have h1 : (U.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show U.card ≤ N by omega)
        have h2 : (1 : ℝ) ≤ (Real.log (N : ℝ) + 1) ^ d := one_le_pow₀ (by linarith)
        nlinarith
      calc (H.edgeSet.ncard : ℝ)
          ≤ (U.card : ℝ) + (10 : ℝ) ^ d * (2 * (N : ℝ)) *
              ((Nat.log 2 (2 * N) + (d + 1) : ℕ) : ℝ) ^ d := by exact_mod_cast hH_nat
        _ ≤ (N : ℝ) * (Real.log (N : ℝ) + 1) ^ d +
            (10 : ℝ) ^ d * (2 * (N : ℝ)) *
              ((((2 * (d + 1) : ℕ) : ℝ) ^ d / (Real.log 2) ^ d) * (Real.log (N : ℝ) + 1) ^ d) :=
            add_le_add hU_le (mul_le_mul_of_nonneg_left hpow_brack (by positivity))
        _ = A * (N : ℝ) * (Real.log (N : ℝ) + 1) ^ d := by dsimp only [A]; ring

/-! ### 5. Fatness of Euclidean Balls and Bounded-Aspect-Ratio Boxes (`main.tex:656`) -/

/-- Every family of Euclidean balls in `ℝ^d` is `c`-fat for a constant `c` depending only on `d`
(`main.tex:656`). -/
theorem isFatFamily_euclideanBalls (d : ℕ) :
    ∃ c : ℕ, IsFatFamily c (Set.range fun B : EuclideanBall d ↦ B.toSet) := by
  classical
  let K : ℕ := 4 * (d + 1)
  refine ⟨(K + 1) ^ d, ?_, ?_⟩
  · rintro _ ⟨B, rfl⟩
    exact ⟨⟨B.center, Metric.mem_closedBall_self B.radius_nonneg⟩, Metric.isBounded_closedBall⟩
  · intro a ℓ hℓ
    -- Grid of `(K + 1)^d` points covering `∏ [a i - ℓ/2, a i + 3*ℓ/2]` with mesh `2*ℓ / K ≤ ℓ /
    -- (2*(d+1))`.
    let gridPt : (Fin d → Fin (K + 1)) → EuclideanSpace ℝ (Fin d) := fun t ↦
      WithLp.toLp 2 fun i ↦ a i - ℓ / 2 + ((t i).1 : ℝ) * (2 * ℓ / (K : ℝ))
    let Q : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image gridPt
    refine ⟨Q, Finset.card_image_le.trans (by simp [Fintype.card_pi]), ?_⟩
    rintro _ ⟨B, rfl⟩ ⟨x, hxB, hxcube⟩ hdiam
    -- Since `diam (closedBall c r) ≤ 2 * r`, we have `ℓ / 2 ≤ B.radius`.
    have hrad : ℓ / 2 ≤ B.radius := by
      have hle : Metric.diam (Metric.closedBall B.center B.radius) ≤ 2 * B.radius :=
        Metric.diam_closedBall B.radius_nonneg
      dsimp only at hdiam
      rw [EuclideanBall.toSet_eq_closedBall] at hdiam
      linarith
    -- Pick a point `y` on the segment `[x, B.center]` with `dist x y ≤ ℓ/2` and
    -- `dist y B.center ≤ B.radius - ℓ/2` (so `closedBall y (ℓ/2) ⊆ B.toSet`).
    have hy_ex : ∃ y : EuclideanSpace ℝ (Fin d),
        dist x y ≤ ℓ / 2 ∧ dist y B.center ≤ B.radius - ℓ / 2 := by
      by_cases hclose : dist x B.center ≤ ℓ / 2
      · exact ⟨B.center, hclose, by simp; linarith⟩
      · push Not at hclose
        have hpos : 0 < dist x B.center := by linarith
        let θ : ℝ := (ℓ / 2) / dist x B.center
        have hθ_nn : 0 ≤ θ := by positivity
        have hθ_le1 : θ ≤ 1 := by
          dsimp only [θ]
          rw [div_le_one hpos]
          linarith
        let y : EuclideanSpace ℝ (Fin d) := x + θ • (B.center - x)
        refine ⟨y, ?_, ?_⟩
        · have h1 : dist x y = θ * dist x B.center := by
            dsimp only [y]
            rw [dist_eq_norm, show x - (x + θ • (B.center - x)) = -(θ • (B.center - x)) by abel,
              norm_neg, norm_smul, Real.norm_of_nonneg hθ_nn, _root_.dist_comm, dist_eq_norm]
          rw [h1]; dsimp only [θ]; rw [div_mul_cancel₀ _ hpos.ne']
        · have h2 : dist y B.center = (1 - θ) * dist x B.center := by
            dsimp only [y]
            rw [dist_eq_norm,
              show x + θ • (B.center - x) - B.center = (1 - θ) • (x - B.center) by
                rw [sub_smul, one_smul, smul_sub, smul_sub]; abel,
              norm_smul, Real.norm_of_nonneg (by linarith), dist_eq_norm]
          rw [h2, sub_mul, one_mul]
          dsimp only [θ]
          rw [div_mul_cancel₀ _ hpos.ne']
          have hx_le : dist x B.center ≤ B.radius := Metric.mem_closedBall.mp hxB
          linarith
    obtain ⟨y, hxy, hyc⟩ := hy_ex
    -- Every coordinate `y i` lies in `[a i - ℓ/2, a i + 3*ℓ/2]`, so nearest grid point `q` has
    -- `|q i - y i| ≤ 2*ℓ / K = ℓ / (2*(d+1))`, hence `dist q y ≤ ℓ/2`.
    let t : Fin d → Fin (K + 1) := fun i ↦
      ⟨min K ⌊(y i - (a i - ℓ / 2)) / (2 * ℓ / (K : ℝ))⌋.toNat,
        Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
    have hK_pos : (0 : ℝ) < (K : ℝ) := by dsimp only [K]; positivity
    have hstep_pos : 0 < 2 * ℓ / (K : ℝ) := div_pos (by linarith) hK_pos
    have hcoord_close : ∀ i : Fin d, |gridPt t i - y i| ≤ 2 * ℓ / (K : ℝ) := by
      intro i
      have hxi := hxcube i
      have hxy_i : |x i - y i| ≤ ℓ / 2 :=
        (by simpa [Real.dist_eq, dist_eq_norm] using PiLp.norm_apply_le (x - y) i :
          |x i - y i| ≤ dist x y).trans hxy
      have hy_lo : a i - ℓ / 2 ≤ y i := by linarith [(abs_le.mp hxy_i).2]
      have hy_hi : y i ≤ a i + 3 * ℓ / 2 := by linarith [(abs_le.mp hxy_i).1]
      set u := (y i - (a i - ℓ / 2)) / (2 * ℓ / (K : ℝ))
      have hu_nn : 0 ≤ u := div_nonneg (by linarith) hstep_pos.le
      have hu_leK : u ≤ (K : ℝ) := by
        dsimp only [u]
        rw [div_le_iff₀ hstep_pos]
        have : (K : ℝ) * (2 * ℓ / (K : ℝ)) = 2 * ℓ := mul_div_cancel₀ _ hK_pos.ne'
        linarith
      have hti_eq : ((t i).1 : ℝ) = min (K : ℝ) (⌊u⌋ : ℝ) := by
        dsimp only [t]
        rw [Nat.cast_min]
        congr 1
        exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hu_nn)
      have hdiff_u : |((t i).1 : ℝ) - u| ≤ 1 := by
        rw [hti_eq]
        have hfl_le : (⌊u⌋ : ℝ) ≤ u := Int.floor_le u
        have hfl_gt : u - 1 < (⌊u⌋ : ℝ) := by linarith [Int.lt_floor_add_one u]
        by_cases hle : (⌊u⌋ : ℝ) ≤ (K : ℝ)
        · rw [min_eq_right hle, abs_le]; constructor <;> linarith
        · rw [min_eq_left (le_of_not_ge hle), abs_le]; constructor <;> linarith
      have hgi : gridPt t i - y i = (((t i).1 : ℝ) - u) * (2 * ℓ / (K : ℝ)) := by
        simp only [gridPt]
        dsimp only [u]
        rw [sub_mul, div_mul_cancel₀ _ hstep_pos.ne']
        ring
      rw [hgi, abs_mul, abs_of_pos hstep_pos]
      calc |((t i).1 : ℝ) - u| * (2 * ℓ / (K : ℝ))
          ≤ 1 * (2 * ℓ / (K : ℝ)) := mul_le_mul_of_nonneg_right hdiff_u hstep_pos.le
        _ = 2 * ℓ / (K : ℝ) := one_mul _
    have hdist_qy : dist (gridPt t) y ≤ ℓ / 2 := by
      rw [EuclideanSpace.dist_eq]
      have hsq : ∑ i : Fin d, dist (gridPt t i) (y i) ^ 2 ≤ (ℓ / 2) ^ 2 := by
        calc ∑ i : Fin d, dist (gridPt t i) (y i) ^ 2
            ≤ ∑ _i : Fin d, (2 * ℓ / (K : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [Real.dist_eq]
              exact pow_le_pow_left₀ (abs_nonneg _) (hcoord_close i) 2
          _ = (d : ℝ) * (2 * ℓ / (K : ℝ)) ^ 2 := by simp
          _ ≤ (ℓ / 2) ^ 2 := by
              have hK4 : (K : ℝ) = 4 * ((d : ℝ) + 1) := by dsimp only [K]; push_cast; ring
              rw [hK4]
              have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
              have hle : (d : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith
              have heq : (2 * ℓ / (4 * ((d : ℝ) + 1))) ^ 2 =
                  (ℓ / 2) ^ 2 / ((d : ℝ) + 1) ^ 2 := by field_simp [hd1.ne']; ring
              rw [heq, mul_div_assoc', div_le_iff₀ (by positivity)]
              nlinarith [sq_nonneg (ℓ / 2)]
      calc Real.sqrt (∑ i : Fin d, dist (gridPt t i) (y i) ^ 2)
          ≤ Real.sqrt ((ℓ / 2) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = ℓ / 2 := Real.sqrt_sq (by linarith)
    refine ⟨gridPt t, Finset.mem_image_of_mem _ (Finset.mem_univ t), ?_⟩
    change gridPt t ∈ Metric.closedBall B.center B.radius
    rw [Metric.mem_closedBall]
    exact (dist_triangle (gridPt t) y B.center).trans (by linarith)

/-- Every family of axis-aligned boxes in `ℝ^d` of aspect ratio at most `α ≥ 1` is `c`-fat for a
constant `c` depending only on `d` and `α` (`main.tex:656`). -/
theorem isFatFamily_boundedAspectBoxes (d : ℕ) {α : ℝ} (hα : 1 ≤ α) :
    ∃ c : ℕ, IsFatFamily c
      {S : Set (EuclideanSpace ℝ (Fin d)) |
        ∃ B : AxisAlignedBox d, S = B.toSet ∧
          ∀ i j : Fin d, B.hi i - B.lo i ≤ α * (B.hi j - B.lo j)} := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, ?_, ?_⟩
    · rintro _ ⟨B, rfl, _⟩
      exact ⟨⟨0, fun i ↦ Fin.elim0 i⟩, Metric.isBounded_iff_subset_closedBall 0 |>.mpr
        ⟨0, fun x _ ↦ by simp [Subsingleton.elim x 0]⟩⟩
    · intro _ _ _
      exact ⟨{0}, by simp, fun _ ⟨B, hB, _⟩ _ _ ↦ ⟨0, Finset.mem_singleton_self 0,
        hB ▸ fun i ↦ Fin.elim0 i⟩⟩
  · let K : ℕ := 2 * Nat.ceil (α * (d : ℝ)) + 2
    have hK_ge : 2 * α * (d : ℝ) ≤ (K : ℝ) := by
      have hc := Nat.le_ceil (α * (d : ℝ))
      dsimp only [K]; push_cast; linarith
    refine ⟨(K + 3) ^ d, ?_, ?_⟩
    · rintro _ ⟨B, rfl, _⟩
      refine ⟨⟨WithLp.toLp 2 B.lo, fun i ↦ ⟨le_rfl, B.le i⟩⟩, ?_⟩
      let M : ℝ := ∑ i : Fin d, (|B.lo i| + |B.hi i|)
      rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d))]
      refine ⟨M, fun x hx ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
      have hterm : ∀ i : Fin d, ‖x i‖ ≤ |B.lo i| + |B.hi i| := by
        intro i
        have hxi := hx i
        rw [Real.norm_eq_abs, abs_le]
        constructor
        · linarith [neg_abs_le (B.lo i), abs_nonneg (B.hi i)]
        · linarith [le_abs_self (B.hi i), abs_nonneg (B.lo i)]
      have hM_nn : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ by positivity
      have hsq : ∑ i : Fin d, ‖x i‖ ^ 2 ≤ M ^ 2 := by
        calc ∑ i : Fin d, ‖x i‖ ^ 2
            ≤ ∑ i : Fin d, (|B.lo i| + |B.hi i|) ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ sq_le_sq.mpr (by
                rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]; exact hterm i)
          _ ≤ (∑ i : Fin d, (|B.lo i| + |B.hi i|)) ^ 2 :=
              Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ by positivity
      calc Real.sqrt (∑ i : Fin d, ‖x i‖ ^ 2) ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt hsq
        _ = M := Real.sqrt_sq hM_nn
    · intro a ℓ hℓ
      let step : ℝ := ℓ / (K : ℝ)
      have hK_pos : (0 : ℝ) < (K : ℝ) := by dsimp only [K]; positivity
      have hstep_pos : 0 < step := div_pos hℓ hK_pos
      let gridPt : (Fin d → Fin (K + 3)) → EuclideanSpace ℝ (Fin d) := fun t ↦
        WithLp.toLp 2 fun i ↦ a i - step + ((t i).1 : ℝ) * step
      let Q : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image gridPt
      refine ⟨Q, Finset.card_image_le.trans (by simp [Fintype.card_pi]), ?_⟩
      rintro _ ⟨B, rfl, hasp⟩ ⟨x, hxB, hxcube⟩ hdiam
      -- Lower-bound every side `B.hi i - B.lo i` by `2 * step`!
      have hside_ge : ∀ i : Fin d, 2 * step ≤ B.hi i - B.lo i := by
        intro i
        have hdiam_le : Metric.diam B.toSet ≤ (d : ℝ) * (α * (B.hi i - B.lo i)) := by
          refine Metric.diam_le_of_forall_dist_le (by
            have := B.le i; positivity) fun y hy z hz ↦ ?_
          rw [EuclideanSpace.dist_eq]
          have hsq : ∑ j : Fin d, dist (y j) (z j) ^ 2 ≤
              ((d : ℝ) * (α * (B.hi i - B.lo i))) ^ 2 := by
            have hterm : ∀ j : Fin d,
                dist (y j) (z j) ^ 2 ≤ (α * (B.hi i - B.lo i)) ^ 2 := fun j ↦ by
              have habs : |y j - z j| ≤ α * (B.hi i - B.lo i) := by
                have hyj := hy j; have hzj := hz j; have haj := hasp j i
                rw [abs_le]; constructor <;> linarith
              rw [Real.dist_eq]
              exact pow_le_pow_left₀ (abs_nonneg _) habs 2
            calc ∑ j : Fin d, dist (y j) (z j) ^ 2
                ≤ ∑ _j : Fin d, (α * (B.hi i - B.lo i)) ^ 2 :=
                  Finset.sum_le_sum fun j _ ↦ hterm j
              _ = (d : ℝ) * (α * (B.hi i - B.lo i)) ^ 2 := by simp
              _ ≤ (d : ℝ) ^ 2 * (α * (B.hi i - B.lo i)) ^ 2 := by
                  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
                  have hdle : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
                  exact mul_le_mul_of_nonneg_right hdle (sq_nonneg _)
              _ = ((d : ℝ) * (α * (B.hi i - B.lo i))) ^ 2 := by ring
          calc Real.sqrt (∑ j : Fin d, dist (y j) (z j) ^ 2)
              ≤ Real.sqrt (((d : ℝ) * (α * (B.hi i - B.lo i))) ^ 2) := Real.sqrt_le_sqrt hsq
            _ = (d : ℝ) * (α * (B.hi i - B.lo i)) :=
                Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg d)
                  (mul_nonneg (by linarith) (by linarith [B.le i])))
        have h1 : ℓ ≤ (d : ℝ) * (α * (B.hi i - B.lo i)) := hdiam.trans hdiam_le
        dsimp only [step]
        rw [mul_div_assoc', div_le_iff₀ hK_pos]
        nlinarith [B.le i]
      -- For each coordinate `i`, `[B.lo i, B.hi i]` contains `x i ∈ [a i, a i + ℓ]` and has length
      -- `≥ 2 * step`, so it contains a subinterval `[u_i, u_i + step]` inside `[a i - step, a i + ℓ
      -- + step]`,
      -- which contains a grid point `a i - step + k * step` with `0 ≤ k ≤ K + 2`!
      have hcoord_hit : ∀ i : Fin d, ∃ k : Fin (K + 3),
          B.lo i ≤ a i - step + (k.1 : ℝ) * step ∧ a i - step + (k.1 : ℝ) * step ≤ B.hi i := by
        intro i
        have hxi_B := hxB i
        have hxi_c := hxcube i
        have hside := hside_ge i
        let u : ℝ := max (B.lo i) (a i - step)
        have hu_lo : B.lo i ≤ u := le_max_left _ _
        have hu_ge : a i - step ≤ u := le_max_right _ _
        have hu_hi : u + step ≤ B.hi i := by
          dsimp only [u]
          rcases max_cases (B.lo i) (a i - step) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
        have hu_le : u ≤ a i + ℓ := by
          dsimp only [u]
          exact max_le (by linarith) (by linarith)
        let k0 : ℤ := ⌈(u - (a i - step)) / step⌉
        have hk0_nn : 0 ≤ k0 := Int.ceil_nonneg (div_nonneg (by linarith) hstep_pos.le)
        have hk0_le : k0 ≤ (K + 2 : ℤ) := by
          refine Int.ceil_le.mpr ?_
          rw [div_le_iff₀ hstep_pos]
          have hKs : (K : ℝ) * step = ℓ := mul_div_cancel₀ ℓ hK_pos.ne'
          push_cast; linarith
        refine ⟨⟨k0.toNat, by omega⟩, ?_, ?_⟩
        · have hkcast : ((k0.toNat : ℕ) : ℝ) = (k0 : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hk0_nn
          rw [hkcast]
          have h1 := Int.le_ceil ((u - (a i - step)) / step)
          have h1' := mul_le_mul_of_nonneg_right h1 hstep_pos.le
          rw [div_mul_cancel₀ _ hstep_pos.ne'] at h1'
          linarith
        · have hkcast : ((k0.toNat : ℕ) : ℝ) = (k0 : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hk0_nn
          rw [hkcast]
          have h2 : (k0 : ℝ) < (u - (a i - step)) / step + 1 := Int.ceil_lt_add_one _
          have h2' := mul_lt_mul_of_pos_right h2 hstep_pos
          rw [add_mul, one_mul, div_mul_cancel₀ _ hstep_pos.ne'] at h2'
          linarith
      choose kFn hk_lo hk_hi using hcoord_hit
      refine ⟨gridPt kFn, Finset.mem_image_of_mem _ (Finset.mem_univ kFn), fun i ↦ ?_⟩
      simp only [gridPt]
      exact ⟨hk_lo i, hk_hi i⟩

end Papers.arxiv_2504_05861
