module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacobus Conradi, Ivor van der Hoog, Thijs
   van der Horst, Tim Ophelders, "Computing the Fréchet Distance When Just One Curve is
   $c$-Packed: A Simple Almost-Tight Algorithm", arXiv:2508.10537,
   https://arxiv.org/abs/2508.10537. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10537.AltGodau
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Attainment and Reachability Equivalence for Continuous Fréchet Distance

This module proves right-closedness of Alt–Godau reachability as `δ ↓ Δ` and establishes the
three-way equivalence (`arXiv:2508.10537`, Section 2, `main.tex` L201):

- `frechetDist_le_iff_altGodau`: `frechetDist P Q ≤ Δ ↔ altGodauReachable P Q Δ`.
- `frechetDist_le_iff_reachable`: `frechetDist P Q ≤ Δ ↔ IsReachable P Q Δ P.paramLen Q.paramLen`.
- `exists_optimal_matching`: exact attainment of the minimum in `frechetDist P Q`.
-/

public section

namespace Papers.arxiv_2508_10537

/-! ### Right-Closedness in `δ` and Exact Attainment of `frechetDist` -/

/-- Auxiliary sentinel value `getD 2` on `Option ℝ` (every valid offset lies in `[0, 1] < 2`). -/
private def optVal (o : Option ℝ) : ℝ := o.getD 2

private theorem optVal_le_one_iff {o : Option ℝ}
    (hbound : ∀ r, o = some r → r ∈ Set.Icc (0 : ℝ) 1) :
    optVal o ≤ 1 ↔ o.isSome := by
  cases o with
  | none => simp [optVal]
  | some r =>
    have hr := hbound r rfl
    simp [optVal, hr.2]

private theorem cellReach_antitone {d : ℕ} (P Q : PolygonalCurve d) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ : δ₁ ≤ δ₂) (i j : ℕ) (hi : i < P.numEdges) (hj : j < Q.numEdges) :
    optVal (cellReach P Q δ₂ i j).1 ≤ optVal (cellReach P Q δ₁ i j).1 ∧
    optVal (cellReach P Q δ₂ i j).2 ≤ optVal (cellReach P Q δ₁ i j).2 := by
  have hs₁ := cellReach_sound P Q hδ₁ (i + j) i j rfl hi hj
  have hc₂ := cellReach_complete P Q (le_trans hδ₁ hδ) (i + j) i j rfl hi hj
  have hmono_reach : ∀ x y, IsReachable P Q δ₁ x y → IsReachable P Q δ₂ x y := by
    intro x y hr
    rw [isReachable_iff] at hr ⊢
    obtain ⟨f, g, hfg⟩ := hr
    refine ⟨f, g, fun t ht => ?_⟩
    have h1 := hfg t ht
    rw [mem_freeSpace_iff, isFreePoint_iff] at h1 ⊢
    exact ⟨h1.1, h1.2.1, le_trans h1.2.2 hδ⟩
  constructor
  · cases h1 : (cellReach P Q δ₁ i j).1 with
    | none =>
      cases h2 : (cellReach P Q δ₂ i j).1 with
      | none => exact le_rfl
      | some r₂ =>
        have hr₂ := (cellReach_sound P Q (le_trans hδ₁ hδ) (i + j) i j rfl hi hj).1 r₂ h2
        simp only [optVal, Option.getD_some, Option.getD_none]
        linarith [hr₂.1.2]
    | some r₁ =>
      obtain ⟨hr₁01, hreach₁⟩ := hs₁.1 r₁ h1
      obtain ⟨r₂, hr₂, hle⟩ := hc₂.1 r₁ hr₁01 (hmono_reach _ _ hreach₁)
      rw [hr₂]
      exact hle
  · cases h1 : (cellReach P Q δ₁ i j).2 with
    | none =>
      cases h2 : (cellReach P Q δ₂ i j).2 with
      | none => exact le_rfl
      | some r₂ =>
        have hr₂ := (cellReach_sound P Q (le_trans hδ₁ hδ) (i + j) i j rfl hi hj).2 r₂ h2
        simp only [optVal, Option.getD_some, Option.getD_none]
        linarith [hr₂.1.2]
    | some r₁ =>
      obtain ⟨hr₁01, hreach₁⟩ := hs₁.2 r₁ h1
      obtain ⟨r₂, hr₂, hle⟩ := hc₂.2 r₁ hr₁01 (hmono_reach _ _ hreach₁)
      rw [hr₂]
      exact hle

/-- Closedness of `cellReach` under `δ_k = Δ + 1 / (k + 1) ↓ Δ`. -/
private theorem cellReach_closed_below {d : ℕ} (P Q : PolygonalCurve d) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∀ s i j : ℕ, i + j = s → i < P.numEdges → j < Q.numEdges →
      ((∀ k : ℕ, (cellReach P Q (Δ + 1 / ((k : ℝ) + 1)) i j).1.isSome) →
        optVal (cellReach P Q Δ i j).1 ≤
          ⨆ k : ℕ, optVal (cellReach P Q (Δ + 1 / ((k : ℝ) + 1)) i j).1) ∧
      ((∀ k : ℕ, (cellReach P Q (Δ + 1 / ((k : ℝ) + 1)) i j).2.isSome) →
        optVal (cellReach P Q Δ i j).2 ≤
          ⨆ k : ℕ, optVal (cellReach P Q (Δ + 1 / ((k : ℝ) + 1)) i j).2) := by
  let δseq : ℕ → ℝ := fun k => Δ + 1 / ((k : ℝ) + 1)
  have hδpos : ∀ k : ℕ, 0 ≤ δseq k := fun k => by
    dsimp [δseq]; positivity
  have hδanti : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → δseq k₂ ≤ δseq k₁ := fun {k₁ k₂} h => by
    dsimp [δseq]
    have h1 : (0 : ℝ) < (k₁ : ℝ) + 1 := by positivity
    have h2 : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right h 1
    linarith [one_div_le_one_div_of_le h1 h2]
  have hlim_dist : ∀ (e : Segment d) (q : EuclideanSpace ℝ (Fin d)) (r : ℕ → ℝ),
      Monotone r → (∀ k, r k ∈ Set.Icc (0 : ℝ) 1) →
      (∀ k, dist (e.eval (r k)) q ≤ δseq k) →
      (⨆ k, r k) ∈ Set.Icc (0 : ℝ) 1 ∧ dist (e.eval (⨆ k, r k)) q ≤ Δ := by
    intro e q r hmono hr01 hdist
    have hbdd : BddAbove (Set.range r) := ⟨1, by rintro _ ⟨k, rfl⟩; exact (hr01 k).2⟩
    have hr_tend : Filter.Tendsto r Filter.atTop (nhds (⨆ k, r k)) :=
      tendsto_atTop_ciSup hmono hbdd
    have h0 : 0 ≤ ⨆ k, r k := le_trans (hr01 0).1 (le_ciSup hbdd 0)
    have h1 : ⨆ k, r k ≤ 1 := ciSup_le fun k => (hr01 k).2
    have hδ_tend : Filter.Tendsto δseq Filter.atTop (nhds Δ) := by
      have hinv : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [δseq, add_zero] using tendsto_const_nhds.add hinv
    have hdist_tend : Filter.Tendsto (fun k => dist (e.eval (r k)) q) Filter.atTop
        (nhds (dist (e.eval (⨆ k, r k)) q)) :=
      ((e.continuous_eval.dist continuous_const).tendsto _).comp hr_tend
    exact ⟨⟨h0, h1⟩,
      le_of_tendsto_of_tendsto hdist_tend hδ_tend (Filter.Eventually.of_forall hdist)⟩
  intro s
  induction s with
  | zero =>
    intro i j hs hi hj
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    have hdist0 : (∀ k, dist (P.vertex ⟨0, P.numVertices_pos⟩) (Q.vertex ⟨0, Q.numVertices_pos⟩) ≤
        δseq k) → dist (P.vertex ⟨0, P.numVertices_pos⟩) (Q.vertex ⟨0, Q.numVertices_pos⟩) ≤ Δ := by
      intro hall
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      exact le_trans (hall k) (by dsimp [δseq]; linarith)
    constructor
    · intro hall
      have hd : dist (P.vertex ⟨0, P.numVertices_pos⟩) (Q.vertex ⟨0, Q.numVertices_pos⟩) ≤ Δ := by
        apply hdist0
        intro k
        have hk := hall k
        classical
        rw [cellReach_zero_zero] at hk
        split_ifs at hk with h
        · exact h
        · simp at hk
      classical
      rw [cellReach_zero_zero, ite_eq_left hd]
      simp only [optVal, Option.getD_some]
      have h0 : (0 : ℝ) ≤ optVal (cellReach P Q (δseq 0) 0 0).1 := by
        have hk := hall 0
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hk
        rw [hr]
        exact ((cellReach_sound P Q (hδpos 0) 0 0 0 rfl hi hj).1 r hr).1.1
      have hbdd : BddAbove (Set.range fun k => optVal (cellReach P Q (δseq k) 0 0).1) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨k, rfl⟩
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hall k)
        dsimp only [δseq]
        rw [hr]
        exact ((cellReach_sound P Q (hδpos k) 0 0 0 rfl hi hj).1 r hr).1.2
      exact le_trans h0 (le_ciSup hbdd 0)
    · intro hall
      have hd : dist (P.vertex ⟨0, P.numVertices_pos⟩) (Q.vertex ⟨0, Q.numVertices_pos⟩) ≤ Δ := by
        apply hdist0
        intro k
        have hk := hall k
        classical
        rw [cellReach_zero_zero] at hk
        split_ifs at hk with h
        · exact h
        · simp at hk
      classical
      rw [cellReach_zero_zero, ite_eq_left hd]
      simp only [optVal, Option.getD_some]
      have h0 : (0 : ℝ) ≤ optVal (cellReach P Q (δseq 0) 0 0).2 := by
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hall 0)
        rw [hr]
        exact ((cellReach_sound P Q (hδpos 0) 0 0 0 rfl hi hj).2 r hr).1.1
      have hbdd : BddAbove (Set.range fun k => optVal (cellReach P Q (δseq k) 0 0).2) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨k, rfl⟩
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hall k)
        dsimp only [δseq]
        rw [hr]
        exact ((cellReach_sound P Q (hδpos k) 0 0 0 rfl hi hj).2 r hr).1.2
      exact le_trans h0 (le_ciSup hbdd 0)
  | succ s ih =>
    intro i j hs hi hj
    have hprop_v : ∀ i' : ℕ, i' + 1 = i →
        (∀ k : ℕ, (propEdge (cellReach P Q (δseq k) i' j).1 (cellReach P Q (δseq k) i' j).2
          (vFreeInt P Q (δseq k) (i' + 1) j)).isSome) →
        optVal (propEdge (cellReach P Q Δ i' j).1 (cellReach P Q Δ i' j).2
          (vFreeInt P Q Δ (i' + 1) j)) ≤
          ⨆ k : ℕ, optVal (propEdge (cellReach P Q (δseq k) i' j).1
            (cellReach P Q (δseq k) i' j).2 (vFreeInt P Q (δseq k) (i' + 1) j)) := by
      intro i' hi' hall
      have hi'_lt : i' < P.numEdges := by omega
      have hprev_ih := ih i' j (by omega) hi'_lt hj
      have hi1_v : i' + 1 < P.numVertices := by
        have := hi; rw [PolygonalCurve.numEdges_eq] at this; omega
      let rseq : ℕ → ℝ := fun k => optVal (propEdge (cellReach P Q (δseq k) i' j).1
        (cellReach P Q (δseq k) i' j).2 (vFreeInt P Q (δseq k) (i' + 1) j))
      have hprop_eq_cell : ∀ δ, (cellReach P Q δ (i' + 1) j).1 =
          propEdge (cellReach P Q δ i' j).1 (cellReach P Q δ i' j).2
            (vFreeInt P Q δ (i' + 1) j) := by
        intro δ; cases j with
        | zero => rw [cellReach_succ_zero]
        | succ j' => rw [cellReach_succ_succ]
      have hmono_r : Monotone rseq := by
        intro k₁ k₂ hle
        dsimp only [rseq]
        rw [← hprop_eq_cell (δseq k₁), ← hprop_eq_cell (δseq k₂)]
        exact (cellReach_antitone P Q (hδpos k₂) (hδanti hle) (i' + 1) j (by omega) hj).1
      have hr01 : ∀ k, rseq k ∈ Set.Icc (0 : ℝ) 1 := by
        intro k
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hall k)
        have hsound := (cellReach_sound P Q (hδpos k) (i' + 1 + j) (i' + 1) j rfl
          (by omega) hj).1 r (by rw [hprop_eq_cell]; exact hr)
        dsimp only [rseq]; rw [hr]; exact hsound.1
      have hdist_r : ∀ k, dist ((Q.edge ⟨j, hj⟩).eval (rseq k)) (P.vertex ⟨i' + 1, hi1_v⟩) ≤
          δseq k := by
        intro k
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hall k)
        have hvalid : ∀ lo hi_, vFreeInt P Q (δseq k) (i' + 1) j = some (lo, hi_) → lo ≤ hi_ := by
          intro lo hi_ heq; rw [vFreeInt_eq P Q (δseq k) hi1_v hj] at heq
          exact (segmentBallInterval_some_spec (hδpos k) heq).2.1
        obtain ⟨lo, hi_, hfeq, hlo, hhi, _⟩ := propEdge_sound hvalid hr
        rw [vFreeInt_eq P Q (δseq k) hi1_v hj] at hfeq
        have hspec := segmentBallInterval_some_spec (hδpos k) hfeq
        dsimp only [rseq]; rw [hr]
        exact ((hspec.2.2.2 r).mp ⟨hlo, hhi⟩).2
      obtain ⟨hrstar01, hdist_star⟩ := hlim_dist (Q.edge ⟨j, hj⟩) (P.vertex ⟨i' + 1, hi1_v⟩)
        rseq hmono_r hr01 hdist_r
      set rstar := ⨆ k, rseq k
      obtain ⟨lo, hi_, hseg, _, hlo_star, hstar_hi, _⟩ :=
        segmentBallInterval_of_dist_le hΔ hrstar01 hdist_star
      have hfree_Δ : vFreeInt P Q Δ (i' + 1) j = some (lo, hi_) := by
        rw [vFreeInt_eq P Q Δ hi1_v hj]; exact hseg
      by_cases hperp_all : ∀ k : ℕ, (cellReach P Q (δseq k) i' j).2.isSome
      · have hle_ih := hprev_ih.2 hperp_all
        have hsup_le1 : (⨆ k, optVal (cellReach P Q (δseq k) i' j).2) ≤ 1 := by
          refine ciSup_le fun k => ?_
          obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hperp_all k)
          rw [hp]
          exact ((cellReach_sound P Q (hδpos k) (i' + j) i' j rfl hi'_lt hj).2 p hp).1.2
        have hperp_Δ : (cellReach P Q Δ i' j).2.isSome := by
          rw [← optVal_le_one_iff fun p hp =>
            ((cellReach_sound P Q hΔ (i' + j) i' j rfl hi'_lt hj).2 p hp).1]
          exact le_trans hle_ih hsup_le1
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hperp_Δ
        obtain ⟨r, hr, hr_le⟩ := propEdge_complete hfree_Δ hlo_star hstar_hi (Or.inl ⟨p, hp⟩)
        rw [hr]; exact hr_le
      · push Not at hperp_all
        obtain ⟨K, hK⟩ := hperp_all
        have hK_none : ∀ k ≥ K, (cellReach P Q (δseq k) i' j).2 = none := by
          intro k hk
          have hanti := (cellReach_antitone P Q (hδpos k) (hδanti hk) i' j hi'_lt hj).2
          cases h2 : (cellReach P Q (δseq k) i' j).2 with
          | none => rfl
          | some p =>
            have hp01 := ((cellReach_sound P Q (hδpos k) (i' + j) i' j rfl hi'_lt hj).2 p h2).1
            have hK' : (cellReach P Q (δseq K) i' j).2 = none := Option.not_isSome_iff_eq_none.mp hK
            rw [h2, hK'] at hanti
            simp only [optVal, Option.getD_some, Option.getD_none] at hanti
            -- Actually `hanti` says `optVal (δseq K) ≤ optVal (δseq k)`, i.e. `2 ≤ p ≤ 1`!
            linarith [hp01.2]
        have hsame_ge : ∀ k ≥ K, ∃ r₀, (cellReach P Q (δseq k) i' j).1 = some r₀ ∧ r₀ ≤ rseq k := by
          intro k hk
          obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hall k)
          have hvalid : ∀ lo hi_, vFreeInt P Q (δseq k) (i' + 1) j = some (lo, hi_) → lo ≤ hi_ := by
            intro lo hi_ heq; rw [vFreeInt_eq P Q (δseq k) hi1_v hj] at heq
            exact (segmentBallInterval_some_spec (hδpos k) heq).2.1
          obtain ⟨_, _, _, _, _, hsrc⟩ := propEdge_sound hvalid hr
          rcases hsrc with ⟨p, hp⟩ | ⟨r₀, hr₀, hr₀_le⟩
          · rw [hK_none k hk] at hp; simp at hp
          · exact ⟨r₀, hr₀, by dsimp only [rseq]; rw [hr]; exact hr₀_le⟩
        have hsame_all : ∀ k : ℕ, (cellReach P Q (δseq k) i' j).1.isSome := by
          intro k
          rcases le_total K k with hKk | hkK
          · obtain ⟨r₀, hr₀, _⟩ := hsame_ge k hKk
            rw [hr₀]; rfl
          · obtain ⟨r₀, hr₀, _⟩ := hsame_ge K le_rfl
            have hanti := (cellReach_antitone P Q (hδpos K) (hδanti hkK) i' j hi'_lt hj).1
            have hr₀01 := ((cellReach_sound P Q (hδpos K) (i' + j) i' j rfl hi'_lt hj).1 r₀ hr₀).1
            rw [hr₀] at hanti
            rw [← optVal_le_one_iff fun r hr =>
              ((cellReach_sound P Q (hδpos k) (i' + j) i' j rfl hi'_lt hj).1 r hr).1]
            exact le_trans hanti hr₀01.2
        have hle_ih := hprev_ih.1 hsame_all
        have hbdd_r : BddAbove (Set.range rseq) := ⟨1, by rintro _ ⟨k, rfl⟩; exact (hr01 k).2⟩
        have hsup_le : (⨆ k, optVal (cellReach P Q (δseq k) i' j).1) ≤ rstar := by
          refine ciSup_le fun k => ?_
          set m := max k K
          have h1 : optVal (cellReach P Q (δseq k) i' j).1 ≤
              optVal (cellReach P Q (δseq m) i' j).1 :=
            (cellReach_antitone P Q (hδpos m) (hδanti (le_max_left k K)) i' j hi'_lt hj).1
          obtain ⟨r₀, hr₀, hr₀_le⟩ := hsame_ge m (le_max_right k K)
          rw [hr₀] at h1
          exact le_trans (le_trans h1 hr₀_le) (le_ciSup hbdd_r m)
        have hval_le_star : optVal (cellReach P Q Δ i' j).1 ≤ rstar := le_trans hle_ih hsup_le
        have hsame_Δ : (cellReach P Q Δ i' j).1.isSome := by
          rw [← optVal_le_one_iff fun r hr =>
            ((cellReach_sound P Q hΔ (i' + j) i' j rfl hi'_lt hj).1 r hr).1]
          exact le_trans hval_le_star hrstar01.2
        obtain ⟨r₀, hr₀⟩ := Option.isSome_iff_exists.mp hsame_Δ
        rw [hr₀] at hval_le_star
        obtain ⟨r, hr, hr_le⟩ := propEdge_complete hfree_Δ hlo_star hstar_hi
          (Or.inr ⟨r₀, hr₀, hval_le_star⟩)
        rw [hr]; exact hr_le
    have hprop_h : ∀ j' : ℕ, j' + 1 = j →
        (∀ k : ℕ, (propEdge (cellReach P Q (δseq k) i j').2 (cellReach P Q (δseq k) i j').1
          (hFreeInt P Q (δseq k) i (j' + 1))).isSome) →
        optVal (propEdge (cellReach P Q Δ i j').2 (cellReach P Q Δ i j').1
          (hFreeInt P Q Δ i (j' + 1))) ≤
          ⨆ k : ℕ, optVal (propEdge (cellReach P Q (δseq k) i j').2
            (cellReach P Q (δseq k) i j').1 (hFreeInt P Q (δseq k) i (j' + 1))) := by
      intro j' hj' hall
      have hj'_lt : j' < Q.numEdges := by omega
      have hprev_ih := ih i j' (by omega) hi hj'_lt
      have hj1_v : j' + 1 < Q.numVertices := by
        have := hj; rw [PolygonalCurve.numEdges_eq] at this; omega
      let rseq : ℕ → ℝ := fun k => optVal (propEdge (cellReach P Q (δseq k) i j').2
        (cellReach P Q (δseq k) i j').1 (hFreeInt P Q (δseq k) i (j' + 1)))
      have hprop_eq_cell : ∀ δ, (cellReach P Q δ i (j' + 1)).2 =
          propEdge (cellReach P Q δ i j').2 (cellReach P Q δ i j').1
            (hFreeInt P Q δ i (j' + 1)) := by
        intro δ; cases i with
        | zero => rw [cellReach_zero_succ]
        | succ i' => rw [cellReach_succ_succ]
      have hmono_r : Monotone rseq := by
        intro k₁ k₂ hle
        dsimp only [rseq]
        rw [← hprop_eq_cell (δseq k₁), ← hprop_eq_cell (δseq k₂)]
        exact (cellReach_antitone P Q (hδpos k₂) (hδanti hle) i (j' + 1) hi (by omega)).2
      have hr01 : ∀ k, rseq k ∈ Set.Icc (0 : ℝ) 1 := by
        intro k
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hall k)
        have hsound := (cellReach_sound P Q (hδpos k) (i + (j' + 1)) i (j' + 1) rfl
          hi (by omega)).2 r (by rw [hprop_eq_cell]; exact hr)
        dsimp only [rseq]; rw [hr]; exact hsound.1
      have hdist_r : ∀ k, dist ((P.edge ⟨i, hi⟩).eval (rseq k)) (Q.vertex ⟨j' + 1, hj1_v⟩) ≤
          δseq k := by
        intro k
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hall k)
        have hvalid : ∀ lo hi_, hFreeInt P Q (δseq k) i (j' + 1) = some (lo, hi_) → lo ≤ hi_ := by
          intro lo hi_ heq; rw [hFreeInt_eq P Q (δseq k) hi hj1_v] at heq
          exact (segmentBallInterval_some_spec (hδpos k) heq).2.1
        obtain ⟨lo, hi_, hfeq, hlo, hhi, _⟩ := propEdge_sound hvalid hr
        rw [hFreeInt_eq P Q (δseq k) hi hj1_v] at hfeq
        have hspec := segmentBallInterval_some_spec (hδpos k) hfeq
        dsimp only [rseq]; rw [hr]
        exact ((hspec.2.2.2 r).mp ⟨hlo, hhi⟩).2
      obtain ⟨hrstar01, hdist_star⟩ := hlim_dist (P.edge ⟨i, hi⟩) (Q.vertex ⟨j' + 1, hj1_v⟩)
        rseq hmono_r hr01 hdist_r
      set rstar := ⨆ k, rseq k
      obtain ⟨lo, hi_, hseg, _, hlo_star, hstar_hi, _⟩ :=
        segmentBallInterval_of_dist_le hΔ hrstar01 hdist_star
      have hfree_Δ : hFreeInt P Q Δ i (j' + 1) = some (lo, hi_) := by
        rw [hFreeInt_eq P Q Δ hi hj1_v]; exact hseg
      by_cases hperp_all : ∀ k : ℕ, (cellReach P Q (δseq k) i j').1.isSome
      · have hle_ih := hprev_ih.1 hperp_all
        have hsup_le1 : (⨆ k, optVal (cellReach P Q (δseq k) i j').1) ≤ 1 := by
          refine ciSup_le fun k => ?_
          obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hperp_all k)
          rw [hp]
          exact ((cellReach_sound P Q (hδpos k) (i + j') i j' rfl hi hj'_lt).1 p hp).1.2
        have hperp_Δ : (cellReach P Q Δ i j').1.isSome := by
          rw [← optVal_le_one_iff fun p hp =>
            ((cellReach_sound P Q hΔ (i + j') i j' rfl hi hj'_lt).1 p hp).1]
          exact le_trans hle_ih hsup_le1
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hperp_Δ
        obtain ⟨r, hr, hr_le⟩ := propEdge_complete hfree_Δ hlo_star hstar_hi (Or.inl ⟨p, hp⟩)
        rw [hr]; exact hr_le
      · push Not at hperp_all
        obtain ⟨K, hK⟩ := hperp_all
        have hK_none : ∀ k ≥ K, (cellReach P Q (δseq k) i j').1 = none := by
          intro k hk
          have hanti := (cellReach_antitone P Q (hδpos k) (hδanti hk) i j' hi hj'_lt).1
          cases h2 : (cellReach P Q (δseq k) i j').1 with
          | none => rfl
          | some p =>
            have hp01 := ((cellReach_sound P Q (hδpos k) (i + j') i j' rfl hi hj'_lt).1 p h2).1
            have hK' : (cellReach P Q (δseq K) i j').1 = none := Option.not_isSome_iff_eq_none.mp hK
            rw [h2, hK'] at hanti
            simp only [optVal, Option.getD_some, Option.getD_none] at hanti
            linarith [hp01.2]
        have hsame_ge : ∀ k ≥ K, ∃ r₀, (cellReach P Q (δseq k) i j').2 = some r₀ ∧ r₀ ≤ rseq k := by
          intro k hk
          obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hall k)
          have hvalid : ∀ lo hi_, hFreeInt P Q (δseq k) i (j' + 1) = some (lo, hi_) → lo ≤ hi_ := by
            intro lo hi_ heq; rw [hFreeInt_eq P Q (δseq k) hi hj1_v] at heq
            exact (segmentBallInterval_some_spec (hδpos k) heq).2.1
          obtain ⟨_, _, _, _, _, hsrc⟩ := propEdge_sound hvalid hr
          rcases hsrc with ⟨p, hp⟩ | ⟨r₀, hr₀, hr₀_le⟩
          · rw [hK_none k hk] at hp; simp at hp
          · exact ⟨r₀, hr₀, by dsimp only [rseq]; rw [hr]; exact hr₀_le⟩
        have hsame_all : ∀ k : ℕ, (cellReach P Q (δseq k) i j').2.isSome := by
          intro k
          rcases le_total K k with hKk | hkK
          · obtain ⟨r₀, hr₀, _⟩ := hsame_ge k hKk
            rw [hr₀]; rfl
          · obtain ⟨r₀, hr₀, _⟩ := hsame_ge K le_rfl
            have hanti := (cellReach_antitone P Q (hδpos K) (hδanti hkK) i j' hi hj'_lt).2
            have hr₀01 := ((cellReach_sound P Q (hδpos K) (i + j') i j' rfl hi hj'_lt).2 r₀ hr₀).1
            rw [hr₀] at hanti
            rw [← optVal_le_one_iff fun r hr =>
              ((cellReach_sound P Q (hδpos k) (i + j') i j' rfl hi hj'_lt).2 r hr).1]
            exact le_trans hanti hr₀01.2
        have hle_ih := hprev_ih.2 hsame_all
        have hbdd_r : BddAbove (Set.range rseq) := ⟨1, by rintro _ ⟨k, rfl⟩; exact (hr01 k).2⟩
        have hsup_le : (⨆ k, optVal (cellReach P Q (δseq k) i j').2) ≤ rstar := by
          refine ciSup_le fun k => ?_
          set m := max k K
          have h1 : optVal (cellReach P Q (δseq k) i j').2 ≤
              optVal (cellReach P Q (δseq m) i j').2 :=
            (cellReach_antitone P Q (hδpos m) (hδanti (le_max_left k K)) i j' hi hj'_lt).2
          obtain ⟨r₀, hr₀, hr₀_le⟩ := hsame_ge m (le_max_right k K)
          rw [hr₀] at h1
          exact le_trans (le_trans h1 hr₀_le) (le_ciSup hbdd_r m)
        have hval_le_star : optVal (cellReach P Q Δ i j').2 ≤ rstar := le_trans hle_ih hsup_le
        have hsame_Δ : (cellReach P Q Δ i j').2.isSome := by
          rw [← optVal_le_one_iff fun r hr =>
            ((cellReach_sound P Q hΔ (i + j') i j' rfl hi hj'_lt).2 r hr).1]
          exact le_trans hval_le_star hrstar01.2
        obtain ⟨r₀, hr₀⟩ := Option.isSome_iff_exists.mp hsame_Δ
        rw [hr₀] at hval_le_star
        obtain ⟨r, hr, hr_le⟩ := propEdge_complete hfree_Δ hlo_star hstar_hi
          (Or.inr ⟨r₀, hr₀, hval_le_star⟩)
        rw [hr]; exact hr_le
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        have hh := hprop_h j' rfl
        constructor
        · intro hall
          have hall_h : ∀ k, propEdge (cellReach P Q (δseq k) 0 j').2
              (cellReach P Q (δseq k) 0 j').1 (hFreeInt P Q (δseq k) 0 (j' + 1)) = some 0 := by
            intro k
            have hk := hall k
            classical
            rw [cellReach_zero_succ] at hk
            dsimp only at hk
            split_ifs at hk with h0
            · exact h0
            · simp at hk
          have hle_h := hh (fun k => by rw [hall_h k]; rfl)
          have hsup0 : (⨆ k, optVal (propEdge (cellReach P Q (δseq k) 0 j').2
              (cellReach P Q (δseq k) 0 j').1 (hFreeInt P Q (δseq k) 0 (j' + 1)))) = 0 := by
            simp only [hall_h, optVal, Option.getD_some, ciSup_const]
          rw [hsup0] at hle_h
          have hΔ_some : (cellReach P Q Δ 0 (j' + 1)).2.isSome := by
            rw [← optVal_le_one_iff fun r hr =>
              ((cellReach_sound P Q hΔ (0 + (j' + 1)) 0 (j' + 1) rfl hi hj).2 r hr).1,
              cellReach_zero_succ]
            dsimp only; linarith
          obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hΔ_some
          rw [cellReach_zero_succ] at hr
          dsimp only at hr
          have hr_nn := ((cellReach_sound P Q hΔ (0 + (j' + 1)) 0 (j' + 1) rfl hi hj).2 r
            (by rw [cellReach_zero_succ]; exact hr)).1.1
          rw [hr] at hle_h
          have hr0 : r = 0 := le_antisymm hle_h hr_nn
          subst hr0
          classical
          dsimp only [δseq] at hall_h
          simp only [cellReach_zero_succ, hr, hall_h, ite_true, optVal, Option.getD_some,
            ciSup_const, le_rfl]
        · intro hall
          simpa only [cellReach_zero_succ] using hh (by simpa only [cellReach_zero_succ] using hall)
    | succ i' =>
      cases j with
      | zero =>
        have hv := hprop_v i' rfl
        constructor
        · intro hall
          simpa only [cellReach_succ_zero] using hv (by simpa only [cellReach_succ_zero] using hall)
        · intro hall
          have hall_v : ∀ k, propEdge (cellReach P Q (δseq k) i' 0).1
              (cellReach P Q (δseq k) i' 0).2 (vFreeInt P Q (δseq k) (i' + 1) 0) = some 0 := by
            intro k
            have hk := hall k
            classical
            rw [cellReach_succ_zero] at hk
            dsimp only at hk
            split_ifs at hk with h0
            · exact h0
            · simp at hk
          have hle_v := hv (fun k => by rw [hall_v k]; rfl)
          have hsup0 : (⨆ k, optVal (propEdge (cellReach P Q (δseq k) i' 0).1
              (cellReach P Q (δseq k) i' 0).2 (vFreeInt P Q (δseq k) (i' + 1) 0))) = 0 := by
            simp only [hall_v, optVal, Option.getD_some, ciSup_const]
          rw [hsup0] at hle_v
          have hΔ_some : (cellReach P Q Δ (i' + 1) 0).1.isSome := by
            rw [← optVal_le_one_iff fun r hr =>
              ((cellReach_sound P Q hΔ ((i' + 1) + 0) (i' + 1) 0 rfl hi hj).1 r hr).1,
              cellReach_succ_zero]
            dsimp only; linarith
          obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hΔ_some
          rw [cellReach_succ_zero] at hr
          dsimp only at hr
          have hr_nn := ((cellReach_sound P Q hΔ ((i' + 1) + 0) (i' + 1) 0 rfl hi hj).1 r
            (by rw [cellReach_succ_zero]; exact hr)).1.1
          rw [hr] at hle_v
          have hr0 : r = 0 := le_antisymm hle_v hr_nn
          subst hr0
          classical
          dsimp only [δseq] at hall_v
          simp only [cellReach_succ_zero, hr, hall_v, ite_true, optVal, Option.getD_some,
            ciSup_const, le_rfl]
      | succ j' =>
        constructor
        · intro hall
          simpa only [cellReach_succ_succ] using
            hprop_v i' rfl (by simpa only [cellReach_succ_succ] using hall)
        · intro hall
          simpa only [cellReach_succ_succ] using
            hprop_h j' rfl (by simpa only [cellReach_succ_succ] using hall)

/-- Main Alt–Godau equivalence: `frechetDist P Q ≤ Δ` iff `altGodauReachable P Q Δ`
(for `0 ≤ Δ`). -/
theorem frechetDist_le_iff_altGodau {d : ℕ} (P Q : PolygonalCurve d) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    frechetDist P Q ≤ Δ ↔ altGodauReachable P Q Δ := by
  constructor
  · intro hle
    by_cases hP1 : P.numVertices = 1
    · rw [altGodauReachable_iff_of_one_left P Q Δ hP1]
      exact (frechetDist_le_iff_of_numVertices_one_left P Q hP1).mp hle
    · by_cases hQ1 : Q.numVertices = 1
      · rw [altGodauReachable_iff_of_one_right P Q Δ hP1 hQ1]
        have hle' : frechetDist Q P ≤ Δ := by rwa [frechetDist_symm]
        intro i
        rw [dist_comm]
        exact (frechetDist_le_iff_of_numVertices_one_left Q P hQ1).mp hle' i
      · have hP2 : 2 ≤ P.numVertices := by have := P.numVertices_pos; omega
        have hQ2 : 2 ≤ Q.numVertices := by have := Q.numVertices_pos; omega
        rw [altGodauReachable_iff_of_two_le P Q Δ hP2 hQ2]
        refine ⟨?_, le_trans (dist_end_le_frechetDist P Q) hle⟩
        have hPpos : 0 < P.numEdges := by rw [PolygonalCurve.numEdges_eq]; omega
        have hQpos : 0 < Q.numEdges := by rw [PolygonalCurve.numEdges_eq]; omega
        have hi_lt : P.numEdges - 1 < P.numEdges := Nat.sub_lt hPpos Nat.zero_lt_one
        have hj_lt : Q.numEdges - 1 < Q.numEdges := Nat.sub_lt hQpos Nat.zero_lt_one
        have hall : ∀ k : ℕ,
            (cellReach P Q (Δ + 1 / ((k : ℝ) + 1)) (P.numEdges - 1) (Q.numEdges - 1)).1.isSome ∨
            (cellReach P Q (Δ + 1 / ((k : ℝ) + 1)) (P.numEdges - 1) (Q.numEdges - 1)).2.isSome := by
          intro k
          have hlt : frechetDist P Q < Δ + 1 / ((k : ℝ) + 1) := by
            have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
            linarith
          obtain ⟨f, g, hfg⟩ := exists_matching_of_frechetDist_lt hlt
          have hreach : IsReachable P Q (Δ + 1 / ((k : ℝ) + 1)) P.paramLen Q.paramLen := by
            rw [isReachable_iff]
            exact ⟨f, g, fun t ht =>
              (mem_freeSpace_iff P Q _ _).mpr ((isFreePoint_iff P Q _ _ _).mpr
                ⟨f.maps_to ht, g.maps_to ht, hfg t ht⟩)⟩
          have halt := altGodauReachable_complete P Q (by positivity) hreach
          rw [altGodauReachable_iff_of_two_le P Q _ hP2 hQ2] at halt
          exact halt.1
        have hclosed := cellReach_closed_below P Q hΔ ((P.numEdges - 1) + (Q.numEdges - 1))
          (P.numEdges - 1) (Q.numEdges - 1) rfl hi_lt hj_lt
        by_cases hv : ∀ k : ℕ,
            (cellReach P Q (Δ + 1 / ((k : ℝ) + 1)) (P.numEdges - 1) (Q.numEdges - 1)).1.isSome
        · left
          rw [← optVal_le_one_iff fun r hr =>
            ((cellReach_sound P Q hΔ ((P.numEdges - 1) + (Q.numEdges - 1))
              (P.numEdges - 1) (Q.numEdges - 1) rfl hi_lt hj_lt).1 r hr).1]
          refine le_trans (hclosed.1 hv) (ciSup_le fun k => ?_)
          obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hv k)
          rw [hr]
          exact ((cellReach_sound P Q (by positivity) ((P.numEdges - 1) + (Q.numEdges - 1))
            (P.numEdges - 1) (Q.numEdges - 1) rfl hi_lt hj_lt).1 r hr).1.2
        · push Not at hv
          obtain ⟨K, hK⟩ := hv
          have hh : ∀ k : ℕ,
              (cellReach P Q (Δ + 1 / ((k : ℝ) + 1))
                (P.numEdges - 1) (Q.numEdges - 1)).2.isSome := by
            intro k
            rcases le_total K k with hKk | hkK
            · have hK' : ¬ (cellReach P Q (Δ + 1 / ((k : ℝ) + 1))
                  (P.numEdges - 1) (Q.numEdges - 1)).1.isSome := by
                intro hsome
                obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hsome
                have hr01 := ((cellReach_sound P Q (by positivity)
                  ((P.numEdges - 1) + (Q.numEdges - 1))
                  (P.numEdges - 1) (Q.numEdges - 1) rfl hi_lt hj_lt).1 r hr).1
                have hanti := (cellReach_antitone P Q
                  (δ₁ := Δ + 1 / ((k : ℝ) + 1)) (δ₂ := Δ + 1 / ((K : ℝ) + 1))
                  (by positivity)
                  (by
                    have h1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
                    have h2 : (K : ℝ) + 1 ≤ (k : ℝ) + 1 := by
                      exact_mod_cast Nat.add_le_add_right hKk 1
                    linarith [one_div_le_one_div_of_le h1 h2])
                  (P.numEdges - 1) (Q.numEdges - 1) hi_lt hj_lt).1
                have hKn : (cellReach P Q (Δ + 1 / ((K : ℝ) + 1))
                    (P.numEdges - 1) (Q.numEdges - 1)).1 = none :=
                  Option.not_isSome_iff_eq_none.mp hK
                rw [hr, hKn] at hanti
                simp only [optVal, Option.getD_some, Option.getD_none] at hanti
                linarith [hr01.2]
              exact (hall k).resolve_left hK'
            · have h2K : (cellReach P Q (Δ + 1 / ((K : ℝ) + 1))
                  (P.numEdges - 1) (Q.numEdges - 1)).2.isSome := (hall K).resolve_left hK
              obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h2K
              have hr01 := ((cellReach_sound P Q (by positivity)
                ((P.numEdges - 1) + (Q.numEdges - 1))
                (P.numEdges - 1) (Q.numEdges - 1) rfl hi_lt hj_lt).2 r hr).1
              have hanti := (cellReach_antitone P Q
                (δ₁ := Δ + 1 / ((K : ℝ) + 1)) (δ₂ := Δ + 1 / ((k : ℝ) + 1))
                (by positivity)
                (by
                  have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
                  have h2 : (k : ℝ) + 1 ≤ (K : ℝ) + 1 := by
                    exact_mod_cast Nat.add_le_add_right hkK 1
                  linarith [one_div_le_one_div_of_le h1 h2])
                (P.numEdges - 1) (Q.numEdges - 1) hi_lt hj_lt).2
              rw [hr] at hanti
              rw [← optVal_le_one_iff fun r' hr' =>
                ((cellReach_sound P Q (by positivity) ((P.numEdges - 1) + (Q.numEdges - 1))
                  (P.numEdges - 1) (Q.numEdges - 1) rfl hi_lt hj_lt).2 r' hr').1]
              exact le_trans hanti hr01.2
          right
          rw [← optVal_le_one_iff fun r hr =>
            ((cellReach_sound P Q hΔ ((P.numEdges - 1) + (Q.numEdges - 1))
              (P.numEdges - 1) (Q.numEdges - 1) rfl hi_lt hj_lt).2 r hr).1]
          refine le_trans (hclosed.2 hh) (ciSup_le fun k => ?_)
          obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hh k)
          rw [hr]
          exact ((cellReach_sound P Q (by positivity) ((P.numEdges - 1) + (Q.numEdges - 1))
            (P.numEdges - 1) (Q.numEdges - 1) rfl hi_lt hj_lt).2 r hr).1.2
  · intro halt
    have hreach := altGodauReachable_sound P Q hΔ halt
    rw [isReachable_iff] at hreach
    obtain ⟨f, g, hfg⟩ := hreach
    exact frechetDist_le_of_matching P Q f g fun t ht =>
      ((isFreePoint_iff P Q _ _ _).mp ((mem_freeSpace_iff P Q _ _).mp (hfg t ht))).2.2

/-- Alt–Godau reachability characterization (Section 2, `main.tex` L201): `d_F(P, Q) ≤ Δ` if and
only if `(P.paramLen, Q.paramLen)` is `Δ`-reachable in `freeSpace P Q Δ`. -/
theorem frechetDist_le_iff_reachable {d : ℕ} (P Q : PolygonalCurve d) {Δ : ℝ} :
    frechetDist P Q ≤ Δ ↔ IsReachable P Q Δ P.paramLen Q.paramLen := by
  constructor
  · intro hle
    have hΔ : 0 ≤ Δ := le_trans (frechetDist_nonneg P Q) hle
    exact altGodauReachable_sound P Q hΔ ((frechetDist_le_iff_altGodau P Q hΔ).mp hle)
  · intro hreach
    rw [isReachable_iff] at hreach
    obtain ⟨f, g, hfg⟩ := hreach
    exact frechetDist_le_of_matching P Q f g fun t ht =>
      ((isFreePoint_iff P Q _ _ _).mp ((mem_freeSpace_iff P Q _ _).mp (hfg t ht))).2.2

/-- Exact attainment of the continuous Fréchet distance: there exists an optimal matching
`(f, g)` attaining `dist (P.eval (f t)) (Q.eval (g t)) ≤ frechetDist P Q` for all `t ∈ [0, 1]`. -/
theorem exists_optimal_matching {d : ℕ} (P Q : PolygonalCurve d) :
    ∃ (f : Reparam P.paramLen) (g : Reparam Q.paramLen),
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        dist (P.eval (f.toFun t)) (Q.eval (g.toFun t)) ≤ frechetDist P Q := by
  have hreach := (frechetDist_le_iff_reachable P Q).mp le_rfl
  rw [isReachable_iff] at hreach
  obtain ⟨f, g, hfg⟩ := hreach
  exact ⟨f, g, fun t ht =>
    ((isFreePoint_iff P Q _ _ _).mp ((mem_freeSpace_iff P Q _ _).mp (hfg t ht))).2.2⟩

end Papers.arxiv_2508_10537
