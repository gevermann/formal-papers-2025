module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Mubayi, Nicholas Spanier,
   "$K_4^-$-free triple systems without large stars in the complement", arXiv:2504.06076 (v1),
   https://arxiv.org/abs/2504.06076v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06076.StepNP

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Terminal Link Concentration and Bound on $\neg \mathcal{T}$

This module formalizes, in Lean with standard axioms, Section 8 ("Bound on $\neg \mathcal{T}$") and
the terminal-event half of Lemma 5 for Dhruv Mubayi and Nicholas Spanier, *"$K_4^-$-free triple
systems without large stars in the complement"* (`arXiv:2504.06076v1`).

## Main declarations

- **Section 8 observables, deterministic sandwich, and mean asymptotics**:
  `totalAdded`, `totalAdded_def`, `stepRemoved`, `stepRemoved_def`, `totalRemoved`,
  `totalRemoved_def`, `muPlus`, `muPlus_def`, `muMinus`, `muMinus_def`,
  `totalAdded_sub_totalRemoved_le_and_le`, `muPlus_eq_div_sqrt_mul_sub`,
  `muMinus_le_muPlus`, `one_sub_half_mul_muPlus_le_muMinus`, `half_mul_muPlus_le_muMinus`,
  `linkBipartiteEdges_mem_Icc_of_totalAdded_of_totalRemoved`,
  `eventT_of_forall_totalAdded_and_totalRemoved`, `eventT_of_lt_two_mul_add_one`.
- **Supermartingale concentration of `totalAdded`**:
  `measureReal_totalAdded_ge_and_goodUpTo_le`, `measureReal_totalAdded_le_and_goodUpTo_le`,
  `measureReal_totalAdded_notMem_Icc_and_goodUpTo_le`,
  `measureReal_exists_totalAdded_notMem_Icc_and_goodUpTo_le_rpow`.
- **Disjoint-witness MGF concentration of `totalRemoved`**:
  `activeBadSets`, `activeBadSets_def`, `openSubfamily`, `openSubfamily_def`,
  `stepRemoved_le_three_mul_disjointWitnessMax`, `integral_sum_activeBadSets_le`,
  `measureReal_totalRemoved_ge_and_goodUpTo_le`,
  `measureReal_exists_totalRemoved_ge_and_goodUpTo_le_rpow`.
- **Terminal bound on `¬ eventT ∧ goodUpTo` (second half of Lemma 5)**:
  `measureReal_not_eventT_and_goodUpTo_le_rpow`.

## Source correspondence

- Section 5, Lemma 5 (`\label{secondary_lemma}`, `main.tex` lines 562–566):
  `measureReal_not_eventT_and_goodUpTo_le_rpow`.
- Section 8 (`main.tex` lines 1473–1538): `totalAdded`, `stepRemoved`, `totalRemoved`, `muPlus`,
  `muMinus`, `totalAdded_sub_totalRemoved_le_and_le`,
  `muPlus_eq_div_sqrt_mul_sub`, `linkBipartiteEdges_mem_Icc_of_totalAdded_of_totalRemoved`.
- Section 8 (`main.tex` lines 1540–1590): `measureReal_totalAdded_ge_and_goodUpTo_le`,
  `measureReal_totalAdded_le_and_goodUpTo_le`,
  `measureReal_exists_totalAdded_notMem_Icc_and_goodUpTo_le_rpow`.
- Section 8 (`main.tex` lines 1591–1666): `activeBadSets`, `openSubfamily`,
  `stepRemoved_le_three_mul_disjointWitnessMax`, `integral_sum_activeBadSets_le`,
  `measureReal_totalRemoved_ge_and_goodUpTo_le`,
  `measureReal_exists_totalRemoved_ge_and_goodUpTo_le_rpow`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2504_06076

/-! ### 1. Section 8 Observables, Deterministic Sandwich, and Mean Asymptotics -/

section ObservablesAndSandwich

/-- Total number `X(A, B, x) = ∑_{i < I} |O_i(A, B, x) ∩ Γ_{i+1}|` of bipartite `x`-link triples
between `A` and `B` sampled across an `I`-step trajectory. -/
noncomputable def totalAdded {N I : ℕ} (traj : Fin (I + 1) → NibbleState N)
    (A B : Finset (Fin N)) (x : Fin N) : ℝ :=
  ∑ i : Fin I,
    (#(linkEdgesBetween (traj i.castSucc).openEdges A B x ∩ (traj i.succ).lastGamma) : ℝ)

/-- Definitional unfolding of `totalAdded`. -/
theorem totalAdded_def {N I : ℕ} (traj : Fin (I + 1) → NibbleState N)
    (A B : Finset (Fin N)) (x : Fin N) :
    totalAdded traj A B x =
      ∑ i : Fin I,
        (#(linkEdgesBetween (traj i.castSucc).openEdges A B x ∩ (traj i.succ).lastGamma) : ℝ) :=
  rfl

/-- `totalAdded` is nonnegative. -/
theorem totalAdded_nonneg {N I : ℕ} (traj : Fin (I + 1) → NibbleState N)
    (A B : Finset (Fin N)) (x : Fin N) : 0 ≤ totalAdded traj A B x := by
  rw [totalAdded_def]
  exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- Number `Y_{i+1}(A, B, x)` of open bipartite `x`-link triples in `O_i(A, B, x)` covered by the
selected maximal disjoint bad-set family `D_{i+1}` from `Γ ∩ O_i`. -/
noncomputable def stepRemoved {N : ℕ} (st : NibbleState N) (Γ : Finset (Finset (Fin N)))
    (A B : Finset (Fin N)) (x : Fin N) : ℕ :=
  #(linkEdgesBetween st.openEdges A B x ∩
    (selectDisjoint (badSets st.kept (Γ ∩ st.openEdges))).biUnion id)

/-- Definitional unfolding of `stepRemoved`. -/
theorem stepRemoved_def {N : ℕ} (st : NibbleState N) (Γ : Finset (Finset (Fin N)))
    (A B : Finset (Fin N)) (x : Fin N) :
    stepRemoved st Γ A B x =
      #(linkEdgesBetween st.openEdges A B x ∩
        (selectDisjoint (badSets st.kept (Γ ∩ st.openEdges))).biUnion id) := rfl

/-- Total number `Y(A, B, x) = ∑_{i < I} Y_{i+1}(A, B, x)` of open bipartite `x`-link triples
covered by `D_{i+1}` across an `I`-step trajectory. -/
noncomputable def totalRemoved {N I : ℕ} (traj : Fin (I + 1) → NibbleState N)
    (A B : Finset (Fin N)) (x : Fin N) : ℝ :=
  ∑ i : Fin I, (stepRemoved (traj i.castSucc) (traj i.succ).lastGamma A B x : ℝ)

/-- Definitional unfolding of `totalRemoved`. -/
theorem totalRemoved_def {N I : ℕ} (traj : Fin (I + 1) → NibbleState N)
    (A B : Finset (Fin N)) (x : Fin N) :
    totalRemoved traj A B x =
      ∑ i : Fin I, (stepRemoved (traj i.castSucc) (traj i.succ).lastGamma A B x : ℝ) := rfl

/-- `totalRemoved` is nonnegative. -/
theorem totalRemoved_nonneg {N I : ℕ} (traj : Fin (I + 1) → NibbleState N)
    (A B : Finset (Fin N)) (x : Fin N) : 0 ≤ totalRemoved traj A B x := by
  rw [totalRemoved_def]
  exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- Upper reference mean `μ^+ = p ∑_{i < I} q_i n^2` for `totalAdded`. -/
noncomputable def muPlus (β : ℝ) (N n : ℕ) : ℝ :=
  probParam N * ∑ i ∈ Finset.range (stepCount β N), qTraj N i * (n : ℝ) ^ 2

/-- Definitional unfolding of `muPlus`. -/
theorem muPlus_def (β : ℝ) (N n : ℕ) :
    muPlus β N n =
      probParam N * ∑ i ∈ Finset.range (stepCount β N), qTraj N i * (n : ℝ) ^ 2 := rfl

/-- Lower reference mean `μ^- = p ∑_{i < I} τ_i q_i n^2` for `totalAdded`. -/
noncomputable def muMinus (δ β : ℝ) (N n : ℕ) : ℝ :=
  probParam N *
    ∑ i ∈ Finset.range (stepCount β N),
      tauTraj δ N (stepCount β N) i * qTraj N i * (n : ℝ) ^ 2

/-- Definitional unfolding of `muMinus`. -/
theorem muMinus_def (δ β : ℝ) (N n : ℕ) :
    muMinus δ β N n =
      probParam N *
        ∑ i ∈ Finset.range (stepCount β N),
          tauTraj δ N (stepCount β N) i * qTraj N i * (n : ℝ) ^ 2 := rfl

/-- `muPlus` is nonnegative for all `β, N, n`. -/
theorem muPlus_nonneg (β : ℝ) (N n : ℕ) : 0 ≤ muPlus β N n := by
  rw [muPlus_def]
  exact mul_nonneg (probParam_nonneg N)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (qTraj_nonneg N i) (sq_nonneg _))

/-- Telescoping identity `μ^+ = (n^2 / √N) (π_I - σ)`. -/
theorem muPlus_eq_div_sqrt_mul_sub (β : ℝ) (N n : ℕ) :
    muPlus β N n =
      ((n : ℝ) ^ 2 / Real.sqrt (N : ℝ)) * (piTraj N (stepCount β N) - sigmaParam N) := by
  rw [muPlus_def, ← Finset.sum_mul, ← mul_assoc, probParam_sum_qTraj_eq]
  ring

/-- Upper comparison `μ^- ≤ μ^+` for `0 ≤ δ` and `2 ≤ N`. -/
theorem muMinus_le_muPlus {δ : ℝ} (hδ : 0 ≤ δ) (β : ℝ) {N : ℕ} (hN : 2 ≤ N) (n : ℕ) :
    muMinus δ β N n ≤ muPlus β N n := by
  rw [muMinus_def, muPlus_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (probParam_nonneg N)
  rw [mul_assoc]
  exact mul_le_of_le_one_left (mul_nonneg (qTraj_nonneg N i) (sq_nonneg _))
    (tauTraj_le_one hδ hN _ i)

/-- Lower comparison `(1 - δ / 2) μ^+ ≤ μ^-` for `0 ≤ δ` and `2 ≤ N`. -/
theorem one_sub_half_mul_muPlus_le_muMinus {δ : ℝ} (hδ : 0 ≤ δ) (β : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (n : ℕ) : (1 - δ / 2) * muPlus β N n ≤ muMinus δ β N n := by
  rw [muPlus_def, muMinus_def, mul_left_comm, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (probParam_nonneg N)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (one_sub_half_le_tauTraj hδ hN (Nat.le_of_lt (Finset.mem_range.mp hi))) (qTraj_nonneg N i))
    (sq_nonneg _)

/-- Half-mean lower bound `(1 / 2) μ^+ ≤ μ^-` for `δ ∈ [0, 1]` and `2 ≤ N`. -/
theorem half_mul_muPlus_le_muMinus {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (β : ℝ)
    {N : ℕ} (hN : 2 ≤ N) (n : ℕ) : (1 / 2) * muPlus β N n ≤ muMinus δ β N n :=
  (mul_le_mul_of_nonneg_right (by linarith) (muPlus_nonneg β N n)).trans
    (one_sub_half_mul_muPlus_le_muMinus hδ0 β hN n)

/-- `muMinus` is nonnegative for `δ ∈ [0, 1]` and `2 ≤ N`. -/
theorem muMinus_nonneg {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (β : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (n : ℕ) : 0 ≤ muMinus δ β N n :=
  (mul_nonneg (by positivity) (muPlus_nonneg β N n)).trans
    (half_mul_muPlus_le_muMinus hδ0 hδ1 β hN n)

private lemma linkEdgesBetween_subset {V : Type*} [DecidableEq V]
    (F : Finset (Finset V)) (A B : Finset V) (x : V) :
    linkEdgesBetween F A B x ⊆ F :=
  fun _ he ↦ (mem_linkEdgesBetween_iff.mp he).1

private lemma linkEdgesBetween_union_left {V : Type*} [DecidableEq V]
    (F₁ F₂ : Finset (Finset V)) (A B : Finset V) (x : V) :
    linkEdgesBetween (F₁ ∪ F₂) A B x =
      linkEdgesBetween F₁ A B x ∪ linkEdgesBetween F₂ A B x := by
  rw [linkEdgesBetween_def, linkEdgesBetween_def, linkEdgesBetween_def, Finset.filter_union]

private lemma sum_fin_succ_sub_castSucc {I : ℕ} (f : Fin (I + 1) → ℝ) :
    ∑ i : Fin I, (f i.succ - f i.castSucc) = f (Fin.last I) - f 0 := by
  induction I with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun j ↦ f j.castSucc)
    have hcast_succ : ∀ i : Fin k, (i.castSucc).succ = i.succ.castSucc := fun i ↦ by
      ext; simp [Fin.val_castSucc]
    simp_rw [hcast_succ]
    have h0 : (0 : Fin (k + 1)).castSucc = (0 : Fin (k + 2)) := rfl
    have hlast : (Fin.last k).succ = Fin.last (k + 1) := by ext; simp
    rw [hprev, h0, hlast]
    ring

/-- Deterministic sandwich: along any valid trajectory `traj`, the terminal bipartite link count
`e_{H_I, x}(A, B)` lies between `X(A, B, x) - Y(A, B, x)` and `X(A, B, x)`. -/
theorem totalAdded_sub_totalRemoved_le_and_le {N I : ℕ}
    {traj : Fin (I + 1) → NibbleState N} (htraj : IsValidTrajectory N I traj)
    (A B : Finset (Fin N)) (x : Fin N) :
    totalAdded traj A B x - totalRemoved traj A B x ≤
        (linkBipartiteEdges (traj (Fin.last I)).toHypergraph A B x : ℝ) ∧
      (linkBipartiteEdges (traj (Fin.last I)).toHypergraph A B x : ℝ) ≤
        totalAdded traj A B x := by
  rw [isValidTrajectory_def] at htraj
  rcases htraj with ⟨h0, hval, hstep⟩
  have hlast_edges : (traj (Fin.last I)).toHypergraph.edges = (traj (Fin.last I)).kept :=
    (hval (Fin.last I)).edges_toHypergraph
  rw [linkBipartiteEdges_def, hlast_edges]
  let f : Fin (I + 1) → ℝ := fun j ↦ (#(linkEdgesBetween (traj j).kept A B x) : ℝ)
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    rw [h0, initState_kept, linkEdgesBetween_def]
    simp
  have htele : (∑ i : Fin I, (f i.succ - f i.castSucc)) =
      (#(linkEdgesBetween (traj (Fin.last I)).kept A B x) : ℝ) := by
    rw [sum_fin_succ_sub_castSucc, hf0, sub_zero]
  have hone_step : ∀ i : Fin I,
      (#(linkEdgesBetween (traj i.castSucc).openEdges A B x ∩ (traj i.succ).lastGamma) : ℝ) -
          (stepRemoved (traj i.castSucc) (traj i.succ).lastGamma A B x : ℝ) ≤
        f i.succ - f i.castSucc ∧
      f i.succ - f i.castSucc ≤
        (#(linkEdgesBetween (traj i.castSucc).openEdges A B x ∩ (traj i.succ).lastGamma) : ℝ) := by
    intro i
    let st := traj i.castSucc
    let st' := traj i.succ
    let Γ := st'.lastGamma
    have hst : IsValidState N st := hval i.castSucc
    rcases hstep i with ⟨hΓ_sub, _, hst'_eq⟩
    let R := (selectDisjoint (badSets st.kept (Γ ∩ st.openEdges))).biUnion id
    have hΓ_inter : Γ ∩ st.openEdges = st.openEdges ∩ Γ := by
      rw [inter_eq_left.mpr hΓ_sub, inter_eq_right.mpr hΓ_sub]
    have hkept_eq : st'.kept = st.kept ∪ ((st.openEdges ∩ Γ) \ R) := by
      change (traj i.succ).kept = _
      rw [hst'_eq, nextState_kept, ← hΓ_inter]
    have hdisj_kept : Disjoint st.kept ((st.openEdges ∩ Γ) \ R) :=
      Disjoint.mono hst.kept_subset_picked (sdiff_subset.trans inter_subset_left)
        hst.disjoint_picked_openEdges
    have hdisj_link : Disjoint (linkEdgesBetween st.kept A B x)
        (linkEdgesBetween ((st.openEdges ∩ Γ) \ R) A B x) :=
      Disjoint.mono (linkEdgesBetween_subset _ _ _ _) (linkEdgesBetween_subset _ _ _ _) hdisj_kept
    have hcard_succ : #(linkEdgesBetween st'.kept A B x) =
        #(linkEdgesBetween st.kept A B x) +
          #((linkEdgesBetween st.openEdges A B x ∩ Γ) \ R) := by
      rw [hkept_eq, linkEdgesBetween_union_left, card_union_of_disjoint hdisj_link,
        linkEdgesBetween_sdiff_left, linkEdgesBetween_inter_left]
    have hdiff_eq : f i.succ - f i.castSucc =
        (#((linkEdgesBetween st.openEdges A B x ∩ Γ) \ R) : ℝ) := by
      dsimp only [f]
      change (#(linkEdgesBetween st'.kept A B x) : ℝ) -
          (#(linkEdgesBetween st.kept A B x) : ℝ) = _
      rw [hcard_succ, Nat.cast_add]
      ring
    rw [hdiff_eq]
    set U := linkEdgesBetween st.openEdges A B x
    have hup : (#((U ∩ Γ) \ R) : ℝ) ≤ (#(U ∩ Γ) : ℝ) := by
      exact_mod_cast card_le_card sdiff_subset
    have hsub_union : U ∩ Γ ⊆ ((U ∩ Γ) \ R) ∪ (U ∩ R) := fun e he ↦ by
      by_cases heR : e ∈ R
      · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp he).1, heR⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨he, heR⟩)
    have hlo_nat : #(U ∩ Γ) ≤ #((U ∩ Γ) \ R) + #(U ∩ R) :=
      (card_le_card hsub_union).trans (card_union_le _ _)
    have hlo : (#(U ∩ Γ) : ℝ) - (stepRemoved st Γ A B x : ℝ) ≤ (#((U ∩ Γ) \ R) : ℝ) := by
      rw [stepRemoved_def]
      have hcast : (#(U ∩ Γ) : ℝ) ≤ (#((U ∩ Γ) \ R) : ℝ) + (#(U ∩ R) : ℝ) := by
        exact_mod_cast hlo_nat
      linarith
    exact ⟨hlo, hup⟩
  rw [← htele, totalAdded_def, totalRemoved_def, ← Finset.sum_sub_distrib]
  exact ⟨Finset.sum_le_sum fun i _ ↦ (hone_step i).1,
    Finset.sum_le_sum fun i _ ↦ (hone_step i).2⟩

/-- Deterministic implication from `(X, Y)` bounds to `(1 ± δ) ρ n^2`: for `δ ∈ (0, 1]` and
`β > 0`, once `N` is sufficiently large, if `X(A, B, x)` lies in
`[(1 - δ / 2) μ^-, (1 + δ / 2) μ^+]` and `Y(A, B, x) ≤ δ^2 μ^- / 9`, then `e_{H_I, x}(A, B)` lies
in `[(1 - δ) ρ n^2, (1 + δ) ρ n^2]`. -/
theorem linkBipartiteEdges_mem_Icc_of_totalAdded_of_totalRemoved {δ β : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ : 0 < β) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ (n : ℕ)
      ⦃traj : Fin (stepCount β N + 1) → NibbleState N⦄,
      IsValidTrajectory N (stepCount β N) traj →
      ∀ (A B : Finset (Fin N)) (x : Fin N),
        (1 - δ / 2) * muMinus δ β N n ≤ totalAdded traj A B x →
        totalAdded traj A B x ≤ (1 + δ / 2) * muPlus β N n →
        totalRemoved traj A B x ≤ δ ^ 2 * muMinus δ β N n / 9 →
        (1 - δ) * rhoParam β N * (n : ℝ) ^ 2 ≤
          (linkBipartiteEdges (traj (Fin.last (stepCount β N))).toHypergraph A B x : ℝ) ∧
        (linkBipartiteEdges (traj (Fin.last (stepCount β N))).toHypergraph A B x : ℝ) ≤
          (1 + δ) * rhoParam β N * (n : ℝ) ^ 2 := by
  set η : ℝ := (5 / 36) * δ ^ 2
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨N₁, hN₁⟩ := piTraj_stepCount_sub_sigmaParam_div_sqrt_bounds hβ hη
  refine ⟨max N₁ 2, fun N hN n traj htraj A B x hX_lo hX_hi hY ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  obtain ⟨hpi_lo, hpi_hi⟩ := hN₁ ((le_max_left _ _).trans hN)
  obtain ⟨hsand_lo, hsand_hi⟩ := totalAdded_sub_totalRemoved_le_and_le htraj A B x
  have hmu_eq : muPlus β N n =
      ((piTraj N (stepCount β N) - sigmaParam N) / Real.sqrt (N : ℝ)) * (n : ℝ) ^ 2 := by
    rw [muPlus_eq_div_sqrt_mul_sub]; ring
  have hmu_lo : (1 - η) * rhoParam β N * (n : ℝ) ^ 2 ≤ muPlus β N n := by
    rw [hmu_eq]; exact mul_le_mul_of_nonneg_right hpi_lo (sq_nonneg _)
  have hmu_hi : muPlus β N n ≤ (1 + η) * rhoParam β N * (n : ℝ) ^ 2 := by
    rw [hmu_eq]; exact mul_le_mul_of_nonneg_right hpi_hi (sq_nonneg _)
  have hmu_minus_ge : (1 - δ / 2) * muPlus β N n ≤ muMinus δ β N n :=
    one_sub_half_mul_muPlus_le_muMinus hδ0.le β hN2 n
  have hrho_nn : 0 ≤ rhoParam β N * (n : ℝ) ^ 2 :=
    mul_nonneg (rhoParam_nonneg β N) (sq_nonneg _)
  refine ⟨?_, ?_⟩
  · have h2 : (1 - δ / 2 - δ ^ 2 / 9) * ((1 - δ / 2) * muPlus β N n) ≤
        totalAdded traj A B x - totalRemoved traj A B x :=
      (mul_le_mul_of_nonneg_left hmu_minus_ge (by nlinarith)).trans (by linarith)
    have h3 : (1 - δ + η) * muPlus β N n ≤
        (1 - δ / 2 - δ ^ 2 / 9) * ((1 - δ / 2) * muPlus β N n) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by dsimp only [η]; nlinarith [pow_pos hδ0 3])
        (muPlus_nonneg β N n)
    have h4 : (1 - δ + η) * ((1 - η) * rhoParam β N * (n : ℝ) ^ 2) ≤
        (1 - δ + η) * muPlus β N n :=
      mul_le_mul_of_nonneg_left hmu_lo (by dsimp only [η]; nlinarith)
    have hpoly : 1 - δ ≤ (1 - δ + η) * (1 - η) := by
      have := mul_nonneg (pow_nonneg hδ0.le 3) (by linarith : 0 ≤ 1 - (5 / 36) * δ)
      dsimp only [η]; nlinarith
    have h5 := mul_le_mul_of_nonneg_right hpoly hrho_nn
    linarith [show (1 - δ + η) * ((1 - η) * rhoParam β N * (n : ℝ) ^ 2) =
        (1 - δ + η) * (1 - η) * (rhoParam β N * (n : ℝ) ^ 2) by ring,
      show (1 - δ) * (rhoParam β N * (n : ℝ) ^ 2) = (1 - δ) * rhoParam β N * (n : ℝ) ^ 2 by ring]
  · have h1 : (1 + δ / 2) * muPlus β N n ≤
        (1 + δ / 2) * ((1 + η) * rhoParam β N * (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hmu_hi (by linarith)
    have hpoly : (1 + δ / 2) * (1 + η) ≤ 1 + δ := by
      have : δ ^ 2 ≤ δ := by nlinarith
      have : δ ^ 3 ≤ δ := by nlinarith [sq_nonneg δ]
      dsimp only [η]; linarith
    have h2 := mul_le_mul_of_nonneg_right hpoly hrho_nn
    linarith [show (1 + δ / 2) * ((1 + η) * rhoParam β N * (n : ℝ) ^ 2) =
        (1 + δ / 2) * (1 + η) * (rhoParam β N * (n : ℝ) ^ 2) by ring,
      show (1 + δ) * (rhoParam β N * (n : ℝ) ^ 2) = (1 + δ) * rhoParam β N * (n : ℝ) ^ 2 by ring]

/-- Global form of `linkBipartiteEdges_mem_Icc_of_totalAdded_of_totalRemoved` concluding
`eventT δ β n N (traj (Fin.last (stepCount β N)))`. -/
theorem eventT_of_forall_totalAdded_and_totalRemoved {δ β : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ : 0 < β) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ (n : ℕ)
      ⦃traj : Fin (stepCount β N + 1) → NibbleState N⦄,
      IsValidTrajectory N (stepCount β N) traj →
      (∀ A B : Finset (Fin N), ∀ x : Fin N,
        Disjoint A B → #A = n → #B = n → x ∉ A ∪ B →
        (1 - δ / 2) * muMinus δ β N n ≤ totalAdded traj A B x ∧
        totalAdded traj A B x ≤ (1 + δ / 2) * muPlus β N n ∧
        totalRemoved traj A B x ≤ δ ^ 2 * muMinus δ β N n / 9) →
      eventT δ β n N (traj (Fin.last (stepCount β N))) := by
  obtain ⟨N₀, hN₀⟩ := linkBipartiteEdges_mem_Icc_of_totalAdded_of_totalRemoved hδ0 hδ1 hβ
  refine ⟨N₀, fun N hN n traj htraj hall ↦ ?_⟩
  rw [eventT_def]
  intro A B x hAB hA hB hx
  rcases hall A B x hAB hA hB hx with ⟨h1, h2, h3⟩
  exact hN₀ hN n htraj A B x h1 h2 h3

/-- Whenever `N < 2 * n + 1`, no disjoint `n`-subsets `A, B ⊆ Fin N` and vertex `x ∉ A ∪ B` exist,
so `eventT δ β n N st` holds vacuously. -/
theorem eventT_of_lt_two_mul_add_one (δ β : ℝ) {n N : ℕ} (hN : N < 2 * n + 1)
    (st : NibbleState N) : eventT δ β n N st := by
  rw [eventT_def]
  intro A B x hAB hA hB hx
  have hcard : #(insert x (A ∪ B)) = 2 * n + 1 := by
    rw [card_insert_of_notMem hx, card_union_of_disjoint hAB, hA, hB]; omega
  have hle : #(insert x (A ∪ B)) ≤ N := (card_le_univ _).trans_eq (by simp)
  omega

end ObservablesAndSandwich

/-! ### 2. Supermartingale MGF Concentration and Union Bound for `totalAdded` -/

section TotalAddedConcentration

private theorem measureReal_le_exp_neg_mul_prod_of_sum_step_ge {N I : ℕ}
    (W : Fin I → NibbleState N → NibbleState N → ℝ) (c : Fin I → ℝ)
    (hstep : ∀ (i : Fin I) (st : NibbleState N), IsValidState N st →
      ∫ z, Real.exp (W i st (coinToNextState st z)) ∂(stepCoinMeasure N i.1 st) ≤ c i)
    {S : Set (Fin (I + 1) → NibbleState N)} {B : ℝ}
    (hB : ∀ traj ∈ S, B ≤ ∑ i : Fin I, W i (traj i.castSucc) (traj i.succ)) :
    (nibbleMeasure N I).real S ≤ Real.exp (-B) * ∏ i : Fin I, c i := by
  rw [← integral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet S)]
  have hpt : ∀ traj : Fin (I + 1) → NibbleState N,
      S.indicator 1 traj ≤
        Real.exp (-B) * Real.exp (∑ i : Fin I, W i (traj i.castSucc) (traj i.succ)) := by
    intro traj
    by_cases htr : traj ∈ S
    · rw [Set.indicator_of_mem htr, Pi.one_apply, ← Real.exp_add]
      exact Real.one_le_exp (by linarith [hB traj htr])
    · rw [Set.indicator_of_notMem htr]
      exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  calc
    ∫ traj, S.indicator 1 traj ∂(nibbleMeasure N I)
      ≤ ∫ traj, Real.exp (-B) * Real.exp (∑ i : Fin I, W i (traj i.castSucc) (traj i.succ))
          ∂(nibbleMeasure N I) :=
        integral_mono Integrable.of_finite Integrable.of_finite hpt
    _ = Real.exp (-B) * ∫ traj, Real.exp (∑ i : Fin I, W i (traj i.castSucc) (traj i.succ))
          ∂(nibbleMeasure N I) := integral_const_mul _ _
    _ ≤ Real.exp (-B) * ∏ i : Fin I, c i :=
        mul_le_mul_of_nonneg_left (integral_exp_sum_step_le W c hstep) (Real.exp_pos _).le

private theorem integral_exp_mul_card_linkEdgesBetween_inter_lastGamma_le
    {N : ℕ} (hN : 3 ≤ N) (i : ℕ) (st : NibbleState N)
    (A B : Finset (Fin N)) (x : Fin N) (t : ℝ) :
    ∫ z, Real.exp (t * (#(linkEdgesBetween st.openEdges A B x ∩
          (coinToNextState st z).lastGamma) : ℝ))
        ∂(stepCoinMeasure N i st) ≤
      Real.exp (probParam N * (#(linkEdgesBetween st.openEdges A B x) : ℝ) * (Real.exp t - 1)) := by
  classical
  let O_ABx := linkEdgesBetween st.openEdges A B x
  have hO_sub : O_ABx ⊆ st.openEdges := linkEdgesBetween_subset _ _ _ _
  let emb : ↥O_ABx → ↥st.openEdges ⊕ ↥st.openEdges := fun e ↦ Sum.inl ⟨e.1, hO_sub e.2⟩
  have hemb_inj : Function.Injective emb := fun a b h ↦ Subtype.ext (Subtype.mk.inj (Sum.inl.inj h))
  let ξ : ↥O_ABx → StepCoin st → ℝ := fun e z ↦ bernoulliCoord (emb e) z
  have hindep : iIndepFun ξ (stepCoinMeasure N i st) :=
    (iIndepFun_stepCoinCoord N i st).precomp hemb_inj
  have hsum_eq : ∀ z : StepCoin st,
      (#(O_ABx ∩ (coinToNextState st z).lastGamma) : ℝ) = ∑ e : ↥O_ABx, ξ e z := fun z ↦ by
    rw [coinToNextState_lastGamma, ← Finset.filter_mem_eq_inter, card_filter, Nat.cast_sum,
      ← Finset.sum_coe_sort O_ABx]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hmem : e.1 ∈ gammaFromCoin st z ↔ z (emb e) = true :=
      mem_gammaFromCoin_coe z ⟨e.1, hO_sub e.2⟩
    simp only [ξ, bernoulliCoord_apply]
    by_cases hz : z (emb e) = true
    · simp [hmem.mpr hz, hz]
    · have hnot : e.1 ∉ gammaFromCoin st z := mt hmem.mp hz
      simp [hnot, hz]
  have hmean : (∑ e : ↥O_ABx, (stepCoinMeasure N i st)[ξ e]) = probParam N * (#O_ABx : ℝ) := by
    have hpt : ∀ e : ↥O_ABx, (stepCoinMeasure N i st)[ξ e] = probParam N := fun e ↦ by
      simp only [ξ, stepCoinMeasure_def, integral_bernoulliCoord, emb, coe_stepCoinParam_inl hN]
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]
  have hint_eq : ∫ z, Real.exp (t * (#(O_ABx ∩ (coinToNextState st z).lastGamma) : ℝ))
        ∂(stepCoinMeasure N i st) =
      mgf (fun z ↦ ∑ e : ↥O_ABx, ξ e z) (stepCoinMeasure N i st) t :=
    integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by dsimp only; rw [hsum_eq z])
  rw [hint_eq]
  exact (hindep.mgf_sum_le_exp_mul_exp_sub_one (s := Finset.univ)
    (fun _ _ ↦ Measurable.of_discrete.aemeasurable)
    (fun e _ ↦ Filter.Eventually.of_forall fun z ↦ bernoulliCoord_mem_Icc (emb e) z) t).trans_eq
    (by rw [hmean])

private theorem measureReal_totalAdded_mgf_le {δ β : ℝ} {n N : ℕ} (hN : 3 ≤ N)
    {A B : Finset (Fin N)} {x : Fin N} (t : ℝ) (b : ℕ → ℝ)
    (hb : ∀ (i : Fin (stepCount β N)) (st : NibbleState N),
      eventQ δ n N (stepCount β N) i.1 st →
        (#(linkEdgesBetween st.openEdges A B x) : ℝ) * (Real.exp t - 1) ≤
          b i.1 * (Real.exp t - 1))
    {P : (Fin (stepCount β N + 1) → NibbleState N) → Prop} {B₀ : ℝ}
    (hB₀ : ∀ traj, P traj → B₀ ≤ t * totalAdded traj A B x) :
    (nibbleMeasure N (stepCount β N)).real
        {traj | P traj ∧ goodUpTo δ β n N (stepCount β N) traj} ≤
      Real.exp (-B₀ +
        (probParam N * ∑ i ∈ Finset.range (stepCount β N), b i) * (Real.exp t - 1)) := by
  classical
  let I := stepCount β N
  let W : Fin I → NibbleState N → NibbleState N → ℝ := fun i st st' ↦
    if eventQ δ n N I i.1 st then
      t * (#(linkEdgesBetween st.openEdges A B x ∩ st'.lastGamma) : ℝ)
    else probParam N * b i.1 * (Real.exp t - 1)
  let c : Fin I → ℝ := fun i ↦ Real.exp (probParam N * b i.1 * (Real.exp t - 1))
  have hstep : ∀ (i : Fin I) (st : NibbleState N), IsValidState N st →
      ∫ z, Real.exp (W i st (coinToNextState st z)) ∂(stepCoinMeasure N i.1 st) ≤ c i := by
    intro i st _
    by_cases hQ : eventQ δ n N I i.1 st
    · simp only [W, hQ, ↓reduceIte, c]
      refine (integral_exp_mul_card_linkEdgesBetween_inter_lastGamma_le hN i.1 st A B x t).trans ?_
      rw [mul_assoc, mul_assoc]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hb i st hQ) (probParam_nonneg N))
    · simp [W, hQ, integral_const, c]
  have hprod : (∏ i : Fin I, c i) =
      Real.exp ((probParam N * ∑ i ∈ Finset.range I, b i) * (Real.exp t - 1)) := by
    dsimp only [c]; rw [← Real.exp_sum]; congr 1
    rw [← Finset.sum_mul, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range b I]
  have hmarkov := measureReal_le_exp_neg_mul_prod_of_sum_step_ge W c hstep
    (S := {traj | P traj ∧ goodUpTo δ β n N I traj}) (B := B₀) fun traj ⟨hP, hgood⟩ ↦ by
      have hW_eq : (∑ i : Fin I, W i (traj i.castSucc) (traj i.succ)) =
          t * totalAdded traj A B x := by
        rw [totalAdded_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hG := (goodUpTo_def δ β n N I traj ▸ hgood) i.castSucc (Nat.le_of_lt i.2)
        have hQ : eventQ δ n N I i.1 (traj i.castSucc) :=
          (eventG_def δ β n N i.1 (traj i.castSucc) ▸ hG).2.2.2.2.2.2
        simp [W, hQ]
      exact hW_eq ▸ hB₀ traj hP
  rwa [hprod, ← Real.exp_add] at hmarkov

/-- Upper-tail supermartingale concentration for `totalAdded`: for any disjoint `n`-subsets
`A, B ⊆ Fin N` and `x ∉ A ∪ B`, with `δ ∈ [0, 1]` and `3 ≤ N`,
`ℙ(X(A, B, x) ≥ (1 + δ / 2) μ^+ ∧ 𝒢_{≤ I}) ≤ exp(-δ^2 μ^+ / 12)`. -/
theorem measureReal_totalAdded_ge_and_goodUpTo_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (β : ℝ) {n N : ℕ} (hN : 3 ≤ N) {A B : Finset (Fin N)} {x : Fin N}
    (hAB : Disjoint A B) (hA : #A = n) (hB : #B = n) (hx : x ∉ A ∪ B) :
    (nibbleMeasure N (stepCount β N)).real
        {traj | (1 + δ / 2) * muPlus β N n ≤ totalAdded traj A B x ∧
          goodUpTo δ β n N (stepCount β N) traj} ≤
      Real.exp (-δ ^ 2 * muPlus β N n / 12) := by
  set θ := Real.log (1 + δ / 2)
  have hθ_nn : 0 ≤ θ := Real.log_nonneg (by linarith)
  have hexp_θ : Real.exp θ - 1 = δ / 2 := by
    dsimp only [θ]; rw [Real.exp_log (by linarith : 0 < 1 + δ / 2)]; ring
  have hmgf := measureReal_totalAdded_mgf_le (δ := δ) (β := β) hN θ
    (fun j ↦ qTraj N j * (n : ℝ) ^ 2)
    (fun i st hQ ↦ mul_le_mul_of_nonneg_right
      (((eventQ_def δ n N (stepCount β N) i.1 st ▸ hQ) A B x hAB hA hB hx).2)
      (by rw [hexp_θ]; positivity))
    (B₀ := θ * ((1 + δ / 2) * muPlus β N n))
    (fun _ hX ↦ mul_le_mul_of_nonneg_left hX hθ_nn)
  rw [← muPlus_def] at hmgf
  refine hmgf.trans (Real.exp_le_exp.mpr ?_)
  have hrate_eq : -(θ * ((1 + δ / 2) * muPlus β N n)) + muPlus β N n * (Real.exp θ - 1) =
      -muPlus β N n * bennettRate (δ / 2) := by
    rw [hexp_θ, bennettRate_def]; dsimp only [θ]; ring
  have hbern := bernstein_rate_le_bennettRate (u := δ / 2) (by positivity)
  have h12 : δ ^ 2 / 12 ≤ (δ / 2) ^ 2 / (2 * (1 + (δ / 2) / 3)) := by
    rw [show δ ^ 2 / 12 = (δ / 2) ^ 2 / 3 by ring]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left (h12.trans hbern) (muPlus_nonneg β N n)
  linarith

/-- Lower-tail supermartingale concentration for `totalAdded`: for any disjoint `n`-subsets
`A, B ⊆ Fin N` and `x ∉ A ∪ B`, with `δ ∈ [0, 1]` and `3 ≤ N`,
`ℙ(X(A, B, x) ≤ (1 - δ / 2) μ^- ∧ 𝒢_{≤ I}) ≤ exp(-δ^2 μ^- / 8)`. -/
theorem measureReal_totalAdded_le_and_goodUpTo_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (β : ℝ) {n N : ℕ} (hN : 3 ≤ N) {A B : Finset (Fin N)} {x : Fin N}
    (hAB : Disjoint A B) (hA : #A = n) (hB : #B = n) (hx : x ∉ A ∪ B) :
    (nibbleMeasure N (stepCount β N)).real
        {traj | totalAdded traj A B x ≤ (1 - δ / 2) * muMinus δ β N n ∧
          goodUpTo δ β n N (stepCount β N) traj} ≤
      Real.exp (-δ ^ 2 * muMinus δ β N n / 8) := by
  set t := Real.log (1 - δ / 2)
  have ht_np : t ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have hexp_t : Real.exp t - 1 = -(δ / 2) := by
    dsimp only [t]; rw [Real.exp_log (by linarith : 0 < 1 - δ / 2)]; ring
  have hmgf := measureReal_totalAdded_mgf_le (δ := δ) (β := β) hN t
    (fun j ↦ tauTraj δ N (stepCount β N) j * qTraj N j * (n : ℝ) ^ 2)
    (fun i st hQ ↦ mul_le_mul_of_nonpos_right
      (((eventQ_def δ n N (stepCount β N) i.1 st ▸ hQ) A B x hAB hA hB hx).1)
      (by rw [hexp_t]; linarith))
    (B₀ := t * ((1 - δ / 2) * muMinus δ β N n))
    (fun _ hX ↦ mul_le_mul_of_nonpos_left hX ht_np)
  rw [← muMinus_def] at hmgf
  refine hmgf.trans (Real.exp_le_exp.mpr ?_)
  have hrate_eq : -(t * ((1 - δ / 2) * muMinus δ β N n)) + muMinus δ β N n * (Real.exp t - 1) =
      -muMinus δ β N n * bennettRate (-(δ / 2)) := by
    rw [hexp_t, bennettRate_def, show 1 + -(δ / 2) = 1 - δ / 2 by ring]; dsimp only [t]; ring
  have hrate_lo := sq_div_two_le_bennettRate_neg (u := δ / 2) (by positivity) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hrate_lo
    (muMinus_nonneg hδ0 hδ1 β (N := N) (by omega) n)
  linarith

/-- Two-sided concentration bound for `totalAdded traj A B x ∉ [(1 - δ / 2) μ^-, (1 + δ / 2) μ^+]`
intersected with `goodUpTo`. -/
theorem measureReal_totalAdded_notMem_Icc_and_goodUpTo_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (β : ℝ) {n N : ℕ} (hN : 3 ≤ N) {A B : Finset (Fin N)} {x : Fin N}
    (hAB : Disjoint A B) (hA : #A = n) (hB : #B = n) (hx : x ∉ A ∪ B) :
    (nibbleMeasure N (stepCount β N)).real
        {traj | totalAdded traj A B x ∉
            Set.Icc ((1 - δ / 2) * muMinus δ β N n) ((1 + δ / 2) * muPlus β N n) ∧
          goodUpTo δ β n N (stepCount β N) traj} ≤
      Real.exp (-δ ^ 2 * muMinus δ β N n / 8) + Real.exp (-δ ^ 2 * muPlus β N n / 12) := by
  set I := stepCount β N
  have hsub : ({traj : Fin (I + 1) → NibbleState N |
        totalAdded traj A B x ∉
            Set.Icc ((1 - δ / 2) * muMinus δ β N n) ((1 + δ / 2) * muPlus β N n) ∧
          goodUpTo δ β n N I traj} : Set _) ⊆
      {traj | totalAdded traj A B x ≤ (1 - δ / 2) * muMinus δ β N n ∧ goodUpTo δ β n N I traj} ∪
      {traj | (1 + δ / 2) * muPlus β N n ≤ totalAdded traj A B x ∧ goodUpTo δ β n N I traj} := by
    rintro traj ⟨hnot, hgood⟩
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    exact hnot.elim (fun h ↦ Set.mem_union_left _ ⟨h.le, hgood⟩)
      (fun h ↦ Set.mem_union_right _ ⟨h.le, hgood⟩)
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_totalAdded_le_and_goodUpTo_le hδ0 hδ1 β hN hAB hA hB hx)
      (measureReal_totalAdded_ge_and_goodUpTo_le hδ0 hδ1 β hN hAB hA hB hx)))

private def validLinkTriples (N n : ℕ) :
    Finset (Finset (Fin N) × Finset (Fin N) × Fin N) :=
  ((Finset.univ : Finset (Fin N)).powersetCard n ×ˢ
    ((Finset.univ : Finset (Fin N)).powersetCard n ×ˢ (Finset.univ : Finset (Fin N)))).filter
    fun t ↦ Disjoint t.1 t.2.1 ∧ t.2.2 ∉ t.1 ∪ t.2.1

private lemma mem_validLinkTriples_iff {N n : ℕ}
    {t : Finset (Fin N) × Finset (Fin N) × Fin N} :
    t ∈ validLinkTriples N n ↔
      Disjoint t.1 t.2.1 ∧ #t.1 = n ∧ #t.2.1 = n ∧ t.2.2 ∉ t.1 ∪ t.2.1 := by
  simp only [validLinkTriples, mem_filter, mem_product, mem_powersetCard,
    subset_univ, mem_univ, true_and]
  tauto

private lemma choose_le_pow (N n : ℕ) : N.choose n ≤ N ^ n := by
  have hdesc : ∀ k : ℕ, N.descFactorial k ≤ N ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ih => rw [Nat.descFactorial_succ, pow_succ']; exact Nat.mul_le_mul (Nat.sub_le N m) ih
  exact (one_mul _).symm.trans_le ((Nat.mul_le_mul_right _ (Nat.factorial_pos n)).trans
    ((Nat.descFactorial_eq_factorial_mul_choose N n).symm ▸ hdesc n))

private lemma card_validLinkTriples_le (N n : ℕ) :
    #(validLinkTriples N n) ≤ N ^ (2 * n + 1) := by
  calc
    #(validLinkTriples N n)
      ≤ #((Finset.univ : Finset (Fin N)).powersetCard n ×ˢ
          ((Finset.univ : Finset (Fin N)).powersetCard n ×ˢ (Finset.univ : Finset (Fin N)))) :=
        card_filter_le _ _
    _ = N.choose n * (N.choose n * N) := by simp [card_product, card_powersetCard]
    _ ≤ N ^ n * (N ^ n * N) :=
        Nat.mul_le_mul (choose_le_pow N n) (Nat.mul_le_mul_right N (choose_le_pow N n))
    _ = N ^ (2 * n + 1) := by ring

private lemma log_ge_of_ceil_exp {C : ℝ} {N : ℕ} (h : Nat.ceil (Real.exp C) ≤ N) :
    C ≤ Real.log (N : ℝ) := by
  simpa using Real.log_le_log (Real.exp_pos C) ((Nat.le_ceil _).trans (by exact_mod_cast h))

private lemma muPlus_and_nat_bounds_of_sqrt_mul_log_le {β C_min : ℝ}
    (hβ : 0 < β) (hC : 0 < C_min) (K : ℕ) {N n : ℕ}
    (hN3 : 3 ≤ N) (hXK : (((K : ℝ) + 2) / C_min) ^ 2 ≤ (N : ℝ))
    (hpi : (1 - 1 / 2) * rhoParam β N ≤
      (piTraj N (stepCount β N) - sigmaParam N) / Real.sqrt (N : ℝ))
    (hn : C_min * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ)) :
    1 ≤ n ∧ (K : ℝ) + 2 ≤ (n : ℝ) ∧
      (C_min * Real.sqrt β / (2 * Real.sqrt 3)) * (n : ℝ) * Real.log (N : ℝ) ≤
        muPlus β N n := by
  have hN_pos : 0 < (N : ℝ) := by positivity
  have hL_gt1 : 1 < Real.log (N : ℝ) := by
    simpa using Real.log_lt_log (Real.exp_pos 1)
      (Real.exp_one_lt_three.trans_le (by exact_mod_cast hN3))
  have hL_pos : 0 < Real.log (N : ℝ) := by linarith
  have hn_pos : 0 < (n : ℝ) :=
    (mul_pos hC (Real.sqrt_pos.mpr (mul_pos hN_pos hL_pos))).trans_le hn
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp hn_pos)
  have hnK : (K : ℝ) + 2 ≤ (n : ℝ) := by
    have hsq1 : (K : ℝ) + 2 ≤ C_min * Real.sqrt (N : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hXK) hC.le
      rwa [mul_div_cancel₀ _ hC.ne'] at h2
    have hsq2 := Real.sqrt_le_sqrt (le_mul_of_one_le_right hN_pos.le hL_gt1.le)
    exact hsq1.trans ((mul_le_mul_of_nonneg_left hsq2 hC.le).trans hn)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hpi_half : (1 / 2) * rhoParam β N ≤
      (piTraj N (stepCount β N) - sigmaParam N) / Real.sqrt (N : ℝ) := by linarith
  have hn_sq : (C_min * Real.sqrt ((N : ℝ) * Real.log (N : ℝ))) * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hn hn_pos.le
  have hrho_eq : (1 / 2) * rhoParam β N =
      (Real.sqrt β / (2 * Real.sqrt 3)) *
        (Real.sqrt (Real.log (N : ℝ)) / Real.sqrt (N : ℝ)) := by
    rw [rhoParam_def, Real.sqrt_div (by positivity), Real.sqrt_mul hβ.le,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]; ring
  have hmu : (C_min * Real.sqrt β / (2 * Real.sqrt 3)) * (n : ℝ) * Real.log (N : ℝ) ≤
      muPlus β N n := by
    calc
      (C_min * Real.sqrt β / (2 * Real.sqrt 3)) * (n : ℝ) * Real.log (N : ℝ)
        = ((1 / 2) * rhoParam β N) *
            ((C_min * Real.sqrt ((N : ℝ) * Real.log (N : ℝ))) * (n : ℝ)) := by
          conv_lhs => rw [← Real.mul_self_sqrt hL_pos.le]
          rw [hrho_eq, Real.sqrt_mul hN_pos.le]
          field_simp [(Real.sqrt_pos.mpr hN_pos).ne', hs3_pos.ne']
      _ ≤ ((piTraj N (stepCount β N) - sigmaParam N) / Real.sqrt (N : ℝ)) * (n : ℝ) ^ 2 :=
          mul_le_mul hpi_half hn_sq (by positivity)
            ((mul_nonneg (by positivity) (rhoParam_nonneg β N)).trans hpi_half)
      _ = muPlus β N n := by rw [muPlus_eq_div_sqrt_mul_sub]; ring
  exact ⟨hn1, hnK, hmu⟩

private lemma measureReal_exists_validLinkTriples_le_rpow {N I n K : ℕ}
    (hN3 : 3 ≤ N) (hn1 : 1 ≤ n) (hnK : (K : ℝ) + 2 ≤ (n : ℝ)) {R : ℝ}
    (hR : 4 * (n : ℝ) * Real.log (N : ℝ) ≤ R)
    (P : (Fin (I + 1) → NibbleState N) → Finset (Fin N) → Finset (Fin N) → Fin N → Prop)
    (G : (Fin (I + 1) → NibbleState N) → Prop)
    (heach : ∀ {A B : Finset (Fin N)} {x : Fin N},
      Disjoint A B → #A = n → #B = n → x ∉ A ∪ B →
      (nibbleMeasure N I).real {traj | P traj A B x ∧ G traj} ≤ 2 * Real.exp (-R)) :
    (nibbleMeasure N I).real
        {traj | (∃ A B : Finset (Fin N), ∃ x : Fin N,
          Disjoint A B ∧ #A = n ∧ #B = n ∧ x ∉ A ∪ B ∧ P traj A B x) ∧ G traj} ≤
      (N : ℝ) ^ (-(K : ℝ)) := by
  have hN_pos : 0 < (N : ℝ) := by positivity
  have hL_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hsub : ({traj : Fin (I + 1) → NibbleState N |
        (∃ A B : Finset (Fin N), ∃ x : Fin N,
          Disjoint A B ∧ #A = n ∧ #B = n ∧ x ∉ A ∪ B ∧ P traj A B x) ∧ G traj} : Set _) ⊆
      ⋃ t ∈ validLinkTriples N n, {traj | P traj t.1 t.2.1 t.2.2 ∧ G traj} := fun traj ⟨⟨A, B, x,
        hAB, hA, hB, hx, hP⟩, hG⟩ ↦
    Set.mem_iUnion₂.mpr ⟨(A, B, x), mem_validLinkTriples_iff.mpr ⟨hAB, hA, hB, hx⟩, ⟨hP, hG⟩⟩
  have hpow_exp : ((N : ℝ) ^ (2 * n + 1)) =
      Real.exp (((2 * n + 1 : ℕ) : ℝ) * Real.log (N : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hN_pos, mul_comm]
  calc
    (nibbleMeasure N I).real _
      ≤ ∑ t ∈ validLinkTriples N n,
          (nibbleMeasure N I).real {traj | P traj t.1 t.2.1 t.2.2 ∧ G traj} :=
        (measureReal_mono hsub (measure_ne_top _ _)).trans
          (measureReal_biUnion_finset_le (validLinkTriples N n) _)
    _ ≤ ∑ _t ∈ validLinkTriples N n, 2 * Real.exp (-R) :=
        Finset.sum_le_sum fun ⟨_, _, _⟩ ht ↦ by
          rcases mem_validLinkTriples_iff.mp ht with ⟨hAB, hA, hB, hx⟩; exact heach hAB hA hB hx
    _ = (#(validLinkTriples N n) : ℝ) * (2 * Real.exp (-R)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) ^ (2 * n + 1) * (2 * Real.exp (-R)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_validLinkTriples_le N n) (by positivity)
    _ = 2 * Real.exp (((2 * n + 1 : ℕ) : ℝ) * Real.log (N : ℝ) - R) := by
        rw [hpow_exp, mul_left_comm, ← Real.exp_add, sub_eq_add_neg]
    _ ≤ 2 * Real.exp (-((K : ℝ) + 2) * Real.log (N : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
        have h2n1 : ((2 * n + 1 : ℕ) : ℝ) * Real.log (N : ℝ) ≤
            3 * (n : ℝ) * Real.log (N : ℝ) := by push_cast; nlinarith
        linarith [mul_le_mul_of_nonneg_right hnK hL_pos.le]
    _ = 2 * (N : ℝ) ^ (-(K : ℝ) - 2) := by
        congr 1; rw [Real.rpow_def_of_pos hN_pos]; congr 1; ring
    _ ≤ (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(K : ℝ) - 2) := by
        rw [Real.rpow_one]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2 ≤ N))
          (Real.rpow_nonneg hN_pos.le _)
    _ = (N : ℝ) ^ (-(K : ℝ) - 1) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
    _ ≤ (N : ℝ) ^ (-(K : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)

/-- Union bound for `totalAdded`: whenever `C_min > 144 √3 / (δ^2 √β)`, the probability that
`goodUpTo` holds while some valid `(A, B, x)` has
`totalAdded traj A B x ∉ [(1 - δ / 2) μ^-, (1 + δ / 2) μ^+]` is at most `N^{-K}`. -/
theorem measureReal_exists_totalAdded_notMem_Icc_and_goodUpTo_le_rpow {δ β C_min : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ : 0 < β)
    (hC : 144 * Real.sqrt 3 / (δ ^ 2 * Real.sqrt β) < C_min) (K : ℕ) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃n : ℕ⦄,
      C_min * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      (nibbleMeasure N (stepCount β N)).real
        {traj | (∃ A B : Finset (Fin N), ∃ x : Fin N,
            Disjoint A B ∧ #A = n ∧ #B = n ∧ x ∉ A ∪ B ∧
            totalAdded traj A B x ∉
              Set.Icc ((1 - δ / 2) * muMinus δ β N n) ((1 + δ / 2) * muPlus β N n)) ∧
          goodUpTo δ β n N (stepCount β N) traj} ≤
        (N : ℝ) ^ (-(K : ℝ)) := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hprod_pos : 0 < δ ^ 2 * Real.sqrt β :=
    mul_pos (sq_pos_of_pos hδ0) (Real.sqrt_pos.mpr hβ)
  have hC_pos : 0 < C_min := (div_pos (by positivity) hprod_pos).trans hC
  obtain ⟨N₁, hN₁⟩ := piTraj_stepCount_sub_sigmaParam_div_sqrt_bounds hβ
    (η := 1 / 2) (by norm_num)
  set X_K : ℝ := (((K : ℝ) + 2) / C_min) ^ 2
  refine ⟨max N₁ (Nat.ceil X_K + 3), fun N hN n hn ↦ ?_⟩
  have hN_rhs : Nat.ceil X_K + 3 ≤ N := (le_max_right _ _).trans hN
  have hN3 : 3 ≤ N := by omega
  have hXK : X_K ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil X_K ≤ N))
  obtain ⟨hn1, hnK, hmu_lo⟩ := muPlus_and_nat_bounds_of_sqrt_mul_log_le hβ hC_pos K hN3 hXK
    (hN₁ ((le_max_left _ _).trans hN)).1 hn
  have hmu_minus_lo := half_mul_muPlus_le_muMinus hδ0.le hδ1 β (N := N) (by omega) n
  have hL_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hrate16 : 4 * (n : ℝ) * Real.log (N : ℝ) ≤ δ ^ 2 * muPlus β N n / 16 := by
    have hmulC : 144 * Real.sqrt 3 < C_min * (δ ^ 2 * Real.sqrt β) := (div_lt_iff₀ hprod_pos).mp hC
    have hcoef : 4 ≤ (δ ^ 2 / 16) * (C_min * Real.sqrt β / (2 * Real.sqrt 3)) := by
      rw [div_mul_div_comm, le_div_iff₀ (by positivity)]; linarith
    calc
      4 * (n : ℝ) * Real.log (N : ℝ)
        ≤ ((δ ^ 2 / 16) * (C_min * Real.sqrt β / (2 * Real.sqrt 3))) *
            ((n : ℝ) * Real.log (N : ℝ)) := by
          rw [mul_assoc 4]
          exact mul_le_mul_of_nonneg_right hcoef (mul_nonneg (Nat.cast_nonneg n) hL_nn)
      _ = (δ ^ 2 / 16) *
            ((C_min * Real.sqrt β / (2 * Real.sqrt 3)) * (n : ℝ) * Real.log (N : ℝ)) := by ring
      _ ≤ (δ ^ 2 / 16) * muPlus β N n := mul_le_mul_of_nonneg_left hmu_lo (by positivity)
      _ = δ ^ 2 * muPlus β N n / 16 := by ring
  refine measureReal_exists_validLinkTriples_le_rpow hN3 hn1 hnK hrate16 _ _
    fun {A B x} hAB hA hB hx ↦ ?_
  have h1 := measureReal_totalAdded_notMem_Icc_and_goodUpTo_le hδ0.le hδ1 β hN3 hAB hA hB hx
  have he1 : Real.exp (-δ ^ 2 * muMinus δ β N n / 8) ≤ Real.exp (-(δ ^ 2 * muPlus β N n / 16)) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg δ])
  have he2 : Real.exp (-δ ^ 2 * muPlus β N n / 12) ≤ Real.exp (-(δ ^ 2 * muPlus β N n / 16)) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg δ, muPlus_nonneg β N n])
  linarith

end TotalAddedConcentration

/-! ### 3. Disjoint-Witness MGF Concentration and Union Bound for `totalRemoved` -/

section TotalRemovedConcentration

/-- Subfamily of open bad edge sets (`badSets st.kept st.openEdges`) intersecting the open bipartite
`x`-link set `linkEdgesBetween st.openEdges A B x`. -/
noncomputable def activeBadSets {N : ℕ} (st : NibbleState N)
    (A B : Finset (Fin N)) (x : Fin N) : Finset (Finset (Finset (Fin N))) :=
  (badSets st.kept st.openEdges).filter fun S ↦
    (linkEdgesBetween st.openEdges A B x ∩ S).Nonempty

/-- Definitional unfolding of `activeBadSets`. -/
theorem activeBadSets_def {N : ℕ} (st : NibbleState N)
    (A B : Finset (Fin N)) (x : Fin N) :
    activeBadSets st A B x =
      (badSets st.kept st.openEdges).filter fun S ↦
        (linkEdgesBetween st.openEdges A B x ∩ S).Nonempty := rfl

private lemma mem_activeBadSets_iff {N : ℕ} {st : NibbleState N}
    {A B : Finset (Fin N)} {x : Fin N} {S : Finset (Finset (Fin N))} :
    S ∈ activeBadSets st A B x ↔
      S ∈ badSets st.kept st.openEdges ∧
        (linkEdgesBetween st.openEdges A B x ∩ S).Nonempty := by
  rw [activeBadSets_def, mem_filter]

/-- Attachment of `S ∩ st.openEdges` inside the subtype `↥st.openEdges`, indexing coin coordinates
for `disjointWitnessMax`. -/
def openSubfamily {N : ℕ} (st : NibbleState N)
    (S : Finset (Finset (Fin N))) : Finset ↥st.openEdges :=
  st.openEdges.attach.filter fun e ↦ e.1 ∈ S

/-- Definitional unfolding of `openSubfamily`. -/
theorem openSubfamily_def {N : ℕ} (st : NibbleState N)
    (S : Finset (Finset (Fin N))) :
    openSubfamily st S = st.openEdges.attach.filter fun e ↦ e.1 ∈ S := rfl

private lemma mem_openSubfamily_iff {N : ℕ} {st : NibbleState N}
    {S : Finset (Finset (Fin N))} {e : ↥st.openEdges} :
    e ∈ openSubfamily st S ↔ e.1 ∈ S := by
  rw [openSubfamily_def, mem_filter]
  exact and_iff_right (mem_attach _ _)

private lemma badSets_mono_right {N : ℕ} (H : Finset (Finset (Fin N)))
    {Γ₁ Γ₂ : Finset (Finset (Fin N))} (h : Γ₁ ⊆ Γ₂) :
    badSets H Γ₁ ⊆ badSets H Γ₂ := by
  intro S hS
  rcases mem_badSets_iff.mp hS with hp | ht
  · rcases mem_badPairs_iff.mp hp with ⟨e, he, f, hf, hg, rfl⟩
    exact mem_badSets_iff.mpr (Or.inl (mem_badPairs_iff.mpr ⟨e, h he, f, h hf, hg, rfl⟩))
  · rcases mem_badTriples_iff.mp ht with ⟨e, he, f, hf, g, hg, htr, rfl⟩
    exact mem_badSets_iff.mpr (Or.inr (mem_badTriples_iff.mpr
      ⟨e, h he, f, h hf, g, h hg, htr, rfl⟩))

private lemma card_openSubfamily_eq {N : ℕ} (st : NibbleState N)
    {S : Finset (Finset (Fin N))} (hS : S ⊆ st.openEdges) :
    #(openSubfamily st S) = #S := by
  refine card_bij (fun e _ ↦ e.1)
    (fun _ he ↦ mem_openSubfamily_iff.mp he)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun f hf ↦ ⟨⟨f, hS hf⟩, mem_openSubfamily_iff.mpr hf, rfl⟩)

/-- **Deterministic witness bound on `stepRemoved`**: because every member of `badSets` has at most
`3` hyperedges and `selectDisjoint` chooses a pairwise-disjoint subfamily, `stepRemoved` on coin
configuration `z` never exceeds `3 * disjointWitnessMax` over `activeBadSets`. -/
theorem stepRemoved_le_three_mul_disjointWitnessMax {N : ℕ} (st : NibbleState N)
    (A B : Finset (Fin N)) (x : Fin N) (z : StepCoin st) :
    stepRemoved st (coinToNextState st z).lastGamma A B x ≤
      3 * disjointWitnessMax (activeBadSets st A B x) (openSubfamily st)
        (fun S ↦ ∏ e ∈ openSubfamily st S, bernoulliCoord (Sum.inl e) z) := by
  classical
  set O_ABx := linkEdgesBetween st.openEdges A B x
  set Γ := gammaFromCoin st z
  have hΓ_sub : Γ ⊆ st.openEdges := gammaFromCoin_subset st z
  rw [stepRemoved_def, coinToNextState_lastGamma, inter_eq_left.mpr hΓ_sub]
  set D := selectDisjoint (badSets st.kept Γ)
  let D' := D.filter fun S ↦ (O_ABx ∩ S).Nonempty
  have hbiU_eq : O_ABx ∩ D.biUnion id = D'.biUnion (fun S ↦ O_ABx ∩ S) := by
    ext e
    simp only [mem_inter, mem_biUnion, id_eq, D', mem_filter]
    constructor
    · rintro ⟨heO, S, hSD, heS⟩
      exact ⟨S, ⟨hSD, ⟨e, mem_inter.mpr ⟨heO, heS⟩⟩⟩, heO, heS⟩
    · rintro ⟨S, ⟨hSD, _⟩, heO, heS⟩
      exact ⟨heO, S, hSD, heS⟩
  have hcard3 : ∀ S ∈ D', #(O_ABx ∩ S) ≤ 3 := fun S hS ↦ by
    have hS_bad : S ∈ badSets st.kept Γ := selectDisjoint_subset _ (mem_filter.mp hS).1
    have hScard : #S ≤ 3 := by
      rcases (subset_and_card_of_mem_badSets hS_bad).2 with h2 | h3 <;> omega
    exact (card_le_card inter_subset_right).trans hScard
  have hle_3D' : #(O_ABx ∩ D.biUnion id) ≤ 3 * #D' := by
    rw [hbiU_eq]
    calc
      #(D'.biUnion fun S ↦ O_ABx ∩ S)
        ≤ ∑ S ∈ D', #(O_ABx ∩ S) := card_biUnion_le
      _ ≤ ∑ _S ∈ D', 3 := Finset.sum_le_sum hcard3
      _ = 3 * #D' := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hD'_sub : D' ⊆ activeBadSets st A B x := fun S hS ↦ by
    rcases mem_filter.mp hS with ⟨hSD, hne⟩
    exact mem_activeBadSets_iff.mpr
      ⟨badSets_mono_right st.kept hΓ_sub (selectDisjoint_subset _ hSD), hne⟩
  have hD'_disj : (D' : Set (Finset (Finset (Fin N)))).PairwiseDisjoint (openSubfamily st) := by
    intro S₁ hS₁ S₂ hS₂ hne
    have hdisj := pairwiseDisjoint_selectDisjoint (badSets st.kept Γ)
      (mem_filter.mp hS₁).1 (mem_filter.mp hS₂).1 hne
    exact disjoint_left.mpr fun e he1 he2 ↦
      disjoint_left.mp hdisj (mem_openSubfamily_iff.mp he1) (mem_openSubfamily_iff.mp he2)
  have hD'_act : ∀ S ∈ D', (∏ e ∈ openSubfamily st S, bernoulliCoord (Sum.inl e) z) = 1 :=
    fun S hS ↦ by
      have hS_Γ : S ⊆ Γ :=
        (subset_and_card_of_mem_badSets (selectDisjoint_subset _ (mem_filter.mp hS).1)).1
      refine Finset.prod_eq_one fun e he ↦ ?_
      have hz_true : z (Sum.inl e) = true :=
        (mem_gammaFromCoin_coe z e).mp (hS_Γ (mem_openSubfamily_iff.mp he))
      simp [bernoulliCoord_apply, hz_true]
  exact hle_3D'.trans (Nat.mul_le_mul_left 3 (card_le_disjointWitnessMax hD'_sub hD'_disj hD'_act))

private lemma erase_triple_first {α : Type*} [DecidableEq α] {x y z : α}
    (hxy : x ≠ y) (hxz : x ≠ z) : ({x, y, z} : Finset α).erase x = {y, z} := by
  ext w; simp only [mem_erase, mem_insert, mem_singleton]
  exact ⟨fun h ↦ h.2.resolve_left h.1,
    fun h ↦ ⟨by rcases h with rfl | rfl <;> [exact hxy.symm; exact hxz.symm], Or.inr h⟩⟩

private lemma triple_set_eq_swap23 {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {a, c, b} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

private lemma badTriple_mem_triple_image {N : ℕ} {st : NibbleState N} {x₀ u₀ v₀ : Fin N}
    (hxuv3 : #({x₀, u₀, v₀} : Finset (Fin N)) = 3)
    {S : Finset (Finset (Fin N))}
    (hS : S ∈ (badTriples st.openEdges).filter
      (fun S ↦ ({x₀, u₀, v₀} : Finset (Fin N)) ∈ S)) :
    S ∈ (setR st x₀ u₀ v₀).image (fun d ↦ ({{x₀, u₀, v₀}, tripleEdge x₀ u₀ d,
        tripleEdge x₀ v₀ d} : Finset (Finset (Fin N)))) ∪
      (setR st u₀ x₀ v₀).image (fun d ↦ ({{x₀, u₀, v₀}, tripleEdge u₀ x₀ d,
        tripleEdge u₀ v₀ d} : Finset (Finset (Fin N)))) ∪
      (setR st v₀ x₀ u₀).image (fun d ↦ ({{x₀, u₀, v₀}, tripleEdge v₀ x₀ d,
        tripleEdge v₀ u₀ d} : Finset (Finset (Fin N)))) := by
  rcases mem_filter.mp hS with ⟨hS_bt, hf₀_in⟩
  rcases mem_badTriples_iff.mp hS_bt with ⟨e₁, he₁, e₂, he₂, e₃, he₃, htr, rfl⟩
  have hex : ∃ f₁ ∈ st.openEdges, ∃ f₂ ∈ st.openEdges,
      IsK4MinusTriple {x₀, u₀, v₀} f₁ f₂ ∧
      ({e₁, e₂, e₃} : Finset (Finset (Fin N))) = {{x₀, u₀, v₀}, f₁, f₂} := by
    simp only [mem_insert, mem_singleton] at hf₀_in
    rcases hf₀_in with rfl | rfl | rfl
    · exact ⟨e₂, he₂, e₃, he₃, htr, rfl⟩
    · exact ⟨e₁, he₁, e₃, he₃, htr.comm12, by
        ext t; simp only [mem_insert, mem_singleton]; grind⟩
    · exact ⟨e₂, he₂, e₁, he₁, htr.comm13, by
        ext t; simp only [mem_insert, mem_singleton]; grind⟩
  rcases hex with ⟨f₁, hf₁, f₂, hf₂, htr', hS_eq⟩
  obtain ⟨a, b, c, d, hab, hac, had, _hbc, hbd, hcd, hf0_abc, rfl, rfl⟩ :=
    isK4MinusTriple_iff_exists_vertices.mp htr'
  have ha_mem : a ∈ ({x₀, u₀, v₀} : Finset (Fin N)) := by
    rw [hf0_abc]; exact mem_insert_self a _
  have hd_not : d ∉ ({x₀, u₀, v₀} : Finset (Fin N)) := by
    rw [hf0_abc]
    simp only [mem_insert, mem_singleton, Ne.symm had, Ne.symm hbd, Ne.symm hcd, or_self,
      not_false_eq_true]
  have hcase : ∀ (r p q : Fin N), r = a → ({x₀, u₀, v₀} : Finset (Fin N)) = {r, p, q} →
      ({e₁, e₂, e₃} : Finset (Finset (Fin N))) ∈
        (setR st r p q).image (fun z ↦
          ({{x₀, u₀, v₀}, tripleEdge r p z, tripleEdge r q z} : Finset (Finset (Fin N)))) := by
    intro r p q hr heq_rpq
    subst hr
    have hcr : #(tripleEdge r p q) = 3 := by rw [tripleEdge_def, ← heq_rpq]; exact hxuv3
    rcases card_tripleEdge_eq_three_iff.mp hcr with ⟨hrp, hrq, _⟩
    have hbc_eq : ({b, c} : Finset (Fin N)) = {p, q} := by
      have h_er := congrArg (fun s ↦ s.erase r) (hf0_abc.symm.trans heq_rpq)
      rwa [erase_triple_first hab hac, erase_triple_first hrp hrq] at h_er
    have hb_pq : b ∈ ({p, q} : Finset (Fin N)) := hbc_eq ▸ mem_insert_self b _
    have hc_pq : c ∈ ({p, q} : Finset (Fin N)) :=
      hbc_eq ▸ mem_insert_of_mem (mem_singleton_self c)
    simp only [mem_insert, mem_singleton] at hb_pq hc_pq
    have hpair : (b = p ∧ c = q) ∨ (b = q ∧ c = p) := by
      rcases hb_pq with rfl | rfl <;> rcases hc_pq with rfl | rfl <;> grind
    have hd_not_rpq : d ∉ ({p, q, r} : Finset (Fin N)) := fun hm ↦
      hd_not (heq_rpq ▸ by simp only [mem_insert, mem_singleton] at hm ⊢; grind)
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact mem_image.mpr ⟨d, mem_setR_iff.mpr ⟨hd_not_rpq, hf₁, hf₂⟩, hS_eq.symm⟩
    · refine mem_image.mpr ⟨d, mem_setR_iff.mpr ⟨hd_not_rpq, hf₂, hf₁⟩, ?_⟩
      rw [hS_eq, tripleEdge_def, tripleEdge_def, triple_set_eq_swap23]
  simp only [mem_union, mem_insert, mem_singleton] at ha_mem ⊢
  rcases ha_mem with hax | hau | hav
  · exact Or.inl (Or.inl (hcase x₀ u₀ v₀ hax.symm rfl))
  · exact Or.inl (Or.inr (hcase u₀ x₀ v₀ hau.symm (tripleEdge_comm12 x₀ u₀ v₀)))
  · exact Or.inr (hcase v₀ x₀ u₀ hav.symm
      ((tripleEdge_rotate x₀ u₀ v₀).trans (tripleEdge_rotate u₀ v₀ x₀)))

private lemma card_badTriples_containing_le {N i : ℕ} {st : NibbleState N}
    (hst : IsValidState N st) (hP : eventP N i st) {f₀ : Finset (Fin N)}
    (hf₀ : f₀ ∈ st.openEdges) :
    (#((badTriples st.openEdges).filter (fun S ↦ f₀ ∈ S)) : ℝ) ≤
      3 * (qTraj N i) ^ 2 * (N : ℝ) := by
  have hf₀3 : #f₀ = 3 := mem_allTriples_iff.mp (hst.openEdges_subset hf₀)
  obtain ⟨x₀, u₀, v₀, _, _, _, rfl⟩ := card_eq_three.mp hf₀3
  have hsub : (badTriples st.openEdges).filter
      (fun S ↦ ({x₀, u₀, v₀} : Finset (Fin N)) ∈ S) ⊆
      (setR st x₀ u₀ v₀).image (fun d ↦ ({{x₀, u₀, v₀}, tripleEdge x₀ u₀ d,
        tripleEdge x₀ v₀ d} : Finset (Finset (Fin N)))) ∪
      (setR st u₀ x₀ v₀).image (fun d ↦ ({{x₀, u₀, v₀}, tripleEdge u₀ x₀ d,
        tripleEdge u₀ v₀ d} : Finset (Finset (Fin N)))) ∪
      (setR st v₀ x₀ u₀).image (fun d ↦ ({{x₀, u₀, v₀}, tripleEdge v₀ x₀ d,
        tripleEdge v₀ u₀ d} : Finset (Finset (Fin N)))) :=
    fun _ hS ↦ badTriple_mem_triple_image hf₀3 hS
  have hcard_U : #((badTriples st.openEdges).filter
        (fun S ↦ ({x₀, u₀, v₀} : Finset (Fin N)) ∈ S)) ≤
      #(setR st x₀ u₀ v₀) + #(setR st u₀ x₀ v₀) + #(setR st v₀ x₀ u₀) :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) card_image_le))
  have hR1 := ((eventP_def N i st ▸ hP) x₀ u₀ v₀ (by rw [tripleEdge_def]; exact hf₀3)).1
  have hR2 := ((eventP_def N i st ▸ hP) u₀ x₀ v₀
    (by rw [tripleEdge_comm12, tripleEdge_def]; exact hf₀3)).1
  have hR3 := ((eventP_def N i st ▸ hP) v₀ x₀ u₀
    (by rw [tripleEdge_rotate, tripleEdge_def]; exact hf₀3)).1
  have hcast : (#((badTriples st.openEdges).filter
        (fun S ↦ ({x₀, u₀, v₀} : Finset (Fin N)) ∈ S)) : ℝ) ≤
      (#(setR st x₀ u₀ v₀) : ℝ) + (#(setR st u₀ x₀ v₀) : ℝ) + (#(setR st v₀ x₀ u₀) : ℝ) := by
    exact_mod_cast hcard_U
  linarith

/-- Expected active bad-set count: under `eventG δ β n N i st`, the expected number of active
bad edge sets in `activeBadSets st A B x` is at most `10 σ p q_i n^2`. -/
theorem integral_sum_activeBadSets_le {δ β : ℝ} {n N i : ℕ} (hN : 6 ≤ N)
    {st : NibbleState N} (hG : eventG δ β n N i st)
    {A B : Finset (Fin N)} {x : Fin N}
    (hAB : Disjoint A B) (hA : #A = n) (hB : #B = n) (hx : x ∉ A ∪ B) :
    ∫ z, (∑ S ∈ activeBadSets st A B x,
          ∏ e ∈ openSubfamily st S, bernoulliCoord (Sum.inl e) z)
        ∂(stepCoinMeasure N i st) ≤
      10 * sigmaParam N * probParam N * qTraj N i * (n : ℝ) ^ 2 := by
  classical
  rcases (eventG_def δ β n N i st ▸ hG) with ⟨hst, _, hP, _, _, _, hQ⟩
  set O_ABx := linkEdgesBetween st.openEdges A B x
  have hO_sub : O_ABx ⊆ st.openEdges := linkEdgesBetween_subset _ _ _ _
  have hO_card : (#O_ABx : ℝ) ≤ qTraj N i * (n : ℝ) ^ 2 :=
    ((eventQ_def δ n N (stepCount β N) i st ▸ hQ) A B x hAB hA hB hx).2
  have hN3 : 3 ≤ N := by omega
  have hterm_int : ∀ S ∈ activeBadSets st A B x,
      ∫ z, (∏ e ∈ openSubfamily st S, bernoulliCoord (Sum.inl e) z)
        ∂(stepCoinMeasure N i st) = (probParam N) ^ #S := fun S hS ↦ by
    have hS_sub := (subset_and_card_of_mem_badSets (mem_activeBadSets_iff.mp hS).1).1
    let emb_inl : ↥st.openEdges ↪ ↥st.openEdges ⊕ ↥st.openEdges := ⟨Sum.inl, Sum.inl_injective⟩
    have hpm : ∀ z : StepCoin st, (∏ e ∈ openSubfamily st S, bernoulliCoord (Sum.inl e) z) =
        ∏ j ∈ (openSubfamily st S).map emb_inl, bernoulliCoord j z := fun z ↦
      (Finset.prod_map (openSubfamily st S) emb_inl (fun j ↦ bernoulliCoord j z)).symm
    simp_rw [hpm, stepCoinMeasure_def]
    rw [integral_prod_bernoulliCoord, Finset.prod_map]
    simp only [emb_inl, Function.Embedding.coeFn_mk]
    rw [Finset.prod_congr rfl fun e _ ↦ coe_stepCoinParam_inl hN3 i st e,
      Finset.prod_const, card_openSubfamily_eq st hS_sub]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite, Finset.sum_congr rfl hterm_int]
  let J2 := (badPairs st.kept st.openEdges).filter fun S ↦ (O_ABx ∩ S).Nonempty
  let J3 := (badTriples st.openEdges).filter fun S ↦ (O_ABx ∩ S).Nonempty
  have hJ_union : activeBadSets st A B x = J2 ∪ J3 := by
    ext S; simp only [mem_activeBadSets_iff, badSets_def, J2, J3, mem_union, mem_filter]; tauto
  have hsplit_sum : (∑ S ∈ activeBadSets st A B x, (probParam N) ^ #S) ≤
      (#J2 : ℝ) * (probParam N) ^ 2 + (#J3 : ℝ) * (probParam N) ^ 3 := by
    rw [hJ_union]
    have hnn_inter : 0 ≤ ∑ S ∈ J2 ∩ J3, (probParam N) ^ #S :=
      Finset.sum_nonneg fun S _ ↦ pow_nonneg (probParam_nonneg N) #S
    have h1 := Finset.sum_union_inter (s₁ := J2) (s₂ := J3) (f := fun S ↦ (probParam N) ^ #S)
    have h2 : (∑ S ∈ J2, (probParam N) ^ #S) = (#J2 : ℝ) * (probParam N) ^ 2 := by
      rw [Finset.sum_congr rfl fun S hS ↦ by
        rw [(subset_and_card_of_mem_badPairs (mem_filter.mp hS).1).2],
        Finset.sum_const, nsmul_eq_mul]
    have h3 : (∑ S ∈ J3, (probParam N) ^ #S) = (#J3 : ℝ) * (probParam N) ^ 3 := by
      rw [Finset.sum_congr rfl fun S hS ↦ by
        rw [(subset_and_card_of_mem_badTriples (mem_filter.mp hS).1).2],
        Finset.sum_const, nsmul_eq_mul]
    linarith
  have hJ2_card : (#J2 : ℝ) ≤ (#O_ABx : ℝ) * (6 * qTraj N i * piTraj N i * Real.sqrt (N : ℝ)) := by
    have hsub2 : J2 ⊆ O_ABx.biUnion fun f₀ ↦
        (sHat st.picked st.openEdges f₀).image fun f₁ ↦ ({f₀, f₁} : Finset (Finset (Fin N))) := by
      intro S hS
      rcases mem_filter.mp hS with ⟨hbp, f₀, hf₀⟩
      rcases mem_inter.mp hf₀ with ⟨hf₀O, hf₀S⟩
      rcases mem_badPairs_iff.mp hbp with ⟨e, he, f, hf, ⟨g, hg, htr⟩, rfl⟩
      have hgP := hst.kept_subset_picked hg
      rcases mem_insert.mp hf₀S with rfl | hf₀f
      · exact mem_biUnion.mpr ⟨f₀, hf₀O, mem_image.mpr ⟨f, mem_sHat_iff.mpr ⟨hf, g, hgP, htr⟩, rfl⟩⟩
      · rcases mem_singleton.mp hf₀f with rfl
        exact mem_biUnion.mpr ⟨f₀, hf₀O, mem_image.mpr
          ⟨e, mem_sHat_iff.mpr ⟨he, g, hgP, htr.comm12⟩, by ext; simp; tauto⟩⟩
    have hreal : (#J2 : ℝ) ≤ ∑ f₀ ∈ O_ABx, (#(sHat st.picked st.openEdges f₀) : ℝ) := by
      exact_mod_cast (card_le_card hsub2).trans
        (card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ card_image_le))
    refine hreal.trans ((Finset.sum_le_sum fun f₀ hf₀ ↦
      card_sHat_le hst hP (hO_sub hf₀)).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
  have hJ3_card : (#J3 : ℝ) ≤ (#O_ABx : ℝ) * (3 * (qTraj N i) ^ 2 * (N : ℝ)) := by
    have hsub3 : J3 ⊆ O_ABx.biUnion fun f₀ ↦
        (badTriples st.openEdges).filter (fun S ↦ f₀ ∈ S) := fun S hS ↦ by
      rcases mem_filter.mp hS with ⟨hbt, f₀, hf₀⟩
      exact mem_biUnion.mpr ⟨f₀, (mem_inter.mp hf₀).1, mem_filter.mpr ⟨hbt, (mem_inter.mp hf₀).2⟩⟩
    have hreal : (#J3 : ℝ) ≤
        ∑ f₀ ∈ O_ABx, (#((badTriples st.openEdges).filter (fun S ↦ f₀ ∈ S)) : ℝ) := by
      exact_mod_cast (card_le_card hsub3).trans card_biUnion_le
    refine hreal.trans ((Finset.sum_le_sum fun f₀ hf₀ ↦
      card_badTriples_containing_le hst hP (hO_sub hf₀)).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul]))
  have hσpqn_nn : 0 ≤ sigmaParam N * probParam N * (qTraj N i * (n : ℝ) ^ 2) :=
    mul_nonneg (mul_nonneg (sigmaParam_nonneg N) (probParam_nonneg N))
      (mul_nonneg (qTraj_nonneg N i) (sq_nonneg _))
  have hp2 : (#J2 : ℝ) * (probParam N) ^ 2 ≤
      6 * sigmaParam N * probParam N * qTraj N i * (n : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hJ2_card (sq_nonneg (probParam N))
    have h2 : (#O_ABx : ℝ) * (6 * qTraj N i * piTraj N i * Real.sqrt (N : ℝ)) * (probParam N) ^ 2 =
        6 * (probParam N * Real.sqrt (N : ℝ)) * probParam N * (#O_ABx : ℝ) *
          (qTraj N i * piTraj N i) := by ring
    rw [h2, probParam_mul_sqrt (by omega)] at h1
    have h3 := mul_le_mul
      (mul_le_mul_of_nonneg_left hO_card
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (sigmaParam_nonneg N))
          (probParam_nonneg N)))
      (qTraj_mul_piTraj_le_one hN i) (mul_nonneg (qTraj_nonneg N i) (piTraj_nonneg N i))
      (by linarith [hσpqn_nn])
    linarith
  have hp3 : (#J3 : ℝ) * (probParam N) ^ 3 ≤
      3 * sigmaParam N * probParam N * qTraj N i * (n : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hJ3_card (pow_nonneg (probParam_nonneg N) 3)
    have h2 : (#O_ABx : ℝ) * (3 * (qTraj N i) ^ 2 * (N : ℝ)) * (probParam N) ^ 3 =
        3 * (probParam N * Real.sqrt (N : ℝ)) * probParam N * (#O_ABx : ℝ) *
          ((probParam N * Real.sqrt (N : ℝ)) * (qTraj N i) ^ 2) := by
      conv_lhs => rw [← Real.mul_self_sqrt (Nat.cast_nonneg N)]
      ring
    rw [h2, probParam_mul_sqrt (by omega)] at h1
    have hσq_le : sigmaParam N * (qTraj N i) ^ 2 ≤ 1 := by
      have hq2 : (qTraj N i) ^ 2 ≤ 1 := pow_le_one₀ (qTraj_nonneg N i) (qTraj_le_one N i)
      nlinarith [sigmaParam_nonneg N, sigmaParam_lt_one hN3, sq_nonneg (qTraj N i)]
    have h3 := mul_le_mul
      (mul_le_mul_of_nonneg_left hO_card
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (sigmaParam_nonneg N))
          (probParam_nonneg N)))
      hσq_le (mul_nonneg (sigmaParam_nonneg N) (sq_nonneg _)) (by linarith [hσpqn_nn])
    linarith
  linarith [show sigmaParam N * probParam N * qTraj N i * (n : ℝ) ^ 2 =
      sigmaParam N * probParam N * (qTraj N i * (n : ℝ) ^ 2) by ring]

/-- Multi-step MGF concentration for `totalRemoved`: for `δ ∈ (0, 1]`, once `N` is sufficiently
large, for any disjoint `n`-subsets `A, B ⊆ Fin N` and `x ∉ A ∪ B`,
`ℙ(Y(A, B, x) ≥ δ^2 μ^- / 9 ∧ 𝒢_{≤ I}) ≤ exp(-(δ^2 / 108) log(log N) μ^-)`. -/
theorem measureReal_totalRemoved_ge_and_goodUpTo_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (β : ℝ) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ (n : ℕ) {A B : Finset (Fin N)} {x : Fin N},
      Disjoint A B → #A = n → #B = n → x ∉ A ∪ B →
      (nibbleMeasure N (stepCount β N)).real
        {traj | δ ^ 2 * muMinus δ β N n / 9 ≤ totalRemoved traj A B x ∧
          goodUpTo δ β n N (stepCount β N) traj} ≤
        Real.exp (-(δ ^ 2 / 108) * Real.log (Real.log (N : ℝ)) * muMinus δ β N n) := by
  set L_thr : ℝ := max 3 (2160 / δ ^ 2)
  refine ⟨Nat.ceil (Real.exp L_thr) + 6, fun N hN n {A B x} hAB hA hB hx ↦ ?_⟩
  classical
  have hN6 : 6 ≤ N := by omega
  have hL_ge : L_thr ≤ Real.log (N : ℝ) := log_ge_of_ceil_exp (C := L_thr) (by omega)
  set L := Real.log (N : ℝ)
  have hL3 : 3 ≤ L := (le_max_left _ _).trans hL_ge
  have hL_δ : 2160 / δ ^ 2 ≤ L := (le_max_right _ _).trans hL_ge
  have hlogL_ge1 : 1 ≤ Real.log L := by
    simpa using Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans hL3)
  set I := stepCount β N
  set θ := (1 / 2) * Real.log L
  have hθ_nn : 0 ≤ θ := by dsimp only [θ]; linarith
  have hexp_θ : Real.exp θ = Real.sqrt L := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith)]; dsimp only [θ]; congr 1; ring
  let W : Fin I → NibbleState N → NibbleState N → ℝ := fun i st st' ↦
    if eventG δ β n N i.1 st then (θ / 3) * (stepRemoved st st'.lastGamma A B x : ℝ) else 0
  let c : Fin I → ℝ := fun i ↦
    Real.exp (10 * sigmaParam N * probParam N * qTraj N i.1 * (n : ℝ) ^ 2 * (Real.exp θ - 1))
  have hstep : ∀ (i : Fin I) (st : NibbleState N), IsValidState N st →
      ∫ z, Real.exp (W i st (coinToNextState st z)) ∂(stepCoinMeasure N i.1 st) ≤ c i := by
    intro i st _
    by_cases hG : eventG δ β n N i.1 st
    · simp only [W, hG, ↓reduceIte, c]
      let ξ_open : ↥st.openEdges → StepCoin st → ℝ := fun e z ↦ bernoulliCoord (Sum.inl e) z
      have hindep : iIndepFun ξ_open (stepCoinMeasure N i.1 st) :=
        (iIndepFun_stepCoinCoord N i.1 st).precomp Sum.inl_injective
      have hmgf := (mgf_disjointWitnessMax_le_exp hindep (activeBadSets st A B x)
        (openSubfamily st) (fun _ ↦ Measurable.of_discrete.aemeasurable)
        (fun e ↦ Filter.Eventually.of_forall fun z ↦ bernoulliCoord_eq_zero_or_one (Sum.inl e) z)
        (integral_sum_activeBadSets_le hN6 hG hAB hA hB hx) hθ_nn).2
      refine (integral_mono Integrable.of_finite Integrable.of_finite fun z ↦ ?_).trans hmgf
      refine Real.exp_le_exp.mpr ?_
      have hwit : (stepRemoved st (coinToNextState st z).lastGamma A B x : ℝ) ≤
          3 * (disjointWitnessMax (activeBadSets st A B x) (openSubfamily st)
            (fun S ↦ ∏ e ∈ openSubfamily st S, ξ_open e z) : ℝ) := by
        exact_mod_cast stepRemoved_le_three_mul_disjointWitnessMax st A B x z
      linarith [mul_le_mul_of_nonneg_left hwit (by positivity : 0 ≤ θ / 3)]
    · simp only [W, hG, ↓reduceIte, Real.exp_zero, integral_const, probReal_univ, one_smul, c]
      exact Real.one_le_exp (mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sigmaParam_nonneg N))
          (probParam_nonneg N)) (qTraj_nonneg N i.1)) (sq_nonneg _))
        (sub_nonneg.mpr (Real.one_le_exp hθ_nn)))
  have hprod : (∏ i : Fin I, c i) =
      Real.exp (10 * sigmaParam N * (Real.exp θ - 1) * muPlus β N n) := by
    dsimp only [c]; rw [← Real.exp_sum]; congr 1
    have hsum_I : (∑ i : Fin I, 10 * sigmaParam N * probParam N * qTraj N i.1 *
          (n : ℝ) ^ 2 * (Real.exp θ - 1)) =
        10 * sigmaParam N * (Real.exp θ - 1) *
          (probParam N * ∑ i : Fin I, qTraj N i.1 * (n : ℝ) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_I, Fin.sum_univ_eq_sum_range (fun j ↦ qTraj N j * (n : ℝ) ^ 2) I, ← muPlus_def]
  have hmarkov := measureReal_le_exp_neg_mul_prod_of_sum_step_ge W c hstep
    (S := {traj | δ ^ 2 * muMinus δ β N n / 9 ≤ totalRemoved traj A B x ∧
      goodUpTo δ β n N I traj})
    (B := (θ / 3) * (δ ^ 2 * muMinus δ β N n / 9)) fun traj ⟨hY, hgood⟩ ↦ by
      have hW_eq : (∑ i : Fin I, W i (traj i.castSucc) (traj i.succ)) =
          (θ / 3) * totalRemoved traj A B x := by
        rw [totalRemoved_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hG : eventG δ β n N i.1 (traj i.castSucc) :=
          (goodUpTo_def δ β n N I traj ▸ hgood) i.castSucc (Nat.le_of_lt i.2)
        simp [W, hG]
      exact hW_eq ▸ mul_le_mul_of_nonneg_left hY (by positivity)
  rw [hprod, ← Real.exp_add] at hmarkov
  refine hmarkov.trans (Real.exp_le_exp.mpr ?_)
  have hmu_le : muPlus β N n ≤ 2 * muMinus δ β N n := by
    linarith [half_mul_muPlus_le_muMinus hδ0.le hδ1 β (N := N) (by omega) n]
  have hmu_nn : 0 ≤ muMinus δ β N n := muMinus_nonneg hδ0.le hδ1 β (N := N) (by omega) n
  have hsqrt_L_le : Real.sqrt L ≤ L := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have h20σ : 20 * sigmaParam N * (Real.exp θ - 1) ≤ (δ ^ 2 / 108) * Real.log L := by
    have h2 : 20 * sigmaParam N * (Real.exp θ - 1) ≤ 20 / L := by
      calc
        20 * sigmaParam N * (Real.exp θ - 1) ≤ 20 * (1 / L ^ 2) * L := by
          rw [← sigmaParam_def]
          exact mul_le_mul_of_nonneg_left (by linarith [hexp_θ, hsqrt_L_le])
            (mul_nonneg (by norm_num) (sigmaParam_nonneg N))
        _ = 20 / L := by field_simp [(by linarith : L ≠ 0)]
    have h3 : 20 / L ≤ δ ^ 2 / 108 := by
      have hmul := (div_le_iff₀ (sq_pos_of_pos hδ0)).mp hL_δ
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    exact h2.trans (h3.trans (le_mul_of_one_le_right (by positivity) hlogL_ge1))
  have hnn10 : 0 ≤ 10 * sigmaParam N * (Real.exp θ - 1) :=
    mul_nonneg (mul_nonneg (by norm_num) (sigmaParam_nonneg N))
      (sub_nonneg.mpr (Real.one_le_exp hθ_nn))
  have hterm_up : 10 * sigmaParam N * (Real.exp θ - 1) * muPlus β N n ≤
      (δ ^ 2 / 108) * Real.log L * muMinus δ β N n :=
    (by linarith [mul_le_mul_of_nonneg_left hmu_le hnn10] :
      10 * sigmaParam N * (Real.exp θ - 1) * muPlus β N n ≤
        20 * sigmaParam N * (Real.exp θ - 1) * muMinus δ β N n).trans
      (mul_le_mul_of_nonneg_right h20σ hmu_nn)
  have hB_eq : -((θ / 3) * (δ ^ 2 * muMinus δ β N n / 9)) =
      -(δ ^ 2 / 54) * Real.log L * muMinus δ β N n := by dsimp only [θ]; ring
  linarith

/-- Union bound for `totalRemoved`: for every `C_min > 0`, `δ ∈ (0, 1]`, and `β > 0`, the extra
`log(log N)` factor in `measureReal_totalRemoved_ge_and_goodUpTo_le` dominates the `N^{2 n + 1}`
union bound over all disjoint `n`-subsets `A, B` and `x ∉ A ∪ B`. -/
theorem measureReal_exists_totalRemoved_ge_and_goodUpTo_le_rpow {δ β C_min : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ : 0 < β) (hC : 0 < C_min) (K : ℕ) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃n : ℕ⦄,
      C_min * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      (nibbleMeasure N (stepCount β N)).real
        {traj | (∃ A B : Finset (Fin N), ∃ x : Fin N,
            Disjoint A B ∧ #A = n ∧ #B = n ∧ x ∉ A ∪ B ∧
            δ ^ 2 * muMinus δ β N n / 9 ≤ totalRemoved traj A B x) ∧
          goodUpTo δ β n N (stepCount β N) traj} ≤
        (N : ℝ) ^ (-(K : ℝ)) := by
  obtain ⟨N₁, hN₁⟩ := measureReal_totalRemoved_ge_and_goodUpTo_le hδ0 hδ1 β
  obtain ⟨N₂, hN₂⟩ := piTraj_stepCount_sub_sigmaParam_div_sqrt_bounds hβ
    (η := 1 / 2) (by norm_num)
  set M_ll : ℝ := max 2 (4000 / (δ ^ 2 * Real.sqrt β * C_min))
  set X_K : ℝ := (((K : ℝ) + 2) / C_min) ^ 2
  refine ⟨max (max N₁ N₂) (Nat.ceil (max X_K (Real.exp (Real.exp M_ll))) + 3),
    fun N hN n hn ↦ ?_⟩
  have hN1 : N₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN2 : N₂ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN_rhs : Nat.ceil (max X_K (Real.exp (Real.exp M_ll))) + 3 ≤ N :=
    (le_max_right _ _).trans hN
  have hN3 : 3 ≤ N := by omega
  have hmax_le : max X_K (Real.exp (Real.exp M_ll)) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega :
      Nat.ceil (max X_K (Real.exp (Real.exp M_ll))) ≤ N))
  obtain ⟨hn1, hnK, hmu_plus_lo⟩ := muPlus_and_nat_bounds_of_sqrt_mul_log_le hβ hC K hN3
    ((le_max_left _ _).trans hmax_le) (hN₂ hN2).1 hn
  set L := Real.log (N : ℝ)
  have hL_exp : Real.exp M_ll ≤ L := by
    simpa [L] using Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hmax_le)
  have hM_ge2 : 2 ≤ M_ll := le_max_left _ _
  have hL_nn : 0 ≤ L := (Real.exp_pos M_ll).le.trans hL_exp
  have hlogL_ge : M_ll ≤ Real.log L := by simpa using Real.log_le_log (Real.exp_pos M_ll) hL_exp
  have hs3_lt2 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hmu_minus_lo : (C_min * Real.sqrt β / 8) * (n : ℝ) * L ≤ muMinus δ β N n := by
    have hden : C_min * Real.sqrt β / 4 ≤ C_min * Real.sqrt β / (2 * Real.sqrt 3) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hmp := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hden (Nat.cast_nonneg n)) hL_nn).trans hmu_plus_lo
    linarith [half_mul_muPlus_le_muMinus hδ0.le hδ1 β (N := N) (by omega) n]
  have hexp_dom : 4 * (n : ℝ) * L ≤ (δ ^ 2 / 108) * Real.log L * muMinus δ β N n := by
    have hprod_pos : 0 < δ ^ 2 * Real.sqrt β * C_min :=
      mul_pos (mul_pos (sq_pos_of_pos hδ0) (Real.sqrt_pos.mpr hβ)) hC
    have hmul_4000 : 4000 ≤ Real.log L * (δ ^ 2 * Real.sqrt β * C_min) :=
      (div_le_iff₀ hprod_pos).mp ((le_max_right _ _).trans hlogL_ge)
    have hcoef : 4 ≤ (δ ^ 2 / 108) * Real.log L * (C_min * Real.sqrt β / 8) := by
      rw [show (δ ^ 2 / 108) * Real.log L * (C_min * Real.sqrt β / 8) =
        Real.log L * (δ ^ 2 * Real.sqrt β * C_min) / 864 by ring, le_div_iff₀ (by norm_num)]
      linarith
    calc
      4 * (n : ℝ) * L
        ≤ ((δ ^ 2 / 108) * Real.log L * (C_min * Real.sqrt β / 8)) * ((n : ℝ) * L) := by
          rw [mul_assoc 4]
          exact mul_le_mul_of_nonneg_right hcoef (mul_nonneg (Nat.cast_nonneg n) hL_nn)
      _ = (δ ^ 2 / 108) * Real.log L * ((C_min * Real.sqrt β / 8) * (n : ℝ) * L) := by ring
      _ ≤ (δ ^ 2 / 108) * Real.log L * muMinus δ β N n :=
          mul_le_mul_of_nonneg_left hmu_minus_lo
            (mul_nonneg (by positivity) (by linarith [hM_ge2, hlogL_ge]))
  refine measureReal_exists_validLinkTriples_le_rpow hN3 hn1 hnK hexp_dom _ _
    fun {A B x} hAB hA hB hx ↦ ?_
  have h1 := hN₁ hN1 n hAB hA hB hx
  have hexp_eq : Real.exp (-(δ ^ 2 / 108) * Real.log L * muMinus δ β N n) =
      Real.exp (-((δ ^ 2 / 108) * Real.log L * muMinus δ β N n)) := by congr 1; ring
  linarith [hexp_eq, (Real.exp_pos (-((δ ^ 2 / 108) * Real.log L * muMinus δ β N n))).le]

end TotalRemovedConcentration

/-! ### 4. Second Half of Lemma 5: Bound on `¬ eventT ∧ goodUpTo` -/

section TerminalEventBound

/-- Terminal failure probability bound: for `δ ∈ (0, 1]`, `β ∈ (0, β_0]`,
`C_min > 550 / (δ^2 √β)`, and any polynomial exponent `K : ℕ`, once `N` is sufficiently large,
for every `n : ℕ` with `n ≥ C_min √(N log N)`, `ℙ(¬ 𝒯 ∧ 𝒢_{≤ I}) ≤ N^{-K}`. -/
theorem measureReal_not_eventT_and_goodUpTo_le_rpow {δ β C_min : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ betaZero)
    (hC : 550 / (δ ^ 2 * Real.sqrt β) < C_min) (K : ℕ) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃n : ℕ⦄,
      C_min * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      (nibbleMeasure N (stepCount β N)).real
        {traj | ¬ eventT δ β n N (traj (Fin.last (stepCount β N))) ∧
          goodUpTo δ β n N (stepCount β N) traj} ≤
        (N : ℝ) ^ (-(K : ℝ)) := by
  have hprod_pos : 0 < δ ^ 2 * Real.sqrt β :=
    mul_pos (sq_pos_of_pos hδ0) (Real.sqrt_pos.mpr hβ0)
  have hsqrt_le : Real.sqrt β ≤ 1 :=
    Real.sqrt_le_one.mpr (hβ1.trans (by rw [betaZero_def]; norm_num))
  have hprod_le : δ ^ 2 * Real.sqrt β ≤ 1 := by nlinarith [sq_nonneg δ, Real.sqrt_nonneg β]
  have hC550 : 550 < C_min := (le_div_self (by norm_num) hprod_pos hprod_le).trans_lt hC
  have hs3_lt2 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hC_added : 144 * Real.sqrt 3 / (δ ^ 2 * Real.sqrt β) < C_min :=
    (div_lt_div_of_pos_right (by linarith) hprod_pos).trans hC
  obtain ⟨N_det, hN_det⟩ := eventT_of_forall_totalAdded_and_totalRemoved hδ0 hδ1 hβ0
  obtain ⟨N_X, hN_X⟩ := measureReal_exists_totalAdded_notMem_Icc_and_goodUpTo_le_rpow
    hδ0 hδ1 hβ0 hC_added (K + 1)
  obtain ⟨N_Y, hN_Y⟩ := measureReal_exists_totalRemoved_ge_and_goodUpTo_le_rpow
    hδ0 hδ1 hβ0 (by linarith : 0 < C_min) (K + 1)
  refine ⟨max (max N_det N_X) (max N_Y 2), fun N hN n hn ↦ ?_⟩
  have hN_d : N_det ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN_x : N_X ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN_y : N_Y ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN2 : 2 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  set I := stepCount β N
  let E_inval : Set (Fin (I + 1) → NibbleState N) := {traj | ¬ IsValidTrajectory N I traj}
  let E_X : Set (Fin (I + 1) → NibbleState N) :=
    {traj | (∃ A B : Finset (Fin N), ∃ x : Fin N, Disjoint A B ∧ #A = n ∧ #B = n ∧ x ∉ A ∪ B ∧
        totalAdded traj A B x ∉
          Set.Icc ((1 - δ / 2) * muMinus δ β N n) ((1 + δ / 2) * muPlus β N n)) ∧
      goodUpTo δ β n N I traj}
  let E_Y : Set (Fin (I + 1) → NibbleState N) :=
    {traj | (∃ A B : Finset (Fin N), ∃ x : Fin N, Disjoint A B ∧ #A = n ∧ #B = n ∧ x ∉ A ∪ B ∧
        δ ^ 2 * muMinus δ β N n / 9 ≤ totalRemoved traj A B x) ∧
      goodUpTo δ β n N I traj}
  have hsub : ({traj : Fin (I + 1) → NibbleState N |
        ¬ eventT δ β n N (traj (Fin.last I)) ∧ goodUpTo δ β n N I traj} : Set _) ⊆
      E_inval ∪ (E_X ∪ E_Y) := by
    rintro traj ⟨hnotT, hgood⟩
    by_cases hval : IsValidTrajectory N I traj
    · by_contra hnot_XY
      simp only [Set.mem_union, not_or] at hnot_XY
      rcases hnot_XY with ⟨_, hnotX, hnotY⟩
      refine hnotT (hN_det hN_d n hval fun A B x hAB hA hB hx ↦ ?_)
      have hX_mem : totalAdded traj A B x ∈
          Set.Icc ((1 - δ / 2) * muMinus δ β N n) ((1 + δ / 2) * muPlus β N n) := by
        by_contra hnX; exact hnotX ⟨⟨A, B, x, hAB, hA, hB, hx, hnX⟩, hgood⟩
      have hY_le : totalRemoved traj A B x ≤ δ ^ 2 * muMinus δ β N n / 9 := by
        by_contra hnY; exact hnotY ⟨⟨A, B, x, hAB, hA, hB, hx, (not_le.mp hnY).le⟩, hgood⟩
      exact ⟨hX_mem.1, hX_mem.2, hY_le⟩
    · exact Set.mem_union_left _ hval
  have hinval_zero : (nibbleMeasure N I).real E_inval = 0 := by
    rw [measureReal_def, ae_iff.mp (ae_isValidTrajectory_nibbleMeasure N I), ENNReal.toReal_zero]
  have hN_pos : 0 < (N : ℝ) := by positivity
  have hmeas_le : (nibbleMeasure N I).real
        {traj | ¬ eventT δ β n N (traj (Fin.last I)) ∧ goodUpTo δ β n N I traj} ≤
      (N : ℝ) ^ (-((K + 1 : ℕ) : ℝ)) + (N : ℝ) ^ (-((K + 1 : ℕ) : ℝ)) := by
    have h1 := measureReal_mono hsub (μ := nibbleMeasure N I)
    have h2 := measureReal_union_le E_inval (E_X ∪ E_Y) (μ := nibbleMeasure N I)
    have h3 := measureReal_union_le E_X E_Y (μ := nibbleMeasure N I)
    linarith [hinval_zero, hN_X hN_x hn, hN_Y hN_y hn]
  have hcast : -((K + 1 : ℕ) : ℝ) = -(K : ℝ) - 1 := by push_cast; ring
  have h2_le_N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  calc
    (nibbleMeasure N I).real
        {traj | ¬ eventT δ β n N (traj (Fin.last I)) ∧ goodUpTo δ β n N I traj}
      ≤ 2 * (N : ℝ) ^ (-(K : ℝ) - 1) := by rw [hcast] at hmeas_le; linarith
    _ ≤ (N : ℝ) * (N : ℝ) ^ (-(K : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right h2_le_N (Real.rpow_nonneg hN_pos.le _)
    _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(K : ℝ) - 1) := by rw [Real.rpow_one]
    _ = (N : ℝ) ^ (-(K : ℝ)) := by rw [← Real.rpow_add hN_pos]; congr 1; ring

end TerminalEventBound

end Papers.arxiv_2504_06076
