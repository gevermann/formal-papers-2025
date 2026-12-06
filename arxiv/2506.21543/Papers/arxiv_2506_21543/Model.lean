module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urmisha Chatterjee, Karissa Huang,
   Ritabrata Karmakar, B. R. Vinay Kumar, Gábor Lugosi, Nandan Malhotra, Anirban Mandal, Maruf
   Alam Tarafdar, "Detecting weighted hidden cliques", arXiv:2506.21543v2 (draft 2026-05-28),
   https://arxiv.org/abs/2506.21543. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Weighted Hidden Clique Model and Spectral Operator

This module formalizes the probabilistic model, binary hypothesis-testing framework, likelihood
ratio, and centered symmetric weight operator for detecting a weighted hidden clique in a complete
graph on `n` vertices.

Under the null hypothesis, the undirected edges `Edge n` carry independent identically distributed
real weights drawn from a measure `P` (`nullMeasure n P`). Under the alternative hypothesis, a
clique subset `S` of `k` vertices is chosen uniformly from `cliqueSubsets n k`, edges inside
`cliqueEdges S` carry weights from `Q` while the remaining edges carry weights from `P`
(`plantedMeasureGiven P Q S`), and the mixture is `altMeasure n k P Q`.

## Main declarations

- **Edges and clique subsets**:
  `Edge`, `card_edge`, `cliqueSubsets`, `cliqueSubsets_def`, `mem_cliqueSubsets`,
  `card_cliqueSubsets`, `cliqueSubsets_nonempty`, `cliqueEdges`, `cliqueEdges_def`,
  `mem_cliqueEdges`, `cliqueEdges_mono`, `cliqueEdges_univ`, `card_cliqueEdges`.
- **Weighted graph measures**:
  `nullMeasure`, `nullMeasure_def`, `instSigmaFiniteNullMeasure`,
  `instIsFiniteMeasureNullMeasure`, `instIsProbabilityMeasureNullMeasure`,
  `plantedMeasureGiven`, `plantedMeasureGiven_def`, `instSigmaFinitePlantedMeasureGiven`,
  `instIsFiniteMeasurePlantedMeasureGiven`, `instIsProbabilityMeasurePlantedMeasureGiven`,
  `altMeasure`, `altMeasure_def`, `altMeasure_apply`, `altMeasure_real_apply`,
  `instIsFiniteMeasureAltMeasure`, `isProbabilityMeasure_altMeasure`, `nullMeasure_map_perm`,
  `iIndepFun_eval_nullMeasure`, `hasLaw_eval_nullMeasure`, `iIndepFun_eval_plantedMeasureGiven`,
  `hasLaw_eval_plantedMeasureGiven`, `hasLaw_eval_plantedMeasureGiven_of_mem`,
  `hasLaw_eval_plantedMeasureGiven_of_notMem`, `nullMeasure_pi_univ`,
  `plantedMeasureGiven_pi_univ`, `nullMeasure_real_pi_univ`,
  `plantedMeasureGiven_real_pi_univ`, `plantedMeasureGiven_real_preimage_eval`.
- **Tests, risk, and likelihood ratio**:
  `testRisk`, `testRisk_def`, `testRisk_nonneg`, `testRisk_le_two`, `optimalTest`,
  `optimalTest_def`, `optimalTest_eq_true_iff`, `optimalTest_eq_false_iff`,
  `measurable_optimalTest`, `likelihoodRatio`, `likelihoodRatio_def`,
  `measurable_likelihoodRatio`.
- **Symmetric weight matrix and centered spectral operator**:
  `weightMatrix`, `weightMatrix_def`, `weightMatrix_symm`, `weightMatrix_self`,
  `weightMatrix_of_lt`, `weightMatrix_of_gt`, `centeredEntry`, `centeredEntry_def`,
  `centeredEntry_symm`, `centeredEntry_self`, `centeredEntry_of_lt`, `centeredEntry_of_gt`,
  `centeredEntry_of_ne`, `centeredOp`, `centeredOp_apply`, `isSymmetric_centeredOp`,
  `inner_centeredOp_eq`, `continuous_centeredOp`, `measurable_opNorm_centeredOp`.

## Source correspondence

From `arxiv_draft_May28_2026.tex` (`arXiv:2506.21543v2`,
draft 2026-05-28):

- Section 1 (`[n]` and `E(S)`, `arxiv_draft_May28_2026.tex:117`):
  `Edge`, `card_edge`, `cliqueSubsets`, `cliqueEdges`, `card_cliqueEdges`.
- Section 3 (Equations (1)--(2), `arxiv_draft_May28_2026.tex:188-205`):
  `nullMeasure`, `plantedMeasureGiven`, `altMeasure`, `testRisk`, `optimalTest`.
- Appendix A.1 (Equation (8), `arxiv_draft_May28_2026.tex:611-624`): `likelihoodRatio`.
- Section 3.1--3.2 and Section 4.7 (`arxiv_draft_May28_2026.tex:254-265,500-538`):
  `weightMatrix`, `centeredEntry`, `centeredOp`, `isSymmetric_centeredOp`, `inner_centeredOp_eq`,
  `measurable_opNorm_centeredOp`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2506_21543

/-! ### Complete Graph Edges and Clique Subsets -/

/-- Undirected edge index of the complete graph on `n` vertices, represented as ordered pairs
`(i, j)` with `i < j`. -/
abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- The `k`-element subsets of vertices in `Fin n`. -/
@[expose] def cliqueSubsets (n k : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard k

/-- Unfolding identity for `cliqueSubsets`. -/
theorem cliqueSubsets_def (n k : ℕ) :
    cliqueSubsets n k = (Finset.univ : Finset (Fin n)).powersetCard k :=
  rfl

/-- A vertex subset belongs to `cliqueSubsets n k` if and only if its cardinality is `k`. -/
@[simp]
theorem mem_cliqueSubsets {n k : ℕ} {S : Finset (Fin n)} :
    S ∈ cliqueSubsets n k ↔ S.card = k := by
  simp [cliqueSubsets]

/-- The number of `k`-element vertex subsets in `Fin n` is `n.choose k`. -/
theorem card_cliqueSubsets (n k : ℕ) : (cliqueSubsets n k).card = n.choose k := by
  simp [cliqueSubsets]

/-- When `k ≤ n`, `cliqueSubsets n k` is nonempty. -/
theorem cliqueSubsets_nonempty {n k : ℕ} (hk : k ≤ n) : (cliqueSubsets n k).Nonempty := by
  rw [← Finset.card_pos, card_cliqueSubsets]
  exact Nat.choose_pos hk

/-- The finset of edges whose endpoints both belong to `S`. -/
@[expose] def cliqueEdges {n : ℕ} (S : Finset (Fin n)) : Finset (Edge n) :=
  Finset.univ.filter (fun e ↦ e.1.1 ∈ S ∧ e.1.2 ∈ S)

/-- Unfolding identity for `cliqueEdges`. -/
theorem cliqueEdges_def {n : ℕ} (S : Finset (Fin n)) :
    cliqueEdges S = Finset.univ.filter (fun e ↦ e.1.1 ∈ S ∧ e.1.2 ∈ S) :=
  rfl

/-- Membership criterion for `cliqueEdges`. -/
@[simp]
theorem mem_cliqueEdges {n : ℕ} {S : Finset (Fin n)} {e : Edge n} :
    e ∈ cliqueEdges S ↔ e.1.1 ∈ S ∧ e.1.2 ∈ S := by
  simp [cliqueEdges]

/-- `cliqueEdges` is monotone with respect to inclusion of vertex subsets. -/
theorem cliqueEdges_mono {n : ℕ} {S T : Finset (Fin n)} (hST : S ⊆ T) :
    cliqueEdges S ⊆ cliqueEdges T := by
  intro e he
  rw [mem_cliqueEdges] at he ⊢
  exact ⟨hST he.1, hST he.2⟩

/-- The clique edges of `Finset.univ` comprise all edges of the complete graph. -/
@[simp]
theorem cliqueEdges_univ (n : ℕ) :
    cliqueEdges (Finset.univ : Finset (Fin n)) = Finset.univ := by
  ext e
  simp

/-- The number of edges inside a vertex subset `S` is `S.card.choose 2`. -/
theorem card_cliqueEdges {n : ℕ} (S : Finset (Fin n)) :
    (cliqueEdges S).card = S.card.choose 2 := by
  classical
  have hbij : (cliqueEdges S).card = (S.powersetCard 2).card := by
    refine Finset.card_bij (fun e _ ↦ ({e.1.1, e.1.2} : Finset (Fin n))) ?_ ?_ ?_
    · intro e he
      rw [mem_cliqueEdges] at he
      rw [Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair e.2.ne⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact he.1
      · rw [Finset.mem_singleton.mp hx']
        exact he.2
    · intro e₁ _ e₂ _ hpair
      have h1 : e₁.1.1 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin n)) := by
        rw [← hpair]
        exact Finset.mem_insert_self _ _
      have h2 : e₁.1.2 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin n)) := by
        rw [← hpair]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      ext : 1
      rcases h1 with h11 | h12 <;> rcases h2 with h21 | h22
      · exact False.elim (e₁.2.ne (h11.trans h21.symm))
      · exact Prod.ext h11 h22
      · exact False.elim (lt_asymm e₁.2 (h12 ▸ h21 ▸ e₂.2))
      · exact False.elim (e₁.2.ne (h12.trans h22.symm))
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      rcases Finset.card_eq_two.mp hT.2 with ⟨a, b, hab, rfl⟩
      have ha : a ∈ S := hT.1 (Finset.mem_insert_self _ _)
      have hb : b ∈ S := hT.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · refine ⟨⟨(a, b), hlt⟩, mem_cliqueEdges.mpr ⟨ha, hb⟩, rfl⟩
      · refine ⟨⟨(b, a), hgt⟩, mem_cliqueEdges.mpr ⟨hb, ha⟩, Finset.pair_comm b a⟩
  rw [hbij, Finset.card_powersetCard]

/-- The complete graph on `n` vertices has `n.choose 2` undirected edges. -/
theorem card_edge (n : ℕ) : Fintype.card (Edge n) = n.choose 2 := by
  calc
    Fintype.card (Edge n) = (Finset.univ : Finset (Edge n)).card := rfl
    _ = (cliqueEdges (Finset.univ : Finset (Fin n))).card := by rw [cliqueEdges_univ]
    _ = (Finset.univ : Finset (Fin n)).card.choose 2 := card_cliqueEdges _
    _ = n.choose 2 := by simp

/-! ### Null and Planted-Clique Graph Measures -/

/-- Null distribution `G(n, P)` of i.i.d. edge weights with marginal law `P`. -/
@[expose] noncomputable def nullMeasure (n : ℕ) (P : Measure ℝ) : Measure (Edge n → ℝ) :=
  Measure.pi fun _ : Edge n ↦ P

/-- Unfolding identity for `nullMeasure`. -/
theorem nullMeasure_def (n : ℕ) (P : Measure ℝ) :
    nullMeasure n P = Measure.pi fun _ : Edge n ↦ P :=
  rfl

/-- `nullMeasure n P` is sigma-finite when `P` is sigma-finite. -/
instance instSigmaFiniteNullMeasure (n : ℕ) (P : Measure ℝ) [SigmaFinite P] :
    SigmaFinite (nullMeasure n P) := by
  rw [nullMeasure_def]
  infer_instance

/-- `nullMeasure n P` is finite when `P` is finite. -/
instance instIsFiniteMeasureNullMeasure (n : ℕ) (P : Measure ℝ) [IsFiniteMeasure P] :
    IsFiniteMeasure (nullMeasure n P) := by
  rw [nullMeasure_def]
  infer_instance

/-- `nullMeasure n P` is a probability measure when `P` is a probability measure. -/
instance instIsProbabilityMeasureNullMeasure (n : ℕ) (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (nullMeasure n P) := by
  rw [nullMeasure_def]
  infer_instance

/-- Conditional distribution of edge weights given a planted clique on `S`: edges inside
`cliqueEdges S` are drawn from `Q` and all remaining edges from `P`. -/
@[expose] noncomputable def plantedMeasureGiven (P Q : Measure ℝ) {n : ℕ} (S : Finset (Fin n)) :
    Measure (Edge n → ℝ) :=
  Measure.pi fun e : Edge n ↦ if e ∈ cliqueEdges S then Q else P

/-- Unfolding identity for `plantedMeasureGiven`. -/
theorem plantedMeasureGiven_def (P Q : Measure ℝ) {n : ℕ} (S : Finset (Fin n)) :
    plantedMeasureGiven P Q S =
      Measure.pi fun e : Edge n ↦ if e ∈ cliqueEdges S then Q else P :=
  rfl

/-- `plantedMeasureGiven P Q S` is sigma-finite when `P` and `Q` are sigma-finite. -/
instance instSigmaFinitePlantedMeasureGiven (P Q : Measure ℝ) {n : ℕ} (S : Finset (Fin n))
    [SigmaFinite P] [SigmaFinite Q] :
    SigmaFinite (plantedMeasureGiven P Q S) := by
  rw [plantedMeasureGiven_def]
  have hinst : ∀ e : Edge n, SigmaFinite (if e ∈ cliqueEdges S then Q else P) := fun e ↦ by
    split_ifs <;> infer_instance
  infer_instance

/-- `plantedMeasureGiven P Q S` is finite when `P` and `Q` are finite. -/
instance instIsFiniteMeasurePlantedMeasureGiven (P Q : Measure ℝ) {n : ℕ} (S : Finset (Fin n))
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    IsFiniteMeasure (plantedMeasureGiven P Q S) := by
  rw [plantedMeasureGiven_def]
  have hinst : ∀ e : Edge n, IsFiniteMeasure (if e ∈ cliqueEdges S then Q else P) := fun e ↦ by
    split_ifs <;> infer_instance
  infer_instance

/-- `plantedMeasureGiven P Q S` is a probability measure when `P` and `Q` are probability
measures. -/
instance instIsProbabilityMeasurePlantedMeasureGiven (P Q : Measure ℝ) {n : ℕ}
    (S : Finset (Fin n)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (plantedMeasureGiven P Q S) := by
  rw [plantedMeasureGiven_def]
  have hinst : ∀ e : Edge n, IsProbabilityMeasure (if e ∈ cliqueEdges S then Q else P) :=
    fun e ↦ by split_ifs <;> infer_instance
  infer_instance

/-- Alternative distribution `G(n, k, P, Q)`: uniform mixture of `plantedMeasureGiven P Q S`
over all `k`-vertex subsets `S ∈ cliqueSubsets n k`. -/
@[expose] noncomputable def altMeasure (n k : ℕ) (P Q : Measure ℝ) : Measure (Edge n → ℝ) :=
  (Nat.choose n k : ℝ≥0∞)⁻¹ • ∑ S ∈ cliqueSubsets n k, plantedMeasureGiven P Q S

/-- Unfolding identity for `altMeasure`. -/
theorem altMeasure_def (n k : ℕ) (P Q : Measure ℝ) :
    altMeasure n k P Q =
      (Nat.choose n k : ℝ≥0∞)⁻¹ • ∑ S ∈ cliqueSubsets n k, plantedMeasureGiven P Q S :=
  rfl

/-- Evaluation of `altMeasure` on an arbitrary subset of edge-weight configurations. -/
theorem altMeasure_apply (n k : ℕ) (P Q : Measure ℝ) (s : Set (Edge n → ℝ)) :
    altMeasure n k P Q s =
      (Nat.choose n k : ℝ≥0∞)⁻¹ * ∑ S ∈ cliqueSubsets n k, plantedMeasureGiven P Q S s := by
  rw [altMeasure_def, smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply]

/-- Evaluation of `(altMeasure n k P Q).real` on an arbitrary subset. -/
theorem altMeasure_real_apply (n k : ℕ) (P Q : Measure ℝ) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (s : Set (Edge n → ℝ)) :
    (altMeasure n k P Q).real s =
      (Nat.choose n k : ℝ)⁻¹ * ∑ S ∈ cliqueSubsets n k, (plantedMeasureGiven P Q S).real s := by
  rw [measureReal_def, altMeasure_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_sum]
  · rfl
  · intro S _
    exact measure_ne_top (plantedMeasureGiven P Q S) s

/-- `altMeasure n k P Q` is finite when `P` and `Q` are finite. -/
instance instIsFiniteMeasureAltMeasure (n k : ℕ) (P Q : Measure ℝ) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] : IsFiniteMeasure (altMeasure n k P Q) := by
  refine ⟨?_⟩
  rw [altMeasure_apply]
  by_cases hk : k ≤ n
  · have hsum_lt_top :
        (∑ S ∈ cliqueSubsets n k, plantedMeasureGiven P Q S Set.univ) < ⊤ :=
      ENNReal.sum_lt_top.mpr fun S _ ↦ measure_lt_top _ _
    exact ENNReal.mul_lt_top
      (ENNReal.inv_lt_top.mpr (by exact_mod_cast Nat.choose_pos hk)) hsum_lt_top
  · have hcard : (cliqueSubsets n k).card = 0 := by
      rw [card_cliqueSubsets, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]
    have hsub : cliqueSubsets n k = ∅ := Finset.card_eq_zero.mp hcard
    simp [hsub]

/-- When `k ≤ n` and `P`, `Q` are probability measures, `altMeasure n k P Q` is a probability
measure. -/
theorem isProbabilityMeasure_altMeasure {n k : ℕ} (hk : k ≤ n) (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (altMeasure n k P Q) := by
  refine ⟨?_⟩
  rw [altMeasure_apply]
  have hsum : (∑ S ∈ cliqueSubsets n k, plantedMeasureGiven P Q S Set.univ) =
      (Nat.choose n k : ℝ≥0∞) := by
    simp [measure_univ, card_cliqueSubsets]
  rw [hsum]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (Nat.choose_pos hk).ne')
    (ENNReal.natCast_ne_top _)

/-- The null product measure `nullMeasure n P` is invariant under arbitrary permutations of the
edge indices. -/
theorem nullMeasure_map_perm (n : ℕ) (P : Measure ℝ) [SigmaFinite P]
    (π : Equiv.Perm (Edge n)) :
    (nullMeasure n P).map (fun x e ↦ x (π e)) = nullMeasure n P := by
  rw [nullMeasure_def]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hmeas : Measurable (fun (x : Edge n → ℝ) e ↦ x (π e)) :=
    Measurable.of_eval fun e ↦ measurable_pi_apply (π e)
  have hpre : (fun (x : Edge n → ℝ) e ↦ x (π e)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun e ↦ s (π.symm e)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
    exact ⟨fun h e ↦ by simpa using h (π.symm e), fun h e ↦ by simpa using h (π e)⟩
  rw [Measure.map_apply hmeas (.univ_pi hs), hpre, Measure.pi_pi]
  exact Equiv.prod_comp π.symm (fun e ↦ P (s e))

/-- Edge coordinate evaluations are mutually independent under `nullMeasure n P`. -/
theorem iIndepFun_eval_nullMeasure (n : ℕ) (P : Measure ℝ) [IsProbabilityMeasure P] :
    iIndepFun (fun e (x : Edge n → ℝ) ↦ x e) (nullMeasure n P) := by
  rw [nullMeasure_def]
  exact iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) (fun _ ↦ aemeasurable_id)

/-- Under `nullMeasure n P`, each edge coordinate has marginal law `P`. -/
theorem hasLaw_eval_nullMeasure (n : ℕ) (P : Measure ℝ) [IsProbabilityMeasure P] (e : Edge n) :
    HasLaw (fun x : Edge n → ℝ ↦ x e) P (nullMeasure n P) := by
  rw [nullMeasure_def]
  exact (measurePreserving_eval (fun _ : Edge n ↦ P) e).hasLaw

/-- Edge coordinate evaluations are mutually independent under `plantedMeasureGiven P Q S`. -/
theorem iIndepFun_eval_plantedMeasureGiven (P Q : Measure ℝ) {n : ℕ} (S : Finset (Fin n))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    iIndepFun (fun e (x : Edge n → ℝ) ↦ x e) (plantedMeasureGiven P Q S) := by
  rw [plantedMeasureGiven_def]
  have hinst : ∀ e : Edge n, IsProbabilityMeasure (if e ∈ cliqueEdges S then Q else P) :=
    fun e ↦ by split_ifs <;> infer_instance
  exact iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) (fun _ ↦ aemeasurable_id)

/-- Under `plantedMeasureGiven P Q S`, each edge coordinate `e` has marginal law
`if e ∈ cliqueEdges S then Q else P`. -/
theorem hasLaw_eval_plantedMeasureGiven (P Q : Measure ℝ) {n : ℕ} (S : Finset (Fin n))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (e : Edge n) :
    HasLaw (fun x : Edge n → ℝ ↦ x e) (if e ∈ cliqueEdges S then Q else P)
      (plantedMeasureGiven P Q S) := by
  rw [plantedMeasureGiven_def]
  have hinst : ∀ e' : Edge n, IsProbabilityMeasure (if e' ∈ cliqueEdges S then Q else P) :=
    fun e' ↦ by split_ifs <;> infer_instance
  exact (measurePreserving_eval (fun e' : Edge n ↦ if e' ∈ cliqueEdges S then Q else P) e).hasLaw

/-- Under `plantedMeasureGiven P Q S`, an edge inside `cliqueEdges S` has marginal law `Q`. -/
theorem hasLaw_eval_plantedMeasureGiven_of_mem (P Q : Measure ℝ) {n : ℕ} {S : Finset (Fin n)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {e : Edge n} (he : e ∈ cliqueEdges S) :
    HasLaw (fun x : Edge n → ℝ ↦ x e) Q (plantedMeasureGiven P Q S) := by
  simpa [he] using hasLaw_eval_plantedMeasureGiven P Q S e

/-- Under `plantedMeasureGiven P Q S`, an edge outside `cliqueEdges S` has marginal law `P`. -/
theorem hasLaw_eval_plantedMeasureGiven_of_notMem (P Q : Measure ℝ) {n : ℕ} {S : Finset (Fin n)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {e : Edge n} (he : e ∉ cliqueEdges S) :
    HasLaw (fun x : Edge n → ℝ ↦ x e) P (plantedMeasureGiven P Q S) := by
  simpa [he] using hasLaw_eval_plantedMeasureGiven P Q S e

/-- Measure of a coordinate box under `nullMeasure n P`. -/
theorem nullMeasure_pi_univ (n : ℕ) (P : Measure ℝ) [SigmaFinite P] (s : Edge n → Set ℝ) :
    nullMeasure n P (Set.univ.pi s) = ∏ e : Edge n, P (s e) := by
  rw [nullMeasure_def, Measure.pi_pi]

/-- Real measure of a coordinate box under `nullMeasure n P`. -/
theorem nullMeasure_real_pi_univ (n : ℕ) (P : Measure ℝ) [IsFiniteMeasure P]
    (s : Edge n → Set ℝ) :
    (nullMeasure n P).real (Set.univ.pi s) = ∏ e : Edge n, P.real (s e) := by
  rw [measureReal_def, nullMeasure_pi_univ, ENNReal.toReal_prod]
  rfl

/-- Measure of a coordinate box under `plantedMeasureGiven P Q S`. -/
theorem plantedMeasureGiven_pi_univ (P Q : Measure ℝ) {n : ℕ} (S : Finset (Fin n))
    [SigmaFinite P] [SigmaFinite Q] (s : Edge n → Set ℝ) :
    plantedMeasureGiven P Q S (Set.univ.pi s) =
      ∏ e : Edge n, (if e ∈ cliqueEdges S then Q (s e) else P (s e)) := by
  have hinst : ∀ e : Edge n, SigmaFinite (if e ∈ cliqueEdges S then Q else P) := fun e ↦ by
    split_ifs <;> infer_instance
  rw [plantedMeasureGiven_def, Measure.pi_pi]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  split_ifs <;> rfl

/-- Real measure of a coordinate box under `plantedMeasureGiven P Q S`. -/
theorem plantedMeasureGiven_real_pi_univ (P Q : Measure ℝ) {n : ℕ} (S : Finset (Fin n))
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (s : Edge n → Set ℝ) :
    (plantedMeasureGiven P Q S).real (Set.univ.pi s) =
      ∏ e : Edge n, (if e ∈ cliqueEdges S then Q.real (s e) else P.real (s e)) := by
  rw [measureReal_def, plantedMeasureGiven_pi_univ, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  split_ifs <;> rfl

/-- Real probability of a single-edge event under `plantedMeasureGiven P Q S`. -/
theorem plantedMeasureGiven_real_preimage_eval (P Q : Measure ℝ) {n : ℕ} (S : Finset (Fin n))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (e : Edge n) (A : Set ℝ) :
    (plantedMeasureGiven P Q S).real {x | x e ∈ A} =
      if e ∈ cliqueEdges S then Q.real A else P.real A := by
  classical
  have hset : {x : Edge n → ℝ | x e ∈ A} =
      Set.univ.pi (Function.update (fun _ ↦ Set.univ) e A) := by
    ext x
    simp [Function.update]
  rw [hset, plantedMeasureGiven_real_pi_univ, Finset.prod_eq_single e]
  · simp
  · intro e' _ hne
    simp [Function.update, hne, measureReal_def]
  · intro he
    exact False.elim (he (Finset.mem_univ e))

/-! ### Hypothesis Tests, Risk, and Likelihood Ratio -/

/-- Total risk of a binary hypothesis test `T` between `ℙ₀` and `ℙ₁`, defined as the sum of
Type I and Type II error probabilities. -/
@[expose] noncomputable def testRisk {n : ℕ} (ℙ₀ ℙ₁ : Measure (Edge n → ℝ))
    (T : (Edge n → ℝ) → Bool) : ℝ :=
  ℙ₀.real {x | T x = true} + ℙ₁.real {x | T x = false}

/-- Unfolding identity for `testRisk`. -/
theorem testRisk_def {n : ℕ} (ℙ₀ ℙ₁ : Measure (Edge n → ℝ)) (T : (Edge n → ℝ) → Bool) :
    testRisk ℙ₀ ℙ₁ T = ℙ₀.real {x | T x = true} + ℙ₁.real {x | T x = false} :=
  rfl

/-- Test risk is always nonnegative. -/
theorem testRisk_nonneg {n : ℕ} (ℙ₀ ℙ₁ : Measure (Edge n → ℝ)) (T : (Edge n → ℝ) → Bool) :
    0 ≤ testRisk ℙ₀ ℙ₁ T := by
  rw [testRisk_def]
  exact add_nonneg measureReal_nonneg measureReal_nonneg

/-- For probability measures `ℙ₀` and `ℙ₁`, any test has risk at most `2`. -/
theorem testRisk_le_two {n : ℕ} (ℙ₀ ℙ₁ : Measure (Edge n → ℝ))
    [IsProbabilityMeasure ℙ₀] [IsProbabilityMeasure ℙ₁] (T : (Edge n → ℝ) → Bool) :
    testRisk ℙ₀ ℙ₁ T ≤ 2 := by
  rw [testRisk_def]
  linarith [measureReal_le_one (μ := ℙ₀) (s := {x | T x = true}),
    measureReal_le_one (μ := ℙ₁) (s := {x | T x = false})]

/-- Risk-optimal likelihood-ratio test `T^*` comparing the Radon--Nikodym derivatives of `ℙ₀` and
`ℙ₁` against the common dominating measure `ℙ₀ + ℙ₁`. -/
@[expose] noncomputable def optimalTest {n : ℕ} (ℙ₀ ℙ₁ : Measure (Edge n → ℝ))
    (x : Edge n → ℝ) : Bool := by
  classical
  exact decide (ℙ₀.rnDeriv (ℙ₀ + ℙ₁) x < ℙ₁.rnDeriv (ℙ₀ + ℙ₁) x)

/-- Unfolding identity for `optimalTest`. -/
theorem optimalTest_def {n : ℕ} (ℙ₀ ℙ₁ : Measure (Edge n → ℝ)) (x : Edge n → ℝ) :
    optimalTest ℙ₀ ℙ₁ x = by
      classical exact decide (ℙ₀.rnDeriv (ℙ₀ + ℙ₁) x < ℙ₁.rnDeriv (ℙ₀ + ℙ₁) x) :=
  rfl

/-- Characterization of rejection (`true`) by `optimalTest`. -/
@[simp]
theorem optimalTest_eq_true_iff {n : ℕ} (ℙ₀ ℙ₁ : Measure (Edge n → ℝ)) (x : Edge n → ℝ) :
    optimalTest ℙ₀ ℙ₁ x = true ↔ ℙ₀.rnDeriv (ℙ₀ + ℙ₁) x < ℙ₁.rnDeriv (ℙ₀ + ℙ₁) x := by
  classical
  rw [optimalTest_def, decide_eq_true_eq]

/-- Characterization of acceptance (`false`) by `optimalTest`. -/
@[simp]
theorem optimalTest_eq_false_iff {n : ℕ} (ℙ₀ ℙ₁ : Measure (Edge n → ℝ)) (x : Edge n → ℝ) :
    optimalTest ℙ₀ ℙ₁ x = false ↔ ℙ₁.rnDeriv (ℙ₀ + ℙ₁) x ≤ ℙ₀.rnDeriv (ℙ₀ + ℙ₁) x := by
  classical
  rw [optimalTest_def, decide_eq_false_iff_not, not_lt]

/-- `optimalTest ℙ₀ ℙ₁` is measurable for any measures `ℙ₀` and `ℙ₁`. -/
theorem measurable_optimalTest {n : ℕ} (ℙ₀ ℙ₁ : Measure (Edge n → ℝ)) :
    Measurable (optimalTest ℙ₀ ℙ₁) := by
  classical
  have hlt : MeasurableSet
      {x : Edge n → ℝ | ℙ₀.rnDeriv (ℙ₀ + ℙ₁) x < ℙ₁.rnDeriv (ℙ₀ + ℙ₁) x} :=
    measurableSet_lt (Measure.measurable_rnDeriv _ _) (Measure.measurable_rnDeriv _ _)
  intro s _
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · have hpre : optimalTest ℙ₀ ℙ₁ ⁻¹' s = Set.univ := by
      ext x
      cases h : optimalTest ℙ₀ ℙ₁ x <;> simp [h, ht, hf]
    simp [hpre]
  · have hpre : optimalTest ℙ₀ ℙ₁ ⁻¹' s =
        {x : Edge n → ℝ | ℙ₀.rnDeriv (ℙ₀ + ℙ₁) x < ℙ₁.rnDeriv (ℙ₀ + ℙ₁) x} := by
      ext x
      cases h : optimalTest ℙ₀ ℙ₁ x
      · simp [h, hf, not_lt.mpr ((optimalTest_eq_false_iff ℙ₀ ℙ₁ x).1 h)]
      · simp [h, ht, (optimalTest_eq_true_iff ℙ₀ ℙ₁ x).1 h]
    simpa [hpre] using hlt
  · have hpre : optimalTest ℙ₀ ℙ₁ ⁻¹' s =
        {x : Edge n → ℝ | ℙ₀.rnDeriv (ℙ₀ + ℙ₁) x < ℙ₁.rnDeriv (ℙ₀ + ℙ₁) x}ᶜ := by
      ext x
      cases h : optimalTest ℙ₀ ℙ₁ x
      · simp [h, hf, not_lt.mpr ((optimalTest_eq_false_iff ℙ₀ ℙ₁ x).1 h)]
      · simp [h, ht, (optimalTest_eq_true_iff ℙ₀ ℙ₁ x).1 h]
    simpa [hpre] using hlt.compl
  · have hpre : optimalTest ℙ₀ ℙ₁ ⁻¹' s = ∅ := by
      ext x
      cases h : optimalTest ℙ₀ ℙ₁ x <;> simp [h, ht, hf]
    simp [hpre]

/-- Likelihood ratio `d(altMeasure n k P Q) / d(nullMeasure n P)` evaluated at `x`. -/
@[expose] noncomputable def likelihoodRatio (n k : ℕ) (P Q : Measure ℝ)
    (x : Edge n → ℝ) : ℝ≥0∞ :=
  (altMeasure n k P Q).rnDeriv (nullMeasure n P) x

/-- Unfolding identity for `likelihoodRatio`. -/
theorem likelihoodRatio_def (n k : ℕ) (P Q : Measure ℝ) (x : Edge n → ℝ) :
    likelihoodRatio n k P Q x = (altMeasure n k P Q).rnDeriv (nullMeasure n P) x :=
  rfl

/-- The likelihood ratio `likelihoodRatio n k P Q` is measurable. -/
theorem measurable_likelihoodRatio (n k : ℕ) (P Q : Measure ℝ) :
    Measurable (likelihoodRatio n k P Q) :=
  Measure.measurable_rnDeriv (altMeasure n k P Q) (nullMeasure n P)

/-! ### Symmetric Weight Matrix and Centered Spectral Operator -/

/-- Symmetric `n × n` adjacency-weight matrix induced by edge weights `x : Edge n → ℝ`, with
zero diagonal. -/
@[expose] def weightMatrix {n : ℕ} (x : Edge n → ℝ) (i j : Fin n) : ℝ :=
  if h₁ : i < j then x ⟨(i, j), h₁⟩
  else if h₂ : j < i then x ⟨(j, i), h₂⟩
  else 0

/-- Unfolding identity for `weightMatrix`. -/
theorem weightMatrix_def {n : ℕ} (x : Edge n → ℝ) (i j : Fin n) :
    weightMatrix x i j =
      if h₁ : i < j then x ⟨(i, j), h₁⟩
      else if h₂ : j < i then x ⟨(j, i), h₂⟩
      else 0 :=
  rfl

/-- Symmetry of `weightMatrix`. -/
theorem weightMatrix_symm {n : ℕ} (x : Edge n → ℝ) (i j : Fin n) :
    weightMatrix x i j = weightMatrix x j i := by
  unfold weightMatrix
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · simp [hlt, lt_asymm hlt]
  · simp
  · simp [hgt, lt_asymm hgt]

/-- Diagonal entries of `weightMatrix` vanish. -/
@[simp]
theorem weightMatrix_self {n : ℕ} (x : Edge n → ℝ) (i : Fin n) :
    weightMatrix x i i = 0 := by
  simp [weightMatrix]

/-- Evaluation of `weightMatrix` above the diagonal (`i < j`). -/
theorem weightMatrix_of_lt {n : ℕ} (x : Edge n → ℝ) {i j : Fin n} (h : i < j) :
    weightMatrix x i j = x ⟨(i, j), h⟩ := by
  simp [weightMatrix, h]

/-- Evaluation of `weightMatrix` below the diagonal (`j < i`). -/
theorem weightMatrix_of_gt {n : ℕ} (x : Edge n → ℝ) {i j : Fin n} (h : j < i) :
    weightMatrix x i j = x ⟨(j, i), h⟩ := by
  simp [weightMatrix, lt_asymm h, h]

/-- Entries of the centered weight matrix `X - μ(J - I)`, subtracting `μ` off the diagonal. -/
@[expose] def centeredEntry {n : ℕ} (x : Edge n → ℝ) (μ : ℝ) (i j : Fin n) : ℝ :=
  weightMatrix x i j - if i = j then 0 else μ

/-- Unfolding identity for `centeredEntry`. -/
theorem centeredEntry_def {n : ℕ} (x : Edge n → ℝ) (μ : ℝ) (i j : Fin n) :
    centeredEntry x μ i j = weightMatrix x i j - if i = j then 0 else μ :=
  rfl

/-- Symmetry of `centeredEntry`. -/
theorem centeredEntry_symm {n : ℕ} (x : Edge n → ℝ) (μ : ℝ) (i j : Fin n) :
    centeredEntry x μ i j = centeredEntry x μ j i := by
  rw [centeredEntry_def, centeredEntry_def, weightMatrix_symm]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

/-- Diagonal entries of `centeredEntry` vanish. -/
@[simp]
theorem centeredEntry_self {n : ℕ} (x : Edge n → ℝ) (μ : ℝ) (i : Fin n) :
    centeredEntry x μ i i = 0 := by
  simp [centeredEntry]

/-- Evaluation of `centeredEntry` above the diagonal (`i < j`). -/
theorem centeredEntry_of_lt {n : ℕ} (x : Edge n → ℝ) (μ : ℝ) {i j : Fin n} (h : i < j) :
    centeredEntry x μ i j = x ⟨(i, j), h⟩ - μ := by
  simp [centeredEntry, weightMatrix_of_lt x h, h.ne]

/-- Evaluation of `centeredEntry` below the diagonal (`j < i`). -/
theorem centeredEntry_of_gt {n : ℕ} (x : Edge n → ℝ) (μ : ℝ) {i j : Fin n} (h : j < i) :
    centeredEntry x μ i j = x ⟨(j, i), h⟩ - μ := by
  simp [centeredEntry, weightMatrix_of_gt x h, h.ne']

/-- Off-diagonal evaluation of `centeredEntry`. -/
theorem centeredEntry_of_ne {n : ℕ} (x : Edge n → ℝ) (μ : ℝ) {i j : Fin n} (h : i ≠ j) :
    centeredEntry x μ i j = weightMatrix x i j - μ := by
  simp [centeredEntry, h]

/-- Continuous linear operator on `EuclideanSpace ℝ (Fin n)` induced by the centered weight
matrix `centeredEntry x μ`. -/
@[expose] noncomputable def centeredOp (n : ℕ) (x : Edge n → ℝ) (μ : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ WithLp.toLp 2 fun i ↦ ∑ j : Fin n, centeredEntry x μ i j * y j
      map_add' := fun y z ↦ by
        ext i
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c y ↦ by
        ext i
        simp [Finset.mul_sum, mul_left_comm] }

/-- Coordinatewise action of `centeredOp n x μ`. -/
@[simp]
theorem centeredOp_apply (n : ℕ) (x : Edge n → ℝ) (μ : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    centeredOp n x μ y i = ∑ j : Fin n, centeredEntry x μ i j * y j := by
  simp [centeredOp]

/-- `centeredOp n x μ` is a symmetric linear operator on `EuclideanSpace ℝ (Fin n)`. -/
theorem isSymmetric_centeredOp (n : ℕ) (x : Edge n → ℝ) (μ : ℝ) :
    (centeredOp n x μ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric := by
  intro u v
  simp only [ContinuousLinearMap.coe_coe, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, centeredOp_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [centeredEntry_symm x μ j i]
  ring

/-- Quadratic form identity for `centeredOp n x μ` over the undirected edges `Edge n`. -/
theorem inner_centeredOp_eq (n : ℕ) (x : Edge n → ℝ) (μ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ⟪y, centeredOp n x μ y⟫_ℝ = 2 * ∑ e : Edge n, (x e - μ) * y e.1.1 * y e.1.2 := by
  have hinner : ⟪y, centeredOp n x μ y⟫_ℝ =
      ∑ p : Fin n × Fin n, centeredEntry x μ p.1 p.2 * y p.1 * y p.2 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, centeredOp_apply,
      Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hinner]
  let f : Fin n × Fin n → ℝ := fun p ↦ centeredEntry x μ p.1 p.2 * y p.1 * y p.2
  change ∑ p : Fin n × Fin n, f p = 2 * ∑ e : Edge n, (x e - μ) * y e.1.1 * y e.1.2
  have hsplit : ∑ p : Fin n × Fin n, f p =
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), f p) +
        (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1), f p) +
        (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2), f p) := by
    have hdisj12 : Disjoint
        (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2))
        (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1)) := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2
      exact lt_asymm h1 h2
    have hdisj123 : Disjoint
        (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2) ∪
          Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1))
        (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2)) := by
      rw [Finset.disjoint_left]
      intro p hp12 hp3
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp12 hp3
      rcases hp12 with h1 | h2
      · exact h1.ne hp3
      · exact h2.ne' hp3
    have hunion :
        (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2) ∪
          Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1)) ∪
          Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2) = Finset.univ := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases lt_trichotomy p.1 p.2 with h1 | h2 | h3
      · exact Or.inl (Or.inl h1)
      · exact Or.inr h2
      · exact Or.inl (Or.inr h3)
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj123, Finset.sum_union hdisj12]
  have hlt : (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), f p) =
      ∑ e : Edge n, (x e - μ) * y e.1.1 * y e.1.2 := by
    refine Finset.sum_bij (fun p hp ↦ (⟨p, (Finset.mem_filter.mp hp).2⟩ : Edge n))
      ?_ ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro _ _ _ _ h
      exact congrArg Subtype.val h
    · intro e _
      exact ⟨e.1, by simp [e.2], rfl⟩
    · intro p hp
      simp [f, centeredEntry_of_lt x μ (Finset.mem_filter.mp hp).2]
  have hgt : (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1), f p) =
      ∑ e : Edge n, (x e - μ) * y e.1.1 * y e.1.2 := by
    rw [← hlt]
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨(q.2, q.1), by simp [hq], rfl⟩
    · intro p _
      simp only [f]
      rw [centeredEntry_symm x μ p.1 p.2]
      ring
  have heq : (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2), f p) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp [f, hp]
  rw [hsplit, hlt, hgt, heq, add_zero, two_mul]

/-- The map `x ↦ centeredOp n x μ` is continuous on `Edge n → ℝ`. -/
theorem continuous_centeredOp (n : ℕ) (μ : ℝ) :
    Continuous (fun x : Edge n → ℝ ↦ centeredOp n x μ) := by
  let L : (Edge n → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    { toFun := fun x ↦ centeredOp n x 0
      map_add' := fun x₁ x₂ ↦ by
        ext y i
        have hadd : ∀ j, centeredEntry (x₁ + x₂) 0 i j =
            centeredEntry x₁ 0 i j + centeredEntry x₂ 0 i j := fun j ↦ by
          dsimp [centeredEntry, weightMatrix]
          split_ifs <;> simp
        simp [centeredOp_apply, hadd, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext y i
        have hsmul : ∀ j, centeredEntry (c • x) 0 i j = c * centeredEntry x 0 i j := fun j ↦ by
          dsimp [centeredEntry, weightMatrix]
          split_ifs <;> simp
        simp [centeredOp_apply, hsmul, mul_assoc, Finset.mul_sum] }
  have hdecomp : (fun x : Edge n → ℝ ↦ centeredOp n x μ) =
      fun x ↦ L x + centeredOp n 0 μ := by
    ext x y i
    have hsplit : ∀ j, centeredEntry x μ i j =
        centeredEntry x 0 i j + centeredEntry 0 μ i j := fun j ↦ by
      dsimp [centeredEntry, weightMatrix]
      split_ifs <;> ring
    simp [L, centeredOp_apply, hsplit, add_mul, Finset.sum_add_distrib]
  rw [hdecomp]
  exact L.continuous_of_finiteDimensional.add continuous_const

/-- The operator norm `x ↦ ‖centeredOp n x μ‖` is measurable on `Edge n → ℝ`. -/
theorem measurable_opNorm_centeredOp (n : ℕ) (μ : ℝ) :
    Measurable (fun x : Edge n → ℝ ↦ ‖centeredOp n x μ‖) :=
  (continuous_norm.comp (continuous_centeredOp n μ)).measurable

end Papers.arxiv_2506_21543
