module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyao Li, Shuangyang Li, Giuseppe Caire,
   "On the Sensing Capacity of Gaussian "Beam-Pointing" Channels with Block Memory and
   Feedback", arXiv:2508.20997 (v1), https://arxiv.org/abs/2508.20997. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SeparableCode.EntropyBound
public import Papers.arxiv_2508_20997.PosteriorCoding
public import Papers.arxiv_2508_20997.SystemModel

/-!
# Candidate Count Tree & Closed-Loop Probing Policy (`arXiv:2508.20997`, Section III-B)

Formalization of the binary tree candidate-count recurrence $d_{z^j} / m_{t^j}$ (`line 804`),
active-branch vs. off-branch cardinalities of $\mathcal{B}_{t^j}(\underline{x}^j)$, multi-step
feedback path transitions, per-slot expected probing energy, and
closed-loop semi-bisection probing policies in `CausalInputPolicy` from Siyao Li, Shuangyang Li,
and Giuseppe Caire, *On the Sensing Capacity of Gaussian "Beam-Pointing" Channels with Block Memory
and Feedback* (`arXiv:2508.20997v1`).

## Main declarations

- `Papers.arxiv_2508_20997.candidateCountSeq`,
  `Papers.arxiv_2508_20997.candidateCountSeq_snoc`,
  `Papers.arxiv_2508_20997.candidateCountSeq_snoc_int_eq`,
  `Papers.arxiv_2508_20997.sum_candidateCountSeq_eq`.
- `Papers.arxiv_2508_20997.card_trueAlignmentCandidateSet_active_branch`,
  `Papers.arxiv_2508_20997.trueAlignmentCandidateSet_snoc_true_eq_empty_of_ne`,
  `Papers.arxiv_2508_20997.card_trueAlignmentCandidateSet_off_branch_true`,
  `Papers.arxiv_2508_20997.card_trueAlignmentCandidateSet_off_branch_false`,
  `Papers.arxiv_2508_20997.exists_off_branch_card_ne_candidateCountSeq`.
- `Papers.arxiv_2508_20997.pathFeedbackTransition`,
  `Papers.arxiv_2508_20997.sum_pathFeedbackTransition`,
  `Papers.arxiv_2508_20997.slotExpectedProbingEnergy`,
  `Papers.arxiv_2508_20997.IsPosteriorPowerFeasible`.
- `Papers.arxiv_2508_20997.selectLowestBeams`,
  `Papers.arxiv_2508_20997.closedLoopProbingSets`,
  `Papers.arxiv_2508_20997.closedLoopProbingPolicy`,
  `Papers.arxiv_2508_20997.uniformClosedLoopProbingPolicy`,
  `Papers.arxiv_2508_20997.probedBeamChannelKernel`,
  `Papers.arxiv_2508_20997.beamProbingMatrix`,
  `Papers.arxiv_2508_20997.gbpMatrixPower_beamProbingMatrix`,
  `Papers.arxiv_2508_20997.gbpMatrixFeedbackPMF_beamProbingMatrix`,
  `Papers.arxiv_2508_20997.card_closedLoopProbingSets_active_branch`.

## Source correspondence

- Candidate count recurrence (line 804): `candidateCountSeq`, `candidateCountSeq_snoc_int_eq`,
  `sum_candidateCountSeq_eq`, `card_trueAlignmentCandidateSet_active_branch`.
- Equation (19) (`\label{eq:power-constraint}`, lines 805–814): `pathFeedbackTransition`,
  `slotExpectedProbingEnergy`, `slotExpectedProbingEnergy_zero`, `IsPosteriorPowerFeasible`,
  `gbpMatrixPower_beamProbingMatrix`.
- Closed-loop probing policy realization (lines 736–750, 786–804): `selectLowestBeams`,
  `closedLoopProbingSets`, `closedLoopProbingPolicy`, `uniformClosedLoopProbingPolicy`,
  `probedBeamChannelKernel`, `beamProbingMatrix`, `gbpMatrixFeedbackPMF_beamProbingMatrix`,
  `card_closedLoopProbingSets_active_branch`.

## Formalization Notes

1. **Off-branch set cardinality vs. symmetric tree recurrence for $\mathsf{Q} \ge 2$
   (lines 787–804)**:
   Line 804 applies the recurrence $m_{t^j} = (2 t_j - 1) n_{t^{j-1}} + (1 - t_j) m_{t^{j-1}}$ to
   every $t^j \in \{0, 1\}^j$. On the active branch $t^j = z^j$,
   $|\mathcal{B}_{z^j}(E)| = \mathrm{candidateCountSeq}(M, n_0, z^j)$ holds
   (`card_trueAlignmentCandidateSet_active_branch`), whereas for any off-branch prefix
   $t^{j-1} \ne z^{j-1}$, since $E_j \subseteq \mathcal{B}_{z^{j-1}}(E)$ is disjoint from
   $\mathcal{B}_{t^{j-1}}(E)$, one has $|\mathcal{B}_{(t^{j-1}, 1)}| = 0$ and
   $|\mathcal{B}_{(t^{j-1}, 0)}| = |\mathcal{B}_{t^{j-1}}|$
   (`card_trueAlignmentCandidateSet_off_branch_true`,
   `card_trueAlignmentCandidateSet_off_branch_false`,
   `exists_off_branch_card_ne_candidateCountSeq`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2508_20997

/-! ### 1. Candidate Count Recurrences and Active vs. Off-Branch Cardinalities -/

section CandidateCounts

/-- Tree candidate count recurrence $d_s$ (and $m_s$) initialized at $M$ for $j = 0$ and updated
along any binary sequence $s : \mathrm{Fin}\,j \to \mathrm{Bool}$ by selecting
$n = \mathrm{semiBisectionBeamCount}(n_0, d_{\mathrm{init}(s)})$ when the last bit is
$\mathrm{true}$ and $d_{\mathrm{init}(s)} - n$ when the last bit is $\mathrm{false}$ (line 804). -/
def candidateCountSeq (M n₀ : ℕ) : ∀ {j : ℕ}, (Fin j → Bool) → ℕ
  | 0, _ => M
  | _ + 1, s =>
    let prev := candidateCountSeq M n₀ (Fin.init s)
    let n := semiBisectionBeamCount n₀ prev
    if s (Fin.last _) then n else prev - n

/-- Definitional unfolding of `candidateCountSeq` at $j = 0$. -/
@[simp, grind =]
lemma candidateCountSeq_zero (M n₀ : ℕ) (s : Fin 0 → Bool) :
    candidateCountSeq M n₀ s = M := rfl

/-- Definitional unfolding of `candidateCountSeq` at horizon $j + 1$. -/
lemma candidateCountSeq_succ (M n₀ : ℕ) {j : ℕ} (s : Fin (j + 1) → Bool) :
    candidateCountSeq M n₀ s =
      if s (Fin.last j) then
        semiBisectionBeamCount n₀ (candidateCountSeq M n₀ (Fin.init s))
      else
        candidateCountSeq M n₀ (Fin.init s) -
          semiBisectionBeamCount n₀ (candidateCountSeq M n₀ (Fin.init s)) := rfl

/-- Unfolding `candidateCountSeq` on `Fin.snoc s b`. -/
@[simp, grind =]
lemma candidateCountSeq_snoc (M n₀ : ℕ) {j : ℕ} (s : Fin j → Bool) (b : Bool) :
    candidateCountSeq M n₀ (Fin.snoc s b) =
      if b then
        semiBisectionBeamCount n₀ (candidateCountSeq M n₀ s)
      else
        candidateCountSeq M n₀ s - semiBisectionBeamCount n₀ (candidateCountSeq M n₀ s) := by
  rw [candidateCountSeq_succ, Fin.init_snoc, Fin.snoc_last]

/-- Definitional alias for `candidateCountSeq_succ`. -/
lemma candidateCountSeq_def (M n₀ : ℕ) {j : ℕ} (s : Fin (j + 1) → Bool) :
    candidateCountSeq M n₀ s =
      if s (Fin.last j) then
        semiBisectionBeamCount n₀ (candidateCountSeq M n₀ (Fin.init s))
      else
        candidateCountSeq M n₀ (Fin.init s) -
          semiBisectionBeamCount n₀ (candidateCountSeq M n₀ (Fin.init s)) := rfl

/-- Integer form of the candidate count recurrence (line 804):
$d_{(s, b)} = (2 b - 1) n_s + (1 - b) d_s$. -/
theorem candidateCountSeq_snoc_int_eq (M n₀ : ℕ) {j : ℕ} (s : Fin j → Bool) (b : Bool) :
    (candidateCountSeq M n₀ (Fin.snoc s b) : ℤ) =
      (if b then 1 else -1) * (semiBisectionBeamCount n₀ (candidateCountSeq M n₀ s) : ℤ) +
        (if b then 0 else (candidateCountSeq M n₀ s : ℤ)) := by
  have hle := semiBisectionBeamCount_le n₀ (candidateCountSeq M n₀ s)
  cases b <;> simp [candidateCountSeq_snoc, Nat.cast_sub hle]
  ring

/-- Conservation of total candidate count across all binary branches at horizon $j$:
$\sum_{t \in \{0, 1\}^j} m_t = M$. -/
theorem sum_candidateCountSeq_eq (M n₀ j : ℕ) :
    ∑ t : Fin j → Bool, candidateCountSeq M n₀ t = M := by
  induction j with
  | zero =>
    rw [Fintype.sum_unique, candidateCountSeq_zero]
  | succ j ih =>
    rw [← (Fin.snocEquiv fun _ : Fin (j + 1) ↦ Bool).sum_comp, Fintype.sum_prod_type_right]
    have hpair : ∀ s : Fin j → Bool,
        (∑ b : Bool, candidateCountSeq M n₀ (Fin.snoc s b)) = candidateCountSeq M n₀ s := by
      intro s
      rw [Fintype.sum_bool, candidateCountSeq_snoc, candidateCountSeq_snoc, ite_eq_left rfl,
        ite_eq_right Bool.false_ne_true]
      exact Nat.add_sub_of_le (semiBisectionBeamCount_le n₀ (candidateCountSeq M n₀ s))
    have hcongr : (∑ s : Fin j → Bool, ∑ b : Bool,
        candidateCountSeq M n₀ ((Fin.snocEquiv fun _ : Fin (j + 1) ↦ Bool) (b, s))) =
        ∑ s : Fin j → Bool, candidateCountSeq M n₀ s :=
      Finset.sum_congr rfl fun s _ ↦ hpair s
    exact hcongr.trans ih

/-- **Active-branch set cardinality theorem**: if at every step $k \in \mathrm{Fin}\,j$ the probed
subset $E_k$ is chosen as a subset of the active candidate set
$\mathcal{B}_{z^k}(E_{\le k})$ with cardinality
$\mathrm{semiBisectionBeamCount}(n_0, |\mathcal{B}_{z^k}(E_{\le k})|)$, then along the active
feedback branch $t^j = z^j$ the true alignment candidate set has cardinality
$|\mathcal{B}_{z^j}(E)| = \mathrm{candidateCountSeq}(M, n_0, z^j)$. -/
theorem card_trueAlignmentCandidateSet_active_branch {M n₀ j : ℕ}
    (E : Fin j → Finset (Fin M)) (z : Fin j → Bool)
    (hsub : ∀ k : Fin j,
      E k ⊆ trueAlignmentCandidateSet
        (fun i : Fin k.1 ↦ E ⟨i.1, i.2.trans k.2⟩)
        (fun i : Fin k.1 ↦ z ⟨i.1, i.2.trans k.2⟩))
    (hcard : ∀ k : Fin j,
      (E k).card = semiBisectionBeamCount n₀
        (trueAlignmentCandidateSet
          (fun i : Fin k.1 ↦ E ⟨i.1, i.2.trans k.2⟩)
          (fun i : Fin k.1 ↦ z ⟨i.1, i.2.trans k.2⟩)).card) :
    (trueAlignmentCandidateSet E z).card = candidateCountSeq M n₀ z := by
  induction j with
  | zero =>
    simp
  | succ j ih =>
    have hsub_init : ∀ k : Fin j,
        Fin.init E k ⊆ trueAlignmentCandidateSet
          (fun i : Fin k.1 ↦ Fin.init E ⟨i.1, i.2.trans k.2⟩)
          (fun i : Fin k.1 ↦ Fin.init z ⟨i.1, i.2.trans k.2⟩) := fun k ↦ hsub k.castSucc
    have hcard_init : ∀ k : Fin j,
        (Fin.init E k).card = semiBisectionBeamCount n₀
          (trueAlignmentCandidateSet
            (fun i : Fin k.1 ↦ Fin.init E ⟨i.1, i.2.trans k.2⟩)
            (fun i : Fin k.1 ↦ Fin.init z ⟨i.1, i.2.trans k.2⟩)).card := fun k ↦ hcard k.castSucc
    have ih_eq := ih (Fin.init E) (Fin.init z) hsub_init hcard_init
    have hsub_last : E (Fin.last j) ⊆ trueAlignmentCandidateSet (Fin.init E) (Fin.init z) :=
      hsub (Fin.last j)
    have hcard_last : (E (Fin.last j)).card =
        semiBisectionBeamCount n₀ (trueAlignmentCandidateSet (Fin.init E) (Fin.init z)).card :=
      hcard (Fin.last j)
    rw [trueAlignmentCandidateSet_succ, candidateCountSeq_succ]
    cases hz : z (Fin.last j)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Finset.card_sdiff_of_subset hsub_last, hcard_last, ih_eq]
    · simp only [↓reduceIte]
      rw [Finset.inter_eq_right.2 hsub_last, hcard_last, ih_eq]

/-- **Off-branch empty intersection theorem**: for any off-branch indicator prefix $t \ne z$, since
$E_j \subseteq \mathcal{B}_z(E)$ and $\mathcal{B}_t(E)$ is disjoint from $\mathcal{B}_z(E)$,
appending $t_j = \mathrm{true}$ yields $\mathcal{B}_{(t, \mathrm{true})}(E, E_j) = \emptyset$. -/
theorem trueAlignmentCandidateSet_snoc_true_eq_empty_of_ne {M j : ℕ}
    (E : Fin j → Finset (Fin M)) (Ej : Finset (Fin M))
    {z t : Fin j → Bool} (hne : t ≠ z)
    (hsub : Ej ⊆ trueAlignmentCandidateSet E z) :
    trueAlignmentCandidateSet (Fin.snoc E Ej) (Fin.snoc t true) = ∅ := by
  rw [trueAlignmentCandidateSet_snoc, ite_eq_left rfl, ← Finset.disjoint_iff_inter_eq_empty]
  exact (disjoint_trueAlignmentCandidateSet E hne).mono_right hsub

/-- **Off-branch set cardinality theorem ($t_j = \mathrm{true}$)**: for any off-branch prefix
$t \ne z$ and $E_j \subseteq \mathcal{B}_z(E)$,
$|\mathcal{B}_{(t, \mathrm{true})}(E, E_j)| = 0$. -/
theorem card_trueAlignmentCandidateSet_off_branch_true {M j : ℕ}
    (E : Fin j → Finset (Fin M)) (Ej : Finset (Fin M))
    {z t : Fin j → Bool} (hne : t ≠ z)
    (hsub : Ej ⊆ trueAlignmentCandidateSet E z) :
    (trueAlignmentCandidateSet (Fin.snoc E Ej) (Fin.snoc t true)).card = 0 := by
  rw [trueAlignmentCandidateSet_snoc_true_eq_empty_of_ne E Ej hne hsub, Finset.card_empty]

/-- **Off-branch set cardinality theorem ($t_j = \mathrm{false}$)**: for any off-branch prefix
$t \ne z$ and $E_j \subseteq \mathcal{B}_z(E)$, all beams in $\mathcal{B}_t(E)$ remain unprobed at
step $j$, so $|\mathcal{B}_{(t, \mathrm{false})}(E, E_j)| = |\mathcal{B}_t(E)|$. -/
theorem card_trueAlignmentCandidateSet_off_branch_false {M j : ℕ}
    (E : Fin j → Finset (Fin M)) (Ej : Finset (Fin M))
    {z t : Fin j → Bool} (hne : t ≠ z)
    (hsub : Ej ⊆ trueAlignmentCandidateSet E z) :
    (trueAlignmentCandidateSet (Fin.snoc E Ej) (Fin.snoc t false)).card =
      (trueAlignmentCandidateSet E t).card := by
  rw [trueAlignmentCandidateSet_snoc, ite_eq_right Bool.false_ne_true,
    Finset.sdiff_eq_self_of_disjoint ((disjoint_trueAlignmentCandidateSet E hne).mono_right hsub)]

/-- **$\mathsf{Q} = 2$ off-branch discrepancy witness**: for $M = 4$ beams, $n_0 = 2$, and
$\mathsf{Q} = 2$ slots, there exist valid semi-bisection probing sets
$E_0, E_1 \subseteq \mathrm{Fin}\,4$ along the active feedback trajectory
$z = (\mathrm{true}, \mathrm{true})$ such that on the off-branch indicator sequence
$t = (\mathrm{false}, \mathrm{true})$, the tree recurrence gives
$\mathrm{candidateCountSeq}(4, 2, t) = 1$ whereas the true alignment candidate set has cardinality
$|\mathcal{B}_t(E)| = 0$. -/
theorem exists_off_branch_card_ne_candidateCountSeq :
    ∃ (E : Fin 2 → Finset (Fin 4)) (z t : Fin 2 → Bool),
      (∀ k : Fin 2,
        E k ⊆ trueAlignmentCandidateSet
          (fun i : Fin k.1 ↦ E ⟨i.1, i.2.trans k.2⟩)
          (fun i : Fin k.1 ↦ z ⟨i.1, i.2.trans k.2⟩)) ∧
      (∀ k : Fin 2,
        (E k).card = semiBisectionBeamCount 2
          (trueAlignmentCandidateSet
            (fun i : Fin k.1 ↦ E ⟨i.1, i.2.trans k.2⟩)
            (fun i : Fin k.1 ↦ z ⟨i.1, i.2.trans k.2⟩)).card) ∧
      candidateCountSeq 4 2 t = 1 ∧
      (trueAlignmentCandidateSet E t).card = 0 := by
  let E : Fin 2 → Finset (Fin 4) := ![{0, 1}, {0}]
  let z : Fin 2 → Bool := ![true, true]
  let t : Fin 2 → Bool := ![false, true]
  refine ⟨E, z, t, ?_, ?_, ?_, ?_⟩
  · intro k; fin_cases k <;> decide
  · intro k; fin_cases k <;> decide
  · decide
  · decide

end CandidateCounts

/-! ### 2. Multi-Step Feedback Path Transitions & Per-Slot Power Constraint -/

section PowerConstraint

/-- Multi-step feedback path transition probability
$\prod_{j \in \mathrm{Fin}\,\mathsf{Q}} P_{Z_j \mid T_j}(z_j \mid t_j; b_j(z^{j-1}))$ for a
causal feedback-dependent per-beam power allocation
$b : \forall j : \mathrm{Fin}\,\mathsf{Q},
(\mathrm{Fin}\,j.1 \to \mathrm{Bool}) \to \mathbb{R}_{\ge 0}$. -/
def pathFeedbackTransition (q : ℕ) (ν : ℝ) {Q : ℕ}
    (b : ∀ j : Fin Q, (Fin j.1 → Bool) → ℝ≥0) (z t : Fin Q → Bool) : ℝ :=
  ∏ j : Fin Q, binaryFeedbackTransition q ν (b j (fun k ↦ z ⟨k.1, k.2.trans j.2⟩)) (z j) (t j)

/-- Definitional unfolding of `pathFeedbackTransition`. -/
lemma pathFeedbackTransition_def (q : ℕ) (ν : ℝ) {Q : ℕ}
    (b : ∀ j : Fin Q, (Fin j.1 → Bool) → ℝ≥0) (z t : Fin Q → Bool) :
    pathFeedbackTransition q ν b z t =
      ∏ j : Fin Q,
        binaryFeedbackTransition q ν (b j (fun k ↦ z ⟨k.1, k.2.trans j.2⟩)) (z j) (t j) := rfl

/-- At horizon $\mathsf{Q} = 0$, the empty product of transition probabilities equals $1$. -/
@[simp, grind =]
lemma pathFeedbackTransition_zero (q : ℕ) (ν : ℝ)
    (b : ∀ j : Fin 0, (Fin j.1 → Bool) → ℝ≥0) (z t : Fin 0 → Bool) :
    pathFeedbackTransition q ν b z t = 1 := by
  simp [pathFeedbackTransition_def]

/-- Recursive factorization of `pathFeedbackTransition` when appending terminal bits `z_last` and
`t_last` at horizon $\mathsf{Q} + 1$. -/
lemma pathFeedbackTransition_snoc (q : ℕ) (ν : ℝ) {Q : ℕ}
    (b : ∀ j : Fin (Q + 1), (Fin j.1 → Bool) → ℝ≥0)
    (z t : Fin Q → Bool) (z_last t_last : Bool) :
    pathFeedbackTransition q ν b (Fin.snoc z z_last) (Fin.snoc t t_last) =
      pathFeedbackTransition q ν (fun j : Fin Q ↦ b j.castSucc) z t *
        binaryFeedbackTransition q ν (b (Fin.last Q) z) z_last t_last := by
  rw [pathFeedbackTransition_def, Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hpre : (fun k : Fin j.castSucc.1 ↦
          Fin.snoc (α := fun _ : Fin (Q + 1) ↦ Bool) z z_last ⟨k.1, k.2.trans j.castSucc.2⟩) =
        fun k : Fin j.1 ↦ z ⟨k.1, k.2.trans j.2⟩ := by
      funext k
      exact Fin.snoc_castSucc (α := fun _ : Fin (Q + 1) ↦ Bool) z_last z ⟨k.1, k.2.trans j.2⟩
    have hz : Fin.snoc (α := fun _ : Fin (Q + 1) ↦ Bool) z z_last j.castSucc = z j :=
      Fin.snoc_castSucc (α := fun _ : Fin (Q + 1) ↦ Bool) z_last z j
    have ht : Fin.snoc (α := fun _ : Fin (Q + 1) ↦ Bool) t t_last j.castSucc = t j :=
      Fin.snoc_castSucc (α := fun _ : Fin (Q + 1) ↦ Bool) t_last t j
    exact (congrArg₂ (binaryFeedbackTransition q ν (b j.castSucc _)) hz ht).trans (by rw [hpre])
  · have hlast : (fun k : Fin (Fin.last Q).1 ↦
          Fin.snoc (α := fun _ : Fin (Q + 1) ↦ Bool) z z_last ⟨k.1, k.2.trans (Fin.last Q).2⟩) =
        z := by
      funext k
      exact Fin.snoc_castSucc (α := fun _ : Fin (Q + 1) ↦ Bool) z_last z k
    have hz : Fin.snoc (α := fun _ : Fin (Q + 1) ↦ Bool) z z_last (Fin.last Q) = z_last :=
      Fin.snoc_last (α := fun _ : Fin (Q + 1) ↦ Bool) z_last z
    have ht : Fin.snoc (α := fun _ : Fin (Q + 1) ↦ Bool) t t_last (Fin.last Q) = t_last :=
      Fin.snoc_last (α := fun _ : Fin (Q + 1) ↦ Bool) t_last t
    exact (congrArg₂ (binaryFeedbackTransition q ν (b (Fin.last Q) _)) hz ht).trans
      (by rw [hlast])

/-- Every multi-step path transition probability is nonnegative. -/
theorem pathFeedbackTransition_nonneg (q : ℕ) (ν : ℝ) {Q : ℕ}
    (b : ∀ j : Fin Q, (Fin j.1 → Bool) → ℝ≥0) (z t : Fin Q → Bool) :
    0 ≤ pathFeedbackTransition q ν b z t :=
  Finset.prod_nonneg fun j _ ↦ binaryFeedbackTransition_nonneg q ν _ (z j) (t j)

/-- For every fixed true alignment indicator sequence $t \in \{0, 1\}^{\mathsf{Q}}$, the causal
path transition probabilities sum to $1$ over all feedback sequences
$z \in \{0, 1\}^{\mathsf{Q}}$. -/
theorem sum_pathFeedbackTransition (q : ℕ) (ν : ℝ) {Q : ℕ}
    (b : ∀ j : Fin Q, (Fin j.1 → Bool) → ℝ≥0) (t : Fin Q → Bool) :
    ∑ z : Fin Q → Bool, pathFeedbackTransition q ν b z t = 1 := by
  induction Q with
  | zero =>
    rw [Fintype.sum_unique, pathFeedbackTransition_zero]
  | succ Q ih =>
    conv_lhs =>
      arg 2
      ext z
      rw [← Fin.snoc_init_self t]
    rw [← (Fin.snocEquiv fun _ : Fin (Q + 1) ↦ Bool).sum_comp, Fintype.sum_prod_type_right]
    have hstep : ∀ z_init : Fin Q → Bool,
        (∑ z_last : Bool,
          pathFeedbackTransition q ν b
            ((Fin.snocEquiv fun _ : Fin (Q + 1) ↦ Bool) (z_last, z_init))
            (Fin.snoc (Fin.init t) (t (Fin.last Q)))) =
          pathFeedbackTransition q ν (fun j : Fin Q ↦ b j.castSucc) z_init (Fin.init t) := by
      intro z_init
      change (∑ z_last : Bool,
        pathFeedbackTransition q ν b (Fin.snoc z_init z_last)
          (Fin.snoc (Fin.init t) (t (Fin.last Q)))) = _
      simp_rw [pathFeedbackTransition_snoc, ← Finset.mul_sum, sum_binaryFeedbackTransition, mul_one]
    exact (Finset.sum_congr rfl fun z_init _ ↦ hstep z_init).trans
      (ih (fun j : Fin Q ↦ b j.castSucc) (Fin.init t))

/-- Expected probing energy at transmission slot $j \in \mathrm{Fin}\,\mathsf{Q}$ under the
posterior coded beam acquisition scheme (Equation (19)):
$\sum_{z^{j-1}, t^{j-1}} n_{z^{j-1}} b_{z^{j-1}} \frac{m_{t^{j-1}}}{M}
\prod_{k < j} P_{Z_k \mid T_k}(z_k \mid t_k)$. -/
def slotExpectedProbingEnergy (M q : ℕ) (ν : ℝ) {Q : ℕ} (n₀ : ℕ)
    (b : ∀ j : Fin Q, (Fin j.1 → Bool) → ℝ≥0) (j : Fin Q) : ℝ :=
  ∑ z : Fin j.1 → Bool, ∑ t : Fin j.1 → Bool,
    (semiBisectionBeamCount n₀ (candidateCountSeq M n₀ z) : ℝ) * (b j z : ℝ) *
      ((candidateCountSeq M n₀ t : ℝ) / (M : ℝ)) *
      pathFeedbackTransition q ν (fun k : Fin j.1 ↦ b ⟨k.1, k.2.trans j.2⟩) z t

/-- Definitional unfolding of `slotExpectedProbingEnergy`. -/
lemma slotExpectedProbingEnergy_def (M q : ℕ) (ν : ℝ) {Q : ℕ} (n₀ : ℕ)
    (b : ∀ j : Fin Q, (Fin j.1 → Bool) → ℝ≥0) (j : Fin Q) :
    slotExpectedProbingEnergy M q ν n₀ b j =
      ∑ z : Fin j.1 → Bool, ∑ t : Fin j.1 → Bool,
        (semiBisectionBeamCount n₀ (candidateCountSeq M n₀ z) : ℝ) * (b j z : ℝ) *
          ((candidateCountSeq M n₀ t : ℝ) / (M : ℝ)) *
          pathFeedbackTransition q ν (fun k : Fin j.1 ↦ b ⟨k.1, k.2.trans j.2⟩) z t := rfl

/-- The expected probing energy at every transmission slot is nonnegative. -/
theorem slotExpectedProbingEnergy_nonneg (M q : ℕ) (ν : ℝ) {Q : ℕ} (n₀ : ℕ)
    (b : ∀ j : Fin Q, (Fin j.1 → Bool) → ℝ≥0) (j : Fin Q) :
    0 ≤ slotExpectedProbingEnergy M q ν n₀ b j :=
  Finset.sum_nonneg fun z _ ↦ Finset.sum_nonneg fun t _ ↦
    mul_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg (b j z)))
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      (pathFeedbackTransition_nonneg q ν _ z t)

/-- At the initial slot $j = 0$ (for $M > 0$), the expected probing energy simplifies to
$n_{z^0} b_{z^0}$. -/
theorem slotExpectedProbingEnergy_zero {M : ℕ} (hM : 0 < M) (q : ℕ) (ν : ℝ) {Q : ℕ}
    (hQ : 0 < Q) (n₀ : ℕ) (b : ∀ j : Fin Q, (Fin j.1 → Bool) → ℝ≥0) :
    slotExpectedProbingEnergy M q ν n₀ b ⟨0, hQ⟩ =
      (semiBisectionBeamCount n₀ M : ℝ) * (b ⟨0, hQ⟩ Fin.elim0 : ℝ) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [slotExpectedProbingEnergy_def]
  change ∑ z : Fin 0 → Bool, ∑ t : Fin 0 → Bool,
    (semiBisectionBeamCount n₀ (candidateCountSeq M n₀ z) : ℝ) * (b ⟨0, hQ⟩ z : ℝ) *
      ((candidateCountSeq M n₀ t : ℝ) / (M : ℝ)) *
      pathFeedbackTransition q ν (fun k : Fin 0 ↦ b ⟨k.1, k.2.trans hQ⟩) z t = _
  rw [Fintype.sum_unique, Fintype.sum_unique, candidateCountSeq_zero,
    pathFeedbackTransition_zero, div_self hM0, mul_one, mul_one]
  congr 2

/-- Per-slot short-term power feasibility for the posterior coded beam acquisition scheme
(Equation (19)): at every slot $j \in \mathrm{Fin}\,\mathsf{Q}$,
`slotExpectedProbingEnergy` does not exceed $q B$. -/
def IsPosteriorPowerFeasible (M q : ℕ) (ν B : ℝ) {Q : ℕ} (n₀ : ℕ)
    (b : ∀ j : Fin Q, (Fin j.1 → Bool) → ℝ≥0) : Prop :=
  ∀ j : Fin Q, slotExpectedProbingEnergy M q ν n₀ b j ≤ (q : ℝ) * B

/-- Definitional unfolding of `IsPosteriorPowerFeasible`. -/
lemma isPosteriorPowerFeasible_def (M q : ℕ) (ν B : ℝ) {Q : ℕ} (n₀ : ℕ)
    (b : ∀ j : Fin Q, (Fin j.1 → Bool) → ℝ≥0) :
    IsPosteriorPowerFeasible M q ν B n₀ b =
      (∀ j : Fin Q, slotExpectedProbingEnergy M q ν n₀ b j ≤ (q : ℝ) * B) := rfl

/-- Pointwise characterization of `IsPosteriorPowerFeasible`. -/
@[simp, grind =]
lemma isPosteriorPowerFeasible_iff (M q : ℕ) (ν B : ℝ) {Q : ℕ} (n₀ : ℕ)
    (b : ∀ j : Fin Q, (Fin j.1 → Bool) → ℝ≥0) :
    IsPosteriorPowerFeasible M q ν B n₀ b ↔
      ∀ j : Fin Q, slotExpectedProbingEnergy M q ν n₀ b j ≤ (q : ℝ) * B := Iff.rfl

end PowerConstraint

/-! ### 3. Closed-Loop Semi-Bisection Probing Policy in `SystemModel` -/

section ClosedLoopProbingPolicy

/-- Canonical deterministic selection of the $n$ lowest-indexed beams from a candidate set
$S \subseteq \mathrm{Fin}\,M$, defined recursively by adjoining `S.min'` when $S$ is nonempty. -/
def selectLowestBeams {M : ℕ} : ℕ → Finset (Fin M) → Finset (Fin M)
  | 0, _ => ∅
  | n + 1, S =>
    if h : S.Nonempty then
      insert (S.min' h) (selectLowestBeams n (S.erase (S.min' h)))
    else ∅

/-- Selecting $0$ lowest-indexed beams returns the empty set. -/
@[simp, grind =]
lemma selectLowestBeams_zero {M : ℕ} (S : Finset (Fin M)) :
    selectLowestBeams 0 S = ∅ := rfl

/-- Recursive step of `selectLowestBeams`. -/
lemma selectLowestBeams_succ {M : ℕ} (n : ℕ) (S : Finset (Fin M)) :
    selectLowestBeams (n + 1) S =
      if h : S.Nonempty then
        insert (S.min' h) (selectLowestBeams n (S.erase (S.min' h)))
      else ∅ := rfl

/-- `selectLowestBeams n S` is always a subset of $S$. -/
theorem selectLowestBeams_subset {M : ℕ} (n : ℕ) (S : Finset (Fin M)) :
    selectLowestBeams n S ⊆ S := by
  induction n generalizing S with
  | zero => exact Finset.empty_subset S
  | succ n ih =>
    rw [selectLowestBeams]
    split_ifs with h
    · exact Finset.insert_subset (Finset.min'_mem S h)
        ((ih (S.erase (S.min' h))).trans (Finset.erase_subset _ S))
    · exact Finset.empty_subset S

/-- Whenever $n \le |S|$, `selectLowestBeams n S` has exact cardinality $n$. -/
theorem card_selectLowestBeams {M : ℕ} (n : ℕ) (S : Finset (Fin M)) (hn : n ≤ S.card) :
    (selectLowestBeams n S).card = n := by
  induction n generalizing S with
  | zero => rfl
  | succ n ih =>
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    rw [selectLowestBeams, dite_eq_left hne]
    have hnotmem : S.min' hne ∉ selectLowestBeams n (S.erase (S.min' hne)) := fun hm ↦
      (Finset.mem_erase.1 (selectLowestBeams_subset n _ hm)).1 rfl
    have hcard_erase : n ≤ (S.erase (S.min' hne)).card := by
      rw [Finset.card_erase_of_mem (Finset.min'_mem S hne)]
      omega
    rw [Finset.card_insert_of_notMem hnotmem, ih _ hcard_erase]

/-- Closed-loop sequence of probed beam subsets $E_0(z), \dots, E_{j-1}(z)$ generated by
iteratively selecting `semiBisectionBeamCount n₀ |B_{z^{k-1}}|` beams from the active candidate
branch $\mathcal{B}_{z^{k-1}}$. -/
def closedLoopProbingSets (M n₀ : ℕ) : ∀ {j : ℕ}, (Fin j → Bool) → Fin j → Finset (Fin M)
  | 0, _ => Fin.elim0
  | _ + 1, z =>
    let E_prev := closedLoopProbingSets M n₀ (Fin.init z)
    let B_prev := trueAlignmentCandidateSet E_prev (Fin.init z)
    Fin.snoc E_prev (selectLowestBeams (semiBisectionBeamCount n₀ B_prev.card) B_prev)

/-- Restricting `closedLoopProbingSets` to `Fin.init` recovers `closedLoopProbingSets` on
`Fin.init z`. -/
@[simp]
lemma init_closedLoopProbingSets (M n₀ : ℕ) {j : ℕ} (z : Fin (j + 1) → Bool) :
    Fin.init (closedLoopProbingSets M n₀ z) = closedLoopProbingSets M n₀ (Fin.init z) := by
  rw [closedLoopProbingSets, Fin.init_snoc]

/-- Prefix coherence of `closedLoopProbingSets`. -/
lemma closedLoopProbingSets_prefix (M n₀ : ℕ) {j : ℕ} (z : Fin j → Bool) (k : Fin j) :
    (fun i : Fin k.1 ↦ closedLoopProbingSets M n₀ z ⟨i.1, i.2.trans k.2⟩) =
      closedLoopProbingSets M n₀ (fun i : Fin k.1 ↦ z ⟨i.1, i.2.trans k.2⟩) := by
  induction j with
  | zero => exact Fin.elim0 k
  | succ j ih =>
    refine Fin.lastCases ?_ ?_ k
    · have hz_init : (fun i : Fin (Fin.last j).1 ↦ z ⟨i.1, i.2.trans (Fin.last j).2⟩) =
          Fin.init z := rfl
      rw [hz_init]
      funext i
      change Fin.init (closedLoopProbingSets M n₀ z) i = _
      rw [init_closedLoopProbingSets]
    · intro k₀
      have hpre_E : (fun i : Fin k₀.castSucc.1 ↦
            closedLoopProbingSets M n₀ z ⟨i.1, i.2.trans k₀.castSucc.2⟩) =
          fun i : Fin k₀.1 ↦ Fin.init (closedLoopProbingSets M n₀ z) ⟨i.1, i.2.trans k₀.2⟩ := rfl
      have hpre_z : (fun i : Fin k₀.castSucc.1 ↦ z ⟨i.1, i.2.trans k₀.castSucc.2⟩) =
          fun i : Fin k₀.1 ↦ Fin.init z ⟨i.1, i.2.trans k₀.2⟩ := rfl
      rw [hpre_E, init_closedLoopProbingSets, hpre_z]
      exact ih (Fin.init z) k₀

/-- At every step $k$, `closedLoopProbingSets` selects a subset of the active branch candidate
set. -/
theorem closedLoopProbingSets_subset (M n₀ : ℕ) {j : ℕ} (z : Fin j → Bool) (k : Fin j) :
    closedLoopProbingSets M n₀ z k ⊆
      trueAlignmentCandidateSet
        (fun i : Fin k.1 ↦ closedLoopProbingSets M n₀ z ⟨i.1, i.2.trans k.2⟩)
        (fun i : Fin k.1 ↦ z ⟨i.1, i.2.trans k.2⟩) := by
  induction j with
  | zero => exact Fin.elim0 k
  | succ j ih =>
    refine Fin.lastCases ?_ ?_ k
    · rw [closedLoopProbingSets_prefix]
      have hz_init : (fun i : Fin (Fin.last j).1 ↦ z ⟨i.1, i.2.trans (Fin.last j).2⟩) =
          Fin.init z := rfl
      rw [hz_init, closedLoopProbingSets, Fin.snoc_last]
      exact selectLowestBeams_subset _ _
    · intro k₀
      have hk_eq : closedLoopProbingSets M n₀ z k₀.castSucc =
          closedLoopProbingSets M n₀ (Fin.init z) k₀ := by
        change Fin.init (closedLoopProbingSets M n₀ z) k₀ = _
        rw [init_closedLoopProbingSets]
      rw [closedLoopProbingSets_prefix, hk_eq]
      have hz_pre : (fun i : Fin k₀.castSucc.1 ↦ z ⟨i.1, i.2.trans k₀.castSucc.2⟩) =
          fun i : Fin k₀.1 ↦ Fin.init z ⟨i.1, i.2.trans k₀.2⟩ := rfl
      rw [hz_pre, ← closedLoopProbingSets_prefix]
      exact ih (Fin.init z) k₀

/-- At every step $k$, `closedLoopProbingSets` probes exactly `semiBisectionBeamCount` beams. -/
theorem card_closedLoopProbingSets (M n₀ : ℕ) {j : ℕ} (z : Fin j → Bool) (k : Fin j) :
    (closedLoopProbingSets M n₀ z k).card =
      semiBisectionBeamCount n₀
        (trueAlignmentCandidateSet
          (fun i : Fin k.1 ↦ closedLoopProbingSets M n₀ z ⟨i.1, i.2.trans k.2⟩)
          (fun i : Fin k.1 ↦ z ⟨i.1, i.2.trans k.2⟩)).card := by
  induction j with
  | zero => exact Fin.elim0 k
  | succ j ih =>
    refine Fin.lastCases ?_ ?_ k
    · rw [closedLoopProbingSets_prefix]
      have hz_init : (fun i : Fin (Fin.last j).1 ↦ z ⟨i.1, i.2.trans (Fin.last j).2⟩) =
          Fin.init z := rfl
      rw [hz_init, closedLoopProbingSets, Fin.snoc_last]
      exact card_selectLowestBeams _ _ (semiBisectionBeamCount_le n₀ _)
    · intro k₀
      have hk_eq : closedLoopProbingSets M n₀ z k₀.castSucc =
          closedLoopProbingSets M n₀ (Fin.init z) k₀ := by
        change Fin.init (closedLoopProbingSets M n₀ z) k₀ = _
        rw [init_closedLoopProbingSets]
      rw [closedLoopProbingSets_prefix, hk_eq]
      have hz_pre : (fun i : Fin k₀.castSucc.1 ↦ z ⟨i.1, i.2.trans k₀.castSucc.2⟩) =
          fun i : Fin k₀.1 ↦ Fin.init z ⟨i.1, i.2.trans k₀.2⟩ := rfl
      rw [hz_pre, ← closedLoopProbingSets_prefix]
      exact ih (Fin.init z) k₀

/-- Along the active branch $t = z$, `closedLoopProbingSets` achieves the exact candidate count
`candidateCountSeq M n₀ z`. -/
theorem card_closedLoopProbingSets_active_branch (M n₀ : ℕ) {j : ℕ} (z : Fin j → Bool) :
    (trueAlignmentCandidateSet (closedLoopProbingSets M n₀ z) z).card =
      candidateCountSeq M n₀ z :=
  card_trueAlignmentCandidateSet_active_branch (closedLoopProbingSets M n₀ z) z
    (closedLoopProbingSets_subset M n₀ z) (card_closedLoopProbingSets M n₀ z)

/-- Channel feedback kernel `PMF Bool` induced by probing beam subset $E \subseteq \mathrm{Fin}\,M$
with per-beam power $b \in \mathbb{R}_{\ge 0}$ under parameters $(q, \nu)$. -/
def probedBeamChannelKernel {M : ℕ} (q : ℕ) (ν : ℝ)
    (eb : Finset (Fin M) × ℝ≥0) (s : Fin M) : PMF Bool :=
  binaryFeedbackTransition_PMF q ν eb.2 (decide (s ∈ eb.1))

/-- Pointwise evaluation of `probedBeamChannelKernel` in `ℝ`. -/
@[simp, grind =]
lemma probedBeamChannelKernel_toReal {M : ℕ} (q : ℕ) (ν : ℝ)
    (eb : Finset (Fin M) × ℝ≥0) (s : Fin M) (z : Bool) :
    (probedBeamChannelKernel q ν eb s z).toReal =
      binaryFeedbackTransition q ν eb.2 z (decide (s ∈ eb.1)) :=
  binaryFeedbackTransition_PMF_toReal q ν eb.2 (decide (s ∈ eb.1)) z

/-- Closed-loop causal probing policy in `CausalInputPolicy Q (Finset (Fin M) × P)` (for a finite
power index alphabet `P` mapped to `ℝ≥0`) that at slot $j$ selects
`selectLowestBeams (semiBisectionBeamCount n₀ |B_{z^{j-1}}|) B_{z^{j-1}}` and power index
`b_idx j z_{<j}`. -/
def closedLoopProbingPolicy (M n₀ : ℕ) {Q : ℕ} {P : Type*}
    (b_idx : ∀ j : Fin Q, (Fin j.1 → Bool) → P) :
    CausalInputPolicy Q (Finset (Fin M) × P) :=
  fun j x_prev z_prev ↦
    let B_prev := trueAlignmentCandidateSet (fun k ↦ (x_prev k).1) z_prev
    PMF.pure (selectLowestBeams (semiBisectionBeamCount n₀ B_prev.card) B_prev, b_idx j z_prev)

/-- Pointwise evaluation of `closedLoopProbingPolicy`. -/
@[simp, grind =]
lemma closedLoopProbingPolicy_apply (M n₀ : ℕ) {Q : ℕ} {P : Type*}
    (b_idx : ∀ j : Fin Q, (Fin j.1 → Bool) → P) (j : Fin Q)
    (x_prev : Fin j.1 → Finset (Fin M) × P) (z_prev : Fin j.1 → Bool) :
    closedLoopProbingPolicy M n₀ b_idx j x_prev z_prev =
      let B_prev := trueAlignmentCandidateSet (fun k ↦ (x_prev k).1) z_prev
      PMF.pure (selectLowestBeams (semiBisectionBeamCount n₀ B_prev.card) B_prev,
        b_idx j z_prev) := rfl

/-- **Literal randomized uniform closed-loop probing policy (Section III-B, lines 736–737)**:
at slot $j$, given the candidate set $\mathcal{B}_{z^{j-1}}(\underline{x}^{j-1})$, randomly and
uniformly selects a subset $E_j \subseteq \mathcal{B}_{z^{j-1}}$ of cardinality
`semiBisectionBeamCount n₀ |B_{z^{j-1}}|` together with power index `b_idx j z_{<j}`. -/
def uniformClosedLoopProbingPolicy (M n₀ : ℕ) {Q : ℕ} {P : Type*}
    (b_idx : ∀ j : Fin Q, (Fin j.1 → Bool) → P) :
    CausalInputPolicy Q (Finset (Fin M) × P) :=
  fun j x_prev z_prev ↦
    let B_prev := trueAlignmentCandidateSet (fun k ↦ (x_prev k).1) z_prev
    (PaperLib.PMF.uniformOfFinset
      (B_prev.powersetCard (semiBisectionBeamCount n₀ B_prev.card))
      (Finset.powersetCard_nonempty.2 (semiBisectionBeamCount_le n₀ _))).map
        (fun E ↦ (E, b_idx j z_prev))

/-- Pointwise evaluation of `uniformClosedLoopProbingPolicy`. -/
@[simp, grind =]
lemma uniformClosedLoopProbingPolicy_apply (M n₀ : ℕ) {Q : ℕ} {P : Type*}
    (b_idx : ∀ j : Fin Q, (Fin j.1 → Bool) → P) (j : Fin Q)
    (x_prev : Fin j.1 → Finset (Fin M) × P) (z_prev : Fin j.1 → Bool) :
    uniformClosedLoopProbingPolicy M n₀ b_idx j x_prev z_prev =
      let B_prev := trueAlignmentCandidateSet (fun k ↦ (x_prev k).1) z_prev
      (PaperLib.PMF.uniformOfFinset
        (B_prev.powersetCard (semiBisectionBeamCount n₀ B_prev.card))
        (Finset.powersetCard_nonempty.2 (semiBisectionBeamCount_le n₀ _))).map
          (fun E ↦ (E, b_idx j z_prev)) := rfl

/-- Space-time pilot matrix $X \in \mathbb{C}^{M \times q}$ probing beam subset
$E \subseteq \mathrm{Fin}\,M$ with row energy $b \in \mathbb{R}_{\ge 0}$ on each beam $m \in E$
and $0$ on $m \notin E$. -/
def beamProbingMatrix {M q : ℕ} (E : Finset (Fin M)) (b : ℝ≥0) : Matrix (Fin M) (Fin q) ℂ :=
  Matrix.of fun m _ ↦ if m ∈ E then (Real.sqrt ((b : ℝ) / (q : ℝ)) : ℂ) else 0

/-- Entrywise evaluation of `beamProbingMatrix`. -/
@[simp, grind =]
lemma beamProbingMatrix_apply {M q : ℕ} (E : Finset (Fin M)) (b : ℝ≥0)
    (m : Fin M) (k : Fin q) :
    beamProbingMatrix E b m k = if m ∈ E then (Real.sqrt ((b : ℝ) / (q : ℝ)) : ℂ) else 0 := rfl

private lemma sum_normSq_beamProbingMatrix_row {M q : ℕ} (hq : 0 < q) (E : Finset (Fin M))
    (b : ℝ≥0) (s : Fin M) :
    (∑ k : Fin q, Complex.normSq (beamProbingMatrix (q := q) E b s k)) =
      if s ∈ E then (b : ℝ) else 0 := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  by_cases hs : s ∈ E
  · simp only [beamProbingMatrix_apply, hs, ↓reduceIte, Complex.normSq_ofReal,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (q : ℝ) * (Real.sqrt ((b : ℝ) / (q : ℝ)) * Real.sqrt ((b : ℝ) / (q : ℝ))) = (b : ℝ)
    rw [Real.mul_self_sqrt (div_nonneg (NNReal.coe_nonneg b) (Nat.cast_nonneg q))]
    exact mul_div_cancel₀ (b : ℝ) hq_ne
  · simp [beamProbingMatrix_apply, hs]

/-- **Physical transmit power bridge**:
for $q > 0$, the total slot energy $q \cdot \mathrm{gbpMatrixPower}(X)$ of
`beamProbingMatrix E b` equals $|E| \cdot b$. -/
theorem gbpMatrixPower_beamProbingMatrix {M q : ℕ} (hq : 0 < q) (E : Finset (Fin M)) (b : ℝ≥0) :
    (q : ℝ) * gbpMatrixPower (beamProbingMatrix (q := q) E b) = (E.card : ℝ) * (b : ℝ) := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  rw [gbpMatrixPower_def, ← mul_assoc, mul_inv_cancel₀ hq_ne, one_mul]
  simp_rw [sum_normSq_beamProbingMatrix_row hq E b]
  rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    Finset.sum_const_zero, add_zero, nsmul_eq_mul]

/-- **Physical AWGN feedback kernel bridge**:
for $q > 0$, `gbpMatrixFeedbackPMF ν (beamProbingMatrix E b) s` coincides with
`probedBeamChannelKernel q (2 * ν) (E, 2 * b) s` for every state $s \in \mathrm{Fin}\,M$. -/
theorem gbpMatrixFeedbackPMF_beamProbingMatrix {M q : ℕ} (hq : 0 < q) (ν : ℝ)
    (E : Finset (Fin M)) (b : ℝ≥0) (s : Fin M) :
    gbpMatrixFeedbackPMF ν (beamProbingMatrix (q := q) E b) s =
      probedBeamChannelKernel q (2 * ν) (E, (2 : ℝ≥0) * b) s := by
  rw [gbpMatrixFeedbackPMF_eq_binaryFeedbackTransition_PMF hq ν _ s, probedBeamChannelKernel]
  by_cases hs : s ∈ E
  · have hrow : (⟨2 * ∑ k : Fin q, Complex.normSq (beamProbingMatrix (q := q) E b s k),
        mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)⟩ : ℝ≥0) =
        (2 : ℝ≥0) * b := by
      apply NNReal.eq
      change 2 * ∑ k : Fin q, Complex.normSq (beamProbingMatrix (q := q) E b s k) = 2 * (b : ℝ)
      rw [sum_normSq_beamProbingMatrix_row hq E b, ite_eq_left hs]
    rw [hrow, decide_eq_true hs]
    rcases eq_or_ne b 0 with rfl | hb
    · rw [mul_zero]
      rcases Bool.dichotomy (trueAlignmentIndicator q s (beamProbingMatrix (q := q) E 0)) with
        hT | hT <;> rw [hT]
      · ext z
        refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ z) (PMF.apply_ne_top _ z)).1 ?_
        rw [binaryFeedbackTransition_PMF_toReal q (2 * ν) 0 true z,
          binaryFeedbackTransition_PMF_toReal q (2 * ν) 0 false z]
        have hz0 := noncentralChiSquaredMeasure_zero_noncentrality (2 * (q : ℝ))
        cases z <;> simp [hz0]
    · have hb_pos : 0 < (b : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hb)
      have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.2 hq
      have hne0 : beamProbingMatrix (q := q) E b s ≠ 0 := by
        intro h0
        have hk0 := congrFun h0 ⟨0, hq⟩
        simp only [beamProbingMatrix_apply, hs, ↓reduceIte, Pi.zero_apply,
          Complex.ofReal_eq_zero] at hk0
        exact (Real.sqrt_pos.2 (div_pos hb_pos hq_pos)).ne' hk0
      rw [(trueAlignmentIndicator_eq_true_iff_of_pos hq s _).2 hne0]
  · have hs0 : beamProbingMatrix (q := q) E b s = 0 := by
      ext k; simp [beamProbingMatrix_apply, hs]
    have hrow0 : (⟨2 * ∑ k : Fin q, Complex.normSq (beamProbingMatrix (q := q) E b s k),
        mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)⟩ : ℝ≥0) =
        (0 : ℝ≥0) := by
      apply NNReal.eq
      change 2 * ∑ k : Fin q, Complex.normSq (beamProbingMatrix (q := q) E b s k) = 0
      rw [sum_normSq_beamProbingMatrix_row hq E b, ite_eq_right hs, mul_zero]
    have hT : trueAlignmentIndicator q s (beamProbingMatrix (q := q) E b) = false := by
      rw [Bool.eq_false_iff]
      intro htrue
      exact ((trueAlignmentIndicator_eq_true_iff_of_pos hq s _).1 htrue) hs0
    rw [hrow0, hT, decide_eq_false hs]
    ext z
    refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ z) (PMF.apply_ne_top _ z)).1 ?_
    rw [binaryFeedbackTransition_PMF_toReal q (2 * ν) 0 false z,
      binaryFeedbackTransition_PMF_toReal q (2 * ν) ((2 : ℝ≥0) * b) false z]
    cases z <;> simp

end ClosedLoopProbingPolicy

end Papers.arxiv_2508_20997

end
