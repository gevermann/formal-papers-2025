module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan-Cristian Anghelina, Radu Miculescu,
   Alexandru Mihail, "The canonical projection associated with a mixed possibly infinite
   iterated function system", arXiv:2505.10688, https://arxiv.org/abs/2505.10688. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_10688.PointwiseLimits
public import Papers.arxiv_2505_10688.MixedSystem
public import Papers.arxiv_2505_10688.Preliminaries
import PaperLib.Dynamics.IteratedFunctionSystem.MixedInfinite
import PaperLib.Dynamics.IteratedFunctionSystem.InfiniteProjection
import PaperLib.Dynamics.IteratedFunctionSystem.PostCriticallyFinite

/-!
# Hybrid Limit Maps, Attractor Density, and the Canonical Projection of a Mixed IIFS

This module formalizes the second half of Section 3 (`Code_space_of_mIIFS.tex`, lines 1142–1470)
and Section 4 (lines 1474–1566) of Bogdan-Cristian Anghelina, Radu Miculescu, and Alexandru Mihail,
*"The canonical projection associated with a mixed possibly infinite iterated function system"*
(`arXiv:2505.10688`):

1. **Right-code lifting, hybrid limit maps $\mathcal{A}_\alpha$, and image sets $L_B$**:
   embedding `liftJCode : CodeSpace J → CodeSpace (I ⊕ J)`, recursive tail evaluation
   `evalSigma0Tail`, hybrid evaluation `evalSigma0` on `Sigma0 I J`, the full hybrid limit map
   `hybridLimitMap` on `SigmaCode I J`, nonexpansiveness `lipschitzWith_hybridLimitMap`, and the
   hybrid image set `hybridImageSet` ($L_B$).
2. **Attractor containment and boundedness (`lemma_3_11`)**: inductive point-attractor inclusion
   `pointAttractor_evalSigma0Tail_subset`, `hybridLimitMap_mem_pointAttractor`,
   `hybridLimitMap_mem_setAttractor`, `lemma_3_11` ($\overline{L_B} \subseteq A_B$), boundedness
   `isBounded_hybridImageSet`, and closed-boundedness `isClosedBounded_closure_hybridImageSet`.
3. **Attractor density and uniform asymmetric Hausdorff convergence (`thm_3_12`)**:
   uniform asymmetric Hausdorff convergence `tendsto_iSup_asymmHausdorffDist_hybridImageSet` and
   the characterization `thm_3_12` / `thm_3_12_set` ($\overline{L_B} = A_B$).
4. **Canonical projection $\pi : \Sigma(I, J) \times X \to X$**: `canonicalProjection`,
   fiber constancy on $\Sigma_1(I, J)$ (`prop_4_2`, `prop_4_2_subsingleton`,
   `prop_4_2_existsUnique`), shift-prepend equivariance along `tauProd` (`prop_4_3`,
   `prop_4_3_apply`), and attractor density `thm_4_4`
   ($\overline{\pi(\Sigma(I, J) \times B)} = A_B$).

## Main declarations

- `Papers.arxiv_2505_10688.liftJCode`, `Papers.arxiv_2505_10688.liftJCode_tau`,
  `Papers.arxiv_2505_10688.liftJCode_notMem_Sigma1`,
  `Papers.arxiv_2505_10688.lastILen_liftJCode`
- `Papers.arxiv_2505_10688.evalSigma0Tail`, `Papers.arxiv_2505_10688.evalSigma0`,
  `Papers.arxiv_2505_10688.hybridLimitMap`,
  `Papers.arxiv_2505_10688.lipschitzWith_hybridLimitMap`,
  `Papers.arxiv_2505_10688.hybridImageSet`
- `Papers.arxiv_2505_10688.pointAttractor_evalSigma0Tail_subset`,
  `Papers.arxiv_2505_10688.hybridLimitMap_mem_pointAttractor`,
  `Papers.arxiv_2505_10688.hybridLimitMap_mem_setAttractor`,
  `Papers.arxiv_2505_10688.lemma_3_11`,
  `Papers.arxiv_2505_10688.isBounded_hybridImageSet`,
  `Papers.arxiv_2505_10688.nonempty_hybridImageSet`,
  `Papers.arxiv_2505_10688.isClosedBounded_closure_hybridImageSet`
- `Papers.arxiv_2505_10688.tendsto_iSup_asymmHausdorffDist_hybridImageSet`,
  `Papers.arxiv_2505_10688.thm_3_12`, `Papers.arxiv_2505_10688.thm_3_12_set`
- `Papers.arxiv_2505_10688.canonicalProjection`, `Papers.arxiv_2505_10688.prop_4_2`,
  `Papers.arxiv_2505_10688.prop_4_2_subsingleton`,
  `Papers.arxiv_2505_10688.prop_4_2_existsUnique`,
  `Papers.arxiv_2505_10688.tauProd`, `Papers.arxiv_2505_10688.prop_4_3`,
  `Papers.arxiv_2505_10688.prop_4_3_apply`, `Papers.arxiv_2505_10688.thm_4_4`

## Source correspondence

- Hybrid limit map $\mathcal{A}_\alpha$ and image set $L_B$ (`Code_space_of_mIIFS.tex`,
  lines 1142–1172): `liftJCode`, `evalSigma0Tail`, `evalSigma0`, `hybridLimitMap`,
  `hybridImageSet`, `isBounded_hybridImageSet`, `isClosedBounded_closure_hybridImageSet`.
- Lemma 3.11 (lines 1176–1231): `pointAttractor_evalSigma0Tail_subset`,
  `hybridLimitMap_mem_pointAttractor`, `hybridLimitMap_mem_setAttractor`, `lemma_3_11`.
- Theorem 3.12 (lines 1240–1470): `tendsto_iSup_asymmHausdorffDist_hybridImageSet`,
  `thm_3_12`, `thm_3_12_set`.
- Definition 4.1 (lines 1483–1490): `canonicalProjection`.
- Proposition 4.2 (lines 1499–1501): `prop_4_2`, `prop_4_2_subsingleton`,
  `prop_4_2_existsUnique`.
- Proposition 4.3 (lines 1509–1552): `tauProd`, `prop_4_3`, `prop_4_3_apply`.
- Theorem 4.4 (lines 1561–1566): `thm_4_4`.

## Formalization Notes

In Proposition 4.3 (`Code_space_of_mIIFS.tex`, lines 1535–1546), the source proof writes
$f_{i\beta_0}$ uniformly when prepending $i \in I \cup J$ to
$\alpha = \beta_0 \gamma_1 \beta_1 \dots \gamma_n \beta_n \in \Sigma_0(I, J)$. In the boundary case
$\beta_0 = \lambda$ (`σ.head = []`) and $i = j \in J$, `tauProd (.inr j)` absorbs $j$ into
$\gamma_1$ via `prependCode_inr_of_head_eq_nil` (since `[.inr j] ∉ Lambda1 I J`), and equivariance
in `prop_4_3_apply` follows from `limitMap_tau` (Proposition 3.5).
-/

public section

namespace Papers.arxiv_2505_10688

open Set Filter
open scoped NNReal Topology

/-! ### 1. Right-Code Lifting, Hybrid Limit Map $\mathcal{A}_\alpha$, and Image Set $L_B$ -/

section HybridLimitMap

/-- Lift an infinite right-alphabet code `γ : CodeSpace J` into `CodeSpace (I ⊕ J)` via
`Sum.inr`. -/
@[expose] def liftJCode {I J : Type*} (γ : CodeSpace J) : CodeSpace (I ⊕ J) :=
  CodeSpace.ofSeq (fun n ↦ .inr (γ.toSeq n))

/-- Definitional unfolding of `liftJCode`. -/
lemma liftJCode_def {I J : Type*} (γ : CodeSpace J) :
    (liftJCode γ : CodeSpace (I ⊕ J)) = CodeSpace.ofSeq (fun n ↦ .inr (γ.toSeq n)) := rfl

/-- Coordinates of `liftJCode γ`. -/
@[simp, grind =]
lemma liftJCode_toSeq {I J : Type*} (γ : CodeSpace J) (n : ℕ) :
    (liftJCode γ : CodeSpace (I ⊕ J)).toSeq n = .inr (γ.toSeq n) := by
  rw [liftJCode_def, CodeSpace.toSeq_ofSeq]

/-- Prepending `j : J` commutes with `liftJCode` and `tau (.inr j)`. -/
@[simp, grind =]
lemma liftJCode_tau {I J : Type*} (j : J) (γ : CodeSpace J) :
    (liftJCode (tau j γ) : CodeSpace (I ⊕ J)) = tau (.inr j) (liftJCode γ) := by
  apply CodeSpace.toSeq_injective
  ext n
  cases n with
  | zero => simp
  | succ m => simp

private lemma liftJCode_codeConcat {I J : Type*} (w : FiniteWord J) (γ : CodeSpace J) :
    (liftJCode (codeConcat w γ) : CodeSpace (I ⊕ J)) =
      codeConcat (w.map Sum.inr) (liftJCode γ) := by
  induction w with
  | nil => simp
  | cons j u ih =>
    rw [List.map_cons, codeConcat_cons, codeConcat_cons, ← tau_def, ← tau_def,
      liftJCode_tau, ih]

private lemma codePrefix_liftJCode {I J : Type*} (γ : CodeSpace J) (n : ℕ) :
    codePrefix (liftJCode γ : CodeSpace (I ⊕ J)) n = (codePrefix γ n).map Sum.inr := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [codePrefix_succ_append, codePrefix_succ_append, List.map_append, ih]
    rfl

/-- Every lifted right code `liftJCode γ` avoids `Sigma1 I J`. -/
lemma liftJCode_notMem_Sigma1 {I J : Type*} (γ : CodeSpace J) :
    (liftJCode γ : CodeSpace (I ⊕ J)) ∉ Sigma1 I J := by
  intro hmem
  rw [mem_Sigma1_iff, countI_eq_top_iff_forall] at hmem
  obtain ⟨n, _, hn⟩ := hmem 0
  simp at hn

/-- Every lifted right code `liftJCode γ` has `lastILen (liftJCode γ) = 0`. -/
lemma lastILen_liftJCode {I J : Type*} (γ : CodeSpace J) :
    lastILen (liftJCode γ : CodeSpace (I ⊕ J)) = 0 :=
  lastILen_eq_zero_of_forall_not_isLeft fun n ↦ by simp

/-- Recursive evaluation of the alternating tail `Sigma0Tail I J` in the definition of
$\mathcal{A}_\alpha$ for $\alpha \in \Sigma_0(I, J)$. -/
@[expose] noncomputable def evalSigma0Tail {I J X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) : Sigma0Tail I J → X → X
  | .last β _ => wordMap f β
  | .cons β _ γ rest => wordMap f β ∘ limitMap hf (liftJCode γ) ∘ evalSigma0Tail hf rest

/-- Evaluation of `evalSigma0Tail` on a terminal block `.last β hβ`. -/
@[simp, grind =]
lemma evalSigma0Tail_last {I J X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) (β : FiniteWord (I ⊕ J))
    (hβ : β = [] ∨ β ∈ Lambda2 I J) :
    evalSigma0Tail hf (.last β hβ) = wordMap f β := rfl

/-- Evaluation of `evalSigma0Tail` on a `.cons β hβ γ rest` node. -/
@[simp, grind =]
lemma evalSigma0Tail_cons {I J X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) (β : FiniteWord (I ⊕ J))
    (hβ : β ∈ Lambda3 I J) (γ : CodeSpace J) (rest : Sigma0Tail I J) :
    evalSigma0Tail hf (.cons β hβ γ rest) =
      wordMap f β ∘ limitMap hf (liftJCode γ) ∘ evalSigma0Tail hf rest := rfl

/-- Evaluation $\mathcal{A}_\sigma : X \to X$ for an alternating hybrid code `σ : Sigma0 I J`. -/
@[expose] noncomputable def evalSigma0 {I J X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) (σ : Sigma0 I J) : X → X :=
  wordMap f σ.head ∘ limitMap hf (liftJCode σ.γ₁) ∘ evalSigma0Tail hf σ.tail

/-- Definitional unfolding of `evalSigma0`. -/
lemma evalSigma0_def {I J X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) (σ : Sigma0 I J) :
    evalSigma0 hf σ =
      wordMap f σ.head ∘ limitMap hf (liftJCode σ.γ₁) ∘ evalSigma0Tail hf σ.tail := rfl

/-- Pointwise evaluation formula for `evalSigma0`. -/
@[simp, grind =]
lemma evalSigma0_apply {I J X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) (σ : Sigma0 I J) (x : X) :
    evalSigma0 hf σ x =
      wordMap f σ.head (limitMap hf (liftJCode σ.γ₁) (evalSigma0Tail hf σ.tail x)) := rfl

private lemma evalSigma0_ofSingle {I J X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) (β₀ : FiniteWord (I ⊕ J))
    (hβ₀ : β₀ = [] ∨ β₀ ∈ Lambda1 I J) (γ : CodeSpace J) (β₁ : FiniteWord (I ⊕ J))
    (hβ₁ : β₁ = [] ∨ β₁ ∈ Lambda2 I J) (x : X) :
    evalSigma0 hf (Sigma0.ofSingle β₀ hβ₀ γ β₁ hβ₁) x =
      wordMap f β₀ (limitMap hf (liftJCode γ) (wordMap f β₁ x)) := rfl

/-- The hybrid limit map $\mathcal{A}_\alpha : X \to X$ associated with a mixed IIFS `f` and
an element `α : SigmaCode I J`. -/
@[expose] noncomputable def hybridLimitMap {I J X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) (α : SigmaCode I J) : X → X :=
  match α with
  | .inr α₁ => limitMap hf α₁.1
  | .inl σ => evalSigma0 hf σ

/-- Definitional unfolding of `hybridLimitMap`. -/
lemma hybridLimitMap_def {I J X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) (α : SigmaCode I J) :
    hybridLimitMap hf α = match α with | .inr α₁ => limitMap hf α₁.1 | .inl σ => evalSigma0 hf σ :=
  rfl

/-- Evaluation of `hybridLimitMap` on `.inr α₁` (`Sigma1Code I J`). -/
@[simp, grind =]
lemma hybridLimitMap_inr {I J X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) (α₁ : Sigma1Code I J) :
    hybridLimitMap hf (.inr α₁) = limitMap hf α₁.1 := rfl

/-- Evaluation of `hybridLimitMap` on `.inl σ` (`Sigma0 I J`). -/
@[simp, grind =]
lemma hybridLimitMap_inl {I J X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) (σ : Sigma0 I J) :
    hybridLimitMap hf (.inl σ) = evalSigma0 hf σ := rfl

private lemma lipschitzWith_wordMap_one {I J X : Type*} [MetricSpace X] {r : ℝ≥0}
    {f : I ⊕ J → X → X} (hr : IsMIIFSWith r f) (w : FiniteWord (I ⊕ J)) :
    LipschitzWith 1 (wordMap f w) := by
  have hr' : Dynamics.IsMixedIIFSWith r f := (isMIIFSWith_def r f).mp hr
  exact (Dynamics.lipschitzWith_wordMap_countP_left hr' w).weaken
    (pow_le_one₀ r.coe_nonneg (NNReal.coe_lt_one.mpr hr'.lt_one).le)

private lemma lipschitzWith_evalSigma0Tail {I J X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) (t : Sigma0Tail I J) :
    LipschitzWith 1 (evalSigma0Tail hf t) := by
  obtain ⟨r, hr⟩ := isMIIFS_iff.mp hf
  induction t with
  | last β hβ => exact lipschitzWith_wordMap_one hr β
  | cons β hβ γ rest ih =>
    simpa using (lipschitzWith_wordMap_one hr β).comp
      ((lipschitzWith_limitMap hf (liftJCode γ)).comp ih)

/-- Every hybrid limit map `hybridLimitMap hf α : X → X` is nonexpansive (`LipschitzWith 1`). -/
theorem lipschitzWith_hybridLimitMap {I J X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) (α : SigmaCode I J) :
    LipschitzWith 1 (hybridLimitMap hf α) := by
  cases α with
  | inr α₁ => exact lipschitzWith_limitMap hf α₁.1
  | inl σ =>
    obtain ⟨r, hr⟩ := isMIIFS_iff.mp hf
    simpa [evalSigma0_def] using (lipschitzWith_wordMap_one hr σ.head).comp
      ((lipschitzWith_limitMap hf (liftJCode σ.γ₁)).comp (lipschitzWith_evalSigma0Tail hf σ.tail))

/-- The hybrid image set $L_B = \{\mathcal{A}_\alpha(x) \mid \alpha \in \Sigma(I, J),\ x \in B\}$
associated with a mixed IIFS `f` and subset `B : Set X`. -/
@[expose] noncomputable def hybridImageSet {I J X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) (B : Set X) : Set X :=
  {y : X | ∃ α : SigmaCode I J, ∃ x ∈ B, hybridLimitMap hf α x = y}

/-- Definitional unfolding of `hybridImageSet`. -/
lemma hybridImageSet_def {I J X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) (B : Set X) :
    hybridImageSet hf B = {y : X | ∃ α : SigmaCode I J, ∃ x ∈ B, hybridLimitMap hf α x = y} :=
  rfl

/-- Membership characterization for `hybridImageSet`. -/
@[grind =]
lemma mem_hybridImageSet_iff {I J X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) {B : Set X} {y : X} :
    y ∈ hybridImageSet hf B ↔ ∃ α : SigmaCode I J, ∃ x ∈ B, hybridLimitMap hf α x = y :=
  Iff.rfl

end HybridLimitMap

/-! ### 2. Attractor Containment (`lemma_3_11`) and Boundedness of $L_B$ -/

section Lemma311

/-- Point-attractor monotonicity along alternating tails `Sigma0Tail I J`:
`pointAttractor hf (evalSigma0Tail hf t x) ⊆ pointAttractor hf x`. -/
theorem pointAttractor_evalSigma0Tail_subset {I J X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty (I ⊕ J)] {f : I ⊕ J → X → X} (hf : IsMIIFS f) (t : Sigma0Tail I J) (x : X) :
    (pointAttractor hf (evalSigma0Tail hf t x) : Set X) ⊆ (pointAttractor hf x : Set X) := by
  induction t with
  | last β hβ => exact pointAttractor_wordMap_subset hf β x
  | cons β hβ γ rest ih =>
    rw [evalSigma0Tail_cons, Function.comp_apply, Function.comp_apply]
    have h1 := pointAttractor_wordMap_subset hf β
      (limitMap hf (liftJCode γ) (evalSigma0Tail hf rest x))
    have h2 := lemma_3_10 hf (liftJCode γ) (evalSigma0Tail hf rest x)
    exact h1.trans (h2.trans ih)

/-- Every hybrid limit evaluation `hybridLimitMap hf α x` lies in `pointAttractor hf x`. -/
theorem hybridLimitMap_mem_pointAttractor {I J X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty (I ⊕ J)] {f : I ⊕ J → X → X} (hf : IsMIIFS f) (α : SigmaCode I J) (x : X) :
    hybridLimitMap hf α x ∈ (pointAttractor hf x : Set X) := by
  cases α with
  | inr α₁ => exact limitMap_mem_pointAttractor hf α₁.1 x
  | inl σ =>
    rw [hybridLimitMap_inl, evalSigma0_apply, ← limitMap_codeConcat]
    exact pointAttractor_evalSigma0Tail_subset hf σ.tail x
      (limitMap_mem_pointAttractor hf (codeConcat σ.head (liftJCode σ.γ₁))
        (evalSigma0Tail hf σ.tail x))

/-- For any closed-bounded set `B` and `x ∈ B`, `hybridLimitMap hf α x` belongs to
`setAttractor hf B`. -/
theorem hybridLimitMap_mem_setAttractor {I J X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty (I ⊕ J)] {f : I ⊕ J → X → X} (hf : IsMIIFS f) (α : SigmaCode I J)
    {B : Metric.ClosedBoundeds X} {x : X} (hx : x ∈ B) :
    hybridLimitMap hf α x ∈ (setAttractor hf B : Set X) := by
  rw [prop_3_8]
  exact subset_closure (mem_biUnion hx (hybridLimitMap_mem_pointAttractor hf α x))

/-- For every mIIFS `f` and closed-bounded set `B`, the closure of `hybridImageSet hf B` is
contained in `setAttractor hf B`. -/
theorem lemma_3_11 {I J X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty (I ⊕ J)]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) (B : Metric.ClosedBoundeds X) :
    closure (hybridImageSet hf (B : Set X)) ⊆ (setAttractor hf B : Set X) := by
  refine closure_minimal ?_ (setAttractor hf B).isClosed
  rintro _ ⟨α, x, hx, rfl⟩
  exact hybridLimitMap_mem_setAttractor hf α hx

/-- Boundedness of `hybridImageSet hf B` for any bounded subset `B ⊆ X`. -/
theorem isBounded_hybridImageSet {I J X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) {B : Set X} (hB : Bornology.IsBounded B) :
    Bornology.IsBounded (hybridImageSet hf B) := by
  rcases isEmpty_or_nonempty (I ⊕ J) with hEmpty | hNe
  · have hemp : hybridImageSet hf B = ∅ := by
      ext y
      simp only [mem_hybridImageSet_iff, mem_empty_iff_false, iff_false, not_exists]
      intro α x _
      cases α with
      | inl σ => exact hEmpty.false (.inr (σ.γ₁.toSeq 0))
      | inr α₁ =>
        have hinf := mem_Sigma1_iff.mp α₁.2
        obtain ⟨n, _, hn⟩ := (countI_eq_top_iff_forall α₁.1).mp hinf 0
        cases hseq : α₁.1.toSeq n with
        | inl i => exact hEmpty.false (.inl i)
        | inr j => simp [hseq] at hn
    rw [hemp]
    exact Bornology.isBounded_empty
  · rcases B.eq_empty_or_nonempty with rfl | hBne
    · have hemp : hybridImageSet hf ∅ = ∅ := by ext y; simp [mem_hybridImageSet_iff]
      rw [hemp]
      exact Bornology.isBounded_empty
    · let B' : Metric.ClosedBoundeds X :=
        ⟨closure B, Metric.isClosedBounded_iff.mpr ⟨hBne.closure, isClosed_closure, hB.closure⟩⟩
      refine (setAttractor hf B').isBounded.subset ?_
      rintro _ ⟨α, x, hx, rfl⟩
      exact hybridLimitMap_mem_setAttractor hf α (subset_closure hx)

/-- Nonemptiness of `hybridImageSet hf B` when `I ⊕ J` and `B` are nonempty. -/
lemma nonempty_hybridImageSet {I J X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty (I ⊕ J)] {f : I ⊕ J → X → X} (hf : IsMIIFS f) {B : Set X} (hB : B.Nonempty) :
    (hybridImageSet hf B).Nonempty := by
  obtain ⟨x, hx⟩ := hB
  obtain ⟨k₀⟩ := ‹Nonempty (I ⊕ J)›
  have hcode : Nonempty (SigmaCode I J) := by
    cases k₀ with
    | inl i₀ =>
      let α₁ : CodeSpace (I ⊕ J) := CodeSpace.ofSeq (fun _ ↦ .inl i₀)
      have hα₁ : α₁ ∈ Sigma1 I J := by
        rw [mem_Sigma1_iff, countI_eq_top_iff_forall]
        intro N
        exact ⟨N, le_rfl, by simp [α₁]⟩
      exact ⟨.inr ⟨α₁, hα₁⟩⟩
    | inr j₀ =>
      exact ⟨.inl (Sigma0.ofSingle [] (Or.inl rfl) (CodeSpace.ofSeq fun _ ↦ j₀) [] (Or.inl rfl))⟩
  obtain ⟨α⟩ := hcode
  exact ⟨hybridLimitMap hf α x, α, x, hx, rfl⟩

/-- For any closed-bounded set `B` and nonempty `I ⊕ J`, `closure (hybridImageSet hf B)` is
closed and bounded. -/
lemma isClosedBounded_closure_hybridImageSet {I J X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty (I ⊕ J)] {f : I ⊕ J → X → X} (hf : IsMIIFS f) (B : Metric.ClosedBoundeds X) :
    Metric.IsClosedBounded (closure (hybridImageSet hf (B : Set X))) :=
  Metric.isClosedBounded_iff.mpr
    ⟨(nonempty_hybridImageSet hf B.nonempty).closure, isClosed_closure,
      (isBounded_hybridImageSet hf B.isBounded).closure⟩

end Lemma311

/-! ### 3. Attractor Density (`thm_3_12`) and Uniform Asymmetric Hausdorff Convergence -/

section Theorem312

private lemma codeConcat_toSeq_of_le {Θ : Type*} (w : FiniteWord Θ) (β : CodeSpace Θ)
    {m : ℕ} (hm : w.length ≤ m) :
    (codeConcat w β).toSeq m = β.toSeq (m - w.length) := by
  induction w generalizing m with
  | nil => simp
  | cons a u ih =>
    cases m with
    | zero => simp at hm
    | succ k =>
      have hk : u.length ≤ k := by simpa using hm
      rw [codeConcat_cons]
      change Dynamics.seqPrepend a (codeConcat u β).toSeq (k + 1) =
        β.toSeq (k + 1 - (u.length + 1))
      rw [Dynamics.seqPrepend_succ, ih hk, Nat.succ_sub_succ]

private def splitLeadingR {I J : Type*} :
    FiniteWord (I ⊕ J) → FiniteWord J × FiniteWord (I ⊕ J)
  | [] => ([], [])
  | .inl i :: u => ([], .inl i :: u)
  | .inr j :: u =>
    let p := splitLeadingR u
    (j :: p.1, p.2)

private lemma splitLeadingR_append {I J : Type*} (w : FiniteWord (I ⊕ J)) :
    (splitLeadingR w).1.map Sum.inr ++ (splitLeadingR w).2 = w := by
  induction w with
  | nil => rfl
  | cons a u ih =>
    cases a with
    | inl i => rfl
    | inr j =>
      change .inr j :: ((splitLeadingR u).1.map Sum.inr ++ (splitLeadingR u).2) = .inr j :: u
      rw [ih]

private lemma splitLeadingR_snd_mem {I J : Type*} (w : FiniteWord (I ⊕ J)) :
    (splitLeadingR w).2 = [] ∨ (splitLeadingR w).2 ∈ Lambda2 I J := by
  induction w with
  | nil => exact Or.inl rfl
  | cons a u ih =>
    cases a with
    | inl i => exact Or.inr (cons_inl_mem_Lambda2 i u)
    | inr j => exact ih

private lemma length_splitLeadingR_fst_ge {I J : Type*} (a : FiniteWord J)
    (b : FiniteWord (I ⊕ J)) :
    a.length ≤ (splitLeadingR (a.map Sum.inr ++ b)).1.length := by
  induction a with
  | nil => simp
  | cons j u ih =>
    rw [List.map_cons, List.cons_append]
    change u.length + 1 ≤ (splitLeadingR (u.map Sum.inr ++ b)).1.length + 1
    exact Nat.add_le_add_right ih 1

private def splitTrailingR {I J : Type*} (w : FiniteWord (I ⊕ J)) :
    FiniteWord (I ⊕ J) × FiniteWord J :=
  let p := splitLeadingR w.reverse
  (p.2.reverse, p.1.reverse)

private lemma splitTrailingR_append {I J : Type*} (w : FiniteWord (I ⊕ J)) :
    (splitTrailingR w).1 ++ (splitTrailingR w).2.map Sum.inr = w := by
  dsimp [splitTrailingR]
  rw [List.map_reverse, ← List.reverse_append, splitLeadingR_append, List.reverse_reverse]

private lemma splitTrailingR_fst_mem {I J : Type*} (w : FiniteWord (I ⊕ J)) :
    (splitTrailingR w).1 = [] ∨ (splitTrailingR w).1 ∈ Lambda1 I J := by
  dsimp [splitTrailingR]
  rcases splitLeadingR_snd_mem w.reverse with h | h
  · exact Or.inl (by rw [h]; rfl)
  · obtain ⟨i, v, hv⟩ := mem_Lambda2_iff.mp h
    refine Or.inr (mem_Lambda1_iff.mpr ⟨v.reverse, i, ?_⟩)
    rw [hv, List.reverse_cons]

private lemma length_splitTrailingR_snd_ge {I J : Type*} (a : FiniteWord (I ⊕ J))
    (θ : FiniteWord J) :
    θ.length ≤ (splitTrailingR (a ++ θ.map Sum.inr)).2.length := by
  dsimp [splitTrailingR]
  rw [List.length_reverse, List.reverse_append, ← List.map_reverse]
  simpa using length_splitLeadingR_fst_ge θ.reverse a.reverse

private lemma dist_wordMap_limitMap_liftJCode_le_pointRadius {I J X : Type*} [MetricSpace X]
    [CompleteSpace X] {r : ℝ≥0} {f : I ⊕ J → X → X} (hf : IsMIIFS f) (hr : IsMIIFSWith r f)
    (x : X) (γ : CodeSpace J) {β₁ : FiniteWord (I ⊕ J)} (hβ₁ : β₁ = [] ∨ β₁ ∈ Lambda2 I J) :
    dist (wordMap f β₁ x) (limitMap hf (liftJCode γ) (wordMap f β₁ x)) ≤ pointRadius f x := by
  have hr' : Dynamics.IsMixedIIFSWith r f := (isMIIFSWith_def r f).mp hr
  let y₁ := wordMap f β₁ x
  have hstep : ∀ p : ℕ,
      dist y₁ (wordMap f (codePrefix (liftJCode γ : CodeSpace (I ⊕ J)) p) y₁) ≤
        pointRadius f x := fun p ↦ by
    rw [codePrefix_liftJCode]
    set v := codePrefix γ p
    change dist (Dynamics.wordMap f β₁ x)
      (Dynamics.wordMap f (v.map Sum.inr) (Dynamics.wordMap f β₁ x)) ≤ pointRadius f x
    rw [← Function.comp_apply (f := Dynamics.wordMap f (v.map Sum.inr)), ← Dynamics.wordMap_append]
    rcases hβ₁ with rfl | hβ₁_mem
    · simp only [Dynamics.wordMap_nil, List.append_nil]
      exact dist_self_wordMap_le_pointRadius hr (v.map Sum.inr) x
    · obtain ⟨i, u, rfl⟩ := mem_Lambda2_iff.mp hβ₁_mem
      have hmem1 : Dynamics.wordMap f (.inl i :: u) x ∈
          Dynamics.ifsPointOrbit (Dynamics.mixedSandwichMap f) x :=
        Dynamics.wordMap_mem_ifsPointOrbit_mixedSandwichMap_of_exists_inl f x
          ⟨i, List.mem_cons_self⟩
      have hmem2 : Dynamics.wordMap f (v.map Sum.inr ++ .inl i :: u) x ∈
          Dynamics.ifsPointOrbit (Dynamics.mixedSandwichMap f) x :=
        Dynamics.wordMap_mem_ifsPointOrbit_mixedSandwichMap_of_exists_inl f x
          ⟨i, List.mem_append_right _ List.mem_cons_self⟩
      rw [pointRadius_def]
      exact (Metric.dist_le_diam_of_mem (Dynamics.isBounded_ifsPointOrbit_mixedSandwichMap hr' x)
        hmem1 hmem2).trans (Dynamics.diam_ifsPointOrbit_mixedSandwichMap_le_mixedPointRadius f x)
  exact le_of_tendsto
    (tendsto_const_nhds.dist (tendsto_wordMap_codePrefix_limitMap hf (liftJCode γ) y₁))
    (Eventually.of_forall hstep)

private lemma exists_hybridLimitMap_dist_le_of_word {I J X : Type*} [MetricSpace X]
    [CompleteSpace X] {r : ℝ≥0} {f : I ⊕ J → X → X} (hf : IsMIIFS f) (hr : IsMIIFSWith r f)
    (x : X) {n : ℕ} (hn : 1 ≤ n) {w : FiniteWord (I ⊕ J)} (hw : w.length = n) :
    ∃ α : SigmaCode I J,
      dist (wordMap f w x) (hybridLimitMap hf α x) ≤
        (r : ℝ) ^ (Nat.sqrt n - 1) * pointRadius f x := by
  have hr' : Dynamics.IsMixedIIFSWith r f := (isMIIFSWith_def r f).mp hr
  have hr1 : (r : ℝ) ≤ 1 := (NNReal.coe_lt_one.mpr hr'.lt_one).le
  by_cases hcase : Nat.sqrt n ≤ finiteCountI w
  · have hpos : 0 < finiteCountI w := lt_of_lt_of_le (Nat.sqrt_pos.mpr hn) hcase
    rw [finiteCountI_def] at hpos
    obtain ⟨a, ha_mem, ha_left⟩ := List.countP_pos_iff.mp hpos
    cases a with
    | inr j => simp at ha_left
    | inl i₀ =>
      let α₁ : CodeSpace (I ⊕ J) := codeConcat w (CodeSpace.ofSeq fun _ ↦ .inl i₀)
      have hα₁ : α₁ ∈ Sigma1 I J := by
        rw [mem_Sigma1_iff, countI_eq_top_iff_forall]
        intro N
        refine ⟨max N w.length, le_max_left N w.length, ?_⟩
        rw [codeConcat_toSeq_of_le w _ (le_max_right N w.length), CodeSpace.toSeq_ofSeq]
        simp
      refine ⟨.inr ⟨α₁, hα₁⟩, ?_⟩
      rw [hybridLimitMap_inr]
      have hbound := dist_wordMap_codePrefix_limitMap_le hf hr α₁ x w.length
      rw [codePrefix_codeConcat] at hbound
      have hpow : (r : ℝ) ^ (finiteCountI w) ≤ (r : ℝ) ^ (Nat.sqrt n - 1) :=
        pow_le_pow_of_le_one r.coe_nonneg hr1 (le_trans (Nat.sub_le _ 1) hcase)
      exact hbound.trans (mul_le_mul_of_nonneg_right hpow (pointRadius_nonneg f x))
  · push Not at hcase
    set m := Nat.sqrt n - 1
    have hsqrt_pos : 0 < Nat.sqrt n := Nat.sqrt_pos.mpr hn
    have hm1 : m + 1 = Nat.sqrt n := Nat.sub_add_cancel hsqrt_pos
    have hsq : (m + 1) ^ 2 ≤ w.length := by
      rw [hm1, hw, sq]
      exact Nat.sqrt_le n
    have hleft : w.countP Sum.isLeft < m + 1 := by
      rw [hm1, ← finiteCountI_def]
      exact hcase
    obtain ⟨u₁, u₂, θ, hw_eq, hθ⟩ :=
      Dynamics.exists_word_eq_append_map_inr_of_countP_left_lt hsq hleft
    have hθ_ne : θ ≠ [] := fun h ↦ by simp [h] at hθ
    let j₀ : J := θ.head hθ_ne
    let p₀ := splitTrailingR (u₁ ++ θ.map Sum.inr)
    let p₁ := splitLeadingR u₂
    let β₀ := p₀.1
    let γ_pre := p₀.2
    let γ_post := p₁.1
    let β₁ := p₁.2
    have hβ₀ : β₀ = [] ∨ β₀ ∈ Lambda1 I J := splitTrailingR_fst_mem (u₁ ++ θ.map Sum.inr)
    have hβ₁ : β₁ = [] ∨ β₁ ∈ Lambda2 I J := splitLeadingR_snd_mem u₂
    have hw_split : w = β₀ ++ (γ_pre ++ γ_post).map Sum.inr ++ β₁ := by
      dsimp only [β₀, γ_pre, γ_post, β₁, p₀, p₁]
      rw [hw_eq]
      conv_lhs =>
        rw [← splitTrailingR_append (u₁ ++ θ.map Sum.inr), ← splitLeadingR_append u₂]
      simp [List.append_assoc]
    have hlen_mid : m ≤ (γ_pre ++ γ_post).length := by
      have h1 : θ.length ≤ γ_pre.length := length_splitTrailingR_snd_ge u₁ θ
      have h2 : γ_pre.length ≤ (γ_pre ++ γ_post).length := by simp
      omega
    let γ : CodeSpace J := CodeSpace.ofSeq fun _ ↦ j₀
    let σ : Sigma0 I J := Sigma0.ofSingle β₀ hβ₀ (codeConcat (γ_pre ++ γ_post) γ) β₁ hβ₁
    refine ⟨.inl σ, ?_⟩
    rw [hybridLimitMap_inl, evalSigma0_ofSingle, hw_split]
    let y₁ := wordMap f β₁ x
    have hLHS : wordMap f (β₀ ++ (γ_pre ++ γ_post).map Sum.inr ++ β₁) x =
        wordMap f β₀ (wordMap (f ∘ Sum.inr) (γ_pre ++ γ_post) y₁) := by
      change Dynamics.wordMap f (β₀ ++ (γ_pre ++ γ_post).map Sum.inr ++ β₁) x = _
      rw [Dynamics.wordMap_append, Dynamics.wordMap_append, Function.comp_apply,
        Function.comp_apply, Dynamics.wordMap_map_inr]
    have hRHS : wordMap f β₀ (limitMap hf (liftJCode (codeConcat (γ_pre ++ γ_post) γ)) y₁) =
        wordMap f β₀ (wordMap (f ∘ Sum.inr) (γ_pre ++ γ_post) (limitMap hf (liftJCode γ) y₁)) := by
      rw [liftJCode_codeConcat, limitMap_codeConcat]
      change Dynamics.wordMap f β₀ (Dynamics.wordMap f ((γ_pre ++ γ_post).map Sum.inr) _) = _
      rw [Dynamics.wordMap_map_inr]
    rw [hLHS, hRHS]
    have hlip0 := (lipschitzWith_wordMap_one hr β₀).dist_le_mul
      (wordMap (f ∘ Sum.inr) (γ_pre ++ γ_post) y₁)
      (wordMap (f ∘ Sum.inr) (γ_pre ++ γ_post) (limitMap hf (liftJCode γ) y₁))
    rw [NNReal.coe_one, one_mul] at hlip0
    have horb :=
      (Dynamics.isOrbitalIIFSWith_right hr').wordMap_lipschitzOnWith_closure_ifsPointOrbit
        y₁ (γ_pre ++ γ_post)
    have hy₁_mem : y₁ ∈ closure (Dynamics.ifsPointOrbit (f ∘ Sum.inr) y₁) :=
      subset_closure (by simpa using Dynamics.wordMap_mem_ifsPointOrbit (f ∘ Sum.inr) y₁ [])
    have hlim_mem : limitMap hf (liftJCode γ) y₁ ∈
        closure (Dynamics.ifsPointOrbit (f ∘ Sum.inr) y₁) := by
      refine mem_closure_of_tendsto (tendsto_wordMap_codePrefix_limitMap hf (liftJCode γ) y₁)
        (Eventually.of_forall fun p ↦ ?_)
      rw [codePrefix_liftJCode]
      change Dynamics.wordMap f ((codePrefix γ p).map Sum.inr) y₁ ∈ _
      rw [Dynamics.wordMap_map_inr]
      exact Dynamics.wordMap_mem_ifsPointOrbit (f ∘ Sum.inr) y₁ (codePrefix γ p)
    have hlip_mid := horb.dist_le_mul y₁ hy₁_mem (limitMap hf (liftJCode γ) y₁) hlim_mem
    rw [NNReal.coe_pow] at hlip_mid
    have hdist_lim := dist_wordMap_limitMap_liftJCode_le_pointRadius hf hr x γ hβ₁
    have hpow : (r : ℝ) ^ (γ_pre ++ γ_post).length ≤ (r : ℝ) ^ m :=
      pow_le_pow_of_le_one r.coe_nonneg hr1 hlen_mid
    calc dist (wordMap f β₀ (wordMap (f ∘ Sum.inr) (γ_pre ++ γ_post) y₁))
            (wordMap f β₀ (wordMap (f ∘ Sum.inr) (γ_pre ++ γ_post) (limitMap hf (liftJCode γ) y₁)))
        ≤ dist (wordMap (f ∘ Sum.inr) (γ_pre ++ γ_post) y₁)
            (wordMap (f ∘ Sum.inr) (γ_pre ++ γ_post) (limitMap hf (liftJCode γ) y₁)) := hlip0
      _ ≤ (r : ℝ) ^ (γ_pre ++ γ_post).length * dist y₁ (limitMap hf (liftJCode γ) y₁) := hlip_mid
      _ ≤ (r : ℝ) ^ m * pointRadius f x :=
          mul_le_mul hpow hdist_lim dist_nonneg (pow_nonneg r.coe_nonneg m)

private lemma asymmHausdorffDist_iterate_singleton_hybridImageSet_le {I J X : Type*}
    [MetricSpace X] [CompleteSpace X] [Nonempty (I ⊕ J)] {r : ℝ≥0} {f : I ⊕ J → X → X}
    (hf : IsMIIFS f) (hr : IsMIIFSWith r f) {B : Metric.ClosedBoundeds X}
    {x : X} (hx : x ∈ (B : Set X)) {n : ℕ} (hn : 1 ≤ n) :
    Metric.asymmHausdorffDist
        ((fractalOp f hf.isBoundedIFS)^[n] ({x} : Metric.ClosedBoundeds X) : Set X)
        (closure (hybridImageSet hf (B : Set X))) ≤
      (r : ℝ) ^ (Nat.sqrt n - 1) * pointRadius f x := by
  refine Metric.asymmHausdorffDist_le_of_infDist
    (mul_nonneg (pow_nonneg r.coe_nonneg _) (pointRadius_nonneg f x)) fun z hz ↦ ?_
  rw [prop_2_8] at hz
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨z₀, hz₀, hzz₀⟩ := Metric.mem_closure_iff.mp hz δ hδ
  simp only [mem_iUnion, mem_image, Dynamics.mem_wordsOfLength_iff,
    Metric.ClosedBoundeds.coe_singleton, Metric.ClosedBoundeds.singleton_eq, mem_singleton_iff,
    exists_eq_left] at hz₀
  rcases hz₀ with ⟨w, hw, rfl⟩
  obtain ⟨α, hα⟩ := exists_hybridLimitMap_dist_le_of_word hf hr x hn hw
  have hmem : hybridLimitMap hf α x ∈ closure (hybridImageSet hf (B : Set X)) :=
    subset_closure ⟨α, x, hx, rfl⟩
  calc Metric.infDist z (closure (hybridImageSet hf (B : Set X)))
      ≤ dist z (hybridLimitMap hf α x) := Metric.infDist_le_dist_of_mem hmem
    _ ≤ dist z (wordMap f w x) + dist (wordMap f w x) (hybridLimitMap hf α x) :=
        dist_triangle _ _ _
    _ ≤ (r : ℝ) ^ (Nat.sqrt n - 1) * pointRadius f x + δ := by
        linarith [hzz₀.le, hα]

private lemma tendsto_sqrt_sub_one_atTop :
    Tendsto (fun n : ℕ ↦ Nat.sqrt n - 1) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro K
  refine ⟨(K + 1) ^ 2, fun n hn ↦ ?_⟩
  have hsq : K + 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa [sq] using hn)
  omega

/-- Uniform asymmetric Hausdorff convergence of `(fractalOp f _)^[n] {x}` to
`closure (hybridImageSet hf B)` over `x ∈ B`. -/
theorem tendsto_iSup_asymmHausdorffDist_hybridImageSet {I J X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty (I ⊕ J)] {f : I ⊕ J → X → X} (hf : IsMIIFS f)
    (B : Metric.ClosedBoundeds X) :
    Tendsto (fun n : ℕ ↦ ⨆ x ∈ (B : Set X),
        Metric.asymmHausdorffDist
          ((fractalOp f hf.isBoundedIFS)^[n] ({x} : Metric.ClosedBoundeds X) : Set X)
          (closure (hybridImageSet hf (B : Set X))))
      atTop (𝓝 0) := by
  obtain ⟨r, hr⟩ := isMIIFS_iff.mp hf
  have hr1 : (r : ℝ) < 1 := NNReal.coe_lt_one.mpr (isMIIFSWith_iff.mp hr).2.1
  let E : ℕ → ℝ := fun n ↦ (r : ℝ) ^ (Nat.sqrt n - 1) * radiusNB f (B : Set X)
  have htend_E : Tendsto E atTop (𝓝 0) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one r.coe_nonneg hr1).comp
      tendsto_sqrt_sub_one_atTop
    simpa [E] using ht.mul_const (radiusNB f (B : Set X))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_E
    (Eventually.of_forall fun n ↦ Real.iSup_nonneg fun x ↦ by
      by_cases hx : x ∈ (B : Set X) <;> simp [hx, Metric.asymmHausdorffDist_nonneg])
    (eventually_atTop.mpr ⟨1, fun n hn ↦ Real.iSup_le (fun x ↦ by
      by_cases hx : x ∈ (B : Set X)
      · simp only [ciSup_pos hx]
        refine (asymmHausdorffDist_iterate_singleton_hybridImageSet_le hf hr hx hn).trans ?_
        exact mul_le_mul_of_nonneg_left (pointRadius_le_radiusNB hf B.isBounded hx)
          (pow_nonneg r.coe_nonneg _)
      · simp only [ciSup_neg hx, Real.sSup_empty]
        exact mul_nonneg (pow_nonneg r.coe_nonneg _) (radiusNB_nonneg f (B : Set X)))
      (mul_nonneg (pow_nonneg r.coe_nonneg _) (radiusNB_nonneg f (B : Set X)))⟩)

/-- For every mIIFS `f` and closed-bounded set `B`, the closure of `hybridImageSet hf B`
coincides with `setAttractor hf B`. -/
theorem thm_3_12 {I J X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty (I ⊕ J)]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) (B : Metric.ClosedBoundeds X) :
    closure (hybridImageSet hf (B : Set X)) = (setAttractor hf B : Set X) := by
  refine Subset.antisymm (lemma_3_11 hf B) ?_
  rw [prop_3_8]
  refine closure_minimal (iUnion₂_subset fun x hx ↦ ?_) isClosed_closure
  intro y hy
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨r, hr⟩ := isMIIFS_iff.mp hf
  have hr1 : (r : ℝ) < 1 := NNReal.coe_lt_one.mpr (isMIIFSWith_iff.mp hr).2.1
  have htend_dist : Tendsto (fun n : ℕ ↦
      dist ((fractalOp f hf.isBoundedIFS)^[n] ({x} : Metric.ClosedBoundeds X))
        (pointAttractor hf x)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp (tendsto_iterate_singleton_pointAttractor hf x)
  have htend_err : Tendsto (fun n : ℕ ↦ (r : ℝ) ^ (Nat.sqrt n - 1) * pointRadius f x)
      atTop (𝓝 0) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one r.coe_nonneg hr1).comp
      tendsto_sqrt_sub_one_atTop
    simpa using ht.mul_const (pointRadius f x)
  obtain ⟨N₁, hN₁⟩ :=
    (htend_dist.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))).exists_forall_of_atTop
  obtain ⟨N₂, hN₂⟩ :=
    (htend_err.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))).exists_forall_of_atTop
  let n := max 1 (max N₁ N₂)
  have hn1 : 1 ≤ n := le_max_left 1 (max N₁ N₂)
  have hdist_n : dist ((fractalOp f hf.isBoundedIFS)^[n] ({x} : Metric.ClosedBoundeds X))
      (pointAttractor hf x) < ε / 3 :=
    hN₁ n ((le_max_left N₁ N₂).trans (le_max_right 1 _))
  have herr_n : (r : ℝ) ^ (Nat.sqrt n - 1) * pointRadius f x < ε / 3 :=
    hN₂ n ((le_max_right N₁ N₂).trans (le_max_right 1 _))
  rw [Metric.ClosedBoundeds.dist_eq] at hdist_n
  obtain ⟨z, hz, hyz⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hy
    (by rwa [Metric.hausdorffDist_comm])
    ((pointAttractor hf x).hausdorffEDist_ne_top
      ((fractalOp f hf.isBoundedIFS)^[n] ({x} : Metric.ClosedBoundeds X)))
  rw [prop_2_8] at hz
  obtain ⟨z₀, hz₀, hzz₀⟩ := Metric.mem_closure_iff.mp hz (ε / 3) (by positivity)
  simp only [mem_iUnion, mem_image, Dynamics.mem_wordsOfLength_iff,
    Metric.ClosedBoundeds.coe_singleton, Metric.ClosedBoundeds.singleton_eq, mem_singleton_iff,
    exists_eq_left] at hz₀
  rcases hz₀ with ⟨w, hw, rfl⟩
  obtain ⟨α, hα⟩ := exists_hybridLimitMap_dist_le_of_word hf hr x hn1 hw
  refine ⟨hybridLimitMap hf α x, ⟨α, x, hx, rfl⟩, ?_⟩
  calc dist y (hybridLimitMap hf α x)
      ≤ dist y z + dist z (hybridLimitMap hf α x) := dist_triangle _ _ _
    _ ≤ dist y z + (dist z (wordMap f w x) + dist (wordMap f w x) (hybridLimitMap hf α x)) :=
        add_le_add le_rfl (dist_triangle _ _ _)
    _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add hyz (add_lt_add hzz₀ (hα.trans_lt herr_n))
    _ = ε := by ring

/-- Explicit set-comprehension form of the attractor density identity:
`closure {hybridLimitMap hf α x | (α : SigmaCode I J) (x ∈ (B : Set X))} = setAttractor hf B`. -/
theorem thm_3_12_set {I J X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty (I ⊕ J)]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) (B : Metric.ClosedBoundeds X) :
    closure {hybridLimitMap hf α x | (α : SigmaCode I J) (x ∈ (B : Set X))} =
      (setAttractor hf B : Set X) := by
  have heq : {hybridLimitMap hf α x | (α : SigmaCode I J) (x ∈ (B : Set X))} =
      hybridImageSet hf (B : Set X) := rfl
  rw [heq, thm_3_12 hf B]

end Theorem312

/-! ### 4. The Canonical Projection Associated with an mIIFS -/

section CanonicalProjection

/-- The canonical projection $\pi : \Sigma(I, J) \times X \to X$ associated with a mixed IIFS
`f`, sending `(α, x)` to `hybridLimitMap hf α x`. -/
@[expose] noncomputable def canonicalProjection {I J X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) (p : SigmaCode I J × X) : X :=
  hybridLimitMap hf p.1 p.2

/-- Definitional unfolding of `canonicalProjection`. -/
lemma canonicalProjection_def {I J X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) (p : SigmaCode I J × X) :
    canonicalProjection hf p = hybridLimitMap hf p.1 p.2 := rfl

/-- Evaluation of `canonicalProjection` on an explicit pair `(α, x)`. -/
@[simp, grind =]
lemma canonicalProjection_mk {I J X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) (α : SigmaCode I J) (x : X) :
    canonicalProjection hf (α, x) = hybridLimitMap hf α x := rfl

/-- Fiber constancy on `Sigma1Code I J`: for every `α : Sigma1Code I J`,
`canonicalProjection hf (.inr α, x₁) = canonicalProjection hf (.inr α, x₂)` for all `x₁, x₂ : X`.
-/
theorem prop_4_2 {I J X : Type*} [MetricSpace X] [CompleteSpace X] {f : I ⊕ J → X → X}
    (hf : IsMIIFS f) (α : Sigma1Code I J) (x₁ x₂ : X) :
    canonicalProjection hf (.inr α, x₁) = canonicalProjection hf (.inr α, x₂) :=
  prop_3_4_b hf α.2 x₁ x₂

/-- Subsingleton fiber-image form on `Sigma1Code I J`: for every `α : Sigma1Code I J`, the fiber
image `canonicalProjection hf '' ({.inr α} ×ˢ Set.univ)` is a subsingleton. -/
theorem prop_4_2_subsingleton {I J X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) (α : Sigma1Code I J) :
    Set.Subsingleton (canonicalProjection hf '' ({.inr α} ×ˢ (Set.univ : Set X))) := by
  rintro _ ⟨⟨α₁, x₁⟩, hx₁, rfl⟩ _ ⟨⟨α₂, x₂⟩, hx₂, rfl⟩
  simp only [mem_prod, mem_singleton_iff, mem_univ, and_true] at hx₁ hx₂
  subst hx₁
  subst hx₂
  exact prop_4_2 hf α x₁ x₂

/-- Unique-element fiber form on nonempty `X`: for every `α : Sigma1Code I J`, the fiber
`{y | ∃ x : X, canonicalProjection hf (.inr α, x) = y}` has a unique element. -/
theorem prop_4_2_existsUnique {I J X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) (α : Sigma1Code I J) :
    ∃! y : X, ∃ x : X, canonicalProjection hf (.inr α, x) = y := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨canonicalProjection hf (.inr α, x₀), ⟨x₀, rfl⟩, ?_⟩
  rintro y ⟨x, rfl⟩
  exact prop_4_2 hf α x x₀

/-- Product shift-prepend map $\mathbf{\tau}_k : \Sigma(I, J) \times X \to \Sigma(I, J) \times X$
sending `(α, x)` to `(prependCode k α, x)`. -/
@[expose] def tauProd {I J X : Type*} (k : I ⊕ J) (p : SigmaCode I J × X) : SigmaCode I J × X :=
  (prependCode k p.1, p.2)

/-- Definitional unfolding of `tauProd`. -/
lemma tauProd_def {I J X : Type*} (k : I ⊕ J) (p : SigmaCode I J × X) :
    tauProd k p = (prependCode k p.1, p.2) := rfl

/-- Pointwise shift-prepend equivariance for `canonicalProjection`:
`canonicalProjection hf (tauProd k p) = f k (canonicalProjection hf p)`. -/
@[simp, grind =]
theorem prop_4_3_apply {I J X : Type*} [MetricSpace X] [CompleteSpace X] {f : I ⊕ J → X → X}
    (hf : IsMIIFS f) (k : I ⊕ J) (p : SigmaCode I J × X) :
    canonicalProjection hf (tauProd k p) = f k (canonicalProjection hf p) := by
  rcases p with ⟨α, x⟩
  change canonicalProjection hf (prependCode k α, x) = f k (canonicalProjection hf (α, x))
  cases α with
  | inr α₁ =>
    rw [prependCode_inr, canonicalProjection_mk, canonicalProjection_mk,
      hybridLimitMap_inr, hybridLimitMap_inr, limitMap_tau]
  | inl σ =>
    cases k with
    | inl i =>
      rw [prependCode_inl_left, canonicalProjection_mk, canonicalProjection_mk,
        hybridLimitMap_inl, hybridLimitMap_inl, evalSigma0_apply, evalSigma0_apply]
      change Dynamics.wordMap f (.inl i :: σ.head) _ = f (.inl i) (Dynamics.wordMap f σ.head _)
      rw [Dynamics.wordMap_cons, Function.comp_apply]
    | inr j =>
      by_cases hhead : σ.head = []
      · rw [prependCode_inr_of_head_eq_nil j hhead, canonicalProjection_mk, canonicalProjection_mk,
          hybridLimitMap_inl, hybridLimitMap_inl, evalSigma0_apply, evalSigma0_apply, hhead]
        dsimp only
        rw [liftJCode_tau, limitMap_tau]
        change Dynamics.wordMap f [] _ = f (.inr j) (Dynamics.wordMap f [] _)
        simp only [Dynamics.wordMap_nil, id_eq]
      · rw [prependCode_of_head_ne_nil (.inr j) hhead, canonicalProjection_mk,
          canonicalProjection_mk, hybridLimitMap_inl, hybridLimitMap_inl, evalSigma0_apply,
          evalSigma0_apply]
        change Dynamics.wordMap f (.inr j :: σ.head) _ = f (.inr j) (Dynamics.wordMap f σ.head _)
        rw [Dynamics.wordMap_cons, Function.comp_apply]

/-- Functional shift-prepend equivariance
`canonicalProjection hf ∘ tauProd k = f k ∘ canonicalProjection hf` for every `k : I ⊕ J`. -/
theorem prop_4_3 {I J X : Type*} [MetricSpace X] [CompleteSpace X] {f : I ⊕ J → X → X}
    (hf : IsMIIFS f) (k : I ⊕ J) :
    canonicalProjection hf ∘ tauProd k = f k ∘ canonicalProjection hf :=
  funext fun p ↦ prop_4_3_apply hf k p

/-- For every mIIFS `f` and closed-bounded set `B`, the closure of
`canonicalProjection hf '' (Set.univ ×ˢ B)` coincides with `setAttractor hf B`. -/
theorem thm_4_4 {I J X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty (I ⊕ J)]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) (B : Metric.ClosedBoundeds X) :
    closure (canonicalProjection hf '' ((Set.univ : Set (SigmaCode I J)) ×ˢ (B : Set X))) =
      (setAttractor hf B : Set X) := by
  have himg : canonicalProjection hf '' ((Set.univ : Set (SigmaCode I J)) ×ˢ (B : Set X)) =
      hybridImageSet hf (B : Set X) := by
    ext y
    simp only [mem_image, mem_prod, mem_univ, true_and, Prod.exists, canonicalProjection_mk,
      mem_hybridImageSet_iff]
  rw [himg, thm_3_12 hf B]

end CanonicalProjection

end Papers.arxiv_2505_10688
