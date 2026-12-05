module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bixuan Liu, "Identifiability of VAR(1) model in a stationary setting", arXiv:2504.03466,
https://arxiv.org/abs/2504.03466. Original paper copyright (c) 2026 Bixuan Liu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2504_03466.MaximalClasses
public import Papers.arxiv_2504_03466.Model

import PaperLib.Analysis.Analytic.ZeroSet
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Analytic.Constructions

/-!
# Covariance Support, Maximal-Class Reconstruction, and Jacobian Zero Columns

This module formalizes Section 4.2, Section 5.1 (up to the Jacobian rank bounds), and Appendix G of
Bixuan Liu, *"Identifiability of VAR(1) model in a stationary setting"* (`arXiv:2504.03466`):
generic interaction sets `M^P` and `M^S` with Lebesgue-null complements in `edgeSpaceOpen G`,
stationary covariance support characterization and clique-filtering reconstruction of
`maximalClasses G`, support and diagonal non-vanishing of `sigmaOf Λ ω * Λ`, characterization of
null columns of `jacobianMatrix G Λ ω` and zero symbolic numerators `sigmaNumPoly G i j`, general
Jacobian rank bounds `Fintype.card V ≤ (jacobianMatrix G Λ ω).rank ≤ min (nrCount G) (ncPrime G)`,
and a 3-vertex realization on `exampleVeeFinThree`.

## Main declarations

- `Papers.arxiv_2504_03466.pathPersistenceSet`,
  `Papers.arxiv_2504_03466.noSeriesCancellationSet`,
  `Papers.arxiv_2504_03466.genericInteractionSet`,
  `Papers.arxiv_2504_03466.exists_mem_genericInteractionSet`,
  `Papers.arxiv_2504_03466.measure_compl_pathPersistenceSet_eq_zero`,
  `Papers.arxiv_2504_03466.measure_compl_noSeriesCancellationSet_eq_zero`,
  `Papers.arxiv_2504_03466.measure_compl_genericInteractionSet_eq_zero`,
  `Papers.arxiv_2504_03466.ae_mem_pathPersistence_and_noSeriesCancellation`
- `Papers.arxiv_2504_03466.sigmaOf_eq_zero_of_not_sameMaximalClass`,
  `Papers.arxiv_2504_03466.sigmaOf_ne_zero_iff_sameMaximalClass`,
  `Papers.arxiv_2504_03466.sigmaOf_eq_zero_iff_not_sameMaximalClass`,
  `Papers.arxiv_2504_03466.ae_sigmaOf_eq_zero_iff_not_sameMaximalClass`,
  `Papers.arxiv_2504_03466.sigmaNeighborhood`,
  `Papers.arxiv_2504_03466.sigmaNeighborhoodFamily`,
  `Papers.arxiv_2504_03466.sigmaNonCliqueFamily`,
  `Papers.arxiv_2504_03466.maximalClasses_eq_sigmaSupport_sdiff`,
  `Papers.arxiv_2504_03466.ae_maximalClasses_eq_sigmaSupport_sdiff`
- `Papers.arxiv_2504_03466.sigmaOf_mul_eq_zero_of_not_sameMaximalClass`,
  `Papers.arxiv_2504_03466.sigmaOf_mul_ne_zero_iff_sameMaximalClass`,
  `Papers.arxiv_2504_03466.sigmaOf_mul_eq_zero_iff_not_sameMaximalClass`,
  `Papers.arxiv_2504_03466.ae_sigmaOf_mul_eq_zero_iff_not_sameMaximalClass`,
  `Papers.arxiv_2504_03466.sigmaOf_mul_diag_ne_zero`,
  `Papers.arxiv_2504_03466.extJacobian_apply_eq_zero_of_not_sameMaximalClass`,
  `Papers.arxiv_2504_03466.jacobianMatrix_col_eq_zero_of_not_sameMaximalClass`,
  `Papers.arxiv_2504_03466.jacobianMatrix_col_eq_zero_iff_not_sameMaximalClass`,
  `Papers.arxiv_2504_03466.ae_jacobianMatrix_col_eq_zero_iff_not_sameMaximalClass`,
  `Papers.arxiv_2504_03466.sigmaNumPoly_eq_zero_of_not_sameMaximalClass`,
  `Papers.arxiv_2504_03466.sigmaNumPoly_eq_zero_iff_not_sameMaximalClass`,
  `Papers.arxiv_2504_03466.rank_jacobianMatrix_le_min`,
  `Papers.arxiv_2504_03466.card_le_rank_jacobianMatrix`,
  `Papers.arxiv_2504_03466.card_le_rank_jacobianMatrix_and_le_min`,
  `Papers.arxiv_2504_03466.measure_not_rank_jacobianMatrix_bounds_eq_zero`,
  `Papers.arxiv_2504_03466.exists_sigmaSupport_and_rank_exampleVeeFinThree`

## Source correspondence

- `main.tex` (`arXiv:2504.03466`):
  - `\label{lem:M_P_M_S}` & `\label{app:prf_lem_M_P_M_S}`: `pathPersistenceSet`,
    `noSeriesCancellationSet`, `genericInteractionSet`, `exists_mem_genericInteractionSet`,
    `measure_compl_pathPersistenceSet_eq_zero`, `measure_compl_noSeriesCancellationSet_eq_zero`,
    `measure_compl_genericInteractionSet_eq_zero`, `ae_mem_pathPersistence_and_noSeriesCancellation`
  - `\label{prop:supp_sig_maxc}`: `sigmaOf_eq_zero_of_not_sameMaximalClass`,
    `sigmaOf_ne_zero_iff_sameMaximalClass`, `sigmaOf_eq_zero_iff_not_sameMaximalClass`,
    `ae_sigmaOf_eq_zero_iff_not_sameMaximalClass`
  - `\label{thm:set_maxc}` & Section 4.2 Example: `sigmaNeighborhood`, `sigmaNeighborhoodFamily`,
    `sigmaNonCliqueFamily`, `maximalClasses_eq_sigmaSupport_sdiff`,
    `ae_maximalClasses_eq_sigmaSupport_sdiff`,
    `exists_sigmaSupport_and_rank_exampleVeeFinThree`
  - `\label{lem:supp_Sig_Lam_maxc}`: `sigmaOf_mul_eq_zero_of_not_sameMaximalClass`,
    `sigmaOf_mul_ne_zero_iff_sameMaximalClass`, `sigmaOf_mul_eq_zero_iff_not_sameMaximalClass`,
    `ae_sigmaOf_mul_eq_zero_iff_not_sameMaximalClass`, `sigmaOf_mul_diag_ne_zero`
  - `\label{prop:J_G_0}`: `extJacobian_apply_eq_zero_of_not_sameMaximalClass`,
    `jacobianMatrix_col_eq_zero_of_not_sameMaximalClass`,
    `jacobianMatrix_col_eq_zero_iff_not_sameMaximalClass`,
    `ae_jacobianMatrix_col_eq_zero_iff_not_sameMaximalClass`,
    `sigmaNumPoly_eq_zero_of_not_sameMaximalClass`, `sigmaNumPoly_eq_zero_iff_not_sameMaximalClass`
  - `\label{prop:rank_n_n_r_n_c}`: `rank_jacobianMatrix_le_min`, `card_le_rank_jacobianMatrix`,
    `card_le_rank_jacobianMatrix_and_le_min`, `measure_not_rank_jacobianMatrix_bounds_eq_zero`

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory MvPolynomial Relation Set
open scoped Matrix Kronecker Topology

namespace Papers.arxiv_2504_03466

/-! ### 1. Generic Parameter Sets `M^P` and `M^S` -/

section AnalyticPolyHelpers

variable {V : Type*}

private lemma analyticAt_matrixOfEdgeVec_entry (G : Digraph V) [Fintype (EdgeIdx G)]
    (u v : V) (x : EdgeIdx G → ℝ) :
    AnalyticAt ℝ (fun y : EdgeIdx G → ℝ ↦ matrixOfEdgeVec G y u v) x := by
  by_cases huv : G.Adj u v
  · have heq : (fun y : EdgeIdx G → ℝ ↦ matrixOfEdgeVec G y u v) =
        ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EdgeIdx G ↦ ℝ) ⟨(u, v), huv⟩) :=
      funext fun y ↦ matrixOfEdgeVec_apply_of_adj G y huv
    rw [heq]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EdgeIdx G ↦ ℝ) ⟨(u, v), huv⟩).analyticAt
      x
  · have heq : (fun y : EdgeIdx G → ℝ ↦ matrixOfEdgeVec G y u v) = fun _ ↦ 0 :=
      funext fun y ↦ matrixOfEdgeVec_apply_of_not_adj G y huv
    rw [heq]; exact analyticAt_const

private lemma analyticOnNhd_eval_comp {E σ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → σ → ℝ} (hg : ∀ r : σ, AnalyticOnNhd ℝ (fun x ↦ g x r) Set.univ)
    (P : MvPolynomial σ ℝ) :
    AnalyticOnNhd ℝ (fun x : E ↦ MvPolynomial.eval (g x) P) Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    intro x _
    have heq : (fun y : E ↦ MvPolynomial.eval (g y) (MvPolynomial.C a)) = fun _ ↦ a :=
      funext fun _ ↦ by simp
    rw [heq]; exact analyticAt_const
  | add p q hp hq =>
    intro x hx; convert (hp x hx).add (hq x hx) using 1; ext y; simp
  | mul_X p r hp =>
    intro x hx
    have hr : AnalyticAt ℝ (fun y : E ↦ MvPolynomial.eval (g y) (MvPolynomial.X r)) x := by
      convert hg r x hx using 1; ext y; simp
    convert (hp x hx).mul hr using 1; ext y; simp

private lemma analyticOnNhd_eval_paramVecOf_one (G : Digraph V) [Fintype (EdgeIdx G)]
    (P : MvPolynomial (ParamIdx G) ℝ) :
    AnalyticOnNhd ℝ
      (fun x : EdgeIdx G → ℝ ↦ MvPolynomial.eval (paramVecOf G (matrixOfEdgeVec G x) 1) P)
      Set.univ :=
  analyticOnNhd_eval_comp (fun r x _ ↦ by
    rcases r with e | ⟨⟩
    · exact analyticAt_matrixOfEdgeVec_entry G e.1.1 e.1.2 x
    · exact analyticAt_const) P

private lemma analyticOnNhd_eval_paramSpace (G : Digraph V) [Fintype (ParamIdx G)]
    (P : MvPolynomial (ParamIdx G) ℝ) :
    AnalyticOnNhd ℝ (fun θ : ParamIdx G → ℝ ↦ MvPolynomial.eval θ P) Set.univ :=
  analyticOnNhd_eval_comp (fun r θ _ ↦ by
    convert (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ParamIdx G ↦ ℝ) r).analyticAt θ
      using 1; rfl) P
end AnalyticPolyHelpers

section PosConstOpen
variable {V : Type*} [Fintype V]

private lemma exists_const_pos_mem_edgeSpaceOpen (G : Digraph V) :
    ∃ ε > (0 : ℝ), (fun _ : EdgeIdx G ↦ ε) ∈ edgeSpaceOpen G := by
  have hcont : Continuous (fun t : ℝ ↦ (fun _ : EdgeIdx G ↦ t)) :=
    continuous_pi fun _ ↦ continuous_id
  have hmem : {t : ℝ | (fun _ : EdgeIdx G ↦ t) ∈ edgeSpaceOpen G} ∈ 𝓝 (0 : ℝ) :=
    ((isOpen_edgeSpaceOpen G).preimage hcont).mem_nhds (zero_mem_edgeSpaceOpen G)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨δ / 2, half_pos hδ, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
  exact half_lt_self hδ

end PosConstOpen

section GenericParameterSets

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The path-persistence matrix set `M^P`: whenever `j` is reachable from `i` in `G`, `(Λ ^ k) i j`
stays nonzero for all sufficiently large powers `k`. -/
def pathPersistenceSet (G : Digraph V) : Set (Matrix V V ℝ) :=
  {Λ : Matrix V V ℝ |
    ∀ i j : V, Relation.ReflTransGen G.Adj i j → ∃ K : ℕ, ∀ k > K, (Λ ^ k) i j ≠ 0}

lemma pathPersistenceSet_def (G : Digraph V) :
    pathPersistenceSet G =
      {Λ | ∀ i j : V, Relation.ReflTransGen G.Adj i j → ∃ K : ℕ, ∀ k > K, (Λ ^ k) i j ≠ 0} := rfl

@[simp, grind =] theorem mem_pathPersistenceSet_iff {G : Digraph V} {Λ : Matrix V V ℝ} :
    Λ ∈ pathPersistenceSet G ↔
      ∀ i j : V, Relation.ReflTransGen G.Adj i j → ∃ K : ℕ, ∀ k > K, (Λ ^ k) i j ≠ 0 := .rfl

/-- The series non-cancellation matrix set `M^S`: vanishing of the power-series sums defining `Σ`
and `ΣΛ` is equivalent to termwise vanishing across all power indices and intermediate vertices. -/
def noSeriesCancellationSet : Set (Matrix V V ℝ) :=
  {Λ : Matrix V V ℝ |
    (∀ i j : V, (∑' k : ℕ, ∑ a : V, (Λ ^ k) a i * (Λ ^ k) a j = 0 ↔
      ∀ k : ℕ, ∀ a : V, (Λ ^ k) a i * (Λ ^ k) a j = 0)) ∧
    (∀ i j : V, (∑ s : V, ∑' k : ℕ, ∑ l : V, (Λ ^ k) l i * (Λ ^ k) l s * Λ s j = 0 ↔
      ∀ k : ℕ, ∀ s l : V, (Λ ^ k) l i * (Λ ^ k) l s * Λ s j = 0))}

lemma noSeriesCancellationSet_def :
    (noSeriesCancellationSet : Set (Matrix V V ℝ)) =
      {Λ | (∀ i j : V, (∑' k : ℕ, ∑ a : V, (Λ ^ k) a i * (Λ ^ k) a j = 0 ↔
          ∀ k : ℕ, ∀ a : V, (Λ ^ k) a i * (Λ ^ k) a j = 0)) ∧
        (∀ i j : V, (∑ s : V, ∑' k : ℕ, ∑ l : V, (Λ ^ k) l i * (Λ ^ k) l s * Λ s j = 0 ↔
          ∀ k : ℕ, ∀ s l : V, (Λ ^ k) l i * (Λ ^ k) l s * Λ s j = 0))} := rfl

@[simp, grind =] theorem mem_noSeriesCancellationSet_iff {Λ : Matrix V V ℝ} :
    Λ ∈ (noSeriesCancellationSet : Set (Matrix V V ℝ)) ↔
      (∀ i j : V, (∑' k : ℕ, ∑ a : V, (Λ ^ k) a i * (Λ ^ k) a j = 0 ↔
        ∀ k : ℕ, ∀ a : V, (Λ ^ k) a i * (Λ ^ k) a j = 0)) ∧
      (∀ i j : V, (∑ s : V, ∑' k : ℕ, ∑ l : V, (Λ ^ k) l i * (Λ ^ k) l s * Λ s j = 0 ↔
        ∀ k : ℕ, ∀ s l : V, (Λ ^ k) l i * (Λ ^ k) l s * Λ s j = 0)) := .rfl

/-- The generic stationary interaction set `M_G ∩ M^P ∩ M^S`. -/
def genericInteractionSet (G : Digraph V) : Set (Matrix V V ℝ) :=
  interactionSpace G ∩ pathPersistenceSet G ∩ noSeriesCancellationSet

lemma genericInteractionSet_def (G : Digraph V) :
    genericInteractionSet G =
      interactionSpace G ∩ pathPersistenceSet G ∩ noSeriesCancellationSet := rfl

@[simp, grind =] theorem mem_genericInteractionSet_iff {G : Digraph V} {Λ : Matrix V V ℝ} :
    Λ ∈ genericInteractionSet G ↔
      Λ ∈ interactionSpace G ∧ Λ ∈ pathPersistenceSet G ∧ Λ ∈ noSeriesCancellationSet := by
  rw [genericInteractionSet_def, Set.mem_inter_iff, Set.mem_inter_iff, and_assoc]

private lemma pow_nonneg_of_nonneg {A : Matrix V V ℝ} (hA : ∀ i j : V, 0 ≤ A i j) :
    ∀ (k : ℕ) (i j : V), 0 ≤ (A ^ k) i j
  | 0, i, j => by by_cases h : i = j <;> simp [h]
  | k + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (pow_nonneg_of_nonneg hA k i s) (hA s j)

private lemma reflTransGen_of_supportedOn_pow_ne_zero {G : Digraph V} {Λ : Matrix V V ℝ}
    (hΛ : SupportedOn G Λ) :
    ∀ {k : ℕ} {i j : V}, (Λ ^ k) i j ≠ 0 → ReflTransGen G.Adj i j
  | 0, i, j, hne => by
    by_cases hij : i = j
    · exact hij ▸ .refl
    · simp [hij] at hne
  | k + 1, i, j, hne => by
    rw [pow_succ, Matrix.mul_apply] at hne
    obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hadj : G.Adj s j := by
      by_contra hnot; exact right_ne_zero_of_mul hs (supportedOn_iff.mp hΛ s j hnot)
    exact (reflTransGen_of_supportedOn_pow_ne_zero hΛ (left_ne_zero_of_mul hs)).tail hadj

private lemma pow_pos_of_supportedOn_pow_ne_zero {G : Digraph V} {Λ A : Matrix V V ℝ}
    (hΛ : SupportedOn G Λ) (hA_nonneg : ∀ i j : V, 0 ≤ A i j)
    (hA_pos : ∀ i j : V, G.Adj i j → 0 < A i j) :
    ∀ {k : ℕ} {i j : V}, (Λ ^ k) i j ≠ 0 → 0 < (A ^ k) i j
  | 0, i, j, hne => by
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij] at hne
  | k + 1, i, j, hne => by
    rw [pow_succ, Matrix.mul_apply] at hne ⊢
    obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have h1 := pow_pos_of_supportedOn_pow_ne_zero hΛ hA_nonneg hA_pos (left_ne_zero_of_mul hs)
    have h2 : 0 < A s j := hA_pos s j (by
      by_contra hnot; exact right_ne_zero_of_mul hs (supportedOn_iff.mp hΛ s j hnot))
    exact lt_of_lt_of_le (mul_pos h1 h2) (Finset.single_le_sum
      (fun u _ ↦ mul_nonneg (pow_nonneg_of_nonneg hA_nonneg k i u) (hA_nonneg u j))
      (Finset.mem_univ s))

private lemma exists_pow_pos_of_reflTransGen {G : Digraph V} (hloop : HasSelfLoops G)
    {A : Matrix V V ℝ} (hA_nonneg : ∀ i j : V, 0 ≤ A i j)
    (hA_pos : ∀ i j : V, G.Adj i j → 0 < A i j) {i j : V} (hij : ReflTransGen G.Adj i j) :
    ∃ K : ℕ, ∀ k > K, 0 < (A ^ k) i j := by
  have hex : ∃ d : ℕ, 0 < (A ^ d) i j := by
    induction hij with
    | refl => exact ⟨0, by simp⟩
    | @tail u v _ huv ih =>
      obtain ⟨d, hd⟩ := ih
      refine ⟨d + 1, ?_⟩
      rw [pow_succ, Matrix.mul_apply]
      exact lt_of_lt_of_le (mul_pos hd (hA_pos u v huv)) (Finset.single_le_sum
        (fun w _ ↦ mul_nonneg (pow_nonneg_of_nonneg hA_nonneg d i w) (hA_nonneg w v))
        (Finset.mem_univ u))
  obtain ⟨d, hd⟩ := hex
  have hpad : ∀ m : ℕ, 0 < (A ^ (d + m)) i j := fun m ↦ by
    induction m with
    | zero => simpa using hd
    | succ m ihm =>
      rw [← add_assoc, pow_succ, Matrix.mul_apply]
      exact lt_of_lt_of_le (mul_pos ihm (hA_pos j j (hloop.adj j))) (Finset.single_le_sum
        (fun w _ ↦ mul_nonneg (pow_nonneg_of_nonneg hA_nonneg (d + m) i w) (hA_nonneg w j))
        (Finset.mem_univ j))
  exact ⟨d, fun k hk ↦ (Nat.add_sub_of_le hk.le) ▸ hpad (k - d)⟩

private lemma mem_noSeriesCancellationSet_of_nonneg {Λ : Matrix V V ℝ}
    (hρ : realSpectralRadius Λ < 1) (hnonneg : ∀ i j : V, 0 ≤ Λ i j) :
    Λ ∈ noSeriesCancellationSet := by
  have hpow := pow_nonneg_of_nonneg hnonneg
  rw [mem_noSeriesCancellationSet_iff]
  refine ⟨fun i j ↦ ⟨fun hsum k a ↦ ?_, fun hall ↦ by simp [hall]⟩,
    fun i j ↦ ⟨fun hsum k s l ↦ ?_, fun hall ↦ by simp [hall]⟩⟩
  · have hterm : ∀ m : ℕ, 0 ≤ ∑ b : V, (Λ ^ m) b i * (Λ ^ m) b j :=
      fun m ↦ Finset.sum_nonneg fun b _ ↦ mul_nonneg (hpow m b i) (hpow m b j)
    have hk0 : ∑ b : V, (Λ ^ k) b i * (Λ ^ k) b j = 0 :=
      le_antisymm (hsum ▸ (summable_sigmaOf_series hρ i j).le_tsum k fun m _ ↦ hterm m) (hterm k)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      mul_nonneg (hpow k b i) (hpow k b j)).mp hk0 a (Finset.mem_univ a)
  · have hsumm : Summable (fun m : ℕ ↦ ∑ b : V, (Λ ^ m) b i * (Λ ^ m) b s * Λ s j) := by
      simpa only [Finset.sum_mul] using (summable_sigmaOf_series hρ i s).mul_right (Λ s j)
    have hinner : ∀ (u : V) (m : ℕ), 0 ≤ ∑ b : V, (Λ ^ m) b i * (Λ ^ m) b u * Λ u j := fun u m ↦
      Finset.sum_nonneg fun b _ ↦ mul_nonneg (mul_nonneg (hpow m b i) (hpow m b u)) (hnonneg u j)
    have hs0 : ∑' m : ℕ, ∑ b : V, (Λ ^ m) b i * (Λ ^ m) b s * Λ s j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ tsum_nonneg (hinner u)).mp hsum s
        (Finset.mem_univ s)
    have hk0 : ∑ b : V, (Λ ^ k) b i * (Λ ^ k) b s * Λ s j = 0 :=
      le_antisymm (hs0 ▸ hsumm.le_tsum k fun m _ ↦ hinner s m) (hinner s k)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      mul_nonneg (mul_nonneg (hpow k b i) (hpow k b s)) (hnonneg s j)).mp hk0 l
      (Finset.mem_univ l)

/-- Under `HasSelfLoops G`, there exists an edge-weight vector in `edgeSpaceOpen G` whose matrix
lies in `genericInteractionSet G`. -/
theorem exists_mem_genericInteractionSet {G : Digraph V} (hloop : HasSelfLoops G) :
    ∃ x ∈ edgeSpaceOpen G, matrixOfEdgeVec G x ∈ genericInteractionSet G := by
  obtain ⟨ε, hε, hx⟩ := exists_const_pos_mem_edgeSpaceOpen G
  let x₀ : EdgeIdx G → ℝ := fun _ ↦ ε
  have hnonneg : ∀ i j : V, 0 ≤ matrixOfEdgeVec G x₀ i j := fun i j ↦ by
    by_cases h : G.Adj i j <;> simp [x₀, h, hε.le]
  have hpos : ∀ i j : V, G.Adj i j → 0 < matrixOfEdgeVec G x₀ i j := fun i j h ↦ by
    simp [x₀, h, hε]
  refine ⟨x₀, hx, mem_genericInteractionSet_iff.mpr ⟨⟨hx, supportedOn_matrixOfEdgeVec G x₀⟩, ?_,
    mem_noSeriesCancellationSet_of_nonneg hx hnonneg⟩⟩
  rw [mem_pathPersistenceSet_iff]; intro i j hij
  obtain ⟨K, hK⟩ := exists_pow_pos_of_reflTransGen hloop hnonneg hpos hij
  exact ⟨K, fun k hk ↦ (hK k hk).ne'⟩

private lemma eval_sigmaDenomPoly_ne_zero_of_lt_one {G : Digraph V} {Λ : Matrix V V ℝ}
    (hρ : realSpectralRadius Λ < 1) (hΛ : SupportedOn G Λ) (ω : ℝ) :
    MvPolynomial.eval (paramVecOf G Λ ω) (sigmaDenomPoly G) ≠ 0 := by
  rw [eval_sigmaDenomPoly hΛ ω]
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_one_sub_kronecker_transpose_of_realSpectralRadius_lt_one hρ))

private lemma analyticOnNhd_pow_matrixOfEdgeVec_entry (G : Digraph V) [Fintype (EdgeIdx G)] :
    ∀ (k : ℕ) (u v : V),
      AnalyticOnNhd ℝ (fun y : EdgeIdx G → ℝ ↦ ((matrixOfEdgeVec G y) ^ k) u v) Set.univ
  | 0, u, v => fun _ _ ↦ by
    have heq : (fun y : EdgeIdx G → ℝ ↦ ((matrixOfEdgeVec G y) ^ 0) u v) =
        fun _ ↦ (1 : Matrix V V ℝ) u v := funext fun _ ↦ rfl
    rw [heq]; exact analyticAt_const
  | k + 1, u, v => fun x _ ↦ by
    have heq : (fun y : EdgeIdx G → ℝ ↦ ((matrixOfEdgeVec G y) ^ (k + 1)) u v) =
        fun y ↦ ∑ s : V, ((matrixOfEdgeVec G y) ^ k) u s * matrixOfEdgeVec G y s v :=
      funext fun y ↦ by rw [pow_succ, Matrix.mul_apply]
    rw [heq]
    convert Finset.analyticAt_sum (𝕜 := ℝ) Finset.univ fun s _ ↦
      (analyticOnNhd_pow_matrixOfEdgeVec_entry G k u s x (mem_univ x)).mul
        (analyticAt_matrixOfEdgeVec_entry G s v x) using 1
    ext y; simp

/-- Under `HasSelfLoops G`, the complement of `pathPersistenceSet G` in `edgeSpaceOpen G` has
Lebesgue measure zero. -/
theorem measure_compl_pathPersistenceSet_eq_zero {G : Digraph V} (hloop : HasSelfLoops G)
    [Fintype (EdgeIdx G)] :
    (volume : Measure (EdgeIdx G → ℝ))
      {x ∈ edgeSpaceOpen G | matrixOfEdgeVec G x ∉ pathPersistenceSet G} = 0 := by
  let x₁ : EdgeIdx G → ℝ := fun _ ↦ 1
  have hnonneg : ∀ i j : V, 0 ≤ matrixOfEdgeVec G x₁ i j := fun i j ↦ by
    by_cases h : G.Adj i j <;> simp [x₁, h]
  have hpos : ∀ i j : V, G.Adj i j → 0 < matrixOfEdgeVec G x₁ i j := fun i j h ↦ by simp [x₁, h]
  have hexK : ∀ (i j : V), ReflTransGen G.Adj i j →
      ∃ K : ℕ, ∀ k > K, 0 < ((matrixOfEdgeVec G x₁) ^ k) i j :=
    fun i j hij ↦ exists_pow_pos_of_reflTransGen hloop hnonneg hpos hij
  let Kfn (i j : V) (hij : ReflTransGen G.Adj i j) : ℕ := Classical.choose (hexK i j hij)
  have hKfn : ∀ (i j : V) (hij : ReflTransGen G.Adj i j) {k : ℕ},
      k > Kfn i j hij → 0 < ((matrixOfEdgeVec G x₁) ^ k) i j :=
    fun i j hij _ hk ↦ Classical.choose_spec (hexK i j hij) _ hk
  have hsub : {x ∈ edgeSpaceOpen G | matrixOfEdgeVec G x ∉ pathPersistenceSet G} ⊆
      ⋃ (i : V) (j : V) (hij : ReflTransGen G.Adj i j) (k : {k : ℕ // k > Kfn i j hij}),
        {x ∈ (Set.univ : Set (EdgeIdx G → ℝ)) | ((matrixOfEdgeVec G x) ^ k.1) i j = 0} := by
    intro x hx; rw [Set.mem_ofPred_eq] at hx
    have hnot := hx.2; rw [mem_pathPersistenceSet_iff] at hnot; push Not at hnot
    obtain ⟨i, j, hij, hzero⟩ := hnot
    obtain ⟨k, hk, hkx⟩ := hzero (Kfn i j hij)
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hij,
      mem_iUnion.mpr ⟨⟨k, hk⟩, mem_univ x, hkx⟩⟩⟩⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦
    measure_iUnion_null fun hij ↦ measure_iUnion_null fun k ↦ ?_)
  exact (analyticOnNhd_pow_matrixOfEdgeVec_entry G k.1 i j).measure_setOf_eq_zero
    isPreconnected_univ ⟨x₁, mem_univ x₁, (hKfn i j hij k.2).ne'⟩

private lemma sigmaOf_mul_one_eq_eval_div (G : Digraph V) {x : EdgeIdx G → ℝ}
    (hx : x ∈ edgeSpaceOpen G) (i j : V) :
    (sigmaOf (matrixOfEdgeVec G x) 1 * matrixOfEdgeVec G x) i j =
      MvPolynomial.eval (paramVecOf G (matrixOfEdgeVec G x) 1)
        (∑ s : V, sigmaNumPoly G i s * paramMatrixPoly G s j) /
      MvPolynomial.eval (paramVecOf G (matrixOfEdgeVec G x) 1) (sigmaDenomPoly G) := by
  let θ := paramVecOf G (matrixOfEdgeVec G x) 1
  have hu := isUnit_one_sub_kronecker_transpose_of_realSpectralRadius_lt_one hx
  have hmap := congr_fun₂ (map_paramVecOf_paramMatrixPoly G (supportedOn_matrixOfEdgeVec G x) 1)
  rw [Matrix.mul_apply]
  calc ∑ s : V, sigmaOf (matrixOfEdgeVec G x) 1 i s * matrixOfEdgeVec G x s j
      = ∑ s : V, (MvPolynomial.eval θ (sigmaNumPoly G i s) /
          MvPolynomial.eval θ (sigmaDenomPoly G)) *
          MvPolynomial.eval θ (paramMatrixPoly G s j) :=
        Finset.sum_congr rfl fun s _ ↦ by
          rw [sigmaOf_eq_eval_div (supportedOn_matrixOfEdgeVec G x) hu 1 i s,
            ← hmap s j, Matrix.map_apply]
    _ = (∑ s : V, MvPolynomial.eval θ (sigmaNumPoly G i s) *
          MvPolynomial.eval θ (paramMatrixPoly G s j)) /
          MvPolynomial.eval θ (sigmaDenomPoly G) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ div_mul_eq_mul_div _ _ _
    _ = _ := by simp [θ, map_sum, map_mul]

/-- The complement of `noSeriesCancellationSet` in `edgeSpaceOpen G` has Lebesgue measure zero for
every digraph `G`. -/
theorem measure_compl_noSeriesCancellationSet_eq_zero (G : Digraph V) [Fintype (EdgeIdx G)] :
    (volume : Measure (EdgeIdx G → ℝ))
      {x ∈ edgeSpaceOpen G | matrixOfEdgeVec G x ∉ noSeriesCancellationSet} = 0 := by
  obtain ⟨ε, hε, hx₀_raw⟩ := exists_const_pos_mem_edgeSpaceOpen G
  let x₀ : EdgeIdx G → ℝ := fun _ ↦ ε
  have hx₀ : x₀ ∈ edgeSpaceOpen G := hx₀_raw
  have hnonneg₀ : ∀ i j : V, 0 ≤ matrixOfEdgeVec G x₀ i j := fun i j ↦ by
    by_cases h : G.Adj i j <;> simp [x₀, h, hε.le]
  have hpos₀ : ∀ i j : V, G.Adj i j → 0 < matrixOfEdgeVec G x₀ i j := fun i j h ↦ by
    simp [x₀, h, hε]
  have hS₀ : matrixOfEdgeVec G x₀ ∈ noSeriesCancellationSet :=
    mem_noSeriesCancellationSet_of_nonneg hx₀ hnonneg₀
  have hpoly_null : ∀ (A : Set (EdgeIdx G → ℝ)) (P : MvPolynomial (ParamIdx G) ℝ),
      (∀ x ∈ A, MvPolynomial.eval (paramVecOf G (matrixOfEdgeVec G x) 1) P = 0) →
      (A.Nonempty → MvPolynomial.eval (paramVecOf G (matrixOfEdgeVec G x₀) 1) P ≠ 0) →
      (volume : Measure (EdgeIdx G → ℝ)) A = 0 := fun A P hzero hne₀ ↦ by
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp
    · refine measure_mono_null (fun x hx ↦ ?_)
        ((analyticOnNhd_eval_paramVecOf_one G P).measure_setOf_eq_zero isPreconnected_univ
          ⟨x₀, mem_univ x₀, hne₀ hne⟩)
      rw [Set.mem_ofPred_eq]; exact ⟨mem_univ x, hzero x hx⟩
  let S₁ (i j : V) : Set (EdgeIdx G → ℝ) := {x ∈ edgeSpaceOpen G |
    ¬ (∑' k : ℕ, ∑ a : V, ((matrixOfEdgeVec G x) ^ k) a i * ((matrixOfEdgeVec G x) ^ k) a j = 0 ↔
      ∀ k : ℕ, ∀ a : V, ((matrixOfEdgeVec G x) ^ k) a i * ((matrixOfEdgeVec G x) ^ k) a j = 0)}
  let S₂ (i j : V) : Set (EdgeIdx G → ℝ) := {x ∈ edgeSpaceOpen G |
    ¬ (∑ s : V, ∑' k : ℕ, ∑ l : V,
        ((matrixOfEdgeVec G x) ^ k) l i * ((matrixOfEdgeVec G x) ^ k) l s *
          matrixOfEdgeVec G x s j = 0 ↔
      ∀ k : ℕ, ∀ s l : V,
        ((matrixOfEdgeVec G x) ^ k) l i * ((matrixOfEdgeVec G x) ^ k) l s *
          matrixOfEdgeVec G x s j = 0)}
  have hsub : {x ∈ edgeSpaceOpen G | matrixOfEdgeVec G x ∉ noSeriesCancellationSet} ⊆
      (⋃ (i : V) (j : V), S₁ i j) ∪ (⋃ (i : V) (j : V), S₂ i j) := by
    intro x hx_mem; rw [Set.mem_ofPred_eq] at hx_mem; obtain ⟨hx, hnot⟩ := hx_mem
    rw [mem_noSeriesCancellationSet_iff, not_and_or] at hnot
    rcases hnot with h1 | h2
    · obtain ⟨i, hi⟩ := not_forall.mp h1; obtain ⟨j, hij⟩ := not_forall.mp hi
      exact .inl (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j,
        by rw [Set.mem_ofPred_eq]; exact ⟨hx, hij⟩⟩⟩)
    · obtain ⟨i, hi⟩ := not_forall.mp h2; obtain ⟨j, hij⟩ := not_forall.mp hi
      exact .inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j,
        by rw [Set.mem_ofPred_eq]; exact ⟨hx, hij⟩⟩⟩)
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · refine measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦
      hpoly_null (S₁ i j) (sigmaNumPoly G i j) ?_ ?_
    · intro x hx_s; obtain ⟨hxE, hnot⟩ := Set.mem_ofPred_eq.mp hx_s
      have hsum0 : ∑' k : ℕ, ∑ a : V,
          ((matrixOfEdgeVec G x) ^ k) a i * ((matrixOfEdgeVec G x) ^ k) a j = 0 := by
        by_contra hne; exact hnot ⟨fun h ↦ (hne h).elim, fun hall ↦ by simp [hall]⟩
      have hsig0 : sigmaOf (matrixOfEdgeVec G x) 1 i j = 0 := by
        rw [sigmaOf_apply_eq_tsum hxE 1 i j, hsum0, mul_zero]
      have hu := isUnit_one_sub_kronecker_transpose_of_realSpectralRadius_lt_one hxE
      rw [sigmaOf_eq_eval_div (supportedOn_matrixOfEdgeVec G x) hu 1 i j, div_eq_zero_iff] at hsig0
      exact hsig0.resolve_right
        (eval_sigmaDenomPoly_ne_zero_of_lt_one hxE (supportedOn_matrixOfEdgeVec G x) 1)
    · rintro ⟨x₁, hx₁_mem⟩; obtain ⟨_, hx₁not⟩ := Set.mem_ofPred_eq.mp hx₁_mem
      have hex₁ : ∃ k₀ : ℕ, ∃ a₀ : V,
          ((matrixOfEdgeVec G x₁) ^ k₀) a₀ i * ((matrixOfEdgeVec G x₁) ^ k₀) a₀ j ≠ 0 := by
        by_contra hall; push Not at hall; exact hx₁not ⟨fun _ ↦ hall, fun h ↦ by simp [h]⟩
      obtain ⟨k₀, a₀, hprod₁⟩ := hex₁
      have ha₀i := pow_pos_of_supportedOn_pow_ne_zero (supportedOn_matrixOfEdgeVec G x₁)
        hnonneg₀ hpos₀ (left_ne_zero_of_mul hprod₁)
      have ha₀j := pow_pos_of_supportedOn_pow_ne_zero (supportedOn_matrixOfEdgeVec G x₁)
        hnonneg₀ hpos₀ (right_ne_zero_of_mul hprod₁)
      intro hf0
      have hu₀ := isUnit_one_sub_kronecker_transpose_of_realSpectralRadius_lt_one hx₀
      have hsig₀ : sigmaOf (matrixOfEdgeVec G x₀) 1 i j = 0 := by
        rw [sigmaOf_eq_eval_div (supportedOn_matrixOfEdgeVec G x₀) hu₀ 1 i j, hf0, zero_div]
      rw [sigmaOf_apply_eq_tsum hx₀ 1 i j, one_mul] at hsig₀
      exact (mul_pos ha₀i ha₀j).ne'
        (((mem_noSeriesCancellationSet_iff.mp hS₀).1 i j).mp hsig₀ k₀ a₀)
  · refine measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦
      hpoly_null (S₂ i j) (∑ s : V, sigmaNumPoly G i s * paramMatrixPoly G s j) ?_ ?_
    · intro x hx_s; obtain ⟨hxE, hnot⟩ := Set.mem_ofPred_eq.mp hx_s
      have hsum0 : ∑ s : V, ∑' k : ℕ, ∑ l : V,
          ((matrixOfEdgeVec G x) ^ k) l i * ((matrixOfEdgeVec G x) ^ k) l s *
            matrixOfEdgeVec G x s j = 0 := by
        by_contra hne; exact hnot ⟨fun h ↦ (hne h).elim, fun hall ↦ by simp [hall]⟩
      have hmul0 : (sigmaOf (matrixOfEdgeVec G x) 1 * matrixOfEdgeVec G x) i j = 0 := by
        rw [sigmaOf_mul_apply_eq_tsum hxE 1 i j, hsum0, mul_zero]
      rw [sigmaOf_mul_one_eq_eval_div G hxE i j, div_eq_zero_iff] at hmul0
      exact hmul0.resolve_right
        (eval_sigmaDenomPoly_ne_zero_of_lt_one hxE (supportedOn_matrixOfEdgeVec G x) 1)
    · rintro ⟨x₁, hx₁_mem⟩; obtain ⟨_, hx₁not⟩ := Set.mem_ofPred_eq.mp hx₁_mem
      have hex₂ : ∃ k₀ : ℕ, ∃ s₀ l₀ : V,
          ((matrixOfEdgeVec G x₁) ^ k₀) l₀ i * ((matrixOfEdgeVec G x₁) ^ k₀) l₀ s₀ *
            matrixOfEdgeVec G x₁ s₀ j ≠ 0 := by
        by_contra hall; push Not at hall; exact hx₁not ⟨fun _ ↦ hall, fun h ↦ by simp [h]⟩
      obtain ⟨k₀, s₀, l₀, hprod₂⟩ := hex₂
      have hl₀_prod := left_ne_zero_of_mul hprod₂
      have hl₀i := pow_pos_of_supportedOn_pow_ne_zero (supportedOn_matrixOfEdgeVec G x₁)
        hnonneg₀ hpos₀ (left_ne_zero_of_mul hl₀_prod)
      have hl₀s₀ := pow_pos_of_supportedOn_pow_ne_zero (supportedOn_matrixOfEdgeVec G x₁)
        hnonneg₀ hpos₀ (right_ne_zero_of_mul hl₀_prod)
      have hs₀j : 0 < matrixOfEdgeVec G x₀ s₀ j := hpos₀ s₀ j (by
        by_contra hnot
        exact right_ne_zero_of_mul hprod₂ (matrixOfEdgeVec_apply_of_not_adj G x₁ hnot))
      intro hf0
      have hmul₀ : (sigmaOf (matrixOfEdgeVec G x₀) 1 * matrixOfEdgeVec G x₀) i j = 0 := by
        rw [sigmaOf_mul_one_eq_eval_div G hx₀ i j, hf0, zero_div]
      rw [sigmaOf_mul_apply_eq_tsum hx₀ 1 i j, one_mul] at hmul₀
      exact (mul_pos (mul_pos hl₀i hl₀s₀) hs₀j).ne'
        (((mem_noSeriesCancellationSet_iff.mp hS₀).2 i j).mp hmul₀ k₀ s₀ l₀)

/-- Under `HasSelfLoops G`, the complement of `genericInteractionSet G` inside `edgeSpaceOpen G`
has Lebesgue measure zero. -/
theorem measure_compl_genericInteractionSet_eq_zero {G : Digraph V} (hloop : HasSelfLoops G)
    [Fintype (EdgeIdx G)] :
    (volume : Measure (EdgeIdx G → ℝ))
      (edgeSpaceOpen G \ {x | matrixOfEdgeVec G x ∈ genericInteractionSet G}) = 0 := by
  have hsub : edgeSpaceOpen G \ {x | matrixOfEdgeVec G x ∈ genericInteractionSet G} ⊆
      {x ∈ edgeSpaceOpen G | matrixOfEdgeVec G x ∉ pathPersistenceSet G} ∪
        {x ∈ edgeSpaceOpen G | matrixOfEdgeVec G x ∉ noSeriesCancellationSet} := by
    rintro x ⟨hx, hnot⟩
    have hIS : matrixOfEdgeVec G x ∈ interactionSpace G := ⟨hx, supportedOn_matrixOfEdgeVec G x⟩
    rw [Set.mem_ofPred_eq, mem_genericInteractionSet_iff, not_and_or] at hnot
    rcases hnot with h1 | h2
    · exact (h1 hIS).elim
    · rw [not_and_or] at h2
      exact h2.imp (fun hp ↦ by rw [Set.mem_ofPred_eq]; exact ⟨hx, hp⟩)
        (fun hs ↦ by rw [Set.mem_ofPred_eq]; exact ⟨hx, hs⟩)
  exact measure_mono_null hsub
    (measure_union_null (measure_compl_pathPersistenceSet_eq_zero hloop)
      (measure_compl_noSeriesCancellationSet_eq_zero G))

/-- Almost every edge-weight vector in `edgeSpaceOpen G` maps into
`pathPersistenceSet G ∩ noSeriesCancellationSet` under `HasSelfLoops G`. -/
theorem ae_mem_pathPersistence_and_noSeriesCancellation {G : Digraph V} (hloop : HasSelfLoops G)
    [Fintype (EdgeIdx G)] :
    ∀ᵐ x ∂(volume : Measure (EdgeIdx G → ℝ)),
      x ∈ edgeSpaceOpen G →
        matrixOfEdgeVec G x ∈ pathPersistenceSet G ∩ noSeriesCancellationSet := by
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) (measure_compl_genericInteractionSet_eq_zero hloop)
  rw [Set.mem_ofPred_eq] at hx; push Not at hx
  exact ⟨hx.1, fun hgen ↦ hx.2 ⟨(mem_genericInteractionSet_iff.mp hgen).2.1,
    (mem_genericInteractionSet_iff.mp hgen).2.2⟩⟩

end GenericParameterSets

/-! ### 2. Covariance Support and Maximal-Class Reconstruction -/

section SigmaSupportDefs

variable {V : Type*}

/-- Support neighborhood `{j | S i j ≠ 0}` of vertex `i` with respect to a covariance matrix `S`. -/
def sigmaNeighborhood (S : Matrix V V ℝ) (i : V) : Set V := {j | S i j ≠ 0}

lemma sigmaNeighborhood_def (S : Matrix V V ℝ) (i : V) :
    sigmaNeighborhood S i = {j | S i j ≠ 0} := rfl

@[simp, grind =] theorem mem_sigmaNeighborhood_iff {S : Matrix V V ℝ} {i j : V} :
    j ∈ sigmaNeighborhood S i ↔ S i j ≠ 0 := .rfl

/-- Family `{sigmaNeighborhood S i | i : V}` of all covariance-support neighborhoods. -/
def sigmaNeighborhoodFamily (S : Matrix V V ℝ) : Set (Set V) := Set.range (sigmaNeighborhood S)

lemma sigmaNeighborhoodFamily_def (S : Matrix V V ℝ) :
    sigmaNeighborhoodFamily S = Set.range (sigmaNeighborhood S) := rfl

theorem mem_sigmaNeighborhoodFamily_iff {S : Matrix V V ℝ} {C : Set V} :
    C ∈ sigmaNeighborhoodFamily S ↔ ∃ i : V, sigmaNeighborhood S i = C := .rfl

/-- Subfamily of `sigmaNeighborhoodFamily S` consisting of neighborhoods containing a
zero-covariance pair `(k, l)`. -/
def sigmaNonCliqueFamily (S : Matrix V V ℝ) : Set (Set V) :=
  {C ∈ sigmaNeighborhoodFamily S | ∃ k ∈ C, ∃ l ∈ C, S k l = 0}

lemma sigmaNonCliqueFamily_def (S : Matrix V V ℝ) :
    sigmaNonCliqueFamily S = {C ∈ sigmaNeighborhoodFamily S | ∃ k ∈ C, ∃ l ∈ C, S k l = 0} := rfl

theorem mem_sigmaNonCliqueFamily_iff {S : Matrix V V ℝ} {C : Set V} :
    C ∈ sigmaNonCliqueFamily S ↔
      C ∈ sigmaNeighborhoodFamily S ∧ ∃ k ∈ C, ∃ l ∈ C, S k l = 0 := .rfl

end SigmaSupportDefs

section CovarianceSupportAndReconstruction

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For every `Λ ∈ interactionSpace G` and `ω : ℝ`, if `i` and `j` do not belong to a common
maximal class of `G`, then `sigmaOf Λ ω i j = 0` and `sigmaOf Λ ω j i = 0`. -/
theorem sigmaOf_eq_zero_of_not_sameMaximalClass {G : Digraph V} {Λ : Matrix V V ℝ}
    (hΛ : Λ ∈ interactionSpace G) (ω : ℝ) {i j : V} (h : ¬ SameMaximalClass G i j) :
    sigmaOf Λ ω i j = 0 ∧ sigmaOf Λ ω j i = 0 := by
  have hij : sigmaOf Λ ω i j = 0 := by
    rw [sigmaOf_apply_eq_tsum hΛ.1 ω i j]
    have hterm : ∀ (k : ℕ) (l : V), (Λ ^ k) l i * (Λ ^ k) l j = 0 := fun k l ↦ by
      by_contra hne
      exact h (sameMaximalClass_iff_exists_common_ancestor.mpr
        ⟨l, reflTransGen_of_supportedOn_pow_ne_zero hΛ.2 (left_ne_zero_of_mul hne),
          reflTransGen_of_supportedOn_pow_ne_zero hΛ.2 (right_ne_zero_of_mul hne)⟩)
    simp [hterm]
  exact ⟨hij, ((sigmaOf_isSymm_always Λ ω).apply i j).trans hij⟩

/-- For `Λ ∈ genericInteractionSet G` and `ω ≠ 0`, `sigmaOf Λ ω i j ≠ 0` whenever `i` and `j`
belong to a common maximal class of `G`. -/
theorem sigmaOf_ne_zero_of_sameMaximalClass {G : Digraph V} {Λ : Matrix V V ℝ}
    (hΛ : Λ ∈ genericInteractionSet G) {ω : ℝ} (hω : ω ≠ 0) {i j : V}
    (h : SameMaximalClass G i j) : sigmaOf Λ ω i j ≠ 0 := by
  obtain ⟨hIS, hP, hS⟩ := mem_genericInteractionSet_iff.mp hΛ
  obtain ⟨c, hci, hcj⟩ := sameMaximalClass_iff_exists_common_ancestor.mp h
  obtain ⟨K₁, hK₁⟩ := mem_pathPersistenceSet_iff.mp hP c i hci
  obtain ⟨K₂, hK₂⟩ := mem_pathPersistenceSet_iff.mp hP c j hcj
  let k : ℕ := max K₁ K₂ + 1
  have hk_ne : (Λ ^ k) c i * (Λ ^ k) c j ≠ 0 := mul_ne_zero (hK₁ k (by omega)) (hK₂ k (by omega))
  rw [sigmaOf_apply_eq_tsum hIS.1 ω i j]
  exact mul_ne_zero hω fun h0 ↦ hk_ne (((mem_noSeriesCancellationSet_iff.mp hS).1 i j).mp h0 k c)

/-- On `genericInteractionSet G` with `ω ≠ 0`, `sigmaOf Λ ω i j ≠ 0` holds if and only if
`SameMaximalClass G i j`. -/
theorem sigmaOf_ne_zero_iff_sameMaximalClass {G : Digraph V} {Λ : Matrix V V ℝ}
    (hΛ : Λ ∈ genericInteractionSet G) {ω : ℝ} (hω : ω ≠ 0) {i j : V} :
    sigmaOf Λ ω i j ≠ 0 ↔ SameMaximalClass G i j := by
  refine ⟨fun hne ↦ ?_, sigmaOf_ne_zero_of_sameMaximalClass hΛ hω⟩
  by_contra hnot
  exact hne (sigmaOf_eq_zero_of_not_sameMaximalClass
    (mem_genericInteractionSet_iff.mp hΛ).1 ω hnot).1

/-- On `genericInteractionSet G` with `ω ≠ 0`, `sigmaOf Λ ω i j = 0 ∧ sigmaOf Λ ω j i = 0` holds
if and only if `i` and `j` do not belong to a common maximal class of `G`. -/
theorem sigmaOf_eq_zero_iff_not_sameMaximalClass {G : Digraph V} {Λ : Matrix V V ℝ}
    (hΛ : Λ ∈ genericInteractionSet G) {ω : ℝ} (hω : ω ≠ 0) {i j : V} :
    (sigmaOf Λ ω i j = 0 ∧ sigmaOf Λ ω j i = 0) ↔ ¬ SameMaximalClass G i j :=
  ⟨fun ⟨h0, _⟩ hmc ↦ sigmaOf_ne_zero_of_sameMaximalClass hΛ hω hmc h0,
    sigmaOf_eq_zero_of_not_sameMaximalClass (mem_genericInteractionSet_iff.mp hΛ).1 ω⟩

/-- Under `HasSelfLoops G` and `ω ≠ 0`, the set of edge-weight vectors in `edgeSpaceOpen G` where
the covariance-support characterization fails has Lebesgue measure zero. -/
theorem ae_sigmaOf_eq_zero_iff_not_sameMaximalClass {G : Digraph V} (hloop : HasSelfLoops G)
    [Fintype (EdgeIdx G)] {ω : ℝ} (hω : ω ≠ 0) :
    (volume : Measure (EdgeIdx G → ℝ))
      {x ∈ edgeSpaceOpen G | ∃ i j : V, ¬ ((sigmaOf (matrixOfEdgeVec G x) ω i j = 0 ∧
        sigmaOf (matrixOfEdgeVec G x) ω j i = 0) ↔ ¬ SameMaximalClass G i j)} = 0 := by
  refine measure_mono_null (fun x hx_mem ↦ ?_) (measure_compl_genericInteractionSet_eq_zero hloop)
  obtain ⟨hx, i, j, hfail⟩ := Set.mem_ofPred_eq.mp hx_mem
  exact ⟨hx, fun hgen ↦ hfail (sigmaOf_eq_zero_iff_not_sameMaximalClass hgen hω)⟩

/-- On `genericInteractionSet G` with `ω ≠ 0`, `maximalClasses G` equals
`sigmaNeighborhoodFamily (sigmaOf Λ ω) \ sigmaNonCliqueFamily (sigmaOf Λ ω)`. -/
theorem maximalClasses_eq_sigmaSupport_sdiff {G : Digraph V} {Λ : Matrix V V ℝ}
    (hΛ : Λ ∈ genericInteractionSet G) {ω : ℝ} (hω : ω ≠ 0) :
    maximalClasses G =
      sigmaNeighborhoodFamily (sigmaOf Λ ω) \ sigmaNonCliqueFamily (sigmaOf Λ ω) := by
  let R : V → V → Prop := fun i j ↦ sigmaOf Λ ω i j ≠ 0
  have hnbhd : sigmaNeighborhood (sigmaOf Λ ω) = supportNeighborhood R := by
    ext i j; rw [mem_sigmaNeighborhood_iff, mem_supportNeighborhood_iff]
  have hfam : sigmaNeighborhoodFamily (sigmaOf Λ ω) = supportNeighborhoodFamily R := by
    ext C; rw [mem_sigmaNeighborhoodFamily_iff, mem_supportNeighborhoodFamily_iff, hnbhd]
  have hnoncl : sigmaNonCliqueFamily (sigmaOf Λ ω) = nonCliqueSupportNeighborhoods R := by
    ext C
    simp only [mem_sigmaNonCliqueFamily_iff, mem_nonCliqueSupportNeighborhoods_iff, hfam, R,
      not_not]
  rw [hfam, hnoncl]
  exact maximalClasses_eq_supportNeighborhoodFamily_sdiff G
    fun _ _ ↦ sigmaOf_ne_zero_iff_sameMaximalClass hΛ hω

/-- Under `HasSelfLoops G` and `ω ≠ 0`, the set of edge-weight vectors in `edgeSpaceOpen G` where
`maximalClasses G` differs from the clique-filtered covariance-support family has Lebesgue measure
zero. -/
theorem ae_maximalClasses_eq_sigmaSupport_sdiff {G : Digraph V} (hloop : HasSelfLoops G)
    [Fintype (EdgeIdx G)] {ω : ℝ} (hω : ω ≠ 0) :
    (volume : Measure (EdgeIdx G → ℝ))
      {x ∈ edgeSpaceOpen G | maximalClasses G ≠
        sigmaNeighborhoodFamily (sigmaOf (matrixOfEdgeVec G x) ω) \
          sigmaNonCliqueFamily (sigmaOf (matrixOfEdgeVec G x) ω)} = 0 := by
  refine measure_mono_null (fun x hx_mem ↦ ?_) (measure_compl_genericInteractionSet_eq_zero hloop)
  obtain ⟨hx, hne⟩ := Set.mem_ofPred_eq.mp hx_mem
  exact ⟨hx, fun hgen ↦ hne (maximalClasses_eq_sigmaSupport_sdiff hgen hω)⟩

end CovarianceSupportAndReconstruction

/-! ### 3. Support of `ΣΛ`, Jacobian Zero Columns, and Rank Bounds -/

section SupportMulAndJacobianColumns

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sigmaOf_mul_apply_eq_zero_of_not_sameMaximalClass {G : Digraph V}
    {Λ : Matrix V V ℝ} (hΛ : Λ ∈ interactionSpace G) (ω : ℝ) {i j : V}
    (h : ¬ SameMaximalClass G i j) : (sigmaOf Λ ω * Λ) i j = 0 := by
  rw [sigmaOf_mul_apply_eq_tsum hΛ.1 ω i j]
  have hterm : ∀ (s : V) (k : ℕ) (l : V), (Λ ^ k) l i * (Λ ^ k) l s * Λ s j = 0 := fun s k l ↦ by
    by_contra hne
    have hprod := left_ne_zero_of_mul hne
    have hsj : G.Adj s j := by
      by_contra hnot; exact right_ne_zero_of_mul hne (supportedOn_iff.mp hΛ.2 s j hnot)
    exact h (sameMaximalClass_iff_exists_common_ancestor.mpr
      ⟨l, reflTransGen_of_supportedOn_pow_ne_zero hΛ.2 (left_ne_zero_of_mul hprod),
        (reflTransGen_of_supportedOn_pow_ne_zero hΛ.2 (right_ne_zero_of_mul hprod)).tail hsj⟩)
  simp [hterm]

/-- For every `Λ ∈ interactionSpace G` and `ω : ℝ`, if `i` and `j` do not belong to a common
maximal class of `G`, then `(sigmaOf Λ ω * Λ) i j = 0` and `(sigmaOf Λ ω * Λ) j i = 0`. -/
theorem sigmaOf_mul_eq_zero_of_not_sameMaximalClass {G : Digraph V} {Λ : Matrix V V ℝ}
    (hΛ : Λ ∈ interactionSpace G) (ω : ℝ) {i j : V} (h : ¬ SameMaximalClass G i j) :
    (sigmaOf Λ ω * Λ) i j = 0 ∧ (sigmaOf Λ ω * Λ) j i = 0 :=
  ⟨sigmaOf_mul_apply_eq_zero_of_not_sameMaximalClass hΛ ω h,
    sigmaOf_mul_apply_eq_zero_of_not_sameMaximalClass hΛ ω (mt SameMaximalClass.symm h)⟩

/-- On `genericInteractionSet G` with `ω ≠ 0`, `(sigmaOf Λ ω * Λ) i j ≠ 0` whenever `i` and `j`
belong to a common maximal class of `G`. -/
theorem sigmaOf_mul_ne_zero_of_sameMaximalClass {G : Digraph V} {Λ : Matrix V V ℝ}
    (hΛ : Λ ∈ genericInteractionSet G) {ω : ℝ} (hω : ω ≠ 0) {i j : V}
    (h : SameMaximalClass G i j) : (sigmaOf Λ ω * Λ) i j ≠ 0 := by
  obtain ⟨hIS, hP, hS⟩ := mem_genericInteractionSet_iff.mp hΛ
  obtain ⟨c, hci, hcj⟩ := sameMaximalClass_iff_exists_common_ancestor.mp h
  obtain ⟨K₁, hK₁⟩ := mem_pathPersistenceSet_iff.mp hP c i hci
  obtain ⟨K₂, hK₂⟩ := mem_pathPersistenceSet_iff.mp hP c j hcj
  let k : ℕ := max K₁ K₂ + 1
  have hci_ne : (Λ ^ k) c i ≠ 0 := hK₁ k (by omega)
  have hcj_succ : (Λ ^ (k + 1)) c j ≠ 0 := hK₂ (k + 1) (by omega)
  rw [pow_succ, Matrix.mul_apply] at hcj_succ
  obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcj_succ
  have hterm_ne : (Λ ^ k) c i * (Λ ^ k) c s * Λ s j ≠ 0 := by
    rw [mul_assoc]; exact mul_ne_zero hci_ne hs
  rw [sigmaOf_mul_apply_eq_tsum hIS.1 ω i j]
  exact mul_ne_zero hω fun h0 ↦
    hterm_ne (((mem_noSeriesCancellationSet_iff.mp hS).2 i j).mp h0 k s c)

/-- On `genericInteractionSet G` with `ω ≠ 0`, `(sigmaOf Λ ω * Λ) i j ≠ 0` holds if and only if
`SameMaximalClass G i j`. -/
theorem sigmaOf_mul_ne_zero_iff_sameMaximalClass {G : Digraph V} {Λ : Matrix V V ℝ}
    (hΛ : Λ ∈ genericInteractionSet G) {ω : ℝ} (hω : ω ≠ 0) {i j : V} :
    (sigmaOf Λ ω * Λ) i j ≠ 0 ↔ SameMaximalClass G i j := by
  refine ⟨fun hne ↦ ?_, sigmaOf_mul_ne_zero_of_sameMaximalClass hΛ hω⟩
  by_contra hnot
  exact hne (sigmaOf_mul_eq_zero_of_not_sameMaximalClass
    (mem_genericInteractionSet_iff.mp hΛ).1 ω hnot).1

/-- On `genericInteractionSet G` with `ω ≠ 0`,
`(sigmaOf Λ ω * Λ) i j = 0 ∧ (sigmaOf Λ ω * Λ) j i = 0` holds if and only if `i` and `j` do not
belong to a common maximal class of `G`. -/
theorem sigmaOf_mul_eq_zero_iff_not_sameMaximalClass {G : Digraph V} {Λ : Matrix V V ℝ}
    (hΛ : Λ ∈ genericInteractionSet G) {ω : ℝ} (hω : ω ≠ 0) {i j : V} :
    ((sigmaOf Λ ω * Λ) i j = 0 ∧ (sigmaOf Λ ω * Λ) j i = 0) ↔ ¬ SameMaximalClass G i j :=
  ⟨fun ⟨h0, _⟩ hmc ↦ sigmaOf_mul_ne_zero_of_sameMaximalClass hΛ hω hmc h0,
    sigmaOf_mul_eq_zero_of_not_sameMaximalClass (mem_genericInteractionSet_iff.mp hΛ).1 ω⟩

/-- Under `HasSelfLoops G` and `ω ≠ 0`, the set of edge-weight vectors in `edgeSpaceOpen G` where
the support characterization of `ΣΛ` fails has Lebesgue measure zero. -/
theorem ae_sigmaOf_mul_eq_zero_iff_not_sameMaximalClass {G : Digraph V} (hloop : HasSelfLoops G)
    [Fintype (EdgeIdx G)] {ω : ℝ} (hω : ω ≠ 0) :
    (volume : Measure (EdgeIdx G → ℝ))
      {x ∈ edgeSpaceOpen G | ∃ i j : V, ¬ (((sigmaOf (matrixOfEdgeVec G x) ω *
        matrixOfEdgeVec G x) i j = 0 ∧
          (sigmaOf (matrixOfEdgeVec G x) ω * matrixOfEdgeVec G x) j i = 0) ↔
        ¬ SameMaximalClass G i j)} = 0 := by
  refine measure_mono_null (fun x hx_mem ↦ ?_) (measure_compl_genericInteractionSet_eq_zero hloop)
  obtain ⟨hx, i, j, hfail⟩ := Set.mem_ofPred_eq.mp hx_mem
  exact ⟨hx, fun hgen ↦ hfail (sigmaOf_mul_eq_zero_iff_not_sameMaximalClass hgen hω)⟩

/-- Diagonal entries of `sigmaOf Λ ω * Λ` are nonzero for all `Λ ∈ genericInteractionSet G` and
`ω ≠ 0`. -/
theorem sigmaOf_mul_diag_ne_zero {G : Digraph V} {Λ : Matrix V V ℝ}
    (hΛ : Λ ∈ genericInteractionSet G) {ω : ℝ} (hω : ω ≠ 0) (i : V) :
    (sigmaOf Λ ω * Λ) i i ≠ 0 :=
  sigmaOf_mul_ne_zero_of_sameMaximalClass hΛ hω (SameMaximalClass.refl G i)

/-- Every entry in column `(i, j)` of `extJacobian G Λ ω` vanishes when `Λ ∈ interactionSpace G`
and `¬ SameMaximalClass G i j`. -/
theorem extJacobian_apply_eq_zero_of_not_sameMaximalClass {G : Digraph V} {Λ : Matrix V V ℝ}
    (hΛ : Λ ∈ interactionSpace G) (ω : ℝ) (r : ParamIdx G) {i j : V}
    (h : ¬ SameMaximalClass G i j) : extJacobian G Λ ω r (i, j) = 0 := by
  rcases r with ⟨⟨s, t⟩, hst⟩ | ⟨⟩
  · have hhas := extJacobian_inl_apply_eq_tsum G hΛ.1 ω ⟨(s, t), hst⟩ i j
    have haux : ∀ {a b : V}, ¬ SameMaximalClass G a b → ∀ (k : ℕ) (u : V),
        (sigmaOf Λ ω * Λ) s u * (Λ ^ k) u a * (Λ ^ k) t b = 0 := fun hab k u ↦ by
      by_contra hne
      have hprod := left_ne_zero_of_mul hne
      have hsu : SameMaximalClass G s u := by
        by_contra hnsu
        exact left_ne_zero_of_mul hprod (sigmaOf_mul_eq_zero_of_not_sameMaximalClass hΛ ω hnsu).1
      obtain ⟨l, hls, hlu⟩ := sameMaximalClass_iff_exists_common_ancestor.mp hsu
      have hua := reflTransGen_of_supportedOn_pow_ne_zero hΛ.2 (right_ne_zero_of_mul hprod)
      have htb := reflTransGen_of_supportedOn_pow_ne_zero hΛ.2 (right_ne_zero_of_mul hne)
      exact hab (sameMaximalClass_iff_exists_common_ancestor.mpr
        ⟨l, hlu.trans hua, (hls.tail hst).trans htb⟩)
    have hzero_term : (fun k : ℕ ↦
        ∑ u : V, (sigmaOf Λ ω * Λ) s u * (Λ ^ k) u i * (Λ ^ k) t j +
          ∑ v : V, (sigmaOf Λ ω * Λ) s v * (Λ ^ k) t i * (Λ ^ k) v j) = fun _ ↦ 0 := by
      funext k
      have h2 : ∀ v : V, (sigmaOf Λ ω * Λ) s v * (Λ ^ k) t i * (Λ ^ k) v j = 0 := fun v ↦ by
        rw [mul_right_comm]; exact haux (mt SameMaximalClass.symm h) k v
      simp [haux h k, h2]
    rw [hzero_term] at hhas; exact hhas.unique hasSum_zero
  · rw [extJacobian_inr_apply_eq_sigmaOf_one]
    exact (sigmaOf_eq_zero_of_not_sameMaximalClass hΛ 1 h).1

/-- For every `Λ ∈ interactionSpace G` and `ω : ℝ`, column `s(i, j)` of `jacobianMatrix G Λ ω` is
the zero vector whenever `¬ SameMaximalClass G i j`. -/
theorem jacobianMatrix_col_eq_zero_of_not_sameMaximalClass {G : Digraph V} {Λ : Matrix V V ℝ}
    (hΛ : Λ ∈ interactionSpace G) (ω : ℝ) {i j : V} (h : ¬ SameMaximalClass G i j) :
    (fun r ↦ jacobianMatrix G Λ ω r s(i, j)) = 0 := by
  ext r; rw [Pi.zero_apply, jacobianMatrix_mk]
  exact extJacobian_apply_eq_zero_of_not_sameMaximalClass hΛ ω r h

/-- On `genericInteractionSet G`, column `s(i, j)` of `jacobianMatrix G Λ ω` vanishes if and only
if `i` and `j` do not belong to a common maximal class of `G`. -/
theorem jacobianMatrix_col_eq_zero_iff_not_sameMaximalClass {G : Digraph V} {Λ : Matrix V V ℝ}
    (hΛ : Λ ∈ genericInteractionSet G) (ω : ℝ) {i j : V} :
    (fun r ↦ jacobianMatrix G Λ ω r s(i, j)) = 0 ↔ ¬ SameMaximalClass G i j := by
  refine ⟨fun hcol hmc ↦ ?_,
    jacobianMatrix_col_eq_zero_of_not_sameMaximalClass (mem_genericInteractionSet_iff.mp hΛ).1 ω⟩
  have hωrow := congrFun hcol (Sum.inr ())
  rw [Pi.zero_apply, jacobianMatrix_mk, extJacobian_inr_apply_eq_sigmaOf_one] at hωrow
  exact sigmaOf_ne_zero_of_sameMaximalClass hΛ one_ne_zero hmc hωrow

/-- Under `HasSelfLoops G`, the set of edge-weight vectors in `edgeSpaceOpen G` where the
null-column characterization of `jacobianMatrix G` fails has Lebesgue measure zero. -/
theorem ae_jacobianMatrix_col_eq_zero_iff_not_sameMaximalClass {G : Digraph V}
    (hloop : HasSelfLoops G) [Fintype (EdgeIdx G)] (ω : ℝ) :
    (volume : Measure (EdgeIdx G → ℝ))
      {x ∈ edgeSpaceOpen G | ∃ i j : V,
        ¬ ((fun r ↦ jacobianMatrix G (matrixOfEdgeVec G x) ω r s(i, j)) = 0 ↔
          ¬ SameMaximalClass G i j)} = 0 := by
  refine measure_mono_null (fun x hx_mem ↦ ?_) (measure_compl_genericInteractionSet_eq_zero hloop)
  obtain ⟨hx, i, j, hfail⟩ := Set.mem_ofPred_eq.mp hx_mem
  exact ⟨hx, fun hgen ↦ hfail (jacobianMatrix_col_eq_zero_iff_not_sameMaximalClass hgen ω)⟩

/-- For every digraph `G`, if `¬ SameMaximalClass G i j`, then the symbolic numerator polynomial
`sigmaNumPoly G i j` is identically zero. -/
theorem sigmaNumPoly_eq_zero_of_not_sameMaximalClass {G : Digraph V} {i j : V}
    (h : ¬ SameMaximalClass G i j) : sigmaNumPoly G i j = 0 := by
  classical
  rw [MvPolynomial.funext_iff]; intro θ; rw [map_zero]
  let f : (ParamIdx G → ℝ) → ℝ := fun y ↦ MvPolynomial.eval y (sigmaNumPoly G i j)
  have hf_an : AnalyticOnNhd ℝ f Set.univ := analyticOnNhd_eval_paramSpace G (sigmaNumPoly G i j)
  have hzero_on : ∀ y ∈ paramSpaceOpen G, f y = 0 := fun y hy ↦ by
    obtain ⟨hρ, _⟩ := mem_paramSpaceOpen_iff.mp hy
    let Λ := matrixOfEdgeVec G (y ∘ Sum.inl)
    let ω := y (Sum.inr ())
    have hy_eq : paramVecOf G Λ ω = y := by
      ext r
      rcases r with e | ⟨⟩
      · simp [Λ, ω, e.2]
      · simp [Λ, ω]
    have hu := isUnit_one_sub_kronecker_transpose_of_realSpectralRadius_lt_one hρ
    have hQ_ne : MvPolynomial.eval y (sigmaDenomPoly G) ≠ 0 := by
      rw [← hy_eq]
      exact eval_sigmaDenomPoly_ne_zero_of_lt_one hρ (supportedOn_matrixOfEdgeVec G _) ω
    have hsig0 : sigmaOf Λ ω i j = 0 :=
      (sigmaOf_eq_zero_of_not_sameMaximalClass ⟨hρ, supportedOn_matrixOfEdgeVec G _⟩ ω h).1
    rw [sigmaOf_eq_eval_div (supportedOn_matrixOfEdgeVec G _) hu ω i j, hy_eq,
      div_eq_zero_iff] at hsig0
    exact hsig0.resolve_right hQ_ne
  have hint_nonemp : (interior {y ∈ (Set.univ : Set (ParamIdx G → ℝ)) | f y = 0}).Nonempty :=
    ⟨Sum.elim (0 : EdgeIdx G → ℝ) (fun _ : Unit ↦ (1 : ℝ)),
      interior_maximal (fun y hy ↦ Set.mem_ofPred_eq.mpr ⟨mem_univ y, hzero_on y hy⟩)
        (isOpen_paramSpaceOpen G) (zero_one_mem_paramSpaceOpen G)⟩
  by_contra hne
  exact hint_nonemp.ne_empty
    (hf_an.interior_setOf_eq_zero_eq_empty isPreconnected_univ ⟨θ, mem_univ θ, hne⟩)

/-- Under `HasSelfLoops G`, the symbolic numerator polynomial `sigmaNumPoly G i j` vanishes if and
only if `¬ SameMaximalClass G i j`. -/
theorem sigmaNumPoly_eq_zero_iff_not_sameMaximalClass {G : Digraph V} (hloop : HasSelfLoops G)
    {i j : V} : sigmaNumPoly G i j = 0 ↔ ¬ SameMaximalClass G i j := by
  refine ⟨fun h0 hmc ↦ ?_, sigmaNumPoly_eq_zero_of_not_sameMaximalClass⟩
  obtain ⟨x, hx, hgen⟩ := exists_mem_genericInteractionSet hloop
  have hu := isUnit_one_sub_kronecker_transpose_of_realSpectralRadius_lt_one hx
  have hsig0 : sigmaOf (matrixOfEdgeVec G x) 1 i j = 0 := by
    rw [sigmaOf_eq_eval_div (supportedOn_matrixOfEdgeVec G x) hu 1 i j, h0, map_zero, zero_div]
  exact sigmaOf_ne_zero_of_sameMaximalClass hgen one_ne_zero hmc hsig0

/-- For every `Λ ∈ interactionSpace G` and `ω : ℝ`,
`(jacobianMatrix G Λ ω).rank ≤ min (nrCount G) (ncPrime G)`. -/
theorem rank_jacobianMatrix_le_min {G : Digraph V} {Λ : Matrix V V ℝ}
    (hΛ : Λ ∈ interactionSpace G) (ω : ℝ) :
    (jacobianMatrix G Λ ω).rank ≤ min (nrCount G) (ncPrime G) := by
  classical
  refine le_min ?_ ?_
  · have hcard_edge : Fintype.card (EdgeIdx G) = edgeCount G := by
      rw [edgeCount_eq_arcCount, Digraph.arcCount_eq_card_filter]; exact Fintype.card_subtype _
    have hcard_param : Fintype.card (ParamIdx G) = nrCount G := by
      rw [Fintype.card_sum, hcard_edge, Fintype.card_unit]; rfl
    exact hcard_param ▸ Matrix.rank_le_card_height (jacobianMatrix G Λ ω)
  · rw [Matrix.rank_eq_finrank_span_cols]
    let J := jacobianMatrix G Λ ω
    let S := unorderedPairsSameMC G
    let φ : (S → ℝ) →ₗ[ℝ] (ParamIdx G → ℝ) :=
      { toFun := fun f ↦ ∑ p : S, f p • J.col p.1
        map_add' := fun f g ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c f ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]; rfl }
    have hspan : Submodule.span ℝ (Set.range J.col) ≤ LinearMap.range φ := by
      rw [Submodule.span_le]; rintro _ ⟨c, rfl⟩
      induction c using Sym2.ind with
      | _ i j =>
        by_cases hmc : SameMaximalClass G i j
        · let p : S := ⟨s(i, j), mem_unorderedPairsSameMC_mk.mpr hmc⟩
          refine ⟨fun q ↦ if q = p then 1 else 0, ?_⟩
          change (∑ q : S, (if q = p then (1 : ℝ) else 0) • J.col q.1) = J.col s(i, j)
          rw [Finset.sum_eq_single p (fun q _ hqp ↦ by simp [hqp])
            (fun hp ↦ (hp (Finset.mem_univ p)).elim)]
          simp [p]
        · have h0 : J.col s(i, j) = 0 := jacobianMatrix_col_eq_zero_of_not_sameMaximalClass hΛ ω hmc
          rw [h0]; exact Submodule.zero_mem _
    calc Module.finrank ℝ (Submodule.span ℝ (Set.range J.col))
        ≤ Module.finrank ℝ (LinearMap.range φ) := Submodule.finrank_mono hspan
      _ ≤ Module.finrank ℝ (S → ℝ) := LinearMap.finrank_range_le φ
      _ = Fintype.card S := Module.finrank_pi ℝ
      _ = S.card := Fintype.card_coe S
      _ = ncPrime G := rfl

/-- Under `HasSelfLoops G`, for every `Λ ∈ genericInteractionSet G` and `ω ≠ 0`,
`Fintype.card V ≤ (jacobianMatrix G Λ ω).rank`. -/
theorem card_le_rank_jacobianMatrix {G : Digraph V} (hloop : HasSelfLoops G) {Λ : Matrix V V ℝ}
    (hΛ : Λ ∈ genericInteractionSet G) {ω : ℝ} (hω : ω ≠ 0) :
    Fintype.card V ≤ (jacobianMatrix G Λ ω).rank := by
  have hu := isUnit_one_sub_kronecker_of_realSpectralRadius_lt_one
    (mem_genericInteractionSet_iff.mp hΛ).1.1
  rw [rank_jacobianMatrix_eq_rank_psiB G hu ω, Matrix.rank_eq_finrank_span_cols]
  let M := psiProj G (extBMatrix Λ ω)
  let rowEmb : V → ParamIdx G := fun i ↦ Sum.inl ⟨(i, i), hloop.adj i⟩
  let colEmb : V → V × V := fun j ↦ (j, j)
  let D : Matrix V V ℝ := M.submatrix rowEmb colEmb
  have hD_diag : D = Matrix.diagonal (fun i : V ↦ 2 * (sigmaOf Λ ω * Λ) i i) := by
    ext i j
    simp only [D, M, rowEmb, colEmb, Matrix.submatrix_apply, psiProj_apply_inl,
      extBMatrix_inl_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; ring
    · simp [hij]
  have hD_det : IsUnit D.det := by
    rw [hD_diag, Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun i _ ↦ mul_ne_zero two_ne_zero (sigmaOf_mul_diag_ne_zero hΛ hω i)
  have hlin : LinearIndependent ℝ (fun j : V ↦
      (⟨M.col (colEmb j), Submodule.subset_span ⟨colEmb j, rfl⟩⟩ :
        Submodule.span ℝ (Set.range M.col))) := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hg_val := congrArg Subtype.val hg
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero] at hg_val
    have hmul0 : D *ᵥ g = 0 := by
      ext i
      have hi := congrFun hg_val (rowEmb i)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.col_apply] at hi
      rw [Pi.zero_apply]
      simpa only [D, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, mul_comm] using hi
    have hinv := congrArg (D⁻¹ *ᵥ ·) hmul0
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hD_det, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hinv
    exact fun j ↦ congrFun hinv j
  exact hlin.fintype_card_le_finrank

/-- Under `HasSelfLoops G`, for every `Λ ∈ genericInteractionSet G` and `ω ≠ 0`,
`Fintype.card V ≤ (jacobianMatrix G Λ ω).rank ≤ min (nrCount G) (ncPrime G)`. -/
theorem card_le_rank_jacobianMatrix_and_le_min {G : Digraph V} (hloop : HasSelfLoops G)
    {Λ : Matrix V V ℝ} (hΛ : Λ ∈ genericInteractionSet G) {ω : ℝ} (hω : ω ≠ 0) :
    Fintype.card V ≤ (jacobianMatrix G Λ ω).rank ∧
      (jacobianMatrix G Λ ω).rank ≤ min (nrCount G) (ncPrime G) :=
  ⟨card_le_rank_jacobianMatrix hloop hΛ hω,
    rank_jacobianMatrix_le_min (mem_genericInteractionSet_iff.mp hΛ).1 ω⟩

/-- Under `HasSelfLoops G` and `ω ≠ 0`, the set of edge-weight vectors in `edgeSpaceOpen G` where
the Jacobian rank bounds fail has Lebesgue measure zero. -/
theorem measure_not_rank_jacobianMatrix_bounds_eq_zero {G : Digraph V} (hloop : HasSelfLoops G)
    [Fintype (EdgeIdx G)] {ω : ℝ} (hω : ω ≠ 0) :
    (volume : Measure (EdgeIdx G → ℝ))
      {x ∈ edgeSpaceOpen G |
        ¬ (Fintype.card V ≤ (jacobianMatrix G (matrixOfEdgeVec G x) ω).rank ∧
          (jacobianMatrix G (matrixOfEdgeVec G x) ω).rank ≤ min (nrCount G) (ncPrime G))} = 0 := by
  refine measure_mono_null (fun x hx_mem ↦ ?_) (measure_compl_genericInteractionSet_eq_zero hloop)
  obtain ⟨hx, hnot⟩ := Set.mem_ofPred_eq.mp hx_mem
  exact ⟨hx, fun hgen ↦ hnot (card_le_rank_jacobianMatrix_and_le_min hloop hgen hω)⟩

end SupportMulAndJacobianColumns

/-! ### 4. Concrete 3-Vertex Witness (`exampleVeeFinThree`) -/

section Witness

/-- Concrete realization of covariance-support maximal-class reconstruction and Jacobian rank
bounds on `exampleVeeFinThree` (`0 → 1, 2 → 1` with self-loops on `Fin 3`). -/
theorem exists_sigmaSupport_and_rank_exampleVeeFinThree :
    ∃ Λ ∈ genericInteractionSet exampleVeeFinThree,
      sigmaNeighborhoodFamily (sigmaOf Λ 1) = {{0, 1}, {0, 1, 2}, {1, 2}} ∧
      sigmaNonCliqueFamily (sigmaOf Λ 1) = {{0, 1, 2}} ∧
      sigmaNeighborhoodFamily (sigmaOf Λ 1) \ sigmaNonCliqueFamily (sigmaOf Λ 1) =
        {{0, 1}, {1, 2}} ∧
      3 ≤ (jacobianMatrix exampleVeeFinThree Λ 1).rank ∧
      (jacobianMatrix exampleVeeFinThree Λ 1).rank ≤ 5 := by
  obtain ⟨x, _, hΛ⟩ := exists_mem_genericInteractionSet hasSelfLoops_exampleVeeFinThree
  let Λ := matrixOfEdgeVec exampleVeeFinThree x
  have hmc_eq := maximalClasses_exampleVeeFinThree
  have hsame : ∀ i j : Fin 3,
      SameMaximalClass exampleVeeFinThree i j ↔ ¬ ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0)) := by
    intro i j; rw [sameMaximalClass_iff, hmc_eq]; fin_cases i <;> fin_cases j <;> simp
  have hC : ∀ i : Fin 3, sigmaNeighborhood (sigmaOf Λ 1) i =
      {j | ¬ ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0))} := fun i ↦ by
    ext j; rw [mem_sigmaNeighborhood_iff, sigmaOf_ne_zero_iff_sameMaximalClass hΛ one_ne_zero,
      hsame]; rfl
  have hC0 : sigmaNeighborhood (sigmaOf Λ 1) 0 = {0, 1} := by rw [hC 0]; ext j; fin_cases j <;> simp
  have hC1 : sigmaNeighborhood (sigmaOf Λ 1) 1 = {0, 1, 2} := by
    rw [hC 1]; ext j; fin_cases j <;> simp
  have hC2 : sigmaNeighborhood (sigmaOf Λ 1) 2 = {1, 2} := by rw [hC 2]; ext j; fin_cases j <;> simp
  have hfam : sigmaNeighborhoodFamily (sigmaOf Λ 1) = {{0, 1}, {0, 1, 2}, {1, 2}} := by
    ext C; rw [mem_sigmaNeighborhoodFamily_iff]; constructor
    · rintro ⟨i, rfl⟩; fin_cases i
      · exact .inl hC0
      · exact .inr (.inl hC1)
      · exact .inr (.inr hC2)
    · rintro (rfl | rfl | rfl); exacts [⟨0, hC0⟩, ⟨1, hC1⟩, ⟨2, hC2⟩]
  have hsdiff : sigmaNeighborhoodFamily (sigmaOf Λ 1) \ sigmaNonCliqueFamily (sigmaOf Λ 1) =
      {{0, 1}, {1, 2}} := by rw [← maximalClasses_eq_sigmaSupport_sdiff hΛ one_ne_zero, hmc_eq]
  have hnoncl : sigmaNonCliqueFamily (sigmaOf Λ 1) = {{0, 1, 2}} := by
    ext C; constructor
    · intro hC
      have hmem := (mem_sigmaNonCliqueFamily_iff.mp hC).1; rw [hfam] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact False.elim ((hsdiff ▸ Set.mem_insert _ _).2 hC)
      · rfl
      · exact False.elim ((hsdiff ▸ Set.mem_insert_of_mem _ rfl).2 hC)
    · rintro rfl
      refine mem_sigmaNonCliqueFamily_iff.mpr ⟨by rw [hfam]; exact .inr (.inl rfl), 0, by simp, 2,
        by simp, not_not.mp fun hne ↦ (hsame 0 2).mp
          ((sigmaOf_ne_zero_iff_sameMaximalClass hΛ one_ne_zero).mp hne) (.inl ⟨rfl, rfl⟩)⟩
  obtain ⟨hlb, hub⟩ :=
    card_le_rank_jacobianMatrix_and_le_min hasSelfLoops_exampleVeeFinThree hΛ one_ne_zero
  obtain ⟨hnc, hnr, _⟩ := ncPrime_lt_nrCount_exampleVeeFinThree
  rw [Fintype.card_fin] at hlb; rw [hnr, hnc] at hub
  exact ⟨Λ, hΛ, hfam, hnoncl, hsdiff, hlb, le_trans hub (by decide)⟩
end Witness
end Papers.arxiv_2504_03466
