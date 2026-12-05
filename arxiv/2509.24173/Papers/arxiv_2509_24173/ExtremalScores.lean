module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sun-Moon Yoon, Hyun-Young Park, Seung-Hyun
   Nam, Si-Hyeon Lee, "Fundamental Limit of Discrete Distribution Estimation under
   Utility-Optimized Local Differential Privacy", arXiv:2509.24173 (v1),
   https://arxiv.org/abs/2509.24173, DOI: https://doi.org/10.1109/TIFS.2026.3696567. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24173.Defs
public import Papers.arxiv_2509_24173.ExtremalAndFisher
public import Papers.arxiv_2509_24173.ExtremalULDP
public import Papers.arxiv_2509_24173.InverseTrace
public import Papers.arxiv_2509_24173.SaddleClosedForm
public import Papers.arxiv_2509_24173.SubspaceDecomp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Extremal ULDP Scores, Subspace Projections, and Fisher Block Traces

This module formalizes the output marginals, Table I score vectors and subspace projections,
squared projected score norms, induced uniformity mixture distribution `tOfExtremal`, exact
Fisher block traces, and the block-level $\mathrm{tr}_{-1}$ lower bound for extremal
$(v, \epsilon)$-ULDP mechanisms at $P^{(\alpha)}$ from `arXiv:2509.24173v1` under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2509_24173.outputMarginal_extremalULDPMech_inl`,
  `Papers.arxiv_2509_24173.outputMarginal_extremalULDPMech_inr`,
  `Papers.arxiv_2509_24173.mem_mechSupport_extremalULDPMech_inl`,
  `Papers.arxiv_2509_24173.mem_mechSupport_extremalULDPMech_inr`:
  output marginals at $P^{(\alpha)}$ and support characterizations.
- `Papers.arxiv_2509_24173.scoreVec_extremalULDPMech_inl`,
  `Papers.arxiv_2509_24173.scoreVec_extremalULDPMech_inr`,
  `Papers.arxiv_2509_24173.projH1_scoreVec_extremalULDPMech_inl`,
  `Papers.arxiv_2509_24173.projH2_scoreVec_extremalULDPMech_inl`,
  `Papers.arxiv_2509_24173.projH3_scoreVec_extremalULDPMech_inl`,
  `Papers.arxiv_2509_24173.projH1_scoreVec_extremalULDPMech_inr`,
  `Papers.arxiv_2509_24173.projH2_scoreVec_extremalULDPMech_inr`,
  `Papers.arxiv_2509_24173.projH3_scoreVec_extremalULDPMech_inr`:
  Table I components of $\eta_{P^{(\alpha)}, Q}(y)$ and $\Pi_1, \Pi_2, \Pi_3$.
- `Papers.arxiv_2509_24173.sum_sq_projH1_scoreVec_extremalULDPMech_inl`,
  `Papers.arxiv_2509_24173.sum_sq_projH2_scoreVec_extremalULDPMech_inl`,
  `Papers.arxiv_2509_24173.sum_sq_projH3_scoreVec_extremalULDPMech_inl`,
  `Papers.arxiv_2509_24173.sum_sq_projH1_scoreVec_extremalULDPMech_inr`,
  `Papers.arxiv_2509_24173.sum_sq_projH2_scoreVec_extremalULDPMech_inr`,
  `Papers.arxiv_2509_24173.sum_sq_projH3_scoreVec_extremalULDPMech_inr`:
  squared $\ell_2$ norms of the projected score vectors.
- `Papers.arxiv_2509_24173.tOfExtremal`, `Papers.arxiv_2509_24173.tOfExtremal_mem_stdSimplex`,
  `Papers.arxiv_2509_24173.trace_fisherMatrix_onbH1_extremal`,
  `Papers.arxiv_2509_24173.trace_fisherMatrix_onbH2_extremal`,
  `Papers.arxiv_2509_24173.trace_fisherMatrix_onbH3_extremal`,
  `Papers.arxiv_2509_24173.onbDecomp`,
  `Papers.arxiv_2509_24173.uldpObjectiveENNReal_le_trInv_fisherMatrix`,
  `Papers.arxiv_2509_24173.uldpObjectiveENNReal_le_trInv_fisherMatrix_of_onb`:
  induced mixture PMF $t(Q) \in \Delta_v$, exact Fisher block traces, and the inverse-trace
  lower bound $M(\alpha, t(Q)) \le \mathrm{tr}_{-1}(J_{P^{(\alpha)}, Q})$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2509.24173v1`):

- Table I (`\label{tab:compScoreFuncAndProj}`, lines 1012–1028):
  `scoreVec_extremalULDPMech_inl`–`projH3_scoreVec_extremalULDPMech_inr`.
- Section V-C, eq. (51) and Appendix C-F
  (`\label{app:proofConvPart}`, lines 1165–1211, eqs. `\label{eq:trFIandNormProj}`):
  `sum_sq_projH1_scoreVec_extremalULDPMech_inl`–`uldpObjectiveENNReal_le_trInv_fisherMatrix_of_onb`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2509_24173

/-! ### Private Summation and Positivity Helpers -/

private lemma sum_sensitive_add_nonSensitive {w : ℕ} (v : ℕ) (f : Fin w → ℝ) :
    (∑ x ∈ sensitiveSet w v, f x) + (∑ x ∈ nonSensitiveSet w v, f x) = ∑ x : Fin w, f x := by
  rw [← Finset.sum_union (disjoint_sensitiveSet_nonSensitiveSet w v),
    sensitiveSet_union_nonSensitiveSet]

private lemma sum_sensitiveSet_eq {w v : ℕ} (hvw : v ≤ w) (f : Fin w → ℝ) :
    ∑ x ∈ sensitiveSet w v, f x = ∑ i : Fin v, f ⟨i.1, Nat.lt_of_lt_of_le i.2 hvw⟩ := by
  have heq : sensitiveSet w v = Finset.map (Fin.castLEEmb hvw) Finset.univ := by
    ext x
    simp only [mem_sensitiveSet_iff, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun hx ↦ ⟨⟨x.1, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩
  rw [heq, Finset.sum_map]; rfl

private lemma sum_fin_ite_mem {v : ℕ} (y : Finset (Fin v)) (a b : ℝ) :
    ∑ i : Fin v, (if i ∈ y then a else b) =
      (y.card : ℝ) * a + ((v : ℝ) - (y.card : ℝ)) * b := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h1 : (Finset.univ.filter (· ∈ y)).card = y.card := by simp
  have h2 : (Finset.univ.filter (· ∉ y)).card = v - y.card := by
    have heq : Finset.univ.filter (· ∉ y) = yᶜ := by ext; simp
    rw [heq, Finset.card_compl, Fintype.card_fin]
  rw [h1, h2, Nat.cast_sub ((Finset.card_le_univ y).trans (Fintype.card_fin v).le)]

private lemma sum_nonSensitiveSet_const {w v : ℕ} (hvw : v ≤ w) (c : ℝ) :
    ∑ _x ∈ nonSensitiveSet w v, c = ((w : ℝ) - (v : ℝ)) * c := by
  rw [Finset.sum_const, card_nonSensitiveSet hvw, nsmul_eq_mul, Nat.cast_sub hvw]

private lemma sum_sensitiveSet_const {w v : ℕ} (hvw : v ≤ w) (c : ℝ) :
    ∑ _x ∈ sensitiveSet w v, c = (v : ℝ) * c := by
  rw [Finset.sum_const, card_sensitiveSet hvw, nsmul_eq_mul]

private lemma alpha_lin_pos {v : ℕ} (hv : 1 ≤ v) {k ε α : ℝ} (hk : 0 ≤ k) (hε : 0 ≤ ε)
    (hα : 0 ≤ α) : 0 < α * k * (Real.exp ε - 1) + (v : ℝ) := by
  have : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv
  have : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  positivity

private lemma exp_k_factor_pos {v : ℕ} (j : Fin v) {ε : ℝ} (hε : 0 ≤ ε) :
    0 < (j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ) := by
  have : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have : (0 : ℝ) < (j.1 + 1 : ℝ) := by positivity
  nlinarith [show (j.1 + 1 : ℝ) ≤ (v : ℝ) from by exact_mod_cast j.2]

/-! ### Section 1: Output Marginals and Support of Extremal ULDP Mechanisms -/

/-- Output marginal probability $Q_{P^{(\alpha)}}(y)$ of an extremal $(v, \epsilon)$-ULDP
mechanism at $P^{(\alpha)}$ on a protected output $y \in \mathcal{Y}_{\mathrm{P}}$. -/
theorem outputMarginal_extremalULDPMech_inl {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w)
    (ε α : ℝ) (γ : ProtOut v → ℝ) (y : ProtOut v) :
    outputMarginal (extremalULDPMech w v ε γ) (distPAlpha w v α) (Sum.inl y) =
      γ y * (α * (y.1.card : ℝ) * (Real.exp ε - 1) + (v : ℝ)) / (v : ℝ) := by
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hwv_ne : (w : ℝ) - (v : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Nat.cast_lt.mpr hvw))
  rw [outputMarginal_apply, ← sum_sensitive_add_nonSensitive v]
  have hsens : ∑ x ∈ sensitiveSet w v,
        distPAlpha w v α x * extremalULDPMech w v ε γ x (Sum.inl y) =
      (α / (v : ℝ)) * ((y.1.card : ℝ) * (γ y * Real.exp ε) +
        ((v : ℝ) - (y.1.card : ℝ)) * γ y) := by
    rw [sum_sensitiveSet_eq hvw.le, ← sum_fin_ite_mem y.1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [distPAlpha_of_lt α (x := ⟨i.1, Nat.lt_of_lt_of_le i.2 hvw.le⟩) i.2,
      extremalULDPMech_apply_inl]
    simp [i.2]
  have hns : ∑ x ∈ nonSensitiveSet w v,
        distPAlpha w v α x * extremalULDPMech w v ε γ x (Sum.inl y) =
      ((w : ℝ) - (v : ℝ)) * (((1 - α) / ((w : ℝ) - (v : ℝ))) * γ y) := by
    rw [← sum_nonSensitiveSet_const hvw.le]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxle := mem_nonSensitiveSet_iff.mp hx
    rw [distPAlpha_of_le α hxle, extremalULDPMech_apply_inl]
    simp [Nat.not_lt.mpr hxle]
  rw [hsens, hns]; field_simp [hv_ne, hwv_ne]; ring

/-- Output marginal probability $Q_{P^{(\alpha)}}(\{x_0\})$ of an extremal $(v, \epsilon)$-ULDP
mechanism at $P^{(\alpha)}$ on an invertible output $x_0 \in \mathcal{Y}_{\mathrm{I}}$. -/
theorem outputMarginal_extremalULDPMech_inr {w v : ℕ} (ε α : ℝ) (γ : ProtOut v → ℝ)
    (x₀ : InvOut w v) :
    outputMarginal (extremalULDPMech w v ε γ) (distPAlpha w v α) (Sum.inr x₀) =
      (1 - α) / ((w : ℝ) - (v : ℝ)) * (1 - ∑ y' : ProtOut v, γ y') := by
  rw [outputMarginal_apply]
  trans ∑ x : Fin w, if x = x₀.1 then
      (1 - α) / ((w : ℝ) - (v : ℝ)) * (1 - ∑ y' : ProtOut v, γ y') else 0
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [extremalULDPMech_apply_inr]; split_ifs with h
    · subst h; rw [distPAlpha_of_le α x₀.2]
    · rw [mul_zero]
  · simp

/-- Support characterization for protected outputs of `extremalULDPMech`: for $0 < w$,
`Sum.inl y ∈ mechSupport (extremalULDPMech w v ε γ)` iff `0 < γ y`. -/
theorem mem_mechSupport_extremalULDPMech_inl {w v : ℕ} (hw : 0 < w) (ε : ℝ)
    (γ : ProtOut v → ℝ) (y : ProtOut v) :
    Sum.inl y ∈ mechSupport (extremalULDPMech w v ε γ) ↔ 0 < γ y := by
  rw [mem_mechSupport_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hγy ↦ ⟨⟨0, hw⟩, ?_⟩⟩
  · rw [extremalULDPMech_apply_inl] at hx
    split_ifs at hx <;> first | exact pos_of_mul_pos_left hx (Real.exp_pos ε).le | exact hx
  · rw [extremalULDPMech_apply_inl]
    split_ifs <;> first | exact mul_pos hγy (Real.exp_pos ε) | exact hγy

/-- Support characterization for invertible outputs of `extremalULDPMech`:
`Sum.inr x₀ ∈ mechSupport (extremalULDPMech w v ε γ)` iff `∑ y', γ y' < 1`. -/
theorem mem_mechSupport_extremalULDPMech_inr {w v : ℕ} (ε : ℝ)
    (γ : ProtOut v → ℝ) (x₀ : InvOut w v) :
    Sum.inr x₀ ∈ mechSupport (extremalULDPMech w v ε γ) ↔ ∑ y' : ProtOut v, γ y' < 1 := by
  rw [mem_mechSupport_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hsum ↦ ⟨x₀.1, ?_⟩⟩
  · rw [extremalULDPMech_apply_inr] at hx; split_ifs at hx
    · linarith
    · exact absurd hx (lt_irrefl 0)
  · rw [extremalULDPMech_apply_inr]; simp only [↓reduceIte]; linarith

/-! ### Section 2: Table I Score Vectors and Orthogonal Projections -/

/-- Table I evaluation of $\eta_{P^{(\alpha)}, Q}(\mathrm{inl}\,y)$ for a protected output
$y \in \mathcal{Y}_{\mathrm{P}}$ with $0 < \gamma(y)$. -/
theorem scoreVec_extremalULDPMech_inl {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε α : ℝ}
    (hε : 0 ≤ ε) (hα : 0 ≤ α) {γ : ProtOut v → ℝ} {y : ProtOut v} (hγy : 0 < γ y)
    (x : Fin w) :
    scoreVec (extremalULDPMech w v ε γ) (distPAlpha w v α) (Sum.inl y) x =
      if hx : x.1 < v then
        if ⟨x.1, hx⟩ ∈ y.1 then
          (v : ℝ) * Real.exp ε / (α * (y.1.card : ℝ) * (Real.exp ε - 1) + (v : ℝ))
        else (v : ℝ) / (α * (y.1.card : ℝ) * (Real.exp ε - 1) + (v : ℝ))
      else (v : ℝ) / (α * (y.1.card : ℝ) * (Real.exp ε - 1) + (v : ℝ)) := by
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_ne := (alpha_lin_pos hv (Nat.cast_nonneg y.1.card) hε hα).ne'
  rw [scoreVec_apply, outputMarginal_extremalULDPMech_inl hv hvw ε α γ y,
    extremalULDPMech_apply_inl]
  split_ifs <;> · field_simp [hv_ne, hγy.ne', hd_ne]

/-- Table I evaluation of $\eta_{P^{(\alpha)}, Q}(\mathrm{inr}\,x_0)$ for an invertible output
$x_0 \in \mathcal{Y}_{\mathrm{I}}$ with $\sum_{y'} \gamma(y') < 1$ and $\alpha < 1$. -/
theorem scoreVec_extremalULDPMech_inr {w v : ℕ} (hvw : v < w) (ε : ℝ) {α : ℝ}
    (hα1 : α < 1) {γ : ProtOut v → ℝ} (hγsum : ∑ y' : ProtOut v, γ y' < 1)
    (x₀ : InvOut w v) (x : Fin w) :
    scoreVec (extremalULDPMech w v ε γ) (distPAlpha w v α) (Sum.inr x₀) x =
      if x = x₀.1 then ((w : ℝ) - (v : ℝ)) / (1 - α) else 0 := by
  have hwv_ne : (w : ℝ) - (v : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Nat.cast_lt.mpr hvw))
  have h1α_ne : 1 - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα1)
  have hrem_ne : 1 - ∑ y' : ProtOut v, γ y' ≠ 0 := sub_ne_zero.mpr (ne_of_gt hγsum)
  rw [scoreVec_apply, outputMarginal_extremalULDPMech_inr ε α γ x₀, extremalULDPMech_apply_inr]
  split_ifs
  · field_simp [hwv_ne, h1α_ne, hrem_ne]
  · simp

private lemma sum_sensitiveSet_scoreVec_inl {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε α : ℝ}
    (hε : 0 ≤ ε) (hα : 0 ≤ α) {γ : ProtOut v → ℝ} {y : ProtOut v} (hγy : 0 < γ y) :
    ∑ x ∈ sensitiveSet w v,
        scoreVec (extremalULDPMech w v ε γ) (distPAlpha w v α) (Sum.inl y) x =
      (v : ℝ) * ((y.1.card : ℝ) * (Real.exp ε - 1) + (v : ℝ)) /
        (α * (y.1.card : ℝ) * (Real.exp ε - 1) + (v : ℝ)) := by
  have hd_ne := (alpha_lin_pos hv (Nat.cast_nonneg y.1.card) hε hα).ne'
  rw [sum_sensitiveSet_eq hvw.le]
  have hs : ∑ i : Fin v, scoreVec (extremalULDPMech w v ε γ) (distPAlpha w v α) (Sum.inl y)
        ⟨i.1, Nat.lt_of_lt_of_le i.2 hvw.le⟩ =
      ∑ i : Fin v, if i ∈ y.1 then
        (v : ℝ) * Real.exp ε / (α * (y.1.card : ℝ) * (Real.exp ε - 1) + (v : ℝ))
      else (v : ℝ) / (α * (y.1.card : ℝ) * (Real.exp ε - 1) + (v : ℝ)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [scoreVec_extremalULDPMech_inl hv hvw hε hα hγy]; simp [i.2]
  rw [hs, sum_fin_ite_mem]; field_simp [hd_ne]; ring

private lemma sum_nonSensitiveSet_scoreVec_inl {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε α : ℝ}
    (hε : 0 ≤ ε) (hα : 0 ≤ α) {γ : ProtOut v → ℝ} {y : ProtOut v} (hγy : 0 < γ y) :
    ∑ x ∈ nonSensitiveSet w v,
        scoreVec (extremalULDPMech w v ε γ) (distPAlpha w v α) (Sum.inl y) x =
      ((w : ℝ) - (v : ℝ)) *
        ((v : ℝ) / (α * (y.1.card : ℝ) * (Real.exp ε - 1) + (v : ℝ))) := by
  rw [← sum_nonSensitiveSet_const hvw.le]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [scoreVec_extremalULDPMech_inl hv hvw hε hα hγy]
  simp [Nat.not_lt.mpr (mem_nonSensitiveSet_iff.mp hx)]

/-- Table I evaluation of $\Pi_1(\eta_{P^{(\alpha)}, Q}(\mathrm{inl}\,y))$ for a protected output
$y \in \mathcal{Y}_{\mathrm{P}}$ with $0 < \gamma(y)$. -/
theorem projH1_scoreVec_extremalULDPMech_inl {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε α : ℝ}
    (hε : 0 ≤ ε) (hα : 0 ≤ α) {γ : ProtOut v → ℝ} {y : ProtOut v} (hγy : 0 < γ y)
    (x : Fin w) :
    projH1 w v (scoreVec (extremalULDPMech w v ε γ) (distPAlpha w v α) (Sum.inl y)) x =
      if hx : x.1 < v then
        if ⟨x.1, hx⟩ ∈ y.1 then
          ((v : ℝ) - (y.1.card : ℝ)) * (Real.exp ε - 1) /
            (α * (y.1.card : ℝ) * (Real.exp ε - 1) + (v : ℝ))
        else -((y.1.card : ℝ) * (Real.exp ε - 1)) /
          (α * (y.1.card : ℝ) * (Real.exp ε - 1) + (v : ℝ))
      else 0 := by
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_ne := (alpha_lin_pos hv (Nat.cast_nonneg y.1.card) hε hα).ne'
  by_cases hx : x.1 < v
  · rw [projH1_of_lt _ hx, ← sensitiveSet_def,
      sum_sensitiveSet_scoreVec_inl hv hvw hε hα hγy,
      scoreVec_extremalULDPMech_inl hv hvw hε hα hγy x]
    simp only [hx, ↓reduceDIte]; split_ifs <;> · field_simp [hv_ne, hd_ne]; ring
  · rw [projH1_of_le _ (Nat.not_lt.mp hx)]; simp [hx]

/-- Table I evaluation of $\Pi_2(\eta_{P^{(\alpha)}, Q}(\mathrm{inl}\,y))$ for any protected
output $y \in \mathcal{Y}_{\mathrm{P}}$: identically zero. -/
theorem projH2_scoreVec_extremalULDPMech_inl (w v : ℕ) (ε α : ℝ) (γ : ProtOut v → ℝ)
    (y : ProtOut v) :
    projH2 w v (scoreVec (extremalULDPMech w v ε γ) (distPAlpha w v α) (Sum.inl y)) = 0 := by
  ext x
  by_cases hx : v ≤ x.1
  · have hvw : v < w := lt_of_le_of_lt hx x.2
    have hwv_ne : (w : ℝ) - (v : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Nat.cast_lt.mpr hvw))
    let c : ℝ := γ y / outputMarginal (extremalULDPMech w v ε γ) (distPAlpha w v α) (Sum.inl y)
    have hval : ∀ x' : Fin w, v ≤ x'.1 →
        scoreVec (extremalULDPMech w v ε γ) (distPAlpha w v α) (Sum.inl y) x' = c := fun x' hx' ↦ by
      rw [scoreVec_apply, extremalULDPMech_apply_inl]; simp [Nat.not_lt.mpr hx', c]
    rw [projH2_of_le _ hx, ← nonSensitiveSet_def, hval x hx,
      show (∑ x' ∈ nonSensitiveSet w v,
        scoreVec (extremalULDPMech w v ε γ) (distPAlpha w v α) (Sum.inl y) x') =
        ((w : ℝ) - (v : ℝ)) * c from by
        rw [← sum_nonSensitiveSet_const hvw.le]
        exact Finset.sum_congr rfl fun x' hx' ↦ hval x' (mem_nonSensitiveSet_iff.mp hx'),
      mul_div_cancel_left₀ _ hwv_ne, sub_self, Pi.zero_apply]
  · rw [projH2_of_lt _ (Nat.not_le.mp hx), Pi.zero_apply]

/-- Table I evaluation of $\Pi_3(\eta_{P^{(\alpha)}, Q}(\mathrm{inl}\,y))$ for a protected output
$y \in \mathcal{Y}_{\mathrm{P}}$ with $0 < \gamma(y)$. -/
theorem projH3_scoreVec_extremalULDPMech_inl {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε α : ℝ}
    (hε : 0 ≤ ε) (hα : 0 ≤ α) {γ : ProtOut v → ℝ} {y : ProtOut v} (hγy : 0 < γ y)
    (x : Fin w) :
    projH3 w v (scoreVec (extremalULDPMech w v ε γ) (distPAlpha w v α) (Sum.inl y)) x =
      if x.1 < v then
        (y.1.card : ℝ) * ((w : ℝ) - (v : ℝ)) * (Real.exp ε - 1) /
          ((w : ℝ) * (α * (y.1.card : ℝ) * (Real.exp ε - 1) + (v : ℝ)))
      else
        -((v : ℝ) * (y.1.card : ℝ) * (Real.exp ε - 1)) /
          ((w : ℝ) * (α * (y.1.card : ℝ) * (Real.exp ε - 1) + (v : ℝ))) := by
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw_ne : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hwv_ne : (w : ℝ) - (v : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Nat.cast_lt.mpr hvw))
  have hd_ne := (alpha_lin_pos hv (Nat.cast_nonneg y.1.card) hε hα).ne'
  rw [projH3_def, ← sensitiveSet_def, ← nonSensitiveSet_def,
    sum_sensitiveSet_scoreVec_inl hv hvw hε hα hγy,
    sum_nonSensitiveSet_scoreVec_inl hv hvw hε hα hγy]
  by_cases hx : x.1 < v <;>
    · simp only [hx, ↓reduceIte]; field_simp [hv_ne, hw_ne, hwv_ne, hd_ne]; ring

/-- Table I evaluation of $\Pi_1(\eta_{P^{(\alpha)}, Q}(\mathrm{inr}\,x_0))$ for any invertible
output $x_0 \in \mathcal{Y}_{\mathrm{I}}$: identically zero. -/
theorem projH1_scoreVec_extremalULDPMech_inr (w v : ℕ) (ε α : ℝ) (γ : ProtOut v → ℝ)
    (x₀ : InvOut w v) :
    projH1 w v (scoreVec (extremalULDPMech w v ε γ) (distPAlpha w v α) (Sum.inr x₀)) = 0 := by
  ext x
  have hzero : ∀ x' : Fin w, x'.1 < v →
      scoreVec (extremalULDPMech w v ε γ) (distPAlpha w v α) (Sum.inr x₀) x' = 0 := fun x' hx' ↦ by
    have hne : x' ≠ x₀.1 := fun h ↦ by have hx₀ := x₀.2; rw [← h] at hx₀; omega
    simp [scoreVec_apply, extremalULDPMech_apply_inr, hne]
  by_cases hx : x.1 < v
  · rw [projH1_of_lt _ hx, hzero x hx,
      Finset.sum_eq_zero (fun x' hx' ↦ hzero x' (by simpa using hx')), zero_div, sub_self,
      Pi.zero_apply]
  · rw [projH1_of_le _ (Nat.not_lt.mp hx), Pi.zero_apply]

private lemma sum_nonSensitiveSet_scoreVec_inr {w v : ℕ} (hvw : v < w) (ε : ℝ) {α : ℝ}
    (hα1 : α < 1) {γ : ProtOut v → ℝ} (hγsum : ∑ y' : ProtOut v, γ y' < 1)
    (x₀ : InvOut w v) :
    ∑ x' ∈ nonSensitiveSet w v,
        scoreVec (extremalULDPMech w v ε γ) (distPAlpha w v α) (Sum.inr x₀) x' =
      ((w : ℝ) - (v : ℝ)) / (1 - α) := by
  simp_rw [scoreVec_extremalULDPMech_inr hvw ε hα1 hγsum x₀]
  simp [mem_nonSensitiveSet_iff.mpr x₀.2]

/-- Table I evaluation of $\Pi_2(\eta_{P^{(\alpha)}, Q}(\mathrm{inr}\,x_0))$ for an invertible
output $x_0 \in \mathcal{Y}_{\mathrm{I}}$ with $\sum_{y'} \gamma(y') < 1$ and $\alpha < 1$. -/
theorem projH2_scoreVec_extremalULDPMech_inr {w v : ℕ} (hvw : v < w) (ε : ℝ) {α : ℝ}
    (hα1 : α < 1) {γ : ProtOut v → ℝ} (hγsum : ∑ y' : ProtOut v, γ y' < 1)
    (x₀ : InvOut w v) (x : Fin w) :
    projH2 w v (scoreVec (extremalULDPMech w v ε γ) (distPAlpha w v α) (Sum.inr x₀)) x =
      if x.1 < v then 0
      else if x = x₀.1 then ((w : ℝ) - (v : ℝ) - 1) / (1 - α)
      else -1 / (1 - α) := by
  have hwv_ne : (w : ℝ) - (v : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Nat.cast_lt.mpr hvw))
  have h1α_ne : 1 - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα1)
  by_cases hx : x.1 < v
  · rw [projH2_of_lt _ hx, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
  · rw [projH2_of_le _ (Nat.not_lt.mp hx), ← nonSensitiveSet_def,
      sum_nonSensitiveSet_scoreVec_inr hvw ε hα1 hγsum x₀,
      scoreVec_extremalULDPMech_inr hvw ε hα1 hγsum x₀ x,
      ite_eq_right_iff.mpr fun h ↦ absurd h hx]
    by_cases hxx₀ : x = x₀.1 <;> simp only [hxx₀, ↓reduceIte] <;> field_simp [hwv_ne, h1α_ne]; ring

/-- Table I evaluation of $\Pi_3(\eta_{P^{(\alpha)}, Q}(\mathrm{inr}\,x_0))$ for an invertible
output $x_0 \in \mathcal{Y}_{\mathrm{I}}$ with $\sum_{y'} \gamma(y') < 1$ and $\alpha < 1$. -/
theorem projH3_scoreVec_extremalULDPMech_inr {w v : ℕ} (hvw : v < w) (ε : ℝ) {α : ℝ}
    (hα1 : α < 1) {γ : ProtOut v → ℝ} (hγsum : ∑ y' : ProtOut v, γ y' < 1)
    (x₀ : InvOut w v) (x : Fin w) :
    projH3 w v (scoreVec (extremalULDPMech w v ε γ) (distPAlpha w v α) (Sum.inr x₀)) x =
      if x.1 < v then -((w : ℝ) - (v : ℝ)) / ((w : ℝ) * (1 - α))
      else (v : ℝ) / ((w : ℝ) * (1 - α)) := by
  have hw_ne : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hwv_ne : (w : ℝ) - (v : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Nat.cast_lt.mpr hvw))
  have h1α_ne : 1 - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα1)
  rw [projH3_def, ← sensitiveSet_def, ← nonSensitiveSet_def,
    sum_nonSensitiveSet_scoreVec_inr hvw ε hα1 hγsum x₀,
    Finset.sum_eq_zero (fun x' hx' ↦ by
      have hne : x' ≠ x₀.1 := fun h ↦ by
        have hx₀ := x₀.2; have := mem_sensitiveSet_iff.mp hx'; rw [← h] at hx₀; omega
      rw [scoreVec_extremalULDPMech_inr hvw ε hα1 hγsum x₀ x']; simp [hne])]
  by_cases hx : x.1 < v <;>
    · simp only [hx, ↓reduceIte]; field_simp [hw_ne, hwv_ne, h1α_ne]; ring

/-! ### Section 3: Squared Norms of Projected Score Vectors (`eq:normScoreProtected`,
`eq:normScoreInvertible`) -/

private lemma sum_sq_ite_lt {w v : ℕ} (hvw : v ≤ w) (a b : ℝ) :
    ∑ x : Fin w, (if x.1 < v then a else b) ^ 2 =
      (v : ℝ) * a ^ 2 + ((w : ℝ) - (v : ℝ)) * b ^ 2 := by
  rw [← sum_sensitive_add_nonSensitive v]
  have h1 : ∑ x ∈ sensitiveSet w v, (if x.1 < v then a else b) ^ 2 = (v : ℝ) * a ^ 2 := by
    rw [← sum_sensitiveSet_const hvw]
    exact Finset.sum_congr rfl fun x hx ↦ by simp [mem_sensitiveSet_iff.mp hx]
  have h2 : ∑ x ∈ nonSensitiveSet w v, (if x.1 < v then a else b) ^ 2 =
      ((w : ℝ) - (v : ℝ)) * b ^ 2 := by
    rw [← sum_nonSensitiveSet_const hvw]
    exact Finset.sum_congr rfl fun x hx ↦ by simp [Nat.not_lt.mpr (mem_nonSensitiveSet_iff.mp hx)]
  rw [h1, h2]

/-- Squared $\ell_2$ norm $\|\Pi_1(\eta_{P^{(\alpha)}, Q}(\mathrm{inl}\,y))\|_2^2$ on a protected
output $y$ with $0 < \gamma(y)$ (`eq:normScoreProtected`, $A_{1, k}$). -/
theorem sum_sq_projH1_scoreVec_extremalULDPMech_inl {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w)
    {ε α : ℝ} (hε : 0 ≤ ε) (hα : 0 ≤ α) {γ : ProtOut v → ℝ} {y : ProtOut v} (hγy : 0 < γ y) :
    ∑ x : Fin w,
        (projH1 w v (scoreVec (extremalULDPMech w v ε γ) (distPAlpha w v α) (Sum.inl y)) x) ^ 2 =
      (v : ℝ) * (y.1.card : ℝ) * ((v : ℝ) - (y.1.card : ℝ)) * (Real.exp ε - 1) ^ 2 /
        (α * (y.1.card : ℝ) * (Real.exp ε - 1) + (v : ℝ)) ^ 2 := by
  have hd_ne := (alpha_lin_pos hv (Nat.cast_nonneg y.1.card) hε hα).ne'
  rw [← sum_sensitive_add_nonSensitive v]
  have hns : ∑ x ∈ nonSensitiveSet w v, (projH1 w v
      (scoreVec (extremalULDPMech w v ε γ) (distPAlpha w v α) (Sum.inl y)) x) ^ 2 = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rw [projH1_of_le _ (mem_nonSensitiveSet_iff.mp hx), zero_pow two_ne_zero]
  have hsens : ∑ x ∈ sensitiveSet w v, (projH1 w v
        (scoreVec (extremalULDPMech w v ε γ) (distPAlpha w v α) (Sum.inl y)) x) ^ 2 =
      (y.1.card : ℝ) * (((v : ℝ) - (y.1.card : ℝ)) * (Real.exp ε - 1) /
          (α * (y.1.card : ℝ) * (Real.exp ε - 1) + (v : ℝ))) ^ 2 +
        ((v : ℝ) - (y.1.card : ℝ)) * (-((y.1.card : ℝ) * (Real.exp ε - 1)) /
          (α * (y.1.card : ℝ) * (Real.exp ε - 1) + (v : ℝ))) ^ 2 := by
    rw [sum_sensitiveSet_eq hvw.le, ← sum_fin_ite_mem y.1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [projH1_scoreVec_extremalULDPMech_inl hv hvw hε hα hγy]
    simp only [i.2, ↓reduceDIte]; split_ifs <;> rfl
  rw [hns, add_zero, hsens]; field_simp [hd_ne]; ring

/-- Squared $\ell_2$ norm $\|\Pi_2(\eta_{P^{(\alpha)}, Q}(\mathrm{inl}\,y))\|_2^2$ on a protected
output $y$: zero (`eq:normScoreProtected`, $A_{2, k} = 0$). -/
theorem sum_sq_projH2_scoreVec_extremalULDPMech_inl (w v : ℕ) (ε α : ℝ) (γ : ProtOut v → ℝ)
    (y : ProtOut v) :
    ∑ x : Fin w,
        (projH2 w v (scoreVec (extremalULDPMech w v ε γ) (distPAlpha w v α) (Sum.inl y)) x) ^ 2 =
      0 := by
  simp [projH2_scoreVec_extremalULDPMech_inl]

/-- Squared $\ell_2$ norm $\|\Pi_3(\eta_{P^{(\alpha)}, Q}(\mathrm{inl}\,y))\|_2^2$ on a protected
output $y$ with $0 < \gamma(y)$ (`eq:normScoreProtected`, $A_{3, k}$). -/
theorem sum_sq_projH3_scoreVec_extremalULDPMech_inl {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w)
    {ε α : ℝ} (hε : 0 ≤ ε) (hα : 0 ≤ α) {γ : ProtOut v → ℝ} {y : ProtOut v} (hγy : 0 < γ y) :
    ∑ x : Fin w,
        (projH3 w v (scoreVec (extremalULDPMech w v ε γ) (distPAlpha w v α) (Sum.inl y)) x) ^ 2 =
      (y.1.card : ℝ) ^ 2 * (Real.exp ε - 1) ^ 2 * (v : ℝ) * ((w : ℝ) - (v : ℝ)) /
        ((w : ℝ) * (α * (y.1.card : ℝ) * (Real.exp ε - 1) + (v : ℝ)) ^ 2) := by
  have hw_ne : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_ne := (alpha_lin_pos hv (Nat.cast_nonneg y.1.card) hε hα).ne'
  simp_rw [projH3_scoreVec_extremalULDPMech_inl hv hvw hε hα hγy]
  rw [sum_sq_ite_lt hvw.le]; field_simp [hw_ne, hd_ne]; ring

/-- Squared $\ell_2$ norm $\|\Pi_1(\eta_{P^{(\alpha)}, Q}(\mathrm{inr}\,x_0))\|_2^2$ on an
invertible output $x_0$: zero (`eq:normScoreInvertible`, $A'_1 = 0$). -/
theorem sum_sq_projH1_scoreVec_extremalULDPMech_inr (w v : ℕ) (ε α : ℝ) (γ : ProtOut v → ℝ)
    (x₀ : InvOut w v) :
    ∑ x : Fin w,
        (projH1 w v (scoreVec (extremalULDPMech w v ε γ) (distPAlpha w v α) (Sum.inr x₀)) x) ^ 2 =
      0 := by
  simp [projH1_scoreVec_extremalULDPMech_inr]

/-- Squared $\ell_2$ norm $\|\Pi_2(\eta_{P^{(\alpha)}, Q}(\mathrm{inr}\,x_0))\|_2^2$ on an
invertible output $x_0$ with $\sum_{y'} \gamma(y') < 1$ and $\alpha < 1$
(`eq:normScoreInvertible`, $A'_2$). -/
theorem sum_sq_projH2_scoreVec_extremalULDPMech_inr {w v : ℕ} (hvw : v < w) (ε : ℝ) {α : ℝ}
    (hα1 : α < 1) {γ : ProtOut v → ℝ} (hγsum : ∑ y' : ProtOut v, γ y' < 1)
    (x₀ : InvOut w v) :
    ∑ x : Fin w,
        (projH2 w v (scoreVec (extremalULDPMech w v ε γ) (distPAlpha w v α) (Sum.inr x₀)) x) ^ 2 =
      ((w : ℝ) - (v : ℝ)) * ((w : ℝ) - (v : ℝ) - 1) / (1 - α) ^ 2 := by
  have h1α_ne : 1 - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα1)
  rw [← sum_sensitive_add_nonSensitive v]
  have hsens : ∑ x ∈ sensitiveSet w v, (projH2 w v
      (scoreVec (extremalULDPMech w v ε γ) (distPAlpha w v α) (Sum.inr x₀)) x) ^ 2 = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rw [projH2_of_lt _ (mem_sensitiveSet_iff.mp hx), zero_pow two_ne_zero]
  have hx₀_mem : x₀.1 ∈ nonSensitiveSet w v := mem_nonSensitiveSet_iff.mpr x₀.2
  have hns : ∑ x ∈ nonSensitiveSet w v, (projH2 w v
        (scoreVec (extremalULDPMech w v ε γ) (distPAlpha w v α) (Sum.inr x₀)) x) ^ 2 =
      (((w : ℝ) - (v : ℝ) - 1) / (1 - α)) ^ 2 +
        ((w : ℝ) - (v : ℝ) - 1) * (-1 / (1 - α)) ^ 2 := by
    rw [← Finset.add_sum_erase (nonSensitiveSet w v) _ hx₀_mem,
      projH2_scoreVec_extremalULDPMech_inr hvw ε hα1 hγsum x₀ x₀.1]
    simp only [Nat.not_lt.mpr x₀.2, ↓reduceIte]
    have hcard : (((nonSensitiveSet w v).erase x₀.1).card : ℝ) = (w : ℝ) - (v : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hx₀_mem, card_nonSensitiveSet hvw.le,
        Nat.cast_sub (by omega), Nat.cast_sub hvw.le, Nat.cast_one]
    have htail : ∑ x ∈ (nonSensitiveSet w v).erase x₀.1, (projH2 w v
          (scoreVec (extremalULDPMech w v ε γ) (distPAlpha w v α) (Sum.inr x₀)) x) ^ 2 =
        ((w : ℝ) - (v : ℝ) - 1) * (-1 / (1 - α)) ^ 2 := by
      rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rcases Finset.mem_erase.mp hx with ⟨hne, hmem⟩
      simp [projH2_scoreVec_extremalULDPMech_inr hvw ε hα1 hγsum x₀ x,
        Nat.not_lt.mpr (mem_nonSensitiveSet_iff.mp hmem), hne]
    rw [htail]
  rw [hsens, zero_add, hns]; field_simp [h1α_ne]; ring

/-- Squared $\ell_2$ norm $\|\Pi_3(\eta_{P^{(\alpha)}, Q}(\mathrm{inr}\,x_0))\|_2^2$ on an
invertible output $x_0$ with $\sum_{y'} \gamma(y') < 1$ and $\alpha < 1$
(`eq:normScoreInvertible`, $A'_3$). -/
theorem sum_sq_projH3_scoreVec_extremalULDPMech_inr {w v : ℕ} (hvw : v < w) (ε : ℝ) {α : ℝ}
    (hα1 : α < 1) {γ : ProtOut v → ℝ} (hγsum : ∑ y' : ProtOut v, γ y' < 1)
    (x₀ : InvOut w v) :
    ∑ x : Fin w,
        (projH3 w v (scoreVec (extremalULDPMech w v ε γ) (distPAlpha w v α) (Sum.inr x₀)) x) ^ 2 =
      (v : ℝ) * ((w : ℝ) - (v : ℝ)) / ((w : ℝ) * (1 - α) ^ 2) := by
  have hw_ne : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1α_ne : 1 - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα1)
  simp_rw [projH3_scoreVec_extremalULDPMech_inr hvw ε hα1 hγsum x₀]
  rw [sum_sq_ite_lt hvw.le]; field_simp [hw_ne, h1α_ne]; ring

/-! ### Section 4: Induced Mixture PMF $t(Q)$, Fisher Block Traces, and $\mathrm{tr}_{-1}$ Bound -/

/-- The induced uniformity-size probability mass function $t(Q) \in \Delta_v$ associated with an
extremal $(v, \epsilon)$-ULDP mechanism parameterized by $\gamma : \mathrm{ProtOut}\,v \to
\mathbb{R}$, given by
$t(Q)_k = \sum_{|y| = k} \frac{k e^\epsilon + v - k}{v} \gamma(y)$ ($k = j + 1$). -/
noncomputable def tOfExtremal (v : ℕ) (ε : ℝ) (γ : ProtOut v → ℝ) (j : Fin v) : ℝ :=
  ∑ y : ProtOut v,
    if y.1.card = j.1 + 1 then
      ((j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ)) / (v : ℝ) * γ y
    else 0

/-- Definitional unfolding of `tOfExtremal`. -/
lemma tOfExtremal_def (v : ℕ) (ε : ℝ) (γ : ProtOut v → ℝ) :
    tOfExtremal v ε γ = fun j : Fin v ↦
      ∑ y : ProtOut v,
        if y.1.card = j.1 + 1 then
          ((j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ)) / (v : ℝ) * γ y
        else 0 := by rfl

/-- Coordinate evaluation of `tOfExtremal`. -/
@[simp, grind =]
lemma tOfExtremal_apply (v : ℕ) (ε : ℝ) (γ : ProtOut v → ℝ) (j : Fin v) :
    tOfExtremal v ε γ j =
      ∑ y : ProtOut v,
        if y.1.card = j.1 + 1 then
          ((j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ)) / (v : ℝ) * γ y
        else 0 := by rfl

private lemma sum_fin_sum_protOut_card_eq {v : ℕ} (g : ProtOut v → ℝ) :
    ∑ j : Fin v, ∑ y : ProtOut v, (if y.1.card = j.1 + 1 then g y else 0) =
      ∑ y : ProtOut v, g y := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hpos : 1 ≤ y.1.card := Finset.Nonempty.card_pos y.2
  have hle : y.1.card ≤ v := (Finset.card_le_univ y.1).trans (Fintype.card_fin v).le
  let j₀ : Fin v := ⟨y.1.card - 1, by omega⟩
  simp_rw [show ∀ j : Fin v, (y.1.card = j.1 + 1) ↔ j = j₀ from
    fun j ↦ by rw [Fin.ext_iff]; dsimp [j₀]; omega]
  simp

private lemma sum_protOut_card_eq_gamma {v : ℕ} (hv : 1 ≤ v) {ε : ℝ} (hε : 0 ≤ ε)
    (γ : ProtOut v → ℝ) (j : Fin v) :
    ∑ y : ProtOut v, (if y.1.card = j.1 + 1 then γ y else 0) =
      (v : ℝ) / ((j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ)) *
        tOfExtremal v ε γ j := by
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_ne := (exp_k_factor_pos j hε).ne'
  rw [tOfExtremal_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs
  · field_simp [hv_ne, hd_ne]
  · rw [mul_zero]

private lemma sum_protOut_gamma_mul_card_fn {v : ℕ} (hv : 1 ≤ v) {ε : ℝ} (hε : 0 ≤ ε)
    (γ : ProtOut v → ℝ) (g : ℝ → ℝ) :
    ∑ y : ProtOut v, γ y * g (y.1.card : ℝ) =
      ∑ j : Fin v,
        ((v : ℝ) / ((j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ)) *
          tOfExtremal v ε γ j) * g (j.1 + 1 : ℝ) := by
  rw [← sum_fin_sum_protOut_card_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← sum_protOut_card_eq_gamma hv hε γ j, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs with h
  · rw [show (y.1.card : ℝ) = (j.1 + 1 : ℝ) from by exact_mod_cast h]
  · rw [zero_mul]

/-- For any $w$, $1 \le v$, $0 \le \epsilon$, and valid extremal ULDP parameter $\gamma$
(`IsExtremalULDPGamma w v ε γ`), the induced vector `tOfExtremal v ε γ` belongs to $\Delta_v$. -/
theorem tOfExtremal_mem_stdSimplex {w v : ℕ} (hv : 1 ≤ v) {ε : ℝ} (hε : 0 ≤ ε)
    {γ : ProtOut v → ℝ} (hγ : IsExtremalULDPGamma w v ε γ) :
    tOfExtremal v ε γ ∈ probSimplex v := by
  obtain ⟨hγ_nonneg, hγ_row⟩ := isExtremalULDPGamma_iff.mp hγ
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mem_probSimplex_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [tOfExtremal_apply]
    exact Finset.sum_nonneg fun y _ ↦ by
      split_ifs
      · exact mul_nonneg (div_nonneg (exp_k_factor_pos j hε).le (Nat.cast_nonneg v)) (hγ_nonneg y)
      · exact le_rfl
  · simp_rw [tOfExtremal_apply, show ∀ j : Fin v, ∀ y : ProtOut v, (if y.1.card = j.1 + 1 then
        ((j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ)) / (v : ℝ) * γ y else 0) =
      if y.1.card = j.1 + 1 then
        ((y.1.card : ℝ) * Real.exp ε + (v : ℝ) - (y.1.card : ℝ)) / (v : ℝ) * γ y else 0
      from fun j y ↦ by split_ifs with h <;> simp [h], sum_fin_sum_protOut_card_eq]
    have hterm : ∀ y : ProtOut v,
        ((y.1.card : ℝ) * Real.exp ε + (v : ℝ) - (y.1.card : ℝ)) / (v : ℝ) * γ y =
          (∑ x : Fin v, γ y * (1 + (Real.exp ε - 1) * if x ∈ y.1 then 1 else 0)) / (v : ℝ) :=
      fun y ↦ by
        have hs : ∑ x : Fin v, γ y * (1 + (Real.exp ε - 1) * if x ∈ y.1 then 1 else 0) =
            (y.1.card : ℝ) * (γ y * Real.exp ε) + ((v : ℝ) - (y.1.card : ℝ)) * γ y := by
          rw [← sum_fin_ite_mem y.1]
          exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
        rw [hs]; field_simp [hv_ne]; ring
    simp_rw [hterm, ← Finset.sum_div]; rw [Finset.sum_comm]
    simp_rw [hγ_row, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, div_self hv_ne]

/-- Exact relation between the invertible exit mass $1 - \sum_{y'} \gamma(y')$ and
`uldpDenom2 v ε (tOfExtremal v ε γ)`. -/
theorem one_sub_sum_gamma_eq {w v : ℕ} (hv : 1 ≤ v) {ε : ℝ} (hε : 0 ≤ ε)
    {γ : ProtOut v → ℝ} (hγ : IsExtremalULDPGamma w v ε γ) :
    1 - ∑ y' : ProtOut v, γ y' =
      (Real.exp ε - 1) * uldpDenom2 v ε (tOfExtremal v ε γ) := by
  have ht := tOfExtremal_mem_stdSimplex hv hε hγ
  have hsumγ : ∑ y' : ProtOut v, γ y' = ∑ j : Fin v,
      (v : ℝ) / ((j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ)) *
        tOfExtremal v ε γ j := by
    rw [← sum_fin_sum_protOut_card_eq γ]
    exact Finset.sum_congr rfl fun j _ ↦ sum_protOut_card_eq_gamma hv hε γ j
  conv_lhs => rw [← ht.sum_eq_one]
  rw [hsumγ, ← Finset.sum_sub_distrib, uldpDenom2_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  field_simp [(exp_k_factor_pos j hε).ne']; ring

private lemma trace_fisherMatrix_eq_sum_prot_add_inv {w v : ℕ} {m : Type*} [Fintype m]
    (Q : Fin w → ExtremalOut w v → ℝ) (B : m → Fin w → ℝ) (P : Fin w → ℝ) :
    (fisherMatrix Q B P).trace =
      (∑ y : ProtOut v, outputMarginal Q P (Sum.inl y) *
          ∑ j : m, (dotProduct (scoreVec Q P (Sum.inl y)) (B j)) ^ 2) +
        (∑ x₀ : InvOut w v, outputMarginal Q P (Sum.inr x₀) *
          ∑ j : m, (dotProduct (scoreVec Q P (Sum.inr x₀)) (B j)) ^ 2) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, fisherMatrix_apply, fisherInfo_apply, scoreDir_apply, ← sq]
  rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]; rw [Fintype.sum_sum_type]

private lemma sum_protOut_outputMarginal_mul_card {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w)
    {ε α : ℝ} (hε : 0 ≤ ε) {γ : ProtOut v → ℝ} (hγ : IsExtremalULDPGamma w v ε γ)
    (F : ProtOut v → ℝ) (g : ℝ → ℝ)
    (hF : ∀ y : ProtOut v, 0 < γ y →
      outputMarginal (extremalULDPMech w v ε γ) (distPAlpha w v α) (Sum.inl y) * F y =
        γ y * g (y.1.card : ℝ)) :
    ∑ y : ProtOut v,
        outputMarginal (extremalULDPMech w v ε γ) (distPAlpha w v α) (Sum.inl y) * F y =
      ∑ j : Fin v,
        ((v : ℝ) / ((j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ)) *
          tOfExtremal v ε γ j) * g (j.1 + 1 : ℝ) := by
  obtain ⟨hγ_nonneg, _⟩ := isExtremalULDPGamma_iff.mp hγ
  have hpt : ∀ y : ProtOut v,
      outputMarginal (extremalULDPMech w v ε γ) (distPAlpha w v α) (Sum.inl y) * F y =
        γ y * g (y.1.card : ℝ) := fun y ↦ by
    by_cases hγy : 0 < γ y
    · exact hF y hγy
    · have hγ0 : γ y = 0 := le_antisymm (not_lt.mp hγy) (hγ_nonneg y)
      rw [outputMarginal_extremalULDPMech_inl hv hvw ε α γ y, hγ0, zero_mul, zero_div, zero_mul,
        zero_mul]
  simp_rw [hpt]; exact sum_protOut_gamma_mul_card_fn hv hε γ g

private lemma sum_invOut_outputMarginal_mul {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε α : ℝ}
    (hε : 0 ≤ ε) {γ : ProtOut v → ℝ} (hγ : IsExtremalULDPGamma w v ε γ)
    (F : InvOut w v → ℝ) (c : ℝ) (hF : ∑ y' : ProtOut v, γ y' < 1 → ∀ x₀, F x₀ = c) :
    ∑ x₀ : InvOut w v,
        outputMarginal (extremalULDPMech w v ε γ) (distPAlpha w v α) (Sum.inr x₀) * F x₀ =
      (1 - α) * (Real.exp ε - 1) * uldpDenom2 v ε (tOfExtremal v ε γ) * c := by
  have hwv_ne : (w : ℝ) - (v : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Nat.cast_lt.mpr hvw))
  have hbase : ∑ x₀ : InvOut w v,
        outputMarginal (extremalULDPMech w v ε γ) (distPAlpha w v α) (Sum.inr x₀) * F x₀ =
      (1 - α) * (1 - ∑ y' : ProtOut v, γ y') * c := by
    by_cases hsum : ∑ y' : ProtOut v, γ y' < 1
    · have hcard : (Fintype.card (InvOut w v) : ℝ) = (w : ℝ) - (v : ℝ) := by
        rw [Fintype.card_subtype, ← nonSensitiveSet_def, card_nonSensitiveSet hvw.le,
          Nat.cast_sub hvw.le]
      rw [show (∑ x₀ : InvOut w v,
          outputMarginal (extremalULDPMech w v ε γ) (distPAlpha w v α) (Sum.inr x₀) * F x₀) =
          ∑ _x₀ : InvOut w v, ((1 - α) / ((w : ℝ) - (v : ℝ)) * (1 - ∑ y' : ProtOut v, γ y') * c)
        from Finset.sum_congr rfl fun x₀ _ ↦ by
          rw [outputMarginal_extremalULDPMech_inr ε α γ x₀, hF hsum x₀],
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      field_simp [hwv_ne]
    · have hsum1 : ∑ y' : ProtOut v, γ y' = 1 :=
        le_antisymm (sum_le_one_of_isExtremalULDPGamma hv hε hγ) (not_lt.mp hsum)
      rw [Finset.sum_eq_zero fun x₀ _ ↦ by
        rw [outputMarginal_extremalULDPMech_inr ε α γ x₀, hsum1, sub_self, mul_zero, zero_mul],
        hsum1, sub_self, mul_zero, zero_mul]
  rw [hbase, one_sub_sum_gamma_eq hv hε hγ]; ring

/-- Exact Fisher block trace on $\mathcal{H}_1$ (`eq:TraceFIRestPropToJi`, $i = 1$):
$\mathrm{tr}(B_1) = v (e^\epsilon - 1)^2 \, \mathrm{uldpDenom1}(v, \epsilon, \alpha, t(Q))$. -/
theorem trace_fisherMatrix_onbH1_extremal {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε α : ℝ}
    (hε : 0 ≤ ε) (hα0 : 0 ≤ α) {γ : ProtOut v → ℝ} (hγ : IsExtremalULDPGamma w v ε γ) :
    (fisherMatrix (extremalULDPMech w v ε γ) (onbH1 hvw.le) (distPAlpha w v α)).trace =
      (v : ℝ) * (Real.exp ε - 1) ^ 2 * uldpDenom1 v ε α (tOfExtremal v ε γ) := by
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [trace_fisherMatrix_eq_sum_prot_add_inv]
  simp_rw [sum_sq_dotProduct_onbH1 hv hvw.le]
  have hinv : ∑ x₀ : InvOut w v,
      outputMarginal (extremalULDPMech w v ε γ) (distPAlpha w v α) (Sum.inr x₀) *
        ∑ x : Fin w, (projH1 w v (scoreVec (extremalULDPMech w v ε γ)
          (distPAlpha w v α) (Sum.inr x₀)) x) ^ 2 = 0 :=
    Finset.sum_eq_zero fun x₀ _ ↦ by rw [sum_sq_projH1_scoreVec_extremalULDPMech_inr, mul_zero]
  let g : ℝ → ℝ := fun k ↦ k * ((v : ℝ) - k) * (Real.exp ε - 1) ^ 2 /
    (α * k * (Real.exp ε - 1) + (v : ℝ))
  rw [hinv, add_zero, sum_protOut_outputMarginal_mul_card hv hvw hε hγ _ g fun y hγy ↦ by
      rw [outputMarginal_extremalULDPMech_inl hv hvw ε α γ y,
        sum_sq_projH1_scoreVec_extremalULDPMech_inl hv hvw hε hα0 hγy]
      dsimp [g]; field_simp [hv_ne, (alpha_lin_pos hv (Nat.cast_nonneg y.1.card) hε hα0).ne'],
    uldpDenom1_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp [g]
  field_simp [(exp_k_factor_pos j hε).ne', (alpha_lin_pos hv (by positivity) hε hα0).ne']

/-- Exact Fisher block trace on $\mathcal{H}_2$ (`eq:TraceFIRestPropToJi`, $i = 2$):
$\mathrm{tr}(B_2) = \frac{(w - v - 1)(w - v)(e^\epsilon - 1)}{1 - \alpha} \,
\mathrm{uldpDenom2}(v, \epsilon, t(Q))$. -/
theorem trace_fisherMatrix_onbH2_extremal {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε α : ℝ}
    (hε : 0 ≤ ε) (hα1 : α < 1) {γ : ProtOut v → ℝ} (hγ : IsExtremalULDPGamma w v ε γ) :
    (fisherMatrix (extremalULDPMech w v ε γ) (onbH2 hvw.le) (distPAlpha w v α)).trace =
      ((w : ℝ) - (v : ℝ) - 1) * ((w : ℝ) - (v : ℝ)) * (Real.exp ε - 1) / (1 - α) *
        uldpDenom2 v ε (tOfExtremal v ε γ) := by
  have h1α_ne : 1 - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα1)
  rw [trace_fisherMatrix_eq_sum_prot_add_inv]
  simp_rw [sum_sq_dotProduct_onbH2 hvw]
  have hprot : ∑ y : ProtOut v,
      outputMarginal (extremalULDPMech w v ε γ) (distPAlpha w v α) (Sum.inl y) *
        ∑ x : Fin w, (projH2 w v (scoreVec (extremalULDPMech w v ε γ)
          (distPAlpha w v α) (Sum.inl y)) x) ^ 2 = 0 :=
    Finset.sum_eq_zero fun y _ ↦ by rw [sum_sq_projH2_scoreVec_extremalULDPMech_inl, mul_zero]
  rw [hprot, zero_add, sum_invOut_outputMarginal_mul hv hvw hε hγ _
    (((w : ℝ) - (v : ℝ)) * ((w : ℝ) - (v : ℝ) - 1) / (1 - α) ^ 2)
    (fun hsum x₀ ↦ sum_sq_projH2_scoreVec_extremalULDPMech_inr hvw ε hα1 hsum x₀)]
  field_simp [h1α_ne]

private lemma block3_term_alg {v w t k e1 a d α : ℝ} (hw : w ≠ 0) (h1α : 1 - α ≠ 0)
    (ha : a ≠ 0) (hd : d ≠ 0) (had : a + (1 - α) * k * e1 = d) :
    v / d * t * (k ^ 2 * e1 ^ 2 * (w - v) / (w * a)) +
      v * (w - v) * e1 / (w * (1 - α)) * (t * (k / d)) =
      v * (w - v) * e1 / (w * (1 - α)) * (t * (k / a)) := by
  have h1 : v / d * t * (k ^ 2 * e1 ^ 2 * (w - v) / (w * a)) +
      v * (w - v) * e1 / (w * (1 - α)) * (t * (k / d)) =
      v * (w - v) * e1 * t * k * (a + (1 - α) * k * e1) / (w * (1 - α) * a * d) := by
    field_simp; ring
  rw [h1, had]; field_simp

/-- Exact Fisher block trace on $\mathcal{H}_3$ (`eq:TraceFIRestPropToJi`, $i = 3$):
$\mathrm{tr}(B_3) = \frac{v (w - v)(e^\epsilon - 1)}{w (1 - \alpha)} \,
\mathrm{uldpDenom3}(v, \epsilon, \alpha, t(Q))$. -/
theorem trace_fisherMatrix_onbH3_extremal {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε α : ℝ}
    (hε : 0 ≤ ε) (hα0 : 0 ≤ α) (hα1 : α < 1) {γ : ProtOut v → ℝ}
    (hγ : IsExtremalULDPGamma w v ε γ) :
    (fisherMatrix (extremalULDPMech w v ε γ) (onbH3 w v) (distPAlpha w v α)).trace =
      (v : ℝ) * ((w : ℝ) - (v : ℝ)) * (Real.exp ε - 1) / ((w : ℝ) * (1 - α)) *
        uldpDenom3 v ε α (tOfExtremal v ε γ) := by
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw_ne : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1α_ne : 1 - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα1)
  rw [trace_fisherMatrix_eq_sum_prot_add_inv]
  simp_rw [sum_sq_dotProduct_onbH3 hv hvw]
  let g : ℝ → ℝ := fun k ↦ k ^ 2 * (Real.exp ε - 1) ^ 2 * ((w : ℝ) - (v : ℝ)) /
    ((w : ℝ) * (α * k * (Real.exp ε - 1) + (v : ℝ)))
  rw [sum_protOut_outputMarginal_mul_card hv hvw hε hγ _ g fun y hγy ↦ by
      rw [outputMarginal_extremalULDPMech_inl hv hvw ε α γ y,
        sum_sq_projH3_scoreVec_extremalULDPMech_inl hv hvw hε hα0 hγy]
      dsimp [g]
      field_simp [hv_ne, hw_ne, (alpha_lin_pos hv (Nat.cast_nonneg y.1.card) hε hα0).ne'],
    sum_invOut_outputMarginal_mul hv hvw hε hγ _
      ((v : ℝ) * ((w : ℝ) - (v : ℝ)) / ((w : ℝ) * (1 - α) ^ 2))
      (fun hsum x₀ ↦ sum_sq_projH3_scoreVec_extremalULDPMech_inr hvw ε hα1 hsum x₀)]
  have hinv_rw : (1 - α) * (Real.exp ε - 1) * uldpDenom2 v ε (tOfExtremal v ε γ) *
        ((v : ℝ) * ((w : ℝ) - (v : ℝ)) / ((w : ℝ) * (1 - α) ^ 2)) =
      ∑ j : Fin v,
        (v : ℝ) * ((w : ℝ) - (v : ℝ)) * (Real.exp ε - 1) / ((w : ℝ) * (1 - α)) *
          (tOfExtremal v ε γ j *
            ((j.1 + 1 : ℝ) / ((j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ)))) := by
    rw [uldpDenom2_def, ← Finset.mul_sum]; field_simp [hw_ne, h1α_ne]
  rw [hinv_rw, ← Finset.sum_add_distrib, uldpDenom3_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp [g]
  exact block3_term_alg hw_ne h1α_ne (alpha_lin_pos hv (by positivity) hε hα0).ne'
    (exp_k_factor_pos j hε).ne' (by ring)

/-- Combined orthonormal basis of $\vec{\Delta}_w = \mathcal{H}_1 \oplus \mathcal{H}_2 \oplus
\mathcal{H}_3$ indexed by $(\mathrm{Fin}(v - 1) \oplus \mathrm{Fin}(w - v - 1)) \oplus
\mathrm{Fin}\,1$. -/
noncomputable def onbDecomp {w v : ℕ} (hvw : v ≤ w) :
    (Fin (v - 1) ⊕ Fin (w - v - 1)) ⊕ Fin 1 → (Fin w → ℝ) :=
  Sum.elim (Sum.elim (onbH1 hvw) (onbH2 hvw)) (onbH3 w v)

/-- Definitional unfolding of `onbDecomp`. -/
lemma onbDecomp_def {w v : ℕ} (hvw : v ≤ w) :
    onbDecomp hvw = Sum.elim (Sum.elim (onbH1 hvw) (onbH2 hvw)) (onbH3 w v) := by rfl

/-- Evaluation of `onbDecomp` on the $\mathcal{H}_1$ block. -/
@[simp, grind =]
lemma onbDecomp_apply_inl_inl {w v : ℕ} (hvw : v ≤ w) (j : Fin (v - 1)) :
    onbDecomp hvw (Sum.inl (Sum.inl j)) = onbH1 hvw j := by rfl

/-- Evaluation of `onbDecomp` on the $\mathcal{H}_2$ block. -/
@[simp, grind =]
lemma onbDecomp_apply_inl_inr {w v : ℕ} (hvw : v ≤ w) (j : Fin (w - v - 1)) :
    onbDecomp hvw (Sum.inl (Sum.inr j)) = onbH2 hvw j := by rfl

/-- Evaluation of `onbDecomp` on the $\mathcal{H}_3$ block. -/
@[simp, grind =]
lemma onbDecomp_apply_inr {w v : ℕ} (hvw : v ≤ w) (j : Fin 1) :
    onbDecomp hvw (Sum.inr j) = onbH3 w v j := by rfl

/-- Every basis vector of `onbDecomp` belongs to `directionSubspace w` for $v \le w$. -/
lemma onbDecomp_mem_directionSubspace {w v : ℕ} (hvw : v ≤ w)
    (i : (Fin (v - 1) ⊕ Fin (w - v - 1)) ⊕ Fin 1) :
    onbDecomp hvw i ∈ directionSubspace w := by
  rcases i with (j | j) | j
  · exact subspaceH1_le_directionSubspace w v (onbH1_mem_subspaceH1 hvw j)
  · exact subspaceH2_le_directionSubspace w v (onbH2_mem_subspaceH2 hvw j)
  · exact subspaceH3_le_directionSubspace hvw (onbH3_mem_subspaceH3 w v j)

/-- Orthonormality of `onbDecomp` for $1 \le v < w$. -/
lemma dotProduct_onbDecomp {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w)
    (i j : (Fin (v - 1) ⊕ Fin (w - v - 1)) ⊕ Fin 1) :
    dotProduct (onbDecomp hvw.le i) (onbDecomp hvw.le j) = if i = j then 1 else 0 := by
  rcases i with (i | i) | i <;> rcases j with (j | j) | j
  · simp [dotProduct_onbH1]
  · simp [dotProduct_eq_zero_of_mem_subspaceH1_subspaceH2
      (onbH1_mem_subspaceH1 hvw.le i) (onbH2_mem_subspaceH2 hvw.le j)]
  · simp [dotProduct_eq_zero_of_mem_subspaceH1_subspaceH3
      (onbH1_mem_subspaceH1 hvw.le i) (onbH3_mem_subspaceH3 w v j)]
  · rw [dotProduct_comm]; simp [dotProduct_eq_zero_of_mem_subspaceH1_subspaceH2
      (onbH1_mem_subspaceH1 hvw.le j) (onbH2_mem_subspaceH2 hvw.le i)]
  · simp [dotProduct_onbH2]
  · simp [dotProduct_eq_zero_of_mem_subspaceH2_subspaceH3
      (onbH2_mem_subspaceH2 hvw.le i) (onbH3_mem_subspaceH3 w v j)]
  · rw [dotProduct_comm]; simp [dotProduct_eq_zero_of_mem_subspaceH1_subspaceH3
      (onbH1_mem_subspaceH1 hvw.le j) (onbH3_mem_subspaceH3 w v i)]
  · rw [dotProduct_comm]; simp [dotProduct_eq_zero_of_mem_subspaceH2_subspaceH3
      (onbH2_mem_subspaceH2 hvw.le j) (onbH3_mem_subspaceH3 w v i)]
  · simp [dotProduct_onbH3 hv hvw]

private lemma uldpM_nonneg {w v : ℕ} (hvw : v < w) {ε α : ℝ} {t : Fin v → ℝ}
    (ht : t ∈ probSimplex v) (hε : 0 < ε) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    0 ≤ uldpM1 v ε α t ∧ 0 ≤ uldpM2 w v ε α t ∧ 0 ≤ uldpM3 w v ε α t := by
  have : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have : (0 : ℝ) < (w : ℝ) - (v : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hvw)
  have : (0 : ℝ) ≤ (w : ℝ) - (v : ℝ) - 1 := by
    have : (v : ℝ) + 1 ≤ (w : ℝ) := by exact_mod_cast hvw
    linarith
  have : 0 ≤ 1 - α := sub_nonneg.mpr hα1.le
  have := uldpDenom1_nonneg ht hε hα0
  have := (uldpDenom2_pos ht hε).le
  have := (uldpDenom3_pos ht hε hα0).le
  refine ⟨?_, ?_, ?_⟩
  · rw [uldpM1_def]; split_ifs <;> positivity
  · rw [uldpM2_def]; positivity
  · rw [uldpM3_def]; positivity

/-- Block-level inverse trace lower bound for an extremal $(v, \epsilon)$-ULDP mechanism with
respect to `onbDecomp`: for $1 \le v < w$, $0 < \epsilon$, $0 \le \alpha < 1$, and
`IsExtremalULDPGamma w v ε γ`,
$\mathrm{uldpObjectiveENNReal}\,w\,v\,\epsilon\,\alpha\,(t(Q)) \le
\mathrm{tr}_{-1}(J_{P^{(\alpha)}, Q; \mathrm{onbDecomp}})$,
covering both the nonsingular case and the boundary point mass $v \ge 2 \land t(Q) =
\delta^{(v; v)}$ (where the $\mathcal{H}_1$ block has zero trace and hence $\mathrm{tr}_{-1} =
\top$). -/
theorem uldpObjectiveENNReal_le_trInv_fisherMatrix {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w)
    {ε α : ℝ} (hε : 0 < ε) (hα0 : 0 ≤ α) (hα1 : α < 1) {γ : ProtOut v → ℝ}
    (hγ : IsExtremalULDPGamma w v ε γ) :
    uldpObjectiveENNReal w v ε α (tOfExtremal v ε γ) ≤
      trInv (fisherMatrix (extremalULDPMech w v ε γ) (onbDecomp hvw.le) (distPAlpha w v α)) := by
  let Q := extremalULDPMech w v ε γ
  let Pα := distPAlpha w v α
  let A := fisherMatrix Q (onbDecomp hvw.le) Pα
  have hB1 : A.submatrix (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl) =
      fisherMatrix Q (onbH1 hvw.le) Pα := by ext i j; simp [A, fisherMatrix_apply]
  have hB2 : A.submatrix (Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inr) =
      fisherMatrix Q (onbH2 hvw.le) Pα := by ext i j; simp [A, fisherMatrix_apply]
  have hB3 : A.submatrix Sum.inr Sum.inr = fisherMatrix Q (onbH3 w v) Pα := by
    ext i j; simp [A, fisherMatrix_apply]
  have htr1 := trace_fisherMatrix_onbH1_extremal hv hvw hε.le hα0 hγ
  have ht_mem := tOfExtremal_mem_stdSimplex hv hε.le hγ
  by_cases hsing : ∃ hv2 : 2 ≤ v, tOfExtremal v ε γ = simplexPointMass v ⟨v - 1, by omega⟩
  · rcases hsing with ⟨hv2, ht_eq⟩
    have hnotPD : ¬ A.PosDef := by
      intro hA
      have hB1pd : (fisherMatrix Q (onbH1 hvw.le) Pα).PosDef :=
        hB1 ▸ hA.submatrix (Sum.inl_injective.comp Sum.inl_injective)
      have : Nonempty (Fin (v - 1)) := ⟨⟨0, by omega⟩⟩
      have htr_pos := hB1pd.trace_pos
      rw [htr1, (uldpDenom1_eq_zero_iff hv ht_mem hε hα0).mpr ht_eq, mul_zero] at htr_pos
      exact lt_irrefl 0 htr_pos
    rw [trInv_of_not_posDef hnotPD]; exact le_top
  · have ht_ne : ∀ h : 2 ≤ v, tOfExtremal v ε γ ≠ simplexPointMass v ⟨v - 1, by omega⟩ :=
      fun h heq ↦ hsing ⟨h, heq⟩
    obtain ⟨hM1, hM2, hM3⟩ := uldpM_nonneg hvw ht_mem hε hα0 hα1
    rw [uldpObjectiveENNReal_of_ne w v ε α (tOfExtremal v ε γ) ht_ne, uldpObjective_def,
      ENNReal.ofReal_add (add_nonneg hM1 hM2) hM3, ENNReal.ofReal_add hM1 hM2]
    have htr2 := trace_fisherMatrix_onbH2_extremal hv hvw hε.le hα1 hγ
    have htr3 := trace_fisherMatrix_onbH3_extremal hv hvw hε.le hα0 hα1 hγ
    have hexp_ne : Real.exp ε - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)).ne'
    have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hw_ne : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hwv_ne : (w : ℝ) - (v : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Nat.cast_lt.mpr hvw))
    have h1α_ne : 1 - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα1)
    have h1 : uldpM1 v ε α (tOfExtremal v ε γ) =
        (Fintype.card (Fin (v - 1)) : ℝ) ^ 2 /
          (A.submatrix (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl)).trace := by
      rw [hB1, htr1, Fintype.card_fin, uldpM1_def]
      split_ifs with hv1
      · subst hv1; simp
      · rw [Nat.cast_sub hv, Nat.cast_one]
    have h2 : uldpM2 w v ε α (tOfExtremal v ε γ) =
        (Fintype.card (Fin (w - v - 1)) : ℝ) ^ 2 /
          (A.submatrix (Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inr)).trace := by
      rw [hB2, htr2, Fintype.card_fin, uldpM2_def, Nat.cast_sub (by omega),
        Nat.cast_sub hvw.le, Nat.cast_one]
      by_cases hwv1 : w - v = 1
      · simp [show (w : ℝ) - (v : ℝ) - 1 = 0 by
          rw [← Nat.cast_sub hvw.le, hwv1, Nat.cast_one, sub_self]]
      · have hwv1_ne : (w : ℝ) - (v : ℝ) - 1 ≠ 0 := by
          have : (v : ℝ) + 1 < (w : ℝ) := by exact_mod_cast (by omega : v + 1 < w)
          linarith
        field_simp [hwv_ne, hexp_ne, (uldpDenom2_pos ht_mem hε).ne', h1α_ne, hwv1_ne]
    have h3 : uldpM3 w v ε α (tOfExtremal v ε γ) =
        (Fintype.card (Fin 1) : ℝ) ^ 2 / (A.submatrix Sum.inr Sum.inr).trace := by
      rw [hB3, htr3, Fintype.card_fin, uldpM3_def]
      field_simp [hv_ne, hw_ne, hwv_ne, hexp_ne, (uldpDenom3_pos ht_mem hε hα0).ne', h1α_ne]
      norm_num
    rw [h1, h2, h3]; exact sum_sq_card_div_trace_le_trInv A

/-- Inverse trace lower bound for an extremal $(v, \epsilon)$-ULDP mechanism with respect to any
orthonormal basis $B : \mathrm{Fin}(w - 1) \to \mathbb{R}^w$ of $\vec{\Delta}_w$. -/
theorem uldpObjectiveENNReal_le_trInv_fisherMatrix_of_onb {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w)
    {ε α : ℝ} (hε : 0 < ε) (hα0 : 0 ≤ α) (hα1 : α < 1) {γ : ProtOut v → ℝ}
    (hγ : IsExtremalULDPGamma w v ε γ) {B : Fin (w - 1) → (Fin w → ℝ)}
    (hB_mem : ∀ i : Fin (w - 1), B i ∈ directionSubspace w)
    (hB_orth : ∀ i j : Fin (w - 1), dotProduct (B i) (B j) = if i = j then 1 else 0) :
    uldpObjectiveENNReal w v ε α (tOfExtremal v ε γ) ≤
      trInv (fisherMatrix (extremalULDPMech w v ε γ) B (distPAlpha w v α)) := by
  have heq :
      trInv (fisherMatrix (extremalULDPMech w v ε γ) (onbDecomp hvw.le) (distPAlpha w v α)) =
        trInv (fisherMatrix (extremalULDPMech w v ε γ) B (distPAlpha w v α)) :=
    trInv_fisherMatrix_eq_of_orthonormal _ _
      (by simp only [Fintype.card_sum, Fintype.card_fin]; omega) (Fintype.card_fin (w - 1))
      (onbDecomp_mem_directionSubspace hvw.le) (dotProduct_onbDecomp hv hvw) hB_mem hB_orth
  rw [← heq]
  exact uldpObjectiveENNReal_le_trInv_fisherMatrix hv hvw hε hα0 hα1 hγ

end Papers.arxiv_2509_24173
