module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Basso, Shirshendu Ganguly, Alistair
   Sinclair, Nikhil Srivastava, Zachary Stier, Thuy-Duong Vuong, "On quantum to classical
   comparison for Davies generators", arXiv:2510.07267 (v1), https://arxiv.org/abs/2510.07267.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07267.ClassicalChain
public import Papers.arxiv_2510_07267.GenericAP
public import PaperLib.Probability.MarkovChain.CheegerMixing

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.Kernel.PMF

/-!
# Generalized Cheeger Inequality, Projection Witness, 1D-Orbit Bound, and Generic Field Comparison

Formalizes the generalized Cheeger inequality for continuous-time reversible Markov generators
(`claim:cheeger helper claim`, `prop:generalized cheeger`), the commuting projection witness
(`cor:cheeger`), the one-dimensional orbit and simple Bohr-spectrum extension of Temme's comparison
(`prop:simple comparison result when orbit has dimension 1`), and the generic transverse-field
spectral-gap comparison (`cor:generic transverse field`) for `arXiv:2510.07267v1`.

## Main declarations

- `Papers.arxiv_2510_07267.ctSetMass`, `Papers.arxiv_2510_07267.ctEdgeFlow`,
  `Papers.arxiv_2510_07267.ctConductanceRatio`, `Papers.arxiv_2510_07267.ctBottleneckRatio`,
  `Papers.arxiv_2510_07267.ctDirichlet`, `Papers.arxiv_2510_07267.ctVar`,
  `Papers.arxiv_2510_07267.ctSpectralGap`: continuous-time reversible Markov generator
  conductance and variational spectral gap API.
- `Papers.arxiv_2510_07267.claim_cheeger_helper`,
  `Papers.arxiv_2510_07267.prop_generalized_cheeger`: discrete coarea lemma
  (`claim:cheeger helper claim`, `appendix.tex:96-101`) and generalized Cheeger inequality
  $\Phi^2 \le 2\Lambda\lambda$ (`prop:generalized cheeger`,
  `spectral_gap_in_V0_vs_classical_chain.tex:80-97`).
- `Papers.arxiv_2510_07267.cor_cheeger_real`, `Papers.arxiv_2510_07267.cor_cheeger`:
  existence of a commuting projection $P$ witnessing $\mathcal{E}_{\mathcal{L}}(P) \le
  4\sqrt{DM\lambda_{\mathcal{L}}}\,\mathrm{Var}_\rho(P)$ (`cor:cheeger`, `intro.tex:222-227`).
- `Papers.arxiv_2510_07267.prop_simple_comparison_orbit_dim_one`,
  `Papers.arxiv_2510_07267.prop_simple_comparison_of_hasSimpleBohrSpectrum`:
  extension of Temme's $1/2$ lower bound (`prop:simple comparison result when orbit has`
  `dimension 1`, `intro.tex:340-345`, `appendix.tex:6-41`).
- `Papers.arxiv_2510_07267.cor_generic_transverse_field`:
  generic external-field spectral-gap comparison $\frac{1}{4}\lambda_{\mathcal{L},\mathrm{cl}} \le
  \lambda_{\mathcal{L}} \le \lambda_{\mathcal{L},\mathrm{cl}}$ (`cor:generic transverse field`,
  `intro.tex:242-247`).

## Source correspondence

Corresponds to `intro.tex` lines 222--227, 242--247, 340--345,
`spectral_gap_in_V0_vs_classical_chain.tex` lines 79--130, and
`appendix.tex` lines 6--41 and 92--166.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix ProbabilityTheory

namespace Papers.arxiv_2510_07267

section ContinuousTimeMarkovChain

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Stationary mass $\pi(A) = \sum_{x \in A} \pi(x)$ of a subset $A \subseteq X$. -/
def ctSetMass (π : X → ℝ) (A : Set X) : ℝ := by
  classical
  exact ∑ x : X, if x ∈ A then π x else 0

omit [DecidableEq X] in
lemma ctSetMass_def (π : X → ℝ) (A : Set X) [DecidablePred (· ∈ A)] :
    ctSetMass π A = ∑ x : X, if x ∈ A then π x else 0 := by
  classical
  simp only [ctSetMass]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ A <;> simp [hx]

/-- Continuous-time ergodic edge flow $Q(A, B) = \sum_{x \in A,\, y \in B,\, x \ne y}
\pi(x) P[x \to y]$. -/
def ctEdgeFlow (P : X → X → ℝ) (π : X → ℝ) (A B : Set X) : ℝ := by
  classical
  exact ∑ x : X, ∑ y : X, if x ∈ A ∧ y ∈ B ∧ x ≠ y then π x * P x y else 0

lemma ctEdgeFlow_def (P : X → X → ℝ) (π : X → ℝ) (A B : Set X)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] :
    ctEdgeFlow P π A B =
      ∑ x : X, ∑ y : X, if x ∈ A ∧ y ∈ B ∧ x ≠ y then π x * P x y else 0 := by
  classical
  simp only [ctEdgeFlow]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> by_cases hne : x = y <;> simp [hx, hy, hne]

/-- Boundary conductance ratio $Q(A, A^c) / \pi(A)$. -/
def ctConductanceRatio (P : X → X → ℝ) (π : X → ℝ) (A : Set X) : ℝ :=
  ctEdgeFlow P π A Aᶜ / ctSetMass π A

lemma ctConductanceRatio_def (P : X → X → ℝ) (π : X → ℝ) (A : Set X) :
    ctConductanceRatio P π A = ctEdgeFlow P π A Aᶜ / ctSetMass π A := by
  rfl

/-- Bottleneck ratio (Cheeger constant) $\Phi = \min\{\frac{Q(S, S^c)}{\pi(S)} : 0 < \pi(S) \le
\tfrac{1}{2}\}$ when nonempty, and $1$ otherwise (`prop:generalized cheeger`). -/
def ctBottleneckRatio (P : X → X → ℝ) (π : X → ℝ) : ℝ := by
  classical
  exact if {A : Set X | 0 < ctSetMass π A ∧ ctSetMass π A ≤ 1 / 2}.Nonempty then
    sInf (ctConductanceRatio P π '' {A : Set X | 0 < ctSetMass π A ∧ ctSetMass π A ≤ 1 / 2})
  else 1

lemma ctBottleneckRatio_def (P : X → X → ℝ) (π : X → ℝ)
    [Decidable {A : Set X | 0 < ctSetMass π A ∧ ctSetMass π A ≤ 1 / 2}.Nonempty] :
    ctBottleneckRatio P π =
      if {A : Set X | 0 < ctSetMass π A ∧ ctSetMass π A ≤ 1 / 2}.Nonempty then
        sInf (ctConductanceRatio P π '' {A : Set X | 0 < ctSetMass π A ∧ ctSetMass π A ≤ 1 / 2})
      else 1 := by
  classical
  simp only [ctBottleneckRatio]
  congr

/-- Continuous-time Dirichlet form $\mathcal{E}(f) = \frac{1}{2} \sum_{x \ne y}
(f(x) - f(y))^2 \pi(x) P[x \to y]$. -/
def ctDirichlet (P : X → X → ℝ) (π : X → ℝ) (f : X → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : X, ∑ y : X, if x ≠ y then (f x - f y) ^ 2 * π x * P x y else 0

lemma ctDirichlet_def (P : X → X → ℝ) (π : X → ℝ) (f : X → ℝ) :
    ctDirichlet P π f =
      (1 / 2 : ℝ) * ∑ x : X, ∑ y : X, if x ≠ y then (f x - f y) ^ 2 * π x * P x y else 0 := by
  rfl

/-- Stationary variance $\mathrm{Var}_\pi(f) = \sum_x \pi(x) f(x)^2 -
(\sum_x \pi(x) f(x))^2$. -/
def ctVar (π : X → ℝ) (f : X → ℝ) : ℝ :=
  (∑ x : X, π x * f x ^ 2) - (∑ x : X, π x * f x) ^ 2

omit [DecidableEq X] in
lemma ctVar_def (π : X → ℝ) (f : X → ℝ) :
    ctVar π f = (∑ x : X, π x * f x ^ 2) - (∑ x : X, π x * f x) ^ 2 := by
  rfl

/-- Continuous-time Markov generator spectral gap
$\lambda = \inf_{\mathrm{Var}_\pi(f) > 0} \mathcal{E}(f) / \mathrm{Var}_\pi(f)$
(or $1$ if $\mathrm{Var}_\pi \equiv 0$). -/
def ctSpectralGap (P : X → X → ℝ) (π : X → ℝ) : ℝ := by
  classical
  exact if ∃ f : X → ℝ, 0 < ctVar π f then
    sInf ((fun f ↦ ctDirichlet P π f / ctVar π f) '' {f : X → ℝ | 0 < ctVar π f})
  else 1

lemma ctSpectralGap_def (P : X → X → ℝ) (π : X → ℝ)
    [Decidable (∃ f : X → ℝ, 0 < ctVar π f)] :
    ctSpectralGap P π =
      if ∃ f : X → ℝ, 0 < ctVar π f then
        sInf ((fun f ↦ ctDirichlet P π f / ctVar π f) '' {f : X → ℝ | 0 < ctVar π f})
      else 1 := by
  classical
  simp only [ctSpectralGap]
  congr

omit [DecidableEq X] in
lemma ctSetMass_nonneg {π : X → ℝ} (hπ : ∀ x : X, 0 ≤ π x) (A : Set X) :
    0 ≤ ctSetMass π A := by
  classical
  rw [ctSetMass_def]
  exact Finset.sum_nonneg fun x _ ↦ by split_ifs <;> [exact hπ x; exact le_rfl]

omit [DecidableEq X] in
lemma ctSetMass_mono {π : X → ℝ} (hπ : ∀ x : X, 0 ≤ π x) {A B : Set X} (hAB : A ⊆ B) :
    ctSetMass π A ≤ ctSetMass π B := by
  classical
  rw [ctSetMass_def, ctSetMass_def]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hxA : x ∈ A
  · simp [hxA, hAB hxA]
  · by_cases hxB : x ∈ B <;> simp [hxA, hxB, hπ x]

lemma ctEdgeFlow_nonneg {P : X → X → ℝ} {π : X → ℝ} (hπ : ∀ x : X, 0 ≤ π x)
    (hP : ∀ x y : X, x ≠ y → 0 ≤ P x y) (A B : Set X) : 0 ≤ ctEdgeFlow P π A B := by
  classical
  rw [ctEdgeFlow_def]
  refine Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ ?_
  by_cases h : x ∈ A ∧ y ∈ B ∧ x ≠ y
  · rw [ite_eq_left h]
    exact mul_nonneg (hπ x) (hP x y h.2.2)
  · rw [ite_eq_right h]

lemma exists_mem_ctConductanceRatio_eq_ctBottleneckRatio (P : X → X → ℝ) (π : X → ℝ)
    (hne : {A : Set X | 0 < ctSetMass π A ∧ ctSetMass π A ≤ 1 / 2}.Nonempty) :
    ∃ A : Set X, (0 < ctSetMass π A ∧ ctSetMass π A ≤ 1 / 2) ∧
      ctConductanceRatio P π A = ctBottleneckRatio P π := by
  classical
  obtain ⟨A, hA, hEq⟩ := (hne.image (ctConductanceRatio P π)).csInf_mem (Set.toFinite _)
  exact ⟨A, hA, by rw [ctBottleneckRatio_def P π, ite_eq_left hne, hEq]⟩

lemma ctBottleneckRatio_le_ctConductanceRatio (P : X → X → ℝ) (π : X → ℝ) {A : Set X}
    (hA₀ : 0 < ctSetMass π A) (hA₁ : ctSetMass π A ≤ 1 / 2) :
    ctBottleneckRatio P π ≤ ctConductanceRatio P π A := by
  classical
  rw [ctBottleneckRatio_def P π, ite_eq_left ⟨A, hA₀, hA₁⟩]
  exact csInf_le (Set.toFinite _).bddBelow ⟨A, ⟨hA₀, hA₁⟩, rfl⟩

lemma ctBottleneckRatio_mul_le_ctEdgeFlow {P : X → X → ℝ} {π : X → ℝ}
    (hπ : ∀ x : X, 0 ≤ π x) (hP : ∀ x y : X, x ≠ y → 0 ≤ P x y) {A : Set X}
    (hA₁ : ctSetMass π A ≤ 1 / 2) :
    ctBottleneckRatio P π * ctSetMass π A ≤ ctEdgeFlow P π A Aᶜ := by
  rcases eq_or_lt_of_le (ctSetMass_nonneg hπ A) with h0 | hpos
  · rw [← h0, mul_zero]; exact ctEdgeFlow_nonneg hπ hP A Aᶜ
  · exact (le_div_iff₀ hpos).mp (ctBottleneckRatio_le_ctConductanceRatio P π hpos hA₁)

lemma ctDirichlet_nonneg {P : X → X → ℝ} {π : X → ℝ} (hπ : ∀ x : X, 0 ≤ π x)
    (hP : ∀ x y : X, x ≠ y → 0 ≤ P x y) (f : X → ℝ) : 0 ≤ ctDirichlet P π f := by
  rw [ctDirichlet_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ ?_)
  by_cases hne : x ≠ y
  · rw [ite_eq_left hne]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (hπ x)) (hP x y hne)
  · rw [ite_eq_right hne]

lemma ctDirichlet_indicator {P : X → X → ℝ} {π : X → ℝ}
    (hrev : ∀ x y : X, x ≠ y → π x * P x y = π y * P y x) (A : Set X) :
    ctDirichlet P π (by classical exact fun x ↦ if x ∈ A then 1 else 0) =
      ctEdgeFlow P π A Aᶜ := by
  classical
  rw [ctDirichlet_def, ctEdgeFlow_def]
  have h1 : (∑ x : X, ∑ y : X,
      if x ≠ y then ((if x ∈ A then (1 : ℝ) else 0) -
        (if y ∈ A then (1 : ℝ) else 0)) ^ 2 * π x * P x y else 0) =
      (∑ x : X, ∑ y : X, if x ∈ A ∧ y ∈ Aᶜ ∧ x ≠ y then π x * P x y else 0) +
        ∑ x : X, ∑ y : X, if x ∈ Aᶜ ∧ y ∈ A ∧ x ≠ y then π x * P x y else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hxy : x = y
    · subst hxy; simp
    · by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hxy, hx, hy]
  have h2 : (∑ x : X, ∑ y : X, if x ∈ Aᶜ ∧ y ∈ A ∧ x ≠ y then π x * P x y else 0) =
      ∑ x : X, ∑ y : X, if x ∈ A ∧ y ∈ Aᶜ ∧ x ≠ y then π x * P x y else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hxy : x = y
    · subst hxy; simp
    · by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
        simp [hxy, Ne.symm hxy, hx, hy, hrev y x (Ne.symm hxy)]
  rw [h1, h2]; ring

omit [DecidableEq X] in
lemma ctVar_indicator {π : X → ℝ} (A : Set X) :
    ctVar π (by classical exact fun x ↦ if x ∈ A then 1 else 0) =
      ctSetMass π A * (1 - ctSetMass π A) := by
  classical
  have h1 : (∑ x : X, π x * (if x ∈ A then (1 : ℝ) else 0) ^ 2) = ctSetMass π A := by
    rw [ctSetMass_def]; exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ A <;> simp [hx]
  have h2 : (∑ x : X, π x * (if x ∈ A then (1 : ℝ) else 0)) = ctSetMass π A := by
    rw [ctSetMass_def]; exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ A <;> simp [hx]
  rw [ctVar_def, h1, h2]; ring

lemma ctDirichlet_classicalRate_eq (H : Matrix X X ℂ) (β : ℝ) (G : ℝ → ℝ)
    (S_set : Finset (Matrix X X ℂ)) (U : Matrix.unitaryGroup X ℂ) (E : X → ℝ) (F : X → ℝ) :
    ctDirichlet (classicalRate G S_set U E) (classicalPi H β U) F =
      classicalDirichlet H β G S_set U E F := by
  rw [ctDirichlet_def, classicalDirichlet_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j <;> simp [hij]

lemma ctVar_classicalPi_eq (H : Matrix X X ℂ) (β : ℝ) (U : Matrix.unitaryGroup X ℂ) (F : X → ℝ) :
    ctVar (classicalPi H β U) F = classicalVar H β U F := by
  rw [ctVar_def, classicalVar_def]

lemma ENNReal_ofReal_ctSpectralGap_classical {H : Matrix X X ℂ} {β : ℝ} {G : ℝ → ℝ}
    {S_set : Finset (Matrix X X ℂ)} (hSetup : IsDaviesSetup H β G S_set)
    (U : Matrix.unitaryGroup X ℂ) (E : X → ℝ)
    (hex : ∃ F : X → ℝ, 0 < classicalVar H β U F) :
    ENNReal.ofReal (ctSpectralGap (classicalRate G S_set U E) (classicalPi H β U)) =
      classicalSpectralGap H β G S_set U E := by
  classical
  have hex' : ∃ F : X → ℝ, 0 < ctVar (classicalPi H β U) F := by
    simpa only [ctVar_classicalPi_eq] using hex
  have hP_nn : ∀ i j : X, i ≠ j → 0 ≤ classicalRate G S_set U E i j :=
    fun i j _ ↦ classicalRate_nonneg hSetup.nonnegRates S_set U E i j
  have hπ_nn : ∀ i : X, 0 ≤ classicalPi H β U i :=
    fun i ↦ classicalPi_nonneg hSetup.isHermitian β U i
  have hbdd : BddBelow ((fun F : X → ℝ ↦
      ctDirichlet (classicalRate G S_set U E) (classicalPi H β U) F /
        ctVar (classicalPi H β U) F) '' {F : X → ℝ | 0 < ctVar (classicalPi H β U) F}) :=
    ⟨0, by rintro _ ⟨F, hF, rfl⟩; exact div_nonneg (ctDirichlet_nonneg hπ_nn hP_nn F) hF.le⟩
  refine le_antisymm ?_ ?_
  · rw [classicalSpectralGap_def]
    refine le_iInf fun F ↦ ?_
    rw [classicalRayleigh_def]
    by_cases hF : 0 < classicalVar H β U F
    · rw [ite_eq_left hF, ctSpectralGap_def, ite_eq_left hex']
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← ctDirichlet_classicalRate_eq, ← ctVar_classicalPi_eq H β U F]
      exact csInf_le hbdd
        ⟨F, show 0 < ctVar (classicalPi H β U) F by rwa [ctVar_classicalPi_eq], rfl⟩
    · rw [ite_eq_right hF]; exact le_top
  · obtain ⟨F₀, hF₀⟩ := hex
    have hgap_ne_top : classicalSpectralGap H β G S_set U E ≠ ⊤ := by
      have hlt : classicalRayleigh H β G S_set U E F₀ < ⊤ := by
        rw [classicalRayleigh_def, ite_eq_left hF₀]; exact ENNReal.ofReal_lt_top
      rw [classicalSpectralGap_def]; exact ne_top_of_le_ne_top hlt.ne (iInf_le _ F₀)
    rw [← ENNReal.ofReal_toReal hgap_ne_top, ctSpectralGap_def, ite_eq_left hex']
    refine ENNReal.ofReal_le_ofReal (le_csInf (Set.Nonempty.image _ hex') ?_)
    rintro _ ⟨F, hF, rfl⟩
    have hF' : 0 < classicalVar H β U F := by rwa [← ctVar_classicalPi_eq H β U F]
    have hle : classicalSpectralGap H β G S_set U E ≤ classicalRayleigh H β G S_set U E F := by
      rw [classicalSpectralGap_def]; exact iInf_le _ F
    rw [classicalRayleigh_def, ite_eq_left hF', ← ENNReal.ofReal_toReal hgap_ne_top,
      ENNReal.ofReal_le_ofReal_iff (div_nonneg (by
        rw [← ctDirichlet_classicalRate_eq]
        exact ctDirichlet_nonneg hπ_nn hP_nn F) hF'.le)] at hle
    simpa only [ctDirichlet_classicalRate_eq, ctVar_classicalPi_eq] using hle

private lemma ctSpectralGap_nonneg {P : X → X → ℝ} {π : X → ℝ} (hπ_nn : ∀ x : X, 0 ≤ π x)
    (hP_nn : ∀ x y : X, x ≠ y → 0 ≤ P x y) : 0 ≤ ctSpectralGap P π := by
  classical
  rw [ctSpectralGap_def]
  by_cases hex : ∃ f : X → ℝ, 0 < ctVar π f
  · rw [ite_eq_left hex]
    refine le_csInf (Set.Nonempty.image _ hex) ?_
    rintro _ ⟨f, hf, rfl⟩; exact div_nonneg (ctDirichlet_nonneg hπ_nn hP_nn f) hf.le
  · rw [ite_eq_right hex]; norm_num

end ContinuousTimeMarkovChain

section GeneralizedCheeger

private lemma fin_telescope_lt_real {m : ℕ} (v : Fin (m + 1) → ℝ) (hv : StrictMono v)
    (j : Fin (m + 1)) :
    ∑ i : Fin m, (if v i.castSucc < v j then v i.succ - v i.castSucc else 0) = v j - v 0 := by
  induction j using Fin.induction with
  | zero => simp [hv.lt_iff_lt]
  | succ k ih =>
    have hsplit : ∀ i : Fin m,
        (if v i.castSucc < v k.succ then v i.succ - v i.castSucc else 0) =
          (if v i.castSucc < v k.castSucc then v i.succ - v i.castSucc else 0) +
            (if i = k then v k.succ - v k.castSucc else 0) := fun i ↦ by
      simp only [hv.lt_iff_lt, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
      by_cases hik : i = k
      · subst hik; simp
      · have hne : i.val ≠ k.val := Fin.val_ne_of_ne hik
        by_cases hlt : i.val < k.val <;>
          simp [hlt, hik, show (i.val < k.val + 1) ↔ i.val < k.val by omega]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ih, Finset.sum_ite_eq' Finset.univ k]; simp

private lemma fin_telescope_diff_real {m : ℕ} (v : Fin (m + 1) → ℝ) (hv : StrictMono v)
    (j₁ j₂ : Fin (m + 1)) (h12 : j₁ ≤ j₂) :
    ∑ i : Fin m,
      (if v i.castSucc < v j₂ ∧ ¬ v i.castSucc < v j₁ then v i.succ - v i.castSucc else 0) =
      v j₂ - v j₁ := by
  have hle : v j₁ ≤ v j₂ := hv.monotone h12
  have hpt : ∀ i : Fin m,
      (if v i.castSucc < v j₂ ∧ ¬ v i.castSucc < v j₁ then v i.succ - v i.castSucc else 0) =
        (if v i.castSucc < v j₂ then v i.succ - v i.castSucc else 0) -
          (if v i.castSucc < v j₁ then v i.succ - v i.castSucc else 0) := fun i ↦ by
    by_cases h1 : v i.castSucc < v j₁
    · simp [h1, h1.trans_le hle]
    · by_cases h2 : v i.castSucc < v j₂ <;> simp [h1, h2]
  simp_rw [hpt, Finset.sum_sub_distrib, fin_telescope_lt_real v hv]; ring

/-- **Claim (`claim:cheeger helper claim`, `appendix.tex:96-101`)**:
discrete coarea inequality for a nonnegative antitone function `ψ : X → ℝ` supported on total
stationary mass at most `1 / 2`, written in multiplicative form so it holds unconditionally even
when `ctBottleneckRatio P π = 0`. -/
lemma claim_cheeger_helper {X : Type*} [Fintype X] [DecidableEq X] [LinearOrder X]
    (P : X → X → ℝ) (π : X → ℝ) (hπ_nn : ∀ x : X, 0 ≤ π x)
    (hP_nn : ∀ x y : X, x ≠ y → 0 ≤ P x y)
    {ψ : X → ℝ} (hψ_mono : Antitone ψ) (hψ_nn : ∀ x : X, 0 ≤ ψ x)
    (hψ_supp : (∑ x : X, if 0 < ψ x then π x else 0) ≤ 1 / 2) :
    ctBottleneckRatio P π * (∑ x : X, π x * ψ x) ≤
      ∑ x : X, ∑ y : X, if x < y then (ψ x - ψ y) * (π x * P x y) else 0 := by
  classical
  set vals : Finset ℝ := Finset.univ.image ψ ∪ {0}
  have h0_mem : (0 : ℝ) ∈ vals := Finset.mem_union_right _ (Finset.mem_singleton_self 0)
  set m : ℕ := vals.card - 1
  have hm_card : vals.card = m + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨0, h0_mem⟩)).symm
  set v := vals.orderEmbOfFin hm_card
  have hv_mono : StrictMono v := v.strictMono
  have hv0 : v 0 = 0 := by
    change v ⟨0, Nat.succ_pos m⟩ = 0
    rw [Finset.orderEmbOfFin_zero hm_card (Nat.succ_pos m)]
    refine le_antisymm (Finset.min'_le vals 0 h0_mem) (Finset.le_min' vals _ _ fun r hr ↦ ?_)
    rcases Finset.mem_union.mp hr with hr_img | hr0
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hr_img; exact hψ_nn x
    · rw [Finset.mem_singleton.mp hr0]
  set idx : X → Fin (m + 1) := fun x ↦ (vals.orderIsoOfFin hm_card).symm
    ⟨ψ x, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))⟩
  have hv_idx : ∀ x : X, v (idx x) = ψ x := fun x ↦ by
    rw [← Finset.coe_orderIsoOfFin_apply vals hm_card (idx x)]; simp [idx]
  set U : Fin m → Set X := fun i ↦ {x : X | v i.castSucc < ψ x}
  have hU_mass : ∀ i : Fin m, ctSetMass π (U i) ≤ 1 / 2 := fun i ↦ by
    have hv_nn : 0 ≤ v i.castSucc := hv0 ▸ hv_mono.monotone (Fin.zero_le _)
    have hsub : U i ⊆ {x : X | 0 < ψ x} := fun x hx ↦ lt_of_le_of_lt hv_nn hx
    refine (ctSetMass_mono hπ_nn hsub).trans ?_
    rw [ctSetMass_def]
    exact (Finset.sum_congr rfl fun x _ ↦ by by_cases hx : 0 < ψ x <;> simp [hx]).trans_le
      hψ_supp
  have hstep_le :
      ∑ i : Fin m, (v i.succ - v i.castSucc) * (ctBottleneckRatio P π * ctSetMass π (U i)) ≤
        ∑ i : Fin m, (v i.succ - v i.castSucc) * ctEdgeFlow P π (U i) (U i)ᶜ :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (ctBottleneckRatio_mul_le_ctEdgeFlow hπ_nn hP_nn (hU_mass i))
      (sub_nonneg.mpr (hv_mono.monotone (Fin.castSucc_le_succ i)))
  have hlhs :
      ∑ i : Fin m, (v i.succ - v i.castSucc) * (ctBottleneckRatio P π * ctSetMass π (U i)) =
        ctBottleneckRatio P π * (∑ x : X, π x * ψ x) := by
    have hrew : ∀ i : Fin m,
        (v i.succ - v i.castSucc) * (ctBottleneckRatio P π * ctSetMass π (U i)) =
          ctBottleneckRatio P π * ∑ x : X, π x *
            (if v i.castSucc < v (idx x) then v i.succ - v i.castSucc else 0) := fun i ↦ by
      rw [ctSetMass_def, ← mul_assoc, mul_comm (v i.succ - v i.castSucc), mul_assoc,
        Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hx_iff : x ∈ U i ↔ v i.castSucc < v (idx x) := by simp [U, hv_idx]
      by_cases hx : x ∈ U i <;> simp [hx, hx_iff.mp, hx_iff.not.mp, mul_comm]
    simp_rw [hrew, ← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.mul_sum, fin_telescope_lt_real v hv_mono (idx x), hv_idx, hv0, sub_zero]
  have hrhs :
      ∑ i : Fin m, (v i.succ - v i.castSucc) * ctEdgeFlow P π (U i) (U i)ᶜ =
        ∑ x : X, ∑ y : X, if x < y then (ψ x - ψ y) * (π x * P x y) else 0 := by
    have hterm : ∀ i : Fin m, (v i.succ - v i.castSucc) * ctEdgeFlow P π (U i) (U i)ᶜ =
        ∑ x : X, ∑ y : X, if x < y then (π x * P x y) *
          (if v i.castSucc < v (idx x) ∧ ¬ v i.castSucc < v (idx y) then
            v i.succ - v i.castSucc else 0) else 0 := fun i ↦ by
      rw [ctEdgeFlow_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hx_iff : x ∈ U i ↔ v i.castSucc < v (idx x) := by simp [U, hv_idx]
      have hy_iff : y ∈ U i ↔ v i.castSucc < v (idx y) := by simp [U, hv_idx]
      by_cases hxy : x < y
      · have hne : x ≠ y := hxy.ne
        by_cases hx : x ∈ U i <;> by_cases hy : y ∈ U i <;>
          simp [hxy, hne, hx, hy, hx_iff.mp, hx_iff.not.mp, hy_iff.mp, hy_iff.not.mp, mul_comm]
      · have hnot_in : ¬ (x ∈ U i ∧ y ∈ (U i)ᶜ ∧ x ≠ y) := fun ⟨hx, hy, _⟩ ↦
          hy (lt_of_lt_of_le hx (hψ_mono (not_lt.mp hxy)))
        rw [ite_eq_right hnot_in, mul_zero, ite_eq_right hxy]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hxy : x < y
    · simp only [hxy, ↓reduceIte, ← Finset.mul_sum]
      have hyx_idx : idx y ≤ idx x := by
        rw [← hv_mono.le_iff_le, hv_idx, hv_idx]; exact hψ_mono hxy.le
      rw [fin_telescope_diff_real v hv_mono (idx y) (idx x) hyx_idx, hv_idx, hv_idx]; ring
    · simp [hxy]
  exact (hlhs.symm.trans_le hstep_le).trans_eq hrhs

/-- **Proposition (`prop:generalized cheeger`, `spectral_gap_in_V0_vs_classical_chain.tex:80-97`)**:
generalized Cheeger inequality $\Phi^2 \le 2\Lambda\lambda$ for a continuous-time Markov generator
$P[x \to y]$ reversible with respect to a probability distribution $\pi$ on a finite state space
$X$ admitting a cut of stationary mass in $(0, 1/2]$, where $\Lambda \ge \max_x \sum_{y \ne x}
P[x \to y]$. -/
theorem prop_generalized_cheeger {X : Type*} [Fintype X] [DecidableEq X]
    {P : X → X → ℝ} {π : X → ℝ} {Λ : ℝ}
    (hP_nn : ∀ x y : X, x ≠ y → 0 ≤ P x y)
    (hπ_nn : ∀ x : X, 0 ≤ π x) (hπ_sum : ∑ x : X, π x = 1)
    (hrev : ∀ x y : X, x ≠ y → π x * P x y = π y * P y x)
    (hne : {A : Set X | 0 < ctSetMass π A ∧ ctSetMass π A ≤ 1 / 2}.Nonempty)
    (hΛ : ∀ x : X, (∑ y ∈ Finset.univ.erase x, P x y) ≤ Λ) :
    ctBottleneckRatio P π ^ 2 ≤ 2 * Λ * ctSpectralGap P π := by
  classical
  have hX_ne : Nonempty X := by
    obtain ⟨A₀, hA₀_pos, _⟩ := hne
    by_contra hnot
    rw [not_nonempty_iff] at hnot
    simp [ctSetMass_def] at hA₀_pos
  have hΛ_nn : 0 ≤ Λ := by
    obtain ⟨x₀⟩ := hX_ne
    exact (Finset.sum_nonneg fun y hy ↦ hP_nn x₀ y (Finset.ne_of_mem_erase hy).symm).trans (hΛ x₀)
  rcases eq_or_lt_of_le hΛ_nn with rfl | hΛ_pos
  · have hP0 : ∀ x y : X, x ≠ y → P x y = 0 := fun x y hxy ↦ by
      have hsum : (∑ z ∈ Finset.univ.erase x, P x z) = 0 := le_antisymm (hΛ x)
        (Finset.sum_nonneg fun z hz ↦ hP_nn x z (Finset.ne_of_mem_erase hz).symm)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun z hz ↦
        hP_nn x z (Finset.ne_of_mem_erase hz).symm).mp hsum y (Finset.mem_erase.mpr ⟨hxy.symm,
          Finset.mem_univ y⟩)
    obtain ⟨A, -, hEq⟩ := exists_mem_ctConductanceRatio_eq_ctBottleneckRatio P π hne
    have hQ0 : ctEdgeFlow P π A Aᶜ = 0 := by
      rw [ctEdgeFlow_def]
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      split_ifs with h
      · simp [hP0 x y h.2.2]
      · rfl
    have hΦ0 : ctBottleneckRatio P π = 0 := by
      rw [← hEq, ctConductanceRatio_def, hQ0, zero_div]
    simp [hΦ0]
  · let : MeasurableSpace X := ⊤
    have : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
    set q : X → X → ℝ := fun x y ↦
      if y = x then 1 - (∑ z ∈ Finset.univ.erase x, P x z) / Λ else P x y / Λ
    have hq_nn : ∀ x y : X, 0 ≤ q x y := fun x y ↦ by
      by_cases hyx : y = x
      · simp only [q, ite_eq_left hyx, sub_nonneg, div_le_one hΛ_pos]; exact hΛ x
      · simp only [q, ite_eq_right hyx]; exact div_nonneg (hP_nn x y (Ne.symm hyx)) hΛ_pos.le
    have hq_sum : ∀ x : X, ∑ y : X, q x y = 1 := fun x ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
      have hdiag : q x x = 1 - (∑ z ∈ Finset.univ.erase x, P x z) / Λ := ite_eq_left rfl
      have hoff : ∑ y ∈ Finset.univ.erase x, q x y =
          (∑ y ∈ Finset.univ.erase x, P x y) / Λ := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun y hy ↦ by
          dsimp only [q]; rw [ite_eq_right (Finset.ne_of_mem_erase hy)]
      rw [hdiag, hoff]; ring
    set p_pmf : X → PMF X := fun x ↦ PMF.ofFintype (fun y ↦ ENNReal.ofReal (q x y)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ hq_nn x y), hq_sum x, ENNReal.ofReal_one])
    set π_pmf : PMF X := PMF.ofFintype (fun x ↦ ENNReal.ofReal (π x)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hπ_nn x), hπ_sum, ENNReal.ofReal_one])
    set κ : Kernel X X := Kernel.ofPMF p_pmf
    set π_meas : Measure X := π_pmf.toMeasure
    have : IsProbabilityMeasure π_meas := ⟨by
      rw [PMF.toMeasure_apply π_pmf MeasurableSet.univ, tsum_fintype]
      simp only [Set.indicator_univ, π_pmf, PMF.ofFintype_apply]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hπ_nn x), hπ_sum, ENNReal.ofReal_one]⟩
    have hπ_real_singleton : ∀ x : X, π_meas.real {x} = π x := fun x ↦ by
      rw [Measure.real_def, PMF.toMeasure_apply π_pmf (measurableSet_singleton x),
        tsum_fintype, Finset.sum_eq_single x (fun y _ hy ↦ by simp [hy]) (by simp)]
      simp [π_pmf, hπ_nn x]
    have hκ_real_singleton : ∀ x y : X, (κ x).real {y} = q x y := fun x y ↦ by
      rw [Measure.real_def, Kernel.ofPMF_apply_singleton, PMF.ofFintype_apply,
        ENNReal.toReal_ofReal (hq_nn x y)]
    have hκ_rev : κ.IsReversible π_meas := by
      rw [Kernel.isReversible_ofPMF_toMeasure_iff]
      intro x y
      simp only [π_pmf, p_pmf, PMF.ofFintype_apply]
      rw [← ENNReal.ofReal_mul (hπ_nn x), ← ENNReal.ofReal_mul (hπ_nn y)]
      by_cases hxy : x = y
      · subst hxy; rfl
      · dsimp only [q]
        rw [ite_eq_right (Ne.symm hxy), ite_eq_right hxy, ← mul_div_assoc, ← mul_div_assoc,
          hrev x y hxy]
    have hmass_eq : ∀ A : Set X, π_meas.real A = ctSetMass π A := fun A ↦ by
      rw [← Set.coe_toFinset A, ← MeasureTheory.sum_measureReal_singleton, ctSetMass_def]
      simp_rw [hπ_real_singleton]
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl
    have hflow_eq : ∀ A : Set X, κ.edgeFlow π_meas A Aᶜ = Λ⁻¹ * ctEdgeFlow P π A Aᶜ := fun A ↦ by
      rw [Kernel.edgeFlow_def, ctEdgeFlow_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
      · simp [hx, hy]
      · have hyx : y ≠ x := fun h ↦ hy (h ▸ hx)
        simp only [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_compl hy),
          hπ_real_singleton x, hκ_real_singleton x y]
        rw [ite_eq_left (⟨hx, Set.mem_compl hy, hyx.symm⟩ : x ∈ A ∧ y ∈ Aᶜ ∧ x ≠ y)]
        dsimp only [q]; rw [ite_eq_right hyx, div_eq_inv_mul]; ring
      · simp [hx]
      · simp [hx]
    have hne_meas : {A : Set X | 0 < π_meas.real A ∧ π_meas.real A ≤ 1 / 2}.Nonempty := by
      simpa only [hmass_eq] using hne
    have hbot_le : Λ⁻¹ * ctBottleneckRatio P π ≤ κ.bottleneckRatio π_meas := by
      have hcond : ∀ A : Set X, κ.conductanceRatio π_meas A = Λ⁻¹ * ctConductanceRatio P π A :=
        fun A ↦ by
          rw [Kernel.conductanceRatio_def, ctConductanceRatio_def, hflow_eq A, hmass_eq A]; ring
      obtain ⟨A, hA, hEq⟩ := Kernel.exists_mem_conductanceRatio_eq_bottleneckRatio κ π_meas hne_meas
      have hA' : 0 < ctSetMass π A ∧ ctSetMass π A ≤ 1 / 2 := by simpa only [← hmass_eq] using hA
      have hmul := mul_le_mul_of_nonneg_left
        (ctBottleneckRatio_le_ctConductanceRatio P π hA'.1 hA'.2) (inv_pos.mpr hΛ_pos).le
      rwa [← hcond A, hEq] at hmul
    have hdir_eq : ∀ f : X → ℝ, κ.dirichletEnergy π_meas f = Λ⁻¹ * ctDirichlet P π f := fun f ↦ by
      rw [hκ_rev.invariant.dirichletEnergy_eq_half_sum_sq_sub, ctDirichlet_def,
        mul_left_comm Λ⁻¹ (1 / 2 : ℝ)]
      congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hxy : x = y
      · subst hxy; simp
      · rw [ite_eq_left hxy, hπ_real_singleton x, hκ_real_singleton x y]
        dsimp only [q]; rw [ite_eq_right (Ne.symm hxy), div_eq_inv_mul]; ring
    have hvar_eq : ∀ f : X → ℝ, Kernel.stationaryVar π_meas f = ctVar π f := fun f ↦ by
      rw [Kernel.stationaryVar_eq_sub_sq_mean, Kernel.stationaryInner_self_eq_sum_sq,
        Kernel.stationaryMean_def, ctVar_def]
      simp_rw [hπ_real_singleton]
    have hex_meas : ∃ f : X → ℝ, 0 < Kernel.stationaryVar π_meas f :=
      (Kernel.exists_stationaryVar_pos_iff_nonempty_cut π_meas).mpr hne_meas
    have hex_ct : ∃ f : X → ℝ, 0 < ctVar π f := by simpa only [hvar_eq] using hex_meas
    have hgap_le : κ.spectralGap π_meas ≤ Λ⁻¹ * ctSpectralGap P π := by
      have hbdd_meas : BddBelow ((fun f : X → ℝ ↦
          κ.dirichletEnergy π_meas f / Kernel.stationaryVar π_meas f) ''
            {f : X → ℝ | 0 < Kernel.stationaryVar π_meas f}) :=
        ⟨0, by
          rintro _ ⟨f, hf, rfl⟩
          exact div_nonneg (hκ_rev.invariant.dirichletEnergy_nonneg f) hf.le⟩
      rw [Kernel.spectralGap_def κ π_meas, ite_eq_left hex_meas, ctSpectralGap_def,
        ite_eq_left hex_ct, ← mul_le_mul_iff_right₀ hΛ_pos, ← mul_assoc,
        mul_inv_cancel₀ hΛ_pos.ne', one_mul]
      refine le_csInf (Set.Nonempty.image _ hex_ct) ?_
      rintro _ ⟨f, hf, rfl⟩
      have hle : sInf ((fun f : X → ℝ ↦
          κ.dirichletEnergy π_meas f / Kernel.stationaryVar π_meas f) ''
            {f : X → ℝ | 0 < Kernel.stationaryVar π_meas f}) ≤
          κ.dirichletEnergy π_meas f / Kernel.stationaryVar π_meas f :=
        csInf_le hbdd_meas ⟨f, by change 0 < Kernel.stationaryVar π_meas f; rwa [hvar_eq], rfl⟩
      have hmul := mul_le_mul_of_nonneg_left hle hΛ_pos.le
      rwa [hdir_eq f, hvar_eq f, ← mul_div_assoc, ← mul_assoc, mul_inv_cancel₀ hΛ_pos.ne',
        one_mul] at hmul
    have hΦ_nn : 0 ≤ ctBottleneckRatio P π := by
      obtain ⟨A, hA, hEq⟩ := exists_mem_ctConductanceRatio_eq_ctBottleneckRatio P π hne
      rw [← hEq, ctConductanceRatio_def]
      exact div_nonneg (ctEdgeFlow_nonneg hπ_nn hP_nn A Aᶜ) hA.1.le
    have hsq : (Λ⁻¹ * ctBottleneckRatio P π) ^ 2 ≤ κ.bottleneckRatio π_meas ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (inv_pos.mpr hΛ_pos).le hΦ_nn) hbot_le 2
    have hhalf : (Λ⁻¹ * ctBottleneckRatio P π) ^ 2 / 2 ≤ Λ⁻¹ * ctSpectralGap P π :=
      (div_le_div_of_nonneg_right hsq (by norm_num)).trans
        (hκ_rev.half_sq_bottleneckRatio_le_spectralGap.trans hgap_le)
    have hmul := mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ 2 * Λ ^ 2)
    rwa [show 2 * Λ ^ 2 * ((Λ⁻¹ * ctBottleneckRatio P π) ^ 2 / 2) = ctBottleneckRatio P π ^ 2 by
        field_simp [hΛ_pos.ne'],
      show 2 * Λ ^ 2 * (Λ⁻¹ * ctSpectralGap P π) = 2 * Λ * ctSpectralGap P π by
        field_simp [hΛ_pos.ne']] at hmul

end GeneralizedCheeger

section CheegerProjectionWitness

open scoped Matrix.Norms.L2Operator in
private lemma unitary_conj_diag_re_le_l2_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (B : Matrix ι ι ℂ) (i : ι) :
    (((U : Matrix ι ι ℂ)ᴴ * B * (U : Matrix ι ι ℂ)) i i).re ≤ ‖B‖ := by
  have hUhU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp U.2
  have hU_sq : ‖(U : Matrix ι ι ℂ)‖ * ‖(U : Matrix ι ι ℂ)‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hUhU]; exact Matrix.l2_opNorm_one_le
  have hU_le : ‖(U : Matrix ι ι ℂ)‖ ≤ 1 := by
    by_contra hlt; push Not at hlt; nlinarith
  have hUh_le : ‖(U : Matrix ι ι ℂ)ᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  calc (((U : Matrix ι ι ℂ)ᴴ * B * (U : Matrix ι ι ℂ)) i i).re
      ≤ ‖((U : Matrix ι ι ℂ)ᴴ * B * (U : Matrix ι ι ℂ)) i i‖ := Complex.re_le_norm _
    _ ≤ ‖(U : Matrix ι ι ℂ)ᴴ * B * (U : Matrix ι ι ℂ)‖ :=
        Matrix.norm_apply_le_l2_opNorm ((U : Matrix ι ι ℂ)ᴴ * B * (U : Matrix ι ι ℂ)) i i
    _ ≤ ‖(U : Matrix ι ι ℂ)ᴴ * B‖ * ‖(U : Matrix ι ι ℂ)‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖(U : Matrix ι ι ℂ)ᴴ‖ * ‖B‖) * ‖(U : Matrix ι ι ℂ)‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * ‖B‖) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hUh_le (norm_nonneg _)) hU_le
          (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))
    _ = ‖B‖ := by ring

private lemma one_le_of_not_hasProperAP_succ {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {D : ℕ}
    (hAP : ¬ HasProperAP (specFinset H : Set ℝ) (D + 1)) : 1 ≤ D := by
  by_contra hD0
  have hD_eq : D = 0 := by omega
  subst hD_eq; apply hAP; rw [hasProperAP_iff]
  refine ⟨hH.eigenvalues (Classical.arbitrary ι), 1, one_ne_zero, fun k ↦ ?_⟩
  simpa [Fin.eq_zero k] using (mem_specFinset_iff hH _).mpr ⟨_, rfl⟩

open scoped Matrix.Norms.L2Operator in
/-- Real-valued commuting projection witness for `cor:cheeger` on spaces of dimension `≥ 2`,
additionally guaranteeing `0 < qVar H β P` and `spectralGap H β G S_set ≠ ⊤`. -/
theorem cor_cheeger_real {ι : Type*} [Fintype ι] [DecidableEq ι] (hcard : 2 ≤ Fintype.card ι)
    {H : Matrix ι ι ℂ} {β : ℝ} {G : ℝ → ℝ} {S_set : Finset (Matrix ι ι ℂ)}
    (hSetup : IsDaviesSetup H β G S_set) {D : ℕ}
    (hAP : ¬ HasProperAP (specFinset H : Set ℝ) (D + 1))
    (hG_bdd : BddAbove (Set.range fun ω ↦ |G ω|)) :
    let M : ℝ := sSup (Set.range fun ω ↦ |G ω|) * ‖∑ S ∈ S_set, S * Sᴴ‖
    ∃ P : Matrix ι ι ℂ,
      P * P = P ∧ P.IsHermitian ∧ Commute P H ∧ 0 < qVar H β P ∧
        spectralGap H β G S_set ≠ ⊤ ∧
        dirichletForm H β G S_set P ≤
          4 * Real.sqrt ((D : ℝ) * M * (spectralGap H β G S_set).toReal) * qVar H β P := by
  classical
  intro M
  have hH := hSetup.isHermitian
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hD_pos : (0 : ℝ) < (D : ℝ) :=
    Nat.cast_pos.mpr (one_le_of_not_hasProperAP_succ hH hAP)
  obtain ⟨U_hat, E_hat, hU_hat, hV0_herm, hHerm_cl, -⟩ := prop_classical_chain_V0 hSetup
  obtain ⟨hlo, -⟩ := thm_general_comparison_theorem hSetup hAP
  rw [hV0_herm, hHerm_cl] at hlo
  let P_cl : ι → ι → ℝ := classicalRate G S_set U_hat E_hat
  let π_cl : ι → ℝ := classicalPi H β U_hat
  have hP_nn : ∀ i j : ι, i ≠ j → 0 ≤ P_cl i j := fun i j _ ↦
    classicalRate_nonneg hSetup.nonnegRates S_set U_hat E_hat i j
  have hπ_nn : ∀ i : ι, 0 ≤ π_cl i := fun i ↦ classicalPi_nonneg hH β U_hat i
  have hπ_sum : ∑ i : ι, π_cl i = 1 := sum_classicalPi_eq_one hH β U_hat
  have hrev : ∀ i j : ι, i ≠ j → π_cl i * P_cl i j = π_cl j * P_cl j i := fun i j _ ↦
    classicalPi_mul_classicalRate_symm hSetup hU_hat i j
  have hne : {A : Set ι | 0 < ctSetMass π_cl A ∧ ctSetMass π_cl A ≤ 1 / 2}.Nonempty := by
    obtain ⟨i₀, j₀, hij₀⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
    have hmass_singleton : ∀ k : ι, ctSetMass π_cl {k} = π_cl k := fun k ↦ by
      rw [ctSetMass_def, Finset.sum_eq_single k (fun l _ hl ↦ by simp [hl]) (by simp)]; simp
    by_cases hi₀ : π_cl i₀ ≤ 1 / 2
    · exact ⟨{i₀}, by rw [hmass_singleton]; exact classicalPi_pos hH β U_hat i₀,
        by rw [hmass_singleton]; exact hi₀⟩
    · have hle_pair : π_cl i₀ + π_cl j₀ ≤ ∑ k : ι, π_cl k := by
        rw [← Finset.sum_pair hij₀]
        exact Finset.sum_le_univ_sum_of_nonneg hπ_nn
      rw [hπ_sum] at hle_pair
      exact ⟨{j₀}, by rw [hmass_singleton]; exact classicalPi_pos hH β U_hat j₀,
        by rw [hmass_singleton]; linarith⟩
  set Λ : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun i : ι ↦ ∑ j ∈ Finset.univ.erase i, P_cl i j)
  have hΛ_bound : ∀ i : ι, ∑ j ∈ Finset.univ.erase i, P_cl i j ≤ Λ := fun i ↦
    Finset.le_sup' (fun i : ι ↦ ∑ j ∈ Finset.univ.erase i, P_cl i j) (Finset.mem_univ i)
  have hG_sup_nn : 0 ≤ sSup (Set.range fun ω ↦ |G ω|) :=
    (abs_nonneg (G 0)).trans (le_csSup hG_bdd ⟨0, rfl⟩)
  have hΛ_le_M : Λ ≤ M := by
    rw [Finset.sup'_le_iff]
    intro i _
    have hU1 : (U_hat : Matrix ι ι ℂ) * (U_hat : Matrix ι ι ℂ)ᴴ = 1 :=
      (Matrix.mem_unitaryGroup_iff).mp U_hat.2
    have hstep1 : ∑ j ∈ Finset.univ.erase i, P_cl i j ≤
        ∑ j ∈ Finset.univ.erase i, sSup (Set.range fun ω ↦ |G ω|) *
          ∑ S ∈ S_set, ‖((U_hat : Matrix ι ι ℂ)ᴴ * S * (U_hat : Matrix ι ι ℂ)) i j‖ ^ 2 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      dsimp only [P_cl]; rw [classicalRate_def]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      exact (le_abs_self _).trans (le_csSup hG_bdd ⟨E_hat j - E_hat i, rfl⟩)
    have hstep2 : (∑ j ∈ Finset.univ.erase i, sSup (Set.range fun ω ↦ |G ω|) *
        ∑ S ∈ S_set, ‖((U_hat : Matrix ι ι ℂ)ᴴ * S * (U_hat : Matrix ι ι ℂ)) i j‖ ^ 2) ≤
        sSup (Set.range fun ω ↦ |G ω|) * ∑ j : ι, ∑ S ∈ S_set,
          ‖((U_hat : Matrix ι ι ℂ)ᴴ * S * (U_hat : Matrix ι ι ℂ)) i j‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ ↦
        mul_nonneg hG_sup_nn (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsum_eq : ∑ j : ι, ∑ S ∈ S_set,
        ‖((U_hat : Matrix ι ι ℂ)ᴴ * S * (U_hat : Matrix ι ι ℂ)) i j‖ ^ 2 =
        (((U_hat : Matrix ι ι ℂ)ᴴ * (∑ S ∈ S_set, S * Sᴴ) *
          (U_hat : Matrix ι ι ℂ)) i i).re := by
      rw [Finset.sum_comm, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      set A := (U_hat : Matrix ι ι ℂ)ᴴ * S * (U_hat : Matrix ι ι ℂ)
      have hAA : A * Aᴴ = (U_hat : Matrix ι ι ℂ)ᴴ * (S * Sᴴ) * (U_hat : Matrix ι ι ℂ) := by
        calc A * Aᴴ
            = (U_hat : Matrix ι ι ℂ)ᴴ * S * ((U_hat : Matrix ι ι ℂ) *
                (U_hat : Matrix ι ι ℂ)ᴴ) * Sᴴ * (U_hat : Matrix ι ι ℂ) := by
              simp only [A, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                Matrix.mul_assoc]
          _ = (U_hat : Matrix ι ι ℂ)ᴴ * (S * Sᴴ) * (U_hat : Matrix ι ι ℂ) := by
              rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [← hAA, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hnorm_le := unitary_conj_diag_re_le_l2_opNorm U_hat (∑ S ∈ S_set, S * Sᴴ) i
    exact hstep1.trans (hstep2.trans (by
      rw [hsum_eq]; exact mul_le_mul_of_nonneg_left hnorm_le hG_sup_nn))
  have hcheeg := prop_generalized_cheeger hP_nn hπ_nn hπ_sum hrev hne hΛ_bound
  obtain ⟨A, ⟨hA₀, hA₁⟩, hA_eq⟩ := exists_mem_ctConductanceRatio_eq_ctBottleneckRatio P_cl π_cl hne
  let F : ι → ℝ := fun k ↦ if k ∈ A then 1 else 0
  let P : Matrix ι ι ℂ := diagInBasis U_hat F
  have hP_proj : P * P = P := by
    have hUhU : (U_hat : Matrix ι ι ℂ)ᴴ * (U_hat : Matrix ι ι ℂ) = 1 :=
      (Matrix.mem_unitaryGroup_iff').mp U_hat.2
    rw [show P = diagInBasis U_hat F from rfl, diagInBasis_def]
    have hmul : ((U_hat : Matrix ι ι ℂ) * Matrix.diagonal (fun k ↦ (F k : ℂ)) *
        (U_hat : Matrix ι ι ℂ)ᴴ) *
        ((U_hat : Matrix ι ι ℂ) * Matrix.diagonal (fun k ↦ (F k : ℂ)) *
          (U_hat : Matrix ι ι ℂ)ᴴ) =
        (U_hat : Matrix ι ι ℂ) * (Matrix.diagonal (fun k ↦ (F k : ℂ)) *
          Matrix.diagonal (fun k ↦ (F k : ℂ))) * (U_hat : Matrix ι ι ℂ)ᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (U_hat : Matrix ι ι ℂ)ᴴ (U_hat : Matrix ι ι ℂ), hUhU, Matrix.one_mul]
    rw [hmul, Matrix.diagonal_mul_diagonal]
    congr 2; ext k j
    by_cases hkj : k = j
    · subst hkj; by_cases hk : k ∈ A <;> simp [F, hk]
    · simp [hkj]
  have hP_herm : P.IsHermitian := diagInBasis_isHermitian U_hat F
  have hP_comm : Commute P H :=
    (mem_subspaceV_zero_iff_commute hH P).mp (diagInBasis_mem_subspaceV_zero hU_hat F)
  have hqVar_P : qVar H β P = ctSetMass π_cl A * (1 - ctSetMass π_cl A) := by
    rw [show P = diagInBasis U_hat F from rfl, qVar_diagInBasis_eq_classicalVar hU_hat β F,
      ← ctVar_classicalPi_eq]
    simpa [F] using ctVar_indicator (π := π_cl) A
  have hqVar_pos : 0 < qVar H β P := by rw [hqVar_P]; exact mul_pos hA₀ (by linarith)
  have hmass_le_var : ctSetMass π_cl A ≤ 2 * qVar H β P := by
    rw [hqVar_P]; nlinarith [hA₀, hA₁]
  have hE_P : dirichletForm H β G S_set P = ctEdgeFlow P_cl π_cl A Aᶜ := by
    rw [show P = diagInBasis U_hat F from rfl,
      dirichletForm_diagInBasis_eq_classicalDirichlet hSetup hU_hat F,
      ← ctDirichlet_classicalRate_eq]
    simpa [F] using ctDirichlet_indicator hrev A
  have hgap_ne_top : spectralGap H β G S_set ≠ ⊤ := by
    have hlt : rayleighQuotient H β G S_set P < ⊤ := by
      rw [rayleighQuotient_def, ite_eq_left hqVar_pos]; exact ENNReal.ofReal_lt_top
    rw [spectralGap_def]; exact ne_top_of_le_ne_top hlt.ne (iInf_le _ P)
  have hex_cl : ∃ F' : ι → ℝ, 0 < classicalVar H β U_hat F' :=
    ⟨F, by rwa [← qVar_diagInBasis_eq_classicalVar hU_hat β F]⟩
  have hcl_eq : ENNReal.ofReal (ctSpectralGap P_cl π_cl) =
      classicalSpectralGap H β G S_set U_hat E_hat :=
    ENNReal_ofReal_ctSpectralGap_classical hSetup U_hat E_hat hex_cl
  have hct_le : ctSpectralGap P_cl π_cl ≤ 2 * (D : ℝ) * (spectralGap H β G S_set).toReal := by
    rw [← hcl_eq, ← ENNReal.ofReal_toReal hgap_ne_top,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * (D : ℝ))⁻¹),
      ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hlo
    have hmul := mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ 2 * (D : ℝ))
    rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul
  have hΦ_nn : 0 ≤ ctBottleneckRatio P_cl π_cl := by
    rw [← hA_eq, ctConductanceRatio_def]
    exact div_nonneg (ctEdgeFlow_nonneg hπ_nn hP_nn A Aᶜ) hA₀.le
  have hΦ_sq : ctBottleneckRatio P_cl π_cl ^ 2 ≤
      4 * ((D : ℝ) * M * (spectralGap H β G S_set).toReal) := by
    have h1 : 2 * Λ * ctSpectralGap P_cl π_cl ≤ 2 * M * ctSpectralGap P_cl π_cl :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛ_le_M (by norm_num))
        (ctSpectralGap_nonneg hπ_nn hP_nn)
    have hM_nn : 0 ≤ M := mul_nonneg hG_sup_nn (norm_nonneg _)
    have h2 : 2 * M * ctSpectralGap P_cl π_cl ≤
        2 * M * (2 * (D : ℝ) * (spectralGap H β G S_set).toReal) :=
      mul_le_mul_of_nonneg_left hct_le (by positivity)
    linarith
  have hΦ_le : ctBottleneckRatio P_cl π_cl ≤
      2 * Real.sqrt ((D : ℝ) * M * (spectralGap H β G S_set).toReal) := by
    have hsqrt := Real.sqrt_le_sqrt hΦ_sq
    rw [Real.sqrt_sq hΦ_nn,
      show (4 : ℝ) * ((D : ℝ) * M * (spectralGap H β G S_set).toReal) =
        2 ^ 2 * ((D : ℝ) * M * (spectralGap H β G S_set).toReal) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)] at hsqrt
    exact hsqrt
  have hE_final : dirichletForm H β G S_set P ≤
      4 * Real.sqrt ((D : ℝ) * M * (spectralGap H β G S_set).toReal) * qVar H β P := by
    have hflow : ctEdgeFlow P_cl π_cl A Aᶜ = ctBottleneckRatio P_cl π_cl * ctSetMass π_cl A := by
      rw [← hA_eq, ctConductanceRatio_def, div_mul_cancel₀ _ hA₀.ne']
    rw [hE_P, hflow]
    calc ctBottleneckRatio P_cl π_cl * ctSetMass π_cl A
        ≤ (2 * Real.sqrt ((D : ℝ) * M * (spectralGap H β G S_set).toReal)) *
            (2 * qVar H β P) := mul_le_mul hΦ_le hmass_le_var hA₀.le (by positivity)
      _ = 4 * Real.sqrt ((D : ℝ) * M * (spectralGap H β G S_set).toReal) * qVar H β P := by ring
  exact ⟨P, hP_proj, hP_herm, hP_comm, hqVar_pos, hgap_ne_top, hE_final⟩

open scoped Matrix.Norms.L2Operator in
/-- **Corollary (`cor:cheeger`, `intro.tex:222-227`,
`spectral_gap_in_V0_vs_classical_chain.tex:98-130`)**:
for any Davies generator $\mathcal{L}$ on $H$ with no proper $(D+1)$-AP in $\mathrm{spec}(H)$
and bounded transition-rate function $G$, there exists a commuting Hermitian projection $P$
($P^2 = P$, $[P, H] = 0$), with strictly positive variance $\mathrm{Var}_\rho(P) > 0$ whenever
$\dim \mathcal{H} \ge 2$, satisfying $\mathcal{E}_{\mathcal{L}}(P) \le
4\sqrt{DM\lambda_{\mathcal{L}}}\,\mathrm{Var}_\rho(P)$, where
$M = \|G\|_\infty \cdot \|\sum_{S \in \mathcal{S}} S S^\dag\|$. -/
theorem cor_cheeger {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} {β : ℝ} {G : ℝ → ℝ} {S_set : Finset (Matrix ι ι ℂ)}
    (hSetup : IsDaviesSetup H β G S_set) {D : ℕ}
    (hAP : ¬ HasProperAP (specFinset H : Set ℝ) (D + 1))
    (hG_bdd : BddAbove (Set.range fun ω ↦ |G ω|)) :
    let M : ℝ := sSup (Set.range fun ω ↦ |G ω|) * ‖∑ S ∈ S_set, S * Sᴴ‖
    ∃ P : Matrix ι ι ℂ, P * P = P ∧ P.IsHermitian ∧ Commute P H ∧
      (2 ≤ Fintype.card ι → 0 < qVar H β P) ∧
      ENNReal.ofReal (dirichletForm H β G S_set P) ≤
        ENNReal.ofReal (4 * Real.sqrt ((D : ℝ) * M)) *
          (spectralGap H β G S_set) ^ (1 / 2 : ℝ) * ENNReal.ofReal (qVar H β P) := by
  classical
  intro M
  by_cases hcard : 2 ≤ Fintype.card ι
  · obtain ⟨P, hP_proj, hP_herm, hP_comm, hqVar_pos, hgap_ne_top, hE_le⟩ :=
      cor_cheeger_real hcard hSetup hAP hG_bdd
    have hM_nn : 0 ≤ M := mul_nonneg ((abs_nonneg (G 0)).trans (le_csSup hG_bdd ⟨0, rfl⟩))
      (norm_nonneg _)
    have hsplit : 4 * Real.sqrt ((D : ℝ) * M * (spectralGap H β G S_set).toReal) * qVar H β P =
        (4 * Real.sqrt ((D : ℝ) * M)) * Real.sqrt ((spectralGap H β G S_set).toReal) *
          qVar H β P := by
      rw [Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg D) hM_nn)]; ring
    have hsqrt_gap : ENNReal.ofReal (Real.sqrt ((spectralGap H β G S_set).toReal)) =
        (spectralGap H β G S_set) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow,
        ← @ENNReal.ofReal_rpow_of_nonneg ((spectralGap H β G S_set).toReal) (1 / 2)
          ENNReal.toReal_nonneg (by norm_num),
        ENNReal.ofReal_toReal hgap_ne_top]
    have hrhs_eq : ENNReal.ofReal (4 * Real.sqrt ((D : ℝ) * M) *
        Real.sqrt ((spectralGap H β G S_set).toReal) * qVar H β P) =
        ENNReal.ofReal (4 * Real.sqrt ((D : ℝ) * M)) *
          (spectralGap H β G S_set) ^ (1 / 2 : ℝ) * ENNReal.ofReal (qVar H β P) := by
      rw [ENNReal.ofReal_mul (mul_nonneg (by positivity) (Real.sqrt_nonneg _)),
        ENNReal.ofReal_mul (by positivity), hsqrt_gap]
    refine ⟨P, hP_proj, hP_herm, hP_comm, fun _ ↦ hqVar_pos, ?_⟩
    rw [hsplit] at hE_le
    exact (ENNReal.ofReal_le_ofReal hE_le).trans_eq hrhs_eq
  · have hE0 : dirichletForm H β G S_set 0 = 0 := by
      simp [dirichletForm_def, dirichletFormC_def, kmsInner_def]
    refine ⟨0, Matrix.zero_mul 0, Matrix.isHermitian_zero, Commute.zero_left H,
      fun h ↦ absurd h hcard, by simp [hE0, qVar_def, kmsInner_def]⟩

end CheegerProjectionWitness

section OneDimOrbitAndSimpleBohr

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Basis expansion of any matrix in `{ketBra U i j}` (`|u_i⟩⟨u_j|`). -/
lemma matrix_eq_sum_ketBra (U : Matrix.unitaryGroup ι ℂ) (f : Matrix ι ι ℂ) :
    f = ∑ i : ι, ∑ j : ι,
      (((U : Matrix ι ι ℂ)ᴴ * f * (U : Matrix ι ι ℂ)) i j) • ketBra U i j := by
  let M : Matrix ι ι ℂ := (U : Matrix ι ι ℂ)ᴴ * f * (U : Matrix ι ι ℂ)
  have hM : M = ∑ i : ι, ∑ j : ι, M i j • Matrix.single i j (1 : ℂ) := by
    ext a b
    rw [Matrix.sum_apply, Finset.sum_eq_single a]
    · rw [Matrix.sum_apply, Finset.sum_eq_single b (fun k _ hk ↦ by simp [hk]) (by simp)]
      simp
    · intro k _ hk; rw [Matrix.sum_apply]; exact Finset.sum_eq_zero fun l _ ↦ by simp [hk]
    · simp
  have hUU : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp U.2
  calc f = ((U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ) * f *
          ((U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ) := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
    _ = (U : Matrix ι ι ℂ) * M * (U : Matrix ι ι ℂ)ᴴ := by simp only [M, Matrix.mul_assoc]
    _ = ∑ i : ι, ∑ j : ι, M i j • ketBra U i j := by
        conv_lhs => rw [hM]
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, ketBra_def]

private lemma kmsInner_ketBra_eq_zero_of_ne {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ)
    {U : Matrix.unitaryGroup ι ℂ} {E : ι → ℝ} (hU : IsEigenbasisOf H U E)
    {i j k l : ι} (hne : i ≠ k ∨ j ≠ l) :
    kmsInner H β (ketBra U i j) (ketBra U k l) = 0 := by
  rw [kmsInner_ketBra hH β hU]
  split_ifs with h
  · exfalso; rcases hne with hik | hjl <;> [exact hik h.1; exact hjl h.2]
  · rfl

private lemma daviesGen_smul {H : Matrix ι ι ℂ} (G : ℝ → ℝ) (S_set : Finset (Matrix ι ι ℂ))
    (z : ℂ) (f : Matrix ι ι ℂ) :
    daviesGen H G S_set (z • f) = z • daviesGen H G S_set f := by
  simp only [daviesGen_def, daviesTerm_def, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub,
    Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun S _ ↦ ?_
  exact congr_arg₂ (· - ·) (congr_arg₂ (· • ·) (by ring) rfl)
    (congr_arg₂ (· + ·) (congr_arg₂ (· • ·) (by ring) rfl)
      (congr_arg₂ (· • ·) (by ring) rfl))

private lemma daviesGen_sum {κ : Type*} (s : Finset κ) (H : Matrix ι ι ℂ) (G : ℝ → ℝ)
    (S_set : Finset (Matrix ι ι ℂ)) (g : κ → Matrix ι ι ℂ) :
    daviesGen H G S_set (∑ k ∈ s, g k) = ∑ k ∈ s, daviesGen H G S_set (g k) := by
  have ht : ∀ ω S, daviesTerm H G ω S (∑ k ∈ s, g k) = ∑ k ∈ s, daviesTerm H G ω S (g k) :=
    fun ω S ↦ by
      simp only [daviesTerm_def, Matrix.mul_sum, Matrix.sum_mul, smul_sub, smul_add,
        Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [daviesGen_def, ht]
  simp_rw [Finset.sum_comm (s := S_set) (t := s)]; rw [Finset.sum_comm]

private lemma le_rayleighQuotient_of_decomp_univ {κ : Type*} [Fintype κ]
    {H : Matrix ι ι ℂ} {β : ℝ} {G : ℝ → ℝ} {S_set : Finset (Matrix ι ι ℂ)}
    (hSetup : IsDaviesSetup H β G S_set) (f : Matrix ι ι ℂ) (g : κ → Matrix ι ι ℂ)
    (hE : dirichletForm H β G S_set f = ∑ k : κ, dirichletForm H β G S_set (g k))
    (hV : qVar H β f = ∑ k : κ, qVar H β (g k))
    {L : ℝ≥0∞} (hL : ∀ k : κ, L ≤ rayleighQuotient H β G S_set (g k)) :
    L ≤ rayleighQuotient H β G S_set f := by
  by_cases hf : 0 < qVar H β f
  · obtain ⟨k₀, -, hk₀⟩ : ∃ k ∈ (Finset.univ : Finset κ), 0 < qVar H β (g k) := by
      by_contra hnone; push Not at hnone
      have hle : qVar H β f ≤ 0 := by rw [hV]; exact Finset.sum_nonpos hnone
      linarith
    have htop : L ≠ ⊤ := by
      have hlt : rayleighQuotient H β G S_set (g k₀) < ⊤ := by
        rw [rayleighQuotient_def, ite_eq_left hk₀]; exact ENNReal.ofReal_lt_top
      exact ne_top_of_le_ne_top hlt.ne (hL k₀)
    have hterm : ∀ k : κ, L.toReal * qVar H β (g k) ≤ dirichletForm H β G S_set (g k) := fun k ↦ by
      by_cases hvk : 0 < qVar H β (g k)
      · have hle := hL k
        rw [rayleighQuotient_def, ite_eq_left hvk, ← ENNReal.ofReal_toReal htop,
          ENNReal.ofReal_le_ofReal_iff (div_nonneg (dirichletForm_nonneg hSetup _) hvk.le)] at hle
        exact (le_div_iff₀ hvk).mp hle
      · have hv0 : qVar H β (g k) = 0 :=
          le_antisymm (not_lt.mp hvk) (qVar_nonneg hSetup.isHermitian β _)
        rw [hv0, mul_zero]; exact dirichletForm_nonneg hSetup _
    have hsum : L.toReal * qVar H β f ≤ dirichletForm H β G S_set f := by
      rw [hV, hE, Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hterm k
    rw [rayleighQuotient_def, ite_eq_left hf, ← ENNReal.ofReal_toReal htop]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hf).mpr hsum)
  · rw [rayleighQuotient_def, ite_eq_right hf]; exact le_top

private lemma classicalGap_mul_one_sub_le_rate_sum {H : Matrix ι ι ℂ} {β : ℝ} {G : ℝ → ℝ}
    {S_set : Finset (Matrix ι ι ℂ)} (hSetup : IsDaviesSetup H β G S_set)
    {U : Matrix.unitaryGroup ι ℂ} {E : ι → ℝ} (hU : IsEigenbasisOf H U E)
    {i j : ι} (hij : i ≠ j) :
    classicalSpectralGap H β G S_set U E ≠ ⊤ ∧
      (classicalSpectralGap H β G S_set U E).toReal * (1 - classicalPi H β U i) ≤
        ∑ r ∈ Finset.univ.erase i, classicalRate G S_set U E i r := by
  have hH := hSetup.isHermitian
  let π_cl := classicalPi H β U
  let P_cl := classicalRate G S_set U E
  let F : ι → ℝ := fun k ↦ if k = i then 1 else 0
  have hpi : 0 < π_cl i := classicalPi_pos hH β U i
  have hpj : 0 < π_cl j := classicalPi_pos hH β U j
  have hle_pair : π_cl i + π_cl j ≤ ∑ k : ι, π_cl k := by
    rw [← Finset.sum_pair hij]
    exact Finset.sum_le_univ_sum_of_nonneg fun k ↦ classicalPi_nonneg hH β U k
  have : Nonempty ι := ⟨i⟩
  rw [sum_classicalPi_eq_one hH β U] at hle_pair
  have h1_sub_pos : 0 < 1 - π_cl i := by linarith
  have hvar : classicalVar H β U F = π_cl i * (1 - π_cl i) := by
    rw [classicalVar_def, Finset.sum_eq_single i (fun k _ hk ↦ by simp [F, hk]) (by simp),
      Finset.sum_eq_single i (fun k _ hk ↦ by simp [F, hk]) (by simp)]
    simp [F]; ring
  have hvar_pos : 0 < classicalVar H β U F := by rw [hvar]; exact mul_pos hpi h1_sub_pos
  have hdir : classicalDirichlet H β G S_set U E F =
      π_cl i * ∑ r ∈ Finset.univ.erase i, P_cl i r := by
    rw [classicalDirichlet_def]
    have hpt : ∀ a b : ι, (F a - F b) ^ 2 * classicalPi H β U a * classicalRate G S_set U E a b =
        (if a = i ∧ b ≠ i then π_cl i * P_cl i b else 0) +
          (if a ≠ i ∧ b = i then π_cl a * P_cl a i else 0) := fun a b ↦ by
      by_cases ha : a = i <;> by_cases hb : b = i <;> simp [π_cl, P_cl, F, ha, hb]
    have hsum_pt : (∑ a : ι, ∑ b : ι,
        (F a - F b) ^ 2 * classicalPi H β U a * classicalRate G S_set U E a b) =
        (∑ a : ι, ∑ b : ι, if a = i ∧ b ≠ i then π_cl i * P_cl i b else 0) +
          ∑ a : ι, ∑ b : ι, if a ≠ i ∧ b = i then π_cl a * P_cl a i else 0 := by
      simp_rw [hpt, Finset.sum_add_distrib]
    have hs1 : (∑ a : ι, ∑ b : ι, if a = i ∧ b ≠ i then π_cl i * P_cl i b else 0) =
        π_cl i * ∑ r ∈ Finset.univ.erase i, P_cl i r := by
      rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha])
        (by simp), Finset.mul_sum, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext r; simp [and_comm]) fun _ _ ↦ rfl
    have hs2 : (∑ a : ι, ∑ b : ι, if a ≠ i ∧ b = i then π_cl a * P_cl a i else 0) =
        π_cl i * ∑ r ∈ Finset.univ.erase i, P_cl i r := by
      rw [Finset.sum_comm, Finset.sum_eq_single i
        (fun b _ hb ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hb]) (by simp),
        Finset.mul_sum, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext r; simp [and_comm]) fun r _ ↦
        classicalPi_mul_classicalRate_symm hSetup hU r i
    rw [hsum_pt, hs1, hs2]; ring
  have hgap_ne_top : classicalSpectralGap H β G S_set U E ≠ ⊤ := by
    have hlt : classicalRayleigh H β G S_set U E F < ⊤ := by
      rw [classicalRayleigh_def, ite_eq_left hvar_pos]; exact ENNReal.ofReal_lt_top
    rw [classicalSpectralGap_def]; exact ne_top_of_le_ne_top hlt.ne (iInf_le _ F)
  have hle : classicalSpectralGap H β G S_set U E ≤ classicalRayleigh H β G S_set U E F := by
    rw [classicalSpectralGap_def]; exact iInf_le _ F
  rw [classicalRayleigh_def, ite_eq_left hvar_pos, ← ENNReal.ofReal_toReal hgap_ne_top,
    ENNReal.ofReal_le_ofReal_iff (div_nonneg (by
      rw [← ctDirichlet_classicalRate_eq]
      exact ctDirichlet_nonneg (fun k ↦ classicalPi_nonneg hH β U k)
        (fun a b _ ↦ classicalRate_nonneg hSetup.nonnegRates S_set U E a b) F) hvar_pos.le),
    le_div_iff₀ hvar_pos, hvar, hdir] at hle
  exact ⟨hgap_ne_top, by nlinarith⟩

private lemma neg_eigenvalue_re_ge_half_rate_sum {H : Matrix ι ι ℂ} {β : ℝ} {G : ℝ → ℝ}
    {S_set : Finset (Matrix ι ι ℂ)} (hSetup : IsDaviesSetup H β G S_set)
    {U : Matrix.unitaryGroup ι ℂ} {E : ι → ℝ} (hU : IsEigenbasisOf H U E)
    {i j : ι} (_hij : i ≠ j) {c : ℂ} (hc : daviesGen H G S_set (ketBra U i j) = c • ketBra U i j) :
    (1 / 2 : ℝ) * (∑ r ∈ Finset.univ.erase i, classicalRate G S_set U E i r +
        ∑ r ∈ Finset.univ.erase j, classicalRate G S_set U E j r) ≤ -c.re := by
  have hH := hSetup.isHermitian
  have hSA := (hasJumpSelfAdjoint_iff S_set).mp hSetup.jumpSelfAdjoint
  have : Nonempty ι := ⟨i⟩
  have htr_c : ((ketBra U i j)ᴴ * daviesGen H G S_set (ketBra U i j)).trace = c := by
    rw [hc, Matrix.mul_smul, Matrix.trace_smul, ketBra_conjTranspose, ketBra_mul_ketBra,
      ite_eq_left (rfl : i = i), trace_ketBra, ite_eq_left (rfl : j = j), smul_eq_mul, mul_one]
  have hinner := inner_daviesGen_ketBra_eq G S_set hU (i := i) (j := j) (k := i) (l := j)
  rw [htr_c] at hinner
  let A : Matrix ι ι ℂ → Matrix ι ι ℂ := fun S ↦ (U : Matrix ι ι ℂ)ᴴ * S * (U : Matrix ι ι ℂ)
  have hS_conj : ∀ S : Matrix ι ι ℂ, ∀ a b : ι, ‖A S a b‖ ^ 2 = ‖A Sᴴ b a‖ ^ 2 := fun S a b ↦ by
    have hconj : A Sᴴ b a = star (A S a b) := by
      have h := congrFun (congrFun (by
        simp only [A, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc] : (A S)ᴴ = A Sᴴ) b) a
      simpa [Matrix.conjTranspose_apply] using h.symm
    rw [hconj, norm_star]
  have ht1 : (∑ ω ∈ bohrFreqs H, ∑ S ∈ S_set, (G ω : ℂ) *
      if E i - E i = ω ∧ E j - E j = ω then star (A S i i) * A S j j else 0) =
      (G 0 : ℂ) * ∑ S ∈ S_set, star (A S i i) * A S j j := by
    rw [Finset.sum_eq_single 0
      (fun ω _ hω ↦ Finset.sum_eq_zero fun S _ ↦ by simp [sub_self, hω.symm])
      (fun hnot ↦ absurd (zero_mem_bohrFreqs hH) hnot), Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ ↦ by simp [sub_self]
  have hsum_eval : ∀ a : ι,
      (∑ ω ∈ bohrFreqs H, ∑ S ∈ S_set, (G ω : ℂ) * ∑ r : ι,
        if E r - E a = ω ∧ E r - E a = ω then star (A S r a) * A S r a else 0) =
      ∑ r : ι, (G (E r - E a) : ℂ) * ∑ S ∈ S_set, (‖A S r a‖ ^ 2 : ℂ) := fun a ↦ by
    have hpush : ∀ ω S, (G ω : ℂ) * (∑ r : ι, if E r - E a = ω ∧ E r - E a = ω then
        star (A S r a) * A S r a else 0) = ∑ r : ι, if E r - E a = ω then
          (G ω : ℂ) * (‖A S r a‖ ^ 2 : ℂ) else 0 := fun ω S ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases h : E r - E a = ω
      · simp [h, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · simp [h]
    refine Eq.trans (Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun S _ ↦ hpush ω S) ?_
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext S; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm, Finset.sum_eq_single (E r - E a)
      (fun ω _ hω ↦ Finset.sum_eq_zero fun S _ ↦ by simp [hω.symm])
      (fun hnot ↦ absurd ((mem_bohrFreqs_iff H _).mpr
        ⟨E r, mem_specFinset_of_isEigenbasisOf hH hU r,
          E a, mem_specFinset_of_isEigenbasisOf hH hU a, rfl⟩) hnot), Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ ↦ by simp
  have hinner_eq : c = (G 0 : ℂ) * ∑ S ∈ S_set, star (A S i i) * A S j j -
      (1 / 2 : ℂ) * ((∑ r : ι, (G (E r - E i) : ℂ) * ∑ S ∈ S_set, (‖A S r i‖ ^ 2 : ℂ)) +
        (∑ r : ι, (G (E r - E j) : ℂ) * ∑ S ∈ S_set, (‖A S r j‖ ^ 2 : ℂ))) := by
    have hpt (ω : ℝ) (S : Matrix ι ι ℂ) : (G ω : ℂ) *
        ((if E i - E i = ω ∧ E j - E j = ω then star (A S i i) * A S j j else 0) -
          (1 / 2 : ℂ) * ((if j = j then ∑ r : ι, if E r - E i = ω ∧ E r - E i = ω then
              star (A S r i) * A S r i else 0 else 0) +
            (if i = i then ∑ r : ι, if E r - E j = ω ∧ E r - E j = ω then
              star (A S r j) * A S r j else 0 else 0))) =
        ((G ω : ℂ) * (if E i - E i = ω ∧ E j - E j = ω then star (A S i i) * A S j j else 0)) -
        ((1 / 2 : ℂ) * ((G ω : ℂ) * ∑ r : ι, if E r - E i = ω ∧ E r - E i = ω then
            star (A S r i) * A S r i else 0) +
          (1 / 2 : ℂ) * ((G ω : ℂ) * ∑ r : ι, if E r - E j = ω ∧ E r - E j = ω then
            star (A S r j) * A S r j else 0)) := by
      rw [ite_eq_left (rfl : j = j), ite_eq_left (rfl : i = i)]; ring
    have hhalf_pull : ∀ f : ℝ → Matrix ι ι ℂ → ℂ,
        (∑ ω ∈ bohrFreqs H, ∑ S ∈ S_set, (1 / 2 : ℂ) * f ω S) =
          (1 / 2 : ℂ) * ∑ ω ∈ bohrFreqs H, ∑ S ∈ S_set, f ω S := fun f ↦ by
      simp_rw [← Finset.mul_sum]
    rw [hinner]
    refine Eq.trans (Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun S _ ↦ hpt ω S) ?_
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hhalf_pull, hhalf_pull, ← mul_add, ht1, hsum_eval i, hsum_eval j]
  have hre_r : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).re = r * z.re := fun r z ↦ by simp
  have hre_half : ∀ z : ℂ, ((1 / 2 : ℂ) * z).re = (1 / 2 : ℝ) * z.re := fun z ↦ by
    simp [Complex.mul_re]
  have him := congrArg Complex.re hinner_eq
  simp only [Complex.sub_re, Complex.add_re, Complex.re_sum, hre_r, hre_half,
    ← Complex.ofReal_pow, Complex.ofReal_re] at him
  have hdiag_split : ∀ a : ι,
      (∑ r : ι, G (E r - E a) * ∑ S ∈ S_set, ‖A S r a‖ ^ 2) =
        G 0 * ∑ S ∈ S_set, ‖A S a a‖ ^ 2 +
          ∑ r ∈ Finset.univ.erase a, classicalRate G S_set U E a r := fun a ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), sub_self]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [classicalRate_def]; congr 1
    refine Finset.sum_bijective Matrix.conjTranspose
      (Function.Involutive.bijective Matrix.conjTranspose_conjTranspose)
      (fun S ↦ ⟨fun hS ↦ hSA S hS, fun hS ↦ by simpa using hSA Sᴴ hS⟩) fun S _ ↦ ?_
    exact (hS_conj S r a).trans (by simp [A])
  have hG0_term : 0 ≤ (1 / 2 : ℝ) * (G 0 * ∑ S ∈ S_set, ‖A S i i‖ ^ 2 +
      G 0 * ∑ S ∈ S_set, ‖A S j j‖ ^ 2) -
      G 0 * ∑ S ∈ S_set, (star (A S i i) * A S j j).re := by
    have hpt0 : ∀ S : Matrix ι ι ℂ,
        ‖A S i i‖ ^ 2 + ‖A S j j‖ ^ 2 - 2 * (star (A S i i) * A S j j).re =
          ‖A S i i - A S j j‖ ^ 2 := fun S ↦ by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    have hcomb : (1 / 2 : ℝ) * (G 0 * ∑ S ∈ S_set, ‖A S i i‖ ^ 2 +
        G 0 * ∑ S ∈ S_set, ‖A S j j‖ ^ 2) -
        G 0 * ∑ S ∈ S_set, (star (A S i i) * A S j j).re =
        (1 / 2 : ℝ) * G 0 * ∑ S ∈ S_set, ‖A S i i - A S j j‖ ^ 2 := by
      calc (1 / 2 : ℝ) * (G 0 * ∑ S ∈ S_set, ‖A S i i‖ ^ 2 +
            G 0 * ∑ S ∈ S_set, ‖A S j j‖ ^ 2) -
            G 0 * ∑ S ∈ S_set, (star (A S i i) * A S j j).re
          = (1 / 2 : ℝ) * G 0 * ∑ S ∈ S_set,
              (‖A S i i‖ ^ 2 + ‖A S j j‖ ^ 2 - 2 * (star (A S i i) * A S j j).re) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
        _ = (1 / 2 : ℝ) * G 0 * ∑ S ∈ S_set, ‖A S i i - A S j j‖ ^ 2 := by
            congr 1; exact Finset.sum_congr rfl fun S _ ↦ hpt0 S
    rw [hcomb]
    exact mul_nonneg (mul_nonneg (by positivity) ((hasNonnegRates_iff G).mp hSetup.nonnegRates 0))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hc_re : -c.re =
      (1 / 2 : ℝ) * ((∑ r : ι, G (E r - E i) * ∑ S ∈ S_set, ‖A S r i‖ ^ 2) +
        (∑ r : ι, G (E r - E j) * ∑ S ∈ S_set, ‖A S r j‖ ^ 2)) -
        G 0 * ∑ S ∈ S_set, (star (A S i i) * A S j j).re := by linarith
  rw [hdiag_split i, hdiag_split j] at hc_re
  linarith

/-- **Proposition (`prop:simple comparison result when orbit has dimension 1`,
`intro.tex:340-345`, `appendix.tex:6-41`)**:
if every off-diagonal basis matrix unit $|u_i\rangle\langle u_j|$ ($i \ne j$) generates a
$1$-dimensional invariant subspace under $\mathcal{L}$, then
$\lambda_{\mathcal{L}} \ge \frac{1}{2}\lambda_{\mathcal{L}, U, \mathrm{cl}}$. -/
theorem prop_simple_comparison_orbit_dim_one {H : Matrix ι ι ℂ} {β : ℝ} {G : ℝ → ℝ}
    {S_set : Finset (Matrix ι ι ℂ)} (hSetup : IsDaviesSetup H β G S_set)
    {U : Matrix.unitaryGroup ι ℂ} {E : ι → ℝ} (hU : IsEigenbasisOf H U E)
    (h_orbit : ∀ i j : ι, i ≠ j →
      ∃ c : ℂ, daviesGen H G S_set (ketBra U i j) = c • ketBra U i j) :
    ENNReal.ofReal (1 / 2 : ℝ) * classicalSpectralGap H β G S_set U E ≤
      spectralGap H β G S_set := by
  classical
  have hH := hSetup.isHermitian
  rw [spectralGap_eq_hermSpectralGap hSetup, hermSpectralGap_def]
  refine le_iInf fun f ↦ ?_
  let M : Matrix ι ι ℂ := (U : Matrix ι ι ℂ)ᴴ * f.1 * (U : Matrix ι ι ℂ)
  have hM_herm : M.IsHermitian := by
    simp only [M, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      f.2.eq, Matrix.mul_assoc]
  let F : ι → ℝ := fun i ↦ (M i i).re
  have hM_diag : ∀ i : ι, M i i = (F i : ℂ) := fun i ↦ by
    have him : (M i i).im = 0 := by
      have h := congrArg Complex.im (congrFun (congrFun hM_herm.eq i) i)
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith
    exact Complex.ext rfl him
  let P_off := Finset.univ.filter fun p : ι × ι ↦ p.1 ≠ p.2
  let g : Option P_off → Matrix ι ι ℂ := fun k ↦ match k with
    | none => diagInBasis U F
    | some p => M p.1.1 p.1.2 • ketBra U p.1.1 p.1.2
  have hf_sum : f.1 = ∑ k : Option P_off, g k := by
    rw [Fintype.sum_option]
    have hdiag : g none = ∑ i : ι, M i i • ketBra U i i := by
      change diagInBasis U F = _; rw [diagInBasis_eq_sum_ketBra]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hM_diag i]
    have hoff : (∑ p : P_off, g (some p)) = ∑ p ∈ P_off, M p.1 p.2 • ketBra U p.1 p.2 :=
      (Finset.sum_subtype P_off (fun _ ↦ Iff.rfl) (fun p ↦ M p.1 p.2 • ketBra U p.1 p.2)).symm
    have hdiag_filter : (∑ p ∈ Finset.univ.filter (fun p : ι × ι ↦ p.1 = p.2),
        M p.1 p.2 • ketBra U p.1 p.2) = ∑ i : ι, M i i • ketBra U i i := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (by simp)]; simp
    rw [hdiag, hoff, ← hdiag_filter, Finset.sum_filter_add_sum_filter_not,
      Fintype.sum_prod_type, ← matrix_eq_sum_ketBra U f.1]
  have hkms_diag_ketBra : ∀ {i j : ι}, i ≠ j →
      kmsInner H β (diagInBasis U F) (ketBra U i j) = 0 := fun {i j} hij ↦ by
    rw [diagInBasis_eq_sum_ketBra, kmsInner_sum_left]
    exact Finset.sum_eq_zero fun a _ ↦ by
      rw [kmsInner_smul_left, kmsInner_ketBra_eq_zero_of_ne hH β hU
        (by by_cases hai : a = i <;> [exact Or.inr (fun haj ↦ hij (hai ▸ haj)); exact Or.inl hai]),
        mul_zero]
  have hkms_orth : ∀ k₁ k₂ : Option P_off, k₁ ≠ k₂ → kmsInner H β (g k₁) (g k₂) = 0 := by
    intro k₁ k₂ hk
    rcases k₁ with _ | ⟨⟨i, j⟩, hp⟩ <;> rcases k₂ with _ | ⟨⟨k, l⟩, hq⟩
    · exact absurd rfl hk
    · simp only [g, kmsInner_smul_right, hkms_diag_ketBra (Finset.mem_filter.mp hq).2, mul_zero]
    · rw [kmsInner_symm_herm hH, kmsInner_smul_right,
        hkms_diag_ketBra (Finset.mem_filter.mp hp).2, mul_zero, star_zero]
    · have hcomp : i ≠ k ∨ j ≠ l := by
        by_contra hnot; push Not at hnot
        exact hk (congrArg some (Subtype.ext (Prod.ext hnot.1 hnot.2)))
      simp only [g, kmsInner_smul_left, kmsInner_smul_right,
        kmsInner_ketBra_eq_zero_of_ne hH β hU hcomp, mul_zero]
  have hqVar_sum : qVar H β f.1 = ∑ k : Option P_off, qVar H β (g k) := by
    have hK : kmsInner H β f.1 f.1 = ∑ k : Option P_off, kmsInner H β (g k) (g k) := by
      conv_lhs => rw [hf_sum]
      rw [kmsInner_sum_left]
      exact Finset.sum_congr rfl fun k₁ _ ↦ by
        rw [kmsInner_sum_right]
        exact Finset.sum_eq_single k₁ (fun k₂ _ hne ↦ hkms_orth k₁ k₂ hne.symm)
          (fun hnot ↦ absurd (Finset.mem_univ k₁) hnot)
    have htr_off : ∀ p : P_off, (gibbsMat H β * g (some p)).trace = 0 ∧
        (gibbsMat H β * (g (some p))ᴴ).trace = 0 := fun ⟨⟨i, j⟩, hp⟩ ↦ by
      have hij : i ≠ j := (Finset.mem_filter.mp hp).2
      exact ⟨by simp only [g, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
          trace_gibbsMat_ketBra hU β i j, ite_eq_right hij, mul_zero],
        by simp only [g, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
          ketBra_conjTranspose, trace_gibbsMat_ketBra hU β j i, ite_eq_right hij.symm, mul_zero]⟩
    have htr1 : (gibbsMat H β * f.1).trace = (gibbsMat H β * g none).trace := by
      conv_lhs => rw [hf_sum]
      rw [Matrix.mul_sum, Matrix.trace_sum, Fintype.sum_option,
        Finset.sum_eq_zero (fun p _ ↦ (htr_off p).1), add_zero]
    have htr2 : (gibbsMat H β * f.1ᴴ).trace = (gibbsMat H β * (g none)ᴴ).trace := by
      conv_lhs => rw [hf_sum]
      rw [Matrix.conjTranspose_sum, Matrix.mul_sum, Matrix.trace_sum, Fintype.sum_option,
        Finset.sum_eq_zero (fun p _ ↦ (htr_off p).2), add_zero]
    have hvar_off : ∀ p : P_off,
        qVar H β (g (some p)) = (kmsInner H β (g (some p)) (g (some p))).re := fun p ↦ by
      rw [qVar_def, (htr_off p).1, zero_mul, sub_zero]
    rw [qVar_def, Complex.sub_re, hK, Complex.re_sum, htr1, htr2, Fintype.sum_option,
      Fintype.sum_option]
    simp_rw [hvar_off]; rw [qVar_def, Complex.sub_re]; ring
  have hE_sum : dirichletForm H β G S_set f.1 =
      ∑ k : Option P_off, dirichletForm H β G S_set (g k) := by
    have hC : dirichletFormC H β G S_set f.1 =
        ∑ k : Option P_off, dirichletFormC H β G S_set (g k) := by
      conv_lhs => rw [dirichletFormC_def, hf_sum, daviesGen_sum Finset.univ]
      rw [kmsInner_sum_left, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [kmsInner_sum_right, Finset.sum_eq_single k₁ _ (by simp)]
      · rw [dirichletFormC_def]
      · intro k₂ _ hk21
        have hcross : kmsInner H β (daviesGen H G S_set (g k₁)) (g k₂) = 0 := by
          rcases k₁ with _ | ⟨⟨i, j⟩, hp⟩
          · rcases k₂ with _ | ⟨⟨k, l⟩, hq⟩
            · exact absurd rfl hk21
            · obtain ⟨c, hc⟩ := h_orbit k l (Finset.mem_filter.mp hq).2
              rw [kmsInner_daviesGen_symm hSetup]
              simp only [g, daviesGen_smul, hc, smul_smul, kmsInner_smul_right,
                hkms_diag_ketBra (Finset.mem_filter.mp hq).2, mul_zero]
          · have hij : i ≠ j := (Finset.mem_filter.mp hp).2
            obtain ⟨c, hc⟩ := h_orbit i j hij
            have hk_eq : daviesGen H G S_set (g (some ⟨(i, j), hp⟩)) =
                (M i j * c) • ketBra U i j := by
              simp only [g, daviesGen_smul, hc, smul_smul]
            rw [hk_eq, kmsInner_smul_left]
            rcases k₂ with _ | ⟨⟨k, l⟩, hq⟩
            · rw [kmsInner_symm_herm hH, hkms_diag_ketBra hij, star_zero, mul_zero]
            · have hcomp : i ≠ k ∨ j ≠ l := by
                by_contra hnot; push Not at hnot
                exact hk21 (congrArg some (Subtype.ext (Prod.ext hnot.1 hnot.2))).symm
              simp only [g, kmsInner_smul_right,
                kmsInner_ketBra_eq_zero_of_ne hH β hU hcomp, mul_zero]
        exact hcross
    simp_rw [dirichletForm_def, hC, Complex.re_sum]
  refine le_rayleighQuotient_of_decomp_univ hSetup f.1 g hE_sum hqVar_sum fun k ↦ ?_
  rcases k with _ | ⟨⟨i, j⟩, hp⟩
  · have hhalf : ENNReal.ofReal (1 / 2 : ℝ) ≤ 1 := by rw [ENNReal.ofReal_le_one]; norm_num
    calc ENNReal.ofReal (1 / 2 : ℝ) * classicalSpectralGap H β G S_set U E
        ≤ 1 * classicalSpectralGap H β G S_set U E := mul_le_mul_of_nonneg_right hhalf zero_le
      _ = classicalSpectralGap H β G S_set U E := one_mul _
      _ ≤ classicalRayleigh H β G S_set U E F := by rw [classicalSpectralGap_def]; exact iInf_le _ F
      _ = rayleighQuotient H β G S_set (g none) :=
          (rayleighQuotient_diagInBasis_eq_classicalRayleigh hSetup hU F).symm
  · have hij : i ≠ j := (Finset.mem_filter.mp hp).2
    by_cases hz : M i j = 0
    · have hg0 : g (some ⟨(i, j), hp⟩) = 0 := by dsimp only [g]; rw [hz, zero_smul]
      rw [hg0, rayleighQuotient_def, ite_eq_right (by simp [qVar_def, kmsInner_def])]
      exact le_top
    · obtain ⟨c, hc⟩ := h_orbit i j hij
      set w : ℝ := ‖M i j‖ ^ 2 * Real.sqrt (classicalPi H β U i * classicalPi H β U j)
      have hw_pos : 0 < w := mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz))
        (Real.sqrt_pos.mpr (mul_pos (classicalPi_pos hH β U i) (classicalPi_pos hH β U j)))
      have hk_val : kmsInner H β (g (some ⟨(i, j), hp⟩)) (g (some ⟨(i, j), hp⟩)) = (w : ℂ) := by
        dsimp only [g]
        rw [kmsInner_smul_left, kmsInner_smul_right, kmsInner_ketBra hH β hU,
          ite_eq_left (⟨rfl, rfl⟩ : i = i ∧ j = j), ← mul_assoc, Complex.star_def,
          Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
      have hV_val : qVar H β (g (some ⟨(i, j), hp⟩)) = w := by
        have htr0 : (gibbsMat H β * g (some ⟨(i, j), hp⟩)).trace = 0 := by
          dsimp only [g]
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_gibbsMat_ketBra hU β i j,
            ite_eq_right hij, mul_zero]
        rw [qVar_def, htr0, zero_mul, sub_zero, hk_val, Complex.ofReal_re]
      have hE_val : dirichletForm H β G S_set (g (some ⟨(i, j), hp⟩)) = (-c.re) * w := by
        have hC_val : dirichletFormC H β G S_set (g (some ⟨(i, j), hp⟩)) = -c * (w : ℂ) := by
          dsimp only [g]
          rw [dirichletFormC_def, daviesGen_smul, hc, smul_comm (M i j) c, kmsInner_smul_left,
            show M i j • ketBra U i j = g (some ⟨(i, j), hp⟩) from rfl, hk_val, neg_mul]
        rw [dirichletForm_def, hC_val, Complex.mul_re, Complex.neg_re, Complex.neg_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      have hrate := neg_eigenvalue_re_ge_half_rate_sum hSetup hU hij hc
      obtain ⟨hgap_ne_top, hi_le⟩ := classicalGap_mul_one_sub_le_rate_sum hSetup hU hij
      obtain ⟨-, hj_le⟩ := classicalGap_mul_one_sub_le_rate_sum hSetup hU hij.symm
      have hpi_sum : classicalPi H β U i + classicalPi H β U j ≤ 1 := by
        have hle := Finset.sum_le_univ_sum_of_nonneg (fun k ↦ classicalPi_nonneg hH β U k)
          (s := ({i, j} : Finset ι))
        have : Nonempty ι := ⟨i⟩
        rw [Finset.sum_pair hij, sum_classicalPi_eq_one hH β U] at hle; exact hle
      have hgap_le_sum : (classicalSpectralGap H β G S_set U E).toReal ≤
          ∑ r ∈ Finset.univ.erase i, classicalRate G S_set U E i r +
            ∑ r ∈ Finset.univ.erase j, classicalRate G S_set U E j r := by
        have h1 : (classicalSpectralGap H β G S_set U E).toReal * 1 ≤
            (classicalSpectralGap H β G S_set U E).toReal *
              (2 - (classicalPi H β U i + classicalPi H β U j)) :=
          mul_le_mul_of_nonneg_left (by linarith) ENNReal.toReal_nonneg
        linarith
      rw [rayleighQuotient_def, ite_eq_left (by rwa [hV_val]), hV_val, hE_val,
        mul_div_cancel_right₀ _ hw_pos.ne', ← ENNReal.ofReal_toReal hgap_ne_top,
        ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Simple Bohr spectrum implies simple spectrum. -/
theorem hasSimpleSpectrum_of_hasSimpleBohrSpectrum {H : Matrix ι ι ℂ}
    (hBohr : HasSimpleBohrSpectrum H) : HasSimpleSpectrum H := by
  obtain ⟨hH, hInj, -⟩ := (hasSimpleBohrSpectrum_iff H).mp hBohr
  rw [hasSimpleSpectrum_iff, specMultiset_eq_map hH, Multiset.nodup_map_iff_of_injective hInj]
  exact Finset.univ.nodup

/-- Simple-Bohr-spectrum specialization of `prop_simple_comparison_orbit_dim_one`
(`intro.tex:344`, `appendix.tex:40`): when $H$ has simple Bohr spectrum (hence simple spectrum),
every off-diagonal space $V_\omega$ ($\omega \ne 0$) is $1$-dimensional, so
$\lambda_{\mathcal{L}} \ge \frac{1}{2}\lambda_{\mathcal{L}, U, \mathrm{cl}}$ for every
orthonormal eigenbasis $(U, E)$ of $H$. -/
theorem prop_simple_comparison_of_hasSimpleBohrSpectrum {H : Matrix ι ι ℂ} {β : ℝ} {G : ℝ → ℝ}
    {S_set : Finset (Matrix ι ι ℂ)} (hSetup : IsDaviesSetup H β G S_set)
    (hBohr : HasSimpleBohrSpectrum H) {U : Matrix.unitaryGroup ι ℂ} {E : ι → ℝ}
    (hU : IsEigenbasisOf H U E) :
    ENNReal.ofReal (1 / 2 : ℝ) * classicalSpectralGap H β G S_set U E ≤
      spectralGap H β G S_set := by
  obtain ⟨hH, hInj_eig, hbohr⟩ := (hasSimpleBohrSpectrum_iff H).mp hBohr
  have hUU : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp U.2
  have hchar : H.charpoly = (Matrix.diagonal fun k ↦ (E k : ℂ)).charpoly := by
    rw [← (isEigenbasisOf_iff H U E).mp hU, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      hUU, Matrix.one_mul]
  have hroots : H.charpoly.roots = (Finset.univ.val.map E).map Complex.ofReal := by
    rw [hchar, Matrix.charpoly_diagonal, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.map_map]
  have hroots' : H.charpoly.roots = (Finset.univ.val.map hH.eigenvalues).map Complex.ofReal := by
    simpa [RCLike.ofReal_eq_complex_ofReal, Multiset.map_map] using hH.roots_charpoly_eq_eigenvalues
  have hmult : Finset.univ.val.map E = Finset.univ.val.map hH.eigenvalues :=
    Multiset.map_injective Complex.ofReal_injective (hroots.symm.trans hroots')
  have hnodup : (Finset.univ.val.map E).Nodup := by
    rw [hmult, Multiset.nodup_map_iff_of_injective hInj_eig]; exact Finset.univ.nodup
  have hE_inj : Function.Injective E := fun i j hij ↦ by
    by_contra hne
    have hle : ({i, j} : Multiset ι) ≤ Finset.univ.val := by
      rw [Multiset.le_iff_count]; intro k
      by_cases hki : k = i
      · subst hki; simp [hne]
      · by_cases hkj : k = j
        · subst hkj; simp [hki]
        · simp [hki, hkj]
    have hdup := Multiset.nodup_of_le (Multiset.map_le_map (f := E) hle) hnodup
    simp [hij] at hdup
  have hmem_eig : ∀ i : ι, ∃ a : ι, E i = hH.eigenvalues a := fun i ↦ by
    have hmem : E i ∈ Finset.univ.val.map hH.eigenvalues := by
      rw [← hmult, Multiset.mem_map]; exact ⟨i, Finset.mem_univ i, rfl⟩
    obtain ⟨a, _, ha⟩ := Multiset.mem_map.mp hmem; exact ⟨a, ha.symm⟩
  choose φ hφ using hmem_eig
  have hφ_inj : Function.Injective φ := fun i j hij ↦ hE_inj (by rw [hφ i, hφ j, hij])
  have hE_bohr : ∀ i j i' j' : ι, i ≠ j → i' ≠ j' → E i - E j = E i' - E j' →
      i = i' ∧ j = j' := fun i j i' j' hij hi'j' heq ↦ by
    rw [hφ i, hφ j, hφ i', hφ j'] at heq
    obtain ⟨h1, h2⟩ := hbohr (φ i) (φ j) (φ i') (φ j') (hφ_inj.ne hij) (hφ_inj.ne hi'j') heq
    exact ⟨hφ_inj h1, hφ_inj h2⟩
  refine prop_simple_comparison_orbit_dim_one hSetup hU fun i j hij ↦ ?_
  set f := daviesGen H G S_set (ketBra U i j)
  set M := (U : Matrix ι ι ℂ)ᴴ * f * (U : Matrix ι ι ℂ)
  refine ⟨M i j, ?_⟩
  have hfV : f ∈ subspaceV H (E i - E j) :=
    daviesGen_mem_subspaceV G S_set (ketBra_mem_subspaceV hU i j)
  have hM_off : ∀ k l : ι, k ≠ i ∨ l ≠ j → M k l = 0 := fun k l hne ↦ by
    have hdiff : E k - E l ≠ E i - E j := fun heq ↦ by
      by_cases hkl : k = l
      · subst hkl; rw [sub_self] at heq; exact hij (hE_inj (by linarith))
      · obtain ⟨hki, hlj⟩ := hE_bohr k l i j hkl hij heq
        rcases hne with h | h <;> [exact h hki; exact h hlj]
    have h0 : kmsInner H β (ketBra U k l) f = 0 :=
      kmsInner_eq_zero_of_mem_subspaceV β hdiff (ketBra_mem_subspaceV hU k l) hfV
    have hk_eq : kmsInner H β (ketBra U k l) f =
        star (M k l) * ((Real.sqrt (classicalPi H β U k * classicalPi H β U l) : ℝ) : ℂ) := by
      conv_lhs => rw [matrix_eq_sum_ketBra U f]
      rw [kmsInner_sum_right, Finset.sum_eq_single k
        (fun a _ ha ↦ by
          rw [kmsInner_sum_right]
          exact Finset.sum_eq_zero fun _ _ ↦ by
            rw [kmsInner_smul_right, kmsInner_ketBra_eq_zero_of_ne hH β hU (Or.inl ha.symm),
              mul_zero])
        (fun hn ↦ absurd (Finset.mem_univ k) hn),
        kmsInner_sum_right, Finset.sum_eq_single l
          (fun b _ hb ↦ by
            rw [kmsInner_smul_right, kmsInner_ketBra_eq_zero_of_ne hH β hU (Or.inr hb.symm),
              mul_zero])
          (fun hn ↦ absurd (Finset.mem_univ l) hn),
        kmsInner_smul_right, kmsInner_ketBra hH β hU, ite_eq_left (⟨rfl, rfl⟩ : k = k ∧ l = l)]
    rw [hk_eq] at h0
    have hw_ne : ((Real.sqrt (classicalPi H β U k * classicalPi H β U l) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
        (mul_pos (classicalPi_pos hH β U k) (classicalPi_pos hH β U l))).ne'
    exact star_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hw_ne)
  conv_lhs => rw [matrix_eq_sum_ketBra U f, Finset.sum_eq_single i
    (fun k _ hk ↦ Finset.sum_eq_zero fun l _ ↦ by
      change M k l • ketBra U k l = 0; rw [hM_off k l (Or.inl hk), zero_smul])
    (fun hn ↦ absurd (Finset.mem_univ i) hn)]
  rw [Finset.sum_eq_single j (fun l _ hl ↦ by
      change M i l • ketBra U i l = 0; rw [hM_off i l (Or.inr hl), zero_smul])
    (fun hn ↦ absurd (Finset.mem_univ j) hn)]

end OneDimOrbitAndSimpleBohr

section GenericTransverseFieldComparison

/-- **Corollary (`cor:generic transverse field`, `intro.tex:242-247`)**:
for any fixed Hermitian $H_0$ and non-scalar $2 \times 2$ Hermitian $P$, for Lebesgue-almost
every external field $h \in \mathbb{R}^n$, the perturbed Hamiltonian
$H = H_0 + \sum_{i=0}^{n-1} h_i P_i$ has simple spectrum and satisfies
$\frac{1}{4}\lambda_{\mathcal{L}, U, \mathrm{cl}} \le \lambda_{\mathcal{L}} \le
\lambda_{\mathcal{L}, U, \mathrm{cl}}$ for every Davies generator $\mathcal{L}$ associated
with $H$ and every orthonormal eigenbasis $(U, E)$ of $H$. -/
theorem cor_generic_transverse_field {n : ℕ}
    {H₀ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH₀ : H₀.IsHermitian)
    {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : P.IsHermitian)
    (hP_ns : ∀ c : ℂ, P ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    ∀ᵐ h : Fin n → ℝ ∂(volume : Measure (Fin n → ℝ)),
      let H := H₀ + qubitFieldSum n P h
      HasSimpleSpectrum H ∧
        ∀ (β : ℝ) (G : ℝ → ℝ) (S_set : Finset (Matrix (Fin n → Bool) (Fin n → Bool) ℂ)),
          IsDaviesSetup H β G S_set →
          ∀ (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (E : (Fin n → Bool) → ℝ),
            IsEigenbasisOf H U E →
            ENNReal.ofReal (1 / 4 : ℝ) * classicalSpectralGap H β G S_set U E ≤
              spectralGap H β G S_set ∧
            spectralGap H β G S_set ≤ classicalSpectralGap H β G S_set U E := by
  have hnull := thm_generic_transverse_field hH₀ hP hP_ns
  rw [ae_iff]
  refine measure_mono_null (fun h hh ↦ ?_) hnull
  by_contra hgood
  simp only [Set.mem_ofPred_eq, not_or, not_not] at hgood
  obtain ⟨hap, hsim⟩ := hgood
  apply hh
  refine ⟨hsim, fun β G S_set hSetup U E hU ↦ ?_⟩
  have hcmp := thm_general_comparison_theorem_multiset hSetup (D := 2) hap
  rw [subspaceSpectralGap_zero_eq_herm hSetup,
    prop_V0_eq_classical_of_hasSimpleSpectrum hSetup hsim hU] at hcmp
  rwa [show (2 * ((2 : ℕ) : ℝ))⁻¹ = (1 / 4 : ℝ) by norm_num] at hcmp

end GenericTransverseFieldComparison

end Papers.arxiv_2510_07267
