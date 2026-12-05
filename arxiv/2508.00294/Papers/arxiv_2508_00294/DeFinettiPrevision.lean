module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Arthur Paul Pedersen and Samuel Allen Alexander, "Formal Power Series Representations in
Probability and Expected Utility Theory", arXiv:2508.00294 (v1), https://arxiv.org/abs/2508.00294.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2508_00294/README.md. -/

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2508_00294.Preliminaries

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Hom

/-!
# De Finetti Coherence, Previsions, and Expectations (`arxiv-2508.00294`, Section 3)

Section 3 (`sec:background`, lines 341–430) and parameterized coherence (lines 479–481) of
Pedersen & Alexander (`arXiv:2508.00294`): comparative prevision systems, $\mathbb{K}$-linear
$\rho$-coherence, de Finetti prices and finitely additive expectations, Fundamental Theorem of
Prevision, global extension corollary, and $\mathbb{F}$-valued expectations.

## Main declarations
- `indif`, `strictPref`, `RepresentsExpectation`, `IsComparativePrevisionSystem`.
- `IsKLinearRhoCoherent`, `IsRhoCoherent`, `IsDeFinettiCoherent` and monotonicity (`mono_*`).
- `existsUnique_constGamble_indif`, `deFinettiPrice`, `deFinettiPrice_spec`, `deFinettiPrice_eq`,
  `deFinettiPrice_constGamble`, `deFinettiPrice_represents`, `deFinettiPrice_one`,
  `deFinettiPrice_linear`, `deFinettiPrice_gambleUnifGt`, `deFinettiPrice_gambleLe`,
  `deFinettiPrice_indicatorGamble_nonneg`, `deFinettiPrice_indicatorGamble_le_one`,
  `deFinettiPrice_indicatorGamble_union`.
- `algebraMap_strictMono_of_orderedField`, `IsFieldExpectation`, `IsRhoIncreasing`,
  `isDeFinettiCoherent_iff_isFieldExpectation_represents`,
  `isDeFinettiCoherent_iff_realExpectation_represents`.
- `lowerPrevision`, `upperPrevision`, `lowerPrevision_le_upperPrevision`,
  `lowerPrevision_eq_deFinettiPrice`, `upperPrevision_eq_deFinettiPrice`,
  `mem_Icc_lowerPrevision_upperPrevision_iff_exists_extension`,
  `exists_deFinettiCoherent_extension_single`, `exists_deFinettiCoherent_extension`.

## Source correspondence & errata
`main.tex`: Section 3 (`\label{sec:background}`, lines 341–430) and
lines 479–481. Source discrepancies: None. -/

@[expose] public section

namespace Papers.arxiv_2508_00294

section ComparativeExpectationSystems
variable {Ω : Type*}

/-- Indifference $f \sim g$ induced by a comparative preference relation: both $f \succsim g$ and
$g \succsim f$. -/
def indif (pref : (Ω → ℝ) → (Ω → ℝ) → Prop) (f g : Ω → ℝ) : Prop := pref f g ∧ pref g f
@[simp, grind =] lemma indif_iff {pref : (Ω → ℝ) → (Ω → ℝ) → Prop} {f g : Ω → ℝ} :
    indif pref f g ↔ pref f g ∧ pref g f := Iff.rfl
lemma indif.symm {pref : (Ω → ℝ) → (Ω → ℝ) → Prop} {f g : Ω → ℝ} (h : indif pref f g) :
    indif pref g f := ⟨h.2, h.1⟩
/-- Strict preference $f \succ g$ induced by a preference relation, defined as its asymmetric part
$\mathrm{ap}(\succsim)$. -/
def strictPref (pref : (Ω → ℝ) → (Ω → ℝ) → Prop) : (Ω → ℝ) → (Ω → ℝ) → Prop := relAp pref
lemma strictPref_def (pref : (Ω → ℝ) → (Ω → ℝ) → Prop) : strictPref pref = relAp pref := rfl
@[simp, grind =] lemma strictPref_iff {pref : (Ω → ℝ) → (Ω → ℝ) → Prop} {f g : Ω → ℝ} :
    strictPref pref f g ↔ pref f g ∧ ¬ pref g f := Iff.rfl
lemma strictPref_irrefl (pref : (Ω → ℝ) → (Ω → ℝ) → Prop) (f : Ω → ℝ) :
    ¬ strictPref pref f f := relAp_irrefl pref f
/-- An expectation functional $E : (\Omega \to \mathbb{R}) \to \mathbb{F}$ represents preference
relation $\succsim$ on $X$ when $f \succsim g \iff E(g) \le E(f)$ for all $f, g \in X$. -/
def RepresentsExpectation {F : Type*} [Preorder F] (X : Set (Ω → ℝ))
    (pref : (Ω → ℝ) → (Ω → ℝ) → Prop) (E : (Ω → ℝ) → F) : Prop :=
  ∀ ⦃f g : Ω → ℝ⦄, f ∈ X → g ∈ X → (pref f g ↔ E g ≤ E f)
@[simp, grind =] lemma representsExpectation_iff {F : Type*} [Preorder F] {X : Set (Ω → ℝ)}
    {pref : (Ω → ℝ) → (Ω → ℝ) → Prop} {E : (Ω → ℝ) → F} : RepresentsExpectation X pref E ↔
      (∀ ⦃f g : Ω → ℝ⦄, f ∈ X → g ∈ X → (pref f g ↔ E g ≤ E f)) := Iff.rfl
lemma RepresentsExpectation.mono {F : Type*} [Preorder F] {X₁ X₂ : Set (Ω → ℝ)}
    {pref : (Ω → ℝ) → (Ω → ℝ) → Prop} {E : (Ω → ℝ) → F}
    (h : RepresentsExpectation X₂ pref E) (hX : X₁ ⊆ X₂) : RepresentsExpectation X₁ pref E :=
  fun _ _ hf hg ↦ h (hX hf) (hX hg)
lemma RepresentsExpectation.indif_iff {F : Type*} [PartialOrder F] {X : Set (Ω → ℝ)}
    {pref : (Ω → ℝ) → (Ω → ℝ) → Prop} {E : (Ω → ℝ) → F} (h : RepresentsExpectation X pref E)
    {f g : Ω → ℝ} (hf : f ∈ X) (hg : g ∈ X) : indif pref f g ↔ E f = E g :=
  ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm ((h hg hf).mp h₂) ((h hf hg).mp h₁),
   fun heq ↦ ⟨(h hf hg).mpr heq.symm.le, (h hg hf).mpr heq.le⟩⟩
lemma RepresentsExpectation.strictPref_iff {F : Type*} [Preorder F] {X : Set (Ω → ℝ)}
    {pref : (Ω → ℝ) → (Ω → ℝ) → Prop} {E : (Ω → ℝ) → F} (h : RepresentsExpectation X pref E)
    {f g : Ω → ℝ} (hf : f ∈ X) (hg : g ∈ X) : strictPref pref f g ↔ E g < E f :=
  ⟨fun ⟨h₁, h₂⟩ ↦ lt_of_le_not_ge ((h hf hg).mp h₁) (fun hge ↦ h₂ ((h hg hf).mpr hge)),
   fun hlt ↦ ⟨(h hf hg).mpr hlt.le, fun hgf ↦ not_le_of_gt hlt ((h hg hf).mp hgf)⟩⟩
theorem RepresentsExpectation.isWeakOrderOn {F : Type*} [LinearOrder F] {X : Set (Ω → ℝ)}
    {pref : (Ω → ℝ) → (Ω → ℝ) → Prop} {E : (Ω → ℝ) → F}
    (h : RepresentsExpectation X pref E) : IsWeakOrderOn X pref := by
  rw [isWeakOrderOn_iff, isCompleteOn_iff, isPreorderOn_iff]
  refine ⟨fun f hf g hg ↦ ?_, ⟨fun f hf ↦ (h hf hf).mpr le_rfl,
    fun f hf g hg k hk hfg hgk ↦ (h hf hk).mpr (((h hg hk).mp hgk).trans ((h hf hg).mp hfg))⟩⟩
  rw [h hf hg, h hg hf]; exact le_total (E g) (E f)
end ComparativeExpectationSystems

section ComparativePrevisionSystems
variable {Ω : Type*}
/-- A comparative prevision system is a comparative expectation system $(X, \succsim)$ such that
every gamble in $X$ is bounded, $\succsim$ is complete on $X$, and every $f \in X$ is indifferent
to some constant gamble $\mathbf{p} \in X$. -/
def IsComparativePrevisionSystem (X : Set (Ω → ℝ)) (pref : (Ω → ℝ) → (Ω → ℝ) → Prop) : Prop :=
  (∀ f ∈ X, IsBoundedGamble f) ∧ IsCompleteOn X pref ∧
    (∀ f ∈ X, ∃ p : ℝ, constGamble p ∈ X ∧ indif pref f (constGamble p))
@[simp, grind =] lemma isComparativePrevisionSystem_iff {X : Set (Ω → ℝ)}
    {pref : (Ω → ℝ) → (Ω → ℝ) → Prop} : IsComparativePrevisionSystem X pref ↔
      (∀ f ∈ X, IsBoundedGamble f) ∧ IsCompleteOn X pref ∧
        (∀ f ∈ X, ∃ p : ℝ, constGamble p ∈ X ∧ indif pref f (constGamble p)) := Iff.rfl
lemma IsComparativePrevisionSystem.isBoundedGamble {X : Set (Ω → ℝ)}
    {pref : (Ω → ℝ) → (Ω → ℝ) → Prop} (h : IsComparativePrevisionSystem X pref)
    {f : Ω → ℝ} (hf : f ∈ X) : IsBoundedGamble f := h.1 f hf
lemma IsComparativePrevisionSystem.isCompleteOn {X : Set (Ω → ℝ)}
    {pref : (Ω → ℝ) → (Ω → ℝ) → Prop} (h : IsComparativePrevisionSystem X pref) :
    IsCompleteOn X pref := h.2.1
lemma IsComparativePrevisionSystem.exists_constGamble_indif {X : Set (Ω → ℝ)}
    {pref : (Ω → ℝ) → (Ω → ℝ) → Prop} (h : IsComparativePrevisionSystem X pref)
    {f : Ω → ℝ} (hf : f ∈ X) : ∃ p : ℝ, constGamble p ∈ X ∧ indif pref f (constGamble p) :=
  h.2.2 f hf
lemma IsComparativePrevisionSystem.refl {X : Set (Ω → ℝ)}
    {pref : (Ω → ℝ) → (Ω → ℝ) → Prop} (h : IsComparativePrevisionSystem X pref)
    {f : Ω → ℝ} (hf : f ∈ X) : pref f f := h.isCompleteOn.refl hf
end ComparativePrevisionSystems

section Coherence
variable {Ω : Type*}
/-- $(X, \succsim)$ is $\mathbb{K}$-linear $\rho$-coherent when no positive $n \in \mathbb{N}$,
gambles $f_1, \dots, f_n, g_1, \dots, g_n \in X$, and positive scalars
$c_1, \dots, c_n \in \mathbb{K}$ satisfy $f_i \succsim g_i$ for all $i$,
$\sum c_i f_i \le \sum c_i g_i$, and either $g_k \not\succsim f_k$ for some $k$ or
$(\sum c_i g_i) \,\rho\, (\sum c_i f_i)$. -/
def IsKLinearRhoCoherent (K : Subfield ℝ) (X : Set (Ω → ℝ))
    (pref rho : (Ω → ℝ) → (Ω → ℝ) → Prop) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (f g : Fin n → Ω → ℝ) (c : Fin n → ℝ),
    (∀ i, f i ∈ X) → (∀ i, g i ∈ X) → (∀ i, c i ∈ K ∧ 0 < c i) →
    ¬ ((∀ i, pref (f i) (g i)) ∧ gambleLe (∑ i, c i • f i) (∑ i, c i • g i) ∧
      ((∃ k, ¬ pref (g k) (f k)) ∨ rho (∑ i, c i • g i) (∑ i, c i • f i)))
@[simp, grind =] lemma isKLinearRhoCoherent_iff {K : Subfield ℝ} {X : Set (Ω → ℝ)}
    {pref rho : (Ω → ℝ) → (Ω → ℝ) → Prop} : IsKLinearRhoCoherent K X pref rho ↔
      ∀ (n : ℕ), 0 < n → ∀ (f g : Fin n → Ω → ℝ) (c : Fin n → ℝ),
        (∀ i, f i ∈ X) → (∀ i, g i ∈ X) → (∀ i, c i ∈ K ∧ 0 < c i) →
        ¬ ((∀ i, pref (f i) (g i)) ∧ gambleLe (∑ i, c i • f i) (∑ i, c i • g i) ∧
          ((∃ k, ¬ pref (g k) (f k)) ∨ rho (∑ i, c i • g i) (∑ i, c i • f i))) := Iff.rfl
/-- $(X, \succsim)$ is $\rho$-coherent when it is $\mathbb{R}$-linear $\rho$-coherent. -/
def IsRhoCoherent (X : Set (Ω → ℝ)) (pref rho : (Ω → ℝ) → (Ω → ℝ) → Prop) : Prop :=
  IsKLinearRhoCoherent ⊤ X pref rho
lemma isRhoCoherent_def (X : Set (Ω → ℝ)) (pref rho : (Ω → ℝ) → (Ω → ℝ) → Prop) :
    IsRhoCoherent X pref rho = IsKLinearRhoCoherent ⊤ X pref rho := rfl
@[simp, grind =] lemma isRhoCoherent_iff {X : Set (Ω → ℝ)}
    {pref rho : (Ω → ℝ) → (Ω → ℝ) → Prop} : IsRhoCoherent X pref rho ↔
      ∀ (n : ℕ), 0 < n → ∀ (f g : Fin n → Ω → ℝ) (c : Fin n → ℝ),
        (∀ i, f i ∈ X) → (∀ i, g i ∈ X) → (∀ i, 0 < c i) →
        ¬ ((∀ i, pref (f i) (g i)) ∧ gambleLe (∑ i, c i • f i) (∑ i, c i • g i) ∧
          ((∃ k, ¬ pref (g k) (f k)) ∨ rho (∑ i, c i • g i) (∑ i, c i • f i))) := by
  simp [IsRhoCoherent, Subfield.mem_top]
/-- $(X, \succsim)$ is de Finetti coherent when it is $\gg$-coherent (with respect to uniform
dominance `gambleUnifGt`). -/
def IsDeFinettiCoherent (X : Set (Ω → ℝ)) (pref : (Ω → ℝ) → (Ω → ℝ) → Prop) : Prop :=
  IsRhoCoherent X pref gambleUnifGt
lemma isDeFinettiCoherent_def (X : Set (Ω → ℝ)) (pref : (Ω → ℝ) → (Ω → ℝ) → Prop) :
    IsDeFinettiCoherent X pref = IsRhoCoherent X pref gambleUnifGt := rfl
@[simp, grind =] lemma isDeFinettiCoherent_iff {X : Set (Ω → ℝ)}
    {pref : (Ω → ℝ) → (Ω → ℝ) → Prop} : IsDeFinettiCoherent X pref ↔
      ∀ (n : ℕ), 0 < n → ∀ (f g : Fin n → Ω → ℝ) (c : Fin n → ℝ),
        (∀ i, f i ∈ X) → (∀ i, g i ∈ X) → (∀ i, 0 < c i) →
        ¬ ((∀ i, pref (f i) (g i)) ∧ gambleLe (∑ i, c i • f i) (∑ i, c i • g i) ∧
          ((∃ k, ¬ pref (g k) (f k)) ∨ gambleUnifGt (∑ i, c i • g i) (∑ i, c i • f i))) := by
  simp [IsDeFinettiCoherent]

/-- $\mathbb{K}$-linear $\rho$-coherence is antitone in the scalar subfield $\mathbb{K}$. -/
theorem IsKLinearRhoCoherent.mono_subfield {K₁ K₂ : Subfield ℝ} {X : Set (Ω → ℝ)}
    {pref rho : (Ω → ℝ) → (Ω → ℝ) → Prop} (h : IsKLinearRhoCoherent K₂ X pref rho)
    (hK : K₁ ≤ K₂) : IsKLinearRhoCoherent K₁ X pref rho :=
  fun n hn f g c hf hg hc ↦ h n hn f g c hf hg fun i ↦ ⟨hK (hc i).1, (hc i).2⟩
/-- $\mathbb{K}$-linear $\rho$-coherence is antitone in the strict dominance relation $\rho$. -/
theorem IsKLinearRhoCoherent.mono_rel {K : Subfield ℝ} {X : Set (Ω → ℝ)}
    {pref rho₁ rho₂ : (Ω → ℝ) → (Ω → ℝ) → Prop} (h : IsKLinearRhoCoherent K X pref rho₂)
    (hrho : ∀ ⦃f g : Ω → ℝ⦄, rho₁ f g → rho₂ f g) : IsKLinearRhoCoherent K X pref rho₁ :=
  fun n hn f g c hf hg hc ⟨hp, hle, hd⟩ ↦
    h n hn f g c hf hg hc ⟨hp, hle, hd.elim Or.inl fun r ↦ Or.inr (hrho r)⟩
theorem IsKLinearRhoCoherent.mono_relRespects {K : Subfield ℝ} {X : Set (Ω → ℝ)}
    {pref rho₁ rho₂ : (Ω → ℝ) → (Ω → ℝ) → Prop} (h : IsKLinearRhoCoherent K X pref rho₂)
    (hrho : RelRespects Set.univ rho₂ rho₁) : IsKLinearRhoCoherent K X pref rho₁ :=
  h.mono_rel fun f g hfg ↦ hrho.relExtends.2.1 f (Set.mem_univ f) g (Set.mem_univ g) hfg
/-- $\mathbb{K}$-linear $\rho$-coherence is inherited by any system extended by a coherent one. -/
theorem IsKLinearRhoCoherent.mono_relExtends {K : Subfield ℝ} {X₁ X₂ : Set (Ω → ℝ)}
    {pref₁ pref₂ rho : (Ω → ℝ) → (Ω → ℝ) → Prop} (h : IsKLinearRhoCoherent K X₂ pref₂ rho)
    (hext : RelExtends X₁ pref₁ X₂ pref₂) : IsKLinearRhoCoherent K X₁ pref₁ rho :=
  fun n hn f g c hf hg hc ⟨hp, hle, hd⟩ ↦ h n hn f g c (fun i ↦ hext.1 (hf i))
    (fun i ↦ hext.1 (hg i)) hc ⟨fun i ↦ hext.2.1 _ (hf i) _ (hg i) (hp i), hle,
    hd.elim (fun ⟨k, hk⟩ ↦ Or.inl ⟨k, (hext.2.2 _ (hf k) _ (hg k) ((relAp_iff).mpr ⟨hp k, hk⟩)).2⟩)
      Or.inr⟩
/-- $\mathbb{K}$-linear $\rho$-coherence is inherited by subsets of the gamble domain. -/
theorem IsKLinearRhoCoherent.mono_domain {K : Subfield ℝ} {X₁ X₂ : Set (Ω → ℝ)}
    {pref rho : (Ω → ℝ) → (Ω → ℝ) → Prop} (h : IsKLinearRhoCoherent K X₂ pref rho)
    (hX : X₁ ⊆ X₂) : IsKLinearRhoCoherent K X₁ pref rho :=
  h.mono_relExtends ⟨hX, fun _ _ _ _ hp ↦ hp, fun _ _ _ _ hp ↦ hp⟩
theorem IsRhoCoherent.mono_rel {X : Set (Ω → ℝ)} {pref rho₁ rho₂ : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (h : IsRhoCoherent X pref rho₂) (hrho : ∀ ⦃f g : Ω → ℝ⦄, rho₁ f g → rho₂ f g) :
    IsRhoCoherent X pref rho₁ := IsKLinearRhoCoherent.mono_rel h hrho
theorem IsRhoCoherent.mono_relExtends {X₁ X₂ : Set (Ω → ℝ)}
    {pref₁ pref₂ rho : (Ω → ℝ) → (Ω → ℝ) → Prop} (h : IsRhoCoherent X₂ pref₂ rho)
    (hext : RelExtends X₁ pref₁ X₂ pref₂) : IsRhoCoherent X₁ pref₁ rho :=
  IsKLinearRhoCoherent.mono_relExtends h hext
theorem IsRhoCoherent.mono_domain {X₁ X₂ : Set (Ω → ℝ)} {pref rho : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (h : IsRhoCoherent X₂ pref rho) (hX : X₁ ⊆ X₂) : IsRhoCoherent X₁ pref rho :=
  IsKLinearRhoCoherent.mono_domain h hX
theorem IsDeFinettiCoherent.mono_relExtends {X₁ X₂ : Set (Ω → ℝ)}
    {pref₁ pref₂ : (Ω → ℝ) → (Ω → ℝ) → Prop} (h : IsDeFinettiCoherent X₂ pref₂)
    (hext : RelExtends X₁ pref₁ X₂ pref₂) : IsDeFinettiCoherent X₁ pref₁ :=
  IsRhoCoherent.mono_relExtends h hext
theorem IsDeFinettiCoherent.mono_domain {X₁ X₂ : Set (Ω → ℝ)} {pref : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (h : IsDeFinettiCoherent X₂ pref) (hX : X₁ ⊆ X₂) : IsDeFinettiCoherent X₁ pref :=
  IsRhoCoherent.mono_domain h hX
end Coherence

section DeFinettiPrevisionProperties
variable {Ω : Type*} {X : Set (Ω → ℝ)} {pref : (Ω → ℝ) → (Ω → ℝ) → Prop}

private lemma deFinetti_bet_two (hCoh : IsDeFinettiCoherent X pref)
    {f₀ f₁ g₀ g₁ : Ω → ℝ} (hf₀ : f₀ ∈ X) (hf₁ : f₁ ∈ X) (hg₀ : g₀ ∈ X) (hg₁ : g₁ ∈ X)
    (hp₀ : pref f₀ g₀) (hp₁ : pref f₁ g₁) (hgt : gambleUnifGt (g₀ + g₁) (f₀ + f₁)) : False :=
  (isDeFinettiCoherent_iff.mp hCoh) 2 (by omega) ![f₀, f₁] ![g₀, g₁] (fun _ ↦ 1)
    (fun i ↦ match i with | ⟨0, _⟩ => hf₀ | ⟨1, _⟩ => hf₁)
    (fun i ↦ match i with | ⟨0, _⟩ => hg₀ | ⟨1, _⟩ => hg₁) (fun _ ↦ zero_lt_one)
    ⟨fun i ↦ match i with | ⟨0, _⟩ => hp₀ | ⟨1, _⟩ => hp₁,
      by simpa [Fin.sum_univ_two] using hgt.gambleLe,
      Or.inr (by simpa [Fin.sum_univ_two] using hgt)⟩
private lemma deFinetti_bet_three (hCoh : IsDeFinettiCoherent X pref)
    {f₀ f₁ f₂ g₀ g₁ g₂ : Ω → ℝ} (hf₀ : f₀ ∈ X) (hf₁ : f₁ ∈ X) (hf₂ : f₂ ∈ X) (hg₀ : g₀ ∈ X)
    (hg₁ : g₁ ∈ X) (hg₂ : g₂ ∈ X) {c₀ c₁ c₂ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hp₀ : pref f₀ g₀) (hp₁ : pref f₁ g₁) (hp₂ : pref f₂ g₂)
    (hgt : gambleUnifGt (c₀ • g₀ + c₁ • g₁ + c₂ • g₂) (c₀ • f₀ + c₁ • f₁ + c₂ • f₂)) : False :=
  (isDeFinettiCoherent_iff.mp hCoh) 3 (by omega) ![f₀, f₁, f₂] ![g₀, g₁, g₂] ![c₀, c₁, c₂]
    (fun i ↦ match i with | ⟨0, _⟩ => hf₀ | ⟨1, _⟩ => hf₁ | ⟨2, _⟩ => hf₂)
    (fun i ↦ match i with | ⟨0, _⟩ => hg₀ | ⟨1, _⟩ => hg₁ | ⟨2, _⟩ => hg₂)
    (fun i ↦ match i with | ⟨0, _⟩ => hc₀ | ⟨1, _⟩ => hc₁ | ⟨2, _⟩ => hc₂)
    ⟨fun i ↦ match i with | ⟨0, _⟩ => hp₀ | ⟨1, _⟩ => hp₁ | ⟨2, _⟩ => hp₂,
      by simpa [Fin.sum_univ_three] using hgt.gambleLe,
      Or.inr (by simpa [Fin.sum_univ_three] using hgt)⟩
/-- In a de Finetti coherent comparative prevision system, each gamble in $X$ has a unique
indifference price $p \in \mathbb{R}$ with $\mathbf{p} \in X$. -/
theorem existsUnique_constGamble_indif
    (hCPS : IsComparativePrevisionSystem X pref) (hCoh : IsDeFinettiCoherent X pref)
    {f : Ω → ℝ} (hf : f ∈ X) : ∃! p : ℝ, constGamble p ∈ X ∧ indif pref f (constGamble p) := by
  obtain ⟨p, hpX, hp⟩ := hCPS.exists_constGamble_indif hf
  refine ⟨p, ⟨hpX, hp⟩, fun q ⟨hqX, hq⟩ ↦ ?_⟩
  have hle : ∀ a b : ℝ, constGamble a ∈ X → indif pref f (constGamble a) →
      constGamble b ∈ X → indif pref f (constGamble b) → b ≤ a := fun a b haX ha hbX hb ↦ by
    by_contra! hab
    exact deFinetti_bet_two hCoh haX hf hf hbX ha.2 hb.1
      ((gambleUnifGt_def _ _).mpr ⟨b - a, sub_pos.mpr hab, fun ω ↦ by simp; linarith⟩)
  exact le_antisymm (hle p q hpX hp hqX hq) (hle q p hqX hq hpX hp)
/-- The de Finetti fair price $\mathbb{P}(f)$ of a gamble $f \in X$: the unique $p \in \mathbb{R}$
with $\mathbf{p} \in X$ and $f \sim \mathbf{p}$, defaulting to `0` outside that condition. -/
noncomputable def deFinettiPrice (X : Set (Ω → ℝ)) (pref : (Ω → ℝ) → (Ω → ℝ) → Prop)
    (f : Ω → ℝ) : ℝ := by
  classical
  exact if h : ∃ p : ℝ, constGamble p ∈ X ∧ indif pref f (constGamble p)
    then Classical.choose h else 0
lemma deFinettiPrice_def (X : Set (Ω → ℝ)) (pref : (Ω → ℝ) → (Ω → ℝ) → Prop) (f : Ω → ℝ) :
    deFinettiPrice X pref f = by
      classical
      exact if h : ∃ p : ℝ, constGamble p ∈ X ∧ indif pref f (constGamble p)
        then Classical.choose h else 0 := rfl
/-- Defining specification of `deFinettiPrice`: for any $f \in X$, $\mathbf{P(f)} \in X$ and
$f \sim \mathbf{P(f)}$. -/
theorem deFinettiPrice_spec (hCPS : IsComparativePrevisionSystem X pref) {f : Ω → ℝ} (hf : f ∈ X) :
    constGamble (deFinettiPrice X pref f) ∈ X ∧
      indif pref f (constGamble (deFinettiPrice X pref f)) := by
  classical
  have hex := hCPS.exists_constGamble_indif hf; simp only [deFinettiPrice_def]; split_ifs
  exact Classical.choose_spec hex
/-- Uniqueness characterization of `deFinettiPrice`. -/
theorem deFinettiPrice_eq (hCPS : IsComparativePrevisionSystem X pref)
    (hCoh : IsDeFinettiCoherent X pref) {f : Ω → ℝ} (hf : f ∈ X) {p : ℝ}
    (hpX : constGamble p ∈ X) (hind : indif pref f (constGamble p)) :
    deFinettiPrice X pref f = p := by
  obtain ⟨_, _, huniq⟩ := existsUnique_constGamble_indif hCPS hCoh hf
  exact (huniq _ (deFinettiPrice_spec hCPS hf)).trans (huniq p ⟨hpX, hind⟩).symm
/-- Every constant gamble $\mathbf{p} \in X$ has de Finetti price $p$. -/
theorem deFinettiPrice_constGamble (hCPS : IsComparativePrevisionSystem X pref)
    (hCoh : IsDeFinettiCoherent X pref) {p : ℝ} (hpX : constGamble p ∈ X) :
    deFinettiPrice X pref (constGamble p) = p :=
  deFinettiPrice_eq hCPS hCoh hpX hpX ⟨hCPS.refl hpX, hCPS.refl hpX⟩
/-- The de Finetti price function represents the preference relation on $X$:
$f \succsim g \iff \mathbb{P}(g) \le \mathbb{P}(f)$. -/
theorem deFinettiPrice_represents (hCPS : IsComparativePrevisionSystem X pref)
    (hCoh : IsDeFinettiCoherent X pref) : RepresentsExpectation X pref (deFinettiPrice X pref) := by
  intro f g hf hg; obtain ⟨hpX, hp⟩ := deFinettiPrice_spec hCPS hf
  obtain ⟨hqX, hq⟩ := deFinettiPrice_spec hCPS hg
  set p := deFinettiPrice X pref f; set q := deFinettiPrice X pref g
  refine ⟨fun hfg ↦ ?_, fun hle ↦ ?_⟩
  · by_contra! hlt
    exact deFinetti_bet_three hCoh hpX hf hg hf hg hqX zero_lt_one zero_lt_one zero_lt_one
      hp.2 hfg hq.1 ((gambleUnifGt_def _ _).mpr ⟨q - p, sub_pos.mpr hlt, fun ω ↦ by simp; linarith⟩)
  · rcases hCPS.isCompleteOn f hf g hg with hfg | hgf
    · exact hfg
    · by_contra hnot; rcases lt_or_eq_of_le hle with hlt | heq
      · have hpq : p ≤ q := by
          by_contra! hqp
          exact deFinetti_bet_three hCoh hqX hg hf hg hf hpX zero_lt_one zero_lt_one zero_lt_one
            hq.2 hgf hp.1
            ((gambleUnifGt_def _ _).mpr ⟨p - q, sub_pos.mpr hqp, fun ω ↦ by simp; linarith⟩)
        linarith
      · refine (isDeFinettiCoherent_iff.mp hCoh) 3 (by omega)
          ![f, constGamble q, g] ![constGamble p, g, f] (fun _ ↦ 1)
          (fun i ↦ match i with | ⟨0, _⟩ => hf | ⟨1, _⟩ => hqX | ⟨2, _⟩ => hg)
          (fun i ↦ match i with | ⟨0, _⟩ => hpX | ⟨1, _⟩ => hg | ⟨2, _⟩ => hf) (fun _ ↦ zero_lt_one)
          ⟨fun i ↦ match i with | ⟨0, _⟩ => hp.1 | ⟨1, _⟩ => hq.2 | ⟨2, _⟩ => hgf,
            fun ω ↦ by simp [Fin.sum_univ_three]; linarith, Or.inl ⟨2, by simpa using hnot⟩⟩
/-- A de Finetti coherent comparative prevision system on $X$ is a weak order on $X$. -/
theorem IsComparativePrevisionSystem.isWeakOrderOn_of_isDeFinettiCoherent
    (hCPS : IsComparativePrevisionSystem X pref) (hCoh : IsDeFinettiCoherent X pref) :
    IsWeakOrderOn X pref := (deFinettiPrice_represents hCPS hCoh).isWeakOrderOn
/-- Normalization (P1): $\mathbb{P}(\mathbf{1}) = 1$ whenever $\mathbf{1} \in X$. -/
theorem deFinettiPrice_one (hCPS : IsComparativePrevisionSystem X pref)
    (hCoh : IsDeFinettiCoherent X pref) (h1 : constGamble (Ω := Ω) 1 ∈ X) :
    deFinettiPrice X pref (constGamble 1) = 1 := deFinettiPrice_constGamble hCPS hCoh h1
private lemma exists_deFinetti_signed_term (hCPS : IsComparativePrevisionSystem X pref)
    {u : Ω → ℝ} (hu : u ∈ X) (a : ℝ) :
    ∃ f' g' : Ω → ℝ, ∃ c' : ℝ, f' ∈ X ∧ g' ∈ X ∧ 0 < c' ∧ pref f' g' ∧
      c' • (g' - f') = a • (u - constGamble (deFinettiPrice X pref u)) := by
  obtain ⟨hpX, hp⟩ := deFinettiPrice_spec hCPS hu; rcases lt_trichotomy a 0 with ha | rfl | ha
  · refine ⟨u, constGamble (deFinettiPrice X pref u), -a, hu, hpX, neg_pos.mpr ha, hp.1, ?_⟩
    ext ω; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, constGamble_apply]; ring
  · exact ⟨u, u, 1, hu, hu, zero_lt_one, hCPS.refl hu, by simp⟩
  · exact ⟨constGamble (deFinettiPrice X pref u), u, a, hpX, hu, ha, hp.2, rfl⟩
/-- Finite linearity (P2): $\mathbb{P}(rf + sg) = r\mathbb{P}(f) + s\mathbb{P}(g)$ whenever
$f, g, rf + sg \in X$. -/
theorem deFinettiPrice_linear (hCPS : IsComparativePrevisionSystem X pref)
    (hCoh : IsDeFinettiCoherent X pref) (r s : ℝ) {f g : Ω → ℝ} (hf : f ∈ X) (hg : g ∈ X)
    (hcomb : r • f + s • g ∈ X) : deFinettiPrice X pref (r • f + s • g) =
      r * deFinettiPrice X pref f + s * deFinettiPrice X pref g := by
  set h := r • f + s • g; obtain ⟨hpX, hp⟩ := deFinettiPrice_spec hCPS hcomb
  have hside : ∀ {a₁ a₂ : Ω → ℝ}, a₁ ∈ X → a₂ ∈ X → pref a₁ a₂ → ∀ (r' s' c' : ℝ), 0 < c' →
      (∀ ω, a₂ ω - a₁ ω + r' * (f ω - deFinettiPrice X pref f) +
        s' * (g ω - deFinettiPrice X pref g) = c') → False := by
    intro a₁ a₂ ha₁ ha₂ hpa r' s' c' hc' heq
    obtain ⟨f₁, g₁, c₁, hf₁, hg₁, hc₁, hp₁, heq₁⟩ := exists_deFinetti_signed_term hCPS hf r'
    obtain ⟨f₂, g₂, c₂, hf₂, hg₂, hc₂, hp₂, heq₂⟩ := exists_deFinetti_signed_term hCPS hg s'
    refine deFinetti_bet_three hCoh ha₁ hf₁ hf₂ ha₂ hg₁ hg₂ zero_lt_one hc₁ hc₂ hpa hp₁ hp₂
      ((gambleUnifGt_def _ _).mpr ⟨c', hc', fun ω ↦ ?_⟩)
    have h₁ := congrFun heq₁ ω; have h₂ := congrFun heq₂ ω
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, constGamble_apply] at h₁ h₂ ⊢
    linarith [heq ω]
  exact le_antisymm (le_of_not_gt fun hlt ↦ hside hcomb hpX hp.1 r s _ (sub_pos.mpr hlt)
      fun ω ↦ by simp [h, constGamble_apply]; ring)
    (le_of_not_gt fun hlt ↦ hside hpX hcomb hp.2 (-r) (-s) _ (sub_pos.mpr hlt)
      fun ω ↦ by simp [h, constGamble_apply]; ring)
/-- Strict monotonicity under uniform dominance (P3): $f \gg g \implies
\mathbb{P}(f) > \mathbb{P}(g)$ for $f, g \in X$. -/
theorem deFinettiPrice_gambleUnifGt (hCPS : IsComparativePrevisionSystem X pref)
    (hCoh : IsDeFinettiCoherent X pref) {f g : Ω → ℝ} (hf : f ∈ X) (hg : g ∈ X)
    (hgt : gambleUnifGt f g) : deFinettiPrice X pref g < deFinettiPrice X pref f := by
  obtain ⟨hpX, hp⟩ := deFinettiPrice_spec hCPS hf; obtain ⟨hqX, hq⟩ := deFinettiPrice_spec hCPS hg
  obtain ⟨ε, hε, hle⟩ := (gambleUnifGt_def f g).mp hgt; by_contra! hleP
  exact deFinetti_bet_two hCoh hpX hg hf hqX hp.2 hq.1 ((gambleUnifGt_def _ _).mpr
    ⟨ε, hε, fun ω ↦ by simp only [Pi.add_apply, constGamble_apply]; linarith [hle ω]⟩)
/-- Monotonicity under statewise dominance: $g \le f \implies \mathbb{P}(g) \le \mathbb{P}(f)$. -/
theorem deFinettiPrice_gambleLe (hCPS : IsComparativePrevisionSystem X pref)
    (hCoh : IsDeFinettiCoherent X pref) {f g : Ω → ℝ} (hf : f ∈ X) (hg : g ∈ X)
    (hle : gambleLe g f) : deFinettiPrice X pref g ≤ deFinettiPrice X pref f := by
  obtain ⟨hpX, hp⟩ := deFinettiPrice_spec hCPS hf; obtain ⟨hqX, hq⟩ := deFinettiPrice_spec hCPS hg
  by_contra! hlt; exact deFinetti_bet_two hCoh hpX hg hf hqX hp.2 hq.1 ((gambleUnifGt_def _ _).mpr
    ⟨_, sub_pos.mpr hlt, fun ω ↦ by simp only [Pi.add_apply, constGamble_apply]; linarith [hle ω]⟩)
/-- Nonnegativity on indicator gambles when $\mathbf{0} \in X$. -/
theorem deFinettiPrice_indicatorGamble_nonneg
    (hCPS : IsComparativePrevisionSystem X pref) (hCoh : IsDeFinettiCoherent X pref)
    (h0 : constGamble (Ω := Ω) 0 ∈ X) {E : Set Ω} (hE : indicatorGamble E ∈ X) :
    0 ≤ deFinettiPrice X pref (indicatorGamble E) := by
  have hle := deFinettiPrice_gambleLe hCPS hCoh hE h0 (gambleLe_constGamble_zero_indicatorGamble E)
  rwa [deFinettiPrice_constGamble hCPS hCoh h0] at hle
/-- Unit upper bound on indicator gambles when $\mathbf{1} \in X$. -/
theorem deFinettiPrice_indicatorGamble_le_one
    (hCPS : IsComparativePrevisionSystem X pref) (hCoh : IsDeFinettiCoherent X pref)
    (h1 : constGamble (Ω := Ω) 1 ∈ X) {E : Set Ω} (hE : indicatorGamble E ∈ X) :
    deFinettiPrice X pref (indicatorGamble E) ≤ 1 := by
  have hle := deFinettiPrice_gambleLe hCPS hCoh h1 hE (gambleLe_indicatorGamble_constGamble_one E)
  rwa [deFinettiPrice_constGamble hCPS hCoh h1] at hle
/-- Finite additivity of `deFinettiPrice` on disjoint events whose indicators lie in $X$. -/
theorem deFinettiPrice_indicatorGamble_union
    (hCPS : IsComparativePrevisionSystem X pref) (hCoh : IsDeFinettiCoherent X pref)
    {E F : Set Ω} (hEF : Disjoint E F) (hE : indicatorGamble E ∈ X)
    (hF : indicatorGamble F ∈ X) (hEFX : indicatorGamble (E ∪ F) ∈ X) :
    deFinettiPrice X pref (indicatorGamble (E ∪ F)) =
      deFinettiPrice X pref (indicatorGamble E) + deFinettiPrice X pref (indicatorGamble F) := by
  have hsum : indicatorGamble (E ∪ F) =
      (1 : ℝ) • indicatorGamble E + (1 : ℝ) • indicatorGamble F := by
    ext ω; by_cases hωE : ω ∈ E <;> by_cases hωF : ω ∈ F
    · exact absurd hωF (Set.disjoint_left.mp hEF hωE)
    all_goals simp [hωE, hωF]
  rw [hsum] at hEFX ⊢; simpa only [one_mul] using deFinettiPrice_linear hCPS hCoh 1 1 hE hF hEFX
end DeFinettiPrevisionProperties

section FieldExpectations
variable {Ω : Type*}

/-- Any `ℝ`-algebra structure on a linearly ordered field makes `algebraMap ℝ F` strictly
monotone automatically. -/
theorem algebraMap_strictMono_of_orderedField (F : Type*)
    [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Algebra ℝ F] :
    StrictMono (algebraMap ℝ F) :=
  (ringHom_monotone (fun _ ↦ Real.isSquare_iff.mpr)
    (algebraMap ℝ F)).strictMono_of_injective (algebraMap ℝ F).injective

/-- An $\mathbb{F}$-valued expectation on $X$ (for a totally ordered field extension
$\mathbb{F}$ of $\mathbb{R}$) satisfies normalization $\mathbb{E}(\mathbf{1}) = 1$, finite
$\mathbb{R}$-linearity on $X$, and monotonicity with respect to statewise dominance. -/
def IsFieldExpectation (F : Type*) [Field F] [LinearOrder F]
    [Algebra ℝ F] (X : Set (Ω → ℝ)) (E : (Ω → ℝ) → F) : Prop :=
  (constGamble 1 ∈ X → E (constGamble 1) = 1) ∧
  (∀ r s : ℝ, ∀ f ∈ X, ∀ g ∈ X, r • f + s • g ∈ X →
    E (r • f + s • g) = algebraMap ℝ F r * E f + algebraMap ℝ F s * E g) ∧
  (∀ f ∈ X, ∀ g ∈ X, gambleLe g f → E g ≤ E f)
@[simp, grind =] lemma isFieldExpectation_iff {F : Type*} [Field F] [LinearOrder F]
    [Algebra ℝ F] {X : Set (Ω → ℝ)} {E : (Ω → ℝ) → F} :
    IsFieldExpectation F X E ↔ ((constGamble 1 ∈ X → E (constGamble 1) = 1) ∧
      (∀ r s : ℝ, ∀ f ∈ X, ∀ g ∈ X, r • f + s • g ∈ X →
        E (r • f + s • g) = algebraMap ℝ F r * E f + algebraMap ℝ F s * E g) ∧
      (∀ f ∈ X, ∀ g ∈ X, gambleLe g f → E g ≤ E f)) := Iff.rfl

/-- An expectation functional $E : (\Omega \to \mathbb{R}) \to \mathbb{F}$ is $\rho$-increasing
on $X$ when $f \,\rho\, g \implies E(g) < E(f)$ for all $f, g \in X$. -/
def IsRhoIncreasing (F : Type*) [Preorder F] (X : Set (Ω → ℝ))
    (rho : (Ω → ℝ) → (Ω → ℝ) → Prop) (E : (Ω → ℝ) → F) : Prop :=
  ∀ ⦃f g : Ω → ℝ⦄, f ∈ X → g ∈ X → rho f g → E g < E f
@[simp, grind =] lemma isRhoIncreasing_iff {F : Type*} [Preorder F] {X : Set (Ω → ℝ)}
    {rho : (Ω → ℝ) → (Ω → ℝ) → Prop} {E : (Ω → ℝ) → F} : IsRhoIncreasing F X rho E ↔
      (∀ ⦃f g : Ω → ℝ⦄, f ∈ X → g ∈ X → rho f g → E g < E f) := Iff.rfl
lemma IsRhoIncreasing.mono_domain {F : Type*} [Preorder F] {X₁ X₂ : Set (Ω → ℝ)}
    {rho : (Ω → ℝ) → (Ω → ℝ) → Prop} {E : (Ω → ℝ) → F} (h : IsRhoIncreasing F X₂ rho E)
    (hX : X₁ ⊆ X₂) : IsRhoIncreasing F X₁ rho E := fun _ _ hf hg hfg ↦ h (hX hf) (hX hg) hfg
lemma IsRhoIncreasing.mono_rel {F : Type*} [Preorder F] {X : Set (Ω → ℝ)}
    {rho₁ rho₂ : (Ω → ℝ) → (Ω → ℝ) → Prop} {E : (Ω → ℝ) → F} (h : IsRhoIncreasing F X rho₂ E)
    (hrho : ∀ ⦃f g : Ω → ℝ⦄, rho₁ f g → rho₂ f g) : IsRhoIncreasing F X rho₁ E :=
  fun _ _ hf hg hfg ↦ h hf hg (hrho hfg)
section FieldExpectationHelpers
variable {F : Type*} [Field F] [LinearOrder F] [Algebra ℝ F]
  {X X₁ X₂ : Set (Ω → ℝ)} {E : (Ω → ℝ) → F}
lemma IsFieldExpectation.map_one (hE : IsFieldExpectation F X E)
    (h1 : constGamble (Ω := Ω) 1 ∈ X) : E (constGamble 1) = 1 := hE.1 h1
lemma IsFieldExpectation.map_linearComb (hE : IsFieldExpectation F X E) (r s : ℝ) {f g : Ω → ℝ}
    (hf : f ∈ X) (hg : g ∈ X) (hcomb : r • f + s • g ∈ X) :
    E (r • f + s • g) = algebraMap ℝ F r * E f + algebraMap ℝ F s * E g :=
  hE.2.1 r s f hf g hg hcomb
lemma IsFieldExpectation.mono_gambleLe (hE : IsFieldExpectation F X E) {f g : Ω → ℝ}
    (hf : f ∈ X) (hg : g ∈ X) (hle : gambleLe g f) : E g ≤ E f := hE.2.2 f hf g hg hle
lemma IsFieldExpectation.mono_domain (hE : IsFieldExpectation F X₂ E) (hX : X₁ ⊆ X₂) :
    IsFieldExpectation F X₁ E :=
  ⟨fun h1 ↦ hE.1 (hX h1), fun r s _ hf _ hg hcomb ↦ hE.2.1 r s _ (hX hf) _ (hX hg) (hX hcomb),
    fun _ hf _ hg hle ↦ hE.2.2 _ (hX hf) _ (hX hg) hle⟩
lemma IsFieldExpectation.map_zero (hE : IsFieldExpectation F X E) (h0 : (0 : Ω → ℝ) ∈ X) :
    E 0 = 0 := by simpa using hE.map_linearComb 0 0 h0 h0 (by simpa using h0)
lemma IsFieldExpectation.map_add (hE : IsFieldExpectation F X E) {f g : Ω → ℝ} (hf : f ∈ X)
    (hg : g ∈ X) (hfg : f + g ∈ X) : E (f + g) = E f + E g := by
  simpa using hE.map_linearComb 1 1 hf hg (by simpa using hfg)
lemma IsFieldExpectation.map_smul (hE : IsFieldExpectation F X E) (r : ℝ) {f : Ω → ℝ}
    (hf : f ∈ X) (hrf : r • f ∈ X) : E (r • f) = algebraMap ℝ F r * E f := by
  simpa using hE.map_linearComb r 0 hf hf (by simpa using hrf)
lemma IsFieldExpectation.map_constGamble (hE : IsFieldExpectation F X E)
    (h1 : constGamble (Ω := Ω) 1 ∈ X) {c : ℝ} (hc : constGamble (Ω := Ω) c ∈ X) :
    E (constGamble c) = algebraMap ℝ F c := by
  have hsmul : constGamble (Ω := Ω) c = c • constGamble 1 := by ext ω; simp
  rw [hsmul] at hc ⊢; rw [hE.map_smul c h1 hc, hE.map_one h1, mul_one]
section Submodule
variable {L : Submodule ℝ (Ω → ℝ)}
lemma IsFieldExpectation.map_zero_of_submodule
    (hE : IsFieldExpectation F (L : Set (Ω → ℝ)) E) : E 0 = 0 := hE.map_zero L.zero_mem
lemma IsFieldExpectation.map_constGamble_of_submodule
    (hE : IsFieldExpectation F (L : Set (Ω → ℝ)) E)
    (hconst : ∀ c : ℝ, constGamble (Ω := Ω) c ∈ L) (c : ℝ) :
    E (constGamble c) = algebraMap ℝ F c := hE.map_constGamble (hconst 1) (hconst c)
lemma IsFieldExpectation.map_finset_sum_smul_of_submodule
    (hE : IsFieldExpectation F (L : Set (Ω → ℝ)) E) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, f i ∈ L) :
    E (∑ i ∈ s, c i • f i) = ∑ i ∈ s, algebraMap ℝ F (c i) * E (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hE.map_zero_of_submodule]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]; have hfi := hf i (Finset.mem_insert_self i s)
    have hrest : (∑ j ∈ s, c j • f j) ∈ L :=
      L.sum_mem fun j hj ↦ L.smul_mem (c j) (hf j (Finset.mem_insert_of_mem hj))
    have h1 : c i • f i + ∑ j ∈ s, c j • f j = c i • f i + (1 : ℝ) • ∑ j ∈ s, c j • f j := by simp
    rw [h1, hE.map_linearComb (c i) 1 hfi hrest
      (by simpa using L.add_mem (L.smul_mem (c i) hfi) hrest)]
    simp [ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]
lemma IsFieldExpectation.map_sum_smul_of_submodule
    (hE : IsFieldExpectation F (L : Set (Ω → ℝ)) E) {n : ℕ} (c : Fin n → ℝ) (f : Fin n → Ω → ℝ)
    (hf : ∀ i, f i ∈ L) : E (∑ i, c i • f i) = ∑ i, algebraMap ℝ F (c i) * E (f i) :=
  hE.map_finset_sum_smul_of_submodule Finset.univ c f fun i _ ↦ hf i
lemma IsFieldExpectation.isRhoIncreasing_gambleUnifGt_of_submodule [IsStrictOrderedRing F]
    (hE : IsFieldExpectation F (L : Set (Ω → ℝ)) E) (hconst : ∀ c : ℝ, constGamble (Ω := Ω) c ∈ L) :
    IsRhoIncreasing F (L : Set (Ω → ℝ)) gambleUnifGt E := by
  intro f g hf hg hgt; obtain ⟨c, hc, hle⟩ := (gambleUnifGt_def f g).mp hgt
  have hgc : g + constGamble c ∈ L := L.add_mem hg (hconst c)
  have hE_le := hE.mono_gambleLe hf hgc fun ω ↦ hle ω
  rw [hE.map_add hg (hconst c) hgc, hE.map_constGamble_of_submodule hconst c] at hE_le
  have hcF : 0 < algebraMap ℝ F c := by
    simpa only [(algebraMap ℝ F).map_zero] using algebraMap_strictMono_of_orderedField F hc
  linarith
end Submodule
end FieldExpectationHelpers
end FieldExpectations

section LinearSpaceCharacterization
variable {Ω : Type*}
/-- The de Finetti price function on a coherent comparative prevision system is an
$\mathbb{R}$-valued expectation. -/
theorem isFieldExpectation_real_deFinettiPrice {X : Set (Ω → ℝ)}
    {pref : (Ω → ℝ) → (Ω → ℝ) → Prop} (hCPS : IsComparativePrevisionSystem X pref)
    (hCoh : IsDeFinettiCoherent X pref) : IsFieldExpectation ℝ X (deFinettiPrice X pref) :=
  ⟨deFinettiPrice_one hCPS hCoh,
   fun r s _ hf _ hg hcomb ↦ by simpa using deFinettiPrice_linear hCPS hCoh r s hf hg hcomb,
   fun _ hf _ hg hle ↦ deFinettiPrice_gambleLe hCPS hCoh hf hg hle⟩
/-- On a linear space $L$ containing all constant gambles, an $\mathbb{R}$-valued functional $E$
is a `IsFieldExpectation ℝ L E` iff it satisfies P1, P2, and P3. -/
theorem isFieldExpectation_real_iff_p123 {L : Submodule ℝ (Ω → ℝ)}
    (hconst : ∀ c : ℝ, constGamble (Ω := Ω) c ∈ L) (E : (Ω → ℝ) → ℝ) :
    IsFieldExpectation ℝ (L : Set (Ω → ℝ)) E ↔ E (constGamble 1) = 1 ∧
      (∀ r s : ℝ, ∀ f ∈ L, ∀ g ∈ L, E (r • f + s • g) = r * E f + s * E g) ∧
      IsRhoIncreasing ℝ (L : Set (Ω → ℝ)) gambleUnifGt E := by
  refine ⟨fun hE ↦ ⟨hE.map_one (hconst 1), fun r s f hf g hg ↦ by
      simpa using hE.map_linearComb r s hf hg (L.add_mem (L.smul_mem r hf) (L.smul_mem s hg)),
    hE.isRhoIncreasing_gambleUnifGt_of_submodule hconst⟩, fun ⟨h1, hlin, hinc⟩ ↦
    ⟨fun _ ↦ h1, fun r s f hf g hg _ ↦ by simpa using hlin r s f hf g hg, fun f hf g hg hle ↦
      le_of_forall_pos_lt_add fun ε hε ↦ by
        have hlt := hinc (L.add_mem hf (hconst ε)) hg ((gambleUnifGt_def _ _).mpr
          ⟨ε, hε, fun ω ↦ by simp only [Pi.add_apply, constGamble_apply]; linarith [hle ω]⟩)
        have hce : E (constGamble ε) = ε := by
          have hs : constGamble (Ω := Ω) ε = ε • constGamble 1 + (0 : ℝ) • constGamble 1 := by
            ext ω; simp [constGamble_apply, smul_eq_mul]
          rw [hs, hlin ε 0 (constGamble 1) (hconst 1) (constGamble 1) (hconst 1), h1]; ring
        have hadd := hlin 1 1 f hf (constGamble ε) (hconst ε)
        simp only [one_smul, one_mul, hce] at hadd; linarith⟩⟩
/-- Linear-space characterization of de Finetti coherence: if $L$ is a linear space containing all
constant gambles and $(L, \succsim)$ is a comparative prevision system, then $(L, \succsim)$ is
de Finetti coherent iff its price function is a real-valued expectation representing $\succsim$. -/
theorem isDeFinettiCoherent_iff_isFieldExpectation_represents
    {L : Submodule ℝ (Ω → ℝ)} (hconst : ∀ c : ℝ, constGamble (Ω := Ω) c ∈ L)
    {pref : (Ω → ℝ) → (Ω → ℝ) → Prop} (hCPS : IsComparativePrevisionSystem (L : Set (Ω → ℝ)) pref) :
    IsDeFinettiCoherent (L : Set (Ω → ℝ)) pref ↔
      IsFieldExpectation ℝ (L : Set (Ω → ℝ)) (deFinettiPrice (L : Set (Ω → ℝ)) pref) ∧
      RepresentsExpectation (L : Set (Ω → ℝ)) pref (deFinettiPrice (L : Set (Ω → ℝ)) pref) := by
  refine ⟨fun hCoh ↦ ⟨isFieldExpectation_real_deFinettiPrice hCPS hCoh,
    deFinettiPrice_represents hCPS hCoh⟩, fun ⟨hE, hrep⟩ ↦ ?_⟩
  set P := deFinettiPrice (L : Set (Ω → ℝ)) pref
  rw [isDeFinettiCoherent_iff]; intro n hn f g c hf hg hc ⟨hp, hle, hdisj⟩
  have hPf : (∑ i, c i • f i) ∈ L := L.sum_mem fun i _ ↦ L.smul_mem (c i) (hf i)
  have hPg : (∑ i, c i • g i) ∈ L := L.sum_mem fun i _ ↦ L.smul_mem (c i) (hg i)
  have hsf : P (∑ i, c i • f i) = ∑ i, c i * P (f i) := by
    simpa using hE.map_sum_smul_of_submodule c f hf
  have hsg : P (∑ i, c i • g i) = ∑ i, c i * P (g i) := by
    simpa using hE.map_sum_smul_of_submodule c g hg
  have hfg_le : ∑ i, c i * P (f i) ≤ ∑ i, c i * P (g i) := by
    rw [← hsf, ← hsg]; exact hE.mono_gambleLe hPg hPf hle
  rcases hdisj with ⟨k, hnk⟩ | hgt
  · have hlt : P (g k) < P (f k) := lt_of_le_not_ge ((hrep (hf k) (hg k)).mp (hp k))
      (fun hge ↦ hnk ((hrep (hg k) (hf k)).mpr hge))
    linarith [Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left
      ((hrep (hf i) (hg i)).mp (hp i)) (hc i).le) ⟨k, Finset.mem_univ k,
      mul_lt_mul_of_pos_left hlt (hc k)⟩]
  · have hsum_le : ∑ i, c i * P (g i) ≤ ∑ i, c i * P (f i) := Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left ((hrep (hf i) (hg i)).mp (hp i)) (hc i).le
    have hlt := hE.isRhoIncreasing_gambleUnifGt_of_submodule hconst hPg hPf hgt
    rw [hsf, hsg] at hlt; linarith
/-- Linear-space characterization in terms of properties P1, P2, P3 and preference
representation. -/
theorem isDeFinettiCoherent_iff_realExpectation_represents
    {L : Submodule ℝ (Ω → ℝ)} (hconst : ∀ c : ℝ, constGamble (Ω := Ω) c ∈ L)
    {pref : (Ω → ℝ) → (Ω → ℝ) → Prop} (hCPS : IsComparativePrevisionSystem (L : Set (Ω → ℝ)) pref) :
    IsDeFinettiCoherent (L : Set (Ω → ℝ)) pref ↔
      deFinettiPrice (L : Set (Ω → ℝ)) pref (constGamble 1) = 1 ∧
      (∀ r s : ℝ, ∀ f ∈ L, ∀ g ∈ L, deFinettiPrice (L : Set (Ω → ℝ)) pref (r • f + s • g) =
        r * deFinettiPrice (L : Set (Ω → ℝ)) pref f + s * deFinettiPrice (L : Set (Ω → ℝ)) pref g) ∧
      IsRhoIncreasing ℝ (L : Set (Ω → ℝ)) gambleUnifGt (deFinettiPrice (L : Set (Ω → ℝ)) pref) ∧
      RepresentsExpectation (L : Set (Ω → ℝ)) pref (deFinettiPrice (L : Set (Ω → ℝ)) pref) := by
  rw [isDeFinettiCoherent_iff_isFieldExpectation_represents hconst hCPS,
    isFieldExpectation_real_iff_p123 hconst, and_assoc, and_assoc]
end LinearSpaceCharacterization

section FundamentalTheoremOfPrevision
variable {Ω : Type*}
/-- The lower prevision $\underline{\mathbb{P}}(f)$ of a gamble $f$ relative to $(X, \succsim)$. -/
noncomputable def lowerPrevision (X : Set (Ω → ℝ)) (pref : (Ω → ℝ) → (Ω → ℝ) → Prop)
    (f : Ω → ℝ) : ℝ := sSup {r : ℝ | ∃ (n : ℕ) (f_i g_i : Fin n → Ω → ℝ) (c : Fin n → ℝ),
  (∀ i, f_i i ∈ X ∧ g_i i ∈ X ∧ 0 < c i ∧ pref (f_i i) (g_i i)) ∧
  gambleLe (constGamble r) (f + ∑ i, c i • (g_i i - f_i i))}
lemma lowerPrevision_def (X : Set (Ω → ℝ)) (pref : (Ω → ℝ) → (Ω → ℝ) → Prop) (f : Ω → ℝ) :
    lowerPrevision X pref f = sSup {r : ℝ | ∃ (n : ℕ) (f_i g_i : Fin n → Ω → ℝ) (c : Fin n → ℝ),
      (∀ i, f_i i ∈ X ∧ g_i i ∈ X ∧ 0 < c i ∧ pref (f_i i) (g_i i)) ∧
      gambleLe (constGamble r) (f + ∑ i, c i • (g_i i - f_i i))} := rfl
/-- The upper prevision $\overline{\mathbb{P}}(f)$ of a gamble $f$ relative to $(X, \succsim)$. -/
noncomputable def upperPrevision (X : Set (Ω → ℝ)) (pref : (Ω → ℝ) → (Ω → ℝ) → Prop)
    (f : Ω → ℝ) : ℝ := sInf {r : ℝ | ∃ (n : ℕ) (f_i g_i : Fin n → Ω → ℝ) (c : Fin n → ℝ),
  (∀ i, f_i i ∈ X ∧ g_i i ∈ X ∧ 0 < c i ∧ pref (f_i i) (g_i i)) ∧
  gambleLe (f + ∑ i, c i • (f_i i - g_i i)) (constGamble r)}
lemma upperPrevision_def (X : Set (Ω → ℝ)) (pref : (Ω → ℝ) → (Ω → ℝ) → Prop) (f : Ω → ℝ) :
    upperPrevision X pref f = sInf {r : ℝ | ∃ (n : ℕ) (f_i g_i : Fin n → Ω → ℝ) (c : Fin n → ℝ),
      (∀ i, f_i i ∈ X ∧ g_i i ∈ X ∧ 0 < c i ∧ pref (f_i i) (g_i i)) ∧
      gambleLe (f + ∑ i, c i • (f_i i - g_i i)) (constGamble r)} := rfl
private lemma lowerPrevisionSet_nonempty {X : Set (Ω → ℝ)}
    {pref : (Ω → ℝ) → (Ω → ℝ) → Prop} {f : Ω → ℝ} (hf : IsBoundedGamble f) :
    {r : ℝ | ∃ (n : ℕ) (f_i g_i : Fin n → Ω → ℝ) (c : Fin n → ℝ),
      (∀ i, f_i i ∈ X ∧ g_i i ∈ X ∧ 0 < c i ∧ pref (f_i i) (g_i i)) ∧
      gambleLe (constGamble r) (f + ∑ i, c i • (g_i i - f_i i))}.Nonempty :=
  let ⟨C, hC⟩ := isBoundedGamble_iff_abs_le.mp hf
  ⟨-C, 0, finZeroElim, finZeroElim, finZeroElim, fun i ↦ i.elim0,
    fun ω ↦ by simpa using (abs_le.mp (hC ω)).1⟩
private lemma upperPrevisionSet_nonempty {X : Set (Ω → ℝ)}
    {pref : (Ω → ℝ) → (Ω → ℝ) → Prop} {f : Ω → ℝ} (hf : IsBoundedGamble f) :
    {r : ℝ | ∃ (n : ℕ) (f_i g_i : Fin n → Ω → ℝ) (c : Fin n → ℝ),
      (∀ i, f_i i ∈ X ∧ g_i i ∈ X ∧ 0 < c i ∧ pref (f_i i) (g_i i)) ∧
      gambleLe (f + ∑ i, c i • (f_i i - g_i i)) (constGamble r)}.Nonempty :=
  let ⟨C, hC⟩ := isBoundedGamble_iff_abs_le.mp hf
  ⟨C, 0, finZeroElim, finZeroElim, finZeroElim, fun i ↦ i.elim0,
    fun ω ↦ by simpa using (abs_le.mp (hC ω)).2⟩
private lemma le_of_lower_upper [Nonempty Ω] {X : Set (Ω → ℝ)}
    {pref : (Ω → ℝ) → (Ω → ℝ) → Prop} (hCoh : IsDeFinettiCoherent X pref) {f : Ω → ℝ} {r s : ℝ}
    (hr : ∃ (n : ℕ) (f_i g_i : Fin n → Ω → ℝ) (c : Fin n → ℝ),
      (∀ i, f_i i ∈ X ∧ g_i i ∈ X ∧ 0 < c i ∧ pref (f_i i) (g_i i)) ∧
      gambleLe (constGamble r) (f + ∑ i, c i • (g_i i - f_i i)))
    (hs : ∃ (n : ℕ) (f_i g_i : Fin n → Ω → ℝ) (c : Fin n → ℝ),
      (∀ i, f_i i ∈ X ∧ g_i i ∈ X ∧ 0 < c i ∧ pref (f_i i) (g_i i)) ∧
      gambleLe (f + ∑ i, c i • (f_i i - g_i i)) (constGamble s)) : r ≤ s := by
  obtain ⟨n₁, f₁, g₁, c₁, h₁, hrle⟩ := hr; obtain ⟨n₂, f₂, g₂, c₂, h₂, hsle⟩ := hs
  by_contra! hlt; by_cases hn : n₁ + n₂ = 0
  · obtain ⟨hn₁, hn₂⟩ : n₁ = 0 ∧ n₂ = 0 := ⟨by omega, by omega⟩
    subst hn₁ hn₂; obtain ⟨ω⟩ := ‹Nonempty Ω›; have h1 := hrle ω; have h2 := hsle ω
    simp only [constGamble_apply, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h1 h2
    linarith
  · let F : Fin (n₁ + n₂) → Ω → ℝ := Fin.addCases f₁ f₂
    let G : Fin (n₁ + n₂) → Ω → ℝ := Fin.addCases g₁ g₂
    let C : Fin (n₁ + n₂) → ℝ := Fin.addCases c₁ c₂
    have hP : ∀ k, F k ∈ X ∧ G k ∈ X ∧ 0 < C k ∧ pref (F k) (G k) := fun k ↦ by
      induction k using Fin.addCases with
      | left i => simpa [F, G, C] using h₁ i | right j => simpa [F, G, C] using h₂ j
    have hgt : gambleUnifGt (∑ k, C k • G k) (∑ k, C k • F k) := (gambleUnifGt_def _ _).mpr
      ⟨r - s, sub_pos.mpr hlt, fun ω ↦ by
        have h1 := hrle ω; have h2 := hsle ω
        simp only [constGamble_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply,
          smul_eq_mul, Fin.sum_univ_add, F, G, C, Fin.addCases_left, Fin.addCases_right] at h1 h2 ⊢
        have hs1 : ∑ i, c₁ i * (g₁ i ω - f₁ i ω) = ∑ i, c₁ i * g₁ i ω - ∑ i, c₁ i * f₁ i ω := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        have hs2 : ∑ j, c₂ j * (f₂ j ω - g₂ j ω) = ∑ j, c₂ j * f₂ j ω - ∑ j, c₂ j * g₂ j ω := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        linarith⟩
    exact (isDeFinettiCoherent_iff.mp hCoh) (n₁ + n₂) (Nat.pos_of_ne_zero hn) F G C
      (fun k ↦ (hP k).1) (fun k ↦ (hP k).2.1) (fun k ↦ (hP k).2.2.1)
      ⟨fun k ↦ (hP k).2.2.2, hgt.gambleLe, Or.inr hgt⟩
/-- For any bounded gamble $f$ over a de Finetti coherent system $(X, \succsim)$,
$\underline{\mathbb{P}}(f) \le \overline{\mathbb{P}}(f)$. -/
theorem lowerPrevision_le_upperPrevision [Nonempty Ω] {X : Set (Ω → ℝ)}
    {pref : (Ω → ℝ) → (Ω → ℝ) → Prop} (hCoh : IsDeFinettiCoherent X pref)
    {f : Ω → ℝ} (hf : IsBoundedGamble f) : lowerPrevision X pref f ≤ upperPrevision X pref f :=
  csSup_le (lowerPrevisionSet_nonempty hf) fun _ hr ↦
    le_csInf (upperPrevisionSet_nonempty hf) fun _ hs ↦ le_of_lower_upper hCoh hr hs
/-- On a gamble $f \in X$, the lower prevision agrees with `deFinettiPrice X pref f`. -/
theorem lowerPrevision_eq_deFinettiPrice [Nonempty Ω] {X : Set (Ω → ℝ)}
    {pref : (Ω → ℝ) → (Ω → ℝ) → Prop} (hCPS : IsComparativePrevisionSystem X pref)
    (hCoh : IsDeFinettiCoherent X pref) {f : Ω → ℝ} (hf : f ∈ X) :
    lowerPrevision X pref f = deFinettiPrice X pref f := by
  obtain ⟨hpX, hp⟩ := deFinettiPrice_spec hCPS hf; set p := deFinettiPrice X pref f
  obtain ⟨s, hs⟩ := upperPrevisionSet_nonempty (X := X) (pref := pref) (hCPS.isBoundedGamble hf)
  exact le_antisymm (csSup_le (lowerPrevisionSet_nonempty (hCPS.isBoundedGamble hf)) fun _ hr ↦
      le_of_lower_upper hCoh hr ⟨1, fun _ ↦ constGamble p, fun _ ↦ f, fun _ ↦ 1,
        fun _ ↦ ⟨hpX, hf, zero_lt_one, hp.2⟩, fun ω ↦ by simp⟩)
    (le_csSup ⟨s, fun _ hr ↦ le_of_lower_upper hCoh hr hs⟩ ⟨1, fun _ ↦ f, fun _ ↦ constGamble p,
      fun _ ↦ 1, fun _ ↦ ⟨hf, hpX, zero_lt_one, hp.1⟩, fun ω ↦ by simp⟩)
/-- On a gamble $f \in X$, the upper prevision agrees with `deFinettiPrice X pref f`. -/
theorem upperPrevision_eq_deFinettiPrice [Nonempty Ω] {X : Set (Ω → ℝ)}
    {pref : (Ω → ℝ) → (Ω → ℝ) → Prop} (hCPS : IsComparativePrevisionSystem X pref)
    (hCoh : IsDeFinettiCoherent X pref) {f : Ω → ℝ} (hf : f ∈ X) :
    upperPrevision X pref f = deFinettiPrice X pref f := by
  obtain ⟨hpX, hp⟩ := deFinettiPrice_spec hCPS hf; set p := deFinettiPrice X pref f
  obtain ⟨r, hr⟩ := lowerPrevisionSet_nonempty (X := X) (pref := pref) (hCPS.isBoundedGamble hf)
  exact le_antisymm (csInf_le ⟨r, fun _ hs ↦ le_of_lower_upper hCoh hr hs⟩
      ⟨1, fun _ ↦ constGamble p, fun _ ↦ f, fun _ ↦ 1,
        fun _ ↦ ⟨hpX, hf, zero_lt_one, hp.2⟩, fun ω ↦ by simp⟩)
    ((lowerPrevision_eq_deFinettiPrice hCPS hCoh hf).symm.trans_le
      (lowerPrevision_le_upperPrevision hCoh (hCPS.isBoundedGamble hf)))
private lemma list_sum_finRange_eq {Ω : Type*} : ∀ {n : ℕ}
    (h : Fin n → List ((Ω → ℝ) × (Ω → ℝ) × ℝ)),
    (((List.finRange n).flatMap h).map fun t : (Ω → ℝ) × (Ω → ℝ) × ℝ ↦ t.2.2 • (t.2.1 - t.1)).sum =
      ∑ i : Fin n, ((h i).map fun t : (Ω → ℝ) × (Ω → ℝ) × ℝ ↦ t.2.2 • (t.2.1 - t.1)).sum
  | 0, _ => by simp
  | n + 1, h => by
    rw [List.finRange_succ, List.flatMap_cons, List.map_append, List.sum_append, List.flatMap_map,
      Fin.sum_univ_succ]; congr 1; exact list_sum_finRange_eq fun i ↦ h i.succ
private lemma sum_mul_div_eq {m : ℕ} {s : ℝ} (hs : s ≠ 0) (d a : Fin m → ℝ) :
    ∑ j, s * (d j / s * a j) = ∑ j, d j * a j :=
  Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, mul_div_cancel₀ _ hs]

private lemma deFinetti_coherent_extension_step [Nonempty Ω]
    {X : Set (Ω → ℝ)} {pref : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (hCPS : IsComparativePrevisionSystem X pref) (hCoh : IsDeFinettiCoherent X pref)
    {f : Ω → ℝ} (hf : IsBoundedGamble f) {p : ℝ}
    (hlow : lowerPrevision X pref f ≤ p) (hupp : p ≤ upperPrevision X pref f)
    {P' : (Ω → ℝ) → ℝ} (hPX : ∀ x ∈ X, P' x = deFinettiPrice X pref x)
    (hPf : P' f = p) (hPp : P' (constGamble p) = p) :
    IsDeFinettiCoherent (X ∪ {f, constGamble p}) (fun x y ↦ P' y ≤ P' x) := by
  classical
  rw [isDeFinettiCoherent_iff]; intro n hn u v c hu hv hc ⟨hp_uv, hle_uv, hdisj⟩
  have hsub : ∀ ω, ∑ i, c i * (v i ω - u i ω) = ∑ i, c i * v i ω - ∑ i, c i * u i ω := fun ω ↦ by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  obtain ⟨δ, hε_pos, hδ_le⟩ : ∃ δ : ℝ, 0 < ∑ i, c i * (P' (u i) - P' (v i)) + δ ∧
      ∀ ω, δ ≤ ∑ i, c i * (v i ω - u i ω) := hdisj.elim
    (fun ⟨k, hnk⟩ ↦ ⟨0, by linarith [Finset.sum_pos' (fun i _ ↦ mul_nonneg (hc i).le
      (sub_nonneg.mpr (hp_uv i))) ⟨k, Finset.mem_univ k, mul_pos (hc k)
        (sub_pos.mpr (lt_of_le_not_ge (hp_uv k) hnk))⟩], fun ω ↦ by
      have hω := hle_uv ω; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hω
      linarith [hsub ω]⟩)
    (fun hgt ↦ let ⟨δ, hδ, hω_le⟩ := (gambleUnifGt_def _ _).mp hgt; ⟨δ, by
      have hΔ : 0 ≤ ∑ i : Fin n, c i * (P' (u i) - P' (v i)) :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i).le (sub_nonneg.mpr (hp_uv i)); linarith,
      fun ω ↦ by have hω := hω_le ω; simp only [Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at hω; linarith [hsub ω]⟩)
  let ε := ∑ i, c i * (P' (u i) - P' (v i)) + δ
  let coeffX (x : Ω → ℝ) : ℝ := if x ∈ X then 0 else if x = f then 1 else 0
  let listPos (x : Ω → ℝ) (s : ℝ) : List ((Ω → ℝ) × (Ω → ℝ) × ℝ) :=
    if x ∈ X then [(constGamble (deFinettiPrice X pref x), x, s)] else []
  let listNeg (x : Ω → ℝ) (s : ℝ) : List ((Ω → ℝ) × (Ω → ℝ) × ℝ) :=
    if x ∈ X then [(x, constGamble (deFinettiPrice X pref x), s)] else []
  let termList (i : Fin n) := listPos (v i) (c i) ++ listNeg (u i) (c i)
  let L := (List.finRange n).flatMap termList
  let f_j (j : Fin L.length) := L[j.1].1; let g_j (j : Fin L.length) := L[j.1].2.1
  let d_j (j : Fin L.length) := L[j.1].2.2
  have hL_j : ∀ j : Fin L.length, f_j j ∈ X ∧ g_j j ∈ X ∧ 0 < d_j j ∧ pref (f_j j) (g_j j) :=
    fun j ↦ by
      have ht := List.getElem_mem j.isLt
      simp only [L, List.mem_flatMap, List.mem_finRange, true_and, termList, List.mem_append,
        listPos, listNeg] at ht
      rcases ht with ⟨i, hi | hi⟩ <;> split_ifs at hi with hx <;>
        simp only [List.mem_singleton, List.not_mem_nil] at hi <;> dsimp only [f_j, g_j, d_j] <;>
        rw [hi] <;> obtain ⟨hqX, hq⟩ := deFinettiPrice_spec hCPS hx
      exacts [⟨hqX, hx, hc i, hq.2⟩, ⟨hx, hqX, hc i, hq.1⟩]
  have hpos_id : ∀ x ∈ X ∪ {f, constGamble p}, ∀ s : ℝ, ∀ ω,
      ((listPos x s).map fun t : (Ω → ℝ) × (Ω → ℝ) × ℝ ↦ t.2.2 • (t.2.1 - t.1)).sum ω =
        s * (x ω - P' x) - s * coeffX x * (f ω - p) := fun x hx s ω ↦ by
    by_cases hxX : x ∈ X
    · simp [listPos, coeffX, hPX x hxX, hxX]
    · rcases hx with hx' | rfl | hxp
      · exact absurd hx' hxX
      · simp [listPos, coeffX, hxX, hPf]
      · rw [(by simpa using hxp : x = constGamble p)] at hxX ⊢
        by_cases hpf : constGamble (Ω := Ω) p = f
        · rw [← hpf]; simp [listPos, coeffX, hxX, hPp]
        · simp [listPos, coeffX, hxX, hpf, hPp]
  have hneg_id : ∀ x ∈ X ∪ {f, constGamble p}, ∀ s : ℝ, ∀ ω,
      ((listNeg x s).map fun t : (Ω → ℝ) × (Ω → ℝ) × ℝ ↦ t.2.2 • (t.2.1 - t.1)).sum ω =
        s * (P' x - x ω) + s * coeffX x * (f ω - p) := fun x hx s ω ↦ by
    have hnp : ((listNeg x s).map fun t : (Ω → ℝ) × (Ω → ℝ) × ℝ ↦ t.2.2 • (t.2.1 - t.1)).sum ω =
        -((listPos x s).map fun t : (Ω → ℝ) × (Ω → ℝ) × ℝ ↦ t.2.2 • (t.2.1 - t.1)).sum ω := by
      dsimp only [listNeg, listPos]; split_ifs <;> simp; ring
    rw [hnp, hpos_id x hx s ω]; ring
  let α : ℝ := ∑ i, c i * (coeffX (v i) - coeffX (u i))
  have hL_sum : ∀ ω : Ω, ε ≤ α * (f ω - p) + ∑ j, d_j j * (g_j j ω - f_j j ω) := fun ω ↦ by
    have hls : ∑ j, d_j j * (g_j j ω - f_j j ω) = (((L.map fun t : (Ω → ℝ) × (Ω → ℝ) × ℝ ↦
        t.2.2 • (t.2.1 - t.1)).sum) ω) := by
      rw [← Fin.sum_univ_fun_getElem L (fun t : (Ω → ℝ) × (Ω → ℝ) × ℝ ↦ t.2.2 • (t.2.1 - t.1))]
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, d_j, g_j, f_j]
    rw [hls, list_sum_finRange_eq]; simp only [Finset.sum_apply]
    have hst : (∑ i : Fin n, (((termList i).map fun t : (Ω → ℝ) × (Ω → ℝ) × ℝ ↦
          t.2.2 • (t.2.1 - t.1)).sum) ω) =
        ∑ i, c i * (v i ω - u i ω) + ∑ i, c i * (P' (u i) - P' (v i)) - α * (f ω - p) := by
      rw [show α * (f ω - p) = ∑ i, c i * (coeffX (v i) - coeffX (u i)) * (f ω - p) from
        Finset.sum_mul _ _ _, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [termList, List.map_append,
        List.sum_append, Pi.add_apply]; rw [hpos_id (v i) (hv i) (c i) ω,
        hneg_id (u i) (hu i) (c i) ω]; ring
    rw [hst]; linarith [hδ_le ω]
  rcases lt_trichotomy α 0 with hα | hα | hα
  · set b := -α; have hb : 0 < b := neg_pos.mpr hα
    have hupp : upperPrevision X pref f ≤ p - ε / b := csInf_le ⟨_, fun _ hs ↦ le_of_lower_upper
        hCoh (lowerPrevisionSet_nonempty hf).some_mem hs⟩ ⟨L.length, f_j, g_j, fun j ↦ d_j j / b,
      fun j ↦ ⟨(hL_j j).1, (hL_j j).2.1, div_pos (hL_j j).2.2.1 hb, (hL_j j).2.2.2⟩, fun ω ↦
        le_of_mul_le_mul_left (by
          simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
            constGamble_apply]; rw [mul_add, mul_sub, mul_div_cancel₀ _ hb.ne', Finset.mul_sum,
            sum_mul_div_eq hb.ne' d_j fun j ↦ f_j j ω - g_j j ω]
          have hn : ∑ j, d_j j * (f_j j ω - g_j j ω) = -∑ j, d_j j * (g_j j ω - f_j j ω) := by
            rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hn]; linarith [hL_sum ω]) hb⟩
    linarith [div_pos hε_pos hb]
  · by_cases hL0 : L.length = 0
    · obtain ⟨ω⟩ := ‹Nonempty Ω›; have hω := hL_sum ω
      have hz : ∑ j : Fin L.length, d_j j * (g_j j ω - f_j j ω) = 0 := by
        have : IsEmpty (Fin L.length) := by rw [hL0]; exact Fin.isEmpty
        exact Finset.sum_eq_zero fun j _ ↦ (IsEmpty.false j).elim
      rw [hα, zero_mul, zero_add, hz] at hω; linarith
    · have hgt : gambleUnifGt (∑ j, d_j j • g_j j) (∑ j, d_j j • f_j j) := (gambleUnifGt_def _
        _).mpr ⟨ε, hε_pos, fun ω ↦ by
          have hω := hL_sum ω; rw [hα, zero_mul, zero_add] at hω
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          have hs : ∑ j, d_j j * (g_j j ω - f_j j ω) = ∑ j, d_j j * g_j j ω -
              ∑ j, d_j j * f_j j ω := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
          linarith⟩
      exact (isDeFinettiCoherent_iff.mp hCoh) L.length (Nat.pos_of_ne_zero hL0) f_j g_j d_j
        (fun j ↦ (hL_j j).1) (fun j ↦ (hL_j j).2.1) (fun j ↦ (hL_j j).2.2.1)
        ⟨fun j ↦ (hL_j j).2.2.2, hgt.gambleLe, Or.inr hgt⟩
  · have hlow' : p + ε / α ≤ lowerPrevision X pref f := le_csSup ⟨_, fun _ hr ↦ le_of_lower_upper
        hCoh hr (upperPrevisionSet_nonempty hf).some_mem⟩ ⟨L.length, f_j, g_j, fun j ↦ d_j j / α,
      fun j ↦ ⟨(hL_j j).1, (hL_j j).2.1, div_pos (hL_j j).2.2.1 hα, (hL_j j).2.2.2⟩, fun ω ↦
        le_of_mul_le_mul_left (by
          simp only [constGamble_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
            Pi.sub_apply, smul_eq_mul]; rw [mul_add, mul_add, mul_div_cancel₀ _ hα.ne',
            Finset.mul_sum, sum_mul_div_eq hα.ne' d_j fun j ↦ g_j j ω - f_j j ω]
          linarith [hL_sum ω]) hα⟩
    linarith [div_pos hε_pos hα]
private lemma chain_finset_has_ub {α : Type*} {r : α → α → Prop} (hrefl : ∀ x, r x x)
    (htrans : ∀ {x y z}, r x y → r y z → r x z) {c : Set α} (hc : IsChain r c) :
    ∀ s : Finset α, s.Nonempty → (↑s : Set α) ⊆ c → ∃ m ∈ c, ∀ x ∈ s, r x m := by
  classical
  intro s hs hsub; induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hsn
    · exact ⟨a, hsub (Finset.mem_singleton_self a), fun x hx ↦
        (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ hrefl a) (fun h ↦ by simp at h)⟩
    · obtain ⟨m, hm, hsm⟩ := ih hsn fun x hx ↦ hsub (Finset.mem_insert_of_mem hx)
      have hac : a ∈ c := hsub (Finset.mem_insert_self a s)
      rcases eq_or_ne a m with rfl | hne
      · exact ⟨a, hac, fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ hrefl a) (hsm x)⟩
      · exact (hc hac hm hne).elim
          (fun ham ↦ ⟨m, hm, fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ ham) (hsm x)⟩)
          (fun hma ↦ ⟨a, hac, fun x hx ↦ (Finset.mem_insert.mp hx).elim
            (fun h ↦ h ▸ hrefl a) (fun hx' ↦ htrans (hsm x hx') hma)⟩)
/-- **Fundamental Theorem of Prevision**: for a de Finetti coherent comparative prevision system
$(X, \succsim)$ and any bounded gamble $f$, a price $p \in \mathbb{R}$ satisfies
$\underline{\mathbb{P}}(f) \le p \le \overline{\mathbb{P}}(f)$ iff $(X, \succsim)$ extends to a
de Finetti coherent comparative prevision system on $X \cup \{f, \mathbf{p}\}$ with
$f \sim' \mathbf{p}$. -/
theorem mem_Icc_lowerPrevision_upperPrevision_iff_exists_extension [Nonempty Ω]
    {X : Set (Ω → ℝ)} {pref : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (hCPS : IsComparativePrevisionSystem X pref) (hCoh : IsDeFinettiCoherent X pref)
    {f : Ω → ℝ} (hf : IsBoundedGamble f) {p : ℝ} :
    p ∈ Set.Icc (lowerPrevision X pref f) (upperPrevision X pref f) ↔
      ∃ pref' : (Ω → ℝ) → (Ω → ℝ) → Prop, RelExtends X pref (X ∪ {f, constGamble p}) pref' ∧
        IsComparativePrevisionSystem (X ∪ {f, constGamble p}) pref' ∧
        IsDeFinettiCoherent (X ∪ {f, constGamble p}) pref' ∧ indif pref' f (constGamble p) := by
  classical
  set X' : Set (Ω → ℝ) := X ∪ {f, constGamble p}; constructor
  · rintro ⟨hlow, hupp⟩
    let P' (x : Ω → ℝ) : ℝ := if x ∈ X then deFinettiPrice X pref x else p
    let pref' (x y : Ω → ℝ) : Prop := P' y ≤ P' x
    have hPf : P' f = p := if hfX : f ∈ X then
      by simpa [P', hfX] using le_antisymm ((lowerPrevision_eq_deFinettiPrice hCPS hCoh
        hfX).symm.trans_le hlow) (hupp.trans_eq (upperPrevision_eq_deFinettiPrice hCPS hCoh hfX))
      else by simp [P', hfX]
    have hPp : P' (constGamble p) = p := if hpX : constGamble (Ω := Ω) p ∈ X then
      by simp [P', hpX, deFinettiPrice_constGamble hCPS hCoh hpX] else by simp [P', hpX]
    have hExt : RelExtends X pref X' pref' := ⟨Set.subset_union_left, fun a ha b hb hab ↦ by
        dsimp only [pref', P']; split_ifs; exact (deFinettiPrice_represents hCPS hCoh ha hb).mp hab,
      fun a ha b hb hab ↦ by
        rw [relAp_iff] at hab ⊢; dsimp only [pref', P']; split_ifs
        rw [← deFinettiPrice_represents hCPS hCoh ha hb,
          ← deFinettiPrice_represents hCPS hCoh hb ha]; exact hab⟩
    have hCPS' : IsComparativePrevisionSystem X' pref' :=
      ⟨fun x hx ↦ hx.elim hCPS.isBoundedGamble fun hx' ↦ hx'.elim (fun h ↦ h ▸ hf)
        fun h ↦ (by simpa using h : x = constGamble p) ▸ isBoundedGamble_constGamble p,
      fun x _ y _ ↦ le_total (P' y) (P' x), fun x hx ↦ by
        rcases hx with hxX | rfl | rfl
        · obtain ⟨q, hqX, hq⟩ := hCPS.exists_constGamble_indif hxX
          refine ⟨q, Set.subset_union_left hqX, ?_⟩; rw [indif_iff]; dsimp only [pref', P']
          split_ifs; have hr := deFinettiPrice_represents hCPS hCoh
          rw [← hr hxX hqX, ← hr hqX hxX]; exact hq
        · exact ⟨p, Set.subset_union_right (by simp), by simp [indif_iff, pref', hPf, hPp]⟩
        · exact ⟨p, Set.subset_union_right (by simp), by simp [indif_iff, pref', hPp]⟩⟩
    exact ⟨pref', hExt, hCPS', deFinetti_coherent_extension_step hCPS hCoh hf hlow hupp
      (fun x hx ↦ by dsimp only [P']; split_ifs; rfl) hPf hPp,
      ⟨by simp [pref', hPf, hPp], by simp [pref', hPf, hPp]⟩⟩
  · rintro ⟨pref', hExt, _, hCoh', hind⟩
    have hfX' : f ∈ X' := Set.subset_union_right (by simp)
    have hpX' : constGamble (Ω := Ω) p ∈ X' := Set.subset_union_right (by simp)
    refine ⟨csSup_le (lowerPrevisionSet_nonempty hf) fun r ⟨n, f_i, g_i, c, hi, hrle⟩ ↦
      le_of_lower_upper hCoh' ⟨n, f_i, g_i, c, fun i ↦ ⟨hExt.1 (hi i).1, hExt.1 (hi i).2.1,
          (hi i).2.2.1, hExt.2.1 _ (hi i).1 _ (hi i).2.1 (hi i).2.2.2⟩, hrle⟩ ⟨1,
        fun _ ↦ constGamble p, fun _ ↦ f, fun _ ↦ 1, fun _ ↦ ⟨hpX', hfX', zero_lt_one, hind.2⟩,
        fun ω ↦ by simp⟩,
      le_csInf (upperPrevisionSet_nonempty hf) fun s ⟨n, f_i, g_i, c, hi, hsle⟩ ↦
      le_of_lower_upper hCoh' ⟨1, fun _ ↦ f, fun _ ↦ constGamble p, fun _ ↦ 1,
        fun _ ↦ ⟨hfX', hpX', zero_lt_one, hind.1⟩, fun ω ↦ by simp⟩ ⟨n, f_i, g_i, c,
        fun i ↦ ⟨hExt.1 (hi i).1, hExt.1 (hi i).2.1, (hi i).2.2.1,
          hExt.2.1 _ (hi i).1 _ (hi i).2.1 (hi i).2.2.2⟩, hsle⟩⟩
/-- One-step extension of a de Finetti coherent comparative prevision system $(X, \succsim)$ to
$X \cup \{f, \mathbf{p}\}$ for any bounded gamble $f$. -/
theorem exists_deFinettiCoherent_extension_single [Nonempty Ω]
    {X : Set (Ω → ℝ)} {pref : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (hCPS : IsComparativePrevisionSystem X pref) (hCoh : IsDeFinettiCoherent X pref)
    {f : Ω → ℝ} (hf : IsBoundedGamble f) : ∃ (p : ℝ) (pref' : (Ω → ℝ) → (Ω → ℝ) → Prop),
      RelExtends X pref (X ∪ {f, constGamble p}) pref' ∧
      IsComparativePrevisionSystem (X ∪ {f, constGamble p}) pref' ∧
      IsDeFinettiCoherent (X ∪ {f, constGamble p}) pref' ∧ indif pref' f (constGamble p) :=
  ⟨lowerPrevision X pref f, (mem_Icc_lowerPrevision_upperPrevision_iff_exists_extension hCPS hCoh
    hf).mp ⟨le_rfl, lowerPrevision_le_upperPrevision hCoh hf⟩⟩
private lemma relExtends_restrict_pair {Ω : Type*} {X₁ X₂ : Set (Ω → ℝ)}
    {R₁ R₂ : (Ω → ℝ) → (Ω → ℝ) → Prop} (h : RelExtends X₁ R₁ X₂ R₂) :
    RelExtends X₁ R₁ X₂ (fun a b ↦ a ∈ X₂ ∧ b ∈ X₂ ∧ R₂ a b) ∧
      RelExtends X₂ (fun a b ↦ a ∈ X₂ ∧ b ∈ X₂ ∧ R₂ a b) X₂ R₂ :=
  ⟨⟨h.1, fun a ha b hb hr ↦ ⟨h.1 ha, h.1 hb, h.2.1 a ha b hb hr⟩, fun a ha b hb hr ↦ by
    rw [relAp_iff] at hr ⊢; have h' := (relAp_iff).mp (h.2.2 a ha b hb ((relAp_iff).mpr hr))
    exact ⟨⟨h.1 ha, h.1 hb, h'.1⟩, fun ⟨_, _, hba⟩ ↦ h'.2 hba⟩⟩,
  ⟨Set.Subset.rfl, fun _ _ _ _ hr ↦ hr.2.2, fun a ha b hb hr ↦ by
    rw [relAp_iff] at hr ⊢; exact ⟨hr.1.2.2, fun hba ↦ hr.2 ⟨hb, ha, hba⟩⟩⟩⟩
/-- Global extension corollary: assuming $X$ contains all constant gambles, any de Finetti
coherent comparative prevision system $(X, \succsim)$ extends to a de Finetti coherent comparative
prevision system on any family $Y \supseteq X$ of bounded gambles. -/
theorem exists_deFinettiCoherent_extension [Nonempty Ω]
    {X : Set (Ω → ℝ)} {pref : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (hCPS : IsComparativePrevisionSystem X pref) (hCoh : IsDeFinettiCoherent X pref)
    (hconst : ∀ c : ℝ, constGamble (Ω := Ω) c ∈ X)
    {Y : Set (Ω → ℝ)} (hXY : X ⊆ Y) (hY : ∀ y ∈ Y, IsBoundedGamble y) :
    ∃ pref' : (Ω → ℝ) → (Ω → ℝ) → Prop, RelExtends X pref Y pref' ∧
      IsComparativePrevisionSystem Y pref' ∧ IsDeFinettiCoherent Y pref' := by
  classical
  let Cand := { q : Set (Ω → ℝ) × ((Ω → ℝ) → (Ω → ℝ) → Prop) //
    RelExtends X pref q.1 q.2 ∧ q.1 ⊆ Y ∧ IsComparativePrevisionSystem q.1 q.2 ∧
    IsDeFinettiCoherent q.1 q.2 ∧ ∀ a b, q.2 a b → a ∈ q.1 ∧ b ∈ q.1 }
  let r (p₁ p₂ : Cand) := RelExtends p₁.1.1 p₁.1.2 p₂.1.1 p₂.1.2
  have hbp := relExtends_restrict_pair (relExtends_refl X pref)
  have hbase : Cand := ⟨(X, fun a b ↦ a ∈ X ∧ b ∈ X ∧ pref a b), hbp.1, hXY,
    ⟨hCPS.1, fun a ha b hb ↦ (hCPS.isCompleteOn a ha b hb).elim (fun h ↦ Or.inl ⟨ha, hb, h⟩)
      (fun h ↦ Or.inr ⟨hb, ha, h⟩), fun a ha ↦ let ⟨p, hpX, hp⟩ := hCPS.exists_constGamble_indif ha
      ⟨p, hpX, ⟨⟨ha, hpX, hp.1⟩, ⟨hpX, ha, hp.2⟩⟩⟩⟩,
    hCoh.mono_relExtends hbp.2, fun _ _ h ↦ ⟨h.1, h.2.1⟩⟩
  have hchains : ∀ c : Set Cand, IsChain r c → ∃ ub : Cand, ∀ a ∈ c, r a ub := by
    intro c hc; rcases c.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
    · exact ⟨hbase, fun _ h ↦ False.elim h⟩
    · let Zub := ⋃ p ∈ c, p.1.1; let Rub (a b : Ω → ℝ) := ∃ p ∈ c, p.1.2 a b
      have hsub : ∀ p ∈ c, RelExtends p.1.1 p.1.2 Zub Rub := fun p hp ↦
        ⟨fun _ h ↦ Set.mem_biUnion hp h, fun a _ b _ hab ↦ ⟨p, hp, hab⟩, fun a ha b hb hab ↦ by
          rw [relAp_iff] at hab ⊢; refine ⟨⟨p, hp, hab.1⟩, ?_⟩; rintro ⟨q, hq, hqba⟩
          have hqab := q.2.2.2.2.2 b a hqba; rcases eq_or_ne p q with rfl | hpq
          · exact hab.2 hqba
          · exact (hc hp hq hpq).elim (fun h1 ↦ (h1.2.2 a ha b hb ((relAp_iff).mpr hab)).2 hqba)
              (fun h2 ↦ hab.2 (h2.2.1 b hqab.1 a hqab.2 hqba))⟩
      have hZY : Zub ⊆ Y := fun a ha ↦ by
        simp only [Zub, Set.mem_iUnion, exists_prop] at ha; obtain ⟨q, _, hq⟩ := ha
        exact q.2.2.1 hq
      have hcomp : ∀ q ∈ c, ∀ a ∈ q.1.1, ∀ b ∈ q.1.1, Rub a b ∨ Rub b a := fun q hq a ha b hb ↦
        (q.2.2.2.1.isCompleteOn a ha b hb).elim (fun h ↦ Or.inl ⟨q, hq, h⟩)
          (fun h ↦ Or.inr ⟨q, hq, h⟩)
      have hCPS_ub : IsComparativePrevisionSystem Zub Rub := ⟨fun a ha ↦ hY a (hZY ha),
        fun a ha b hb ↦ by
          simp only [Zub, Set.mem_iUnion, exists_prop] at ha hb
          obtain ⟨pa, hpa, haa⟩ := ha; obtain ⟨pb, hpb, hbb⟩ := hb
          rcases eq_or_ne pa pb with rfl | hpab
          · exact hcomp pa hpa a haa b hbb
          · exact (hc hpa hpb hpab).elim (fun h1 ↦ hcomp pb hpb a (h1.1 haa) b hbb)
              (fun h2 ↦ hcomp pa hpa a haa b (h2.1 hbb)), fun a ha ↦ by
          simp only [Zub, Set.mem_iUnion, exists_prop] at ha; obtain ⟨p, hp, hap⟩ := ha
          obtain ⟨q, hqX, hq⟩ := p.2.2.2.1.exists_constGamble_indif hap
          exact ⟨q, Set.mem_biUnion hp hqX, ⟨⟨p, hp, hq.1⟩, ⟨p, hp, hq.2⟩⟩⟩⟩
      have hCoh_ub : IsDeFinettiCoherent Zub Rub := by
        rw [isDeFinettiCoherent_iff]; intro n hn f g sc hf hg hsc ⟨hp, hle, hdisj⟩
        let pick (i : Fin n) := (hp i).choose
        obtain ⟨m, hm_c, hm_ub⟩ := chain_finset_has_ub (fun x ↦ relExtends_refl x.1.1 x.1.2)
          (fun h₁₂ h₂₃ ↦ h₁₂.trans h₂₃) hc (Finset.univ.image pick)
          ⟨pick ⟨0, hn⟩, Finset.mem_image_of_mem pick (Finset.mem_univ _)⟩ (fun x hx ↦ by
            simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
            obtain ⟨i, rfl⟩ := hx; exact (hp i).choose_spec.1)
        have hmi : ∀ i, r (pick i) m := fun i ↦
          hm_ub _ (Finset.mem_image_of_mem pick (Finset.mem_univ i))
        refine (isDeFinettiCoherent_iff.mp m.2.2.2.2.1) n hn f g sc
          (fun i ↦ (hmi i).1 ((pick i).2.2.2.2.2 _ _ (hp i).choose_spec.2).1)
          (fun i ↦ (hmi i).1 ((pick i).2.2.2.2.2 _ _ (hp i).choose_spec.2).2)
          hsc ⟨fun i ↦ (hmi i).2.1 _ ((pick i).2.2.2.2.2 _ _ (hp i).choose_spec.2).1 _
            ((pick i).2.2.2.2.2 _ _ (hp i).choose_spec.2).2 (hp i).choose_spec.2, hle,
            hdisj.elim (fun ⟨k, hnk⟩ ↦ Or.inl ⟨k, fun hmk ↦ hnk ⟨m, hm_c, hmk⟩⟩) Or.inr⟩
      exact ⟨⟨(Zub, Rub), p₀.2.1.trans (hsub p₀ hp₀), hZY, hCPS_ub, hCoh_ub,
        fun a b ⟨p, hp, hpab⟩ ↦ ⟨Set.mem_biUnion hp (p.2.2.2.2.2 a b hpab).1,
          Set.mem_biUnion hp (p.2.2.2.2.2 a b hpab).2⟩⟩, hsub⟩
  obtain ⟨m, hm_max⟩ := exists_maximal_of_chains_bounded hchains (fun h₁₂ h₂₃ ↦ h₁₂.trans h₂₃)
  have hm_eq : m.1.1 = Y := Set.Subset.antisymm m.2.2.1 fun y hy ↦ by
    by_contra hy_nmem; let p := lowerPrevision m.1.1 m.1.2 y
    obtain ⟨pref', hExt', hCPS', hCoh', _⟩ :=
      (mem_Icc_lowerPrevision_upperPrevision_iff_exists_extension m.2.2.2.1 m.2.2.2.2.1
        (hY y hy)).mp ⟨le_rfl, lowerPrevision_le_upperPrevision m.2.2.2.2.1 (hY y hy)⟩
    let Z' := m.1.1 ∪ {y, constGamble p}; let R' (a b : Ω → ℝ) := a ∈ Z' ∧ b ∈ Z' ∧ pref' a b
    have hZ'_Y : Z' ⊆ Y := fun z hz ↦ hz.elim (fun h ↦ m.2.2.1 h) fun hz' ↦
      hz'.elim (fun h ↦ h ▸ hy) fun h ↦ (by simpa using h : z = constGamble p) ▸ hXY (hconst p)
    have hpair := relExtends_restrict_pair hExt'
    have hCPS'_R : IsComparativePrevisionSystem Z' R' :=
      ⟨hCPS'.1, fun a ha b hb ↦ (hCPS'.isCompleteOn a ha b hb).elim (fun h ↦ Or.inl ⟨ha, hb, h⟩)
        (fun h ↦ Or.inr ⟨hb, ha, h⟩), fun a ha ↦ by
          obtain ⟨q, hqZ, hq⟩ := hCPS'.exists_constGamble_indif ha
          exact ⟨q, hqZ, ⟨⟨ha, hqZ, hq.1⟩, ⟨hqZ, ha, hq.2⟩⟩⟩⟩
    exact hy_nmem ((hm_max ⟨(Z', R'), m.2.1.trans hpair.1, hZ'_Y, hCPS'_R,
      hCoh'.mono_relExtends hpair.2, fun _ _ h ↦ ⟨h.1, h.2.1⟩⟩ hpair.1).1
      (Set.subset_union_right (by simp)))
  rcases m with ⟨⟨Z, R⟩, h1, _, h2, h3, _⟩; dsimp only at hm_eq; subst hm_eq; exact ⟨R, h1, h2, h3⟩
end FundamentalTheoremOfPrevision
end Papers.arxiv_2508_00294
