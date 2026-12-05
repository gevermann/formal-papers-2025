module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Bruni Bruno, P. Massa, E. Perracchione,
   M. Trombini, "Greedy techniques for inverse problems", arXiv:2512.04046,
   https://arxiv.org/abs/2512.04046v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Greedy Sample Selection Schemes for Linear Inverse Problems

This module formalizes the abstract inverse-problem sampling setup and the two greedy sample
selection schemes (residual-based and error-based) for reconstructing a target $x \in \mathcal{X}$
from finitely many indirect point evaluations of $y = A x \in \mathcal{Y}$, where
$A \in \mathcal{L}(\mathcal{X}, \mathcal{Y})$ is a continuous linear forward operator between
normed spaces.

Given a finite candidate node set $\Xi \subseteq \Omega$, an initial subset $S \subseteq \Xi$
(typically a singleton $\{\xi_1\}$), and either:
- a target-dependent reconstruction map $M : \mathrm{Finset}\,\Omega \to \mathcal{X}$ whose forward
  predictions are compared pointwise against $y$ via a point-evaluation map
  $\mathrm{ev} : \mathcal{Y} \to \Omega \to F$, or
- a target-independent a priori pointwise error indicator
  $\mathcal{E} : \mathrm{Finset}\,\Omega \to \Omega \to \mathbb{R}$ motivated by a multiplicative
  error split $\|y - A M_S\| \le E_{\mathrm{nodes}}(S) \cdot E_{\mathrm{target}}(y, A)$,

each greedy iteration selects a maximizer over the remaining test set $\Xi \setminus S$ until
either the maximum over $\Xi \setminus S$ drops to at most a tolerance $\tau$ or a prescribed
sample budget is reached. When run to exhaustion from $\xi_1 \in \Xi$, the greedy trajectory induces
a duplicate-free ranking of all candidate nodes in $\Xi$.

## Main declarations

- `Papers.arxiv_2512_04046.sampleOn`, `Papers.arxiv_2512_04046.eq_of_injective_forward`,
  `Papers.arxiv_2512_04046.existsUnique_of_mem_range_injective`: finite or indexed point-sampling
  operator $y|_{\Xi}$ and uniqueness of solutions to $A x = y$ under injectivity of $A$.
- `Papers.arxiv_2512_04046.pointwiseResidual`, `Papers.arxiv_2512_04046.maxResidual`,
  `Papers.arxiv_2512_04046.residualGreedyChoice`, `Papers.arxiv_2512_04046.residualGreedyStep`,
  `Papers.arxiv_2512_04046.residualGreedyRun`, `Papers.arxiv_2512_04046.residualGreedySteps`,
  `Papers.arxiv_2512_04046.residualGreedyRanking`: the residual-based greedy algorithm, tolerance
  stopping guarantee `pointwiseResidual_le_of_mem_sdiff_residualGreedyRun`, exact budgeted sample
  count `card_residualGreedySteps_singleton`, exhaustion `residualGreedySteps_exhaust`, and full
  node ranking.
- `Papers.arxiv_2512_04046.norm_sub_apply_le_of_error_split`: abstract multiplicative error-split
  principle bounding $\|y - A m\|$ via a target-independent node factor.
- `Papers.arxiv_2512_04046.maxErrorIndicator`, `Papers.arxiv_2512_04046.errorGreedyChoice`,
  `Papers.arxiv_2512_04046.errorGreedyStep`, `Papers.arxiv_2512_04046.errorGreedyRun`,
  `Papers.arxiv_2512_04046.errorGreedySteps`, `Papers.arxiv_2512_04046.errorGreedyRanking`:
  the target-independent error-based greedy algorithm, stopping guarantee
  `errInd_le_of_mem_sdiff_errorGreedyRun`, exact budgeted sample count
  `card_errorGreedySteps_singleton`, and comparison with the residual-based scheme
  `residualGreedyRun_eq_errorGreedyRun_of_eq`.
- `Papers.arxiv_2512_04046.benchmark_residualGreedyRun_fin4`,
  `Papers.arxiv_2512_04046.benchmark_residualGreedyRanking_fin4`: concrete multi-step verification
  of tolerance-stopped greedy selection and full node ranking on `Fin 4 → ℝ`.

## Source correspondence

- `mainArxive.tex`, Section 2:
  - Inverse problem formulation: `sampleOn`, `eq_of_injective_forward`,
    `existsUnique_of_mem_range_injective`, `sampleOn_ev_forward_eq`.
  - Subsection 2.1, Algorithm 1 and measurement ranking discussion:
    `pointwiseResidual`, `maxResidual`, `residualGreedyChoice`, `residualGreedyStep`,
    `residualGreedyRun`, `residualGreedySteps`, `residualGreedyRanking`, and their correctness
    theorems.
  - Subsection 2.2, multiplicative error bounds and Algorithm 2:
    `norm_sub_apply_le_of_error_split`, `maxErrorIndicator`,
    `errorGreedyChoice`, `errorGreedyStep`, `errorGreedyRun`, `errorGreedySteps`, and
    `residualGreedyRun_eq_errorGreedyRun_of_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_04046

/-! ### Inverse problem formulation and sampled forward values -/

/-- Point-sampling operator restricting a function `y : Ω → F` to a family of sample locations
`Ξ : ι → Ω`. -/
def sampleOn {ι Ω F : Type*} (Ξ : ι → Ω) (y : Ω → F) : ι → F :=
  fun i ↦ y (Ξ i)

/-- Unfolding equation for `sampleOn`. -/
theorem sampleOn_def {ι Ω F : Type*} (Ξ : ι → Ω) (y : Ω → F) :
    sampleOn Ξ y = fun i ↦ y (Ξ i) := by
  rfl

/-- Pointwise evaluation of `sampleOn` at an index `i`. -/
@[simp, grind =]
theorem sampleOn_apply {ι Ω F : Type*} (Ξ : ι → Ω) (y : Ω → F) (i : ι) :
    sampleOn Ξ y i = y (Ξ i) := by
  rfl

/-- Uniqueness of solutions to the linear inverse problem `A x = y` under injectivity of the
continuous linear forward operator `A`. -/
theorem eq_of_injective_forward {𝒳 𝒴 : Type*}
    [SeminormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳]
    [SeminormedAddCommGroup 𝒴] [NormedSpace ℝ 𝒴]
    {A : 𝒳 →L[ℝ] 𝒴} (hA : Function.Injective A) {x₁ x₂ : 𝒳} {y : 𝒴}
    (hx₁ : A x₁ = y) (hx₂ : A x₂ = y) : x₁ = x₂ :=
  hA (hx₁.trans hx₂.symm)

/-- Existence and uniqueness of a solution to `A x = y` whenever `A` is injective and `y` belongs
to the range of `A`. -/
theorem existsUnique_of_mem_range_injective {𝒳 𝒴 : Type*}
    [SeminormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳]
    [SeminormedAddCommGroup 𝒴] [NormedSpace ℝ 𝒴]
    {A : 𝒳 →L[ℝ] 𝒴} (hA : Function.Injective A) {y : 𝒴}
    (hy : y ∈ Set.range A) : ∃! x, A x = y := by
  rcases hy with ⟨x, rfl⟩
  exact ⟨x, rfl, fun x' hx' ↦ hA hx'⟩

/-- Compatibility of sampled codomain values: any solution of `A x = y` matches the sampled
observations `sampleOn Ξ (ev y)` at all sample locations `Ξ`. -/
theorem sampleOn_ev_forward_eq {ι Ω 𝒳 𝒴 F : Type*}
    [SeminormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳]
    [SeminormedAddCommGroup 𝒴] [NormedSpace ℝ 𝒴]
    (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F) (Ξ : ι → Ω) {x : 𝒳} {y : 𝒴}
    (hx : A x = y) :
    sampleOn Ξ (ev (A x)) = sampleOn Ξ (ev y) := by
  rw [hx]

/-! ### Private indicator-greedy core -/

section GreedyCore

variable {Ω : Type*}

private noncomputable def indMax [DecidableEq Ω] (ind : Finset Ω → Ω → ℝ)
    (Ξ S : Finset Ω) : ℝ :=
  if h : (Ξ \ S).Nonempty then (Ξ \ S).sup' h (ind S) else 0

private noncomputable def indChoice [DecidableEq Ω] (ind : Finset Ω → Ω → ℝ)
    {Ξ S : Finset Ω} (h : (Ξ \ S).Nonempty) : Ω :=
  (Finset.exists_mem_eq_sup' h (ind S)).choose

private theorem indChoice_mem_sdiff [DecidableEq Ω] (ind : Finset Ω → Ω → ℝ)
    {Ξ S : Finset Ω} (h : (Ξ \ S).Nonempty) :
    indChoice ind h ∈ Ξ \ S :=
  (Finset.exists_mem_eq_sup' h (ind S)).choose_spec.1

private theorem ind_indChoice [DecidableEq Ω] (ind : Finset Ω → Ω → ℝ)
    {Ξ S : Finset Ω} (h : (Ξ \ S).Nonempty) :
    ind S (indChoice ind h) = indMax ind Ξ S := by
  rw [indMax, dite_eq_left_of_eq_true (eq_true h)]
  exact (Finset.exists_mem_eq_sup' h (ind S)).choose_spec.2.symm

private theorem sdiff_insert_eq_erase [DecidableEq Ω] (Ξ S : Finset Ω) (c : Ω) :
    Ξ \ insert c S = (Ξ \ S).erase c := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
  exact ⟨fun ⟨hxΞ, hxc, hxS⟩ ↦ ⟨hxc, hxΞ, hxS⟩, fun ⟨hxc, hxΞ, hxS⟩ ↦ ⟨hxΞ, hxc, hxS⟩⟩

private theorem card_sdiff_insert_indChoice_lt [DecidableEq Ω] (ind : Finset Ω → Ω → ℝ)
    {Ξ S : Finset Ω} (h : (Ξ \ S).Nonempty) :
    (Ξ \ insert (indChoice ind h) S).card < (Ξ \ S).card := by
  rw [sdiff_insert_eq_erase]
  exact Finset.card_erase_lt_of_mem (indChoice_mem_sdiff ind h)

private noncomputable def indStep [DecidableEq Ω] (ind : Finset Ω → Ω → ℝ) (τ : ℝ)
    (Ξ S : Finset Ω) : Finset Ω :=
  if h : (Ξ \ S).Nonempty then
    if τ < indMax ind Ξ S then insert (indChoice ind h) S else S
  else
    S

private noncomputable def indRun [DecidableEq Ω] (ind : Finset Ω → Ω → ℝ) (τ : ℝ)
    (Ξ S : Finset Ω) : Finset Ω :=
  if h : (Ξ \ S).Nonempty then
    if τ < indMax ind Ξ S then
      indRun ind τ Ξ (insert (indChoice ind h) S)
    else
      S
  else
    S
termination_by (Ξ \ S).card
decreasing_by
  exact card_sdiff_insert_indChoice_lt ind h

private theorem indRun_unfold [DecidableEq Ω] (ind : Finset Ω → Ω → ℝ) (τ : ℝ)
    (Ξ S : Finset Ω) :
    indRun ind τ Ξ S =
      if (Ξ \ S).Nonempty ∧ τ < indMax ind Ξ S then
        indRun ind τ Ξ (indStep ind τ Ξ S)
      else
        S := by
  rw [indRun]
  by_cases h : (Ξ \ S).Nonempty
  · by_cases hτ : τ < indMax ind Ξ S
    · simp [indStep, h, hτ]
    · simp [h, hτ]
  · simp [h]

private theorem subset_indRun [DecidableEq Ω] (ind : Finset Ω → Ω → ℝ) (τ : ℝ)
    (Ξ S : Finset Ω) : S ⊆ indRun ind τ Ξ S := by
  suffices ∀ n (T : Finset Ω), (Ξ \ T).card = n → T ⊆ indRun ind τ Ξ T from
    this (Ξ \ S).card S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hn
    rw [indRun]
    split_ifs with h hτ
    · exact (Finset.subset_insert _ _).trans
        (ih _ (hn ▸ card_sdiff_insert_indChoice_lt ind h) _ rfl)
    · exact Finset.Subset.rfl
    · exact Finset.Subset.rfl

private theorem indRun_subset [DecidableEq Ω] (ind : Finset Ω → Ω → ℝ) (τ : ℝ)
    {Ξ S : Finset Ω} (hS : S ⊆ Ξ) : indRun ind τ Ξ S ⊆ Ξ := by
  suffices ∀ n (T : Finset Ω), (Ξ \ T).card = n → T ⊆ Ξ → indRun ind τ Ξ T ⊆ Ξ from
    this (Ξ \ S).card S rfl hS
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hn hT
    rw [indRun]
    split_ifs with h hτ
    · have hc : indChoice ind h ∈ Ξ := (Finset.mem_sdiff.mp (indChoice_mem_sdiff ind h)).1
      exact ih _ (hn ▸ card_sdiff_insert_indChoice_lt ind h) _ rfl (Finset.insert_subset hc hT)
    · exact hT
    · exact hT

private theorem ind_le_of_mem_sdiff_indRun [DecidableEq Ω] (ind : Finset Ω → Ω → ℝ) (τ : ℝ)
    (Ξ S : Finset Ω) {ξ : Ω} (hξ : ξ ∈ Ξ \ indRun ind τ Ξ S) :
    ind (indRun ind τ Ξ S) ξ ≤ τ := by
  suffices ∀ n (T : Finset Ω), (Ξ \ T).card = n →
      ∀ z ∈ Ξ \ indRun ind τ Ξ T, ind (indRun ind τ Ξ T) z ≤ τ from
    this (Ξ \ S).card S rfl ξ hξ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hn z hz
    rw [indRun] at hz ⊢
    split_ifs at hz ⊢ with h hτ
    · exact ih _ (hn ▸ card_sdiff_insert_indChoice_lt ind h) _ rfl z hz
    · have hle : indMax ind Ξ T ≤ τ := not_lt.mp hτ
      rw [indMax, dite_eq_left_of_eq_true (eq_true h)] at hle
      exact (Finset.le_sup' (ind T) hz).trans hle
    · exact False.elim (h ⟨z, hz⟩)

private theorem indRun_eq_self_of_le [DecidableEq Ω] (ind : Finset Ω → Ω → ℝ) (τ : ℝ)
    {Ξ S : Finset Ω} (h : (Ξ \ S).Nonempty → indMax ind Ξ S ≤ τ) :
    indRun ind τ Ξ S = S := by
  rw [indRun]
  split_ifs with hne hτ
  · exact False.elim ((not_lt_of_ge (h hne)) hτ)
  · rfl
  · rfl

private theorem choose_congr {p₁ p₂ : Ω → Prop} (hp : p₁ = p₂)
    (h₁ : ∃ x, p₁ x) (h₂ : ∃ x, p₂ x) : h₁.choose = h₂.choose := by
  subst hp
  rfl

private theorem indRun_congr [DecidableEq Ω] {ind₁ ind₂ : Finset Ω → Ω → ℝ} (τ : ℝ)
    {Ξ S : Finset Ω} (hS : S ⊆ Ξ)
    (heq : ∀ T, S ⊆ T → T ⊆ Ξ → ∀ ξ ∈ Ξ \ T, ind₁ T ξ = ind₂ T ξ) :
    indRun ind₁ τ Ξ S = indRun ind₂ τ Ξ S := by
  suffices ∀ n (T : Finset Ω), (Ξ \ T).card = n → S ⊆ T → T ⊆ Ξ →
      indRun ind₁ τ Ξ T = indRun ind₂ τ Ξ T from
    this (Ξ \ S).card S rfl Finset.Subset.rfl hS
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hn hST hTΞ
    have hmax : indMax ind₁ Ξ T = indMax ind₂ Ξ T := by
      unfold indMax
      split_ifs with hne
      · exact Finset.sup'_congr hne rfl (fun ξ hξ ↦ heq T hST hTΞ ξ hξ)
      · rfl
    rw [indRun, indRun, hmax]
    split_ifs with hne hτ
    · have hch : indChoice ind₁ hne = indChoice ind₂ hne := by
        unfold indChoice
        have hfun : ∀ ξ ∈ Ξ \ T, ind₁ T ξ = ind₂ T ξ := heq T hST hTΞ
        have hsup : (Ξ \ T).sup' hne (ind₁ T) = (Ξ \ T).sup' hne (ind₂ T) :=
          Finset.sup'_congr hne rfl (fun ξ hξ ↦ hfun ξ hξ)
        refine choose_congr ?_ _ _
        funext i
        refine propext ⟨fun ⟨hi, he⟩ ↦ ⟨hi, ?_⟩, fun ⟨hi, he⟩ ↦ ⟨hi, ?_⟩⟩
        · rw [← hsup, he, hfun i hi]
        · rw [hsup, he, ← hfun i hi]
      rw [hch]
      have hcΞ : indChoice ind₂ hne ∈ Ξ :=
        (Finset.mem_sdiff.mp (indChoice_mem_sdiff ind₂ hne)).1
      exact ih _ (hn ▸ card_sdiff_insert_indChoice_lt ind₂ hne) _ rfl
        (hST.trans (Finset.subset_insert _ _)) (Finset.insert_subset hcΞ hTΞ)
    · rfl
    · rfl

private noncomputable def indSteps [DecidableEq Ω] (ind : Finset Ω → Ω → ℝ)
    (Ξ S : Finset Ω) : ℕ → Finset Ω
  | 0 => S
  | k + 1 =>
    if h : (Ξ \ S).Nonempty then
      indSteps ind Ξ (insert (indChoice ind h) S) k
    else
      S

private theorem subset_indSteps [DecidableEq Ω] (ind : Finset Ω → Ω → ℝ)
    (Ξ S : Finset Ω) (k : ℕ) : S ⊆ indSteps ind Ξ S k := by
  induction k generalizing S with
  | zero => exact Finset.Subset.rfl
  | succ k ih =>
    rw [indSteps]
    split_ifs with h
    · exact (Finset.subset_insert _ _).trans (ih _)
    · exact Finset.Subset.rfl

private theorem indSteps_subset [DecidableEq Ω] (ind : Finset Ω → Ω → ℝ)
    {Ξ S : Finset Ω} (hS : S ⊆ Ξ) (k : ℕ) : indSteps ind Ξ S k ⊆ Ξ := by
  induction k generalizing S with
  | zero => exact hS
  | succ k ih =>
    rw [indSteps]
    split_ifs with h
    · have hc : indChoice ind h ∈ Ξ := (Finset.mem_sdiff.mp (indChoice_mem_sdiff ind h)).1
      exact ih (Finset.insert_subset hc hS)
    · exact hS

private theorem card_indSteps [DecidableEq Ω] (ind : Finset Ω → Ω → ℝ)
    {Ξ S : Finset Ω} {k : ℕ} (hk : k ≤ (Ξ \ S).card) :
    (indSteps ind Ξ S k).card = S.card + k := by
  induction k generalizing S with
  | zero => simp [indSteps]
  | succ k ih =>
    have hpos : 0 < (Ξ \ S).card := Nat.lt_of_lt_of_le (Nat.succ_pos k) hk
    have hne : (Ξ \ S).Nonempty := Finset.card_pos.mp hpos
    rw [indSteps, dite_eq_left_of_eq_true (eq_true hne)]
    have hmem : indChoice ind hne ∈ Ξ \ S := indChoice_mem_sdiff ind hne
    have hnotMem : indChoice ind hne ∉ S := (Finset.mem_sdiff.mp hmem).2
    have hcard_sdiff : (Ξ \ insert (indChoice ind hne) S).card = (Ξ \ S).card - 1 := by
      rw [sdiff_insert_eq_erase, Finset.card_erase_of_mem hmem]
    have hk' : k ≤ (Ξ \ insert (indChoice ind hne) S).card := by omega
    rw [ih hk', Finset.card_insert_of_notMem hnotMem]
    omega

private noncomputable def indRank [DecidableEq Ω] (ind : Finset Ω → Ω → ℝ)
    (Ξ S : Finset Ω) : List Ω :=
  if h : (Ξ \ S).Nonempty then
    let c := indChoice ind h
    c :: indRank ind Ξ (insert c S)
  else
    []
termination_by (Ξ \ S).card
decreasing_by
  exact card_sdiff_insert_indChoice_lt ind h

private theorem mem_indRank_iff [DecidableEq Ω] (ind : Finset Ω → Ω → ℝ)
    (Ξ S : Finset Ω) (ξ : Ω) :
    ξ ∈ indRank ind Ξ S ↔ ξ ∈ Ξ \ S := by
  suffices ∀ n (T : Finset Ω), (Ξ \ T).card = n → ∀ z, z ∈ indRank ind Ξ T ↔ z ∈ Ξ \ T from
    this (Ξ \ S).card S rfl ξ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hn z
    rw [indRank]
    split_ifs with h
    · simp only [List.mem_cons]
      rw [ih _ (hn ▸ card_sdiff_insert_indChoice_lt ind h) _ rfl z]
      have hc : indChoice ind h ∈ Ξ \ T := indChoice_mem_sdiff ind h
      rcases Finset.mem_sdiff.mp hc with ⟨hcΞ, hcT⟩
      simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
      refine ⟨?_, ?_⟩
      · rintro (rfl | ⟨hzΞ, _, hzT⟩)
        · exact ⟨hcΞ, hcT⟩
        · exact ⟨hzΞ, hzT⟩
      · rintro ⟨hzΞ, hzT⟩
        by_cases hzc : z = indChoice ind h
        · exact Or.inl hzc
        · exact Or.inr ⟨hzΞ, hzc, hzT⟩
    · simp only [List.not_mem_nil, false_iff]
      intro hz
      exact h ⟨z, hz⟩

private theorem indRank_nodup [DecidableEq Ω] (ind : Finset Ω → Ω → ℝ)
    (Ξ S : Finset Ω) : (indRank ind Ξ S).Nodup := by
  suffices ∀ n (T : Finset Ω), (Ξ \ T).card = n → (indRank ind Ξ T).Nodup from
    this (Ξ \ S).card S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hn
    rw [indRank]
    split_ifs with h
    · rw [List.nodup_cons]
      refine ⟨?_, ih _ (hn ▸ card_sdiff_insert_indChoice_lt ind h) _ rfl⟩
      rw [mem_indRank_iff]
      simp
    · exact List.nodup_nil

private theorem length_indRank [DecidableEq Ω] (ind : Finset Ω → Ω → ℝ)
    (Ξ S : Finset Ω) : (indRank ind Ξ S).length = (Ξ \ S).card := by
  suffices ∀ n (T : Finset Ω), (Ξ \ T).card = n → (indRank ind Ξ T).length = (Ξ \ T).card from
    this (Ξ \ S).card S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hn
    rw [indRank]
    split_ifs with h
    · simp only [List.length_cons]
      rw [ih _ (hn ▸ card_sdiff_insert_indChoice_lt ind h) _ rfl, sdiff_insert_eq_erase,
        Finset.card_erase_of_mem (indChoice_mem_sdiff ind h)]
      have hpos : 0 < (Ξ \ T).card := Finset.card_pos.mpr h
      omega
    · simp only [List.length_nil]
      exact (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h)).symm

private theorem union_take_indRank_toFinset [DecidableEq Ω] (ind : Finset Ω → Ω → ℝ)
    (Ξ S : Finset Ω) (k : ℕ) :
    S ∪ ((indRank ind Ξ S).take k).toFinset = indSteps ind Ξ S k := by
  induction k generalizing S with
  | zero => simp [indSteps]
  | succ k ih =>
    rw [indRank, indSteps]
    split_ifs with h
    · simp only [List.take_succ_cons, List.toFinset_cons]
      have hunion : S ∪ insert (indChoice ind h)
          ((indRank ind Ξ (insert (indChoice ind h) S)).take k).toFinset =
          insert (indChoice ind h) S ∪
            ((indRank ind Ξ (insert (indChoice ind h) S)).take k).toFinset := by
        ext x
        simp [or_left_comm]
      rw [hunion, ih]
    · simp

end GreedyCore

/-! ### Residual-based greedy algorithm -/

section ResidualGreedy

variable {Ω 𝒳 𝒴 F : Type*}
  [SeminormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳]
  [SeminormedAddCommGroup 𝒴] [NormedSpace ℝ 𝒴]
  [SeminormedAddCommGroup F]

/-- Pointwise residual `‖ev y ξ - ev (A (M S)) ξ‖` at a sample location `ξ` comparing the target
data `y` with the forward image `A (M S)` of the model reconstructed from `S`. -/
def pointwiseResidual (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F) (y : 𝒴)
    (M : Finset Ω → 𝒳) (S : Finset Ω) (ξ : Ω) : ℝ :=
  ‖ev y ξ - ev (A (M S)) ξ‖

/-- Function-level unfolding equation for `pointwiseResidual`. -/
theorem pointwiseResidual_def (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F) (y : 𝒴)
    (M : Finset Ω → 𝒳) :
    pointwiseResidual A ev y M = fun S ξ ↦ ‖ev y ξ - ev (A (M S)) ξ‖ := by
  rfl

/-- Pointwise evaluation of `pointwiseResidual`. -/
@[simp, grind =]
theorem pointwiseResidual_apply (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F) (y : 𝒴)
    (M : Finset Ω → 𝒳) (S : Finset Ω) (ξ : Ω) :
    pointwiseResidual A ev y M S ξ = ‖ev y ξ - ev (A (M S)) ξ‖ := by
  rfl

/-- Nonnegativity of the pointwise residual. -/
theorem pointwiseResidual_nonneg (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F) (y : 𝒴)
    (M : Finset Ω → 𝒳) (S : Finset Ω) (ξ : Ω) :
    0 ≤ pointwiseResidual A ev y M S ξ :=
  norm_nonneg _

/-- The pointwise residual vanishes everywhere whenever `A (M S) = y`. -/
theorem pointwiseResidual_eq_zero_of_apply_eq (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F) (y : 𝒴)
    (M : Finset Ω → 𝒳) {S : Finset Ω} (h : A (M S) = y) (ξ : Ω) :
    pointwiseResidual A ev y M S ξ = 0 := by
  simp [h]

/-- For real-valued point evaluations (`F = ℝ`), the pointwise residual equals the absolute
difference `|ev y ξ - ev (A (M S)) ξ|`. -/
theorem pointwiseResidual_real_eq_abs (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → ℝ) (y : 𝒴)
    (M : Finset Ω → 𝒳) (S : Finset Ω) (ξ : Ω) :
    pointwiseResidual A ev y M S ξ = |ev y ξ - ev (A (M S)) ξ| := by
  rw [pointwiseResidual_apply, Real.norm_eq_abs]

/-- Maximum pointwise residual over the remaining candidate set `Ξ \ S`, defaulting to `0` when
`Ξ \ S` is empty. -/
noncomputable def maxResidual (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F) (y : 𝒴)
    (M : Finset Ω → 𝒳) (Ξ S : Finset Ω) : ℝ :=
  @indMax Ω (Classical.decEq Ω) (pointwiseResidual A ev y M) Ξ S

/-- Explicit characterization of `maxResidual` on `Ξ \ S`. -/
theorem maxResidual_def [DecidableEq Ω] (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F) (y : 𝒴)
    (M : Finset Ω → 𝒳) (Ξ S : Finset Ω) :
    maxResidual A ev y M Ξ S =
      if h : (Ξ \ S).Nonempty then (Ξ \ S).sup' h (pointwiseResidual A ev y M S) else 0 := by
  obtain rfl := Subsingleton.elim ‹DecidableEq Ω› (Classical.decEq Ω)
  rfl

/-- When the remaining test set `Ξ \ S` is empty, `maxResidual` equals `0`. -/
theorem maxResidual_of_sdiff_eq_empty [DecidableEq Ω] (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F)
    (y : 𝒴) (M : Finset Ω → 𝒳) {Ξ S : Finset Ω} (h : Ξ \ S = ∅) :
    maxResidual A ev y M Ξ S = 0 := by
  rw [maxResidual_def, h]
  simp

/-- Nonnegativity of `maxResidual`. -/
theorem maxResidual_nonneg (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F) (y : 𝒴)
    (M : Finset Ω → 𝒳) (Ξ S : Finset Ω) :
    0 ≤ maxResidual A ev y M Ξ S := by
  classical
  rw [maxResidual_def]
  split_ifs with h
  · rcases h with ⟨ξ, hξ⟩
    exact (pointwiseResidual_nonneg A ev y M S ξ).trans (Finset.le_sup' _ hξ)
  · exact le_rfl

/-- Every remaining candidate `ξ ∈ Ξ \ S` has pointwise residual at most `maxResidual`. -/
theorem pointwiseResidual_le_maxResidual [DecidableEq Ω] (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F)
    (y : 𝒴) (M : Finset Ω → 𝒳) {Ξ S : Finset Ω} {ξ : Ω} (hξ : ξ ∈ Ξ \ S) :
    pointwiseResidual A ev y M S ξ ≤ maxResidual A ev y M Ξ S := by
  have hne : (Ξ \ S).Nonempty := ⟨ξ, hξ⟩
  rw [maxResidual_def, dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.le_sup' (pointwiseResidual A ev y M S) hξ

/-- Attainment of `maxResidual` on any nonempty remaining test set `Ξ \ S`. -/
theorem exists_mem_sdiff_eq_maxResidual [DecidableEq Ω] (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F)
    (y : 𝒴) (M : Finset Ω → 𝒳) {Ξ S : Finset Ω} (h : (Ξ \ S).Nonempty) :
    ∃ ξ ∈ Ξ \ S, pointwiseResidual A ev y M S ξ = maxResidual A ev y M Ξ S := by
  rw [maxResidual_def, dite_eq_left_of_eq_true (eq_true h)]
  rcases Finset.exists_mem_eq_sup' h (pointwiseResidual A ev y M S) with ⟨ξ, hξ, heq⟩
  exact ⟨ξ, hξ, heq.symm⟩

/-- Upper-bound characterization of `maxResidual` on a nonempty remaining test set `Ξ \ S`. -/
theorem maxResidual_le_iff [DecidableEq Ω] (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F)
    (y : 𝒴) (M : Finset Ω → 𝒳) {Ξ S : Finset Ω} (h : (Ξ \ S).Nonempty) {τ : ℝ} :
    maxResidual A ev y M Ξ S ≤ τ ↔
      ∀ ξ ∈ Ξ \ S, pointwiseResidual A ev y M S ξ ≤ τ := by
  rw [maxResidual_def, dite_eq_left_of_eq_true (eq_true h), Finset.sup'_le_iff]

/-- Greedy maximizer selection choosing a test node in `Ξ \ S` that attains `maxResidual`. -/
noncomputable def residualGreedyChoice [DecidableEq Ω] (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F)
    (y : 𝒴) (M : Finset Ω → 𝒳) {Ξ S : Finset Ω} (h : (Ξ \ S).Nonempty) : Ω :=
  indChoice (pointwiseResidual A ev y M) h

/-- The residual-greedy choice belongs to `Ξ \ S`. -/
theorem residualGreedyChoice_mem_sdiff [DecidableEq Ω] (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F)
    (y : 𝒴) (M : Finset Ω → 𝒳) {Ξ S : Finset Ω} (h : (Ξ \ S).Nonempty) :
    residualGreedyChoice A ev y M h ∈ Ξ \ S :=
  indChoice_mem_sdiff (pointwiseResidual A ev y M) h

/-- The residual-greedy choice belongs to the candidate set `Ξ`. -/
theorem residualGreedyChoice_mem [DecidableEq Ω] (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F)
    (y : 𝒴) (M : Finset Ω → 𝒳) {Ξ S : Finset Ω} (h : (Ξ \ S).Nonempty) :
    residualGreedyChoice A ev y M h ∈ Ξ :=
  (Finset.mem_sdiff.mp (residualGreedyChoice_mem_sdiff A ev y M h)).1

/-- The residual-greedy choice is strictly new (not already in `S`). -/
theorem residualGreedyChoice_notMem [DecidableEq Ω] (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F)
    (y : 𝒴) (M : Finset Ω → 𝒳) {Ξ S : Finset Ω} (h : (Ξ \ S).Nonempty) :
    residualGreedyChoice A ev y M h ∉ S :=
  (Finset.mem_sdiff.mp (residualGreedyChoice_mem_sdiff A ev y M h)).2

/-- Maximality specification of `residualGreedyChoice`: it attains `maxResidual` and dominates the
pointwise residual over all `ξ ∈ Ξ \ S`. -/
theorem residualGreedyChoice_spec [DecidableEq Ω] (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F)
    (y : 𝒴) (M : Finset Ω → 𝒳) {Ξ S : Finset Ω} (h : (Ξ \ S).Nonempty) :
    pointwiseResidual A ev y M S (residualGreedyChoice A ev y M h) =
        maxResidual A ev y M Ξ S ∧
      ∀ ξ ∈ Ξ \ S,
        pointwiseResidual A ev y M S ξ ≤
          pointwiseResidual A ev y M S (residualGreedyChoice A ev y M h) := by
  have heq : pointwiseResidual A ev y M S (residualGreedyChoice A ev y M h) =
      maxResidual A ev y M Ξ S := by
    obtain rfl := Subsingleton.elim ‹DecidableEq Ω› (Classical.decEq Ω)
    exact @ind_indChoice Ω (Classical.decEq Ω) (pointwiseResidual A ev y M) Ξ S h
  refine ⟨heq, fun ξ hξ ↦ ?_⟩
  rw [heq]
  exact pointwiseResidual_le_maxResidual A ev y M hξ

/-- Single tolerance-checked step of the residual-based greedy algorithm: inserts
`residualGreedyChoice` into `S` when `Ξ \ S` is nonempty and `maxResidual` exceeds `τ`, and leaves
`S` unchanged otherwise. -/
noncomputable def residualGreedyStep (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F) (y : 𝒴)
    (M : Finset Ω → 𝒳) (τ : ℝ) (Ξ S : Finset Ω) : Finset Ω :=
  @indStep Ω (Classical.decEq Ω) (pointwiseResidual A ev y M) τ Ξ S

/-- Explicit conditional formula for `residualGreedyStep`. -/
theorem residualGreedyStep_def [DecidableEq Ω] (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F)
    (y : 𝒴) (M : Finset Ω → 𝒳) (τ : ℝ) (Ξ S : Finset Ω) :
    residualGreedyStep A ev y M τ Ξ S =
      if h : (Ξ \ S).Nonempty then
        if τ < maxResidual A ev y M Ξ S then insert (residualGreedyChoice A ev y M h) S else S
      else
        S := by
  obtain rfl := Subsingleton.elim ‹DecidableEq Ω› (Classical.decEq Ω)
  rfl

/-- Tolerance-driven residual-based greedy loop iterating `residualGreedyStep` until either
`Ξ \ S` is exhausted or `maxResidual ≤ τ`. -/
noncomputable def residualGreedyRun (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F) (y : 𝒴)
    (M : Finset Ω → 𝒳) (τ : ℝ) (Ξ S : Finset Ω) : Finset Ω :=
  @indRun Ω (Classical.decEq Ω) (pointwiseResidual A ev y M) τ Ξ S

/-- One-step unfolding equation for `residualGreedyRun`. -/
theorem residualGreedyRun_def [DecidableEq Ω] (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F)
    (y : 𝒴) (M : Finset Ω → 𝒳) (τ : ℝ) (Ξ S : Finset Ω) :
    residualGreedyRun A ev y M τ Ξ S =
      if (Ξ \ S).Nonempty ∧ τ < maxResidual A ev y M Ξ S then
        residualGreedyRun A ev y M τ Ξ (residualGreedyStep A ev y M τ Ξ S)
      else
        S := by
  obtain rfl := Subsingleton.elim ‹DecidableEq Ω› (Classical.decEq Ω)
  exact @indRun_unfold Ω (Classical.decEq Ω) (pointwiseResidual A ev y M) τ Ξ S

/-- The residual-based greedy loop preserves all initial sample points in `S`. -/
theorem subset_residualGreedyRun (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F) (y : 𝒴)
    (M : Finset Ω → 𝒳) (τ : ℝ) (Ξ S : Finset Ω) :
    S ⊆ residualGreedyRun A ev y M τ Ξ S :=
  @subset_indRun Ω (Classical.decEq Ω) (pointwiseResidual A ev y M) τ Ξ S

/-- If the initial set `S` is contained in `Ξ`, then the output of `residualGreedyRun` is contained
in `Ξ`. -/
theorem residualGreedyRun_subset (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F) (y : 𝒴)
    (M : Finset Ω → 𝒳) (τ : ℝ) {Ξ S : Finset Ω} (hS : S ⊆ Ξ) :
    residualGreedyRun A ev y M τ Ξ S ⊆ Ξ :=
  @indRun_subset Ω (Classical.decEq Ω) (pointwiseResidual A ev y M) τ Ξ S hS

/-- Stopping guarantee for `residualGreedyRun`: upon termination, every unselected candidate node in
`Ξ \ residualGreedyRun A ev y M τ Ξ S` has pointwise residual at most `τ`. -/
theorem pointwiseResidual_le_of_mem_sdiff_residualGreedyRun [DecidableEq Ω]
    (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F) (y : 𝒴) (M : Finset Ω → 𝒳) (τ : ℝ)
    (Ξ S : Finset Ω) {ξ : Ω}
    (hξ : ξ ∈ Ξ \ residualGreedyRun A ev y M τ Ξ S) :
    pointwiseResidual A ev y M (residualGreedyRun A ev y M τ Ξ S) ξ ≤ τ := by
  obtain rfl := Subsingleton.elim ‹DecidableEq Ω› (Classical.decEq Ω)
  exact @ind_le_of_mem_sdiff_indRun Ω (Classical.decEq Ω)
    (pointwiseResidual A ev y M) τ Ξ S ξ hξ

/-- Immediate termination of `residualGreedyRun` when the initial maximum residual is at most
`τ`. -/
theorem residualGreedyRun_eq_self_of_maxResidual_le [DecidableEq Ω]
    (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F) (y : 𝒴) (M : Finset Ω → 𝒳) (τ : ℝ)
    {Ξ S : Finset Ω} (h : (Ξ \ S).Nonempty → maxResidual A ev y M Ξ S ≤ τ) :
    residualGreedyRun A ev y M τ Ξ S = S := by
  obtain rfl := Subsingleton.elim ‹DecidableEq Ω› (Classical.decEq Ω)
  exact @indRun_eq_self_of_le Ω (Classical.decEq Ω) (pointwiseResidual A ev y M) τ Ξ S h

/-- Starting `residualGreedyRun` from a singleton `{ξ₁}` retains `ξ₁` in the selected set. -/
theorem residualGreedyRun_singleton_mem (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F) (y : 𝒴)
    (M : Finset Ω → 𝒳) (τ : ℝ) (Ξ : Finset Ω) (ξ₁ : Ω) :
    ξ₁ ∈ residualGreedyRun A ev y M τ Ξ {ξ₁} :=
  subset_residualGreedyRun A ev y M τ Ξ {ξ₁} (Finset.mem_singleton_self ξ₁)

/-- Starting `residualGreedyRun` from `ξ₁ ∈ Ξ` produces a subset of `Ξ` containing `ξ₁`. -/
theorem residualGreedyRun_singleton_subset (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F) (y : 𝒴)
    (M : Finset Ω → 𝒳) (τ : ℝ) {Ξ : Finset Ω} {ξ₁ : Ω} (hξ₁ : ξ₁ ∈ Ξ) :
    residualGreedyRun A ev y M τ Ξ {ξ₁} ⊆ Ξ :=
  residualGreedyRun_subset A ev y M τ (Finset.singleton_subset_iff.mpr hξ₁)

/-- Fixed-budget residual-based greedy iteration performing `k` greedy insertions while `Ξ \ S`
remains nonempty. -/
noncomputable def residualGreedySteps (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F) (y : 𝒴)
    (M : Finset Ω → 𝒳) (Ξ S : Finset Ω) (k : ℕ) : Finset Ω :=
  @indSteps Ω (Classical.decEq Ω) (pointwiseResidual A ev y M) Ξ S k

/-- Zero steps of `residualGreedySteps` return `S`. -/
@[simp, grind =]
theorem residualGreedySteps_zero (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F) (y : 𝒴)
    (M : Finset Ω → 𝒳) (Ξ S : Finset Ω) :
    residualGreedySteps A ev y M Ξ S 0 = S := by
  rfl

/-- Successor recursion equation for `residualGreedySteps`. -/
theorem residualGreedySteps_succ [DecidableEq Ω] (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F)
    (y : 𝒴) (M : Finset Ω → 𝒳) (Ξ S : Finset Ω) (k : ℕ) :
    residualGreedySteps A ev y M Ξ S (k + 1) =
      if h : (Ξ \ S).Nonempty then
        residualGreedySteps A ev y M Ξ (insert (residualGreedyChoice A ev y M h) S) k
      else
        S := by
  obtain rfl := Subsingleton.elim ‹DecidableEq Ω› (Classical.decEq Ω)
  rfl

/-- Monotonicity of `residualGreedySteps` with respect to the initial set `S`. -/
theorem subset_residualGreedySteps (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F) (y : 𝒴)
    (M : Finset Ω → 𝒳) (Ξ S : Finset Ω) (k : ℕ) :
    S ⊆ residualGreedySteps A ev y M Ξ S k :=
  @subset_indSteps Ω (Classical.decEq Ω) (pointwiseResidual A ev y M) Ξ S k

/-- `residualGreedySteps` stays inside `Ξ` whenever `S ⊆ Ξ`. -/
theorem residualGreedySteps_subset (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F) (y : 𝒴)
    (M : Finset Ω → 𝒳) {Ξ S : Finset Ω} (hS : S ⊆ Ξ) (k : ℕ) :
    residualGreedySteps A ev y M Ξ S k ⊆ Ξ :=
  @indSteps_subset Ω (Classical.decEq Ω) (pointwiseResidual A ev y M) Ξ S hS k

/-- Exact cardinality of the budgeted residual-greedy subset: starting from `{ξ₁}` with `ξ₁ ∈ Ξ`,
running `n - 1` greedy insertions yields a subset of `Ξ` of cardinality `n` for
`1 ≤ n ≤ Ξ.card`. -/
theorem card_residualGreedySteps_singleton (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F) (y : 𝒴)
    (M : Finset Ω → 𝒳) {Ξ : Finset Ω} {ξ₁ : Ω} {n : ℕ}
    (hξ₁ : ξ₁ ∈ Ξ) (hn₁ : 1 ≤ n) (hn₂ : n ≤ Ξ.card) :
    (residualGreedySteps A ev y M Ξ {ξ₁} (n - 1)).card = n := by
  classical
  have hsdiff : (Ξ \ {ξ₁}).card = Ξ.card - 1 := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hξ₁]
  have hk : n - 1 ≤ (Ξ \ {ξ₁}).card := by omega
  have hcard := card_indSteps (pointwiseResidual A ev y M) hk
  change (indSteps (pointwiseResidual A ev y M) Ξ {ξ₁} (n - 1)).card = n
  rw [hcard, Finset.card_singleton]
  omega

/-- Running `Ξ.card - 1` greedy insertions from `ξ₁ ∈ Ξ` exhausts the entire candidate set `Ξ`. -/
theorem residualGreedySteps_exhaust (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F) (y : 𝒴)
    (M : Finset Ω → 𝒳) {Ξ : Finset Ω} {ξ₁ : Ω} (hξ₁ : ξ₁ ∈ Ξ) :
    residualGreedySteps A ev y M Ξ {ξ₁} (Ξ.card - 1) = Ξ := by
  have hsub : residualGreedySteps A ev y M Ξ {ξ₁} (Ξ.card - 1) ⊆ Ξ :=
    residualGreedySteps_subset A ev y M (Finset.singleton_subset_iff.mpr hξ₁) (Ξ.card - 1)
  have hpos : 1 ≤ Ξ.card := Finset.card_pos.mpr ⟨ξ₁, hξ₁⟩
  have hcard : (residualGreedySteps A ev y M Ξ {ξ₁} (Ξ.card - 1)).card = Ξ.card :=
    card_residualGreedySteps_singleton A ev y M hξ₁ hpos le_rfl
  exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)

/-- Full greedy node ranking of `Ξ` induced by running the residual-based greedy selection without a
stopping tolerance from an initial node `ξ₁`. -/
noncomputable def residualGreedyRanking (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F) (y : 𝒴)
    (M : Finset Ω → 𝒳) (Ξ : Finset Ω) (ξ₁ : Ω) : List Ω := by
  classical
  exact if ξ₁ ∈ Ξ then
    ξ₁ :: indRank (pointwiseResidual A ev y M) Ξ {ξ₁}
  else
    indRank (pointwiseResidual A ev y M) Ξ ∅

/-- The residual-greedy ranking list contains no duplicate nodes. -/
theorem residualGreedyRanking_nodup (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F) (y : 𝒴)
    (M : Finset Ω → 𝒳) (Ξ : Finset Ω) (ξ₁ : Ω) :
    (residualGreedyRanking A ev y M Ξ ξ₁).Nodup := by
  classical
  unfold residualGreedyRanking
  split_ifs with hξ₁
  · rw [List.nodup_cons, mem_indRank_iff]
    exact ⟨by simp, indRank_nodup (pointwiseResidual A ev y M) Ξ {ξ₁}⟩
  · exact indRank_nodup (pointwiseResidual A ev y M) Ξ ∅

/-- Membership in `residualGreedyRanking` coincides with membership in `Ξ`. -/
theorem mem_residualGreedyRanking_iff (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F) (y : 𝒴)
    (M : Finset Ω → 𝒳) (Ξ : Finset Ω) (ξ₁ ξ : Ω) :
    ξ ∈ residualGreedyRanking A ev y M Ξ ξ₁ ↔ ξ ∈ Ξ := by
  classical
  unfold residualGreedyRanking
  split_ifs with hξ₁
  · simp only [List.mem_cons, mem_indRank_iff, Finset.mem_sdiff, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨hξ, _⟩)
      · exact hξ₁
      · exact hξ
    · intro hξ
      by_cases h : ξ = ξ₁
      · exact Or.inl h
      · exact Or.inr ⟨hξ, h⟩
  · rw [mem_indRank_iff]
    simp

/-- The length of `residualGreedyRanking` equals `Ξ.card`. -/
theorem length_residualGreedyRanking (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F) (y : 𝒴)
    (M : Finset Ω → 𝒳) (Ξ : Finset Ω) (ξ₁ : Ω) :
    (residualGreedyRanking A ev y M Ξ ξ₁).length = Ξ.card := by
  classical
  unfold residualGreedyRanking
  split_ifs with hξ₁
  · simp only [List.length_cons, length_indRank, Finset.sdiff_singleton_eq_erase,
      Finset.card_erase_of_mem hξ₁]
    have hpos : 1 ≤ Ξ.card := Finset.card_pos.mpr ⟨ξ₁, hξ₁⟩
    omega
  · rw [length_indRank, Finset.sdiff_empty]

/-- Prefix correspondence: when `ξ₁ ∈ Ξ`, the first `k + 1` elements of `residualGreedyRanking`
form the `k`-step greedy node set `residualGreedySteps A ev y M Ξ {ξ₁} k`. -/
theorem take_residualGreedyRanking_toFinset [DecidableEq Ω] (A : 𝒳 →L[ℝ] 𝒴)
    (ev : 𝒴 → Ω → F) (y : 𝒴) (M : Finset Ω → 𝒳) {Ξ : Finset Ω} {ξ₁ : Ω}
    (hξ₁ : ξ₁ ∈ Ξ) (k : ℕ) :
    ((residualGreedyRanking A ev y M Ξ ξ₁).take (k + 1)).toFinset =
      residualGreedySteps A ev y M Ξ {ξ₁} k := by
  obtain rfl := Subsingleton.elim ‹DecidableEq Ω› (Classical.decEq Ω)
  classical
  unfold residualGreedyRanking residualGreedySteps
  simp only [hξ₁, ite_true, List.take_succ_cons, List.toFinset_cons]
  have heq : insert ξ₁ ((indRank (pointwiseResidual A ev y M) Ξ {ξ₁}).take k).toFinset =
      ({ξ₁} : Finset Ω) ∪ ((indRank (pointwiseResidual A ev y M) Ξ {ξ₁}).take k).toFinset := by
    ext x
    simp
  rw [heq, union_take_indRank_toFinset]

end ResidualGreedy

/-! ### Multiplicative error splitting and error-based greedy algorithm -/

section ErrorGreedy

variable {Ω : Type*}

/-- Maximum of an a priori pointwise error indicator `errInd S` over the remaining candidate set
`Ξ \ S`, defaulting to `0` when `Ξ \ S` is empty. -/
noncomputable def maxErrorIndicator (errInd : Finset Ω → Ω → ℝ) (Ξ S : Finset Ω) : ℝ :=
  @indMax Ω (Classical.decEq Ω) errInd Ξ S

/-- Explicit characterization of `maxErrorIndicator` on `Ξ \ S`. -/
theorem maxErrorIndicator_def [DecidableEq Ω] (errInd : Finset Ω → Ω → ℝ) (Ξ S : Finset Ω) :
    maxErrorIndicator errInd Ξ S =
      if h : (Ξ \ S).Nonempty then (Ξ \ S).sup' h (errInd S) else 0 := by
  obtain rfl := Subsingleton.elim ‹DecidableEq Ω› (Classical.decEq Ω)
  rfl

/-- Multiplicative error-splitting bound: if the forward reconstruction residual
`‖y - A m‖` factors into a target-independent node-and-basis factor `E_nodes S` and a nonnegative
target-and-operator factor `E_target y A`, and `E_nodes S` is dominated by
`maxErrorIndicator errInd Ξ S`, then `‖y - A m‖ ≤ maxErrorIndicator errInd Ξ S * E_target y A`. -/
theorem norm_sub_apply_le_of_error_split {Ω 𝒳 𝒴 : Type*}
    [SeminormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳]
    [SeminormedAddCommGroup 𝒴] [NormedSpace ℝ 𝒴]
    (A : 𝒳 →L[ℝ] 𝒴) (errInd : Finset Ω → Ω → ℝ)
    (E_nodes : Finset Ω → ℝ) (E_target : 𝒴 → (𝒳 →L[ℝ] 𝒴) → ℝ)
    (Ξ S : Finset Ω) (y : 𝒴) (m : 𝒳)
    (hsplit : ‖y - A m‖ ≤ E_nodes S * E_target y A)
    (htarget : 0 ≤ E_target y A)
    (hnodes : E_nodes S ≤ maxErrorIndicator errInd Ξ S) :
    ‖y - A m‖ ≤ maxErrorIndicator errInd Ξ S * E_target y A :=
  hsplit.trans (mul_le_mul_of_nonneg_right hnodes htarget)

/-- `maxErrorIndicator` vanishes when `Ξ \ S` is empty. -/
theorem maxErrorIndicator_of_sdiff_eq_empty [DecidableEq Ω] (errInd : Finset Ω → Ω → ℝ)
    {Ξ S : Finset Ω} (h : Ξ \ S = ∅) :
    maxErrorIndicator errInd Ξ S = 0 := by
  rw [maxErrorIndicator_def, h]
  simp

/-- Every remaining candidate `ξ ∈ Ξ \ S` has indicator value at most `maxErrorIndicator`. -/
theorem errInd_le_maxErrorIndicator [DecidableEq Ω] (errInd : Finset Ω → Ω → ℝ)
    {Ξ S : Finset Ω} {ξ : Ω} (hξ : ξ ∈ Ξ \ S) :
    errInd S ξ ≤ maxErrorIndicator errInd Ξ S := by
  have hne : (Ξ \ S).Nonempty := ⟨ξ, hξ⟩
  rw [maxErrorIndicator_def, dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.le_sup' (errInd S) hξ

/-- Attainment of `maxErrorIndicator` on a nonempty remaining candidate set `Ξ \ S`. -/
theorem exists_mem_sdiff_eq_maxErrorIndicator [DecidableEq Ω] (errInd : Finset Ω → Ω → ℝ)
    {Ξ S : Finset Ω} (h : (Ξ \ S).Nonempty) :
    ∃ ξ ∈ Ξ \ S, errInd S ξ = maxErrorIndicator errInd Ξ S := by
  rw [maxErrorIndicator_def, dite_eq_left_of_eq_true (eq_true h)]
  rcases Finset.exists_mem_eq_sup' h (errInd S) with ⟨ξ, hξ, heq⟩
  exact ⟨ξ, hξ, heq.symm⟩

/-- Upper-bound characterization of `maxErrorIndicator` on a nonempty remaining candidate set. -/
theorem maxErrorIndicator_le_iff [DecidableEq Ω] (errInd : Finset Ω → Ω → ℝ)
    {Ξ S : Finset Ω} (h : (Ξ \ S).Nonempty) {τ : ℝ} :
    maxErrorIndicator errInd Ξ S ≤ τ ↔ ∀ ξ ∈ Ξ \ S, errInd S ξ ≤ τ := by
  rw [maxErrorIndicator_def, dite_eq_left_of_eq_true (eq_true h), Finset.sup'_le_iff]

/-- Greedy maximizer selection for an a priori error indicator `errInd` on `Ξ \ S`. -/
noncomputable def errorGreedyChoice [DecidableEq Ω] (errInd : Finset Ω → Ω → ℝ)
    {Ξ S : Finset Ω} (h : (Ξ \ S).Nonempty) : Ω :=
  indChoice errInd h

/-- `errorGreedyChoice` belongs to `Ξ \ S`. -/
theorem errorGreedyChoice_mem_sdiff [DecidableEq Ω] (errInd : Finset Ω → Ω → ℝ)
    {Ξ S : Finset Ω} (h : (Ξ \ S).Nonempty) :
    errorGreedyChoice errInd h ∈ Ξ \ S :=
  indChoice_mem_sdiff errInd h

/-- `errorGreedyChoice` belongs to `Ξ`. -/
theorem errorGreedyChoice_mem [DecidableEq Ω] (errInd : Finset Ω → Ω → ℝ)
    {Ξ S : Finset Ω} (h : (Ξ \ S).Nonempty) :
    errorGreedyChoice errInd h ∈ Ξ :=
  (Finset.mem_sdiff.mp (errorGreedyChoice_mem_sdiff errInd h)).1

/-- `errorGreedyChoice` does not belong to `S`. -/
theorem errorGreedyChoice_notMem [DecidableEq Ω] (errInd : Finset Ω → Ω → ℝ)
    {Ξ S : Finset Ω} (h : (Ξ \ S).Nonempty) :
    errorGreedyChoice errInd h ∉ S :=
  (Finset.mem_sdiff.mp (errorGreedyChoice_mem_sdiff errInd h)).2

/-- Maximality specification of `errorGreedyChoice`: it attains `maxErrorIndicator` and dominates
`errInd S` across `Ξ \ S`. -/
theorem errorGreedyChoice_spec [DecidableEq Ω] (errInd : Finset Ω → Ω → ℝ)
    {Ξ S : Finset Ω} (h : (Ξ \ S).Nonempty) :
    errInd S (errorGreedyChoice errInd h) = maxErrorIndicator errInd Ξ S ∧
      ∀ ξ ∈ Ξ \ S, errInd S ξ ≤ errInd S (errorGreedyChoice errInd h) := by
  have heq : errInd S (errorGreedyChoice errInd h) = maxErrorIndicator errInd Ξ S := by
    obtain rfl := Subsingleton.elim ‹DecidableEq Ω› (Classical.decEq Ω)
    exact @ind_indChoice Ω (Classical.decEq Ω) errInd Ξ S h
  refine ⟨heq, fun ξ hξ ↦ ?_⟩
  rw [heq]
  exact errInd_le_maxErrorIndicator errInd hξ

/-- Single tolerance-checked step of the error-based greedy algorithm. -/
noncomputable def errorGreedyStep (errInd : Finset Ω → Ω → ℝ) (τ : ℝ)
    (Ξ S : Finset Ω) : Finset Ω :=
  @indStep Ω (Classical.decEq Ω) errInd τ Ξ S

/-- Explicit conditional formula for `errorGreedyStep`. -/
theorem errorGreedyStep_def [DecidableEq Ω] (errInd : Finset Ω → Ω → ℝ) (τ : ℝ)
    (Ξ S : Finset Ω) :
    errorGreedyStep errInd τ Ξ S =
      if h : (Ξ \ S).Nonempty then
        if τ < maxErrorIndicator errInd Ξ S then insert (errorGreedyChoice errInd h) S else S
      else
        S := by
  obtain rfl := Subsingleton.elim ‹DecidableEq Ω› (Classical.decEq Ω)
  rfl

/-- Tolerance-driven error-based greedy loop selecting nodes independently of any target data until
either `Ξ \ S` is exhausted or `maxErrorIndicator ≤ τ`. -/
noncomputable def errorGreedyRun (errInd : Finset Ω → Ω → ℝ) (τ : ℝ)
    (Ξ S : Finset Ω) : Finset Ω :=
  @indRun Ω (Classical.decEq Ω) errInd τ Ξ S

/-- One-step unfolding equation for `errorGreedyRun`. -/
theorem errorGreedyRun_def [DecidableEq Ω] (errInd : Finset Ω → Ω → ℝ) (τ : ℝ)
    (Ξ S : Finset Ω) :
    errorGreedyRun errInd τ Ξ S =
      if (Ξ \ S).Nonempty ∧ τ < maxErrorIndicator errInd Ξ S then
        errorGreedyRun errInd τ Ξ (errorGreedyStep errInd τ Ξ S)
      else
        S := by
  obtain rfl := Subsingleton.elim ‹DecidableEq Ω› (Classical.decEq Ω)
  exact @indRun_unfold Ω (Classical.decEq Ω) errInd τ Ξ S

/-- `errorGreedyRun` preserves all initial nodes in `S`. -/
theorem subset_errorGreedyRun (errInd : Finset Ω → Ω → ℝ) (τ : ℝ) (Ξ S : Finset Ω) :
    S ⊆ errorGreedyRun errInd τ Ξ S :=
  @subset_indRun Ω (Classical.decEq Ω) errInd τ Ξ S

/-- `errorGreedyRun` stays inside `Ξ` whenever `S ⊆ Ξ`. -/
theorem errorGreedyRun_subset (errInd : Finset Ω → Ω → ℝ) (τ : ℝ)
    {Ξ S : Finset Ω} (hS : S ⊆ Ξ) :
    errorGreedyRun errInd τ Ξ S ⊆ Ξ :=
  @indRun_subset Ω (Classical.decEq Ω) errInd τ Ξ S hS

/-- Stopping guarantee for `errorGreedyRun`: upon termination, every unselected candidate node in
`Ξ \ errorGreedyRun errInd τ Ξ S` satisfies `errInd (errorGreedyRun errInd τ Ξ S) ξ ≤ τ`. -/
theorem errInd_le_of_mem_sdiff_errorGreedyRun [DecidableEq Ω] (errInd : Finset Ω → Ω → ℝ)
    (τ : ℝ) (Ξ S : Finset Ω) {ξ : Ω}
    (hξ : ξ ∈ Ξ \ errorGreedyRun errInd τ Ξ S) :
    errInd (errorGreedyRun errInd τ Ξ S) ξ ≤ τ := by
  obtain rfl := Subsingleton.elim ‹DecidableEq Ω› (Classical.decEq Ω)
  exact @ind_le_of_mem_sdiff_indRun Ω (Classical.decEq Ω) errInd τ Ξ S ξ hξ

/-- Immediate termination of `errorGreedyRun` when the initial maximum indicator is at most `τ`. -/
theorem errorGreedyRun_eq_self_of_maxErrorIndicator_le [DecidableEq Ω]
    (errInd : Finset Ω → Ω → ℝ) (τ : ℝ) {Ξ S : Finset Ω}
    (h : (Ξ \ S).Nonempty → maxErrorIndicator errInd Ξ S ≤ τ) :
    errorGreedyRun errInd τ Ξ S = S := by
  obtain rfl := Subsingleton.elim ‹DecidableEq Ω› (Classical.decEq Ω)
  exact @indRun_eq_self_of_le Ω (Classical.decEq Ω) errInd τ Ξ S h

/-- Starting `errorGreedyRun` from a singleton `{ξ₁}` retains `ξ₁` in the selected set. -/
theorem errorGreedyRun_singleton_mem (errInd : Finset Ω → Ω → ℝ) (τ : ℝ) (Ξ : Finset Ω)
    (ξ₁ : Ω) :
    ξ₁ ∈ errorGreedyRun errInd τ Ξ {ξ₁} :=
  subset_errorGreedyRun errInd τ Ξ {ξ₁} (Finset.mem_singleton_self ξ₁)

/-- Starting `errorGreedyRun` from `ξ₁ ∈ Ξ` produces a subset of `Ξ` containing `ξ₁`. -/
theorem errorGreedyRun_singleton_subset (errInd : Finset Ω → Ω → ℝ) (τ : ℝ)
    {Ξ : Finset Ω} {ξ₁ : Ω} (hξ₁ : ξ₁ ∈ Ξ) :
    errorGreedyRun errInd τ Ξ {ξ₁} ⊆ Ξ :=
  errorGreedyRun_subset errInd τ (Finset.singleton_subset_iff.mpr hξ₁)

/-- Fixed-budget error-based greedy iteration performing `k` greedy insertions while `Ξ \ S`
remains nonempty, with no dependence on target or measurement values. -/
noncomputable def errorGreedySteps (errInd : Finset Ω → Ω → ℝ) (Ξ S : Finset Ω) (k : ℕ) :
    Finset Ω :=
  @indSteps Ω (Classical.decEq Ω) errInd Ξ S k

/-- Zero steps of `errorGreedySteps` return `S`. -/
@[simp, grind =]
theorem errorGreedySteps_zero (errInd : Finset Ω → Ω → ℝ) (Ξ S : Finset Ω) :
    errorGreedySteps errInd Ξ S 0 = S := by
  rfl

/-- Successor recursion equation for `errorGreedySteps`. -/
theorem errorGreedySteps_succ [DecidableEq Ω] (errInd : Finset Ω → Ω → ℝ)
    (Ξ S : Finset Ω) (k : ℕ) :
    errorGreedySteps errInd Ξ S (k + 1) =
      if h : (Ξ \ S).Nonempty then
        errorGreedySteps errInd Ξ (insert (errorGreedyChoice errInd h) S) k
      else
        S := by
  obtain rfl := Subsingleton.elim ‹DecidableEq Ω› (Classical.decEq Ω)
  rfl

/-- `errorGreedySteps` preserves all initial nodes in `S`. -/
theorem subset_errorGreedySteps (errInd : Finset Ω → Ω → ℝ) (Ξ S : Finset Ω) (k : ℕ) :
    S ⊆ errorGreedySteps errInd Ξ S k :=
  @subset_indSteps Ω (Classical.decEq Ω) errInd Ξ S k

/-- `errorGreedySteps` stays inside `Ξ` whenever `S ⊆ Ξ`. -/
theorem errorGreedySteps_subset (errInd : Finset Ω → Ω → ℝ) {Ξ S : Finset Ω}
    (hS : S ⊆ Ξ) (k : ℕ) :
    errorGreedySteps errInd Ξ S k ⊆ Ξ :=
  @indSteps_subset Ω (Classical.decEq Ω) errInd Ξ S hS k

/-- Exact cardinality of the budgeted error-greedy subset: starting from `{ξ₁}` with `ξ₁ ∈ Ξ`,
running `n - 1` greedy insertions yields a subset of `Ξ` of cardinality `n` for
`1 ≤ n ≤ Ξ.card`. -/
theorem card_errorGreedySteps_singleton (errInd : Finset Ω → Ω → ℝ)
    {Ξ : Finset Ω} {ξ₁ : Ω} {n : ℕ}
    (hξ₁ : ξ₁ ∈ Ξ) (hn₁ : 1 ≤ n) (hn₂ : n ≤ Ξ.card) :
    (errorGreedySteps errInd Ξ {ξ₁} (n - 1)).card = n := by
  classical
  have hsdiff : (Ξ \ {ξ₁}).card = Ξ.card - 1 := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hξ₁]
  have hk : n - 1 ≤ (Ξ \ {ξ₁}).card := by omega
  have hcard := card_indSteps errInd hk
  change (indSteps errInd Ξ {ξ₁} (n - 1)).card = n
  rw [hcard, Finset.card_singleton]
  omega

/-- Running `Ξ.card - 1` error-greedy insertions from `ξ₁ ∈ Ξ` exhausts `Ξ`. -/
theorem errorGreedySteps_exhaust (errInd : Finset Ω → Ω → ℝ)
    {Ξ : Finset Ω} {ξ₁ : Ω} (hξ₁ : ξ₁ ∈ Ξ) :
    errorGreedySteps errInd Ξ {ξ₁} (Ξ.card - 1) = Ξ := by
  have hsub : errorGreedySteps errInd Ξ {ξ₁} (Ξ.card - 1) ⊆ Ξ :=
    errorGreedySteps_subset errInd (Finset.singleton_subset_iff.mpr hξ₁) (Ξ.card - 1)
  have hpos : 1 ≤ Ξ.card := Finset.card_pos.mpr ⟨ξ₁, hξ₁⟩
  have hcard : (errorGreedySteps errInd Ξ {ξ₁} (Ξ.card - 1)).card = Ξ.card :=
    card_errorGreedySteps_singleton errInd hξ₁ hpos le_rfl
  exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)

/-- Full target-independent greedy node ranking of `Ξ` induced by `errInd` starting from `ξ₁`. -/
noncomputable def errorGreedyRanking (errInd : Finset Ω → Ω → ℝ) (Ξ : Finset Ω) (ξ₁ : Ω) :
    List Ω := by
  classical
  exact if ξ₁ ∈ Ξ then
    ξ₁ :: indRank errInd Ξ {ξ₁}
  else
    indRank errInd Ξ ∅

/-- `errorGreedyRanking` contains no duplicate nodes. -/
theorem errorGreedyRanking_nodup (errInd : Finset Ω → Ω → ℝ) (Ξ : Finset Ω) (ξ₁ : Ω) :
    (errorGreedyRanking errInd Ξ ξ₁).Nodup := by
  classical
  unfold errorGreedyRanking
  split_ifs with hξ₁
  · rw [List.nodup_cons, mem_indRank_iff]
    exact ⟨by simp, indRank_nodup errInd Ξ {ξ₁}⟩
  · exact indRank_nodup errInd Ξ ∅

/-- Membership in `errorGreedyRanking` coincides with membership in `Ξ`. -/
theorem mem_errorGreedyRanking_iff (errInd : Finset Ω → Ω → ℝ) (Ξ : Finset Ω) (ξ₁ ξ : Ω) :
    ξ ∈ errorGreedyRanking errInd Ξ ξ₁ ↔ ξ ∈ Ξ := by
  classical
  unfold errorGreedyRanking
  split_ifs with hξ₁
  · simp only [List.mem_cons, mem_indRank_iff, Finset.mem_sdiff, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨hξ, _⟩)
      · exact hξ₁
      · exact hξ
    · intro hξ
      by_cases h : ξ = ξ₁
      · exact Or.inl h
      · exact Or.inr ⟨hξ, h⟩
  · rw [mem_indRank_iff]
    simp

/-- The length of `errorGreedyRanking` equals `Ξ.card`. -/
theorem length_errorGreedyRanking (errInd : Finset Ω → Ω → ℝ) (Ξ : Finset Ω) (ξ₁ : Ω) :
    (errorGreedyRanking errInd Ξ ξ₁).length = Ξ.card := by
  classical
  unfold errorGreedyRanking
  split_ifs with hξ₁
  · simp only [List.length_cons, length_indRank, Finset.sdiff_singleton_eq_erase,
      Finset.card_erase_of_mem hξ₁]
    have hpos : 1 ≤ Ξ.card := Finset.card_pos.mpr ⟨ξ₁, hξ₁⟩
    omega
  · rw [length_indRank, Finset.sdiff_empty]

/-- Prefix correspondence: when `ξ₁ ∈ Ξ`, the first `k + 1` elements of `errorGreedyRanking` form
the `k`-step error-greedy node set `errorGreedySteps errInd Ξ {ξ₁} k`. -/
theorem take_errorGreedyRanking_toFinset [DecidableEq Ω] (errInd : Finset Ω → Ω → ℝ)
    {Ξ : Finset Ω} {ξ₁ : Ω} (hξ₁ : ξ₁ ∈ Ξ) (k : ℕ) :
    ((errorGreedyRanking errInd Ξ ξ₁).take (k + 1)).toFinset =
      errorGreedySteps errInd Ξ {ξ₁} k := by
  obtain rfl := Subsingleton.elim ‹DecidableEq Ω› (Classical.decEq Ω)
  classical
  unfold errorGreedyRanking errorGreedySteps
  simp only [hξ₁, ite_true, List.take_succ_cons, List.toFinset_cons]
  have heq : insert ξ₁ ((indRank errInd Ξ {ξ₁}).take k).toFinset =
      ({ξ₁} : Finset Ω) ∪ ((indRank errInd Ξ {ξ₁}).take k).toFinset := by
    ext x
    simp
  rw [heq, union_take_indRank_toFinset]

end ErrorGreedy

/-! ### Comparison of residual-based and error-based schemes and concrete benchmark -/

/-- The residual-based greedy loop is the specialization of `errorGreedyRun` to the target-dependent
indicator `pointwiseResidual A ev y M`. -/
theorem residualGreedyRun_eq_errorGreedyRun {Ω 𝒳 𝒴 F : Type*}
    [SeminormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳]
    [SeminormedAddCommGroup 𝒴] [NormedSpace ℝ 𝒴]
    [SeminormedAddCommGroup F]
    (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F) (y : 𝒴) (M : Finset Ω → 𝒳)
    (τ : ℝ) (Ξ S : Finset Ω) :
    residualGreedyRun A ev y M τ Ξ S =
      errorGreedyRun (pointwiseResidual A ev y M) τ Ξ S := by
  rfl

/-- Congruence between `residualGreedyRun` and `errorGreedyRun`: whenever `errInd` agrees with
`pointwiseResidual A ev y M` on all intermediate subsets `S ⊆ T ⊆ Ξ` and remaining nodes
`ξ ∈ Ξ \ T`, both greedy loops select the exact same subset. -/
theorem residualGreedyRun_eq_errorGreedyRun_of_eq {Ω 𝒳 𝒴 F : Type*} [DecidableEq Ω]
    [SeminormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳]
    [SeminormedAddCommGroup 𝒴] [NormedSpace ℝ 𝒴]
    [SeminormedAddCommGroup F]
    (A : 𝒳 →L[ℝ] 𝒴) (ev : 𝒴 → Ω → F) (y : 𝒴) (M : Finset Ω → 𝒳)
    (errInd : Finset Ω → Ω → ℝ) (τ : ℝ) {Ξ S : Finset Ω} (hS : S ⊆ Ξ)
    (heq : ∀ T, S ⊆ T → T ⊆ Ξ → ∀ ξ ∈ Ξ \ T, pointwiseResidual A ev y M T ξ = errInd T ξ) :
    residualGreedyRun A ev y M τ Ξ S = errorGreedyRun errInd τ Ξ S := by
  obtain rfl := Subsingleton.elim ‹DecidableEq Ω› (Classical.decEq Ω)
  exact @indRun_congr Ω (Classical.decEq Ω) (pointwiseResidual A ev y M) errInd τ Ξ S hS heq

/-- Uniform multi-target error control for the tolerance-stopped `errorGreedyRun` selection:
once `errorGreedyRun` terminates with tolerance `τ`, any node factor dominated by the stopping
threshold yields a uniform reconstruction residual bound `τ * E_target y A` across all targets
`y`. -/
theorem uniform_target_bound_of_errorGreedyRun {Ω 𝒳 𝒴 : Type*} [DecidableEq Ω]
    [SeminormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳]
    [SeminormedAddCommGroup 𝒴] [NormedSpace ℝ 𝒴]
    (A : 𝒳 →L[ℝ] 𝒴) (errInd : Finset Ω → Ω → ℝ)
    (E_nodes : Finset Ω → ℝ) (E_target : 𝒴 → (𝒳 →L[ℝ] 𝒴) → ℝ)
    (M : Finset Ω → 𝒴 → 𝒳) (τ : ℝ) (Ξ S : Finset Ω)
    (hnodes : (∀ ξ ∈ Ξ \ errorGreedyRun errInd τ Ξ S,
        errInd (errorGreedyRun errInd τ Ξ S) ξ ≤ τ) →
      E_nodes (errorGreedyRun errInd τ Ξ S) ≤ τ)
    (y : 𝒴) (htarget : 0 ≤ E_target y A)
    (hsplit : ‖y - A (M (errorGreedyRun errInd τ Ξ S) y)‖ ≤
      E_nodes (errorGreedyRun errInd τ Ξ S) * E_target y A) :
    ‖y - A (M (errorGreedyRun errInd τ Ξ S) y)‖ ≤ τ * E_target y A := by
  have hstop : E_nodes (errorGreedyRun errInd τ Ξ S) ≤ τ :=
    hnodes fun ξ hξ ↦ errInd_le_of_mem_sdiff_errorGreedyRun errInd τ Ξ S hξ
  exact hsplit.trans (mul_le_mul_of_nonneg_right hstop htarget)

/-- Uniform multi-target error control for the budgeted `errorGreedySteps` selection: a single
node set `T := errorGreedySteps errInd Ξ S k` simultaneously bounds the forward reconstruction
residual by `maxErrorIndicator errInd Ξ T * E_target y A` across all targets `y` satisfying the
multiplicative error split. -/
theorem uniform_target_bound_of_errorGreedySteps {Ω 𝒳 𝒴 : Type*}
    [SeminormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳]
    [SeminormedAddCommGroup 𝒴] [NormedSpace ℝ 𝒴]
    (A : 𝒳 →L[ℝ] 𝒴) (errInd : Finset Ω → Ω → ℝ)
    (E_nodes : Finset Ω → ℝ) (E_target : 𝒴 → (𝒳 →L[ℝ] 𝒴) → ℝ)
    (M : Finset Ω → 𝒴 → 𝒳) (Ξ S : Finset Ω) (k : ℕ)
    (hnodes : E_nodes (errorGreedySteps errInd Ξ S k) ≤
      maxErrorIndicator errInd Ξ (errorGreedySteps errInd Ξ S k))
    (y : 𝒴) (htarget : 0 ≤ E_target y A)
    (hsplit : ‖y - A (M (errorGreedySteps errInd Ξ S k) y)‖ ≤
      E_nodes (errorGreedySteps errInd Ξ S k) * E_target y A) :
    ‖y - A (M (errorGreedySteps errInd Ξ S k) y)‖ ≤
      maxErrorIndicator errInd Ξ (errorGreedySteps errInd Ξ S k) * E_target y A :=
  norm_sub_apply_le_of_error_split A errInd E_nodes E_target Ξ
    (errorGreedySteps errInd Ξ S k) y (M (errorGreedySteps errInd Ξ S k) y) hsplit htarget hnodes

section Benchmark

private def benchTarget : Fin 4 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 5

private def benchModel (S : Finset (Fin 4)) : Fin 4 → ℝ :=
  fun i ↦ if i ∈ S then benchTarget i else 0

private theorem bench_pointwiseResidual_of_notMem {S : Finset (Fin 4)} {i : Fin 4} (hi : i ∉ S) :
    pointwiseResidual (ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) id benchTarget benchModel S i =
      |benchTarget i| := by
  simp [pointwiseResidual_apply, benchModel, hi, Real.norm_eq_abs]

private theorem bench_choice_step1 (h0 : (Finset.univ \ ({0} : Finset (Fin 4))).Nonempty) :
    residualGreedyChoice (ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) id benchTarget benchModel h0 =
      3 := by
  have hmem := residualGreedyChoice_mem_sdiff
    (ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) id benchTarget benchModel h0
  have hspec := (residualGreedyChoice_spec
    (ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) id benchTarget benchModel h0).2
  have h3mem : (3 : Fin 4) ∈ (Finset.univ : Finset (Fin 4)) \ {0} := by decide
  have hle := hspec 3 h3mem
  generalize
    residualGreedyChoice (ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) id benchTarget benchModel h0 = c
    at hmem hle ⊢
  rw [bench_pointwiseResidual_of_notMem (by decide),
    bench_pointwiseResidual_of_notMem (Finset.mem_sdiff.mp hmem).2] at hle
  fin_cases c
  · exact False.elim ((Finset.mem_sdiff.mp hmem).2 (by decide))
  · norm_num [benchTarget] at hle
  · norm_num [benchTarget] at hle
  · rfl

private theorem bench_choice_step2 (h1 : (Finset.univ \ ({3, 0} : Finset (Fin 4))).Nonempty) :
    residualGreedyChoice (ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) id benchTarget benchModel h1 =
      1 := by
  have hmem := residualGreedyChoice_mem_sdiff
    (ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) id benchTarget benchModel h1
  have hspec := (residualGreedyChoice_spec
    (ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) id benchTarget benchModel h1).2
  have h1mem : (1 : Fin 4) ∈ (Finset.univ : Finset (Fin 4)) \ {3, 0} := by decide
  have hle := hspec 1 h1mem
  generalize
    residualGreedyChoice (ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) id benchTarget benchModel h1 = c
    at hmem hle ⊢
  rw [bench_pointwiseResidual_of_notMem (by decide),
    bench_pointwiseResidual_of_notMem (Finset.mem_sdiff.mp hmem).2] at hle
  fin_cases c
  · exact False.elim ((Finset.mem_sdiff.mp hmem).2 (by decide))
  · rfl
  · norm_num [benchTarget] at hle
  · exact False.elim ((Finset.mem_sdiff.mp hmem).2 (by decide))

/-- Concrete multi-step verification on the normed space `Fin 4 → ℝ`: starting from `{0}` with
tolerance `τ = 2` on target `(0, 3, 1, 5)`, `residualGreedyRun` executes two greedy insertions
(selecting `3` with residual `5`, then `1` with residual `3`) and halts at `{1, 3, 0}` once the
remaining residual at `2` is `1 ≤ 2`. -/
theorem benchmark_residualGreedyRun_fin4 :
    ∃ (y : Fin 4 → ℝ) (M : Finset (Fin 4) → (Fin 4 → ℝ)),
      residualGreedyRun (ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) id y M 2 Finset.univ {0} =
        ({1, 3, 0} : Finset (Fin 4)) := by
  refine ⟨benchTarget, benchModel, ?_⟩
  have hne0 : ((Finset.univ : Finset (Fin 4)) \ {0}).Nonempty := ⟨3, by decide⟩
  have hgt0 : (2 : ℝ) < maxResidual (ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) id
      benchTarget benchModel Finset.univ {0} := by
    have h3 : pointwiseResidual (ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) id
        benchTarget benchModel {0} 3 ≤
        maxResidual (ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) id
          benchTarget benchModel Finset.univ {0} :=
      pointwiseResidual_le_maxResidual _ _ _ _ (by decide : (3 : Fin 4) ∈ Finset.univ \ {0})
    rw [bench_pointwiseResidual_of_notMem (by decide)] at h3
    norm_num [benchTarget] at h3
    linarith
  rw [residualGreedyRun_def]
  simp only [hne0, hgt0, and_self, ite_true]
  rw [residualGreedyStep_def, dite_eq_left_of_eq_true (eq_true hne0)]
  simp only [hgt0, ite_true, bench_choice_step1 hne0]
  have hins0 : insert (3 : Fin 4) ({0} : Finset (Fin 4)) = {3, 0} := rfl
  rw [hins0]
  have hne1 : ((Finset.univ : Finset (Fin 4)) \ {3, 0}).Nonempty := ⟨1, by decide⟩
  have hgt1 : (2 : ℝ) < maxResidual (ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) id
      benchTarget benchModel Finset.univ {3, 0} := by
    have h1 : pointwiseResidual (ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) id
        benchTarget benchModel {3, 0} 1 ≤
        maxResidual (ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) id
          benchTarget benchModel Finset.univ {3, 0} :=
      pointwiseResidual_le_maxResidual _ _ _ _ (by decide : (1 : Fin 4) ∈ Finset.univ \ {3, 0})
    rw [bench_pointwiseResidual_of_notMem (by decide)] at h1
    norm_num [benchTarget] at h1
    linarith
  rw [residualGreedyRun_def]
  simp only [hne1, hgt1, and_self, ite_true]
  rw [residualGreedyStep_def, dite_eq_left_of_eq_true (eq_true hne1)]
  simp only [hgt1, ite_true, bench_choice_step2 hne1]
  have hins1 : insert (1 : Fin 4) ({3, 0} : Finset (Fin 4)) = {1, 3, 0} := rfl
  rw [hins1]
  apply residualGreedyRun_eq_self_of_maxResidual_le
  intro hne2
  rw [maxResidual_le_iff _ _ _ _ hne2]
  intro ξ hξ
  have hξ2 : ξ = 2 := by
    fin_cases ξ
    · exact False.elim ((Finset.mem_sdiff.mp hξ).2 (by decide))
    · exact False.elim ((Finset.mem_sdiff.mp hξ).2 (by decide))
    · rfl
    · exact False.elim ((Finset.mem_sdiff.mp hξ).2 (by decide))
  subst hξ2
  rw [bench_pointwiseResidual_of_notMem (by decide)]
  norm_num [benchTarget]

/-- Concrete verification of full greedy measurement ranking on `Fin 4 → ℝ`: starting from `0` on
target `(0, 3, 1, 5)`, `residualGreedyRanking` orders all four nodes as `[0, 3, 1, 2]`. -/
theorem benchmark_residualGreedyRanking_fin4 :
    ∃ (y : Fin 4 → ℝ) (M : Finset (Fin 4) → (Fin 4 → ℝ)),
      residualGreedyRanking (ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) id y M Finset.univ 0 =
        ([0, 3, 1, 2] : List (Fin 4)) := by
  refine ⟨benchTarget, benchModel, ?_⟩
  set r := residualGreedyRanking (ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) id
    benchTarget benchModel Finset.univ 0
  have hlen : r.length = 4 :=
    length_residualGreedyRanking _ _ _ _ Finset.univ 0
  have ht1 : (r.take 1).toFinset = {0} :=
    take_residualGreedyRanking_toFinset _ _ _ _ (Finset.mem_univ 0) 0
  have ht2 : (r.take 2).toFinset = {3, 0} := by
    have h := take_residualGreedyRanking_toFinset
      (ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) id benchTarget benchModel (Finset.mem_univ 0) 1
    have hne0 : ((Finset.univ : Finset (Fin 4)) \ {0}).Nonempty := ⟨3, by decide⟩
    rw [residualGreedySteps_succ, dite_eq_left_of_eq_true (eq_true hne0), bench_choice_step1 hne0,
      residualGreedySteps_zero] at h
    exact h
  have ht3 : (r.take 3).toFinset = {1, 3, 0} := by
    have h := take_residualGreedyRanking_toFinset
      (ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) id benchTarget benchModel (Finset.mem_univ 0) 2
    have hne0 : ((Finset.univ : Finset (Fin 4)) \ {0}).Nonempty := ⟨3, by decide⟩
    have hne1 : ((Finset.univ : Finset (Fin 4)) \ {3, 0}).Nonempty := ⟨1, by decide⟩
    rw [residualGreedySteps_succ, dite_eq_left_of_eq_true (eq_true hne0),
      bench_choice_step1 hne0] at h
    have hins0 : insert (3 : Fin 4) ({0} : Finset (Fin 4)) = {3, 0} := rfl
    rw [hins0, residualGreedySteps_succ, dite_eq_left_of_eq_true (eq_true hne1),
      bench_choice_step2 hne1, residualGreedySteps_zero] at h
    exact h
  have hnodup : r.Nodup :=
    residualGreedyRanking_nodup _ _ _ _ Finset.univ 0
  have hmem : ∀ x : Fin 4, x ∈ r := fun x ↦
    (mem_residualGreedyRanking_iff _ _ _ _ Finset.univ 0 x).mpr (Finset.mem_univ x)
  rcases List.length_eq_four.mp hlen with ⟨a, b, c, d, hr⟩
  rw [hr] at ht1 ht2 ht3 hnodup hmem ⊢
  have ha : a = 0 := by
    have : a ∈ ({0} : Finset (Fin 4)) := by rw [← ht1]; simp
    exact Finset.mem_singleton.mp this
  subst ha
  have hb : b = 3 := by
    have hb_mem : b ∈ ({3, 0} : Finset (Fin 4)) := by rw [← ht2]; simp
    have hb_ne : b ≠ 0 := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnodup
      exact Ne.symm hnodup.1.1
    rcases Finset.mem_insert.mp hb_mem with rfl | hb0
    · rfl
    · exact False.elim (hb_ne (Finset.mem_singleton.mp hb0))
  subst hb
  have hc : c = 1 := by
    have hc_mem : c ∈ ({1, 3, 0} : Finset (Fin 4)) := by rw [← ht3]; simp
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnodup
    rcases Finset.mem_insert.mp hc_mem with rfl | hc30
    · rfl
    · rcases Finset.mem_insert.mp hc30 with rfl | hc0
      · exact False.elim (hnodup.2.1.1 rfl)
      · exact False.elim (hnodup.1.2.1 (Finset.mem_singleton.mp hc0).symm)
  subst hc
  have hd : d = 2 := by
    have hd2 := hmem 2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd2
    rcases hd2 with h20 | h23 | h21 | h2d
    · exact absurd h20 (by decide)
    · exact absurd h23 (by decide)
    · exact absurd h21 (by decide)
    · exact h2d.symm
  subst hd
  rfl

end Benchmark

end Papers.arxiv_2512_04046
