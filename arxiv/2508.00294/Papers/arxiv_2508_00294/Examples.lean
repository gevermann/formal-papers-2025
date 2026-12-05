module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Arthur Paul Pedersen and Samuel Allen Alexander, "Formal Power Series Representations in
Probability and Expected Utility Theory", arXiv:2508.00294 (v1), https://arxiv.org/abs/2508.00294.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2508_00294/README.md. -/

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2508_00294.CoherentExpectation

import Mathlib.Analysis.Real.Cardinality

/-!
# Examples of Coherent and Incoherent Systems (`arxiv-2508.00294`, Section 4)

Section 4 of Pedersen and Alexander (`arXiv:2508.00294`):
- Example 1 (lines 460–472): elementary coherence/incoherence illustrations $\succsim_1$,
  $\succsim_2$, and $\succsim_3$.
- Example 2 (`\label{hilberthotelexample}`, lines 487–533): $\mathbb{K}$-linear $\rho$-coherence on
  $\Omega = \mathbb{Q}_{>0}$, separating $\mathbb{Q}$-linear $>$-coherence from $\mathbb{R}$-linear
  $\gtrdot$-coherence and $\mathbb{R}$-linear $\gg$-coherence.
- Example 4 (`\label{pigeonholeexample}`, lines 545–627): $>$-coherence of any complete preorder on
  elementary events $\{\{\omega\} : \omega \in \Omega\}$, its $\mathbb{F}$-valued probability
  representation, and failure of real-valued probability representations on state spaces of
  cardinality $> |\mathbb{R}|$ (in particular $\mathcal{P}(\mathbb{R})$ of cardinality
  $2^{2^{\aleph_0}}$).
(Example 3, is formalized in `CoherentExpectation.lean`.)

## Main declarations

- `not_isRhoCoherent_of_pref_empty_univ`, `not_isRhoCoherent_gambleWeakGt_of_pref_empty_univ`,
  `not_isRhoCoherent_gambleSimplyGt_of_pref_empty_univ`,
  `not_isDeFinettiCoherent_of_pref_empty_univ`,
  `not_isRhoCoherent_gambleWeakGt_of_indif_empty_or_univ`, `indifPairPref`,
  `isRhoCoherent_gambleSimplyGt_indifEmpty`, `isDeFinettiCoherent_indifEmpty`,
  `isRhoCoherent_gambleSimplyGt_indifUniv`, `isDeFinettiCoherent_indifUniv`,
  `indif_diff_indicators_of_isRhoCoherent`, `isRhoCoherent_gambleWeakGt_diff_indicators`.
- `PosRat`, `hilbertGamble1`, `hilbertGamble2`, `hilbertDomain`, `hilbertStrictPref`,
  `hilbertIndifPref`, `hilbertStrictPref_isRatLinearCoherent_gambleWeakGt`,
  `hilbertStrictPref_isRatLinearCoherent_gambleSimplyGt`,
  `hilbertStrictPref_isRatLinearCoherent_gambleUnifGt`,
  `not_hilbertStrictPref_isRhoCoherent_gambleSimplyGt`,
  `not_hilbertStrictPref_isRhoCoherent_gambleWeakGt`,
  `not_hilbertStrictPref_isDeFinettiCoherent`,
  `hilbertIndifPref_isRatLinearCoherent_gambleWeakGt`,
  `not_hilbertIndifPref_isRhoCoherent_gambleSimplyGt`,
  `hilbertIndifPref_isDeFinettiCoherent`.
- `elementaryEvents`, `isRhoCoherent_elementaryEvents_gambleWeakGt`,
  `exists_fieldProbability_representing_elementaryEvents`,
  `not_exists_realProbability_representing_of_card_lt`, `card_set_real_eq`,
  `not_exists_realProbability_representing_set_real`.

## Source correspondence & errata

`main.tex` (`\label{sec:examples}`, lines 454–628: Example 1).

Source discrepancies (statement discrepancies):
1. In Example 1 ($\succsim_1$, line 462), $\varnothing \succsim_1 \Omega$ triggers $\rho$C4 when
   $\mathbf{1} \,\rho\, \mathbf{0}$ (covering $>$, $\gtrdot$, $\gg$ on nonempty $\Omega$) or
   $\rho$C3 when $\Omega \not\succsim_1 \varnothing$, whereas for $\rho$ with
   $\neg(\mathbf{1} \,\rho\, \mathbf{0})$ universal indifference $\varnothing \sim_1 \Omega$ is
   $\rho$-coherent (`not_bbEtheorem_cs3_nonempty_rho`).
2. In Example 2 (`\label{hilberthotelexample}`, lines 509–519), the literal strict specification
   $\mathbf{0} \succ g_1$ and $\mathbf{0} \succ g_2$ (`hilbertStrictPref`) satisfies (i) and (ii)
   but violates (iii) via $\gg$C3 since $g_1 \not\succsim \mathbf{0}$
   (`not_hilbertStrictPref_isDeFinettiCoherent`). Replacing the strict judgments by indifferences
   $\mathbf{0} \sim g_1$ and $\mathbf{0} \sim g_2$ (`hilbertIndifPref`) satisfies all three
   properties (i), (ii), and (iii) (`hilbertIndifPref_isRatLinearCoherent_gambleWeakGt`,
   `not_hilbertIndifPref_isRhoCoherent_gambleSimplyGt`, `hilbertIndifPref_isDeFinettiCoherent`). -/

@[expose] public section

namespace Papers.arxiv_2508_00294

section Example1CoherenceAndIncoherence
variable {Ω : Type*}

/-- If $\varnothing \succsim \Omega$ and either $\mathbf{1} \,\rho\, \mathbf{0}$ or
$\Omega \not\succsim \varnothing$, then $(X, \succsim)$ is $\rho$-incoherent. -/
theorem not_isRhoCoherent_of_pref_empty_univ {X : Set (Ω → ℝ)}
    {pref rho : (Ω → ℝ) → (Ω → ℝ) → Prop} (h0 : indicatorGamble (∅ : Set Ω) ∈ X)
    (h1 : indicatorGamble (Set.univ : Set Ω) ∈ X)
    (hp : pref (indicatorGamble ∅) (indicatorGamble Set.univ))
    (hstr : rho (constGamble 1) (constGamble 0) ∨
      ¬ pref (indicatorGamble Set.univ) (indicatorGamble ∅)) :
    ¬ IsRhoCoherent X pref rho := fun hCoh ↦
  (isRhoCoherent_iff.mp hCoh) 1 Nat.one_pos
    (fun _ ↦ indicatorGamble ∅) (fun _ ↦ indicatorGamble Set.univ) (fun _ ↦ 1)
    (fun _ ↦ h0) (fun _ ↦ h1) (fun _ ↦ zero_lt_one)
    ⟨fun _ ↦ hp, fun _ ↦ by simp,
      hstr.elim (fun hrho ↦ Or.inr (by simp [hrho])) (fun hnot ↦ Or.inl ⟨0, hnot⟩)⟩

/-- On a nonempty state space, preferring $\varnothing$ to $\Omega$ is $>$-incoherent
(`gambleWeakGt`). -/
theorem not_isRhoCoherent_gambleWeakGt_of_pref_empty_univ [Nonempty Ω] {X : Set (Ω → ℝ)}
    {pref : (Ω → ℝ) → (Ω → ℝ) → Prop} (h0 : indicatorGamble (∅ : Set Ω) ∈ X)
    (h1 : indicatorGamble (Set.univ : Set Ω) ∈ X)
    (hp : pref (indicatorGamble ∅) (indicatorGamble Set.univ)) :
    ¬ IsRhoCoherent X pref gambleWeakGt :=
  not_isRhoCoherent_of_pref_empty_univ h0 h1 hp
    (Or.inl (gambleWeakGt_constGamble_iff.mpr zero_lt_one))

/-- On a nonempty state space, preferring $\varnothing$ to $\Omega$ is $\gtrdot$-incoherent
(`gambleSimplyGt`). -/
theorem not_isRhoCoherent_gambleSimplyGt_of_pref_empty_univ [Nonempty Ω] {X : Set (Ω → ℝ)}
    {pref : (Ω → ℝ) → (Ω → ℝ) → Prop} (h0 : indicatorGamble (∅ : Set Ω) ∈ X)
    (h1 : indicatorGamble (Set.univ : Set Ω) ∈ X)
    (hp : pref (indicatorGamble ∅) (indicatorGamble Set.univ)) :
    ¬ IsRhoCoherent X pref gambleSimplyGt :=
  not_isRhoCoherent_of_pref_empty_univ h0 h1 hp
    (Or.inl (gambleSimplyGt_constGamble_iff.mpr zero_lt_one))

/-- On a nonempty state space, preferring $\varnothing$ to $\Omega$ is $\gg$-incoherent
(`IsDeFinettiCoherent`). -/
theorem not_isDeFinettiCoherent_of_pref_empty_univ [Nonempty Ω] {X : Set (Ω → ℝ)}
    {pref : (Ω → ℝ) → (Ω → ℝ) → Prop} (h0 : indicatorGamble (∅ : Set Ω) ∈ X)
    (h1 : indicatorGamble (Set.univ : Set Ω) ∈ X)
    (hp : pref (indicatorGamble ∅) (indicatorGamble Set.univ)) :
    ¬ IsDeFinettiCoherent X pref :=
  not_isRhoCoherent_of_pref_empty_univ h0 h1 hp
    (Or.inl (gambleUnifGt_constGamble_iff.mpr zero_lt_one))

/-- If $E \notin \{\Omega, \varnothing\}$ and either $E \sim \varnothing$ or $\Omega \sim E$ in
$(X, \succsim)$, then $(X, \succsim)$ is $>$-incoherent (`gambleWeakGt`). -/
theorem not_isRhoCoherent_gambleWeakGt_of_indif_empty_or_univ {X : Set (Ω → ℝ)}
    {pref : (Ω → ℝ) → (Ω → ℝ) → Prop} {E : Set Ω} (hE_ne_empty : E ≠ ∅)
    (hE_ne_univ : E ≠ Set.univ) (hEX : indicatorGamble E ∈ X)
    (hcase : (indicatorGamble (∅ : Set Ω) ∈ X ∧
        indif pref (indicatorGamble E) (indicatorGamble ∅)) ∨
      (indicatorGamble (Set.univ : Set Ω) ∈ X ∧
        indif pref (indicatorGamble Set.univ) (indicatorGamble E))) :
    ¬ IsRhoCoherent X pref gambleWeakGt := by
  intro hCoh
  rcases hcase with ⟨h0X, hind0⟩ | ⟨h1X, hind1⟩
  · have hgt : gambleWeakGt (indicatorGamble E) (indicatorGamble ∅) := by
      rw [indicatorGamble_empty, gambleWeakGt_indicatorGamble_constGamble_zero]
      exact Set.nonempty_iff_ne_empty.mpr hE_ne_empty
    exact (isRhoCoherent_iff.mp hCoh) 1 Nat.one_pos
      (fun _ ↦ indicatorGamble ∅) (fun _ ↦ indicatorGamble E) (fun _ ↦ 1)
      (fun _ ↦ h0X) (fun _ ↦ hEX) (fun _ ↦ zero_lt_one)
      ⟨fun _ ↦ hind0.2, by simp,
        Or.inr (by simpa only [Fin.sum_univ_one, one_smul] using hgt)⟩
  · have hgt : gambleWeakGt (indicatorGamble Set.univ) (indicatorGamble E) := by
      rw [indicatorGamble_univ, gambleWeakGt_constGamble_one_indicatorGamble]; exact hE_ne_univ
    exact (isRhoCoherent_iff.mp hCoh) 1 Nat.one_pos
      (fun _ ↦ indicatorGamble E) (fun _ ↦ indicatorGamble Set.univ) (fun _ ↦ 1)
      (fun _ ↦ hEX) (fun _ ↦ h1X) (fun _ ↦ zero_lt_one)
      ⟨fun _ ↦ hind1.2, by simp,
        Or.inr (by simpa only [Fin.sum_univ_one, one_smul] using hgt)⟩

/-- Minimal preference relation determined by a single indifference $a \sim b$. -/
def indifPairPref (a b f g : Ω → ℝ) : Prop := (f = a ∧ g = b) ∨ (f = b ∧ g = a)
lemma indifPairPref_def (a b f g : Ω → ℝ) :
    indifPairPref a b f g = ((f = a ∧ g = b) ∨ (f = b ∧ g = a)) := rfl
@[simp, grind =] lemma indifPairPref_iff {a b f g : Ω → ℝ} :
    indifPairPref a b f g ↔ (f = a ∧ g = b) ∨ (f = b ∧ g = a) := Iff.rfl
lemma indif_indifPairPref (a b : Ω → ℝ) : indif (indifPairPref a b) a b :=
  ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩

private lemma isRhoCoherent_gambleSimplyGt_pointMass (ω₀ : Ω) :
    IsRhoCoherent (Set.univ : Set (Ω → ℝ)) (fun f g ↦ g ω₀ ≤ f ω₀) gambleSimplyGt := by
  have hE : IsFieldExpectation ℝ ((⊤ : Submodule ℝ (Ω → ℝ)) : Set (Ω → ℝ)) (fun f ↦ f ω₀) :=
    ⟨fun _ ↦ rfl, fun _ _ _ _ _ _ _ ↦ by simp, fun _ _ _ _ hle ↦ hle ω₀⟩
  have hinc : IsRhoIncreasing ℝ ((⊤ : Submodule ℝ (Ω → ℝ)) : Set (Ω → ℝ))
      gambleSimplyGt (fun f ↦ f ω₀) := fun _ _ _ _ hgt ↦ hgt ω₀
  simpa [Submodule.top_coe] using (isRhoCoherent_of_isFieldExpectation_represents
    (fun _ ↦ trivial) hE hinc (fun _ _ _ _ ↦ Iff.rfl)).1

/-- For any event $E \ne \Omega$, the indifference $E \sim \varnothing$ is $\gtrdot$-coherent
(`gambleSimplyGt`). -/
theorem isRhoCoherent_gambleSimplyGt_indifEmpty (X : Set (Ω → ℝ)) {E : Set Ω}
    (hE_ne_univ : E ≠ Set.univ) :
    IsRhoCoherent X (indifPairPref (indicatorGamble E) (indicatorGamble ∅)) gambleSimplyGt := by
  obtain ⟨ω₀, hω₀⟩ : ∃ ω₀ : Ω, ω₀ ∉ E := by
    by_contra! hall; exact hE_ne_univ (Set.eq_univ_iff_forall.mpr hall)
  refine (isRhoCoherent_gambleSimplyGt_pointMass ω₀).mono_relExtends
    ⟨Set.subset_univ X, fun f _ g _ h ↦ ?_, fun f _ g _ h ↦ ?_⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hω₀]
  · rw [relAp_iff] at h
    rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact False.elim (h.2 (Or.inr ⟨rfl, rfl⟩))
    · exact False.elim (h.2 (Or.inl ⟨rfl, rfl⟩))

/-- For any event $E \ne \Omega$, the indifference $E \sim \varnothing$ is $\gg$-coherent
(`IsDeFinettiCoherent`). -/
theorem isDeFinettiCoherent_indifEmpty (X : Set (Ω → ℝ)) {E : Set Ω}
    (hE_ne_univ : E ≠ Set.univ) :
    IsDeFinettiCoherent X (indifPairPref (indicatorGamble E) (indicatorGamble ∅)) :=
  (isRhoCoherent_gambleSimplyGt_indifEmpty X hE_ne_univ).mono_rel fun _ _ h ↦ h.gambleSimplyGt

/-- For any nonempty event $E \ne \varnothing$, the indifference $\Omega \sim E$ is
$\gtrdot$-coherent (`gambleSimplyGt`). -/
theorem isRhoCoherent_gambleSimplyGt_indifUniv (X : Set (Ω → ℝ)) {E : Set Ω}
    (hE_ne_empty : E ≠ ∅) :
    IsRhoCoherent X (indifPairPref (indicatorGamble Set.univ) (indicatorGamble E))
      gambleSimplyGt := by
  obtain ⟨ω₁, hω₁⟩ := Set.nonempty_iff_ne_empty.mpr hE_ne_empty
  refine (isRhoCoherent_gambleSimplyGt_pointMass ω₁).mono_relExtends
    ⟨Set.subset_univ X, fun f _ g _ h ↦ ?_, fun f _ g _ h ↦ ?_⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hω₁]
  · rw [relAp_iff] at h
    rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact False.elim (h.2 (Or.inr ⟨rfl, rfl⟩))
    · exact False.elim (h.2 (Or.inl ⟨rfl, rfl⟩))

/-- For any nonempty event $E \ne \varnothing$, the indifference $\Omega \sim E$ is $\gg$-coherent
(`IsDeFinettiCoherent`). -/
theorem isDeFinettiCoherent_indifUniv (X : Set (Ω → ℝ)) {E : Set Ω}
    (hE_ne_empty : E ≠ ∅) :
    IsDeFinettiCoherent X (indifPairPref (indicatorGamble Set.univ) (indicatorGamble E)) :=
  (isRhoCoherent_gambleSimplyGt_indifUniv X hE_ne_empty).mono_rel fun _ _ h ↦ h.gambleSimplyGt

/-- If both $\mathbf{1}_H - \mathbf{1}_T \succsim \mathbf{0}$ and
$\mathbf{1}_T - \mathbf{1}_H \succsim \mathbf{0}$, then $(X, \succsim)$ is $\rho$-coherent only if
both $\mathbf{1}_H - \mathbf{1}_T \sim \mathbf{0}$ and
$\mathbf{1}_T - \mathbf{1}_H \sim \mathbf{0}$. -/
theorem indif_diff_indicators_of_isRhoCoherent {X : Set (Ω → ℝ)}
    {pref rho : (Ω → ℝ) → (Ω → ℝ) → Prop} {H T : Set Ω}
    (hHT : indicatorGamble H - indicatorGamble T ∈ X)
    (hTH : indicatorGamble T - indicatorGamble H ∈ X) (h0 : constGamble (Ω := Ω) 0 ∈ X)
    (hpHT : pref (indicatorGamble H - indicatorGamble T) (constGamble 0))
    (hpTH : pref (indicatorGamble T - indicatorGamble H) (constGamble 0))
    (hCoh : IsRhoCoherent X pref rho) :
    indif pref (indicatorGamble H - indicatorGamble T) (constGamble 0) ∧
      indif pref (indicatorGamble T - indicatorGamble H) (constGamble 0) := by
  have hbet : ∀ k : Fin 2, ¬ ¬ pref (constGamble 0)
      (![indicatorGamble H - indicatorGamble T, indicatorGamble T - indicatorGamble H] k) := by
    intro k hnk
    exact (isRhoCoherent_iff.mp hCoh) 2 (by omega)
      ![indicatorGamble H - indicatorGamble T, indicatorGamble T - indicatorGamble H]
      (fun _ ↦ constGamble 0) (fun _ ↦ 1)
      (fun i ↦ match i with | ⟨0, _⟩ => hHT | ⟨1, _⟩ => hTH)
      (fun _ ↦ h0) (fun _ ↦ zero_lt_one)
      ⟨fun i ↦ match i with | ⟨0, _⟩ => hpHT | ⟨1, _⟩ => hpTH,
        fun ω ↦ by simp [Fin.sum_univ_two], Or.inl ⟨k, hnk⟩⟩
  exact ⟨⟨hpHT, not_not.mp (hbet 0)⟩, ⟨hpTH, not_not.mp (hbet 1)⟩⟩

/-- When $H, T$ are nonempty disjoint events, universal indifference among
$\{\mathbf{1}_H - \mathbf{1}_T, \mathbf{1}_T - \mathbf{1}_H, \mathbf{0}\}$ is $>$-coherent
(`gambleWeakGt`). -/
theorem isRhoCoherent_gambleWeakGt_diff_indicators {H T : Set Ω} (hdisj : Disjoint H T)
    (hH : H.Nonempty) (hT : T.Nonempty) :
    let X : Set (Ω → ℝ) :=
      {indicatorGamble H - indicatorGamble T, indicatorGamble T - indicatorGamble H, constGamble 0}
    IsRhoCoherent X (fun f g ↦ f ∈ X ∧ g ∈ X) gambleWeakGt := by
  classical
  intro X; rw [isRhoCoherent_iff]; intro n _ f g c hf hg _ ⟨hp, _, hd⟩
  rcases hd with ⟨k, hnk⟩ | ⟨hle_fg, ω, hlt⟩
  · exact hnk ⟨(hp k).2, (hp k).1⟩
  · obtain ⟨ωH, hωH⟩ := hH; obtain ⟨ωT, hωT⟩ := hT
    have hHT_ne : ωH ∉ T := Set.disjoint_left.mp hdisj hωH
    have hTH_ne : ωT ∉ H := Set.disjoint_right.mp hdisj hωT
    let sgn (x : Ω → ℝ) : ℝ :=
      if x = indicatorGamble H - indicatorGamble T then 1
      else if x = indicatorGamble T - indicatorGamble H then -1 else 0
    have hsgn : ∀ x ∈ X, x = sgn x • (indicatorGamble H - indicatorGamble T) := fun x hx ↦ by
      rcases hx with rfl | rfl | rfl
      · simp [sgn]
      · by_cases heq : indicatorGamble T - indicatorGamble H = indicatorGamble H - indicatorGamble T
        · have h := congrFun heq ωH; simp [hωH, hHT_ne] at h; norm_num at h
        · simp [sgn, heq]
      · by_cases h1 : (constGamble 0 : Ω → ℝ) = indicatorGamble H - indicatorGamble T
        · have h := congrFun h1 ωH; simp [hωH, hHT_ne] at h
        · by_cases h2 : (constGamble 0 : Ω → ℝ) = indicatorGamble T - indicatorGamble H
          · have h := congrFun h2 ωT; simp [hωT, hTH_ne] at h
          · simp only [sgn, h1, h2, ↓reduceIte, zero_smul]; rfl
    let t : ℝ := ∑ i, c i * (sgn (g i) - sgn (f i))
    have hdiff : ∀ z : Ω, (∑ i, c i • g i) z - (∑ i, c i • f i) z =
        t * (indicatorGamble H z - indicatorGamble T z) := fun z ↦ by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, t, Finset.sum_mul]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hgi := congrFun (hsgn (g i) (hg i)) z; have hfi := congrFun (hsgn (f i) (hf i)) z
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hgi hfi
      rw [hgi, hfi]; ring
    have ht_nonneg : 0 ≤ t := by
      have h := hdiff ωH
      rw [indicatorGamble_of_mem hωH, indicatorGamble_of_notMem hHT_ne, sub_zero, mul_one] at h
      linarith [hle_fg ωH]
    have ht_nonpos : t ≤ 0 := by
      have h := hdiff ωT
      rw [indicatorGamble_of_notMem hTH_ne, indicatorGamble_of_mem hωT, zero_sub, mul_neg,
        mul_one] at h
      linarith [hle_fg ωT]
    have ht0 : t = 0 := le_antisymm ht_nonpos ht_nonneg
    have hlt' := hdiff ω; rw [ht0, zero_mul] at hlt'; linarith
end Example1CoherenceAndIncoherence

section Example2KLinearCoherence

/-- State space $\Omega = \{q \in \mathbb{Q} : q > 0\}$ of positive rational numbers. -/
abbrev PosRat : Type := {q : ℚ // 0 < q}
instance : Nonempty PosRat := ⟨⟨1, zero_lt_one⟩⟩

/-- First gamble $g_1$ on `PosRat`, equal to $-(q + \alpha)/(2\alpha q)$ for $q > \alpha$ and
$(q + \alpha)/(2\alpha q)$ for $q < \alpha$. -/
noncomputable def hilbertGamble1 (α : ℝ) (q : PosRat) : ℝ :=
  if α < (q.1 : ℝ) then -(((q.1 : ℝ) + α) / (2 * α * (q.1 : ℝ)))
  else ((q.1 : ℝ) + α) / (2 * α * (q.1 : ℝ))
lemma hilbertGamble1_def (α : ℝ) (q : PosRat) :
    hilbertGamble1 α q = if α < (q.1 : ℝ) then -(((q.1 : ℝ) + α) / (2 * α * (q.1 : ℝ)))
      else ((q.1 : ℝ) + α) / (2 * α * (q.1 : ℝ)) := rfl
@[simp, grind =] lemma hilbertGamble1_of_gt {α : ℝ} {q : PosRat} (h : α < (q.1 : ℝ)) :
    hilbertGamble1 α q = -(((q.1 : ℝ) + α) / (2 * α * (q.1 : ℝ))) := by
  simp [hilbertGamble1_def, h]
@[simp, grind =] lemma hilbertGamble1_of_lt {α : ℝ} {q : PosRat} (h : (q.1 : ℝ) < α) :
    hilbertGamble1 α q = ((q.1 : ℝ) + α) / (2 * α * (q.1 : ℝ)) := by
  simp [hilbertGamble1_def, not_lt_of_gt h]

/-- Second gamble $g_2$ on `PosRat`, equal to $1$ for $q > \alpha$ and $-1$ for $q < \alpha$. -/
noncomputable def hilbertGamble2 (α : ℝ) (q : PosRat) : ℝ := if α < (q.1 : ℝ) then 1 else -1
lemma hilbertGamble2_def (α : ℝ) (q : PosRat) :
    hilbertGamble2 α q = if α < (q.1 : ℝ) then 1 else -1 := rfl
@[simp, grind =] lemma hilbertGamble2_of_gt {α : ℝ} {q : PosRat} (h : α < (q.1 : ℝ)) :
    hilbertGamble2 α q = 1 := by simp [hilbertGamble2_def, h]
@[simp, grind =] lemma hilbertGamble2_of_lt {α : ℝ} {q : PosRat} (h : (q.1 : ℝ) < α) :
    hilbertGamble2 α q = -1 := by simp [hilbertGamble2_def, not_lt_of_gt h]

/-- Three-gamble domain $\mathscr{X} = \{\mathbf{0}, g_1, g_2\}$ on `PosRat`. -/
noncomputable def hilbertDomain (α : ℝ) : Set (PosRat → ℝ) :=
  {constGamble 0, hilbertGamble1 α, hilbertGamble2 α}
lemma hilbertDomain_def (α : ℝ) :
    hilbertDomain α = {constGamble 0, hilbertGamble1 α, hilbertGamble2 α} := rfl

/-- Strict-preference relation on `hilbertDomain α` determined by $\mathbf{0} \succ g_1$ and
$\mathbf{0} \succ g_2$. -/
noncomputable def hilbertStrictPref (α : ℝ) (f g : PosRat → ℝ) : Prop :=
  f = constGamble 0 ∧ (g = hilbertGamble1 α ∨ g = hilbertGamble2 α)
lemma hilbertStrictPref_def (α : ℝ) (f g : PosRat → ℝ) :
    hilbertStrictPref α f g =
      (f = constGamble 0 ∧ (g = hilbertGamble1 α ∨ g = hilbertGamble2 α)) := rfl

/-- Indifference-preference relation on `hilbertDomain α` determined by $\mathbf{0} \sim g_1$ and
$\mathbf{0} \sim g_2$. -/
noncomputable def hilbertIndifPref (α : ℝ) (f g : PosRat → ℝ) : Prop :=
  (f = constGamble 0 ∧ (g = hilbertGamble1 α ∨ g = hilbertGamble2 α)) ∨
    (g = constGamble 0 ∧ (f = hilbertGamble1 α ∨ f = hilbertGamble2 α))
lemma hilbertIndifPref_def (α : ℝ) (f g : PosRat → ℝ) :
    hilbertIndifPref α f g =
      ((f = constGamble 0 ∧ (g = hilbertGamble1 α ∨ g = hilbertGamble2 α)) ∨
        (g = constGamble 0 ∧ (f = hilbertGamble1 α ∨ f = hilbertGamble2 α))) := rfl

private lemma mem_bot_subfield_real_iff {x : ℝ} :
    x ∈ (⊥ : Subfield ℝ) ↔ ∃ q : ℚ, (q : ℝ) = x :=
  ⟨fun hx ↦ bot_le (a := (Rat.castHom ℝ).fieldRange) hx, by
    rintro ⟨q, rfl⟩; rw [Rat.cast_def]
    exact div_mem (intCast_mem (⊥ : Subfield ℝ) q.num) (natCast_mem (⊥ : Subfield ℝ) q.den)⟩

private lemma hilbertGamble_distinct {α : ℝ} (hα : 0 < α) :
    hilbertGamble1 α ≠ constGamble 0 ∧ hilbertGamble2 α ≠ constGamble 0 ∧
      hilbertGamble1 α ≠ hilbertGamble2 α := by
  obtain ⟨N, hN⟩ := exists_nat_gt α
  have hNpos : 0 < (N : ℚ) := by have : (0 : ℝ) < N := hα.trans hN; exact_mod_cast this
  let q : PosRat := ⟨N, hNpos⟩
  have hq : α < (q.1 : ℝ) := by simpa [q] using hN
  have hpos : 0 < ((q.1 : ℝ) + α) / (2 * α * (q.1 : ℝ)) := by positivity
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrFun h q; rw [hilbertGamble1_of_gt hq, constGamble_apply] at h1; linarith
  · have h1 := congrFun h q; rw [hilbertGamble2_of_gt hq, constGamble_apply] at h1; norm_num at h1
  · have h1 := congrFun h q; rw [hilbertGamble1_of_gt hq, hilbertGamble2_of_gt hq] at h1; linarith

private lemma eq_zero_of_rat_comb_hilbertGamble_nonneg {α : ℝ} (hα : 0 < α)
    (hα_irr : Irrational α) {a b : ℚ}
    (hle : gambleLe 0 ((a : ℝ) • hilbertGamble1 α + (b : ℝ) • hilbertGamble2 α)) :
    a = 0 ∧ b = 0 := by
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt α
  have hN₁_pos : 0 < (N₁ : ℚ) := by have : (0 : ℝ) < N₁ := hα.trans hN₁; exact_mod_cast this
  let q_big : PosRat := ⟨N₁, hN₁_pos⟩
  have hq_big : α < (q_big.1 : ℝ) := by simpa [q_big] using hN₁
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / α)
  have hN₂_pos : 0 < (N₂ : ℝ) := (one_div_pos.mpr hα).trans hN₂
  have hq_small_pos : 0 < (1 / (N₂ : ℚ)) := by
    have : (0 : ℚ) < N₂ := by exact_mod_cast hN₂_pos
    positivity
  let q_small : PosRat := ⟨1 / N₂, hq_small_pos⟩
  have hq_small : (q_small.1 : ℝ) < α := by
    change ((1 / (N₂ : ℚ) : ℚ) : ℝ) < α; push_cast; exact (one_div_lt hN₂_pos hα).mpr hN₂
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · obtain ⟨M, hM⟩ := exists_nat_gt (max (1 / α) (2 * (-(b : ℝ) + 1) / -(a : ℝ)))
      have hM_inv : 1 / α < (M : ℝ) := (le_max_left _ _).trans_lt hM
      have hM_bd : 2 * (-(b : ℝ) + 1) / -(a : ℝ) < (M : ℝ) := (le_max_right _ _).trans_lt hM
      have hM_pos : 0 < (M : ℝ) := (one_div_pos.mpr hα).trans hM_inv
      have hqM_pos : 0 < (1 / (M : ℚ)) := by
        have : (0 : ℚ) < M := by exact_mod_cast hM_pos
        positivity
      let qM : PosRat := ⟨1 / M, hqM_pos⟩
      have hqM_lt : (qM.1 : ℝ) < α := by
        change ((1 / (M : ℚ) : ℚ) : ℝ) < α; push_cast; exact (one_div_lt hM_pos hα).mpr hM_inv
      have hval := hle qM
      simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hilbertGamble1_of_lt hqM_lt, hilbertGamble2_of_lt hqM_lt] at hval
      have hqM_val : (qM.1 : ℝ) = 1 / (M : ℝ) := by simp [qM]
      have ha_neg : 0 < -(a : ℝ) := neg_pos.mpr (by exact_mod_cast ha)
      have hgt1 : 1 / (2 * (qM.1 : ℝ)) < ((qM.1 : ℝ) + α) / (2 * α * (qM.1 : ℝ)) := by
        have hqp : 0 < (qM.1 : ℝ) := by rw [hqM_val]; positivity
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have hgt2 : -(b : ℝ) + 1 < -(a : ℝ) * (1 / (2 * (qM.1 : ℝ))) := by
        rw [hqM_val, show 1 / (2 * (1 / (M : ℝ))) = (M : ℝ) / 2 by field_simp]
        linarith [(div_lt_iff₀ ha_neg).mp hM_bd]
      nlinarith
    · have hval := hle q_small
      simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_zero, zero_mul,
        add_zero, hilbertGamble1_of_lt hq_small] at hval
      have hpos_g : 0 < ((q_small.1 : ℝ) + α) / (2 * α * (q_small.1 : ℝ)) := by
        have : 0 < (q_small.1 : ℝ) := by exact_mod_cast q_small.2
        positivity
      nlinarith [show (a : ℝ) < 0 by exact_mod_cast ha]
    · have hval := hle q_small
      simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hilbertGamble1_of_lt hq_small, hilbertGamble2_of_lt hq_small] at hval
      have hpos_g : 0 < ((q_small.1 : ℝ) + α) / (2 * α * (q_small.1 : ℝ)) := by
        have : 0 < (q_small.1 : ℝ) := by exact_mod_cast q_small.2
        positivity
      nlinarith [show (a : ℝ) < 0 by exact_mod_cast ha, show 0 < (b : ℝ) by exact_mod_cast hb]
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · have hval := hle q_big
      simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_zero, zero_mul,
        zero_add, hilbertGamble2_of_gt hq_big, mul_one] at hval
      linarith [show (b : ℝ) < 0 by exact_mod_cast hb]
    · exact ⟨rfl, rfl⟩
    · have hval := hle q_small
      simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_zero, zero_mul,
        zero_add, hilbertGamble2_of_lt hq_small] at hval
      linarith [show 0 < (b : ℝ) by exact_mod_cast hb]
  · rcases le_or_gt b 0 with hb | hb
    · have hval := hle q_big
      simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hilbertGamble1_of_gt hq_big, hilbertGamble2_of_gt hq_big, mul_one] at hval
      have hpos_g : 0 < ((q_big.1 : ℝ) + α) / (2 * α * (q_big.1 : ℝ)) := by
        have : 0 < (q_big.1 : ℝ) := by exact_mod_cast q_big.2
        positivity
      nlinarith [show 0 < (a : ℝ) by exact_mod_cast ha, show (b : ℝ) ≤ 0 by exact_mod_cast hb]
    · let q_ab : PosRat := ⟨a / b, div_pos ha hb⟩
      have hne_α : (q_ab.1 : ℝ) ≠ α := fun heq ↦ hα_irr ⟨q_ab.1, heq⟩
      have hb_gt : 0 < (b : ℝ) := by exact_mod_cast hb
      have hab_eq : (a : ℝ) = (b : ℝ) * (q_ab.1 : ℝ) := by
        simp [q_ab, mul_div_cancel₀ _ hb_gt.ne']
      have hqp : 0 < (q_ab.1 : ℝ) := by exact_mod_cast q_ab.2
      have hval := hle q_ab
      rcases lt_or_gt_of_ne hne_α with hlt_α | hgt_α
      · simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          hilbertGamble1_of_lt hlt_α, hilbertGamble2_of_lt hlt_α] at hval
        have hcalc : (a : ℝ) * (((q_ab.1 : ℝ) + α) / (2 * α * (q_ab.1 : ℝ))) + (b : ℝ) * (-1) =
            (b : ℝ) * ((q_ab.1 : ℝ) - α) / (2 * α) := by rw [hab_eq]; field_simp; ring
        rw [hcalc] at hval
        linarith [div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hb_gt (sub_neg.mpr hlt_α))
          (by positivity : 0 < 2 * α)]
      · simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          hilbertGamble1_of_gt hgt_α, hilbertGamble2_of_gt hgt_α] at hval
        have hcalc : (a : ℝ) * -(((q_ab.1 : ℝ) + α) / (2 * α * (q_ab.1 : ℝ))) + (b : ℝ) * 1 =
            (b : ℝ) * (α - (q_ab.1 : ℝ)) / (2 * α) := by rw [hab_eq]; field_simp; ring
        rw [hcalc] at hval
        linarith [div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hb_gt (sub_neg.mpr hgt_α))
          (by positivity : 0 < 2 * α)]

/-- For positive irrational $\alpha$, `hilbertStrictPref α` on `hilbertDomain α` is
$\mathbb{Q}$-linear $>$-coherent (`gambleWeakGt`). -/
theorem hilbertStrictPref_isRatLinearCoherent_gambleWeakGt {α : ℝ} (hα : 0 < α)
    (hα_irr : Irrational α) :
    IsKLinearRhoCoherent (⊥ : Subfield ℝ) (hilbertDomain α) (hilbertStrictPref α) gambleWeakGt := by
  classical
  obtain ⟨_, _, hg12_ne⟩ := hilbertGamble_distinct hα
  rw [isKLinearRhoCoherent_iff]; intro n hn f g c _ _ hc ⟨hp, hle, _⟩
  choose q hq using fun i ↦ mem_bot_subfield_real_iff.mp (hc i).1
  have hq_pos : ∀ i, 0 < q i := fun i ↦ by
    have : (0 : ℝ) < (q i : ℝ) := by rw [hq i]; exact (hc i).2
    exact_mod_cast this
  let a : ℚ := ∑ i, if g i = hilbertGamble1 α then q i else 0
  let b : ℚ := ∑ i, if g i = hilbertGamble2 α then q i else 0
  have hsum_eq : ∑ i, c i • g i - ∑ i, c i • f i =
      (a : ℝ) • hilbertGamble1 α + (b : ℝ) • hilbertGamble2 α := by
    have hf0 : ∑ i, c i • f i = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rw [(hp i).1, constGamble_zero, smul_zero]
    rw [hf0, sub_zero]; ext x
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b, Rat.cast_sum,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases (hp i).2 with hgi | hgi
    · simp [hgi, hg12_ne, hq i]
    · simp [hgi, hg12_ne.symm, hq i]
  have hle0 : gambleLe 0 ((a : ℝ) • hilbertGamble1 α + (b : ℝ) • hilbertGamble2 α) := fun x ↦ by
    have hx := hle x; have hs := congrFun hsum_eq x
    simp only [Pi.sub_apply] at hs; simp only [Pi.zero_apply]; linarith
  obtain ⟨ha0, hb0⟩ := eq_zero_of_rat_comb_hilbertGamble_nonneg hα hα_irr hle0
  have hab_pos : 0 < a + b := by
    have hsum_ab : a + b = ∑ i : Fin n, q i := by
      simp only [a, b, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases (hp i).2 with hgi | hgi <;> simp [hgi, hg12_ne, hg12_ne.symm]
    rw [hsum_ab]; exact Finset.sum_pos (fun i _ ↦ hq_pos i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  linarith

/-- For positive irrational $\alpha$, `hilbertStrictPref α` is $\mathbb{Q}$-linear
$\gtrdot$-coherent (`gambleSimplyGt`). -/
theorem hilbertStrictPref_isRatLinearCoherent_gambleSimplyGt {α : ℝ} (hα : 0 < α)
    (hα_irr : Irrational α) :
    IsKLinearRhoCoherent (⊥ : Subfield ℝ) (hilbertDomain α)
      (hilbertStrictPref α) gambleSimplyGt :=
  (hilbertStrictPref_isRatLinearCoherent_gambleWeakGt hα hα_irr).mono_rel fun _ _ h ↦
    h.gambleWeakGt

/-- For positive irrational $\alpha$, `hilbertStrictPref α` is $\mathbb{Q}$-linear $\gg$-coherent
(`gambleUnifGt`). -/
theorem hilbertStrictPref_isRatLinearCoherent_gambleUnifGt {α : ℝ} (hα : 0 < α)
    (hα_irr : Irrational α) :
    IsKLinearRhoCoherent (⊥ : Subfield ℝ) (hilbertDomain α)
      (hilbertStrictPref α) gambleUnifGt :=
  (hilbertStrictPref_isRatLinearCoherent_gambleSimplyGt hα hα_irr).mono_rel fun _ _ h ↦
    h.gambleSimplyGt

private lemma gambleSimplyGt_alpha_hilbertGamble {α : ℝ} (hα : 0 < α) (hα_irr : Irrational α) :
    gambleSimplyGt (α • hilbertGamble1 α + (1 : ℝ) • hilbertGamble2 α) (constGamble 0) := by
  intro q
  have hne : (q.1 : ℝ) ≠ α := fun heq ↦ hα_irr ⟨q.1, heq⟩
  have hqp : 0 < (q.1 : ℝ) := by exact_mod_cast q.2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp only [constGamble_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul,
      hilbertGamble1_of_lt hlt, hilbertGamble2_of_lt hlt]
    have hcalc : α * (((q.1 : ℝ) + α) / (2 * α * (q.1 : ℝ))) + -1 =
        (α - (q.1 : ℝ)) / (2 * (q.1 : ℝ)) := by field_simp; ring
    rw [hcalc]; exact div_pos (sub_pos.mpr hlt) (by positivity)
  · simp only [constGamble_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul,
      hilbertGamble1_of_gt hgt, hilbertGamble2_of_gt hgt]
    have hcalc : α * -(((q.1 : ℝ) + α) / (2 * α * (q.1 : ℝ))) + 1 =
        ((q.1 : ℝ) - α) / (2 * (q.1 : ℝ)) := by field_simp; ring
    rw [hcalc]; exact div_pos (sub_pos.mpr hgt) (by positivity)

/-- For positive irrational $\alpha$, `hilbertStrictPref α` is $\mathbb{R}$-linear
$\gtrdot$-incoherent (`gambleSimplyGt`). -/
theorem not_hilbertStrictPref_isRhoCoherent_gambleSimplyGt {α : ℝ} (hα : 0 < α)
    (hα_irr : Irrational α) :
    ¬ IsRhoCoherent (hilbertDomain α) (hilbertStrictPref α) gambleSimplyGt := by
  intro hCoh
  have hgt := gambleSimplyGt_alpha_hilbertGamble hα hα_irr
  exact (isRhoCoherent_iff.mp hCoh) 2 (by omega)
    (fun _ ↦ constGamble 0) ![hilbertGamble1 α, hilbertGamble2 α] ![α, 1]
    (fun _ ↦ Or.inl rfl)
    (fun i ↦ match i with | ⟨0, _⟩ => Or.inr (Or.inl rfl) | ⟨1, _⟩ => Or.inr (Or.inr rfl))
    (fun i ↦ match i with | ⟨0, _⟩ => hα | ⟨1, _⟩ => zero_lt_one)
    ⟨fun i ↦ match i with | ⟨0, _⟩ => ⟨rfl, Or.inl rfl⟩ | ⟨1, _⟩ => ⟨rfl, Or.inr rfl⟩,
      by simpa [Fin.sum_univ_two, constGamble_zero] using hgt.gambleLe,
      Or.inr (by simpa [Fin.sum_univ_two, constGamble_zero] using hgt)⟩

/-- For positive irrational $\alpha$, `hilbertStrictPref α` is $\mathbb{R}$-linear $>$-incoherent
(`gambleWeakGt`). -/
theorem not_hilbertStrictPref_isRhoCoherent_gambleWeakGt {α : ℝ} (hα : 0 < α)
    (hα_irr : Irrational α) :
    ¬ IsRhoCoherent (hilbertDomain α) (hilbertStrictPref α) gambleWeakGt :=
  fun hCoh ↦ not_hilbertStrictPref_isRhoCoherent_gambleSimplyGt hα hα_irr
    (hCoh.mono_rel fun _ _ h ↦ h.gambleWeakGt)

/-- For positive irrational $\alpha$, the strict preference `hilbertStrictPref α`
($\mathbf{0} \succ g_1$, $\mathbf{0} \succ g_2$) is not $\mathbb{R}$-linear $\gg$-coherent
(`IsDeFinettiCoherent`), because $g_1 \not\succsim \mathbf{0}$ and $\alpha g_1 + g_2 \ge 0$. -/
theorem not_hilbertStrictPref_isDeFinettiCoherent {α : ℝ} (hα : 0 < α)
    (hα_irr : Irrational α) :
    ¬ IsDeFinettiCoherent (hilbertDomain α) (hilbertStrictPref α) := by
  intro hCoh
  obtain ⟨hg10, _, _⟩ := hilbertGamble_distinct hα
  have hgt := gambleSimplyGt_alpha_hilbertGamble hα hα_irr
  exact (isDeFinettiCoherent_iff.mp hCoh) 2 (by omega)
    (fun _ ↦ constGamble 0) ![hilbertGamble1 α, hilbertGamble2 α] ![α, 1]
    (fun _ ↦ Or.inl rfl)
    (fun i ↦ match i with | ⟨0, _⟩ => Or.inr (Or.inl rfl) | ⟨1, _⟩ => Or.inr (Or.inr rfl))
    (fun i ↦ match i with | ⟨0, _⟩ => hα | ⟨1, _⟩ => zero_lt_one)
    ⟨fun i ↦ match i with | ⟨0, _⟩ => ⟨rfl, Or.inl rfl⟩ | ⟨1, _⟩ => ⟨rfl, Or.inr rfl⟩,
      by simpa [Fin.sum_univ_two, constGamble_zero] using hgt.gambleLe,
      Or.inl ⟨0, fun hrev ↦ hg10 hrev.1⟩⟩

/-- For positive irrational $\alpha$, the indifference preference `hilbertIndifPref α`
($\mathbf{0} \sim g_1$, $\mathbf{0} \sim g_2$) is $\mathbb{Q}$-linear $>$-coherent. -/
theorem hilbertIndifPref_isRatLinearCoherent_gambleWeakGt {α : ℝ} (hα : 0 < α)
    (hα_irr : Irrational α) :
    IsKLinearRhoCoherent (⊥ : Subfield ℝ) (hilbertDomain α) (hilbertIndifPref α) gambleWeakGt := by
  classical
  obtain ⟨hg10, hg20, hg12⟩ := hilbertGamble_distinct hα
  rw [isKLinearRhoCoherent_iff]; intro n _ f g c hf hg hc ⟨hp, _, hd⟩
  rcases hd with ⟨k, hnk⟩ | ⟨hle_fg, ω, hlt⟩
  · exact hnk ((hp k).elim Or.inr Or.inl)
  · choose q hq using fun i ↦ mem_bot_subfield_real_iff.mp (hc i).1
    let c₁ (x : PosRat → ℝ) : ℚ := if x = hilbertGamble1 α then 1 else 0
    let c₂ (x : PosRat → ℝ) : ℚ := if x = hilbertGamble2 α then 1 else 0
    have hexp : ∀ x ∈ hilbertDomain α,
        x = (c₁ x : ℝ) • hilbertGamble1 α + (c₂ x : ℝ) • hilbertGamble2 α := fun x hx ↦ by
      rcases hx with rfl | rfl | rfl
      · simp only [c₁, c₂, hg10.symm, hg20.symm, ↓reduceIte, Rat.cast_zero, zero_smul, add_zero]
        rfl
      · simp [c₁, c₂, hg12]
      · simp [c₁, c₂, hg12.symm]
    let a : ℚ := ∑ i, q i * (c₁ (g i) - c₁ (f i))
    let b : ℚ := ∑ i, q i * (c₂ (g i) - c₂ (f i))
    have hdiff : ∀ z : PosRat, (∑ i, c i • g i) z - (∑ i, c i • f i) z =
        ((a : ℝ) • hilbertGamble1 α + (b : ℝ) • hilbertGamble2 α) z := fun z ↦ by
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b, Rat.cast_sum,
        Rat.cast_mul, Rat.cast_sub, Finset.sum_mul]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hgi := congrFun (hexp (g i) (hg i)) z; have hfi := congrFun (hexp (f i) (hf i)) z
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hgi hfi
      rw [← hq i, hgi, hfi]; ring
    have hle0 : gambleLe 0 ((a : ℝ) • hilbertGamble1 α + (b : ℝ) • hilbertGamble2 α) := fun z ↦ by
      have hz := hle_fg z; have hd := hdiff z; simp only [Pi.zero_apply]; linarith
    obtain ⟨ha0, hb0⟩ := eq_zero_of_rat_comb_hilbertGamble_nonneg hα hα_irr hle0
    have hω := hdiff ω; rw [ha0, hb0] at hω
    simp only [Rat.cast_zero, zero_smul, add_zero, Pi.zero_apply] at hω; linarith

/-- For positive irrational $\alpha$, the indifference preference `hilbertIndifPref α`
($\mathbf{0} \sim g_1$, $\mathbf{0} \sim g_2$) is $\mathbb{R}$-linear $\gtrdot$-incoherent. -/
theorem not_hilbertIndifPref_isRhoCoherent_gambleSimplyGt {α : ℝ} (hα : 0 < α)
    (hα_irr : Irrational α) :
    ¬ IsRhoCoherent (hilbertDomain α) (hilbertIndifPref α) gambleSimplyGt := by
  intro hCoh
  have hgt := gambleSimplyGt_alpha_hilbertGamble hα hα_irr
  exact (isRhoCoherent_iff.mp hCoh) 2 (by omega)
    (fun _ ↦ constGamble 0) ![hilbertGamble1 α, hilbertGamble2 α] ![α, 1]
    (fun _ ↦ Or.inl rfl)
    (fun i ↦ match i with | ⟨0, _⟩ => Or.inr (Or.inl rfl) | ⟨1, _⟩ => Or.inr (Or.inr rfl))
    (fun i ↦ match i with | ⟨0, _⟩ => hα | ⟨1, _⟩ => zero_lt_one)
    ⟨fun i ↦ match i with
        | ⟨0, _⟩ => Or.inl ⟨rfl, Or.inl rfl⟩ | ⟨1, _⟩ => Or.inl ⟨rfl, Or.inr rfl⟩,
      by simpa [Fin.sum_univ_two, constGamble_zero] using hgt.gambleLe,
      Or.inr (by simpa [Fin.sum_univ_two, constGamble_zero] using hgt)⟩

/-- For any $\alpha > 0$, the indifference preference `hilbertIndifPref α`
($\mathbf{0} \sim g_1$, $\mathbf{0} \sim g_2$) is $\mathbb{R}$-linear $\gg$-coherent
(`IsDeFinettiCoherent`). -/
theorem hilbertIndifPref_isDeFinettiCoherent {α : ℝ} (hα : 0 < α) :
    IsDeFinettiCoherent (hilbertDomain α) (hilbertIndifPref α) := by
  classical
  obtain ⟨hg10, hg20, hg12⟩ := hilbertGamble_distinct hα
  rw [isDeFinettiCoherent_iff]; intro n _ f g c hf hg _ ⟨hp, _, hd⟩
  rcases hd with ⟨k, hnk⟩ | ⟨ε, hε, hε_le⟩
  · exact hnk ((hp k).elim Or.inr Or.inl)
  · let c₁ (x : PosRat → ℝ) : ℝ := if x = hilbertGamble1 α then 1 else 0
    let c₂ (x : PosRat → ℝ) : ℝ := if x = hilbertGamble2 α then 1 else 0
    have hexp : ∀ x ∈ hilbertDomain α,
        x = c₁ x • hilbertGamble1 α + c₂ x • hilbertGamble2 α := fun x hx ↦ by
      rcases hx with rfl | rfl | rfl
      · simp only [c₁, c₂, hg10.symm, hg20.symm, ↓reduceIte, zero_smul, add_zero]; rfl
      · simp [c₁, c₂, hg12]
      · simp [c₁, c₂, hg12.symm]
    let a : ℝ := ∑ i, c i * (c₁ (g i) - c₁ (f i))
    let b : ℝ := ∑ i, c i * (c₂ (g i) - c₂ (f i))
    have hbound : ∀ z : PosRat, ε ≤ a * hilbertGamble1 α z + b * hilbertGamble2 α z := fun z ↦ by
      have hz := hε_le z
      have hdiff : (∑ i, c i • g i) z - (∑ i, c i • f i) z =
          a * hilbertGamble1 α z + b * hilbertGamble2 α z := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, a, b, Finset.sum_mul]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hgi := congrFun (hexp (g i) (hg i)) z; have hfi := congrFun (hexp (f i) (hf i)) z
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hgi hfi
        rw [hgi, hfi]; ring
      linarith
    let δ : ℝ := min (α / 2) (ε * α ^ 2 / (|a| + 1))
    have hδ_pos : 0 < δ := lt_min (half_pos hα) (div_pos (by positivity) (by positivity))
    obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ := exists_rat_btwn (lt_add_of_pos_right α hδ_pos)
    obtain ⟨q₂, hq₂_gt, hq₂_lt⟩ := exists_rat_btwn (sub_lt_self α hδ_pos)
    have hq₁_pos : 0 < q₁ := by have : (0 : ℝ) < q₁ := hα.trans hq₁_gt; exact_mod_cast this
    have hq₂_half : α / 2 < (q₂ : ℝ) := by linarith [min_le_left (α / 2) (ε * α ^ 2 / (|a| + 1))]
    have hq₂_pos : 0 < q₂ := by
      have : (0 : ℝ) < q₂ := (half_pos hα).trans hq₂_half; exact_mod_cast this
    let z₁ : PosRat := ⟨q₁, hq₁_pos⟩; let z₂ : PosRat := ⟨q₂, hq₂_pos⟩
    have hb₁ := hbound z₁; have hb₂ := hbound z₂
    rw [hilbertGamble1_of_gt (q := z₁) hq₁_gt, hilbertGamble2_of_gt (q := z₁) hq₁_gt] at hb₁
    rw [hilbertGamble1_of_lt (q := z₂) hq₂_lt, hilbertGamble2_of_lt (q := z₂) hq₂_lt] at hb₂
    dsimp only [z₁, z₂] at hb₁ hb₂
    have hq₁_rpos : 0 < (q₁ : ℝ) := hα.trans hq₁_gt
    have hq₂_rpos : 0 < (q₂ : ℝ) := (half_pos hα).trans hq₂_half
    have hsum_id : (a * -(((q₁ : ℝ) + α) / (2 * α * (q₁ : ℝ))) + b * 1) +
        (a * (((q₂ : ℝ) + α) / (2 * α * (q₂ : ℝ))) + b * -1) =
        a * ((q₁ : ℝ) - α) / (2 * α * (q₁ : ℝ)) +
          a * (α - (q₂ : ℝ)) / (2 * α * (q₂ : ℝ)) := by field_simp; ring
    have h2ε : 2 * ε ≤ a * ((q₁ : ℝ) - α) / (2 * α * (q₁ : ℝ)) +
        a * (α - (q₂ : ℝ)) / (2 * α * (q₂ : ℝ)) := by linarith [hb₁, hb₂, hsum_id]
    have ht₁ : a * ((q₁ : ℝ) - α) / (2 * α * (q₁ : ℝ)) ≤ |a| * δ / (2 * α ^ 2) := by
      have hnum : a * ((q₁ : ℝ) - α) ≤ |a| * δ :=
        (mul_le_mul_of_nonneg_right (le_abs_self a) (sub_pos.mpr hq₁_gt).le).trans
          (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg a))
      exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith))
    have ht₂ : a * (α - (q₂ : ℝ)) / (2 * α * (q₂ : ℝ)) ≤ |a| * δ / α ^ 2 := by
      have hnum : a * (α - (q₂ : ℝ)) ≤ |a| * δ :=
        (mul_le_mul_of_nonneg_right (le_abs_self a) (sub_pos.mpr hq₂_lt).le).trans
          (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg a))
      exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith))
    have hδ_bd : |a| * δ / α ^ 2 < ε := by
      have h1 : |a| * δ ≤ |a| * (ε * α ^ 2 / (|a| + 1)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg a)
      have h2 : |a| * (ε * α ^ 2 / (|a| + 1)) < ε * α ^ 2 := by
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm (ε * α ^ 2)]
        exact mul_lt_mul_of_pos_right (lt_add_one |a|) (by positivity)
      exact (div_lt_iff₀ (by positivity)).mpr (h1.trans_lt h2)
    have hhalf_bd : |a| * δ / (2 * α ^ 2) = (|a| * δ / α ^ 2) / 2 := by
      rw [div_div, mul_comm (α ^ 2) 2]
    linarith
end Example2KLinearCoherence

section Example4PigeonholeAndElementaryEvents
universe u

/-- Family $\mathscr{X} = \{\mathbf{1}_{\{\omega\}} : \omega \in \Omega\}$ of elementary-event
indicator gambles. -/
noncomputable def elementaryEvents (Ω : Type u) : Set (Ω → ℝ) :=
  Set.range fun ω : Ω ↦ indicatorGamble ({ω} : Set Ω)
lemma elementaryEvents_def (Ω : Type u) :
    elementaryEvents Ω = Set.range fun ω : Ω ↦ indicatorGamble ({ω} : Set Ω) := rfl
@[simp, grind =] lemma mem_elementaryEvents_iff {Ω : Type u} {f : Ω → ℝ} :
    f ∈ elementaryEvents Ω ↔ ∃ ω : Ω, indicatorGamble ({ω} : Set Ω) = f := Iff.rfl

lemma indicatorGamble_singleton_injective {Ω : Type u} :
    Function.Injective (fun ω : Ω ↦ indicatorGamble ({ω} : Set Ω)) :=
  fun _ _ h ↦ Set.singleton_eq_singleton_iff.mp (indicatorGamble_injective h)

/-- Any complete preorder (weak order) on `elementaryEvents Ω` is $>$-coherent (`gambleWeakGt`). -/
theorem isRhoCoherent_elementaryEvents_gambleWeakGt {Ω : Type u}
    {pref : (Ω → ℝ) → (Ω → ℝ) → Prop} (hWO : IsWeakOrderOn (elementaryEvents Ω) pref) :
    IsRhoCoherent (elementaryEvents Ω) pref gambleWeakGt := by
  classical
  rw [isRhoCoherent_iff]; intro n _ f g c hf hg hc ⟨hp, hle, hd⟩
  choose a ha using fun i ↦ mem_elementaryEvents_iff.mp (hf i)
  choose b hb using fun i ↦ mem_elementaryEvents_iff.mp (hg i)
  have hsum_ind : ∀ (v : Fin n → Ω) (S : Finset Ω),
      ∑ ω ∈ S, (∑ i, c i • indicatorGamble ({v i} : Set Ω)) ω =
        ∑ i ∈ Finset.univ.filter (fun i ↦ v i ∈ S), c i := fun v S ↦ by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hvi : v i ∈ S
    · simp only [hvi, ↓reduceIte]; rw [Finset.sum_eq_single (v i)]
      · simp
      · intro ω _ hne; simp [Set.mem_singleton_iff, hne]
      · intro hnot; exact absurd hvi hnot
    · simp only [hvi, ↓reduceIte]; refine Finset.sum_eq_zero fun ω hω ↦ ?_
      have hne : ω ≠ v i := fun heq ↦ hvi (heq ▸ hω)
      simp [Set.mem_singleton_iff, hne]
  have hA_eq : ∑ i, c i • f i = ∑ i, c i • indicatorGamble ({a i} : Set Ω) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [ha i]
  have hB_eq : ∑ i, c i • g i = ∑ i, c i • indicatorGamble ({b i} : Set Ω) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hb i]
  rcases hd with ⟨k, hnk⟩ | ⟨hle_fg, ω₀, hlt⟩
  · let fk := indicatorGamble ({a k} : Set Ω)
    have hfk_mem : fk ∈ elementaryEvents Ω := ⟨a k, rfl⟩
    let D : Finset Ω := (Finset.univ.image a).filter
      fun ω ↦ pref (indicatorGamble ({ω} : Set Ω)) fk
    let I_hi : Finset (Fin n) := Finset.univ.filter
      fun i ↦ pref (indicatorGamble ({a i} : Set Ω)) fk
    have hk_in : k ∈ I_hi := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hWO.2.refl hfk_mem⟩
    have hb_sub : Finset.univ.filter (fun i ↦ b i ∈ D) ⊆ I_hi.erase k := fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, D] at hi
      have hai_bi : pref (indicatorGamble ({a i} : Set Ω)) (indicatorGamble ({b i} : Set Ω)) := by
        simpa [ha i, hb i] using hp i
      have hai_fk := hWO.2.trans ⟨a i, rfl⟩ ⟨b i, rfl⟩ hfk_mem hai_bi hi.2
      exact Finset.mem_erase.mpr ⟨fun heq ↦ hnk (by subst heq; simpa [ha i, hb i, fk] using hi.2),
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai_fk⟩⟩
    have hsum_le : ∑ ω ∈ D, (∑ i, c i • indicatorGamble ({a i} : Set Ω)) ω ≤
        ∑ ω ∈ D, (∑ i, c i • indicatorGamble ({b i} : Set Ω)) ω :=
      Finset.sum_le_sum fun ω _ ↦ by rw [← hA_eq, ← hB_eq]; exact hle ω
    rw [hsum_ind a D, hsum_ind b D, show Finset.univ.filter (fun i ↦ a i ∈ D) = I_hi by
      ext i; simp [D, I_hi]] at hsum_le
    have hsub_sum := Finset.sum_le_sum_of_subset_of_nonneg hb_sub fun i _ _ ↦ (hc i).le
    have herase := Finset.sum_erase_add I_hi c hk_in
    linarith [hc k]
  · let C : Finset Ω := insert ω₀ (Finset.univ.image a)
    have hsum_lt : ∑ ω ∈ C, (∑ i, c i • indicatorGamble ({a i} : Set Ω)) ω <
        ∑ ω ∈ C, (∑ i, c i • indicatorGamble ({b i} : Set Ω)) ω :=
      Finset.sum_lt_sum (fun ω _ ↦ by rw [← hA_eq, ← hB_eq]; exact hle_fg ω)
        ⟨ω₀, Finset.mem_insert_self ω₀ _, by rw [← hA_eq, ← hB_eq]; exact hlt⟩
    rw [hsum_ind a C, hsum_ind b C, show Finset.univ.filter (fun i ↦ a i ∈ C) = Finset.univ by
      ext i; simp [C]] at hsum_lt
    have hle_b : ∑ i ∈ Finset.univ.filter (fun i ↦ b i ∈ C), c i ≤ ∑ i : Fin n, c i :=
      Finset.sum_le_univ_sum_of_nonneg fun i ↦ (hc i).le
    linarith

/-- On any nonempty state space $\Omega$, every complete preorder on `elementaryEvents Ω` is
represented by a $>$-increasing $\mathbb{F}$-valued probability function
$p : \mathcal{P}(\Omega) \to \mathbb{F}$. -/
theorem exists_fieldProbability_representing_elementaryEvents {Ω : Type u} [Nonempty Ω]
    {pref : (Ω → ℝ) → (Ω → ℝ) → Prop} (hWO : IsWeakOrderOn (elementaryEvents Ω) pref) :
    ∃ (F : Type u) (_ : Field F) (_ : LinearOrder F) (_ : IsStrictOrderedRing F)
      (_ : Algebra ℝ F) (p : Set Ω → F),
      IsFieldProbability F p ∧
      (∀ E₁ E₂ : Set Ω, gambleWeakGt (indicatorGamble E₂) (indicatorGamble E₁) → p E₁ < p E₂) ∧
      (∀ ω₁ ω₂ : Ω,
        pref (indicatorGamble ({ω₁} : Set Ω)) (indicatorGamble ({ω₂} : Set Ω)) ↔
          p {ω₂} ≤ p {ω₁}) := by
  obtain ⟨pref', hExt, hWO_top, hCoh_top⟩ := exists_complete_isRhoCoherent_extension_gambleWeakGt
    (Set.subset_univ (elementaryEvents Ω)) (isRhoCoherent_elementaryEvents_gambleWeakGt hWO)
  have hWO_top' : IsWeakOrderOn ((⊤ : Submodule ℝ (Ω → ℝ)) : Set (Ω → ℝ)) pref' := by
    simpa [Submodule.top_coe] using hWO_top
  have hCoh_top' : IsRhoCoherent ((⊤ : Submodule ℝ (Ω → ℝ)) : Set (Ω → ℝ))
      pref' gambleWeakGt := by simpa [Submodule.top_coe] using hCoh_top
  have hresp_self : RelRespects Set.univ (gambleWeakGt (Ω := Ω)) gambleWeakGt :=
    RelRespects.of_isStrictPreorderOn isStrictPreorderOn_univ_gambleWeakGt
      isStrictPreorderOn_univ_gambleWeakGt fun _ _ _ _ ↦ id
  have h10 : strictPref pref' (constGamble 1) (constGamble 0) :=
    ((bbEtheorem_cs2_gambleWeakGt hWO_top').mp hCoh_top').2.relExtends.2.1
      _ trivial _ trivial (gambleWeakGt_constGamble_iff.mpr zero_lt_one)
  obtain ⟨F, _, _, _, _, p, hp, hinc, hrep⟩ := exists_fieldProbability_of_isRhoCoherent
    (L := ⊤) (fun _ ↦ trivial) (fun _ ↦ trivial) hWO_top'
    isStrictPreorderedLinearSpaceOn_top_gambleWeakGt hresp_self hCoh_top' h10
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, p, hp,
    fun E₁ E₂ hgt ↦ hinc E₂ E₁ hgt, fun ω₁ ω₂ ↦ ?_⟩
  have hmem₁ : indicatorGamble ({ω₁} : Set Ω) ∈ elementaryEvents Ω := ⟨ω₁, rfl⟩
  have hmem₂ : indicatorGamble ({ω₂} : Set Ω) ∈ elementaryEvents Ω := ⟨ω₂, rfl⟩
  rw [← hrep {ω₁} {ω₂}]
  refine ⟨hExt.2.1 _ hmem₁ _ hmem₂, fun hp' ↦ ?_⟩
  rcases hWO.1 _ hmem₁ _ hmem₂ with h12 | h21
  · exact h12
  · by_contra hn12; exact (hExt.2.2 _ hmem₂ _ hmem₁ ⟨h21, hn12⟩).2 hp'

/-- Whenever $|\mathbb{R}| < |\Omega|$, the well-ordering (`WellOrderingRel`) on $\Omega$ induces a
total order on `elementaryEvents Ω` not representable by any $p : \mathcal{P}(\Omega) \to
\mathbb{R}$. -/
theorem not_exists_realProbability_representing_of_card_lt {Ω : Type u}
    (hcard : Cardinal.lift.{u, 0} (Cardinal.mk ℝ) < Cardinal.mk Ω) :
    ∃ pref : (Ω → ℝ) → (Ω → ℝ) → Prop,
      IsTotalOrderOn (elementaryEvents Ω) pref ∧
      ¬ ∃ p : Set Ω → ℝ, ∀ ω₁ ω₂ : Ω,
        pref (indicatorGamble ({ω₁} : Set Ω)) (indicatorGamble ({ω₂} : Set Ω)) ↔
          p {ω₂} ≤ p {ω₁} := by
  let pref (f g : Ω → ℝ) : Prop :=
    ∃ ω₁ ω₂ : Ω, indicatorGamble ({ω₁} : Set Ω) = f ∧
      indicatorGamble ({ω₂} : Set Ω) = g ∧ (ω₁ = ω₂ ∨ WellOrderingRel ω₂ ω₁)
  have hpref_iff : ∀ ω₁ ω₂ : Ω,
      pref (indicatorGamble ({ω₁} : Set Ω)) (indicatorGamble ({ω₂} : Set Ω)) ↔
        ω₁ = ω₂ ∨ WellOrderingRel ω₂ ω₁ := fun ω₁ ω₂ ↦
    ⟨fun ⟨a, b, ha, hb, h⟩ ↦ by
      rw [indicatorGamble_singleton_injective ha, indicatorGamble_singleton_injective hb] at h
      exact h, fun h ↦ ⟨ω₁, ω₂, rfl, rfl, h⟩⟩
  have hTO : IsTotalOrderOn (elementaryEvents Ω) pref := by
    refine ⟨?_, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · intro f hf g hg; obtain ⟨ω₁, rfl⟩ := hf; obtain ⟨ω₂, rfl⟩ := hg
      rw [hpref_iff, hpref_iff]
      rcases trichotomous_of WellOrderingRel ω₁ ω₂ with hlt | rfl | hgt
      · exact Or.inr (Or.inr hlt)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr hgt)
    · intro f hf; obtain ⟨ω, rfl⟩ := hf; exact (hpref_iff ω ω).mpr (Or.inl rfl)
    · intro f hf g hg h hh hfg hgh
      obtain ⟨ω₁, rfl⟩ := hf; obtain ⟨ω₂, rfl⟩ := hg; obtain ⟨ω₃, rfl⟩ := hh
      rw [hpref_iff] at hfg hgh ⊢
      rcases hfg with rfl | h₂₁
      · exact hgh
      · rcases hgh with rfl | h₃₂
        · exact Or.inr h₂₁
        · exact Or.inr (_root_.trans h₃₂ h₂₁)
    · intro f hf g hg hfg hgf; obtain ⟨ω₁, rfl⟩ := hf; obtain ⟨ω₂, rfl⟩ := hg
      rw [hpref_iff] at hfg hgf
      rcases hfg with rfl | h₂₁
      · rfl
      · rcases hgf with rfl | h₁₂
        · rfl
        · exact False.elim (asymm h₂₁ h₁₂)
  refine ⟨pref, hTO, ?_⟩
  rintro ⟨p, hp⟩
  have hinj : Function.Injective (fun ω : Ω ↦ ULift.up.{u} (p {ω})) := fun ω₁ ω₂ heq ↦ by
    have hp_eq : p {ω₁} = p {ω₂} := ULift.up.inj heq
    exact indicatorGamble_singleton_injective
      (hTO.2.antisymm ⟨ω₁, rfl⟩ ⟨ω₂, rfl⟩ ((hp ω₁ ω₂).mpr hp_eq.symm.le) ((hp ω₂ ω₁).mpr hp_eq.le))
  exact not_le_of_gt hcard (by simpa [Cardinal.mk_uLift] using Cardinal.mk_le_of_injective hinj)

/-- The concrete state space `Set ℝ` has cardinality $2^{2^{\aleph_0}}$. -/
theorem card_set_real_eq :
    Cardinal.mk (Set ℝ) = (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ Cardinal.aleph0) := by
  rw [Cardinal.mk_set, Cardinal.mk_real, Cardinal.continuum]

/-- On $\Omega = \mathcal{P}(\mathbb{R})$ of cardinality $2^{2^{\aleph_0}}$, there is a complete
total order on `elementaryEvents (Set ℝ)` (hence $>$-coherent and representable by an
$\mathbb{F}$-valued probability) that admits no real-valued probability representation. -/
theorem not_exists_realProbability_representing_set_real :
    ∃ pref : (Set ℝ → ℝ) → (Set ℝ → ℝ) → Prop,
      IsTotalOrderOn (elementaryEvents (Set ℝ)) pref ∧
      IsRhoCoherent (elementaryEvents (Set ℝ)) pref gambleWeakGt ∧
      ¬ ∃ p : Set (Set ℝ) → ℝ, ∀ ω₁ ω₂ : Set ℝ,
        pref (indicatorGamble ({ω₁} : Set (Set ℝ)))
          (indicatorGamble ({ω₂} : Set (Set ℝ))) ↔ p {ω₂} ≤ p {ω₁} := by
  have hlt : Cardinal.lift.{0, 0} (Cardinal.mk ℝ) < Cardinal.mk (Set ℝ) := by
    rw [Cardinal.lift_id, Cardinal.mk_set]; exact Cardinal.cantor _
  obtain ⟨pref, hTO, hno⟩ := not_exists_realProbability_representing_of_card_lt hlt
  exact ⟨pref, hTO, isRhoCoherent_elementaryEvents_gambleWeakGt hTO.isWeakOrderOn, hno⟩
end Example4PigeonholeAndElementaryEvents

end Papers.arxiv_2508_00294
