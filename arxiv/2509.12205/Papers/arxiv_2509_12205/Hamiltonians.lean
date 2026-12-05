module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Bouhmady, Mustapha Serhani, Nadia
   Raissi, "Dynamic Decision Modeling for Viable Short and Long Term Production Policies: An HJB
   Approach", arXiv:2509.12205 (2025-09-15), https://arxiv.org/abs/2509.12205. Original paper
   copyright (c) 2025 Achraf Bouhmady, Mustapha Serhani, and Nadia Raissi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarStability
public import Papers.arxiv_2509_12205.Model

/-!
# Short-Term Equilibrium, Stability, Hamiltonians, Tables 1–2, and Statement Discrepancies

Formalizes Lemma 4.2 (short-term equilibrium and planar Routh–Hurwitz stability), closed-form
expressions and spatial/momentum Lipschitz bounds for the short- and long-term Hamiltonians,
Tables 1–2 parameter and constraint instantiations, and compiling counterexample witnesses for the
model and Hamiltonian statement discrepancies.

## Main declarations

* **Equilibrium and stability**: `shortTermEquilibrium`, `shortTermField_equilibrium_eq_zero`,
  `eq_shortTermEquilibrium_of_shortTermField_eq_zero`, `shortTermEquilibrium_iff`,
  `shortTermEquilibrium_mem_domain`, `shortTermJacobian`, `shortTermJacobian_hurwitz_iff`.
* **Hamiltonians**: `shortTermHamiltonian`, `shortTermHamiltonian_eq_max`,
  `shortTermHamiltonian_eq_paper_of_demand_nonneg`, `abs_shortTermHamiltonian_sub_le_left`,
  `abs_shortTermHamiltonian_sub_le_right`, `longTermHamiltonian`, `longTermHamiltonian_eq_max`,
  `abs_longTermHamiltonian_sub_le_left`, `abs_longTermHamiltonian_sub_le_right`.
* **Tables 1–2 and discrepancy witnesses**: `table1Params`, `table1ShortTermConstraints`,
  `table2LongTermConstraints`, and 8 compiling statement-discrepancy counterexample witnesses.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2509.12205`, 2025-09-15):
Lemma 4.1 matrix display (`lines 283–286`), Lemma 4.2 (`lines 293–313`), short-term
Hamiltonian (`lines 518–521`), long-term Hamiltonian (`lines 715–720, 828–831`), and Section 6
Tables 1–2 (`lines 852–905, 1042–1056`).

## Formalization notes

* Lemma 4.1 (`lines 283–286`): swaps `β` and `γ` in row 1 of `A` (`paperLemma41_matrix_typo_ne`).
* Lemma 4.2 (`line 297`): includes extra `α` factor in `I*` (`paperEquilibrium_spurious_alpha_ne`),
  omits strict Hurwitz positivity `0 < γ + θ` and `0 < γ * θ + β`
  (`shortTermJacobian_not_hurwitz_degenerate_cases`), and omits demand nonnegativity for
  `(P*, I*) ∈ ℝ_+^2` (`shortTermEquilibrium_notMem_nonneg_of_neg_demand`).
* Short-term Hamiltonian (`line 519`): omits `p = p̄` branch when `a - b p̄ + c q < 0`
  (`paperShortTermHamiltonian_ne_of_neg_demand`).
* Long-term Hamiltonian (`lines 715–720, 828–831`): swaps `ζ₂` and `ζ₃`
  (`paperLongTermHamiltonian_swapped_zeta_ne`), writes `ζ₃ (√s̄ - δ q)` instead of
  `δ q ζ₂ + max 0 (-ζ₂ √s̄)` (`paperLongTermHamiltonian_qTerm_ne`), and omits `p = p̄` at `q = 25`
  (`paperLongTermHamiltonian_negDemand_pMax_ne`).
* Table 2 (`line 1052`): gives `C' = [1, 2] × [25, 45] × [3, 4]`, differing in upper bounds from
  line 660's `[P', P_max] × [q', q̃] × [I', I_max]`; `LongTermConstraints` supports both forms.
-/

@[expose] public section

open Filter Matrix MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2509_12205

/-! ### 1. Short-Term Equilibrium, Hurwitz Stability, and Hamiltonians -/

section EquilibriumAndHamiltonians

/-- True equilibrium `(P*, I*)` of the short-term ODE `shortTermField P q x ω = 0`. -/
noncomputable def shortTermEquilibrium (P : ProductionParameters) (q : ℝ) (ω : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  let D := linearDemand P.ρ P.a P.b P.c ω.1 ω.2 q
  !₂[(D * (P.β + P.θ * P.α)) / (P.γ * P.θ + P.β),
    ((P.α - P.γ) * D) / (P.γ * P.θ + P.β)]

@[simp]
theorem shortTermEquilibrium_apply_zero (P : ProductionParameters) (q : ℝ) (ω : ℝ × ℝ) :
    shortTermEquilibrium P q ω 0 =
      (linearDemand P.ρ P.a P.b P.c ω.1 ω.2 q * (P.β + P.θ * P.α)) / (P.γ * P.θ + P.β) := rfl

@[simp]
theorem shortTermEquilibrium_apply_one (P : ProductionParameters) (q : ℝ) (ω : ℝ × ℝ) :
    shortTermEquilibrium P q ω 1 =
      ((P.α - P.γ) * linearDemand P.ρ P.a P.b P.c ω.1 ω.2 q) / (P.γ * P.θ + P.β) := rfl

/-- When `P.γ * P.θ + P.β ≠ 0`, `shortTermEquilibrium P q ω` solves `shortTermField = 0`. -/
theorem shortTermField_equilibrium_eq_zero {P : ProductionParameters}
    (hdet : P.γ * P.θ + P.β ≠ 0) (q : ℝ) (ω : ℝ × ℝ) :
    shortTermField P q (shortTermEquilibrium P q ω) ω = 0 := by
  have h0 : shortTermField P q (shortTermEquilibrium P q ω) ω 0 = 0 := by
    rw [← mul_left_inj' hdet, zero_mul, shortTermField_apply_zero,
      shortTermEquilibrium_apply_zero, shortTermEquilibrium_apply_one]
    simp only [sub_mul, mul_assoc, div_mul_cancel₀ _ hdet]
    ring
  have h1 : shortTermField P q (shortTermEquilibrium P q ω) ω 1 = 0 := by
    rw [← mul_left_inj' hdet, zero_mul, shortTermField_apply_one,
      shortTermEquilibrium_apply_zero, shortTermEquilibrium_apply_one]
    simp only [sub_mul, mul_assoc, div_mul_cancel₀ _ hdet]
    ring
  ext i; fin_cases i
  · exact h0
  · exact h1

/-- Uniqueness of the equilibrium when `P.γ * P.θ + P.β ≠ 0`. -/
theorem eq_shortTermEquilibrium_of_shortTermField_eq_zero {P : ProductionParameters}
    (hdet : P.γ * P.θ + P.β ≠ 0) {q : ℝ} {ω : ℝ × ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : shortTermField P q x ω = 0) : x = shortTermEquilibrium P q ω := by
  have hx0 : shortTermField P q x ω 0 = 0 := by rw [hx]; rfl
  have hx1 : shortTermField P q x ω 1 = 0 := by rw [hx]; rfl
  rw [shortTermField_apply_zero] at hx0
  rw [shortTermField_apply_one] at hx1
  have h0 : x 0 = shortTermEquilibrium P q ω 0 := by
    rw [shortTermEquilibrium_apply_zero, eq_div_iff hdet]
    linear_combination P.β * hx1 - P.θ * hx0
  have h1 : x 1 = shortTermEquilibrium P q ω 1 := by
    rw [shortTermEquilibrium_apply_one, eq_div_iff hdet]
    linear_combination -hx0 - P.γ * hx1
  ext i; fin_cases i
  · exact h0
  · exact h1

/-- Full equivalence characterizing `shortTermField P q x ω = 0` when `P.γ * P.θ + P.β ≠ 0`. -/
theorem shortTermEquilibrium_iff {P : ProductionParameters} (hdet : P.γ * P.θ + P.β ≠ 0)
    (q : ℝ) (ω : ℝ × ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    shortTermField P q x ω = 0 ↔ x = shortTermEquilibrium P q ω :=
  ⟨eq_shortTermEquilibrium_of_shortTermField_eq_zero hdet, fun h ↦
    h ▸ shortTermField_equilibrium_eq_zero hdet q ω⟩

/-- Under `P.Nonneg`, `γ ≤ α`, `0 < γ * θ + β`, and `0 ≤ D`, `shortTermEquilibrium ∈ ℝ_+^2`. -/
theorem shortTermEquilibrium_mem_domain {P : ProductionParameters} (hP : P.Nonneg)
    (hγa : P.γ ≤ P.α) (hdet : 0 < P.γ * P.θ + P.β) {q : ℝ} {ω : ℝ × ℝ}
    (hdem : 0 ≤ linearDemand P.ρ P.a P.b P.c ω.1 ω.2 q) :
    shortTermEquilibrium P q ω ∈ shortTermStateDomain := by
  rw [mem_shortTermStateDomain_iff, shortTermEquilibrium_apply_zero, shortTermEquilibrium_apply_one]
  exact ⟨div_nonneg (mul_nonneg hdem (add_nonneg hP.2.2.2.2.2.2.2.1
      (mul_nonneg hP.2.2.2.2.1 hP.2.2.2.2.2.2.1))) hdet.le,
    div_nonneg (mul_nonneg (sub_nonneg.mpr hγa) hdem) hdet.le⟩

/-- Jacobian matrix `𝕁 = [[-γ, -β], [1, -θ]]` of `shortTermField`. -/
abbrev shortTermJacobian (P : ProductionParameters) : Matrix (Fin 2) (Fin 2) ℝ :=
  shortTermStateMatrix P

/-- Planar Routh–Hurwitz criterion for `shortTermJacobian P`. -/
theorem shortTermJacobian_hurwitz_iff (P : ProductionParameters) :
    (∀ μ : ℂ, ((shortTermJacobian P).map Complex.ofReal).charpoly.eval μ = 0 → μ.re < 0) ↔
      0 < P.γ + P.θ ∧ 0 < P.γ * P.θ + P.β := by
  rw [ODE.forall_re_neg_of_charpoly_finTwo_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [shortTermJacobian, shortTermStateMatrix_apply_zero_zero,
    shortTermStateMatrix_apply_zero_one, shortTermStateMatrix_apply_one_zero,
    shortTermStateMatrix_apply_one_one]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma affine_Icc_le_max {c m pMin pMax p : ℝ} (hp : p ∈ Icc pMin pMax) :
    c + m * p ≤ max (c + m * pMin) (c + m * pMax) := by
  rcases le_total 0 m with hm | hm
  · exact (by nlinarith [hp.2] : c + m * p ≤ c + m * pMax).trans (le_max_right _ _)
  · exact (by nlinarith [hp.1] : c + m * p ≤ c + m * pMin).trans (le_max_left _ _)

private lemma demand_coeff_Icc_le_max (η ρ U a b c q pMin pMax p : ℝ) (hp : p ∈ Icc pMin pMax) :
    η * (ρ * U * (a - b * p + c * q)) ≤
      max (η * (ρ * U * (a - b * pMin + c * q))) (η * (ρ * U * (a - b * pMax + c * q))) := by
  have h0 := affine_Icc_le_max (c := η * ρ * U * (a + c * q)) (m := -(η * ρ * U * b)) hp
  have heq : ∀ r, η * (ρ * U * (a - b * r + c * q)) =
      η * ρ * U * (a + c * q) + -(η * ρ * U * b) * r := fun r ↦ by ring
  simpa only [heq] using h0

private lemma sSup_hamiltonian_sub_le_left {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : E → (ℝ × ℝ) → E} {S : Set (ℝ × ℝ)}
    (hS_cpt : IsCompact S) (hS_ne : S.Nonempty) (hF_cont : ∀ x, Continuous (fun ω ↦ F x ω))
    {L : ℝ} (hF_lip : ∀ x y ω, ‖F x ω - F y ω‖ ≤ L * ‖x - y‖) (x y p : E) :
    |sSup ((fun ω ↦ -inner ℝ (F x ω) p) '' S) - sSup ((fun ω ↦ -inner ℝ (F y ω) p) '' S)| ≤
      L * ‖p‖ * ‖x - y‖ := by
  have hBdd : ∀ z, BddAbove ((fun ω ↦ -inner ℝ (F z ω) p) '' S) := fun z ↦
    (hS_cpt.image (((hF_cont z).inner continuous_const).neg)).bddAbove
  have hle : ∀ z₁ z₂,
      sSup ((fun ω ↦ -inner ℝ (F z₁ ω) p) '' S) - sSup ((fun ω ↦ -inner ℝ (F z₂ ω) p) '' S) ≤
        L * ‖p‖ * ‖z₁ - z₂‖ := fun z₁ z₂ ↦ by
    have hsup : sSup ((fun ω ↦ -inner ℝ (F z₁ ω) p) '' S) ≤
        sSup ((fun ω ↦ -inner ℝ (F z₂ ω) p) '' S) + L * ‖p‖ * ‖z₁ - z₂‖ := by
      refine csSup_le (hS_ne.image _) ?_
      rintro _ ⟨ω, hω, rfl⟩
      have hsub : -inner ℝ (F z₁ ω) p - (-inner ℝ (F z₂ ω) p) ≤ L * ‖p‖ * ‖z₁ - z₂‖ := by
        rw [sub_neg_eq_add, neg_add_eq_sub, ← inner_sub_left]
        calc inner ℝ (F z₂ ω - F z₁ ω) p
          _ ≤ ‖F z₂ ω - F z₁ ω‖ * ‖p‖ := real_inner_le_norm _ _
          _ ≤ (L * ‖z₂ - z₁‖) * ‖p‖ := mul_le_mul_of_nonneg_right (hF_lip z₂ z₁ ω) (norm_nonneg _)
          _ = L * ‖p‖ * ‖z₁ - z₂‖ := by rw [norm_sub_rev]; ring
      linarith [le_csSup (hBdd z₂) ⟨ω, hω, rfl⟩]
    linarith
  exact abs_sub_le_iff.mpr ⟨hle x y, by simpa only [norm_sub_rev] using hle y x⟩

private lemma sSup_hamiltonian_sub_le_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : E → (ℝ × ℝ) → E} {S : Set (ℝ × ℝ)}
    (hS_cpt : IsCompact S) (hS_ne : S.Nonempty) (hF_cont : ∀ x, Continuous (fun ω ↦ F x ω))
    (x : E) {M : ℝ} (hF_norm : ∀ ω ∈ S, ‖F x ω‖ ≤ M) (p q : E) :
    |sSup ((fun ω ↦ -inner ℝ (F x ω) p) '' S) - sSup ((fun ω ↦ -inner ℝ (F x ω) q) '' S)| ≤
      M * ‖p - q‖ := by
  have hBdd : ∀ ζ, BddAbove ((fun ω ↦ -inner ℝ (F x ω) ζ) '' S) := fun ζ ↦
    (hS_cpt.image (((hF_cont x).inner continuous_const).neg)).bddAbove
  have hle : ∀ ζ₁ ζ₂,
      sSup ((fun ω ↦ -inner ℝ (F x ω) ζ₁) '' S) - sSup ((fun ω ↦ -inner ℝ (F x ω) ζ₂) '' S) ≤
        M * ‖ζ₁ - ζ₂‖ := fun ζ₁ ζ₂ ↦ by
    have hsup : sSup ((fun ω ↦ -inner ℝ (F x ω) ζ₁) '' S) ≤
        sSup ((fun ω ↦ -inner ℝ (F x ω) ζ₂) '' S) + M * ‖ζ₁ - ζ₂‖ := by
      refine csSup_le (hS_ne.image _) ?_
      rintro _ ⟨ω, hω, rfl⟩
      have hsub : -inner ℝ (F x ω) ζ₁ - (-inner ℝ (F x ω) ζ₂) ≤ M * ‖ζ₁ - ζ₂‖ := by
        rw [sub_neg_eq_add, neg_add_eq_sub, ← inner_sub_right]
        calc inner ℝ (F x ω) (ζ₂ - ζ₁)
          _ ≤ ‖F x ω‖ * ‖ζ₂ - ζ₁‖ := real_inner_le_norm _ _
          _ ≤ M * ‖ζ₂ - ζ₁‖ := mul_le_mul_of_nonneg_right (hF_norm ω hω) (norm_nonneg _)
          _ = M * ‖ζ₁ - ζ₂‖ := by rw [norm_sub_rev]
      linarith [le_csSup (hBdd ζ₂) ⟨ω, hω, rfl⟩]
    linarith
  exact abs_sub_le_iff.mpr ⟨hle p q, by simpa only [norm_sub_rev] using hle q p⟩

/-- Short-term HJB Hamiltonian `H(X, ζ) = sup_{ω ∈ 𝕌} -⟪f(X, ω), ζ⟫_ℝ`. -/
noncomputable def shortTermHamiltonian (P : ProductionParameters) (q : ℝ)
    (x ζ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sSup ((fun ω ↦ -inner ℝ (shortTermField P q x ω) ζ) '' shortTermControlBox P)

/-- Definitional unfolding of `shortTermHamiltonian`. -/
theorem shortTermHamiltonian_def (P : ProductionParameters) (q : ℝ)
    (x ζ : EuclideanSpace ℝ (Fin 2)) :
    shortTermHamiltonian P q x ζ =
      sSup ((fun ω ↦ -inner ℝ (shortTermField P q x ω) ζ) '' shortTermControlBox P) := rfl

private lemma inner_shortTermField_eq (P : ProductionParameters) (q : ℝ)
    (x ζ : EuclideanSpace ℝ (Fin 2)) (ω : ℝ × ℝ) :
    -inner ℝ (shortTermField P q x ω) ζ =
      (P.θ * x 1 - x 0) * ζ 1 + (P.β * x 1 + P.γ * x 0) * ζ 0 +
        ω.2 * ((ζ 1 - P.α * ζ 0) * P.ρ * (P.a - P.b * ω.1 + P.c * q)) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, shortTermField_apply_zero,
    shortTermField_apply_one, linearDemand_def]
  ring

/-- Unconditional closed form of `shortTermHamiltonian` when `P.Nonneg` and `P.pMin ≤ P.pMax`. -/
theorem shortTermHamiltonian_eq_max {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) (q : ℝ) (x ζ : EuclideanSpace ℝ (Fin 2)) :
    shortTermHamiltonian P q x ζ =
      (P.θ * x 1 - x 0) * ζ 1 + (P.β * x 1 + P.γ * x 0) * ζ 0 +
        max 0 (max ((ζ 1 - P.α * ζ 0) * (P.ρ * P.uMax * (P.a - P.b * P.pMin + P.c * q)))
          ((ζ 1 - P.α * ζ 0) * (P.ρ * P.uMax * (P.a - P.b * P.pMax + P.c * q)))) := by
  let K := (P.θ * x 1 - x 0) * ζ 1 + (P.β * x 1 + P.γ * x 0) * ζ 0
  let A := (ζ 1 - P.α * ζ 0) * (P.ρ * P.uMax * (P.a - P.b * P.pMin + P.c * q))
  let B := (ζ 1 - P.α * ζ 0) * (P.ρ * P.uMax * (P.a - P.b * P.pMax + P.c * q))
  have hu : 0 ≤ P.uMax := hP.2.2.2.2.2.2.2.2.2.2
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
      ((nonempty_shortTermControlBox hp hu).image _) ?_ ?_
  · rintro _ ⟨ω, hω, rfl⟩
    dsimp only; rw [inner_shortTermField_eq]
    have haff : (ζ 1 - P.α * ζ 0) * (P.ρ * P.uMax * (P.a - P.b * ω.1 + P.c * q)) ≤ max A B :=
      demand_coeff_Icc_le_max (ζ 1 - P.α * ζ 0) P.ρ P.uMax P.a P.b P.c q P.pMin P.pMax ω.1 hω.1
    let cω := (ζ 1 - P.α * ζ 0) * P.ρ * (P.a - P.b * ω.1 + P.c * q)
    have hctrl : ω.2 * cω ≤ max 0 (max A B) := by
      rcases le_total 0 cω with hc | hc
      · calc ω.2 * cω ≤ P.uMax * cω := mul_le_mul_of_nonneg_right hω.2.2 hc
          _ = (ζ 1 - P.α * ζ 0) * (P.ρ * P.uMax * (P.a - P.b * ω.1 + P.c * q)) := by
              dsimp [cω]; ring
          _ ≤ max 0 (max A B) := haff.trans (le_max_right _ _)
      · exact (mul_nonpos_of_nonneg_of_nonpos hω.2.1 hc).trans (le_max_left _ _)
    dsimp [K, A, B] at hctrl ⊢; nlinarith
  · intro w hw
    rcases le_total 0 (max A B) with h0 | h0
    · rcases le_total A B with hAB | hAB
      · refine ⟨K + B, ⟨(P.pMax, P.uMax), ⟨⟨hp, le_rfl⟩, hu, le_rfl⟩, ?_⟩, ?_⟩
        · dsimp only; rw [inner_shortTermField_eq]; dsimp [K, B]; ring
        · rw [max_eq_right h0, max_eq_right hAB] at hw; exact hw
      · refine ⟨K + A, ⟨(P.pMin, P.uMax), ⟨⟨le_rfl, hp⟩, hu, le_rfl⟩, ?_⟩, ?_⟩
        · dsimp only; rw [inner_shortTermField_eq]; dsimp [K, A]; ring
        · rw [max_eq_right h0, max_eq_left hAB] at hw; exact hw
    · refine ⟨K, ⟨(P.pMin, 0), ⟨⟨le_rfl, hp⟩, le_rfl, hu⟩, ?_⟩, ?_⟩
      · dsimp only; rw [inner_shortTermField_eq]; simp [K]
      · rw [max_eq_left h0, add_zero] at hw; exact hw

/-- When `0 ≤ a - b * p̄ + c * q`, `shortTermHamiltonian` reduces to the single-branch form. -/
theorem shortTermHamiltonian_eq_paper_of_demand_nonneg {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {q : ℝ} (hq : 0 ≤ P.a - P.b * P.pMax + P.c * q)
    (x ζ : EuclideanSpace ℝ (Fin 2)) :
    shortTermHamiltonian P q x ζ =
      (P.θ * x 1 - x 0) * ζ 1 + (P.β * x 1 + P.γ * x 0) * ζ 0 +
        max ((ζ 1 - P.α * ζ 0) * (P.ρ * P.uMax * (P.a - P.b * P.pMin + P.c * q))) 0 := by
  rw [shortTermHamiltonian_eq_max hP hp]
  congr 1
  have hru : 0 ≤ P.ρ * P.uMax := mul_nonneg hP.1 hP.2.2.2.2.2.2.2.2.2.2
  have hdMin_nn : 0 ≤ P.ρ * P.uMax * (P.a - P.b * P.pMax + P.c * q) := mul_nonneg hru hq
  have hd_le : P.ρ * P.uMax * (P.a - P.b * P.pMax + P.c * q) ≤
      P.ρ * P.uMax * (P.a - P.b * P.pMin + P.c * q) :=
    mul_le_mul_of_nonneg_left (by nlinarith [hP.2.2.1]) hru
  rcases le_total 0 (ζ 1 - P.α * ζ 0) with hη | hη
  · rw [max_eq_left (mul_le_mul_of_nonneg_left hd_le hη), max_comm]
  · have h1 := mul_le_mul_of_nonpos_left hd_le hη
    have h2 := mul_nonpos_of_nonpos_of_nonneg hη hdMin_nn
    rw [max_eq_right h1, max_eq_left h2, max_eq_right (h1.trans h2)]

/-- Spatial Lipschitz bound `|H x p - H y p| ≤ L ‖p‖ ‖x - y‖` for `shortTermHamiltonian`. -/
theorem abs_shortTermHamiltonian_sub_le_left {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) (q : ℝ) (x y ζ : EuclideanSpace ℝ (Fin 2)) :
    |shortTermHamiltonian P q x ζ - shortTermHamiltonian P q y ζ| ≤
      shortTermFieldLip P * ‖ζ‖ * ‖x - y‖ :=
  sSup_hamiltonian_sub_le_left (isCompact_shortTermControlBox P)
    (nonempty_shortTermControlBox hp hP.2.2.2.2.2.2.2.2.2.2)
    (fun z ↦ (continuous_shortTermField P q).comp
      ((continuous_const : Continuous fun _ : ℝ × ℝ ↦ z).prodMk continuous_id))
    (norm_shortTermField_sub_le P q) x y ζ

/-- Momentum Lipschitz bound `|H x p - H x q| ≤ (C_f + L ‖x‖) ‖p - q‖` for
`shortTermHamiltonian`. -/
theorem abs_shortTermHamiltonian_sub_le_right {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) (q : ℝ) (x ζ₁ ζ₂ : EuclideanSpace ℝ (Fin 2)) :
    |shortTermHamiltonian P q x ζ₁ - shortTermHamiltonian P q x ζ₂| ≤
      (shortTermFieldBound P q + shortTermFieldLip P * ‖x‖) * ‖ζ₁ - ζ₂‖ :=
  sSup_hamiltonian_sub_le_right (isCompact_shortTermControlBox P)
    (nonempty_shortTermControlBox hp hP.2.2.2.2.2.2.2.2.2.2)
    (fun z ↦ (continuous_shortTermField P q).comp
      ((continuous_const : Continuous fun _ : ℝ × ℝ ↦ z).prodMk continuous_id))
    x (fun _ hω ↦ norm_shortTermField_le hP q x hω) ζ₁ ζ₂

/-- Long-term HJB Hamiltonian `H(X, ζ) = sup_{ω ∈ 𝕍} -⟪f(X, ω), ζ⟫_ℝ`. -/
noncomputable def longTermHamiltonian (P : ProductionParameters) (U sbar : ℝ)
    (x ζ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  sSup ((fun ω ↦ -inner ℝ (longTermField P U x ω) ζ) '' longTermControlBox P sbar)

/-- Definitional unfolding of `longTermHamiltonian`. -/
theorem longTermHamiltonian_def (P : ProductionParameters) (U sbar : ℝ)
    (x ζ : EuclideanSpace ℝ (Fin 3)) :
    longTermHamiltonian P U sbar x ζ =
      sSup ((fun ω ↦ -inner ℝ (longTermField P U x ω) ζ) '' longTermControlBox P sbar) := rfl

private lemma inner_longTermField_eq (P : ProductionParameters) (U : ℝ)
    (x ζ : EuclideanSpace ℝ (Fin 3)) (ω : ℝ × ℝ) :
    -inner ℝ (longTermField P U x ω) ζ =
      (P.θ * x 2 - x 0) * ζ 2 + (P.β * x 2 + P.γ * x 0) * ζ 0 + P.δ * x 1 * ζ 1 +
        (-ζ 1 * Real.sqrt ω.2) +
        (ζ 2 - P.α * ζ 0) * (P.ρ * U * (P.a - P.b * ω.1 + P.c * x 1)) := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, longTermField_apply_zero,
    longTermField_apply_one, longTermField_apply_two, linearDemand_def]
  ring

/-- Exact closed form of `longTermHamiltonian` when `P.pMin ≤ P.pMax` and `0 ≤ sbar`. -/
theorem longTermHamiltonian_eq_max {P : ProductionParameters} (hp : P.pMin ≤ P.pMax)
    {sbar : ℝ} (hs : 0 ≤ sbar) (U : ℝ) (x ζ : EuclideanSpace ℝ (Fin 3)) :
    longTermHamiltonian P U sbar x ζ =
      (P.θ * x 2 - x 0) * ζ 2 + (P.β * x 2 + P.γ * x 0) * ζ 0 + P.δ * x 1 * ζ 1 +
        max 0 (-ζ 1 * Real.sqrt sbar) +
        max ((ζ 2 - P.α * ζ 0) * (P.ρ * U * (P.a - P.b * P.pMin + P.c * x 1)))
          ((ζ 2 - P.α * ζ 0) * (P.ρ * U * (P.a - P.b * P.pMax + P.c * x 1))) := by
  let K := (P.θ * x 2 - x 0) * ζ 2 + (P.β * x 2 + P.γ * x 0) * ζ 0 + P.δ * x 1 * ζ 1
  let Q := -ζ 1 * Real.sqrt sbar
  let A := (ζ 2 - P.α * ζ 0) * (P.ρ * U * (P.a - P.b * P.pMin + P.c * x 1))
  let B := (ζ 2 - P.α * ζ 0) * (P.ρ * U * (P.a - P.b * P.pMax + P.c * x 1))
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
      ((nonempty_longTermControlBox hp hs).image _) ?_ ?_
  · rintro _ ⟨ω, hω, rfl⟩
    dsimp only; rw [inner_longTermField_eq]
    have hq_le : -ζ 1 * Real.sqrt ω.2 ≤ max 0 Q := by
      rcases le_total 0 (-ζ 1) with hζ | hζ
      · exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hω.2.2) hζ).trans (le_max_right _ _)
      · exact (mul_nonpos_of_nonpos_of_nonneg hζ (Real.sqrt_nonneg _)).trans (le_max_left _ _)
    have hp_le : (ζ 2 - P.α * ζ 0) * (P.ρ * U * (P.a - P.b * ω.1 + P.c * x 1)) ≤ max A B :=
      demand_coeff_Icc_le_max (ζ 2 - P.α * ζ 0) P.ρ U P.a P.b P.c (x 1) P.pMin P.pMax ω.1 hω.1
    dsimp [K, Q, A, B] at hq_le hp_le ⊢; linarith
  · intro w hw
    let sOpt := if 0 ≤ -ζ 1 then sbar else (0 : ℝ)
    let pOpt := if A ≤ B then P.pMax else P.pMin
    have hsOpt : sOpt ∈ Icc 0 sbar := by by_cases hζ : 0 ≤ -ζ 1 <;> simp [sOpt, hζ, hs]
    have hpOpt : pOpt ∈ Icc P.pMin P.pMax := by by_cases hAB : A ≤ B <;> simp [pOpt, hAB, hp]
    refine ⟨K + max 0 Q + max A B, ⟨(pOpt, sOpt), ⟨hpOpt, hsOpt⟩, ?_⟩, hw⟩
    dsimp only; rw [inner_longTermField_eq]
    have hq_eq : -ζ 1 * Real.sqrt sOpt = max 0 Q := by
      by_cases hζ : 0 ≤ -ζ 1
      · simp only [sOpt, hζ, ↓reduceIte]
        exact (max_eq_right (mul_nonneg hζ (Real.sqrt_nonneg _))).symm
      · simp only [sOpt, hζ, ↓reduceIte, Real.sqrt_zero, mul_zero]
        exact (max_eq_left (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hζ)
          (Real.sqrt_nonneg _))).symm
    have hp_eq : (ζ 2 - P.α * ζ 0) * (P.ρ * U * (P.a - P.b * pOpt + P.c * x 1)) = max A B := by
      by_cases hAB : A ≤ B
      · simp only [pOpt, hAB, ↓reduceIte]; exact (max_eq_right hAB).symm
      · simp only [pOpt, hAB, ↓reduceIte]; exact (max_eq_left (le_of_not_ge hAB)).symm
    rw [hq_eq, hp_eq]

/-- Spatial Lipschitz bound `|H x p - H y p| ≤ L ‖p‖ ‖x - y‖` for `longTermHamiltonian`. -/
theorem abs_longTermHamiltonian_sub_le_left {P : ProductionParameters}
    (hp : P.pMin ≤ P.pMax) {sbar : ℝ} (hs : 0 ≤ sbar) (U : ℝ)
    (x y ζ : EuclideanSpace ℝ (Fin 3)) :
    |longTermHamiltonian P U sbar x ζ - longTermHamiltonian P U sbar y ζ| ≤
      longTermFieldLip P U * ‖ζ‖ * ‖x - y‖ :=
  sSup_hamiltonian_sub_le_left (isCompact_longTermControlBox P sbar)
    (nonempty_longTermControlBox hp hs)
    (fun z ↦ (continuous_longTermField P U).comp
      ((continuous_const : Continuous fun _ : ℝ × ℝ ↦ z).prodMk continuous_id))
    (norm_longTermField_sub_le P U) x y ζ

/-- Momentum Lipschitz bound `|H x p - H x q| ≤ (C_f + L ‖x‖) ‖p - q‖` for
`longTermHamiltonian`. -/
theorem abs_longTermHamiltonian_sub_le_right {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {sbar : ℝ} (hs : 0 ≤ sbar) (U : ℝ)
    (x ζ₁ ζ₂ : EuclideanSpace ℝ (Fin 3)) :
    |longTermHamiltonian P U sbar x ζ₁ - longTermHamiltonian P U sbar x ζ₂| ≤
      (longTermFieldBound P U sbar + longTermFieldLip P U * ‖x‖) * ‖ζ₁ - ζ₂‖ :=
  sSup_hamiltonian_sub_le_right (isCompact_longTermControlBox P sbar)
    (nonempty_longTermControlBox hp hs)
    (fun z ↦ (continuous_longTermField P U).comp
      ((continuous_const : Continuous fun _ : ℝ × ℝ ↦ z).prodMk continuous_id))
    x (fun _ hω ↦ norm_longTermField_le hP U sbar x hω) ζ₁ ζ₂

end EquilibriumAndHamiltonians

/-! ### 2. Tables 1–2 Instantiations and Statement-Discrepancy Witnesses -/

section TablesAndDiscrepancies

/-- Baseline production model parameters from Table 1 (`parameters1`). -/
def table1Params : ProductionParameters :=
  { ρ := 0.2, a := 20, b := 0.2, c := 0.3, θ := 0.1, δ := 0.2,
    α := 0.8, β := 0.1, γ := 0.1, pMin := 75, pMax := 150, uMax := 1 }

/-- Definitional unfolding of `table1Params`. -/
theorem table1Params_def :
    table1Params =
      { ρ := 0.2, a := 20, b := 0.2, c := 0.3, θ := 0.1, δ := 0.2,
        α := 0.8, β := 0.1, γ := 0.1, pMin := 75, pMax := 150, uMax := 1 } := rfl

/-- `table1Params` satisfies `ProductionParameters.Nonneg`. -/
theorem table1Params_nonneg : table1Params.Nonneg := by simp [table1Params]; norm_num

/-- `table1Params` satisfies `H₁` (`γ < α`). -/
theorem table1Params_hasH1 : table1Params.HasH1 := by simp [table1Params]; norm_num

/-- `table1Params` satisfies `pMin ≤ pMax`. -/
theorem table1Params_pMin_le_pMax : table1Params.pMin ≤ table1Params.pMax := by
  simp [table1Params]; norm_num

/-- `table1Params` satisfies the planar Routh–Hurwitz stability conditions `0 < γ + θ` and
`0 < γ * θ + β`. -/
theorem table1Params_hurwitz :
    0 < table1Params.γ + table1Params.θ ∧ 0 < table1Params.γ * table1Params.θ + table1Params.β := by
  simp [table1Params]; norm_num

/-- At short-term quality `q = 40`, `table1Params` yields nonnegative demand on `[75, 150]`. -/
theorem table1Params_q40_demand_nonneg :
    0 ≤ table1Params.a - table1Params.b * table1Params.pMax + table1Params.c * 40 ∧
      ∀ p ∈ Icc table1Params.pMin table1Params.pMax, ∀ U ∈ Icc 0 table1Params.uMax,
        0 ≤ linearDemand table1Params.ρ table1Params.a table1Params.b table1Params.c p U 40 := by
  refine ⟨by simp [table1Params]; norm_num, fun p hp U hU ↦ ?_⟩
  simp only [table1Params, mem_Icc, linearDemand_def] at hp hU ⊢
  nlinarith [hp.1, hp.2, hU.1, hU.2]

/-- At `q = 40`, `shortTermHamiltonian table1Params 40` matches the single-branch formula. -/
theorem table1Params_shortTermHamiltonian_q40_eq_paper (x ζ : EuclideanSpace ℝ (Fin 2)) :
    shortTermHamiltonian table1Params 40 x ζ =
      (table1Params.θ * x 1 - x 0) * ζ 1 + (table1Params.β * x 1 + table1Params.γ * x 0) * ζ 0 +
        max ((ζ 1 - table1Params.α * ζ 0) * (table1Params.ρ * table1Params.uMax *
          (table1Params.a - table1Params.b * table1Params.pMin + table1Params.c * 40))) 0 :=
  shortTermHamiltonian_eq_paper_of_demand_nonneg table1Params_nonneg table1Params_pMin_le_pMax
    table1Params_q40_demand_nonneg.1 x ζ

/-- At `q = 40` and `(p, U) = (75, 1)`, `shortTermEquilibrium` lies in `interior ℝ_+^2`. -/
theorem table1Params_q40_equilibrium_mem_interior :
    shortTermEquilibrium table1Params 40 (75, 1) ∈ interior shortTermStateDomain := by
  rw [interior_shortTermStateDomain_eq]
  simp only [mem_ofPred_eq, shortTermEquilibrium_apply_zero, shortTermEquilibrium_apply_one,
    linearDemand_def, table1Params]
  norm_num

/-- Short-term constraint `K̂ = [1, 4] × [1, 4]` and target `C = [3, 4] × [3, 4]` (Table 1). -/
def table1ShortTermConstraints : ShortTermConstraints :=
  { prodMin := 1, prodMax := 4, invMin := 1, invMax := 4, prodTarget := 3, invTarget := 3 }

/-- Definitional unfolding of `table1ShortTermConstraints`. -/
theorem table1ShortTermConstraints_def :
    table1ShortTermConstraints =
      { prodMin := 1, prodMax := 4, invMin := 1, invMax := 4, prodTarget := 3, invTarget := 3 } :=
  rfl

/-- `table1ShortTermConstraints` satisfies `ShortTermConstraints.Valid`. -/
theorem table1ShortTermConstraints_valid : table1ShortTermConstraints.Valid := by
  simp [table1ShortTermConstraints]; norm_num

/-- `shortTermConstraintSet table1ShortTermConstraints` lies in `interior shortTermStateDomain`. -/
theorem table1ShortTermConstraints_subset_interior :
    shortTermConstraintSet table1ShortTermConstraints ⊆ interior shortTermStateDomain :=
  shortTermConstraintSet_subset_interior_domain
    (by simp [table1ShortTermConstraints]) (by simp [table1ShortTermConstraints])

/-- Long-term constraint `K = [1, 4] × [20, 50] × [1, 4]` and target
`C' = [1, 2] × [25, 45] × [3, 4]` (Table 2). -/
def table2LongTermConstraints : LongTermConstraints :=
  { prodMin := 1, prodMax := 4, qualMin := 20, qualMax := 50, invMin := 1, invMax := 4,
    prodTargetMin := 1, prodTargetMax := 2, qualTargetMin := 25, qualTargetMax := 45,
    invTargetMin := 3, invTargetMax := 4 }

/-- Definitional unfolding of `table2LongTermConstraints`. -/
theorem table2LongTermConstraints_def :
    table2LongTermConstraints =
      { prodMin := 1, prodMax := 4, qualMin := 20, qualMax := 50, invMin := 1, invMax := 4,
        prodTargetMin := 1, prodTargetMax := 2, qualTargetMin := 25, qualTargetMax := 45,
        invTargetMin := 3, invTargetMax := 4 } := rfl

/-- `table2LongTermConstraints` satisfies `LongTermConstraints.Valid`. -/
theorem table2LongTermConstraints_valid : table2LongTermConstraints.Valid := by
  simp [table2LongTermConstraints]; norm_num

/-- `longTermConstraintSet table2LongTermConstraints` lies in `interior longTermStateDomain`. -/
theorem table2LongTermConstraints_subset_interior :
    longTermConstraintSet table2LongTermConstraints ⊆ interior longTermStateDomain :=
  longTermConstraintSet_subset_interior_domain
    (by simp [table2LongTermConstraints])
    (by simp [table2LongTermConstraints])
    (by simp [table2LongTermConstraints])

/-- Statement-discrepancy witness (row-swap in the state matrix of the short-term Lipschitz
proof). -/
theorem paperLemma41_matrix_typo_ne :
    ∃ (P : ProductionParameters) (q : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ω : ℝ × ℝ),
      P.Nonneg ∧ P.HasH1 ∧ x ∈ shortTermStateDomain ∧
        WithLp.toLp 2 (Matrix.of ![![-P.β, -P.γ], ![1, -P.θ]] *ᵥ x.ofLp) +
          shortTermOffset P q ω ≠ shortTermField P q x ω := by
  refine ⟨{ table1Params with β := 1, γ := 2, α := 3 }, 40, !₂[1, 0], (75, 1),
    by simp [table1Params]; norm_num, by simp [table1Params]; norm_num, by simp, fun heq ↦ ?_⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  simp [table1Params, linearDemand_def] at h0; norm_num at h0

/-- Statement-discrepancy witness (spurious `α` factor in `I*`). -/
theorem paperEquilibrium_spurious_alpha_ne :
    let P := table1Params
    let ω : ℝ × ℝ := (75, 1)
    let D := linearDemand P.ρ P.a P.b P.c ω.1 ω.2 40
    let xPaper : EuclideanSpace ℝ (Fin 2) :=
      !₂[(D * (P.β + P.θ * P.α)) / (P.β + P.γ * P.θ),
        ((P.α - P.γ) * (P.α * D)) / (P.γ * P.θ + P.β)]
    ω ∈ shortTermControlBox P ∧ shortTermField P 40 xPaper ω ≠ 0 := by
  refine ⟨by simp [table1Params]; norm_num, fun heq ↦ ?_⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  simp [table1Params, linearDemand_def] at h0; norm_num at h0

/-- Statement-discrepancy witness (missing strict Hurwitz positivity `0 < γ + θ` and
`0 < γ * θ + β`). -/
theorem shortTermJacobian_not_hurwitz_degenerate_cases :
    (∃ P₁ : ProductionParameters, P₁.Nonneg ∧ P₁.HasH1 ∧
      (shortTermJacobian P₁).det = 0 ∧
      ((shortTermJacobian P₁).map Complex.ofReal).charpoly.eval 0 = 0 ∧
      ¬ (∀ μ : ℂ, ((shortTermJacobian P₁).map Complex.ofReal).charpoly.eval μ = 0 → μ.re < 0)) ∧
    (∃ P₂ : ProductionParameters, P₂.Nonneg ∧ P₂.HasH1 ∧
      (shortTermJacobian P₂).trace = 0 ∧ 0 < (shortTermJacobian P₂).det ∧
      ((shortTermJacobian P₂).map Complex.ofReal).charpoly.eval Complex.I = 0 ∧
      ¬ (∀ μ : ℂ, ((shortTermJacobian P₂).map Complex.ofReal).charpoly.eval μ = 0 → μ.re < 0)) := by
  let P₁ : ProductionParameters := { table1Params with β := 0, θ := 0, γ := 1, α := 2 }
  let P₂ : ProductionParameters := { table1Params with γ := 0, θ := 0, β := 1, α := 1 }
  refine ⟨⟨P₁, by simp [P₁, table1Params]; norm_num, by simp [P₁],
      by simp [P₁, shortTermJacobian, Matrix.det_fin_two], ?_,
      by rw [shortTermJacobian_hurwitz_iff]; simp [P₁]⟩,
    ⟨P₂, by simp [P₂, table1Params]; norm_num, by simp [P₂],
      by simp [P₂, shortTermJacobian, Matrix.trace_fin_two],
      by simp [P₂, shortTermJacobian, Matrix.det_fin_two], ?_,
      by rw [shortTermJacobian_hurwitz_iff]; simp [P₂]⟩⟩
  · rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff]
    simp [P₁, shortTermJacobian]
  · rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff]
    simp [P₂, shortTermJacobian, Complex.I_sq]

/-- Statement-discrepancy witness (negative-demand equilibrium outside `ℝ_+^2`). -/
theorem shortTermEquilibrium_notMem_nonneg_of_neg_demand :
    (150, 1) ∈ shortTermControlBox table1Params ∧
      shortTermEquilibrium table1Params 30 (150, 1) 1 < 0 ∧
      shortTermEquilibrium table1Params 30 (150, 1) ∉ shortTermStateDomain := by
  refine ⟨by simp [table1Params]; norm_num, by simp [table1Params, linearDemand_def]; norm_num,
    fun hmem ↦ ?_⟩
  have h1 := (mem_shortTermStateDomain_iff.mp hmem).2
  simp [table1Params, linearDemand_def] at h1; norm_num at h1

/-- Statement-discrepancy witness (short-term Hamiltonian omits `p = p̄` branch when
`a - b p̄ + c q < 0`). -/
theorem paperShortTermHamiltonian_ne_of_neg_demand :
    let P := table1Params
    let x : EuclideanSpace ℝ (Fin 2) := !₂[2, 2]
    let ζ : EuclideanSpace ℝ (Fin 2) := !₂[0, -1]
    x ∈ shortTermConstraintSet table1ShortTermConstraints ∧
      (P.θ * x 1 - x 0) * ζ 1 + (P.β * x 1 + P.γ * x 0) * ζ 0 +
        max ((ζ 1 - P.α * ζ 0) * (P.ρ * P.uMax * (P.a - P.b * P.pMin + P.c * 30))) 0 ≠
        shortTermHamiltonian P 30 x ζ := by
  refine ⟨by simp [table1ShortTermConstraints]; norm_num, ?_⟩
  rw [shortTermHamiltonian_eq_max table1Params_nonneg table1Params_pMin_le_pMax]
  simp [table1Params]; norm_num

/-- Statement-discrepancy witness 1 for the long-term Hamiltonian: swapped `ζ₂` and `ζ₃`. -/
theorem paperLongTermHamiltonian_swapped_zeta_ne :
    let P := table1Params
    let x : EuclideanSpace ℝ (Fin 3) := !₂[2, 30, 2]
    let ζ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
    x ∈ longTermConstraintSet table2LongTermConstraints ∧
      (P.θ * x 2 - x 0) * ζ 1 + (P.β * x 2 + P.γ * x 0) * ζ 0 +
        max ((ζ 1 - P.α * ζ 0) * (P.ρ * P.uMax * (P.a - P.b * P.pMin + P.c * x 1))) 0 +
        ζ 2 * (Real.sqrt 1 - P.δ * x 1) ≠
        longTermHamiltonian P P.uMax 1 x ζ := by
  refine ⟨by simp [table2LongTermConstraints]; norm_num, ?_⟩
  rw [longTermHamiltonian_eq_max table1Params_pMin_le_pMax zero_le_one]
  simp [table1Params]; norm_num

/-- Statement-discrepancy witness 2 for the long-term Hamiltonian: wrong `q`-control term. -/
theorem paperLongTermHamiltonian_qTerm_ne :
    let P := table1Params
    let x : EuclideanSpace ℝ (Fin 3) := !₂[2, 30, 2]
    let ζ : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 0]
    x ∈ longTermConstraintSet table2LongTermConstraints ∧
      (P.θ * x 2 - x 0) * ζ 2 + (P.β * x 2 + P.γ * x 0) * ζ 0 +
        max ((ζ 2 - P.α * ζ 0) * (P.ρ * P.uMax * (P.a - P.b * P.pMin + P.c * x 1))) 0 +
        ζ 1 * (Real.sqrt 1 - P.δ * x 1) ≠
        longTermHamiltonian P P.uMax 1 x ζ := by
  refine ⟨by simp [table2LongTermConstraints]; norm_num, ?_⟩
  rw [longTermHamiltonian_eq_max table1Params_pMin_le_pMax zero_le_one]
  simp [table1Params]; norm_num

/-- Statement-discrepancy witness 3 for the long-term Hamiltonian: omitting `p = p̄` branch at
`q = 25`. -/
theorem paperLongTermHamiltonian_negDemand_pMax_ne :
    let P := table1Params
    let x : EuclideanSpace ℝ (Fin 3) := !₂[2, 25, 2]
    let ζ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, -1]
    x ∈ longTermConstraintSet table2LongTermConstraints ∧
      P.a - P.b * P.pMax + P.c * x 1 < 0 ∧
      (P.θ * x 2 - x 0) * ζ 2 + (P.β * x 2 + P.γ * x 0) * ζ 0 +
        P.δ * x 1 * ζ 1 + max 0 (-ζ 1 * Real.sqrt 1) +
        max ((ζ 2 - P.α * ζ 0) * (P.ρ * P.uMax * (P.a - P.b * P.pMin + P.c * x 1))) 0 ≠
        longTermHamiltonian P P.uMax 1 x ζ := by
  refine ⟨by simp [table2LongTermConstraints]; norm_num, by simp [table1Params]; norm_num, ?_⟩
  rw [longTermHamiltonian_eq_max table1Params_pMin_le_pMax zero_le_one]
  simp [table1Params]; norm_num

/-- Truncated `L^∞` box signed-distance formula `min { r, max(|y₀ - c₀|, |y₁ - c₁|) - r }`
used in Section 6.1 (`lines 934–953`). -/
def boxInfSignedDist (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  min r (max |y 0 - c 0| |y 1 - c 1| - r)

/-- For `C = [3, 4] × [3, 4]`, `boxInfSignedDist !₂[3.5, 3.5] 0.5 y ≤ 0` characterizes `y ∈ C`. -/
theorem table1ShortTerm_v0_formula (y : EuclideanSpace ℝ (Fin 2)) :
    boxInfSignedDist !₂[(3.5 : ℝ), 3.5] 0.5 y ≤ 0 ↔
      y ∈ shortTermTargetSet table1ShortTermConstraints := by
  simp only [boxInfSignedDist, min_le_iff, sub_nonpos, max_le_iff, abs_le,
    mem_shortTermTargetSet_iff, table1ShortTermConstraints, mem_Icc, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  constructor
  · rintro (h | ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩)
    · norm_num at h
    · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    right
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Statement-discrepancy witness (Section 6.1, `lines 946–953`): with `r₀ = 2.5` and
`a₀ = (2.5, 2.5)`, the truncated `L^∞` signed distance is negative at
`(0.5, 2.5) ∉ K̂ = [1, 4] × [1, 4]` (since the half-width of `[1, 4] × [1, 4]` is `1.5`, not
`2.5`). -/
theorem paperShortTerm_r0_box_mismatch :
    let y : EuclideanSpace ℝ (Fin 2) := !₂[(0.5 : ℝ), 2.5]
    y ∉ shortTermConstraintSet table1ShortTermConstraints ∧
      boxInfSignedDist !₂[(2.5 : ℝ), 2.5] 2.5 y < 0 := by
  refine ⟨?_, ?_⟩
  · simp [table1ShortTermConstraints]
    norm_num
  · simp [boxInfSignedDist]
    norm_num

end TablesAndDiscrepancies

end Papers.arxiv_2509_12205

end
