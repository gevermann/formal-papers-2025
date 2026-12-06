module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asger Horn Brorholt, Andreas Holck
   Høeg-Petersen, Peter Gjøl Jensen, Kim Guldstrand Larsen, Marius Mikučionis, Christian
   Schilling, Andrzej Wąsowski, "Uppaal Coshy: Automatic Synthesis of Compact Shields for
   Hybrid Systems", arXiv:2508.16345 (v1), https://arxiv.org/abs/2508.16345v1, DOI:
   https://doi.org/10.1007/978-3-032-09524-4_7. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16345.ShieldSynthesis

/-!
# Sampling, Reachability Approximations, Unbounded Extensions, and Transformations

This module formalizes the implementation techniques and state-space extensions for EMDP shield
synthesis from *Uppaal Coshy: Automatic Synthesis of Compact Shields for Hybrid Systems*
(`arXiv:2508.16345v1`), proved under standard Lean axioms.

## Main declarations

* Systematic cell sampling (`sampleStep`, `cellSamplePoint`, `cellSamples`,
  `cellSamples_subset_gridCell`, `ncard_cellSamples_eq_pow`, `sampledInitSafeCells`,
  `IsCellUniformOnGrid`, `sampledInitSafeCells_eq_initSafeCells_of_isCellUniform`).
* Simulation-based reachability underapproximation (`IsNumericallySoundSim`, `simCellReachable`,
  `simCellReachable_imp_cellReachable`, `simSafeStepOrderHom`, `simSafeCells`,
  `safeCells_subset_simSafeCells`, `simSafeCells_eq_safeCells_of_exhaustive`,
  `simMostPermissiveShield`, `mostPermissiveShield_subset_simMostPermissiveShield`).
* Unbounded state-space extension via dummy cell $C_{\mathrm{out}}$ (`ExtCell`, `ExtCellLTS`,
  `OutOfBoundsMode`, `extInitSafeCells`, `extSafeCells`, `extMostPermissiveShield`,
  auto-sampling dichotomy, bounds invariance under `.alwaysUnsafe`, permissiveness
  monotonicity, and `unboundedExitWitness_strictly_more_permissive`).
* Variable omission (`projHead`, `embedWithInit`, `isShield_lift_of_projHead`,
  `exists_counterexample_omittingVariable_unsound`).
* State-space transformations and mechanical-energy coordinates (`StateSpaceTransform`,
  `transformedPosStep`, `transformedPosStep_commSquare`, `isShield_pullback_of_stateSpaceTransform`,
  `bouncingBallGravity`, `bouncingBallEnergyMap`, `bouncingBallEnergyInv`,
  `bouncingBallEnergyHomeomorph`, `setIntegral_bouncingBallEnergyMap`,
  `EMDP.mapBouncingBallEnergy`, `isShield_pullback_mapBouncingBallEnergy_mostPermissiveShield`).

## Source correspondence

* Section 3.1 (`master.tex:329-364`): systematic cell sampling and
  exactness on location-uniform invariants (`cellSamples_subset_gridCell`,
  `ncard_cellSamples_eq_pow`, `sampledInitSafeCells_eq_initSafeCells_of_isCellUniform`).
* Section 3.2 & Appendix B (`master.tex:365-409, 715-742`): `IsNumericallySoundSim`,
  `simCellReachable`, `simSafeCells`, `safeCells_subset_simSafeCells`, `simMostPermissiveShield`.
* Section 3.3 (`master.tex:410-436`): `ExtCell`, `ExtCellLTS`,
  `OutOfBoundsMode`, `extSafeCells`, `extMostPermissiveShield`, auto-sampling dichotomy, bounds
  invariance, permissiveness monotonicity, and `unboundedExitWitness_strictly_more_permissive`.
* Section 3.4 (`master.tex:438-458`): `projHead`,
  `embedWithInit`, `isShield_lift_of_projHead`, `exists_counterexample_omittingVariable_unsound`.
* Appendix D (`master.tex:867-922`, `Graphics/commutative_diagram_cells.tex`):
  `StateSpaceTransform`, `transformedPosStep_commSquare`,
  `isShield_pullback_of_stateSpaceTransform`, `bouncingBallEnergyHomeomorph`,
  `setIntegral_bouncingBallEnergyMap`, `EMDP.mapBouncingBallEnergy`,
  `isShield_pullback_mapBouncingBallEnergy_mostPermissiveShield`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set

namespace Papers.arxiv_2508_16345

/-! ### Part 1: Systematic Cell Sampling and Location-Uniform Invariants -/

section CellSampling
variable {k : ℕ}

/-- Spacing $\delta_i$ between consecutive samples in dimension `i`: $\gamma_i / (n - 1)$ for
`1 < n` and `0` otherwise. -/
noncomputable def sampleStep (γ : ESpace k) (n : ℕ) (i : Fin k) : ℝ :=
  if 1 < n then γ i / ((n : ℝ) - 1) else 0

theorem sampleStep_def (γ : ESpace k) (n : ℕ) (i : Fin k) :
    sampleStep γ n i = if 1 < n then γ i / ((n : ℝ) - 1) else 0 := by rfl

@[simp, grind =]
theorem sampleStep_apply (γ : ESpace k) (n : ℕ) (i : Fin k) :
    sampleStep γ n i = if 1 < n then γ i / ((n : ℝ) - 1) else 0 := by rfl

theorem sampleStep_of_one_lt (γ : ESpace k) {n : ℕ} (hn : 1 < n) (i : Fin k) :
    sampleStep γ n i = γ i / ((n : ℝ) - 1) := by simp [hn]

theorem sampleStep_of_le_one (γ : ESpace k) {n : ℕ} (hn : n ≤ 1) (i : Fin k) :
    sampleStep γ n i = 0 := by simp [Nat.not_lt.mpr hn]

theorem sampleStep_nonneg {γ : ESpace k} (hγ : ∀ i, 0 ≤ γ i) (n : ℕ) (i : Fin k) :
    0 ≤ sampleStep γ n i := by
  by_cases hn : 1 < n
  · rw [sampleStep_of_one_lt γ hn]
    exact div_nonneg (hγ i) (sub_nonneg.mpr (by exact_mod_cast hn.le))
  · rw [sampleStep_of_le_one γ (Nat.le_of_not_lt hn)]

theorem sampleStep_pos {γ : ESpace k} {n : ℕ} (hn : 1 < n) (hγ : ∀ i, 0 < γ i) (i : Fin k) :
    0 < sampleStep γ n i := by
  rw [sampleStep_of_one_lt γ hn]; exact div_pos (hγ i) (sub_pos.mpr (by exact_mod_cast hn))

theorem sampleStep_le {γ : ESpace k} {n : ℕ} (hn : 1 < n) (hγ : ∀ i, 0 ≤ γ i) (i : Fin k) :
    sampleStep γ n i ≤ γ i := by
  rw [sampleStep_of_one_lt γ hn]
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact div_le_self (hγ i) (by linarith)

/-- Systematic sample point indexed by `q : Fin k → Fin n` inside `gridCell γ ω p`, subtracting
`ε` on upper boundary faces `q i = n - 1` when `1 < n`. -/
noncomputable def cellSamplePoint (γ ω : ESpace k) (p : Fin k → ℕ) (n : ℕ) (ε : ℝ)
    (q : Fin k → Fin n) : ESpace k :=
  WithLp.toLp 2 fun i ↦ ω i + (p i : ℝ) * γ i + (q i : ℝ) * sampleStep γ n i -
    (if 1 < n ∧ (q i : ℕ) = n - 1 then ε else 0)

theorem cellSamplePoint_def (γ ω : ESpace k) (p : Fin k → ℕ) (n : ℕ) (ε : ℝ)
    (q : Fin k → Fin n) : cellSamplePoint γ ω p n ε q = WithLp.toLp 2 fun i ↦
      ω i + (p i : ℝ) * γ i + (q i : ℝ) * sampleStep γ n i -
        (if 1 < n ∧ (q i : ℕ) = n - 1 then ε else 0) := by rfl

@[simp, grind =]
theorem cellSamplePoint_apply (γ ω : ESpace k) (p : Fin k → ℕ) (n : ℕ) (ε : ℝ)
    (q : Fin k → Fin n) (i : Fin k) : cellSamplePoint γ ω p n ε q i =
      ω i + (p i : ℝ) * γ i + (q i : ℝ) * sampleStep γ n i -
        (if 1 < n ∧ (q i : ℕ) = n - 1 then ε else 0) := by rfl

theorem cellSamplePoint_one_apply (γ ω : ESpace k) (p : Fin k → ℕ) (ε : ℝ)
    (q : Fin k → Fin 1) (i : Fin k) :
    cellSamplePoint γ ω p 1 ε q i = ω i + (p i : ℝ) * γ i := by simp

/-- Set of systematic sample points covering `gridCell γ ω p`. -/
noncomputable def cellSamples (γ ω : ESpace k) (p : Fin k → ℕ) (n : ℕ) (ε : ℝ) : Set (ESpace k) :=
  Set.range (cellSamplePoint γ ω p n ε)

theorem cellSamples_def (γ ω : ESpace k) (p : Fin k → ℕ) (n : ℕ) (ε : ℝ) :
    cellSamples γ ω p n ε = Set.range (cellSamplePoint γ ω p n ε) := by rfl

@[simp, grind =]
theorem mem_cellSamples_iff {γ ω : ESpace k} {p : Fin k → ℕ} {n : ℕ} {ε : ℝ} {s : ESpace k} :
    s ∈ cellSamples γ ω p n ε ↔ ∃ q : Fin k → Fin n, cellSamplePoint γ ω p n ε q = s := Iff.rfl

theorem cellSamples_one_eq_singleton (γ ω : ESpace k) (p : Fin k → ℕ) (ε : ℝ) :
    cellSamples γ ω p 1 ε = {WithLp.toLp 2 fun i ↦ ω i + (p i : ℝ) * γ i} := by
  ext s; simp only [mem_cellSamples_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨q, rfl⟩; ext i; exact cellSamplePoint_one_apply γ ω p ε q i
  · intro hs; subst hs; refine ⟨fun _ ↦ 0, ?_⟩; ext i
    exact cellSamplePoint_one_apply γ ω p ε (fun _ ↦ 0) i

/-- When `0 < n`, `cellSamples γ ω p n ε` is nonempty. -/
theorem cellSamples_nonempty (γ ω : ESpace k) (p : Fin k → ℕ) {n : ℕ} (hn : 0 < n) (ε : ℝ) :
    (cellSamples γ ω p n ε).Nonempty := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; exact Set.range_nonempty _

/-- Every systematic sample point lies inside `gridCell γ ω p` when `0 < γ` and (for `1 < n`)
`0 < ε < γ i`. -/
theorem cellSamples_subset_gridCell {γ ω : ESpace k} {p : Fin k → ℕ} {n : ℕ} {ε : ℝ}
    (hγ : ∀ i, 0 < γ i) (hε : 1 < n → 0 < ε ∧ ∀ i, ε < γ i) :
    cellSamples γ ω p n ε ⊆ gridCell γ ω p := by
  rintro s ⟨q, rfl⟩; rw [mem_gridCell_iff]; intro i; rw [cellSamplePoint_apply]
  by_cases hn1 : 1 < n
  · obtain ⟨hεpos, hεlt⟩ := hε hn1
    have hdenom : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hn1)
    have hstep := sampleStep_of_one_lt γ hn1 i
    by_cases htop : (q i : ℕ) = n - 1
    · have hqcast : ((q i : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [htop, Nat.cast_sub (le_of_lt hn1), Nat.cast_one]
      have hmul : ((q i : ℕ) : ℝ) * sampleStep γ n i = γ i := by
        rw [hqcast, hstep, mul_div_cancel₀ _ hdenom.ne']
      rw [hmul, show (if 1 < n ∧ (q i : ℕ) = n - 1 then ε else 0) = ε by simp [hn1, htop]]
      exact ⟨by linarith [hεlt i], by linarith⟩
    · have hqlt : (q i : ℕ) < n - 1 := lt_of_le_of_ne (Nat.le_pred_of_lt (q i).isLt) htop
      have hqreal : ((q i : ℕ) : ℝ) < (n : ℝ) - 1 := by
        rw [← Nat.cast_one, ← Nat.cast_sub (le_of_lt hn1)]; exact_mod_cast hqlt
      have hmul_nonneg : 0 ≤ (q i : ℝ) * sampleStep γ n i :=
        mul_nonneg (Nat.cast_nonneg _) (sampleStep_nonneg (fun j ↦ (hγ j).le) n i)
      have hmul_lt : (q i : ℝ) * sampleStep γ n i < γ i := by
        rw [hstep, mul_div_assoc', div_lt_iff₀ hdenom]
        simpa [mul_comm] using mul_lt_mul_of_pos_right hqreal (hγ i)
      rw [show (if 1 < n ∧ (q i : ℕ) = n - 1 then ε else 0) = 0 by simp [htop], sub_zero]
      exact ⟨by linarith, by linarith⟩
  · rw [sampleStep_of_le_one γ (Nat.le_of_not_lt hn1)]
    rw [show (if 1 < n ∧ (q i : ℕ) = n - 1 then ε else 0) = 0 by simp [hn1], mul_zero, add_zero,
      sub_zero]
    exact ⟨le_rfl, by linarith [hγ i]⟩

private lemma coordSample_strictMono {δ ε : ℝ} {n : ℕ} (hδ : 0 < δ) (hε : ε < δ)
    {a b : ℕ} (hab : a < b) (hb : b < n) :
    (a : ℝ) * δ - (if 1 < n ∧ a = n - 1 then ε else 0) <
      (b : ℝ) * δ - (if 1 < n ∧ b = n - 1 then ε else 0) := by
  have ha_ne : a ≠ n - 1 := by omega
  rw [show (if 1 < n ∧ a = n - 1 then ε else 0) = 0 by simp [ha_ne], sub_zero]
  by_cases htop : 1 < n ∧ b = n - 1
  · have ha_le : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hab
    rw [show (if 1 < n ∧ b = n - 1 then ε else 0) = ε by simp [htop]]
    linarith [mul_le_mul_of_nonneg_right ha_le hδ.le]
  · rw [show (if 1 < n ∧ b = n - 1 then ε else 0) = 0 by simp [htop], sub_zero]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hab) hδ

/-- `cellSamplePoint γ ω p n ε` is injective when `0 < γ` and `ε < sampleStep γ n i` for `1 < n`. -/
theorem injective_cellSamplePoint {γ : ESpace k} (ω : ESpace k) (p : Fin k → ℕ) {n : ℕ} {ε : ℝ}
    (hγ : ∀ i, 0 < γ i) (hε : 1 < n → ∀ i, ε < sampleStep γ n i) :
    Function.Injective (cellSamplePoint γ ω p n ε) := by
  intro q₁ q₂ hEq; funext i
  by_cases hn1 : 1 < n
  · have hi_eq : cellSamplePoint γ ω p n ε q₁ i = cellSamplePoint γ ω p n ε q₂ i := by rw [hEq]
    simp only [cellSamplePoint_apply] at hi_eq
    have hstep_eq :
        ((q₁ i : ℕ) : ℝ) * sampleStep γ n i - (if 1 < n ∧ (q₁ i : ℕ) = n - 1 then ε else 0) =
        ((q₂ i : ℕ) : ℝ) * sampleStep γ n i - (if 1 < n ∧ (q₂ i : ℕ) = n - 1 then ε else 0) := by
      linarith
    rcases lt_trichotomy (q₁ i : ℕ) (q₂ i : ℕ) with hlt | heq | hgt
    · exact False.elim ((coordSample_strictMono (sampleStep_pos hn1 hγ i)
        (hε hn1 i) hlt (q₂ i).isLt).ne hstep_eq)
    · exact Fin.ext heq
    · exact False.elim ((coordSample_strictMono (sampleStep_pos hn1 hγ i)
        (hε hn1 i) hgt (q₁ i).isLt).ne hstep_eq.symm)
  · have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (Nat.le_of_not_lt hn1)
    exact Subsingleton.elim (q₁ i) (q₂ i)

/-- Every cell covered by `cellSamples γ ω p n ε` has `n ^ k` distinct points when `0 < γ` and
`ε < sampleStep γ n i` for `1 < n`. -/
theorem ncard_cellSamples_eq_pow {γ : ESpace k} (ω : ESpace k) (p : Fin k → ℕ) {n : ℕ} {ε : ℝ}
    (hγ : ∀ i, 0 < γ i) (hε : 1 < n → ∀ i, ε < sampleStep γ n i) :
    (cellSamples γ ω p n ε).ncard = n ^ k := by
  simp only [cellSamples_def, Set.ncard_range_of_injective (injective_cellSamplePoint ω p hγ hε),
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

/-- Combined uniform cell-cover guarantee: `cellSamples` is a nonempty `n ^ k`-element subset of
`gridCell γ ω p`. -/
theorem cellSamples_uniformCover {γ ω : ESpace k} (p : Fin k → ℕ) {n : ℕ} {ε : ℝ}
    (hn : 0 < n) (hγ : ∀ i, 0 < γ i) (hε : 1 < n → 0 < ε ∧ ∀ i, ε < sampleStep γ n i) :
    (cellSamples γ ω p n ε).Nonempty ∧ cellSamples γ ω p n ε ⊆ gridCell γ ω p ∧
      Function.Injective (cellSamplePoint γ ω p n ε) ∧ (cellSamples γ ω p n ε).ncard = n ^ k := by
  have hε_γ : 1 < n → 0 < ε ∧ ∀ i, ε < γ i := fun hn1 ↦
    ⟨(hε hn1).1, fun i ↦ ((hε hn1).2 i).trans_le (sampleStep_le hn1 (fun j ↦ (hγ j).le) i)⟩
  exact ⟨cellSamples_nonempty γ ω p hn ε, cellSamples_subset_gridCell hγ hε_γ,
    injective_cellSamplePoint ω p hγ (fun hn1 ↦ (hε hn1).2),
    ncard_cellSamples_eq_pow ω p hγ (fun hn1 ↦ (hε hn1).2)⟩

/-- Sampling-based approximation of `initSafeCells S γ ω φ`. -/
def sampledInitSafeCells (S : Set (ESpace k)) (γ ω : ESpace k) (φ : Set (ESpace k)) (n : ℕ)
    (ε : ℝ) : Set (Set (ESpace k)) :=
  {C ∈ gridCells S γ ω | ∀ p, C = gridCell γ ω p → cellSamples γ ω p n ε ⊆ φ}

theorem sampledInitSafeCells_def (S : Set (ESpace k)) (γ ω : ESpace k) (φ : Set (ESpace k))
    (n : ℕ) (ε : ℝ) : sampledInitSafeCells S γ ω φ n ε =
      {C ∈ gridCells S γ ω | ∀ p, C = gridCell γ ω p → cellSamples γ ω p n ε ⊆ φ} := by rfl

@[simp, grind =]
theorem mem_sampledInitSafeCells_iff {S : Set (ESpace k)} {γ ω : ESpace k} {φ C : Set (ESpace k)}
    {n : ℕ} {ε : ℝ} : C ∈ sampledInitSafeCells S γ ω φ n ε ↔
      C ∈ gridCells S γ ω ∧ ∀ p, C = gridCell γ ω p → cellSamples γ ω p n ε ⊆ φ := Iff.rfl

theorem sampledInitSafeCells_subset_gridCells (S : Set (ESpace k)) (γ ω : ESpace k)
    (φ : Set (ESpace k)) (n : ℕ) (ε : ℝ) :
    sampledInitSafeCells S γ ω φ n ε ⊆ gridCells S γ ω := fun _ hC ↦ hC.1

/-- Sampling overapproximates exact zero-step safety `initSafeCells S γ ω φ`. -/
theorem initSafeCells_subset_sampledInitSafeCells (S : Set (ESpace k)) {γ ω : ESpace k}
    (φ : Set (ESpace k)) {n : ℕ} {ε : ℝ} (hγ : ∀ i, 0 < γ i)
    (hε : 1 < n → 0 < ε ∧ ∀ i, ε < γ i) :
    initSafeCells S γ ω φ ⊆ sampledInitSafeCells S γ ω φ n ε := by
  intro C hC; rw [mem_initSafeCells_iff] at hC
  refine ⟨hC.1, fun p hp ↦ ?_⟩; subst hp; exact (cellSamples_subset_gridCell hγ hε).trans hC.2

/-- A safety property `φ` is cell-uniform on `gridCells S γ ω` if states in the same active cell
agree on membership in `φ`. -/
def IsCellUniformOnGrid (S : Set (ESpace k)) (γ ω : ESpace k) (φ : Set (ESpace k)) : Prop :=
  ∀ C ∈ gridCells S γ ω, ∀ s₁ ∈ C, ∀ s₂ ∈ C, (s₁ ∈ φ ↔ s₂ ∈ φ)

theorem isCellUniformOnGrid_def (S : Set (ESpace k)) (γ ω : ESpace k) (φ : Set (ESpace k)) :
    IsCellUniformOnGrid S γ ω φ ↔
      ∀ C ∈ gridCells S γ ω, ∀ s₁ ∈ C, ∀ s₂ ∈ C, (s₁ ∈ φ ↔ s₂ ∈ φ) := Iff.rfl

@[simp, grind =]
theorem isCellUniformOnGrid_iff {S : Set (ESpace k)} {γ ω : ESpace k} {φ : Set (ESpace k)} :
    IsCellUniformOnGrid S γ ω φ ↔
      ∀ C ∈ gridCells S γ ω, ∀ s₁ ∈ C, ∀ s₂ ∈ C, (s₁ ∈ φ ↔ s₂ ∈ φ) := Iff.rfl

/-- Exactness of systematic sampling on cell-uniform invariants. -/
theorem sampledInitSafeCells_eq_initSafeCells_of_isCellUniform {S : Set (ESpace k)}
    {γ ω : ESpace k} {φ : Set (ESpace k)} {n : ℕ} {ε : ℝ} (hn : 0 < n) (hγ : ∀ i, 0 < γ i)
    (hε : 1 < n → 0 < ε ∧ ∀ i, ε < γ i) (hunif : IsCellUniformOnGrid S γ ω φ) :
    sampledInitSafeCells S γ ω φ n ε = initSafeCells S γ ω φ := by
  refine Set.Subset.antisymm ?_ (initSafeCells_subset_sampledInitSafeCells S φ hγ hε)
  intro C hC; rw [mem_sampledInitSafeCells_iff] at hC
  have hCg := hC.1; rw [mem_gridCells_iff] at hCg; rcases hCg.1 with ⟨p, rfl⟩
  rcases cellSamples_nonempty γ ω p hn ε with ⟨s₀, hs₀⟩
  have hs₀C : s₀ ∈ gridCell γ ω p := cellSamples_subset_gridCell hγ hε hs₀
  rw [mem_initSafeCells_iff]
  exact ⟨hC.1, fun s hs ↦ (hunif _ hC.1 s hs s₀ hs₀C).mpr (hC.2 p rfl hs₀)⟩

/-- Single-sample exactness (`n = 1`) for cell-uniform safety properties. -/
theorem sampledInitSafeCells_one_eq_initSafeCells_of_isCellUniform {S : Set (ESpace k)}
    {γ ω : ESpace k} {φ : Set (ESpace k)} (ε : ℝ) (hγ : ∀ i, 0 < γ i)
    (hunif : IsCellUniformOnGrid S γ ω φ) :
    sampledInitSafeCells S γ ω φ 1 ε = initSafeCells S γ ω φ :=
  sampledInitSafeCells_eq_initSafeCells_of_isCellUniform Nat.zero_lt_one hγ
    (fun h ↦ False.elim (Nat.lt_irrefl 1 h)) hunif

end CellSampling

/-! ### Part 2: Simulation-Based Reachability Underapproximation -/

section SimulationReachability
variable {k : ℕ} {A : Type*} [Fintype A]

/-- A set `W` of simulated transitions `(s, a, s'')` (from fixed-period or non-periodic runs) is
numerically sound for `M` if every triple lies in `M.states` with strictly positive density. -/
def IsNumericallySoundSim (M : EMDP k A) (W : Set (ESpace k × A × ESpace k)) : Prop :=
  ∀ ⦃s a s''⦄, (s, a, s'') ∈ W → s ∈ M.states ∧ s'' ∈ M.states ∧ 0 < M.transitionDensity s a s''

theorem isNumericallySoundSim_def (M : EMDP k A) (W : Set (ESpace k × A × ESpace k)) :
    IsNumericallySoundSim M W ↔ ∀ ⦃s a s''⦄, (s, a, s'') ∈ W →
      s ∈ M.states ∧ s'' ∈ M.states ∧ 0 < M.transitionDensity s a s'' := by rfl

@[simp, grind =]
theorem isNumericallySoundSim_iff {M : EMDP k A} {W : Set (ESpace k × A × ESpace k)} :
    IsNumericallySoundSim M W ↔ ∀ ⦃s a s''⦄, (s, a, s'') ∈ W →
      s ∈ M.states ∧ s'' ∈ M.states ∧ 0 < M.transitionDensity s a s'' := Iff.rfl

theorem IsNumericallySoundSim.mono {M : EMDP k A} {W₁ W₂ : Set (ESpace k × A × ESpace k)}
    (hsub : W₁ ⊆ W₂) (hW₂ : IsNumericallySoundSim M W₂) : IsNumericallySoundSim M W₁ :=
  fun _ _ _ hmem ↦ hW₂ (hsub hmem)

/-- Empirical cell reachability induced by simulated transitions `W`. -/
def simCellReachable (M : EMDP k A) (γ ω : ESpace k) (W : Set (ESpace k × A × ESpace k))
    (C : Set (ESpace k)) (a : A) (C' : Set (ESpace k)) : Prop :=
  C ∈ gridCells M.states γ ω ∧ ∃ s ∈ C, ∃ s'', (s, a, s'') ∈ W ∧ C' = stateCell γ ω s''

theorem simCellReachable_def (M : EMDP k A) (γ ω : ESpace k) (W : Set (ESpace k × A × ESpace k))
    (C : Set (ESpace k)) (a : A) (C' : Set (ESpace k)) : simCellReachable M γ ω W C a C' ↔
      C ∈ gridCells M.states γ ω ∧ ∃ s ∈ C, ∃ s'', (s, a, s'') ∈ W ∧ C' = stateCell γ ω s'' :=
  by rfl

@[simp, grind =]
theorem simCellReachable_iff {M : EMDP k A} {γ ω : ESpace k} {W : Set (ESpace k × A × ESpace k)}
    {C : Set (ESpace k)} {a : A} {C' : Set (ESpace k)} : simCellReachable M γ ω W C a C' ↔
      C ∈ gridCells M.states γ ω ∧ ∃ s ∈ C, ∃ s'', (s, a, s'') ∈ W ∧ C' = stateCell γ ω s'' :=
  Iff.rfl

/-- Underapproximation: every simulated cell transition under a numerically sound simulator lies in
`cellReachable`. -/
theorem simCellReachable_imp_cellReachable {M : EMDP k A} {γ ω : ESpace k}
    {W : Set (ESpace k × A × ESpace k)} {C : Set (ESpace k)} {a : A} {C' : Set (ESpace k)}
    (hγ : ∀ i, 0 < γ i) (hω : ∀ s ∈ M.states, ∀ i, ω i ≤ s i) (hsound : IsNumericallySoundSim M W)
    (hr : simCellReachable M γ ω W C a C') : cellReachable M γ ω C a C' := by
  rcases hr with ⟨hC, s, hsC, s'', hmem, rfl⟩; rcases hsound hmem with ⟨hsM, hs''M, hpos⟩
  rw [cellReachable_iff]
  exact ⟨hC, stateCell_mem_gridCells hs''M hγ (hω s'' hs''M),
    s, ⟨hsC, hsM⟩, s'', ⟨mem_stateCell hγ (hω s'' hs''M), hs''M⟩, hpos⟩

theorem simCellReachable_mono {M : EMDP k A} {γ ω : ESpace k}
    {W₁ W₂ : Set (ESpace k × A × ESpace k)} {C : Set (ESpace k)} {a : A} {C' : Set (ESpace k)}
    (hW : W₁ ⊆ W₂) (hr : simCellReachable M γ ω W₁ C a C') :
    simCellReachable M γ ω W₂ C a C' :=
  ⟨hr.1, let ⟨s, hsC, s'', hmem, hC'⟩ := hr.2; ⟨s, hsC, s'', hW hmem, hC'⟩⟩

theorem simCellReachable_iff_cellReachable_of_exhaustive {M : EMDP k A} {γ ω : ESpace k}
    {W : Set (ESpace k × A × ESpace k)} {C : Set (ESpace k)} {a : A} {C' : Set (ESpace k)}
    (hγ : ∀ i, 0 < γ i) (hω : ∀ s ∈ M.states, ∀ i, ω i ≤ s i)
    (hsound : IsNumericallySoundSim M W)
    (hexh : ∀ s ∈ M.states, ∀ b, ∀ s'' ∈ M.states,
      0 < M.transitionDensity s b s'' → (s, b, s'') ∈ W) :
    simCellReachable M γ ω W C a C' ↔ cellReachable M γ ω C a C' := by
  refine ⟨simCellReachable_imp_cellReachable hγ hω hsound, fun hr ↦ ?_⟩
  rw [cellReachable_iff] at hr
  rcases hr with ⟨hC, hC', s, ⟨hsC, hsM⟩, s'', ⟨hs''C', hs''M⟩, hpos⟩
  exact ⟨hC, s, hsC, s'', hexh s hsM a s'' hs''M hpos, eq_stateCell_of_mem_gridCells hC' hs''C'⟩

/-- Monotone controllable safety operator induced by `simCellReachable`. -/
def simSafeStepOrderHom (M : EMDP k A) (γ ω : ESpace k) (W : Set (ESpace k × A × ESpace k))
    (φ : Set (ESpace k)) : Set (Set (ESpace k)) →o Set (Set (ESpace k)) where
  toFun X := initSafeCells M.states γ ω φ ∩
    {C ∈ gridCells M.states γ ω |
      ∃ a : A, ∀ C' ∈ gridCells M.states γ ω, simCellReachable M γ ω W C a C' → C' ∈ X}
  monotone' _ _ hXY _ hC :=
    let ⟨a, ha⟩ := hC.2.2; ⟨hC.1, hC.2.1, a, fun C' hC' hr ↦ hXY (ha C' hC' hr)⟩

theorem simSafeStepOrderHom_apply (M : EMDP k A) (γ ω : ESpace k)
    (W : Set (ESpace k × A × ESpace k)) (φ : Set (ESpace k)) (X : Set (Set (ESpace k))) :
    simSafeStepOrderHom M γ ω W φ X = initSafeCells M.states γ ω φ ∩
      {C ∈ gridCells M.states γ ω |
        ∃ a : A, ∀ C' ∈ gridCells M.states γ ω, simCellReachable M γ ω W C a C' → C' ∈ X} :=
  by rfl

@[simp, grind =] theorem mem_simSafeStepOrderHom_iff {M : EMDP k A} {γ ω : ESpace k}
    {W : Set (ESpace k × A × ESpace k)} {φ : Set (ESpace k)} {X : Set (Set (ESpace k))}
    {C : Set (ESpace k)} : C ∈ simSafeStepOrderHom M γ ω W φ X ↔
      C ∈ initSafeCells M.states γ ω φ ∧ C ∈ gridCells M.states γ ω ∧
        ∃ a : A, ∀ C' ∈ gridCells M.states γ ω, simCellReachable M γ ω W C a C' → C' ∈ X := Iff.rfl

/-- Greatest fixed point of `simSafeStepOrderHom M γ ω W φ`. -/
def simSafeCells (M : EMDP k A) (γ ω : ESpace k) (W : Set (ESpace k × A × ESpace k))
    (φ : Set (ESpace k)) : Set (Set (ESpace k)) :=
  (simSafeStepOrderHom M γ ω W φ).gfp

theorem simSafeCells_def (M : EMDP k A) (γ ω : ESpace k) (W : Set (ESpace k × A × ESpace k))
    (φ : Set (ESpace k)) :
    simSafeCells M γ ω W φ = (simSafeStepOrderHom M γ ω W φ).gfp := by rfl

theorem simSafeCells_eq (M : EMDP k A) (γ ω : ESpace k) (W : Set (ESpace k × A × ESpace k))
    (φ : Set (ESpace k)) : simSafeCells M γ ω W φ = initSafeCells M.states γ ω φ ∩
      {C ∈ gridCells M.states γ ω |
        ∃ a : A, ∀ C' ∈ gridCells M.states γ ω,
          simCellReachable M γ ω W C a C' → C' ∈ simSafeCells M γ ω W φ} :=
  ((simSafeStepOrderHom M γ ω W φ).map_gfp).symm

theorem subset_simSafeCells_of_postFixed (M : EMDP k A) (γ ω : ESpace k)
    (W : Set (ESpace k × A × ESpace k)) (φ : Set (ESpace k)) {X : Set (Set (ESpace k))}
    (hX : X ⊆ simSafeStepOrderHom M γ ω W φ X) : X ⊆ simSafeCells M γ ω W φ :=
  (simSafeStepOrderHom M γ ω W φ).le_gfp hX

theorem simSafeCells_antitone (M : EMDP k A) (γ ω : ESpace k)
    {W₁ W₂ : Set (ESpace k × A × ESpace k)} (φ : Set (ESpace k)) (hW : W₁ ⊆ W₂) :
    simSafeCells M γ ω W₂ φ ⊆ simSafeCells M γ ω W₁ φ := by
  refine subset_simSafeCells_of_postFixed M γ ω W₁ φ fun C hC ↦ ?_
  rw [simSafeCells_eq] at hC; rcases hC with ⟨hinit, hgrid, a, ha⟩
  exact ⟨hinit, hgrid, a, fun C' hC' hr ↦ ha C' hC' (simCellReachable_mono hW hr)⟩

/-- Sound simulation underapproximation produces a superset of `safeCells`. -/
theorem safeCells_subset_simSafeCells (M : EMDP k A) {γ ω : ESpace k}
    {W : Set (ESpace k × A × ESpace k)} (φ : Set (ESpace k)) (hγ : ∀ i, 0 < γ i)
    (hω : ∀ s ∈ M.states, ∀ i, ω i ≤ s i) (hsound : IsNumericallySoundSim M W) :
    safeCells M γ ω φ ⊆ simSafeCells M γ ω W φ := by
  refine subset_simSafeCells_of_postFixed M γ ω W φ fun C hC ↦ ?_
  rw [safeCells_eq] at hC; rcases hC with ⟨hinit, hgrid, a, ha⟩
  exact ⟨hinit, hgrid, a, fun C' hC' hr ↦
    ha C' hC' (simCellReachable_imp_cellReachable hγ hω hsound hr)⟩

theorem simSafeCells_eq_safeCells_of_exhaustive (M : EMDP k A) {γ ω : ESpace k}
    {W : Set (ESpace k × A × ESpace k)} (φ : Set (ESpace k)) (hγ : ∀ i, 0 < γ i)
    (hω : ∀ s ∈ M.states, ∀ i, ω i ≤ s i) (hsound : IsNumericallySoundSim M W)
    (hexh : ∀ s ∈ M.states, ∀ b, ∀ s'' ∈ M.states,
      0 < M.transitionDensity s b s'' → (s, b, s'') ∈ W) :
    simSafeCells M γ ω W φ = safeCells M γ ω φ := by
  refine Set.Subset.antisymm ?_ (safeCells_subset_simSafeCells M φ hγ hω hsound)
  refine subset_safeCells_of_postFixed M γ ω φ fun C hC ↦ ?_
  rw [simSafeCells_eq] at hC; rcases hC with ⟨hinit, hgrid, a, ha⟩
  rw [mem_safeStepOrderHom_iff]
  exact ⟨hinit, hgrid, a, fun C' hC' hr ↦
    ha C' hC' ((simCellReachable_iff_cellReachable_of_exhaustive hγ hω hsound hexh).mpr hr)⟩

/-- Optimistic cell strategy induced by `simSafeCells` and `simCellReachable`. -/
def simMostPermissiveShield (M : EMDP k A) (γ ω : ESpace k) (W : Set (ESpace k × A × ESpace k))
    (φ C : Set (ESpace k)) : Set A :=
  {a : A | C ∈ simSafeCells M γ ω W φ ∧
    ∀ C' ∈ gridCells M.states γ ω, simCellReachable M γ ω W C a C' → C' ∈ simSafeCells M γ ω W φ}

theorem simMostPermissiveShield_def (M : EMDP k A) (γ ω : ESpace k)
    (W : Set (ESpace k × A × ESpace k)) (φ C : Set (ESpace k)) :
    simMostPermissiveShield M γ ω W φ C = {a : A | C ∈ simSafeCells M γ ω W φ ∧
      ∀ C' ∈ gridCells M.states γ ω, simCellReachable M γ ω W C a C' →
        C' ∈ simSafeCells M γ ω W φ} := by rfl

@[simp, grind =]
theorem mem_simMostPermissiveShield_iff {M : EMDP k A} {γ ω : ESpace k}
    {W : Set (ESpace k × A × ESpace k)} {φ C : Set (ESpace k)} {a : A} :
    a ∈ simMostPermissiveShield M γ ω W φ C ↔ C ∈ simSafeCells M γ ω W φ ∧
      ∀ C' ∈ gridCells M.states γ ω, simCellReachable M γ ω W C a C' →
        C' ∈ simSafeCells M γ ω W φ := Iff.rfl

/-- Simulation underapproximation makes `simMostPermissiveShield` at least as permissive as
`mostPermissiveShield`. -/
theorem mostPermissiveShield_subset_simMostPermissiveShield (M : EMDP k A) {γ ω : ESpace k}
    {W : Set (ESpace k × A × ESpace k)} (φ C : Set (ESpace k)) (hγ : ∀ i, 0 < γ i)
    (hω : ∀ s ∈ M.states, ∀ i, ω i ≤ s i) (hsound : IsNumericallySoundSim M W) :
    mostPermissiveShield M γ ω φ C ⊆ simMostPermissiveShield M γ ω W φ C := by
  intro a ha; rw [mem_mostPermissiveShield_iff] at ha
  have hsub := safeCells_subset_simSafeCells M φ hγ hω hsound
  exact ⟨hsub ha.1, fun C' hC' hr ↦
    hsub (ha.2 C' hC' (simCellReachable_imp_cellReachable hγ hω hsound hr))⟩

end SimulationReachability

/-! ### Part 3: Unbounded State Spaces and Dummy Cell $C_{\mathrm{out}}$ -/

section UnboundedExtension

/-- Extended grid cell index: `some p` is an in-bounds cell and `none` is $C_{\mathrm{out}}$. -/
abbrev ExtCell (k : ℕ) := Option (Fin k → ℕ)

/-- Extended cell transition system augmenting a finite grid `gridIdxSet` with the absorbing
out-of-bounds sink `none` ($C_{\mathrm{out}}$). -/
@[ext] structure ExtCellLTS (k : ℕ) (A : Type*) where
  /-- Finite set of in-bounds grid cell indices. -/
  gridIdxSet : Finset (Fin k → ℕ)
  /-- Set of labeled transitions `(c, a, c')` on extended cells. -/
  edges : Set (ExtCell k × A × ExtCell k)
  none_step_none : ∀ a, (none, a, none) ∈ edges
  none_step_some_false : ∀ a p, (none, a, some p) ∉ edges
  step_some_mem : ∀ c a p, (c, a, some p) ∈ edges → p ∈ gridIdxSet

section ExtCellLTSAPI
variable {k : ℕ} {A : Type*}

/-- Labeled transition relation `L.step c a c'` on extended cells. -/
def ExtCellLTS.step (L : ExtCellLTS k A) (c : ExtCell k) (a : A) (c' : ExtCell k) : Prop :=
  (c, a, c') ∈ L.edges

theorem ExtCellLTS.step_def (L : ExtCellLTS k A) (c : ExtCell k) (a : A) (c' : ExtCell k) :
    L.step c a c' ↔ (c, a, c') ∈ L.edges := by rfl

@[simp, grind =]
theorem ExtCellLTS.step_iff {L : ExtCellLTS k A} {c : ExtCell k} {a : A} {c' : ExtCell k} :
    L.step c a c' ↔ (c, a, c') ∈ L.edges := Iff.rfl

/-- Valid extended cells of `L`: `none` together with `some p` for `p ∈ L.gridIdxSet`. -/
def ExtCellLTS.cells (L : ExtCellLTS k A) : Set (ExtCell k) :=
  {c | match c with | none => True | some p => p ∈ L.gridIdxSet}

theorem ExtCellLTS.cells_def (L : ExtCellLTS k A) :
    L.cells = {c | match c with | none => True | some p => p ∈ L.gridIdxSet} := by rfl

@[simp, grind =] theorem ExtCellLTS.mem_cells_iff {L : ExtCellLTS k A} {c : ExtCell k} :
    c ∈ L.cells ↔ match c with | none => True | some p => p ∈ L.gridIdxSet := Iff.rfl

theorem ExtCellLTS.none_mem_cells (L : ExtCellLTS k A) : (none : ExtCell k) ∈ L.cells :=
  show (none : ExtCell k) ∈ L.cells from trivial

theorem ExtCellLTS.step_mem_cells {L : ExtCellLTS k A} {c : ExtCell k} {a : A} {c' : ExtCell k}
    (hstep : L.step c a c') : c' ∈ L.cells := by
  cases c' with
  | none => exact L.none_mem_cells
  | some p => exact L.step_some_mem c a p hstep

theorem ExtCellLTS.finite_cells (L : ExtCellLTS k A) : L.cells.Finite := by
  refine ((L.gridIdxSet.finite_toSet.image Option.some).union (Set.finite_singleton none)).subset
    fun c hc ↦ ?_
  cases c with | none => exact Or.inr rfl | some p => exact Or.inl ⟨p, hc, rfl⟩

/-- Map a concrete state `s` into `ExtCell k`, routing out-of-bounds states to `none`. -/
noncomputable def toExtCell (γ ω : ESpace k) (gridIdxSet : Finset (Fin k → ℕ)) (s : ESpace k) :
    ExtCell k :=
  if (∀ i, ω i ≤ s i) ∧ cellIndex γ ω s ∈ gridIdxSet then some (cellIndex γ ω s) else none

theorem toExtCell_def (γ ω : ESpace k) (gridIdxSet : Finset (Fin k → ℕ)) (s : ESpace k) :
    toExtCell γ ω gridIdxSet s =
      if (∀ i, ω i ≤ s i) ∧ cellIndex γ ω s ∈ gridIdxSet then some (cellIndex γ ω s) else none := by
  rfl

/-- Canonical `ExtCellLTS` built from concrete dynamics `stepConc` by routing out-of-bounds steps
to `none`. -/
noncomputable def ExtCellLTS.ofConcrete (γ ω : ESpace k) (gridIdxSet : Finset (Fin k → ℕ))
    (stepConc : ESpace k → A → ESpace k → Prop) : ExtCellLTS k A where
  gridIdxSet := gridIdxSet
  edges := {t : ExtCell k × A × ExtCell k |
    let (c, a, c') := t
    match c with
    | none => c' = none
    | some p => p ∈ gridIdxSet ∧
        ∃ s ∈ gridCell γ ω p, ∃ s', stepConc s a s' ∧ c' = toExtCell γ ω gridIdxSet s'}
  none_step_none _ := rfl
  none_step_some_false _ _ h := by cases h
  step_some_mem c a p h := by
    cases c with
    | none => cases h
    | some _ => rcases h with ⟨_, _, _, s', _, hs'⟩; rw [toExtCell_def] at hs'
                split_ifs at hs' with hcond; cases hs'; exact hcond.2

/-- Handling of the out-of-bounds dummy cell $C_{\mathrm{out}}$ via always-safe, always-unsafe,
and sample-driven out-of-bounds modes. -/
inductive OutOfBoundsMode (k : ℕ) where
  | alwaysSafe : OutOfBoundsMode k
  | alwaysUnsafe : OutOfBoundsMode k
  | autoSample (oobSamples : Set (ESpace k)) : OutOfBoundsMode k

/-- Zero-step extended safe cells parametrized by `OutOfBoundsMode`. -/
def extInitSafeCells (L : ExtCellLTS k A) (γ ω : ESpace k) (φ : Set (ESpace k))
    (mode : OutOfBoundsMode k) : Set (ExtCell k) :=
  {c | match c with
    | none => match mode with
      | .alwaysSafe => True | .alwaysUnsafe => False | .autoSample s => s ⊆ φ
    | some p => p ∈ L.gridIdxSet ∧ gridCell γ ω p ⊆ φ}

theorem extInitSafeCells_def (L : ExtCellLTS k A) (γ ω : ESpace k) (φ : Set (ESpace k))
    (mode : OutOfBoundsMode k) : extInitSafeCells L γ ω φ mode =
      {c | match c with
        | none => match mode with
          | .alwaysSafe => True | .alwaysUnsafe => False | .autoSample s => s ⊆ φ
        | some p => p ∈ L.gridIdxSet ∧ gridCell γ ω p ⊆ φ} := by rfl

@[simp, grind =]
theorem mem_extInitSafeCells_iff {L : ExtCellLTS k A} {γ ω : ESpace k} {φ : Set (ESpace k)}
    {mode : OutOfBoundsMode k} {c : ExtCell k} : c ∈ extInitSafeCells L γ ω φ mode ↔
      match c with
      | none => match mode with
        | .alwaysSafe => True | .alwaysUnsafe => False | .autoSample s => s ⊆ φ
      | some p => p ∈ L.gridIdxSet ∧ gridCell γ ω p ⊆ φ := Iff.rfl

theorem extInitSafeCells_subset_cells (L : ExtCellLTS k A) (γ ω : ESpace k) (φ : Set (ESpace k))
    (mode : OutOfBoundsMode k) : extInitSafeCells L γ ω φ mode ⊆ L.cells := fun c hc ↦ by
  cases c with | none => exact L.none_mem_cells | some _ => exact hc.1

/-- Monotone controllable safety operator on `ExtCellLTS`. -/
def extSafeStepOrderHom (L : ExtCellLTS k A) (γ ω : ESpace k) (φ : Set (ESpace k))
    (mode : OutOfBoundsMode k) : Set (ExtCell k) →o Set (ExtCell k) where
  toFun X := extInitSafeCells L γ ω φ mode ∩
    {c ∈ L.cells | ∃ a : A, ∀ c' ∈ L.cells, L.step c a c' → c' ∈ X}
  monotone' _ _ hXY _ hc :=
    let ⟨a, ha⟩ := hc.2.2; ⟨hc.1, hc.2.1, a, fun c' hc' hstep ↦ hXY (ha c' hc' hstep)⟩

theorem extSafeStepOrderHom_apply (L : ExtCellLTS k A) (γ ω : ESpace k) (φ : Set (ESpace k))
    (mode : OutOfBoundsMode k) (X : Set (ExtCell k)) : extSafeStepOrderHom L γ ω φ mode X =
      extInitSafeCells L γ ω φ mode ∩
        {c ∈ L.cells | ∃ a : A, ∀ c' ∈ L.cells, L.step c a c' → c' ∈ X} := by rfl

@[simp, grind =]
theorem mem_extSafeStepOrderHom_iff {L : ExtCellLTS k A} {γ ω : ESpace k} {φ : Set (ESpace k)}
    {mode : OutOfBoundsMode k} {X : Set (ExtCell k)} {c : ExtCell k} :
    c ∈ extSafeStepOrderHom L γ ω φ mode X ↔ c ∈ extInitSafeCells L γ ω φ mode ∧ c ∈ L.cells ∧
      ∃ a : A, ∀ c' ∈ L.cells, L.step c a c' → c' ∈ X := Iff.rfl

/-- Greatest fixed point of `extSafeStepOrderHom L γ ω φ mode`. -/
def extSafeCells (L : ExtCellLTS k A) (γ ω : ESpace k) (φ : Set (ESpace k))
    (mode : OutOfBoundsMode k) : Set (ExtCell k) :=
  (extSafeStepOrderHom L γ ω φ mode).gfp

theorem extSafeCells_def (L : ExtCellLTS k A) (γ ω : ESpace k) (φ : Set (ESpace k))
    (mode : OutOfBoundsMode k) :
    extSafeCells L γ ω φ mode = (extSafeStepOrderHom L γ ω φ mode).gfp := by rfl

theorem extSafeCells_eq (L : ExtCellLTS k A) (γ ω : ESpace k) (φ : Set (ESpace k))
    (mode : OutOfBoundsMode k) : extSafeCells L γ ω φ mode = extInitSafeCells L γ ω φ mode ∩
      {c ∈ L.cells | ∃ a : A, ∀ c' ∈ L.cells, L.step c a c' → c' ∈ extSafeCells L γ ω φ mode} :=
  ((extSafeStepOrderHom L γ ω φ mode).map_gfp).symm

theorem extSafeCells_subset_initSafeCells (L : ExtCellLTS k A) (γ ω : ESpace k) (φ : Set (ESpace k))
    (mode : OutOfBoundsMode k) : extSafeCells L γ ω φ mode ⊆ extInitSafeCells L γ ω φ mode := by
  rw [extSafeCells_eq L]; exact Set.inter_subset_left

theorem subset_extSafeCells_of_postFixed (L : ExtCellLTS k A) (γ ω : ESpace k) (φ : Set (ESpace k))
    (mode : OutOfBoundsMode k) {X : Set (ExtCell k)}
    (hX : X ⊆ extSafeStepOrderHom L γ ω φ mode X) : X ⊆ extSafeCells L γ ω φ mode :=
  (extSafeStepOrderHom L γ ω φ mode).le_gfp hX

/-- Most permissive extended cell shield induced by `extSafeCells`. -/
def extMostPermissiveShield (L : ExtCellLTS k A) (γ ω : ESpace k) (φ : Set (ESpace k))
    (mode : OutOfBoundsMode k) (c : ExtCell k) : Set A :=
  {a : A | c ∈ extSafeCells L γ ω φ mode ∧
    ∀ c' ∈ L.cells, L.step c a c' → c' ∈ extSafeCells L γ ω φ mode}

theorem extMostPermissiveShield_def (L : ExtCellLTS k A) (γ ω : ESpace k) (φ : Set (ESpace k))
    (mode : OutOfBoundsMode k) (c : ExtCell k) : extMostPermissiveShield L γ ω φ mode c =
      {a : A | c ∈ extSafeCells L γ ω φ mode ∧
        ∀ c' ∈ L.cells, L.step c a c' → c' ∈ extSafeCells L γ ω φ mode} := by rfl

@[simp, grind =]
theorem mem_extMostPermissiveShield_iff {L : ExtCellLTS k A} {γ ω : ESpace k} {φ : Set (ESpace k)}
    {mode : OutOfBoundsMode k} {c : ExtCell k} {a : A} :
    a ∈ extMostPermissiveShield L γ ω φ mode c ↔ c ∈ extSafeCells L γ ω φ mode ∧
      ∀ c' ∈ L.cells, L.step c a c' → c' ∈ extSafeCells L γ ω φ mode := Iff.rfl

@[simp, grind =]
theorem extMostPermissiveShield_nonempty_iff {L : ExtCellLTS k A} {γ ω : ESpace k}
    {φ : Set (ESpace k)} {mode : OutOfBoundsMode k} {c : ExtCell k} :
    (extMostPermissiveShield L γ ω φ mode c).Nonempty ↔ c ∈ extSafeCells L γ ω φ mode := by
  refine ⟨fun ⟨_, ha⟩ ↦ ha.1, fun hc ↦ ?_⟩
  have hfp := hc; rw [extSafeCells_eq] at hfp; rcases hfp.2.2 with ⟨a, ha⟩; exact ⟨a, hc, ha⟩

/-- Auto-sampling dichotomy (safe case): `.autoSample` coincides with `.alwaysSafe` when
`oobSamples ⊆ φ`. -/
theorem extInitSafeCells_autoSample_eq_alwaysSafe (L : ExtCellLTS k A) (γ ω : ESpace k)
    (φ : Set (ESpace k)) {oobSamples : Set (ESpace k)} (hoob : oobSamples ⊆ φ) :
    extInitSafeCells L γ ω φ (.autoSample oobSamples) =
      extInitSafeCells L γ ω φ .alwaysSafe := by
  ext c; cases c <;> simp [hoob, mem_extInitSafeCells_iff (L := L)]

theorem extSafeCells_autoSample_eq_alwaysSafe (L : ExtCellLTS k A) (γ ω : ESpace k)
    (φ : Set (ESpace k)) {oobSamples : Set (ESpace k)} (hoob : oobSamples ⊆ φ) :
    extSafeCells L γ ω φ (.autoSample oobSamples) = extSafeCells L γ ω φ .alwaysSafe := by
  simp [extSafeCells_def, extSafeStepOrderHom,
    extInitSafeCells_autoSample_eq_alwaysSafe L γ ω φ hoob]

theorem extMostPermissiveShield_autoSample_eq_alwaysSafe (L : ExtCellLTS k A) (γ ω : ESpace k)
    (φ : Set (ESpace k)) {oobSamples : Set (ESpace k)} (hoob : oobSamples ⊆ φ) (c : ExtCell k) :
    extMostPermissiveShield L γ ω φ (.autoSample oobSamples) c =
      extMostPermissiveShield L γ ω φ .alwaysSafe c := by
  simp [extMostPermissiveShield_def, extSafeCells_autoSample_eq_alwaysSafe L γ ω φ hoob]

/-- Auto-sampling dichotomy (unsafe case): `.autoSample` coincides with `.alwaysUnsafe` when
some out-of-bounds sample lies outside `φ`. -/
theorem extInitSafeCells_autoSample_eq_alwaysUnsafe (L : ExtCellLTS k A) (γ ω : ESpace k)
    (φ : Set (ESpace k)) {oobSamples : Set (ESpace k)} (hoob : ∃ s ∈ oobSamples, s ∉ φ) :
    extInitSafeCells L γ ω φ (.autoSample oobSamples) =
      extInitSafeCells L γ ω φ .alwaysUnsafe := by
  have hnsub : ¬ oobSamples ⊆ φ := fun hsub ↦ let ⟨s, hs, hn⟩ := hoob; hn (hsub hs)
  ext c; cases c <;> simp [hnsub]

theorem extSafeCells_autoSample_eq_alwaysUnsafe (L : ExtCellLTS k A) (γ ω : ESpace k)
    (φ : Set (ESpace k)) {oobSamples : Set (ESpace k)} (hoob : ∃ s ∈ oobSamples, s ∉ φ) :
    extSafeCells L γ ω φ (.autoSample oobSamples) = extSafeCells L γ ω φ .alwaysUnsafe := by
  simp [extSafeCells_def, extSafeStepOrderHom,
    extInitSafeCells_autoSample_eq_alwaysUnsafe L γ ω φ hoob]

theorem extMostPermissiveShield_autoSample_eq_alwaysUnsafe (L : ExtCellLTS k A) (γ ω : ESpace k)
    (φ : Set (ESpace k)) {oobSamples : Set (ESpace k)} (hoob : ∃ s ∈ oobSamples, s ∉ φ)
    (c : ExtCell k) : extMostPermissiveShield L γ ω φ (.autoSample oobSamples) c =
      extMostPermissiveShield L γ ω φ .alwaysUnsafe c := by
  simp [extMostPermissiveShield_def, extSafeCells_autoSample_eq_alwaysUnsafe L γ ω φ hoob]

theorem none_mem_extSafeCells_alwaysSafe [Nonempty A] (L : ExtCellLTS k A) (γ ω : ESpace k)
    (φ : Set (ESpace k)) : (none : ExtCell k) ∈ extSafeCells L γ ω φ .alwaysSafe := by
  refine subset_extSafeCells_of_postFixed L γ ω φ .alwaysSafe (X := {none}) (fun c hc ↦ ?_) rfl
  rw [Set.mem_singleton_iff] at hc; subst hc; obtain ⟨a⟩ := ‹Nonempty A›
  refine ⟨trivial, L.none_mem_cells, a, fun c' _ hstep ↦ ?_⟩
  cases c' with
  | none => exact Set.mem_singleton _
  | some p => exact False.elim (L.none_step_some_false a p hstep)

theorem none_notMem_extSafeCells_alwaysUnsafe (L : ExtCellLTS k A) (γ ω : ESpace k)
    (φ : Set (ESpace k)) : (none : ExtCell k) ∉ extSafeCells L γ ω φ .alwaysUnsafe :=
  fun hmem ↦ extSafeCells_subset_initSafeCells L γ ω φ .alwaysUnsafe hmem

/-- Bounds invariance under out-of-bounds-unsafe mode (`.alwaysUnsafe`): allowed actions never reach
$C_{\mathrm{out}}$. -/
theorem not_step_none_of_mem_extMostPermissiveShield_alwaysUnsafe {L : ExtCellLTS k A}
    {γ ω : ESpace k} {φ : Set (ESpace k)} {c : ExtCell k} {a : A}
    (ha : a ∈ extMostPermissiveShield L γ ω φ .alwaysUnsafe c) : ¬ L.step c a none :=
  fun hstep ↦ none_notMem_extSafeCells_alwaysUnsafe L γ ω φ (ha.2 none L.none_mem_cells hstep)

/-- An extended-cell outcome of a strategy `ν` on `L`. -/
def ExtCellLTS.IsOutcome (L : ExtCellLTS k A) (ν : ExtCell k → Set A)
    (π : Trajectory (ExtCell k) A) : Prop :=
  ∀ i, L.step (π.state i) (π.action i) (π.state (i + 1)) ∧ π.action i ∈ ν (π.state i)

theorem ExtCellLTS.isOutcome_def (L : ExtCellLTS k A) (ν : ExtCell k → Set A)
    (π : Trajectory (ExtCell k) A) : L.IsOutcome ν π ↔
      ∀ i, L.step (π.state i) (π.action i) (π.state (i + 1)) ∧ π.action i ∈ ν (π.state i) :=
  by rfl

@[simp, grind =] theorem ExtCellLTS.isOutcome_iff {L : ExtCellLTS k A} {ν : ExtCell k → Set A}
    {π : Trajectory (ExtCell k) A} : L.IsOutcome ν π ↔
      ∀ i, L.step (π.state i) (π.action i) (π.state (i + 1)) ∧ π.action i ∈ ν (π.state i) :=
  Iff.rfl

/-- Shielded trajectories under `.alwaysUnsafe` starting in `extSafeCells` never visit `none`. -/
theorem extOutcome_state_ne_none_of_alwaysUnsafe {L : ExtCellLTS k A} {γ ω : ESpace k}
    {φ : Set (ESpace k)} {π : Trajectory (ExtCell k) A}
    (hπ : L.IsOutcome (extMostPermissiveShield L γ ω φ .alwaysUnsafe) π)
    (h0 : π.state 0 ∈ extSafeCells L γ ω φ .alwaysUnsafe) (i : ℕ) : π.state i ≠ none := by
  have hsafe : ∀ j, π.state j ∈ extSafeCells L γ ω φ .alwaysUnsafe := fun j ↦ by
    induction j with
    | zero => exact h0
    | succ j _ => exact (hπ j).2.2 (π.state (j + 1)) (L.step_mem_cells (hπ j).1) (hπ j).1
  intro heq; exact none_notMem_extSafeCells_alwaysUnsafe L γ ω φ (heq ▸ hsafe i)

theorem extSafeCells_alwaysUnsafe_subset_alwaysSafe (L : ExtCellLTS k A) (γ ω : ESpace k)
    (φ : Set (ESpace k)) :
    extSafeCells L γ ω φ .alwaysUnsafe ⊆ extSafeCells L γ ω φ .alwaysSafe := by
  refine subset_extSafeCells_of_postFixed L γ ω φ .alwaysSafe fun c hc ↦ ?_
  rw [extSafeCells_eq] at hc; rcases hc with ⟨hinit, hcells, a, ha⟩
  exact ⟨by cases c <;> simp_all, hcells, a, ha⟩

theorem extMostPermissiveShield_alwaysUnsafe_subset_alwaysSafe (L : ExtCellLTS k A) (γ ω : ESpace k)
    (φ : Set (ESpace k)) (c : ExtCell k) :
    extMostPermissiveShield L γ ω φ .alwaysUnsafe c ⊆
      extMostPermissiveShield L γ ω φ .alwaysSafe c := fun _ ha ↦
  ⟨extSafeCells_alwaysUnsafe_subset_alwaysSafe L γ ω φ ha.1,
    fun c' hc' hstep ↦ extSafeCells_alwaysUnsafe_subset_alwaysSafe L γ ω φ (ha.2 c' hc' hstep)⟩

/-- Concrete 2D witness built from `ExtCellLTS.ofConcrete` where `.alwaysSafe` is strictly
more permissive than `.alwaysUnsafe`. -/
theorem unboundedExitWitness_strictly_more_permissive :
    let γ : ESpace 2 := WithLp.toLp 2 (fun _ ↦ 1)
    let ω : ESpace 2 := 0
    let idx00 : Fin 2 → ℕ := ![0, 0]
    let gridIdxSet : Finset (Fin 2 → ℕ) := {idx00}
    let L := ExtCellLTS.ofConcrete γ ω gridIdxSet (fun _ a s' ↦
      (a = false ∧ s' = WithLp.toLp 2 ![1 / 2, 1 / 2]) ∨
        (a = true ∧ s' = WithLp.toLp 2 ![5 / 2, 1 / 2]))
    let φ : Set (ESpace 2) := {s | 0 ≤ s 0 ∧ s 0 < 1 ∧ 0 ≤ s 1 ∧ s 1 < 1}
    extSafeCells L γ ω φ .alwaysUnsafe ⊂ extSafeCells L γ ω φ .alwaysSafe ∧
      extMostPermissiveShield L γ ω φ .alwaysUnsafe (some idx00) ⊂
        extMostPermissiveShield L γ ω φ .alwaysSafe (some idx00) := by
  intro γ ω idx00 gridIdxSet L φ
  let s00 : ESpace 2 := WithLp.toLp 2 ![1 / 2, 1 / 2]
  let sOut : ESpace 2 := WithLp.toLp 2 ![5 / 2, 1 / 2]
  have hs00_cell : s00 ∈ gridCell γ ω idx00 := by
    rw [mem_gridCell_iff, Fin.forall_fin_two]; norm_num [s00, idx00, ω, γ]
  have hto_s00 : toExtCell γ ω gridIdxSet s00 = some idx00 := by
    have hidx := eq_cellIndex_of_mem_gridCell hs00_cell
    have hω00 : ∀ i : Fin 2, ω i ≤ s00 i := fun i ↦ by fin_cases i <;> norm_num [s00, ω]
    simp [toExtCell_def, hω00, hidx, gridIdxSet]
  have hto_sOut : toExtCell γ ω gridIdxSet sOut = none := by
    have hfloor : ⌊(5 / 2 : ℝ)⌋₊ = 2 := by rw [Nat.floor_eq_iff (by norm_num)]; norm_num
    have hidx : cellIndex γ ω sOut = ![2, 0] := by
      ext i; fin_cases i
      · simp [cellIndex_apply, sOut, ω, γ, hfloor]
      · simp [cellIndex_apply, sOut, ω, γ]; norm_num
    rw [toExtCell_def]; split_ifs with hcond
    · rw [hidx] at hcond
      have h0 := congrFun (Finset.mem_singleton.mp hcond.2) 0; simp [idx00] at h0
    · rfl
  have hcell00_φ : gridCell γ ω idx00 ⊆ φ := fun s hs ↦ by
    rw [mem_gridCell_iff] at hs
    have h0 := hs 0; have h1 := hs 1; norm_num [idx00, ω, γ] at h0 h1
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hstep_00_false : ∀ c', L.step (some idx00) false c' → c' = some idx00 := by
    intro c' hstep; rcases hstep with ⟨_, _, _, s', hs', rfl⟩
    rcases hs' with ⟨_, rfl⟩ | ⟨hbad, _⟩ <;> [exact hto_s00; cases hbad]
  have hstep_00_true : L.step (some idx00) true none :=
    ⟨Finset.mem_singleton_self _, s00, hs00_cell, sOut, Or.inr ⟨rfl, rfl⟩, hto_sOut.symm⟩
  have h00_safe_unsafe : some idx00 ∈ extSafeCells L γ ω φ .alwaysUnsafe := by
    refine subset_extSafeCells_of_postFixed L γ ω φ .alwaysUnsafe (X := {some idx00})
      (fun c hc ↦ ?_) rfl
    rw [Set.mem_singleton_iff] at hc; subst hc
    exact ⟨⟨Finset.mem_singleton_self _, hcell00_φ⟩, Finset.mem_singleton_self _, false,
      fun c' _ hstep ↦ Set.mem_singleton_iff.mpr (hstep_00_false c' hstep)⟩
  have h00_safe_safe := extSafeCells_alwaysUnsafe_subset_alwaysSafe L γ ω φ h00_safe_unsafe
  have hnone_safe := none_mem_extSafeCells_alwaysSafe L γ ω φ
  have hnone_notUnsafe := none_notMem_extSafeCells_alwaysUnsafe L γ ω φ
  have htrue_notUnsafe : true ∉ extMostPermissiveShield L γ ω φ .alwaysUnsafe (some idx00) :=
    fun htrue ↦ hnone_notUnsafe (htrue.2 none L.none_mem_cells hstep_00_true)
  have htrue_safe : true ∈ extMostPermissiveShield L γ ω φ .alwaysSafe (some idx00) := by
    refine ⟨h00_safe_safe, fun c' _ hstep ↦ ?_⟩
    rcases hstep with ⟨_, _, _, s', hs', rfl⟩
    rcases hs' with ⟨hbad, _⟩ | ⟨_, rfl⟩ <;> [cases hbad; exact hto_sOut.symm ▸ hnone_safe]
  exact ⟨ssubset_iff_subset_not_subset.mpr ⟨extSafeCells_alwaysUnsafe_subset_alwaysSafe L γ ω φ,
      fun hsub ↦ hnone_notUnsafe (hsub hnone_safe)⟩,
    ssubset_iff_subset_not_subset.mpr
      ⟨extMostPermissiveShield_alwaysUnsafe_subset_alwaysSafe L γ ω φ (some idx00),
        fun hsub ↦ htrue_notUnsafe (hsub htrue_safe)⟩⟩

end ExtCellLTSAPI

end UnboundedExtension

/-! ### Part 4: Omitting Redundant Variables -/

section OmittingVariables

/-- Projection onto the first `k` coordinates of `ESpace (k + m)`. -/
def projHead {k m : ℕ} (x : ESpace (k + m)) : ESpace k :=
  WithLp.toLp 2 fun i : Fin k ↦ x (Fin.castAdd m i)

theorem projHead_def {k m : ℕ} (x : ESpace (k + m)) :
    projHead x = WithLp.toLp 2 fun i : Fin k ↦ x (Fin.castAdd m i) := by rfl

@[simp, grind =] theorem projHead_apply {k m : ℕ} (x : ESpace (k + m)) (i : Fin k) :
    projHead x i = x (Fin.castAdd m i) := by rfl

/-- Embed `x : ESpace k` into `ESpace (k + m)` by defaulting omitted coordinates to `s_init`. -/
def embedWithInit {k m : ℕ} (s_init : ESpace (k + m)) (x : ESpace k) : ESpace (k + m) :=
  WithLp.toLp 2 fun i : Fin (k + m) ↦ if h : i.1 < k then x ⟨i.1, h⟩ else s_init i

theorem embedWithInit_def {k m : ℕ} (s_init : ESpace (k + m)) (x : ESpace k) :
    embedWithInit s_init x =
      WithLp.toLp 2 fun i : Fin (k + m) ↦ if h : i.1 < k then x ⟨i.1, h⟩ else s_init i := by rfl

@[simp, grind =] theorem embedWithInit_apply {k m : ℕ} (s_init : ESpace (k + m)) (x : ESpace k)
    (i : Fin (k + m)) :
    embedWithInit s_init x i = if h : i.1 < k then x ⟨i.1, h⟩ else s_init i := by rfl

theorem embedWithInit_castAdd {k m : ℕ} (s_init : ESpace (k + m)) (x : ESpace k) (i : Fin k) :
    embedWithInit s_init x (Fin.castAdd m i) = x i := by simp [i.isLt]

theorem embedWithInit_natAdd {k m : ℕ} (s_init : ESpace (k + m)) (x : ESpace k) (j : Fin m) :
    embedWithInit s_init x (Fin.natAdd k j) = s_init (Fin.natAdd k j) := by
  have hnot : ¬ (k + j.1 < k) := by omega
  simp [Fin.natAdd, hnot]

@[simp, grind =] theorem projHead_embedWithInit {k m : ℕ} (s_init : ESpace (k + m)) (x : ESpace k) :
    projHead (embedWithInit s_init x) = x := by
  ext i; exact embedWithInit_castAdd s_init x i

/-- Soundness of variable omission when safety and transitions factor through `projHead`. -/
theorem isShield_lift_of_projHead {k m : ℕ} {A : Type*} [Fintype A]
    {MFull : EMDP (k + m) A} {MProj : EMDP k A} {φProj : Set (ESpace k)}
    {φFull : Set (ESpace (k + m))} {σProj : ESpace k → Set A}
    (hφ : φFull = projHead ⁻¹' φProj ∩ MFull.states)
    (hstates : ∀ s ∈ MFull.states, projHead s ∈ MProj.states)
    (hstep : ∀ s ∈ MFull.states, ∀ a, ∀ s' ∈ MFull.states,
      0 < MFull.transitionDensity s a s' →
      0 < MProj.transitionDensity (projHead s) a (projHead s'))
    (hshield : MProj.IsShield φProj σProj) :
    MFull.IsShield φFull (fun s ↦ σProj (projHead s)) := by
  rw [EMDP.isShield_iff]; intro π hπ; rw [EMDP.isOutcome_iff, EMDP.isRun_iff] at hπ
  rw [Trajectory.isSafe_iff]; intro i
  let πProj : Trajectory (ESpace k) A := ⟨fun j ↦ projHead (π.state j), π.action⟩
  have hProjOut : MProj.IsOutcome σProj πProj := by
    rw [EMDP.isOutcome_iff, EMDP.isRun_iff]
    exact ⟨fun j ↦ ⟨hstates _ (hπ.1 j).1, hstep _ (hπ.1 j).1 _ _ (hπ.1 (j + 1)).1 (hπ.1 j).2⟩, hπ.2⟩
  rw [hφ]
  exact ⟨Trajectory.isSafe_iff.mp ((EMDP.isShield_iff.mp hshield) πProj hProjOut) i, (hπ.1 i).1⟩

theorem isShield_lift_mostPermissiveShield_of_projHead {k m : ℕ} {A : Type*} [Fintype A]
    {MFull : EMDP (k + m) A} {MProj : EMDP k A} {γ ω : ESpace k} {φProj : Set (ESpace k)}
    {φFull : Set (ESpace (k + m))}
    (hγ : ∀ i, 0 < γ i) (hω : ∀ x ∈ MProj.states, ∀ i, ω i ≤ x i)
    (hφ : φFull = projHead ⁻¹' φProj ∩ MFull.states)
    (hstates : ∀ s ∈ MFull.states, projHead s ∈ MProj.states)
    (hstep : ∀ s ∈ MFull.states, ∀ a, ∀ s' ∈ MFull.states,
      0 < MFull.transitionDensity s a s' →
      0 < MProj.transitionDensity (projHead s) a (projHead s')) :
    MFull.IsShield φFull
      (fun s ↦ inducedStrategy γ ω (mostPermissiveShield MProj γ ω φProj) (projHead s)) :=
  isShield_lift_of_projHead hφ hstates hstep
    (isShield_inducedStrategy_mostPermissiveShield MProj φProj hγ hω)

private lemma setIntegral_fin2_rect {a₀ b₀ a₁ b₁ : ℝ} (ha₀ : 0 ≤ a₀) (hab₀ : a₀ ≤ b₀) (hb₀ : b₀ ≤ 2)
    (ha₁ : 0 ≤ a₁) (hab₁ : a₁ ≤ b₁) (hb₁ : b₁ ≤ 2) (c : ℝ) :
    (∫ s' in {s : ESpace 2 | 0 ≤ s 0 ∧ s 0 ≤ 2 ∧ 0 ≤ s 1 ∧ s 1 ≤ 2},
      if a₀ ≤ s' 0 ∧ s' 0 ≤ b₀ ∧ a₁ ≤ s' 1 ∧ s' 1 ≤ b₁ then c else 0) =
      (b₀ - a₀) * (b₁ - a₁) * c := by
  classical
  let boxF : Set (ESpace 2) := (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' Set.Icc ![0, 0] ![2, 2]
  let boxS : Set (ESpace 2) := (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' Set.Icc ![a₀, a₁] ![b₀, b₁]
  have heqF : {s : ESpace 2 | 0 ≤ s 0 ∧ s 0 ≤ 2 ∧ 0 ≤ s 1 ∧ s 1 ≤ 2} = boxF := by
    ext s; simp only [boxF, Set.mem_preimage, Set.mem_Icc, Pi.le_def, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_ofPred_eq]; tauto
  have hiff : ∀ s' : ESpace 2, (a₀ ≤ s' 0 ∧ s' 0 ≤ b₀ ∧ a₁ ≤ s' 1 ∧ s' 1 ≤ b₁) ↔ s' ∈ boxS := by
    intro s'; simp only [boxS, Set.mem_preimage, Set.mem_Icc, Pi.le_def, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; tauto
  have hfn : (fun s' : ESpace 2 ↦
        if a₀ ≤ s' 0 ∧ s' 0 ≤ b₀ ∧ a₁ ≤ s' 1 ∧ s' 1 ≤ b₁ then c else 0) =
      boxS.indicator (fun _ ↦ c) := by
    ext s'; simp only [Set.indicator]
    split_ifs with h1 h2 h2 <;> [rfl; exact False.elim (h2 ((hiff s').mp h1));
      exact False.elim (h1 ((hiff s').mpr h2)); rfl]
  have hsub : boxS ⊆ boxF := fun s hs ↦ by
    simp only [boxS, boxF, Set.mem_preimage, Set.mem_Icc, Pi.le_def, Fin.forall_fin_two] at hs ⊢
    exact ⟨⟨ha₀.trans hs.1.1, ha₁.trans hs.1.2⟩, hs.2.1.trans hb₀, hs.2.2.trans hb₁⟩
  have hmeas : MeasurableSet boxS :=
    isClosed_Icc.measurableSet.preimage (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable
  have hvol : volume.real boxS = (b₀ - a₀) * (b₁ - a₁) := by
    rw [Measure.real, show volume boxS = volume (Set.Icc ![a₀, a₁] ![b₀, b₁]) from
        (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
          isClosed_Icc.measurableSet.nullMeasurableSet,
      Real.volume_Icc_pi_toReal (Fin.forall_fin_two.mpr ⟨hab₀, hab₁⟩), Fin.prod_univ_two]; simp
  rw [heqF, hfn, setIntegral_indicator hmeas, Set.inter_eq_self_of_subset_right hsub,
    setIntegral_const, smul_eq_mul, hvol]

private lemma isCompact_fin2_box (a₀ b₀ a₁ b₁ : ℝ) :
    IsCompact {s : ESpace 2 | a₀ ≤ s 0 ∧ s 0 ≤ b₀ ∧ a₁ ≤ s 1 ∧ s 1 ≤ b₁} := by
  have himg : {s : ESpace 2 | a₀ ≤ s 0 ∧ s 0 ≤ b₀ ∧ a₁ ≤ s 1 ∧ s 1 ≤ b₁} =
      (WithLp.toLp 2) '' (Set.univ.pi fun i : Fin 2 ↦ Set.Icc (![a₀, a₁] i) (![b₀, b₁] i)) := by
    ext s; constructor
    · intro hs; refine ⟨WithLp.ofLp s, fun i _ ↦ ?_, rfl⟩
      fin_cases i <;> [exact ⟨hs.1, hs.2.1⟩; exact ⟨hs.2.2.1, hs.2.2.2⟩]
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(hx 0 trivial).1, (hx 0 trivial).2, (hx 1 trivial).1, (hx 1 trivial).2⟩
  rw [himg]; exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)

private lemma isCompact_fin1_box (a b : ℝ) : IsCompact {s : ESpace 1 | a ≤ s 0 ∧ s 0 ≤ b} := by
  have himg : {s : ESpace 1 | a ≤ s 0 ∧ s 0 ≤ b} =
      (WithLp.toLp 2) '' (Set.univ.pi fun _ : Fin 1 ↦ Set.Icc a b) := by
    ext s; constructor
    · intro hs; exact ⟨WithLp.ofLp s, fun i _ ↦ (Subsingleton.elim i 0) ▸ hs, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact hx 0 trivial
  rw [himg]; exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)

/-- Default initial state used in the `1 + 1`-dimensional variable-omission counterexample. -/
noncomputable def omittedVarInit : ESpace (1 + 1) := WithLp.toLp 2 ![1 / 4, 1 / 4]

/-- Concrete `(1 + 1)`-dimensional EMDP on `[0, 2] × [0, 2]` where action `true` enters the
unsafe second-coordinate strip `[3 / 2, 2]`. -/
noncomputable def omittedVarFullEMDP : EMDP (1 + 1) Bool where
  states := {s | 0 ≤ s 0 ∧ s 0 ≤ 2 ∧ 0 ≤ s 1 ∧ s 1 ≤ 2}
  isClosed_states := by exact (isCompact_fin2_box 0 2 0 2).isClosed
  isBounded_states := by exact (isCompact_fin2_box 0 2 0 2).isBounded
  transitionDensity _ a s' :=
    if a then (if 0 ≤ s' 0 ∧ s' 0 ≤ 1 / 2 ∧ 3 / 2 ≤ s' 1 ∧ s' 1 ≤ 2 then 4 else 0)
    else (if 0 ≤ s' 0 ∧ s' 0 ≤ 1 / 2 ∧ 0 ≤ s' 1 ∧ s' 1 ≤ 1 / 2 then 4 else 0)
  transitionDensity_nonneg _ _ a _ _ := by cases a <;> · dsimp only; split_ifs <;> norm_num
  integral_transitionDensity_eq_one _ _ a := by
    cases a <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      · rw [setIntegral_fin2_rect (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- Projected `1`-dimensional EMDP obtained by marginalizing `omittedVarFullEMDP` initialized at
`omittedVarInit` over the omitted coordinate. -/
noncomputable def omittedVarProjEMDP : EMDP 1 Bool where
  states := {x | 0 ≤ x 0 ∧ x 0 ≤ 2}
  isClosed_states := by exact (isCompact_fin1_box 0 2).isClosed
  isBounded_states := by exact (isCompact_fin1_box 0 2).isBounded
  transitionDensity _ _ x' := if 0 ≤ x' 0 ∧ x' 0 ≤ 1 / 2 then 2 else 0
  transitionDensity_nonneg _ _ _ _ _ := by split_ifs <;> norm_num
  integral_transitionDensity_eq_one _ _ _ := by
    let boxF : Set (ESpace 1) := (@WithLp.ofLp 2 (Fin 1 → ℝ)) ⁻¹' Set.Icc (fun _ ↦ 0) (fun _ ↦ 2)
    let boxH : Set (ESpace 1) :=
      (@WithLp.ofLp 2 (Fin 1 → ℝ)) ⁻¹' Set.Icc (fun _ ↦ 0) (fun _ ↦ 1 / 2)
    have heqF : {x : ESpace 1 | 0 ≤ x 0 ∧ x 0 ≤ 2} = boxF := by
      ext x; simp [boxF, Set.mem_Icc, Pi.le_def, Fin.forall_fin_one]
    have hfn : (fun x' : ESpace 1 ↦ if 0 ≤ x' 0 ∧ x' 0 ≤ 1 / 2 then (2 : ℝ) else 0) =
        boxH.indicator (fun _ ↦ (2 : ℝ)) := by
      ext x'; simp [Set.indicator, boxH, Set.mem_Icc, Pi.le_def, Fin.forall_fin_one]
    have hsub : boxH ⊆ boxF := fun x hx ↦ by
      simp only [boxH, boxF, Set.mem_preimage, Set.mem_Icc, Pi.le_def, Fin.forall_fin_one] at hx ⊢
      exact ⟨hx.1, hx.2.trans (by norm_num)⟩
    have hmeas : MeasurableSet boxH :=
      isClosed_Icc.measurableSet.preimage (PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable
    have hvol : volume.real boxH = 1 / 2 := by
      rw [Measure.real,
        show volume boxH = volume (Set.Icc (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1 / 2)) from
          (PiLp.volume_preserving_ofLp (Fin 1)).measure_preimage
            isClosed_Icc.measurableSet.nullMeasurableSet,
        Real.volume_Icc_pi_toReal (fun _ ↦ by norm_num)]
      norm_num
    rw [heqF, hfn, setIntegral_indicator hmeas, Set.inter_eq_self_of_subset_right hsub,
      setIntegral_const, smul_eq_mul, hvol]; norm_num

private lemma setIntegral_Icc_four (c₀ c₁ : ℝ) (hc₀ : 0 ≤ c₀) (hc₀₁ : c₀ ≤ c₁) (hc₁ : c₁ ≤ 2)
    (hdiff : c₁ - c₀ = 1 / 2) {P Q : Prop} [Decidable P] [Decidable Q] (hP : P) (hQ : Q) :
    (∫ v' in Set.Icc (0 : ℝ) 2, if P ∧ Q ∧ c₀ ≤ v' ∧ v' ≤ c₁ then (4 : ℝ) else 0) = 2 := by
  have heqOn : Set.EqOn
      (fun v' : ℝ ↦ if P ∧ Q ∧ c₀ ≤ v' ∧ v' ≤ c₁ then (4 : ℝ) else 0)
      ((Set.Icc c₀ c₁).indicator (fun _ ↦ (4 : ℝ))) (Set.Icc (0 : ℝ) 2) := by
    intro v' _; simp only [Set.indicator_apply, Set.mem_Icc]
    split_ifs with h1 h2 h2 <;> [rfl; exact absurd ⟨h1.2.2.1, h1.2.2.2⟩ h2;
      exact absurd ⟨hP, hQ, h2.1, h2.2⟩ h1; rfl]
  rw [setIntegral_congr_fun measurableSet_Icc heqOn, setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_self_of_subset_right (Set.Icc_subset_Icc hc₀ hc₁), setIntegral_const,
    smul_eq_mul, Real.volume_real_Icc_of_le hc₀₁, hdiff]
  norm_num

/-- `omittedVarProjEMDP.transitionDensity` is the exact marginal of `omittedVarFullEMDP`
over the omitted coordinate in `[0, 2]`. -/
theorem omittedVarProjEMDP_density_eq_marginal (x x' : ESpace 1) (a : Bool) :
    omittedVarProjEMDP.transitionDensity x a x' = ∫ v' in Set.Icc (0 : ℝ) 2,
      omittedVarFullEMDP.transitionDensity (embedWithInit omittedVarInit x) a
        (WithLp.toLp 2 ![x' 0, v']) := by
  by_cases hx' : 0 ≤ x' 0 ∧ x' 0 ≤ 1 / 2
  · have hleft : omittedVarProjEMDP.transitionDensity x a x' = 2 := by
      change (if 0 ≤ x' 0 ∧ x' 0 ≤ 1 / 2 then (2 : ℝ) else 0) = 2
      rw [ite_eq_left_iff]; intro hnot; exact False.elim (hnot hx')
    rw [hleft]; cases a
    · exact (setIntegral_Icc_four 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hx'.1 hx'.2).symm
    · exact (setIntegral_Icc_four (3 / 2) 2 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hx'.1 hx'.2).symm
  · have hleft : omittedVarProjEMDP.transitionDensity x a x' = 0 := by
      change (if 0 ≤ x' 0 ∧ x' 0 ≤ 1 / 2 then (2 : ℝ) else 0) = 0
      rw [ite_eq_right_iff]; intro h; exact False.elim (hx' h)
    rw [hleft]; symm; refine setIntegral_eq_zero_of_forall_eq_zero fun v' _ ↦ ?_
    cases a
    · change (if 0 ≤ x' 0 ∧ x' 0 ≤ 1 / 2 ∧ 0 ≤ v' ∧ v' ≤ 1 / 2 then (4 : ℝ) else 0) = 0
      split_ifs with h <;> [exact absurd ⟨h.1, h.2.1⟩ hx'; rfl]
    · change (if 0 ≤ x' 0 ∧ x' 0 ≤ 1 / 2 ∧ 3 / 2 ≤ v' ∧ v' ≤ 2 then (4 : ℝ) else 0) = 0
      split_ifs with h <;> [exact absurd ⟨h.1, h.2.1⟩ hx'; rfl]

/-- Unsoundness counterexample for variable omission: omitting the second coordinate via
`embedWithInit omittedVarInit` produces a genuine 1D shield `σProj` on `omittedVarProjEMDP`
whose lifted strategy `fun s ↦ σProj (projHead s)` is not a shield on `omittedVarFullEMDP`. -/
theorem exists_counterexample_omittingVariable_unsound :
    let φFull : Set (ESpace (1 + 1)) := {s | 0 ≤ s 0 ∧ s 0 ≤ 2 ∧ 0 ≤ s 1 ∧ s 1 ≤ 1}
    let φProj : Set (ESpace 1) := {x | embedWithInit omittedVarInit x ∈ φFull}
    let ω : ESpace 1 := 0
    let γ : ESpace 1 := WithLp.toLp 2 (fun _ ↦ 1)
    let σProj : ESpace 1 → Set Bool :=
      inducedStrategy γ ω (mostPermissiveShield omittedVarProjEMDP γ ω φProj)
    omittedVarProjEMDP.IsShield φProj σProj ∧
      true ∈ σProj (projHead omittedVarInit) ∧
      ¬ omittedVarFullEMDP.IsShield φFull (fun s ↦ σProj (projHead s)) := by
  intro φFull φProj ω γ σProj
  have hγ : ∀ i : Fin 1, 0 < γ i := fun _ ↦ by norm_num [γ]
  have hω : ∀ x ∈ omittedVarProjEMDP.states, ∀ i : Fin 1, ω i ≤ x i := fun x hx i ↦ by
    rw [Subsingleton.elim i 0]; simpa [ω, omittedVarProjEMDP] using hx.1
  have hisShieldProj : omittedVarProjEMDP.IsShield φProj σProj :=
    isShield_inducedStrategy_mostPermissiveShield omittedVarProjEMDP φProj hγ hω
  have hφProj_eq : φProj = {x : ESpace 1 | 0 ≤ x 0 ∧ x 0 ≤ 2} := by
    ext x; simp only [φProj, φFull, Set.mem_ofPred_eq, embedWithInit_apply]
    have h0 : (0 : Fin 2).1 < 1 := by omega
    have h1 : ¬ ((1 : Fin 2).1 < 1) := by omega
    simp only [h0, h1, ↓reduceDIte, omittedVarInit]
    exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, by norm_num, by norm_num⟩⟩
  let C₀ : Set (ESpace 1) := gridCell γ ω ![0]
  let x₀ : ESpace 1 := WithLp.toLp 2 ![1 / 4]
  have hx₀_C₀ : x₀ ∈ C₀ := by
    rw [mem_gridCell_iff]; intro i; rw [Subsingleton.elim i 0]; norm_num [x₀, ω, γ]
  have hC₀_g : C₀ ∈ gridCells omittedVarProjEMDP.states γ ω := by
    rw [mem_gridCells_iff]
    exact ⟨⟨![0], rfl⟩, ⟨x₀, hx₀_C₀, by simp [omittedVarProjEMDP, x₀]; norm_num⟩⟩
  have hC₀_init : C₀ ∈ initSafeCells omittedVarProjEMDP.states γ ω φProj := by
    rw [mem_initSafeCells_iff]
    exact ⟨hC₀_g, fun x hx ↦ by
      rw [mem_gridCell_iff] at hx; rw [hφProj_eq]
      have h := hx 0; norm_num [ω, γ] at h; exact ⟨by linarith, by linarith⟩⟩
  have hreach_C₀ : ∀ a C', cellReachable omittedVarProjEMDP γ ω C₀ a C' → C' = C₀ := by
    intro a C' hr; rw [cellReachable_iff] at hr
    rcases hr with ⟨_, hC', s, _, x', ⟨hx'C', _⟩, hpos⟩
    have hx'0 : 0 ≤ x' 0 ∧ x' 0 ≤ 1 / 2 := by
      by_contra hnot
      have h0 : omittedVarProjEMDP.transitionDensity s a x' = 0 := by
        change (if 0 ≤ x' 0 ∧ x' 0 ≤ 1 / 2 then (2 : ℝ) else 0) = 0
        rw [ite_eq_right_iff]; intro h; exact False.elim (hnot h)
      linarith
    have hx'C₀ : x' ∈ C₀ := by
      rw [mem_gridCell_iff]; intro i; rw [Subsingleton.elim i 0]
      norm_num [ω, γ]; exact ⟨hx'0.1, by linarith [hx'0.2]⟩
    exact (eq_stateCell_of_mem_gridCells hC' hx'C').trans (eq_stateCell_of_mem_gridCell hx'C₀)
  have hC₀_safe : C₀ ∈ safeCells omittedVarProjEMDP γ ω φProj :=
    subset_safeCells_of_postFixed omittedVarProjEMDP γ ω φProj (X := {C₀}) (fun C hC ↦ by
      rw [Set.mem_singleton_iff] at hC; subst hC; rw [mem_safeStepOrderHom_iff]
      exact ⟨hC₀_init, hC₀_g, true, fun C' _ hr ↦
        Set.mem_singleton_iff.mpr (hreach_C₀ true C' hr)⟩) rfl
  have htrue_C₀ : true ∈ mostPermissiveShield omittedVarProjEMDP γ ω φProj C₀ := by
    rw [mem_mostPermissiveShield_iff]
    exact ⟨hC₀_safe, fun C' _ hr ↦ (hreach_C₀ true C' hr) ▸ hC₀_safe⟩
  have hproj_init : projHead omittedVarInit = x₀ := by
    ext i; rw [Subsingleton.elim i 0]; simp [projHead_apply, omittedVarInit, x₀]
  have htrue_init : true ∈ σProj (projHead omittedVarInit) := by
    dsimp only [σProj]
    rw [inducedStrategy_apply, hproj_init, eq_stateCell_of_mem_gridCell hx₀_C₀]; exact htrue_C₀
  refine ⟨hisShieldProj, htrue_init, fun hbad ↦ ?_⟩
  let sUnsafe : ESpace (1 + 1) := WithLp.toLp 2 ![1 / 4, 7 / 4]
  let π : Trajectory (ESpace (1 + 1)) Bool :=
    ⟨Nat.rec omittedVarInit (fun _ _ ↦ sUnsafe), fun _ ↦ true⟩
  have hrun : omittedVarFullEMDP.IsRun π := by
    rw [EMDP.isRun_iff]; intro i
    cases i <;> · simp [π, omittedVarFullEMDP, omittedVarInit, sUnsafe]; norm_num
  have hout : omittedVarFullEMDP.IsOutcome (fun s ↦ σProj (projHead s)) π := by
    rw [EMDP.isOutcome_iff]
    refine ⟨hrun, fun i ↦ ?_⟩
    have hhead : projHead (π.state i) = x₀ := by
      cases i <;> · ext j; rw [Subsingleton.elim j 0]; simp [π, omittedVarInit, sUnsafe, x₀]
    dsimp only [σProj]
    rw [inducedStrategy_apply, hhead, eq_stateCell_of_mem_gridCell hx₀_C₀]; exact htrue_C₀
  have hsafe1 := Trajectory.isSafe_iff.mp ((EMDP.isShield_iff.mp hbad) π hout) 1
  have hs1 : π.state 1 = sUnsafe := rfl
  rw [hs1] at hsafe1; simp only [φFull, Set.mem_ofPred_eq, sUnsafe] at hsafe1; norm_num at hsafe1

end OmittingVariables

/-! ### Part 5: State-Space Transformations and Mechanical-Energy Coordinates -/

section StateSpaceTransformations

/-- Bijective state-space transformation between `S ⊆ ESpace k` and `S' ⊆ ESpace k'`. -/
structure StateSpaceTransform {k k' : ℕ} (S : Set (ESpace k)) (S' : Set (ESpace k')) where
  /-- Forward transformation map from `ESpace k` to `ESpace k'`. -/
  toFun : ESpace k → ESpace k'
  /-- Inverse transformation map from `ESpace k'` to `ESpace k`. -/
  invFun : ESpace k' → ESpace k
  bijOn : Set.BijOn toFun S S'
  leftInvOn : Set.LeftInvOn invFun toFun S
  rightInvOn : Set.RightInvOn invFun toFun S'

section TransformAPI
variable {k k' : ℕ} {S : Set (ESpace k)} {S' : Set (ESpace k')}

theorem StateSpaceTransform.mapsTo_toFun (tr : StateSpaceTransform S S') :
    Set.MapsTo tr.toFun S S' := tr.bijOn.mapsTo

theorem StateSpaceTransform.mapsTo_invFun (tr : StateSpaceTransform S S') :
    Set.MapsTo tr.invFun S' S := fun _ hy ↦ by
  rcases tr.bijOn.surjOn hy with ⟨x, hx, rfl⟩; rwa [tr.leftInvOn hx]

theorem StateSpaceTransform.image_toFun (tr : StateSpaceTransform S S') :
    tr.toFun '' S = S' := tr.bijOn.image_eq

/-- Positive-density transition relation pulled back to `S'` via `tr.invFun`. -/
def transformedPosStep {A : Type*} [Fintype A] (M : EMDP k A) {S' : Set (ESpace k')}
    (tr : StateSpaceTransform M.states S') (s₀' : ESpace k') (a : A) (s₁' : ESpace k') : Prop :=
  s₀' ∈ S' ∧ s₁' ∈ S' ∧ 0 < M.transitionDensity (tr.invFun s₀') a (tr.invFun s₁')

theorem transformedPosStep_def {A : Type*} [Fintype A] (M : EMDP k A) {S' : Set (ESpace k')}
    (tr : StateSpaceTransform M.states S') (s₀' : ESpace k') (a : A) (s₁' : ESpace k') :
    transformedPosStep M tr s₀' a s₁' ↔
      s₀' ∈ S' ∧ s₁' ∈ S' ∧ 0 < M.transitionDensity (tr.invFun s₀') a (tr.invFun s₁') := by rfl

@[grind =]
theorem transformedPosStep_iff {A : Type*} [Fintype A] {M : EMDP k A} {S' : Set (ESpace k')}
    {tr : StateSpaceTransform M.states S'} {s₀' : ESpace k'} {a : A} {s₁' : ESpace k'} :
    transformedPosStep M tr s₀' a s₁' ↔
      s₀' ∈ S' ∧ s₁' ∈ S' ∧ 0 < M.transitionDensity (tr.invFun s₀') a (tr.invFun s₁') := Iff.rfl

/-- Commutative-diagram square for state-space transformations. -/
theorem transformedPosStep_commSquare {A : Type*} [Fintype A] (M : EMDP k A)
    {S' : Set (ESpace k')} (tr : StateSpaceTransform M.states S') {s₀' : ESpace k'}
    (hs₀' : s₀' ∈ S') (a : A) {s₁ : ESpace k} (hs₁ : s₁ ∈ M.states) :
    transformedPosStep M tr s₀' a (tr.toFun s₁) ↔
      0 < M.transitionDensity (tr.invFun s₀') a s₁ := by
  simp only [transformedPosStep_iff (M := M), tr.leftInvOn hs₁, tr.mapsTo_toFun hs₁, hs₀', true_and]

/-- Pullback of a shield `σ'` on a transformed EMDP `M'` back to `M` along `tr.toFun`. -/
theorem isShield_pullback_of_stateSpaceTransform {A : Type*} [Fintype A]
    {M : EMDP k A} {M' : EMDP k' A} {S' : Set (ESpace k')}
    (tr : StateSpaceTransform M.states S') (hM' : M'.states = S')
    (hstep : ∀ s₀' ∈ S', ∀ a, ∀ s₁' ∈ S',
      transformedPosStep M tr s₀' a s₁' → 0 < M'.transitionDensity s₀' a s₁')
    {φ : Set (ESpace k)} (hφ : φ ⊆ M.states) {σ' : ESpace k' → Set A}
    (hshield : M'.IsShield (tr.toFun '' φ) σ') : M.IsShield φ (fun s ↦ σ' (tr.toFun s)) := by
  rw [EMDP.isShield_iff]; intro π hπ; rw [EMDP.isOutcome_iff, EMDP.isRun_iff] at hπ
  rw [Trajectory.isSafe_iff]; intro i
  let π' : Trajectory (ESpace k') A := ⟨fun j ↦ tr.toFun (π.state j), π.action⟩
  have hrun' : M'.IsRun π' := by
    rw [EMDP.isRun_iff]; intro j
    have hsj := (hπ.1 j).1; have hsj1 := (hπ.1 (j + 1)).1
    have hsj' := tr.mapsTo_toFun hsj; have hsj1' := tr.mapsTo_toFun hsj1
    refine ⟨hM'.symm ▸ hsj',
      hstep _ hsj' _ _ hsj1' (transformedPosStep_iff.mpr ⟨hsj', hsj1', ?_⟩)⟩
    simpa only [π', tr.leftInvOn hsj, tr.leftInvOn hsj1] using (hπ.1 j).2
  have hout' : M'.IsOutcome σ' π' := by
    rw [EMDP.isOutcome_iff]; exact ⟨hrun', fun j ↦ hπ.2 j⟩
  rcases Trajectory.isSafe_iff.mp ((EMDP.isShield_iff.mp hshield) π' hout') i with ⟨x, hxφ, hxEq⟩
  exact (tr.bijOn.injOn (hφ hxφ) (hπ.1 i).1 hxEq) ▸ hxφ

/-- Pulling back a `mostPermissiveShield` synthesized on `M'` yields a shield on `M`. -/
theorem isShield_pullback_mostPermissiveShield {A : Type*} [Fintype A]
    {M : EMDP k A} {M' : EMDP k' A} {S' : Set (ESpace k')}
    (tr : StateSpaceTransform M.states S') (hM' : M'.states = S')
    (hstep : ∀ s₀' ∈ S', ∀ a, ∀ s₁' ∈ S',
      transformedPosStep M tr s₀' a s₁' → 0 < M'.transitionDensity s₀' a s₁')
    {γ' ω' : ESpace k'} (hγ' : ∀ i, 0 < γ' i) (hω' : ∀ s' ∈ M'.states, ∀ i, ω' i ≤ s' i)
    {φ : Set (ESpace k)} (hφ : φ ⊆ M.states) :
    M.IsShield φ (fun s ↦ inducedStrategy γ' ω'
      (mostPermissiveShield M' γ' ω' (tr.toFun '' φ)) (tr.toFun s)) :=
  isShield_pullback_of_stateSpaceTransform tr hM' hstep hφ
    (isShield_inducedStrategy_mostPermissiveShield M' (tr.toFun '' φ) hγ' hω')

end TransformAPI

section BouncingBallEnergy

/-- Standard gravitational acceleration constant `9.81` used in the bouncing ball energy map. -/
noncomputable abbrev bouncingBallGravity : ℝ := 981 / 100

/-- Mechanical-energy coordinate transformation $(p, v) \mapsto (g p + \tfrac{1}{2} v^2, v)$. -/
noncomputable def bouncingBallEnergyMap (g : ℝ) (x : ESpace 2) : ESpace 2 :=
  WithLp.toLp 2 ![g * x 0 + (1 / 2) * (x 1) ^ 2, x 1]

theorem bouncingBallEnergyMap_def (g : ℝ) (x : ESpace 2) :
    bouncingBallEnergyMap g x = WithLp.toLp 2 ![g * x 0 + (1 / 2) * (x 1) ^ 2, x 1] := by rfl

@[simp, grind =] theorem bouncingBallEnergyMap_apply_zero (g : ℝ) (x : ESpace 2) :
    bouncingBallEnergyMap g x 0 = g * x 0 + (1 / 2) * (x 1) ^ 2 := by rfl

@[simp, grind =] theorem bouncingBallEnergyMap_apply_one (g : ℝ) (x : ESpace 2) :
    bouncingBallEnergyMap g x 1 = x 1 := by rfl

/-- Inverse mechanical-energy transformation $(e, v) \mapsto ((e - \tfrac{1}{2} v^2) / g, v)$. -/
noncomputable def bouncingBallEnergyInv (g : ℝ) (y : ESpace 2) : ESpace 2 :=
  WithLp.toLp 2 ![(y 0 - (1 / 2) * (y 1) ^ 2) / g, y 1]

theorem bouncingBallEnergyInv_def (g : ℝ) (y : ESpace 2) :
    bouncingBallEnergyInv g y = WithLp.toLp 2 ![(y 0 - (1 / 2) * (y 1) ^ 2) / g, y 1] := by rfl

@[simp, grind =] theorem bouncingBallEnergyInv_apply_zero (g : ℝ) (y : ESpace 2) :
    bouncingBallEnergyInv g y 0 = (y 0 - (1 / 2) * (y 1) ^ 2) / g := by rfl

@[simp, grind =] theorem bouncingBallEnergyInv_apply_one (g : ℝ) (y : ESpace 2) :
    bouncingBallEnergyInv g y 1 = y 1 := by rfl

@[simp, grind =]
theorem bouncingBallEnergyInv_bouncingBallEnergyMap {g : ℝ} (hg : g ≠ 0) (x : ESpace 2) :
    bouncingBallEnergyInv g (bouncingBallEnergyMap g x) = x := by
  ext i; fin_cases i
  · change (g * x 0 + 1 / 2 * x 1 ^ 2 - 1 / 2 * x 1 ^ 2) / g = x 0
    rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hg]
  · rfl

@[simp, grind =]
theorem bouncingBallEnergyMap_bouncingBallEnergyInv {g : ℝ} (hg : g ≠ 0) (y : ESpace 2) :
    bouncingBallEnergyMap g (bouncingBallEnergyInv g y) = y := by
  ext i; fin_cases i
  · change g * ((y 0 - 1 / 2 * y 1 ^ 2) / g) + 1 / 2 * y 1 ^ 2 = y 0
    rw [mul_div_cancel₀ _ hg, sub_add_cancel]
  · rfl

theorem continuous_bouncingBallEnergyMap (g : ℝ) : Continuous (bouncingBallEnergyMap g) := by
  have hof : Continuous (@WithLp.ofLp 2 (Fin 2 → ℝ)) := PiLp.continuous_ofLp 2 _
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · change Continuous fun x : ESpace 2 ↦ g * x 0 + 1 / 2 * x 1 ^ 2
    exact (continuous_const.mul ((continuous_apply 0).comp hof)).add
      (continuous_const.mul (((continuous_apply 1).comp hof).pow 2))
  · change Continuous fun x : ESpace 2 ↦ x 1; exact (continuous_apply 1).comp hof

theorem continuous_bouncingBallEnergyInv (g : ℝ) : Continuous (bouncingBallEnergyInv g) := by
  have hof : Continuous (@WithLp.ofLp 2 (Fin 2 → ℝ)) := PiLp.continuous_ofLp 2 _
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · change Continuous fun y : ESpace 2 ↦ (y 0 - 1 / 2 * y 1 ^ 2) / g
    exact (((continuous_apply 0).comp hof).sub
      (continuous_const.mul (((continuous_apply 1).comp hof).pow 2))).div_const g
  · change Continuous fun y : ESpace 2 ↦ y 1; exact (continuous_apply 1).comp hof

/-- Homeomorphism `ESpace 2 ≃ₜ ESpace 2` realizing the mechanical-energy transformation. -/
noncomputable def bouncingBallEnergyHomeomorph (g : ℝ) (hg : g ≠ 0) : ESpace 2 ≃ₜ ESpace 2 where
  toFun := bouncingBallEnergyMap g
  invFun := bouncingBallEnergyInv g
  left_inv := bouncingBallEnergyInv_bouncingBallEnergyMap hg
  right_inv := bouncingBallEnergyMap_bouncingBallEnergyInv hg
  continuous_toFun := continuous_bouncingBallEnergyMap g
  continuous_invFun := continuous_bouncingBallEnergyInv g

@[simp, grind =] theorem bouncingBallEnergyHomeomorph_apply (g : ℝ) (hg : g ≠ 0) (x : ESpace 2) :
    bouncingBallEnergyHomeomorph g hg x = bouncingBallEnergyMap g x := by rfl

@[simp, grind =]
theorem bouncingBallEnergyHomeomorph_symm_apply (g : ℝ) (hg : g ≠ 0) (y : ESpace 2) :
    (bouncingBallEnergyHomeomorph g hg).symm y = bouncingBallEnergyInv g y := by rfl

/-- `StateSpaceTransform` induced by `bouncingBallEnergyMap g` on any `S : Set (ESpace 2)`. -/
noncomputable def bouncingBallEnergyTransform (g : ℝ) (hg : g ≠ 0) (S : Set (ESpace 2)) :
    StateSpaceTransform S (bouncingBallEnergyMap g '' S) where
  toFun := bouncingBallEnergyMap g
  invFun := bouncingBallEnergyInv g
  bijOn := ⟨fun _ hx ↦ ⟨_, hx, rfl⟩, (bouncingBallEnergyHomeomorph g hg).injective.injOn,
    fun _ ⟨x, hx, hxEq⟩ ↦ ⟨x, hx, hxEq⟩⟩
  leftInvOn x _ := bouncingBallEnergyInv_bouncingBallEnergyMap hg x
  rightInvOn y _ := bouncingBallEnergyMap_bouncingBallEnergyInv hg y

theorem isClosed_bouncingBallEnergyMap_image (g : ℝ) {S : Set (ESpace 2)}
    (hclosed : IsClosed S) (hbounded : Bornology.IsBounded S) :
    IsClosed (bouncingBallEnergyMap g '' S) :=
  ((Metric.isCompact_of_isClosed_isBounded hclosed hbounded).image
    (continuous_bouncingBallEnergyMap g)).isClosed

theorem isBounded_bouncingBallEnergyMap_image (g : ℝ) {S : Set (ESpace 2)}
    (hclosed : IsClosed S) (hbounded : Bornology.IsBounded S) :
    Bornology.IsBounded (bouncingBallEnergyMap g '' S) :=
  ((Metric.isCompact_of_isClosed_isBounded hclosed hbounded).image
    (continuous_bouncingBallEnergyMap g)).isBounded

private noncomputable def eSpace2ProdEquiv : ESpace 2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma measurePreserving_eSpace2ProdEquiv :
    MeasurePreserving eSpace2ProdEquiv volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private lemma measurePreserving_shear :
    MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 + (1 / 2) * p.2 ^ 2, p.2)) volume volume := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ (p.1 + (1 / 2) * p.2 ^ 2, p.2)) := by fun_prop
  refine ⟨hmeas, ?_⟩; ext A hA; rw [Measure.map_apply hmeas hA]
  change (volume.prod volume) _ = (volume.prod volume) A
  rw [Measure.prod_apply_symm (hmeas hA), Measure.prod_apply_symm hA]
  exact lintegral_congr_ae (Filter.Eventually.of_forall fun v ↦
    (measurePreserving_add_right (volume : Measure ℝ) ((1 / 2) * v ^ 2)).measure_preimage
      ((measurable_prodMk_right hA).nullMeasurableSet))

private lemma map_scale_volume {g : ℝ} (hg : g ≠ 0) :
    Measure.map (Prod.map (g * ·) id) (volume : Measure (ℝ × ℝ)) =
      ENNReal.ofReal |g|⁻¹ • volume := by
  have hmp1 : MeasurePreserving (g • ·) (volume : Measure ℝ) (ENNReal.ofReal |g|⁻¹ • volume) :=
    ⟨measurable_const_smul g, by simpa using Measure.map_addHaar_smul (volume : Measure ℝ) hg⟩
  have hprod := hmp1.prod (MeasurePreserving.id (volume : Measure ℝ))
  change Measure.map (Prod.map (g * ·) id) (volume.prod volume) =
    ENNReal.ofReal |g|⁻¹ • (volume.prod volume)
  rw [show (g • · : ℝ → ℝ) = (g * ·) from rfl] at hprod
  rw [hprod.map_eq, Measure.prod_smul_left]

private lemma map_bouncingBallEnergyMap_volume {g : ℝ} (hg : g ≠ 0) :
    Measure.map (bouncingBallEnergyMap g) (volume : Measure (ESpace 2)) =
      ENNReal.ofReal |g|⁻¹ • volume := by
  let scale : ℝ × ℝ → ℝ × ℝ := Prod.map (g * ·) id
  let shear : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 + (1 / 2) * p.2 ^ 2, p.2)
  have hcomp : bouncingBallEnergyMap g =
      eSpace2ProdEquiv.symm ∘ shear ∘ scale ∘ eSpace2ProdEquiv := by
    ext x i; fin_cases i <;> simp [eSpace2ProdEquiv, shear, scale, bouncingBallEnergyMap]
  have hms : Measurable scale := by fun_prop
  have hmsh : Measurable shear := measurePreserving_shear.measurable
  have hmaps : Measure.map eSpace2ProdEquiv.symm
      (Measure.map shear (Measure.map scale (Measure.map eSpace2ProdEquiv volume))) =
      Measure.map (bouncingBallEnergyMap g) (volume : Measure (ESpace 2)) := by
    rw [hcomp, Measure.map_map hms eSpace2ProdEquiv.measurable,
      Measure.map_map hmsh (hms.comp eSpace2ProdEquiv.measurable),
      Measure.map_map eSpace2ProdEquiv.symm.measurable
        (hmsh.comp (hms.comp eSpace2ProdEquiv.measurable))]
  rw [← hmaps, measurePreserving_eSpace2ProdEquiv.map_eq, map_scale_volume hg, Measure.map_smul,
    measurePreserving_shear.map_eq, Measure.map_smul,
    measurePreserving_eSpace2ProdEquiv.symm.map_eq]
  · exact eSpace2ProdEquiv.symm.measurable.aemeasurable
  · exact hmsh.aemeasurable

/-- Lebesgue integral change-of-variables for the mechanical-energy transformation:
$\int_{y \in f(S)} |g|^{-1} h(f^{-1}(y)) \, dy = \int_{x \in S} h(x) \, dx$ for measurable `S`. -/
theorem setIntegral_bouncingBallEnergyMap {g : ℝ} (hg : g ≠ 0) {S : Set (ESpace 2)}
    (hS : MeasurableSet S) (h : ESpace 2 → ℝ) :
    (∫ y in bouncingBallEnergyMap g '' S, |g|⁻¹ * h (bouncingBallEnergyInv g y)) =
      ∫ x in S, h x := by
  classical
  let e : ESpace 2 ≃ᵐ ESpace 2 := (bouncingBallEnergyHomeomorph g hg).toMeasurableEquiv
  let G : ESpace 2 → ℝ :=
    (bouncingBallEnergyMap g '' S).indicator (fun y ↦ h (bouncingBallEnergyInv g y))
  have himgMeas : MeasurableSet (bouncingBallEnergyMap g '' S) :=
    e.measurableEmbedding.measurableSet_image.mpr hS
  have hGcomp : G ∘ e = S.indicator h := by
    ext x; simp only [Function.comp_apply, G, Set.indicator]
    change (if bouncingBallEnergyMap g x ∈ bouncingBallEnergyMap g '' S
      then h (bouncingBallEnergyInv g (bouncingBallEnergyMap g x)) else 0) =
      if x ∈ S then h x else 0
    by_cases hx : x ∈ S
    · have hfx : bouncingBallEnergyMap g x ∈ bouncingBallEnergyMap g '' S := ⟨x, hx, rfl⟩
      simp [hx, hfx, bouncingBallEnergyInv_bouncingBallEnergyMap hg x]
    · have hfx : bouncingBallEnergyMap g x ∉ bouncingBallEnergyMap g '' S :=
        fun ⟨_, hx', hxEq⟩ ↦ hx ((bouncingBallEnergyHomeomorph g hg).injective hxEq ▸ hx')
      simp [hx, hfx]
  have hscale_G : (bouncingBallEnergyMap g '' S).indicator
      (fun y ↦ |g|⁻¹ * h (bouncingBallEnergyInv g y)) = fun y ↦ |g|⁻¹ * G y := by
    ext y; simp [G, Set.indicator]
  rw [← integral_indicator himgMeas, hscale_G, ← integral_indicator hS]
  have hmap : Measure.map e (volume : Measure (ESpace 2)) = ENNReal.ofReal |g|⁻¹ • volume :=
    map_bouncingBallEnergyMap_volume hg
  have hc_pos : (0 : ℝ) < |g|⁻¹ := inv_pos.mpr (abs_pos.mpr hg)
  calc
    ∫ y, |g|⁻¹ * G y ∂volume = |g|⁻¹ * ∫ y, G y ∂volume := integral_const_mul _ _
    _ = ∫ y, G y ∂(ENNReal.ofReal |g|⁻¹ • volume) := by
          rw [integral_smul_measure, ENNReal.toReal_ofReal hc_pos.le, smul_eq_mul]
    _ = ∫ y, G y ∂(Measure.map e volume) := by rw [hmap]
    _ = ∫ x, G (e x) ∂volume := e.measurableEmbedding.integral_map _
    _ = ∫ x, S.indicator h x ∂volume := by simp only [← hGcomp, Function.comp_apply]

/-- Pushforward of a 2D EMDP `M` along `bouncingBallEnergyMap g` (`g ≠ 0`), yielding a genuine
`EMDP 2 A` on `bouncingBallEnergyMap g '' M.states`. -/
noncomputable def EMDP.mapBouncingBallEnergy {A : Type*} [Fintype A] (M : EMDP 2 A) (g : ℝ)
    (hg : g ≠ 0) : EMDP 2 A where
  states := bouncingBallEnergyMap g '' M.states
  isClosed_states := isClosed_bouncingBallEnergyMap_image g M.isClosed_states M.isBounded_states
  isBounded_states := isBounded_bouncingBallEnergyMap_image g M.isClosed_states M.isBounded_states
  transitionDensity s₀' a s₁' :=
    |g|⁻¹ * M.transitionDensity (bouncingBallEnergyInv g s₀') a (bouncingBallEnergyInv g s₁')
  transitionDensity_nonneg s₀' hs₀' a s₁' hs₁' := by
    rcases hs₀' with ⟨x₀, hx₀, rfl⟩; rcases hs₁' with ⟨x₁, hx₁, rfl⟩
    rw [bouncingBallEnergyInv_bouncingBallEnergyMap hg x₀,
      bouncingBallEnergyInv_bouncingBallEnergyMap hg x₁]
    exact mul_nonneg (inv_nonneg.mpr (abs_nonneg g)) (M.transitionDensity_nonneg hx₀ a hx₁)
  integral_transitionDensity_eq_one s₀' hs₀' a := by
    rcases hs₀' with ⟨x₀, hx₀, rfl⟩
    rw [setIntegral_bouncingBallEnergyMap hg M.measurableSet_states,
      bouncingBallEnergyInv_bouncingBallEnergyMap hg x₀]
    exact M.integral_transitionDensity_eq_one hx₀ a

@[simp, grind =] theorem EMDP.mapBouncingBallEnergy_states {A : Type*} [Fintype A] (M : EMDP 2 A)
    (g : ℝ) (hg : g ≠ 0) :
    (M.mapBouncingBallEnergy g hg).states = bouncingBallEnergyMap g '' M.states := by rfl

@[simp, grind =]
theorem EMDP.mapBouncingBallEnergy_transitionDensity {A : Type*} [Fintype A] (M : EMDP 2 A)
    (g : ℝ) (hg : g ≠ 0) (s₀' : ESpace 2) (a : A) (s₁' : ESpace 2) :
    (M.mapBouncingBallEnergy g hg).transitionDensity s₀' a s₁' = |g|⁻¹ *
      M.transitionDensity (bouncingBallEnergyInv g s₀') a (bouncingBallEnergyInv g s₁') :=
  by rfl

/-- Synthesizing `mostPermissiveShield` on `M.mapBouncingBallEnergy g hg` and pulling back along
`bouncingBallEnergyMap g` yields a genuine `EMDP.IsShield` on `M`. -/
theorem isShield_pullback_mapBouncingBallEnergy_mostPermissiveShield {A : Type*} [Fintype A]
    (M : EMDP 2 A) {g : ℝ} (hg : g ≠ 0) {γ' ω' : ESpace 2} (hγ' : ∀ i, 0 < γ' i)
    (hω' : ∀ s' ∈ bouncingBallEnergyMap g '' M.states, ∀ i, ω' i ≤ s' i)
    {φ : Set (ESpace 2)} (hφ : φ ⊆ M.states) :
    M.IsShield φ (fun s ↦ inducedStrategy γ' ω' (mostPermissiveShield
      (M.mapBouncingBallEnergy g hg) γ' ω' (bouncingBallEnergyMap g '' φ))
      (bouncingBallEnergyMap g s)) :=
  isShield_pullback_mostPermissiveShield (bouncingBallEnergyTransform g hg M.states) rfl
    (fun _ _ _ _ _ hpos ↦ mul_pos (inv_pos.mpr (abs_pos.mpr hg)) hpos.2.2) hγ' hω' hφ

/-- Non-degenerate 2D continuous EMDP witness applying `EMDP.mapBouncingBallEnergy` with
`bouncingBallGravity` (`9.81`) to `twoDimShieldExample`. -/
theorem bouncingBallEnergy_twoDim_witness :
    let M := twoDimShieldExample
    let g := bouncingBallGravity
    let hg : g ≠ 0 := by norm_num [g, bouncingBallGravity]
    let M' := M.mapBouncingBallEnergy g hg
    let φ : Set (ESpace 2) := {s | 0 ≤ s 0 ∧ s 0 ≤ 1 ∧ 0 ≤ s 1 ∧ s 1 ≤ 1}
    let γ' : ESpace 2 := WithLp.toLp 2 ![25, 2]
    let ω' : ESpace 2 := WithLp.toLp 2 ![0, 0]
    (∀ s' ∈ M'.states, ∀ i : Fin 2, ω' i ≤ s' i) ∧
      M.IsShield φ (fun s ↦ inducedStrategy γ' ω'
        (mostPermissiveShield M' γ' ω' (bouncingBallEnergyMap g '' φ))
        (bouncingBallEnergyMap g s)) := by
  intro M g hg M' φ γ' ω'
  have hγ' : ∀ i : Fin 2, 0 < γ' i := fun i ↦ by fin_cases i <;> norm_num [γ']
  have hω' : ∀ s' ∈ M'.states, ∀ i : Fin 2, ω' i ≤ s' i := by
    intro s' hs' i
    rw [EMDP.mapBouncingBallEnergy_states] at hs'
    rcases hs' with ⟨x, hx, rfl⟩
    rw [twoDimShieldExample_states] at hx
    fin_cases i
    · have h1 : 0 ≤ g * x 0 := mul_nonneg (by norm_num [g, bouncingBallGravity]) hx.1
      have h2 : 0 ≤ (1 / 2 : ℝ) * x 1 ^ 2 := by positivity
      exact add_nonneg h1 h2
    · exact hx.2.2.1
  exact ⟨hω', isShield_pullback_mapBouncingBallEnergy_mostPermissiveShield M hg hγ' hω'
    fun s hs ↦ by
      rw [twoDimShieldExample_states]
      exact ⟨hs.1, by linarith [hs.2.1], hs.2.2.1, by linarith [hs.2.2.2]⟩⟩

end BouncingBallEnergy

end StateSpaceTransformations

attribute [nolint defsWithUnderscore]
  sampleStep cellSamplePoint cellSamples sampledInitSafeCells IsCellUniformOnGrid
  IsNumericallySoundSim simCellReachable simSafeStepOrderHom simSafeCells simMostPermissiveShield
  ExtCell ExtCellLTS.gridIdxSet ExtCellLTS.edges ExtCellLTS.step ExtCellLTS.cells toExtCell
  ExtCellLTS.ofConcrete extInitSafeCells extSafeStepOrderHom extSafeCells extMostPermissiveShield
  ExtCellLTS.IsOutcome projHead embedWithInit omittedVarInit omittedVarFullEMDP omittedVarProjEMDP
  StateSpaceTransform.toFun StateSpaceTransform.invFun transformedPosStep bouncingBallGravity
  bouncingBallEnergyMap bouncingBallEnergyInv bouncingBallEnergyHomeomorph
  bouncingBallEnergyTransform EMDP.mapBouncingBallEnergy

end Papers.arxiv_2508_16345
