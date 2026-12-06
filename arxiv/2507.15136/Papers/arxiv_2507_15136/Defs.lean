module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles D. Coleman, "Total Loss Functions
   for Measuring the Accuracy of Nonnegative Cross-Sectional Predictions", arXiv:2507.15136
   (v1), https://arxiv.org/abs/2507.15136v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Complex.OrderedRoots
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

/-!
# Individual and Total Loss Functions: Assumptions and Definitions

This module formalizes Sections 2 and 3 (Assumptions 1–6 and Definitions 1–5) of
Charles D. Coleman, *Total Loss Functions for Measuring the Accuracy of Nonnegative
Cross-Sectional Predictions* (`arXiv:2507.15136v1`).

## Main declarations

* `HasUnrestrictedDomain`, `IsBoundedLossOn`, `IsBoundedImpartialLossOn`,
  `IsMonotoneIndividualLossOn`, `IsImpartialLoss`: Assumptions 1–4 on individual loss functions.
* `IsAnonymousTotalLoss`, `IsStrictMonoTotalLossOn`, `IsStrictMonoTotalLoss`,
  `IsAllCoordStrictMonoTotalLossOn`: Assumptions 5–6 on total loss aggregation functions.
* `arithmeticTotalLoss`, `multiplicativeTotalLoss`, `maxTotalLoss`, `quantileIndex`,
  `quantileTotalLoss`, `lTypeTotalLoss`, `lTypeTotalLossDesc`, `IsLTypeCoeffs`,
  `IsLPlusCoeffs`: Definitions 1–5 of total loss functions.

## Source correspondence

* Section 2, Assumption 1 (`HasUnrestrictedDomain`), Assumption 2 (`IsBoundedLossOn`,
  `IsBoundedImpartialLossOn`), Assumption 3 (`IsMonotoneIndividualLossOn`), Assumption 4
  (`IsImpartialLoss`) in `Total_Loss_Functions.tex`.
* Section 3, Assumption 5 (`IsAnonymousTotalLoss`), Assumption 6 (`IsStrictMonoTotalLossOn`,
  `IsStrictMonoTotalLoss`, `IsAllCoordStrictMonoTotalLossOn`), Definition 1
  (`arithmeticTotalLoss`), Definition 2 (`multiplicativeTotalLoss`), Definition 3
  (`quantileTotalLoss`, `maxTotalLoss`), Definition 4 (`lTypeTotalLoss`, `lTypeTotalLossDesc`,
  `IsLTypeCoeffs`), Definition 5 (`IsLPlusCoeffs`) in
  `Total_Loss_Functions.tex`.

## Formalization Notes

* In Section 3, Assumption 6 (line 65 of `Total_Loss_Functions.tex`), the source prints
  $L(P'_j, A_j) > L(P_j, A_j)$ for all $j \ne i$ rather than $\ge$; Lemma 1 and Corollary 1
  explicitly hold all $j \ne i$ equal while increasing a single coordinate, so
  `IsStrictMonoTotalLossOn` encodes the intended coordinatewise strict monotonicity while
  `IsAllCoordStrictMonoTotalLossOn` records the literal printed condition.
-/

public section

namespace Papers.arxiv_2507_15136

/-! ### Section 2: Individual Loss Function Assumptions -/

/-- **Assumption 1 (unrestricted domain)**: for every unit `i`, every real prediction `P`, and
every actual value `A` in the domain of interest `D`, the individual loss `Lᵢ i P A` is defined
as a real number (in particular at `P = A`). -/
@[nolint defsWithUnderscore]
def HasUnrestrictedDomain {n : ℕ} (D : Set ℝ) (Lᵢ : Fin n → ℝ → ℝ → ℝ) : Prop :=
  ∀ i : Fin n, ∀ P A : ℝ, A ∈ D → ∃ y : ℝ, Lᵢ i P A = y

theorem hasUnrestrictedDomain_def {n : ℕ} (D : Set ℝ) (Lᵢ : Fin n → ℝ → ℝ → ℝ) :
    HasUnrestrictedDomain D Lᵢ = ∀ i : Fin n, ∀ P A : ℝ, A ∈ D → ∃ y : ℝ, Lᵢ i P A = y := by
  rfl

@[simp]
theorem hasUnrestrictedDomain_iff {n : ℕ} (D : Set ℝ) (Lᵢ : Fin n → ℝ → ℝ → ℝ) :
    HasUnrestrictedDomain D Lᵢ ↔ True := by
  exact ⟨fun _ ↦ trivial, fun _ i P A _ ↦ ⟨Lᵢ i P A, rfl⟩⟩

/-- **Assumption 2 (boundedness)** for indexed individual losses: `0 < Lᵢ i P A` for all units `i`,
real predictions `P`, and actual values `A ∈ D`. -/
@[nolint defsWithUnderscore]
def IsBoundedLossOn {n : ℕ} (D : Set ℝ) (Lᵢ : Fin n → ℝ → ℝ → ℝ) : Prop :=
  ∀ i : Fin n, ∀ P A : ℝ, A ∈ D → 0 < Lᵢ i P A

theorem isBoundedLossOn_def {n : ℕ} (D : Set ℝ) (Lᵢ : Fin n → ℝ → ℝ → ℝ) :
    IsBoundedLossOn D Lᵢ = ∀ i : Fin n, ∀ P A : ℝ, A ∈ D → 0 < Lᵢ i P A := by
  rfl

/-- **Assumption 2 (boundedness)** for an impartial individual loss `L`: `0 < L P A` for all
real predictions `P` and actual values `A ∈ D`. -/
@[nolint defsWithUnderscore]
def IsBoundedImpartialLossOn (D : Set ℝ) (L : ℝ → ℝ → ℝ) : Prop :=
  ∀ P A : ℝ, A ∈ D → 0 < L P A

theorem isBoundedImpartialLossOn_def (D : Set ℝ) (L : ℝ → ℝ → ℝ) :
    IsBoundedImpartialLossOn D L = ∀ P A : ℝ, A ∈ D → 0 < L P A := by
  rfl

/-- **Assumption 3 (monotonicity)** of an individual loss `L` on actual-value domain `D`:
moving the prediction `P'` further from `A` on either side (`P' < P ≤ A` or `A ≤ P < P'`)
strictly increases `L · A`. -/
@[nolint defsWithUnderscore]
def IsMonotoneIndividualLossOn (D : Set ℝ) (L : ℝ → ℝ → ℝ) : Prop :=
  ∀ {P' P A : ℝ}, A ∈ D → ((P' < P ∧ P ≤ A) ∨ (A ≤ P ∧ P < P')) → L P A < L P' A

theorem isMonotoneIndividualLossOn_def (D : Set ℝ) (L : ℝ → ℝ → ℝ) :
    IsMonotoneIndividualLossOn D L =
      ∀ {P' P A : ℝ}, A ∈ D → ((P' < P ∧ P ≤ A) ∨ (A ≤ P ∧ P < P')) → L P A < L P' A := by
  rfl

/-- **Assumption 4 (impartiality)**: all units `i` share the same individual loss function
`L : ℝ → ℝ → ℝ`. -/
@[nolint defsWithUnderscore]
def IsImpartialLoss {n : ℕ} (Lᵢ : Fin n → ℝ → ℝ → ℝ) (L : ℝ → ℝ → ℝ) : Prop :=
  ∀ i : Fin n, ∀ P A : ℝ, Lᵢ i P A = L P A

theorem isImpartialLoss_def {n : ℕ} (Lᵢ : Fin n → ℝ → ℝ → ℝ) (L : ℝ → ℝ → ℝ) :
    IsImpartialLoss Lᵢ L = ∀ i : Fin n, ∀ P A : ℝ, Lᵢ i P A = L P A := by
  rfl

theorem IsImpartialLoss.unit_eq {n : ℕ} {Lᵢ : Fin n → ℝ → ℝ → ℝ} {L : ℝ → ℝ → ℝ}
    (h : IsImpartialLoss Lᵢ L) (i j : Fin n) (P A : ℝ) :
    Lᵢ i P A = Lᵢ j P A := by
  rw [h i P A, h j P A]

theorem IsBoundedLossOn.to_impartial {n : ℕ} {D : Set ℝ} {Lᵢ : Fin n → ℝ → ℝ → ℝ}
    {L : ℝ → ℝ → ℝ} (hb : IsBoundedLossOn D Lᵢ) (hi : IsImpartialLoss Lᵢ L) (i₀ : Fin n) :
    IsBoundedImpartialLossOn D L := by
  intro P A hA
  simpa [hi i₀ P A] using hb i₀ P A hA

/-! ### Section 3: Total Loss Function Assumptions -/

/-- **Assumption 5 (anonymity)**: permuting the vector of individual losses leaves the total loss
`f` unchanged. -/
@[nolint defsWithUnderscore]
def IsAnonymousTotalLoss {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (ℓ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)), f (ℓ ∘ σ) = f ℓ

theorem isAnonymousTotalLoss_def {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    IsAnonymousTotalLoss f = ∀ (ℓ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)), f (ℓ ∘ σ) = f ℓ := by
  rfl

/-- **Assumption 6 (monotonicity of total loss)** restricted to individual losses in `S ⊆ ℝ`:
if `ℓ, ℓ' : Fin n → ℝ` take values in `S` with `ℓ j ≤ ℓ' j` for all `j` and `ℓ i < ℓ' i` for at
least one `i`, then `f ℓ < f ℓ'`. -/
@[nolint defsWithUnderscore]
def IsStrictMonoTotalLossOn {n : ℕ} (S : Set ℝ) (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ ⦃ℓ ℓ' : Fin n → ℝ⦄,
    (∀ j, ℓ j ∈ S) → (∀ j, ℓ' j ∈ S) →
    (∀ j, ℓ j ≤ ℓ' j) → (∃ i, ℓ i < ℓ' i) →
    f ℓ < f ℓ'

theorem isStrictMonoTotalLossOn_def {n : ℕ} (S : Set ℝ) (f : (Fin n → ℝ) → ℝ) :
    IsStrictMonoTotalLossOn S f =
      ∀ ⦃ℓ ℓ' : Fin n → ℝ⦄,
        (∀ j, ℓ j ∈ S) → (∀ j, ℓ' j ∈ S) →
        (∀ j, ℓ j ≤ ℓ' j) → (∃ i, ℓ i < ℓ' i) →
        f ℓ < f ℓ' := by
  rfl

/-- **Assumption 6 (monotonicity of total loss)** on all of `ℝ`: coordinatewise strict
monotonicity of `f : (Fin n → ℝ) → ℝ`. -/
@[nolint defsWithUnderscore]
def IsStrictMonoTotalLoss {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ ⦃ℓ ℓ' : Fin n → ℝ⦄, (∀ j, ℓ j ≤ ℓ' j) → (∃ i, ℓ i < ℓ' i) → f ℓ < f ℓ'

theorem isStrictMonoTotalLoss_def {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    IsStrictMonoTotalLoss f =
      ∀ ⦃ℓ ℓ' : Fin n → ℝ⦄, (∀ j, ℓ j ≤ ℓ' j) → (∃ i, ℓ i < ℓ' i) → f ℓ < f ℓ' := by
  rfl

theorem IsStrictMonoTotalLoss.on {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsStrictMonoTotalLoss f) (S : Set ℝ) :
    IsStrictMonoTotalLossOn S f := by
  exact fun _ _ _ _ hle hlt ↦ hf hle hlt

theorem isStrictMonoTotalLoss_iff_on_univ {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    IsStrictMonoTotalLoss f ↔ IsStrictMonoTotalLossOn Set.univ f := by
  exact ⟨fun h ↦ h.on Set.univ, fun h _ _ hle hlt ↦ h (fun _ ↦ trivial) (fun _ ↦ trivial) hle hlt⟩

/-- Literal printed wording of Assumption 6 (`L' j > L j` for all `j`), which requires all
coordinates to strictly increase simultaneously; see `Formalization Notes` in `README.md`. -/
@[nolint defsWithUnderscore]
def IsAllCoordStrictMonoTotalLossOn {n : ℕ} (S : Set ℝ) (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ ⦃ℓ ℓ' : Fin n → ℝ⦄,
    (∀ j, ℓ j ∈ S) → (∀ j, ℓ' j ∈ S) → (∀ j, ℓ j < ℓ' j) → f ℓ < f ℓ'

theorem isAllCoordStrictMonoTotalLossOn_def {n : ℕ} (S : Set ℝ) (f : (Fin n → ℝ) → ℝ) :
    IsAllCoordStrictMonoTotalLossOn S f =
      ∀ ⦃ℓ ℓ' : Fin n → ℝ⦄,
        (∀ j, ℓ j ∈ S) → (∀ j, ℓ' j ∈ S) → (∀ j, ℓ j < ℓ' j) → f ℓ < f ℓ' := by
  rfl

/-! ### Section 3: Total Loss Function Definitions (Definitions 1–5) -/

/-- **Definition 1**: the arithmetic (additive) total loss function
`ℒ_A(ℓ) = ∑ i, ℓ i`. -/
@[nolint defsWithUnderscore]
def arithmeticTotalLoss {n : ℕ} (ℓ : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ℓ i

theorem arithmeticTotalLoss_def {n : ℕ} (ℓ : Fin n → ℝ) :
    arithmeticTotalLoss ℓ = ∑ i : Fin n, ℓ i := by
  rfl

@[simp]
theorem arithmeticTotalLoss_apply {n : ℕ} (ℓ : Fin n → ℝ) :
    arithmeticTotalLoss ℓ = ∑ i : Fin n, ℓ i := by
  rfl

/-- **Definition 2**: the multiplicative total loss function
`ℒ_M(ℓ) = ∏ i, ℓ i`. -/
@[nolint defsWithUnderscore]
def multiplicativeTotalLoss {n : ℕ} (ℓ : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, ℓ i

theorem multiplicativeTotalLoss_def {n : ℕ} (ℓ : Fin n → ℝ) :
    multiplicativeTotalLoss ℓ = ∏ i : Fin n, ℓ i := by
  rfl

@[simp]
theorem multiplicativeTotalLoss_apply {n : ℕ} (ℓ : Fin n → ℝ) :
    multiplicativeTotalLoss ℓ = ∏ i : Fin n, ℓ i := by
  rfl

/-- **Definition 3 (special case `q = 1`)**: the maximum total loss function
`ℒ_{MAX}(ℓ) = max_i ℓ i` for `n > 0`. -/
@[nolint defsWithUnderscore]
def maxTotalLoss {n : ℕ} (hn : 0 < n) (ℓ : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) ℓ

theorem maxTotalLoss_def {n : ℕ} (hn : 0 < n) (ℓ : Fin n → ℝ) :
    maxTotalLoss hn ℓ =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) ℓ := by
  rfl

@[simp]
theorem maxTotalLoss_apply {n : ℕ} (hn : 0 < n) (ℓ : Fin n → ℝ) :
    maxTotalLoss hn ℓ =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) ℓ := by
  rfl

theorem le_maxTotalLoss {n : ℕ} (hn : 0 < n) (ℓ : Fin n → ℝ) (i : Fin n) :
    ℓ i ≤ maxTotalLoss hn ℓ := by
  exact Finset.le_sup' ℓ (Finset.mem_univ i)

theorem maxTotalLoss_le_iff {n : ℕ} (hn : 0 < n) (ℓ : Fin n → ℝ) (y : ℝ) :
    maxTotalLoss hn ℓ ≤ y ↔ ∀ i : Fin n, ℓ i ≤ y := by
  simp [maxTotalLoss]

theorem maxTotalLoss_lt_iff {n : ℕ} (hn : 0 < n) (ℓ : Fin n → ℝ) (y : ℝ) :
    maxTotalLoss hn ℓ < y ↔ ∀ i : Fin n, ℓ i < y := by
  simp [maxTotalLoss]

theorem exists_eq_maxTotalLoss {n : ℕ} (hn : 0 < n) (ℓ : Fin n → ℝ) :
    ∃ i : Fin n, ℓ i = maxTotalLoss hn ℓ := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne ℓ
  exact ⟨i, hi.symm⟩

theorem maxTotalLoss_eq_sortedFun_last {n : ℕ} (hn : 0 < n) (ℓ : Fin n → ℝ) :
    maxTotalLoss hn ℓ = Tuple.sortedFun ℓ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  apply le_antisymm
  · rw [maxTotalLoss_le_iff]
    intro i
    obtain ⟨k, hk⟩ := Tuple.exists_sortedFun_eq ℓ i
    rw [← hk]
    exact Tuple.monotone_sortedFun ℓ (Nat.le_sub_one_of_lt k.isLt)
  · obtain ⟨i, hi⟩ := Tuple.exists_eq_sortedFun ℓ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    rw [← hi]
    exact le_maxTotalLoss hn ℓ i

/-- Zero-based order-statistic index in `Fin n` corresponding to quantile level `q ∈ (0, 1]`,
mapping `q = 1` to the top index `n - 1`. -/
@[nolint defsWithUnderscore]
noncomputable def quantileIndex (n : ℕ) (hn : 0 < n) (q : ℝ) : Fin n :=
  ⟨min (n - 1) (Nat.ceil (q * n) - 1),
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hn Nat.one_pos)⟩

theorem quantileIndex_def (n : ℕ) (hn : 0 < n) (q : ℝ) :
    quantileIndex n hn q =
      ⟨min (n - 1) (Nat.ceil (q * n) - 1),
        Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hn Nat.one_pos)⟩ := by
  rfl

@[simp]
theorem quantileIndex_one (n : ℕ) (hn : 0 < n) :
    quantileIndex n hn 1 = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  ext
  simp [quantileIndex]

theorem quantileIndex_lt_last_of_le {n : ℕ} (hn : 1 < n) {q : ℝ}
    (hq : q ≤ ((n - 1 : ℕ) : ℝ) / n) :
    (quantileIndex n (Nat.zero_lt_of_lt hn) q : ℕ) < n - 1 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)
  have hqn : q * n ≤ (n - 1 : ℕ) := (le_div_iff₀ hn0).mp hq
  have hceil : Nat.ceil (q * n) ≤ n - 1 := Nat.ceil_le.mpr hqn
  have hsub : Nat.ceil (q * n) - 1 < n - 1 := by
    have hpos : 0 < n - 1 := Nat.sub_pos_of_lt hn
    omega
  simp only [quantileIndex]
  exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hsub

/-- **Definition 3**: the quantile total loss function `ℒ_Q(ℓ) = ℓ_{(k(q))}` at quantile level
`q` (`0 < q ≤ 1`). When `q = 1`, `quantileTotalLoss` equals `maxTotalLoss`. -/
@[nolint defsWithUnderscore]
noncomputable def quantileTotalLoss {n : ℕ} (hn : 0 < n) (q : ℝ) (ℓ : Fin n → ℝ) : ℝ :=
  Tuple.sortedFun ℓ (quantileIndex n hn q)

theorem quantileTotalLoss_def {n : ℕ} (hn : 0 < n) (q : ℝ) (ℓ : Fin n → ℝ) :
    quantileTotalLoss hn q ℓ = Tuple.sortedFun ℓ (quantileIndex n hn q) := by
  rfl

@[simp]
theorem quantileTotalLoss_apply {n : ℕ} (hn : 0 < n) (q : ℝ) (ℓ : Fin n → ℝ) :
    quantileTotalLoss hn q ℓ = Tuple.sortedFun ℓ (quantileIndex n hn q) := by
  rfl

theorem quantileTotalLoss_one {n : ℕ} (hn : 0 < n) (ℓ : Fin n → ℝ) :
    quantileTotalLoss hn 1 ℓ = maxTotalLoss hn ℓ := by
  rw [quantileTotalLoss_apply, quantileIndex_one, maxTotalLoss_eq_sortedFun_last]

/-- **Definition 4**: the `L`-type total loss function `ℒ_L(ℓ) = ∑ i, c i * ℓ_{(i)}` using
ascending order statistics `ℓ_{(0)} ≤ ⋯ ≤ ℓ_{(n-1)}`. -/
@[nolint defsWithUnderscore]
noncomputable def lTypeTotalLoss {n : ℕ} (c : Fin n → ℝ) (ℓ : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, c i * Tuple.sortedFun ℓ i

theorem lTypeTotalLoss_def {n : ℕ} (c : Fin n → ℝ) (ℓ : Fin n → ℝ) :
    lTypeTotalLoss c ℓ = ∑ i : Fin n, c i * Tuple.sortedFun ℓ i := by
  rfl

@[simp]
theorem lTypeTotalLoss_apply {n : ℕ} (c : Fin n → ℝ) (ℓ : Fin n → ℝ) :
    lTypeTotalLoss c ℓ = ∑ i : Fin n, c i * Tuple.sortedFun ℓ i := by
  rfl

/-- **Definition 4 (descending variant)**: `L`-type total loss using descending order statistics
`ℓ_{[0]} ≥ ⋯ ≥ ℓ_{[n-1]}`. -/
@[nolint defsWithUnderscore]
noncomputable def lTypeTotalLossDesc {n : ℕ} (c : Fin n → ℝ) (ℓ : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, c i * (ℓ ∘ Tuple.sortDesc ℓ) i

theorem lTypeTotalLossDesc_def {n : ℕ} (c : Fin n → ℝ) (ℓ : Fin n → ℝ) :
    lTypeTotalLossDesc c ℓ = ∑ i : Fin n, c i * (ℓ ∘ Tuple.sortDesc ℓ) i := by
  rfl

theorem lTypeTotalLossDesc_eq_lTypeTotalLoss {n : ℕ} (c : Fin n → ℝ) (ℓ : Fin n → ℝ) :
    lTypeTotalLossDesc c ℓ = lTypeTotalLoss (c ∘ Fin.rev) ℓ := by
  rw [lTypeTotalLossDesc_def, lTypeTotalLoss_def, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrev := congrFun (Tuple.comp_sort_comp_rev_eq_comp_sortDesc (f := ℓ)) i.rev
  simp only [Function.comp_apply, Fin.rev_rev] at hrev
  simp [Tuple.sortedFun_def, hrev]

/-- Coefficient admissibility for an `L`-type total loss function (Definition 4): `c i ≥ 0`
for all `i`. -/
@[nolint defsWithUnderscore]
def IsLTypeCoeffs {n : ℕ} (c : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, 0 ≤ c i

theorem isLTypeCoeffs_def {n : ℕ} (c : Fin n → ℝ) :
    IsLTypeCoeffs c = ∀ i : Fin n, 0 ≤ c i := by
  rfl

/-- Coefficient admissibility for an `L_+`-type total loss function (Definition 5): `c i > 0`
for all `i`. -/
@[nolint defsWithUnderscore]
def IsLPlusCoeffs {n : ℕ} (c : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, 0 < c i

theorem isLPlusCoeffs_def {n : ℕ} (c : Fin n → ℝ) :
    IsLPlusCoeffs c = ∀ i : Fin n, 0 < c i := by
  rfl

theorem IsLPlusCoeffs.toIsLTypeCoeffs {n : ℕ} {c : Fin n → ℝ} (hc : IsLPlusCoeffs c) :
    IsLTypeCoeffs c := by
  exact fun i ↦ le_of_lt (hc i)

theorem lTypeTotalLoss_one {n : ℕ} (ℓ : Fin n → ℝ) :
    lTypeTotalLoss (fun _ : Fin n ↦ (1 : ℝ)) ℓ = arithmeticTotalLoss ℓ := by
  simp only [lTypeTotalLoss_apply, arithmeticTotalLoss_apply, one_mul, Tuple.sortedFun_def]
  exact Equiv.sum_comp (Tuple.sort ℓ) ℓ

theorem lTypeTotalLoss_single {n : ℕ} [DecidableEq (Fin n)] (k : Fin n) (ℓ : Fin n → ℝ) :
    lTypeTotalLoss (Pi.single k 1) ℓ = Tuple.sortedFun ℓ k := by
  simp [lTypeTotalLoss_apply, Pi.single_apply]

theorem quantileTotalLoss_eq_lTypeTotalLoss_single {n : ℕ} [DecidableEq (Fin n)]
    (hn : 0 < n) (q : ℝ) (ℓ : Fin n → ℝ) :
    quantileTotalLoss hn q ℓ = lTypeTotalLoss (Pi.single (quantileIndex n hn q) 1) ℓ := by
  rw [quantileTotalLoss_apply, lTypeTotalLoss_single]

theorem isLTypeCoeffs_single {n : ℕ} [DecidableEq (Fin n)] (k : Fin n) :
    IsLTypeCoeffs (Pi.single k (1 : ℝ)) := by
  intro i
  by_cases hi : i = k <;> simp [hi]

theorem arithmeticTotalLoss_pos {n : ℕ} (hn : 0 < n) {ℓ : Fin n → ℝ} (hℓ : ∀ i, 0 < ℓ i) :
    0 < arithmeticTotalLoss ℓ := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  exact Finset.sum_pos (fun i _ ↦ hℓ i) hne

theorem multiplicativeTotalLoss_pos {n : ℕ} {ℓ : Fin n → ℝ} (hℓ : ∀ i, 0 < ℓ i) :
    0 < multiplicativeTotalLoss ℓ := by
  exact Finset.prod_pos fun i _ ↦ hℓ i

theorem lTypeTotalLoss_nonneg {n : ℕ} {c ℓ : Fin n → ℝ} (hc : IsLTypeCoeffs c)
    (hℓ : ∀ i, 0 ≤ ℓ i) :
    0 ≤ lTypeTotalLoss c ℓ := by
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) ?_
  obtain ⟨j, hj⟩ := Tuple.exists_eq_sortedFun ℓ i
  rw [← hj]
  exact hℓ j

theorem lTypeTotalLoss_pos {n : ℕ} (hn : 0 < n) {c ℓ : Fin n → ℝ} (hc : IsLPlusCoeffs c)
    (hℓ : ∀ i, 0 < ℓ i) :
    0 < lTypeTotalLoss c ℓ := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  refine Finset.sum_pos (fun i _ ↦ mul_pos (hc i) ?_) hne
  obtain ⟨j, hj⟩ := Tuple.exists_eq_sortedFun ℓ i
  rw [← hj]
  exact hℓ j

end Papers.arxiv_2507_15136
