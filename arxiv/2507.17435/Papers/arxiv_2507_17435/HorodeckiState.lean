module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye-Chao Liu, Jannis Halbey, Sebastian
   Pokutta, Sébastien Designolle, "Unified Toolbox for Multipartite Entanglement Certification",
   arXiv:2507.17435 (v3), https://arxiv.org/abs/2507.17435, DOI:
   https://doi.org/10.1103/tfsh-lwdj. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17435.RobustWitnessAndSeparableBall

/-!
# Horodecki 3 × 3 Bound-Entangled Family and Peres PPT Criterion

Bipartite partial transpose, positive-partial-transpose (PPT) states, the Peres PPT separability
criterion, and the Horodecki `3 × 3` family `ρ^H(a)` (`0 ≤ a ≤ 1`) including PPT density-matrix
verification, bound entanglement for `0 < a < 1`, explicit separability at `a = 0` and `a = 1`,
and the link to white-noise robustness (`arXiv:2507.17435v3`), proved under standard Lean axioms.

## Main declarations

- **Partial transpose and Peres PPT criterion**: `partialTransposeB`,
  `isHermitian_partialTransposeB`, `partialTransposeB_pureProjector_mul`, `IsPPT`,
  `convex_isPPT`, `isPPT_of_mem_kSeparableStates`, and
  `isKEntangled_of_isDensityMatrix_not_isPPT`.
- **Horodecki `3 × 3` family**: `horodeckiUnnorm`, `horodeckiState`, `isHermitian_horodeckiState`,
  `trace_horodeckiUnnorm`, `trace_horodeckiState`, `isDensityMatrix_horodeckiState`, and
  `isPPT_horodeckiState`.
- **Bound entanglement and separable boundary cases**: `isKEntangled_horodeckiState`,
  `horodeckiState_zero_mem_kSeparableStates`, and `horodeckiState_one_mem_kSeparableStates`.
- **White-noise robustness link**: `whiteNoiseThreshold_horodeckiState_pos`,
  `whiteNoiseState_horodeckiState_isKEntangled_of_lt_threshold`,
  `whiteNoiseState_horodeckiState_mem_kSeparableStates_of_ge_threshold`,
  `isPPT_whiteNoiseState_horodeckiState`, `whiteNoiseThreshold_horodeckiState_zero_eq`, and
  `whiteNoiseThreshold_horodeckiState_one_eq`.

## Source correspondence

Read against `LHPD25_v3.tex` (`arXiv:2507.17435v3`):
- Main text lines 370-381 and Appendix F1 (`\label{app:horodecki}`, `\eqref{eq:rhoPH}`,
  lines 1641-1673): `horodeckiUnnorm`, `horodeckiState`, `isDensityMatrix_horodeckiState`,
  `isPPT_horodeckiState`, `isKEntangled_horodeckiState`,
  `horodeckiState_zero_mem_kSeparableStates`, `horodeckiState_one_mem_kSeparableStates`,
  and white-noise robustness corollaries for `ρ^H(a, p)`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_17435

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Bipartite partial transpose and Peres PPT criterion -/

section PartialTranspose

/-- Partial transpose on the second subsystem (`i = 1`) of a bipartite matrix on
`∀ i : Fin 2, α i`, exchanging the second coordinate between row and column indices. -/
def partialTransposeB (α : Fin 2 → Type*) (X : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    Matrix (∀ i, α i) (∀ i, α i) ℂ :=
  Matrix.of fun x y ↦ X (Function.update x 1 (y 1)) (Function.update y 1 (x 1))

/-- Definitional equation for `partialTransposeB`. -/
theorem partialTransposeB_def (α : Fin 2 → Type*) (X : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    partialTransposeB α X =
      Matrix.of fun x y ↦ X (Function.update x 1 (y 1)) (Function.update y 1 (x 1)) := by rfl

/-- Matrix entry `(x, y)` of `partialTransposeB α X`. -/
@[simp] theorem partialTransposeB_apply (α : Fin 2 → Type*) (X : Matrix (∀ i, α i) (∀ i, α i) ℂ)
    (x y : ∀ i, α i) :
    partialTransposeB α X x y =
      X (Function.update x 1 (y 1)) (Function.update y 1 (x 1)) := by rfl

/-- Partial transpose of the zero matrix is zero. -/
@[simp] theorem partialTransposeB_zero (α : Fin 2 → Type*) :
    partialTransposeB α 0 = 0 := by
  ext x y; simp

/-- Partial transpose distributes over addition. -/
@[simp] theorem partialTransposeB_add (α : Fin 2 → Type*)
    (X Y : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    partialTransposeB α (X + Y) = partialTransposeB α X + partialTransposeB α Y := by
  ext x y; simp

/-- Partial transpose distributes over subtraction. -/
@[simp] theorem partialTransposeB_sub (α : Fin 2 → Type*)
    (X Y : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    partialTransposeB α (X - Y) = partialTransposeB α X - partialTransposeB α Y := by
  ext x y; simp

/-- Partial transpose commutes with complex scalar multiplication. -/
@[simp] theorem partialTransposeB_smul (α : Fin 2 → Type*) (c : ℂ)
    (X : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    partialTransposeB α (c • X) = c • partialTransposeB α X := by
  ext x y; simp

/-- Partial transpose commutes with real scalar multiplication. -/
@[simp] theorem partialTransposeB_real_smul (α : Fin 2 → Type*) (r : ℝ)
    (X : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    partialTransposeB α (r • X) = r • partialTransposeB α X := by
  ext x y; simp

/-- Partial transpose commutes with finite sums. -/
theorem partialTransposeB_sum {κ : Type*} (s : Finset κ) (α : Fin 2 → Type*)
    (f : κ → Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    partialTransposeB α (∑ j ∈ s, f j) = ∑ j ∈ s, partialTransposeB α (f j) := by
  ext x y; simp [Matrix.sum_apply]

/-- Partial transpose is an involution. -/
@[simp] theorem partialTransposeB_partialTransposeB (α : Fin 2 → Type*)
    (X : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    partialTransposeB α (partialTransposeB α X) = X := by
  ext x y; simp

/-- Partial transpose preserves Hermiticity. -/
theorem isHermitian_partialTransposeB {α : Fin 2 → Type*} {X : Matrix (∀ i, α i) (∀ i, α i) ℂ}
    (hX : X.IsHermitian) : (partialTransposeB α X).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, partialTransposeB_apply]
  exact congrArg (fun M : Matrix (∀ i, α i) (∀ i, α i) ℂ ↦
    M (Function.update x 1 (y 1)) (Function.update y 1 (x 1))) hX.eq

/-- Partial transpose preserves trace. -/
theorem trace_partialTransposeB (α : Fin 2 → Type*) [∀ i, Fintype (α i)]
    (X : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    (partialTransposeB α X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, partialTransposeB_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hx : Function.update x 1 (x 1) = x := by funext i; fin_cases i <;> simp
  rw [hx]

/-- Partial transpose of a bipartite product pure projector conjugates the second local state
vector: `(|φ₀ ⊗ φ₁⟩⟨φ₀ ⊗ φ₁|)^{T_B} = |φ₀ ⊗ star φ₁⟩⟨φ₀ ⊗ star φ₁|`. -/
theorem partialTransposeB_pureProjector_mul {α : Fin 2 → Type*} (φ₀ : α 0 → ℂ) (φ₁ : α 1 → ℂ) :
    partialTransposeB α (pureProjector (fun x ↦ φ₀ (x 0) * φ₁ (x 1))) =
      pureProjector (fun x ↦ φ₀ (x 0) * star (φ₁ (x 1))) := by
  ext x y
  simp only [partialTransposeB_apply, pureProjector_apply,
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Function.update_self,
    star_mul', star_star]
  ring

/-- A bipartite matrix `ρ` has positive partial transpose (PPT) if both `ρ` and
`partialTransposeB α ρ` are positive semidefinite. -/
def IsPPT (α : Fin 2 → Type*) (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) : Prop :=
  ρ.PosSemidef ∧ (partialTransposeB α ρ).PosSemidef

/-- Definitional equation for `IsPPT`. -/
theorem isPPT_def (α : Fin 2 → Type*) (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    IsPPT α ρ = (ρ.PosSemidef ∧ (partialTransposeB α ρ).PosSemidef) := by rfl

/-- Characterization of `IsPPT` via positive semidefiniteness of `ρ` and
`partialTransposeB α ρ`. -/
theorem isPPT_iff {α : Fin 2 → Type*} {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} :
    IsPPT α ρ ↔ ρ.PosSemidef ∧ (partialTransposeB α ρ).PosSemidef := by rfl

/-- Every bipartite PPT matrix is positive semidefinite. -/
theorem IsPPT.posSemidef {α : Fin 2 → Type*} {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ}
    (hρ : IsPPT α ρ) : ρ.PosSemidef :=
  (isPPT_iff.mp hρ).1

/-- The partial transpose of a bipartite PPT matrix is positive semidefinite. -/
theorem IsPPT.posSemidef_partialTransposeB {α : Fin 2 → Type*}
    {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hρ : IsPPT α ρ) :
    (partialTransposeB α ρ).PosSemidef :=
  (isPPT_iff.mp hρ).2

/-- Addition preserves `IsPPT`. -/
theorem IsPPT.add {α : Fin 2 → Type*} {ρ σ : Matrix (∀ i, α i) (∀ i, α i) ℂ}
    (hρ : IsPPT α ρ) (hσ : IsPPT α σ) : IsPPT α (ρ + σ) := by
  rw [isPPT_iff] at hρ hσ ⊢
  exact ⟨Matrix.PosSemidef.add hρ.1 hσ.1,
    by rw [partialTransposeB_add]; exact Matrix.PosSemidef.add hρ.2 hσ.2⟩

/-- Nonnegative real scaling preserves `IsPPT`. -/
theorem IsPPT.smul {α : Fin 2 → Type*} {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hρ : IsPPT α ρ) : IsPPT α (r • ρ) := by
  rw [isPPT_iff] at hρ ⊢
  exact ⟨Matrix.PosSemidef.smul hρ.1 hr,
    by rw [partialTransposeB_real_smul]; exact Matrix.PosSemidef.smul hρ.2 hr⟩

/-- The set of bipartite PPT matrices is convex over `ℝ`. -/
theorem convex_isPPT (α : Fin 2 → Type*) :
    Convex ℝ {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ | IsPPT α ρ} :=
  fun _ hρ _ hσ _ _ ha hb _ ↦ (hρ.smul ha).add (hσ.smul hb)

/-- Every bipartite product pure projector has positive partial transpose. -/
theorem isPPT_pureProjector_mul {α : Fin 2 → Type*} (φ₀ : α 0 → ℂ) (φ₁ : α 1 → ℂ) :
    IsPPT α (pureProjector (fun x ↦ φ₀ (x 0) * φ₁ (x 1))) := by
  rw [isPPT_iff]
  exact ⟨posSemidef_pureProjector _,
    by rw [partialTransposeB_pureProjector_mul]; exact posSemidef_pureProjector _⟩

/-- Peres PPT criterion: every bipartite separable mixed state `τ ∈ kSeparableStates α 2`
satisfies `IsPPT α τ`. -/
theorem isPPT_of_mem_kSeparableStates {α : Fin 2 → Type*} [∀ i, Fintype (α i)]
    {τ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hτ : τ ∈ kSeparableStates α 2) :
    IsPPT α τ := by
  rw [mem_kSeparableStates_iff] at hτ
  refine convexHull_min (fun σ hσ ↦ ?_) (convex_isPPT α) hτ
  rw [mem_kSeparablePureStates_iff] at hσ
  have hcard : IsKSeparablePure α (Fintype.card (Fin 2)) σ := by simpa [Fintype.card_fin] using hσ
  obtain ⟨φ, _, rfl⟩ := (isKSeparablePure_card_iff α σ).mp hcard
  have hprod : Matrix.piKronecker (fun i ↦ pureProjector (φ i)) =
      pureProjector (fun x ↦ φ 0 (x 0) * φ 1 (x 1)) := by
    rw [← pureProjector_prod_eq_piKronecker]
    congr 1; funext x; exact Fin.prod_univ_two _
  rw [hprod]
  exact isPPT_pureProjector_mul (φ 0) (φ 1)

/-- Any bipartite density matrix violating `IsPPT` is `2`-entangled. -/
theorem isKEntangled_of_isDensityMatrix_not_isPPT {α : Fin 2 → Type*} [∀ i, Fintype (α i)]
    {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hρ : ρ.IsDensityMatrix) (hppt : ¬ IsPPT α ρ) :
    IsKEntangled α 2 ρ :=
  isKEntangled_iff.mpr ⟨hρ, fun h ↦ hppt (isPPT_of_mem_kSeparableStates h)⟩

end PartialTranspose

/-! ### 2. The Horodecki 3 × 3 family `ρ^H(a)` -/

section HorodeckiDef

/-- Unnormalized `3 × 3` Horodecki matrix `(8a + 1) ρ^H(a)` (`eq:rhoPH`). -/
def horodeckiUnnorm (a : ℝ) : Matrix (Fin 2 → Fin 3) (Fin 2 → Fin 3) ℂ :=
  Matrix.of fun x y ↦
    if (x = ![2, 0] ∧ y = ![2, 0]) ∨ (x = ![2, 2] ∧ y = ![2, 2]) then
      (((1 + a) / 2 : ℝ) : ℂ)
    else if (x = ![2, 0] ∧ y = ![2, 2]) ∨ (x = ![2, 2] ∧ y = ![2, 0]) then
      ((Real.sqrt (1 - a ^ 2) / 2 : ℝ) : ℂ)
    else if x = y ∨ (x 0 = x 1 ∧ y 0 = y 1) then
      (a : ℂ)
    else
      0

/-- Definitional equation for `horodeckiUnnorm`. -/
theorem horodeckiUnnorm_def (a : ℝ) :
    horodeckiUnnorm a =
      Matrix.of fun x y ↦
        if (x = ![2, 0] ∧ y = ![2, 0]) ∨ (x = ![2, 2] ∧ y = ![2, 2]) then
          (((1 + a) / 2 : ℝ) : ℂ)
        else if (x = ![2, 0] ∧ y = ![2, 2]) ∨ (x = ![2, 2] ∧ y = ![2, 0]) then
          ((Real.sqrt (1 - a ^ 2) / 2 : ℝ) : ℂ)
        else if x = y ∨ (x 0 = x 1 ∧ y 0 = y 1) then
          (a : ℂ)
        else
          0 := by rfl

/-- Matrix entry `(x, y)` of `horodeckiUnnorm a`. -/
@[simp] theorem horodeckiUnnorm_apply (a : ℝ) (x y : Fin 2 → Fin 3) :
    horodeckiUnnorm a x y =
      if (x = ![2, 0] ∧ y = ![2, 0]) ∨ (x = ![2, 2] ∧ y = ![2, 2]) then
        (((1 + a) / 2 : ℝ) : ℂ)
      else if (x = ![2, 0] ∧ y = ![2, 2]) ∨ (x = ![2, 2] ∧ y = ![2, 0]) then
        ((Real.sqrt (1 - a ^ 2) / 2 : ℝ) : ℂ)
      else if x = y ∨ (x 0 = x 1 ∧ y 0 = y 1) then
        (a : ℂ)
      else
        0 := by rfl

/-- Normalized Horodecki `3 × 3` state `ρ^H(a) = (8a + 1)⁻¹ • horodeckiUnnorm a`. -/
def horodeckiState (a : ℝ) : Matrix (Fin 2 → Fin 3) (Fin 2 → Fin 3) ℂ :=
  ((8 * a + 1 : ℝ)⁻¹ : ℝ) • horodeckiUnnorm a

/-- Definitional equation for `horodeckiState`. -/
theorem horodeckiState_def (a : ℝ) :
    horodeckiState a = ((8 * a + 1 : ℝ)⁻¹ : ℝ) • horodeckiUnnorm a := by rfl

/-- Matrix entry `(x, y)` of `horodeckiState a`. -/
@[simp] theorem horodeckiState_apply (a : ℝ) (x y : Fin 2 → Fin 3) :
    horodeckiState a x y = ((8 * a + 1 : ℝ)⁻¹ : ℝ) • horodeckiUnnorm a x y := by rfl

private lemma horodeckiUnnorm_symm (a : ℝ) (x y : Fin 2 → Fin 3) :
    horodeckiUnnorm a y x = horodeckiUnnorm a x y := by
  have h1 : ((y = ![2, 0] ∧ x = ![2, 0]) ∨ (y = ![2, 2] ∧ x = ![2, 2])) ↔
      ((x = ![2, 0] ∧ y = ![2, 0]) ∨ (x = ![2, 2] ∧ y = ![2, 2])) := by
    simp only [and_comm]
  have h2 : ((y = ![2, 0] ∧ x = ![2, 2]) ∨ (y = ![2, 2] ∧ x = ![2, 0])) ↔
      ((x = ![2, 0] ∧ y = ![2, 2]) ∨ (x = ![2, 2] ∧ y = ![2, 0])) := by
    simp only [or_comm, and_comm]
  have h3 : (y = x ∨ (y 0 = y 1 ∧ x 0 = x 1)) ↔ (x = y ∨ (x 0 = x 1 ∧ y 0 = y 1)) := by
    simp only [eq_comm, and_comm]
  simp only [horodeckiUnnorm_apply, h1, h2, h3]

private lemma star_horodeckiUnnorm_apply (a : ℝ) (x y : Fin 2 → Fin 3) :
    star (horodeckiUnnorm a x y) = horodeckiUnnorm a x y := by
  rw [horodeckiUnnorm_apply]
  split_ifs <;> simp only [star_zero, RCLike.star_def, Complex.conj_ofReal]

/-- `horodeckiUnnorm a` is Hermitian for all `a : ℝ`. -/
theorem isHermitian_horodeckiUnnorm (a : ℝ) : (horodeckiUnnorm a).IsHermitian := by
  ext x y
  rw [Matrix.conjTranspose_apply, star_horodeckiUnnorm_apply, horodeckiUnnorm_symm]

/-- `horodeckiState a` is Hermitian for all `a : ℝ`. -/
theorem isHermitian_horodeckiState (a : ℝ) : (horodeckiState a).IsHermitian := by
  rw [horodeckiState_def, Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
    (isHermitian_horodeckiUnnorm a).eq]

private lemma sum_fin2_fin3 {M : Type*} [AddCommMonoid M] (f : (Fin 2 → Fin 3) → M) :
    ∑ x : Fin 2 → Fin 3, f x =
      f ![0, 0] + f ![0, 1] + f ![0, 2] +
      (f ![1, 0] + f ![1, 1] + f ![1, 2]) +
      (f ![2, 0] + f ![2, 1] + f ![2, 2]) := by
  let e : Fin 3 × Fin 3 ≃ (Fin 2 → Fin 3) :=
    ⟨fun p ↦ ![p.1, p.2], fun x ↦ (x 0, x 1), fun _ ↦ rfl,
      fun x ↦ by ext i; fin_cases i <;> rfl⟩
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, e]; abel

private lemma fin2_fin3_eq_iff (x y : Fin 2 → Fin 3) :
    x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ ↦ funext fun i ↦ ?_⟩
  fin_cases i
  · exact h0
  · exact h1

private lemma fin2_fin3_cases (x : Fin 2 → Fin 3) :
    x = ![0, 0] ∨ x = ![0, 1] ∨ x = ![0, 2] ∨
    x = ![1, 0] ∨ x = ![1, 1] ∨ x = ![1, 2] ∨
    x = ![2, 0] ∨ x = ![2, 1] ∨ x = ![2, 2] := by
  have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  rw [hx]
  generalize x 0 = c
  generalize x 1 = d
  fin_cases c <;> fin_cases d <;> simp

private lemma horodeckiUnnorm_diag (a : ℝ) (x : Fin 2 → Fin 3) :
    horodeckiUnnorm a x x =
      if x = ![2, 0] ∨ x = ![2, 2] then (((1 + a) / 2 : ℝ) : ℂ) else (a : ℂ) := by
  simp only [horodeckiUnnorm_apply, and_self]
  split_ifs with h1 h2 h3
  · rfl
  · exfalso
    rcases h2 with ⟨h2a, _⟩ | ⟨_, h2b⟩
    · exact h1 (Or.inl h2a)
    · exact h1 (Or.inl h2b)
  · rfl
  · exfalso; exact h3 (Or.inl trivial)

/-- The trace of `horodeckiUnnorm a` equals `8 * a + 1`. -/
theorem trace_horodeckiUnnorm (a : ℝ) : (horodeckiUnnorm a).trace = ((8 * a + 1 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, sum_fin2_fin3, horodeckiUnnorm_diag]
  have h00 : ¬((![0, 0] : Fin 2 → Fin 3) = ![2, 0] ∨ (![0, 0] : Fin 2 → Fin 3) = ![2, 2]) := by
    decide
  have h01 : ¬((![0, 1] : Fin 2 → Fin 3) = ![2, 0] ∨ (![0, 1] : Fin 2 → Fin 3) = ![2, 2]) := by
    decide
  have h02 : ¬((![0, 2] : Fin 2 → Fin 3) = ![2, 0] ∨ (![0, 2] : Fin 2 → Fin 3) = ![2, 2]) := by
    decide
  have h10 : ¬((![1, 0] : Fin 2 → Fin 3) = ![2, 0] ∨ (![1, 0] : Fin 2 → Fin 3) = ![2, 2]) := by
    decide
  have h11 : ¬((![1, 1] : Fin 2 → Fin 3) = ![2, 0] ∨ (![1, 1] : Fin 2 → Fin 3) = ![2, 2]) := by
    decide
  have h12 : ¬((![1, 2] : Fin 2 → Fin 3) = ![2, 0] ∨ (![1, 2] : Fin 2 → Fin 3) = ![2, 2]) := by
    decide
  have h20' : (![2, 0] : Fin 2 → Fin 3) ≠ ![2, 2] := by decide
  have h21 : ¬((![2, 1] : Fin 2 → Fin 3) = ![2, 0] ∨ (![2, 1] : Fin 2 → Fin 3) = ![2, 2]) := by
    decide
  simp only [h00, h01, h02, h10, h11, h12, h20', h20'.symm, h21, or_false, false_or, ↓reduceIte]
  push_cast; ring

/-- Whenever `8 * a + 1 ≠ 0`, `horodeckiState a` has trace `1`. -/
theorem trace_horodeckiState {a : ℝ} (ha : 8 * a + 1 ≠ 0) : (horodeckiState a).trace = 1 := by
  rw [horodeckiState_def, Matrix.trace_smul, trace_horodeckiUnnorm, Complex.real_smul,
    ← Complex.ofReal_mul, inv_mul_cancel₀ ha, Complex.ofReal_one]

private def hVec0 : (Fin 2 → Fin 3) → ℂ :=
  fun x ↦ if x 0 = x 1 then 1 else 0

private def twoEntryVec (c d : ℝ) : (Fin 2 → Fin 3) → ℂ :=
  fun x ↦
    if x = ![2, 0] then (Real.sqrt c : ℂ)
    else if x = ![2, 2] then (Real.sqrt d : ℂ)
    else 0

private def hVec1 (a : ℝ) : (Fin 2 → Fin 3) → ℂ :=
  twoEntryVec ((1 + a) / 2) ((1 - a) / 2)

private def hDiagRest : Matrix (Fin 2 → Fin 3) (Fin 2 → Fin 3) ℂ :=
  pureProjector (Pi.single ![0, 1] 1) + pureProjector (Pi.single ![0, 2] 1) +
    pureProjector (Pi.single ![1, 0] 1) + pureProjector (Pi.single ![1, 2] 1) +
    pureProjector (Pi.single ![2, 1] 1)

private lemma pureProjector_piSingle_ne {m : Type*} [DecidableEq m] {x y z : m} (hxy : x ≠ y) :
    pureProjector (Pi.single z (1 : ℂ)) x y = 0 := by
  simp only [pureProjector_apply, Pi.single_apply]
  by_cases hxz : x = z
  · subst hxz; simp [hxy.symm]
  · simp [hxz]

private lemma hDiagRest_apply (x y : Fin 2 → Fin 3) :
    hDiagRest x y = if x = y ∧ x 0 ≠ x 1 ∧ x ≠ ![2, 0] then 1 else 0 := by
  by_cases hxy : x = y
  · subst hxy
    rcases fin2_fin3_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hDiagRest, pureProjector_apply]
  · simp only [hDiagRest, Matrix.add_apply, pureProjector_piSingle_ne hxy, add_zero, hxy,
      false_and, ↓reduceIte]

private lemma pureProjector_twoEntryVec_apply {c d : ℝ} (hc0 : 0 ≤ c) (hd0 : 0 ≤ d)
    (x y : Fin 2 → Fin 3) :
    pureProjector (twoEntryVec c d) x y =
      if x = ![2, 0] ∧ y = ![2, 0] then (c : ℂ)
      else if x = ![2, 2] ∧ y = ![2, 2] then (d : ℂ)
      else if (x = ![2, 0] ∧ y = ![2, 2]) ∨ (x = ![2, 2] ∧ y = ![2, 0]) then
        ((Real.sqrt (c * d) : ℝ) : ℂ)
      else 0 := by
  have hc2 : (Real.sqrt c : ℂ) * (Real.sqrt c : ℂ) = (c : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc0]
  have hd2 : (Real.sqrt d : ℂ) * (Real.sqrt d : ℂ) = (d : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hd0]
  have hcd : (Real.sqrt c : ℂ) * (Real.sqrt d : ℂ) = ((Real.sqrt (c * d) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.sqrt_mul hc0]
  have hdc : (Real.sqrt d : ℂ) * (Real.sqrt c : ℂ) = ((Real.sqrt (c * d) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, mul_comm, Real.sqrt_mul hc0]
  have hne68 : (![2, 0] : Fin 2 → Fin 3) ≠ ![2, 2] := by decide
  rw [pureProjector_apply]
  dsimp only [twoEntryVec]
  by_cases hx6 : x = ![2, 0]
  · subst hx6
    by_cases hy6 : y = ![2, 0]
    · subst hy6; simp [hc2]
    · by_cases hy8 : y = ![2, 2]
      · subst hy8; simp [hne68, hne68.symm, hcd]
      · simp [hy6, hy8]
  · by_cases hx8 : x = ![2, 2]
    · subst hx8
      by_cases hy6 : y = ![2, 0]
      · subst hy6; simp [hx6, hne68, hdc]
      · by_cases hy8 : y = ![2, 2]
        · subst hy8; simp [hx6, hd2]
        · simp [hx6, hy6, hy8]
    · simp [hx6, hx8]

private lemma pureProjector_hVec1_apply {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (x y : Fin 2 → Fin 3) :
    pureProjector (hVec1 a) x y =
      if x = ![2, 0] ∧ y = ![2, 0] then (((1 + a) / 2 : ℝ) : ℂ)
      else if x = ![2, 2] ∧ y = ![2, 2] then (((1 - a) / 2 : ℝ) : ℂ)
      else if (x = ![2, 0] ∧ y = ![2, 2]) ∨ (x = ![2, 2] ∧ y = ![2, 0]) then
        ((Real.sqrt (1 - a ^ 2) / 2 : ℝ) : ℂ)
      else 0 := by
  rw [hVec1, pureProjector_twoEntryVec_apply (by linarith) (by linarith),
    show ((1 + a) / 2) * ((1 - a) / 2) = (1 - a ^ 2) / 4 by ring,
    Real.sqrt_div (by nlinarith), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma horodeckiUnnorm_eq_sum_pureProjector {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    horodeckiUnnorm a = a • pureProjector hVec0 + a • hDiagRest + pureProjector (hVec1 a) := by
  have hne68 : (![2, 0] : Fin 2 → Fin 3) ≠ ![2, 2] := by decide
  ext x y
  rw [horodeckiUnnorm_apply, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, Complex.real_smul, Complex.real_smul, hDiagRest_apply,
    pureProjector_hVec1_apply ha0 ha1, pureProjector_apply]
  dsimp only [hVec0]
  by_cases hx6 : x = ![2, 0]
  · subst hx6
    by_cases hy6 : y = ![2, 0]
    · subst hy6; simp
    · by_cases hy8 : y = ![2, 2]
      · subst hy8; simp [hne68]
      · simp [hy6, hy8, eq_comm]
  · by_cases hx8 : x = ![2, 2]
    · subst hx8
      have h22 : ((![2, 2] : Fin 2 → Fin 3) 0) = ![2, 2] 1 := rfl
      by_cases hy6 : y = ![2, 0]
      · subst hy6; simp [hne68.symm, h22]
      · by_cases hy8 : y = ![2, 2]
        · subst hy8; simp [hne68.symm, h22]; ring
        · by_cases hy01 : y 0 = y 1 <;> simp [hy6, hy8, h22, hy01, eq_comm]
    · by_cases hy6 : y = ![2, 0]
      · subst hy6
        by_cases hx01 : x 0 = x 1 <;> simp [hx6, hx8, hx01]
      · by_cases hy8 : y = ![2, 2]
        · subst hy8
          have h22 : ((![2, 2] : Fin 2 → Fin 3) 0) = ![2, 2] 1 := rfl
          by_cases hx01 : x 0 = x 1 <;> simp [hx6, hx8, h22, hx01]
        · by_cases hx01 : x 0 = x 1 <;> by_cases hy01 : y 0 = y 1 <;> by_cases hxy : x = y <;>
            simp [hx6, hx8, hy6, hy8, hx01, hy01, hxy]

/-- For `0 ≤ a ≤ 1`, `horodeckiUnnorm a` is positive semidefinite. -/
theorem posSemidef_horodeckiUnnorm {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (horodeckiUnnorm a).PosSemidef := by
  rw [horodeckiUnnorm_eq_sum_pureProjector ha0 ha1]
  have hdiag : hDiagRest.PosSemidef := by
    dsimp [hDiagRest]
    exact ((((posSemidef_pureProjector _).add (posSemidef_pureProjector _)).add
      (posSemidef_pureProjector _)).add (posSemidef_pureProjector _)).add
      (posSemidef_pureProjector _)
  exact (((posSemidef_pureProjector hVec0).smul ha0).add (hdiag.smul ha0)).add
    (posSemidef_pureProjector (hVec1 a))

/-- For `0 ≤ a ≤ 1`, `horodeckiState a` is a density matrix. -/
theorem isDensityMatrix_horodeckiState {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (horodeckiState a).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff, horodeckiState_def]
  exact ⟨(posSemidef_horodeckiUnnorm ha0 ha1).smul (by positivity),
    by rw [← horodeckiState_def]; exact trace_horodeckiState (by linarith)⟩

private def hPTDiag : Matrix (Fin 2 → Fin 3) (Fin 2 → Fin 3) ℂ :=
  pureProjector (Pi.single ![0, 0] 1) + pureProjector (Pi.single ![1, 1] 1)

private def hPTSwap : Matrix (Fin 2 → Fin 3) (Fin 2 → Fin 3) ℂ :=
  pureProjector (Pi.single ![0, 1] 1 + Pi.single ![1, 0] 1) +
    pureProjector (Pi.single ![0, 2] 1 + Pi.single ![2, 0] 1) +
    pureProjector (Pi.single ![1, 2] 1 + Pi.single ![2, 1] 1)

private def hVec2 (a : ℝ) : (Fin 2 → Fin 3) → ℂ :=
  twoEntryVec ((1 - a) / 2) ((1 + a) / 2)

private lemma hPTDiag_apply (x y : Fin 2 → Fin 3) :
    hPTDiag x y = if x = y ∧ (x = ![0, 0] ∨ x = ![1, 1]) then 1 else 0 := by
  by_cases hxy : x = y
  · subst hxy
    rcases fin2_fin3_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hPTDiag, pureProjector_apply]
  · simp only [hPTDiag, Matrix.add_apply, pureProjector_piSingle_ne hxy, add_zero, hxy,
      false_and, ↓reduceIte]

private lemma hPTSwap_apply (x y : Fin 2 → Fin 3) :
    hPTSwap x y = if x 0 ≠ x 1 ∧ (x = y ∨ (x 0 = y 1 ∧ y 0 = x 1)) then 1 else 0 := by
  by_cases hc : x 0 ≠ x 1 ∧ (x = y ∨ (x 0 = y 1 ∧ y 0 = x 1))
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]
    have hy : y = x ∨ y = ![x 1, x 0] := by
      rcases hc.2 with rfl | ⟨h0, h1⟩
      · exact Or.inl rfl
      · exact Or.inr ((fin2_fin3_eq_iff _ _).mpr ⟨h1, h0.symm⟩)
    rcases hy with hyx | hyx <;>
    · subst y
      rcases fin2_fin3_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try exact absurd rfl hc.1
      all_goals simp [hPTSwap, pureProjector_apply]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
    have hzero : ∀ a b : Fin 2 → Fin 3, a 0 ≠ a 1 → b 0 = a 1 → b 1 = a 0 →
        pureProjector (Pi.single a 1 + Pi.single b 1) x y = 0 := by
      intro a b hab hba0 hba1
      have hba : b 0 ≠ b 1 := by rw [hba0, hba1]; exact hab.symm
      rw [pureProjector_apply, Pi.add_apply, Pi.add_apply]
      by_cases hxab : x = a ∨ x = b
      · have hyab : ¬(y = a ∨ y = b) := by
          rintro (rfl | rfl)
          · rcases hxab with rfl | rfl
            · exact hc ⟨hab, Or.inl rfl⟩
            · exact hc ⟨hba, Or.inr ⟨hba0, hba1.symm⟩⟩
          · rcases hxab with rfl | rfl
            · exact hc ⟨hab, Or.inr ⟨hba1.symm, hba0⟩⟩
            · exact hc ⟨hba, Or.inl rfl⟩
        have hy0 : (Pi.single a (1 : ℂ) + Pi.single b 1 : (Fin 2 → Fin 3) → ℂ) y = 0 := by
          rcases not_or.mp hyab with ⟨hya, hyb⟩
          rw [Pi.add_apply, Pi.single_apply, Pi.single_apply,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hya),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hyb), add_zero]
        rw [Pi.add_apply] at hy0
        rw [hy0, star_zero, mul_zero]
      · have hx0 : (Pi.single a (1 : ℂ) + Pi.single b 1 : (Fin 2 → Fin 3) → ℂ) x = 0 := by
          rcases not_or.mp hxab with ⟨hxa, hxb⟩
          rw [Pi.add_apply, Pi.single_apply, Pi.single_apply,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hxa),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hxb), add_zero]
        rw [Pi.add_apply] at hx0
        rw [hx0, zero_mul]
    dsimp [hPTSwap]
    rw [hzero ![0, 1] ![1, 0] (by decide) rfl rfl,
      hzero ![0, 2] ![2, 0] (by decide) rfl rfl,
      hzero ![1, 2] ![2, 1] (by decide) rfl rfl, add_zero, add_zero]

private lemma pureProjector_hVec2_apply {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (x y : Fin 2 → Fin 3) :
    pureProjector (hVec2 a) x y =
      if x = ![2, 0] ∧ y = ![2, 0] then (((1 - a) / 2 : ℝ) : ℂ)
      else if x = ![2, 2] ∧ y = ![2, 2] then (((1 + a) / 2 : ℝ) : ℂ)
      else if (x = ![2, 0] ∧ y = ![2, 2]) ∨ (x = ![2, 2] ∧ y = ![2, 0]) then
        ((Real.sqrt (1 - a ^ 2) / 2 : ℝ) : ℂ)
      else 0 := by
  rw [hVec2, pureProjector_twoEntryVec_apply (by linarith) (by linarith),
    show ((1 - a) / 2) * ((1 + a) / 2) = (1 - a ^ 2) / 4 by ring,
    Real.sqrt_div (by nlinarith), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma pt_cond1 (x₀ x₁ y₀ y₁ : Fin 3) :
    (((x₀ = 2 ∧ y₁ = 0) ∧ (y₀ = 2 ∧ x₁ = 0)) ∨
      ((x₀ = 2 ∧ y₁ = 2) ∧ (y₀ = 2 ∧ x₁ = 2))) ↔
    (((x₀ = 2 ∧ x₁ = 0) ∧ (y₀ = 2 ∧ y₁ = 0)) ∨
      ((x₀ = 2 ∧ x₁ = 2) ∧ (y₀ = 2 ∧ y₁ = 2))) := by
  revert x₀ x₁ y₀ y₁; decide

private lemma pt_cond2 (x₀ x₁ y₀ y₁ : Fin 3) :
    (((x₀ = 2 ∧ y₁ = 0) ∧ (y₀ = 2 ∧ x₁ = 2)) ∨
      ((x₀ = 2 ∧ y₁ = 2) ∧ (y₀ = 2 ∧ x₁ = 0))) ↔
    (((x₀ = 2 ∧ x₁ = 0) ∧ (y₀ = 2 ∧ y₁ = 2)) ∨
      ((x₀ = 2 ∧ x₁ = 2) ∧ (y₀ = 2 ∧ y₁ = 0))) := by
  revert x₀ x₁ y₀ y₁; decide

private lemma pt_cond3 (x₀ x₁ y₀ y₁ : Fin 3) :
    ((x₀ = y₀ ∧ y₁ = x₁) ∨ (x₀ = y₁ ∧ y₀ = x₁)) ↔
    ((x₀ = y₀ ∧ x₁ = y₁) ∨ (x₀ = y₁ ∧ y₀ = x₁)) := by
  revert x₀ x₁ y₀ y₁; decide

private lemma partialTransposeB_horodeckiUnnorm_eq {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    partialTransposeB (fun _ : Fin 2 ↦ Fin 3) (horodeckiUnnorm a) =
      a • hPTDiag + a • hPTSwap + pureProjector (hVec2 a) := by
  ext x y
  rw [partialTransposeB_apply, horodeckiUnnorm_apply, Matrix.add_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul, Complex.real_smul,
    hPTDiag_apply, hPTSwap_apply, pureProjector_hVec2_apply ha0 ha1]
  have h1 : ((Function.update x 1 (y 1) = ![2, 0] ∧ Function.update y 1 (x 1) = ![2, 0]) ∨
      (Function.update x 1 (y 1) = ![2, 2] ∧ Function.update y 1 (x 1) = ![2, 2])) ↔
      ((x = ![2, 0] ∧ y = ![2, 0]) ∨ (x = ![2, 2] ∧ y = ![2, 2])) := by
    simp only [fin2_fin3_eq_iff, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Function.update_self, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact pt_cond1 (x 0) (x 1) (y 0) (y 1)
  have h2 : ((Function.update x 1 (y 1) = ![2, 0] ∧ Function.update y 1 (x 1) = ![2, 2]) ∨
      (Function.update x 1 (y 1) = ![2, 2] ∧ Function.update y 1 (x 1) = ![2, 0])) ↔
      ((x = ![2, 0] ∧ y = ![2, 2]) ∨ (x = ![2, 2] ∧ y = ![2, 0])) := by
    simp only [fin2_fin3_eq_iff, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Function.update_self, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact pt_cond2 (x 0) (x 1) (y 0) (y 1)
  have h3 : (Function.update x 1 (y 1) = Function.update y 1 (x 1) ∨
      (Function.update x 1 (y 1) 0 = Function.update x 1 (y 1) 1 ∧
        Function.update y 1 (x 1) 0 = Function.update y 1 (x 1) 1)) ↔
      (x = y ∨ (x 0 = y 1 ∧ y 0 = x 1)) := by
    simp only [fin2_fin3_eq_iff, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Function.update_self]
    exact pt_cond3 (x 0) (x 1) (y 0) (y 1)
  simp only [h1, h2, h3]
  by_cases hc1 : x = ![2, 0] ∧ y = ![2, 0]
  · rcases hc1 with ⟨rfl, rfl⟩
    simp; ring
  · by_cases hc2 : x = ![2, 2] ∧ y = ![2, 2]
    · rcases hc2 with ⟨rfl, rfl⟩
      simp [show (![2, 2] : Fin 2 → Fin 3) ≠ ![2, 0] by decide,
        show (![2, 2] : Fin 2 → Fin 3) ≠ ![0, 0] by decide,
        show (![2, 2] : Fin 2 → Fin 3) ≠ ![1, 1] by decide]
    · by_cases hc3 : (x = ![2, 0] ∧ y = ![2, 2]) ∨ (x = ![2, 2] ∧ y = ![2, 0])
      · rcases hc3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [show (![2, 0] : Fin 2 → Fin 3) ≠ ![2, 2] by decide,
            show (![2, 2] : Fin 2 → Fin 3) ≠ ![2, 0] by decide]
      · have hc12 : ¬((x = ![2, 0] ∧ y = ![2, 0]) ∨ (x = ![2, 2] ∧ y = ![2, 2])) :=
          fun h ↦ h.elim hc1 hc2
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc12,
          ite_eq_right_iff.mpr fun h ↦ absurd h hc3,
          ite_eq_right_iff.mpr fun h ↦ absurd h hc1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hc2,
          ite_eq_right_iff.mpr fun h ↦ absurd h hc3, add_zero]
        by_cases hP : x = y ∨ (x 0 = y 1 ∧ y 0 = x 1)
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hP h]
          by_cases hx01 : x 0 = x 1
          · have hxy : x = y := by
              rcases hP with rfl | ⟨h01, h10⟩
              · rfl
              · exact (fin2_fin3_eq_iff _ _).mpr ⟨hx01.trans h10.symm, hx01.symm.trans h01⟩
            have hx0011 : x = ![0, 0] ∨ x = ![1, 1] := by
              rcases fin2_fin3_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact absurd hx01 (by decide)
              · exact absurd hx01 (by decide)
              · exact absurd hx01 (by decide)
              · exact Or.inr rfl
              · exact absurd hx01 (by decide)
              · exact absurd hx01 (by decide)
              · exact absurd hx01 (by decide)
              · exact absurd ⟨hxy ▸ rfl, hxy.symm ▸ rfl⟩ hc2
            have hdiag : x = y ∧ (x = ![0, 0] ∨ x = ![1, 1]) := ⟨hxy, hx0011⟩
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hdiag h,
              ite_eq_right_iff.mpr fun h ↦ absurd hx01 h.1]
            ring
          · have hndiag : ¬(x = y ∧ (x = ![0, 0] ∨ x = ![1, 1])) := by
              rintro ⟨_, rfl | rfl⟩ <;> exact hx01 rfl
            have hswap : x 0 ≠ x 1 ∧ (x = y ∨ (x 0 = y 1 ∧ y 0 = x 1)) := ⟨hx01, hP⟩
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hndiag,
              ite_eq_left_iff.mpr fun h ↦ absurd hswap h]
            ring
        · have hndiag : ¬(x = y ∧ (x = ![0, 0] ∨ x = ![1, 1])) := fun h ↦ hP (Or.inl h.1)
          have hnswap : ¬(x 0 ≠ x 1 ∧ (x = y ∨ (x 0 = y 1 ∧ y 0 = x 1))) := fun h ↦ hP h.2
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hP,
            ite_eq_right_iff.mpr fun h ↦ absurd h hndiag,
            ite_eq_right_iff.mpr fun h ↦ absurd h hnswap]
          ring

/-- For `0 ≤ a ≤ 1`, `horodeckiUnnorm a` satisfies `IsPPT`. -/
theorem isPPT_horodeckiUnnorm {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    IsPPT (fun _ : Fin 2 ↦ Fin 3) (horodeckiUnnorm a) := by
  rw [isPPT_iff]
  refine ⟨posSemidef_horodeckiUnnorm ha0 ha1, ?_⟩
  rw [partialTransposeB_horodeckiUnnorm_eq ha0 ha1]
  have hd : hPTDiag.PosSemidef :=
    (posSemidef_pureProjector _).add (posSemidef_pureProjector _)
  have hs : hPTSwap.PosSemidef :=
    ((posSemidef_pureProjector _).add (posSemidef_pureProjector _)).add
      (posSemidef_pureProjector _)
  exact (Matrix.PosSemidef.add (hd.smul ha0) (hs.smul ha0)).add
    (posSemidef_pureProjector (hVec2 a))

/-- For `0 ≤ a ≤ 1`, `horodeckiState a` satisfies `IsPPT`. -/
theorem isPPT_horodeckiState {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    IsPPT (fun _ : Fin 2 ↦ Fin 3) (horodeckiState a) := by
  rw [horodeckiState_def]
  exact (isPPT_horodeckiUnnorm ha0 ha1).smul (by positivity)

end HorodeckiDef

/-! ### 3. Bound entanglement for `0 < a < 1` via kernel orthogonality -/

section BoundEntanglement

private lemma star_dotProduct_pureProjector_mulVec {m : Type*} [Fintype m] (w v : m → ℂ) :
    star v ⬝ᵥ (pureProjector w *ᵥ v) = ((‖star v ⬝ᵥ w‖ ^ 2 : ℝ) : ℂ) := by
  have h : star v ⬝ᵥ (pureProjector w *ᵥ v) = (star v ⬝ᵥ w) * star (star v ⬝ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, pureProjector_apply, Pi.star_apply, star_sum,
      star_mul', star_star]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma star_dotProduct_piSingle {m : Type*} [Fintype m] [DecidableEq m]
    (v : m → ℂ) (z : m) :
    star v ⬝ᵥ Pi.single z (1 : ℂ) = star (v z) := by
  simp [dotProduct, Pi.single_apply]

private lemma dotProduct_eq_zero_of_convex_psd {m κ : Type*} [Fintype m] [Fintype κ]
    {M : Matrix m m ℂ} {w : κ → ℝ} {S : κ → Matrix m m ℂ}
    (hw_nn : ∀ j, 0 ≤ w j) (hS : ∀ j, (S j).PosSemidef) (hM : M = ∑ j, w j • S j)
    {j₀ : κ} (hj₀ : 0 < w j₀) {ψ u : m → ℂ} (hSj₀ : S j₀ = pureProjector ψ)
    (hu : star u ⬝ᵥ (M *ᵥ u) = 0) :
    star u ⬝ᵥ ψ = 0 := by
  have hsum_mv : M *ᵥ u = ∑ j, (w j : ℂ) • (S j *ᵥ u) := by
    rw [hM, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_mulVec]
    rfl
  have hre : 0 = ∑ j, w j * (star u ⬝ᵥ (S j *ᵥ u)).re := by
    have h0 := congrArg Complex.re hu
    rw [hsum_mv, dotProduct_sum] at h0
    simp only [dotProduct_smul, smul_eq_mul, Complex.zero_re, Complex.re_sum,
      Complex.re_ofReal_mul] at h0
    exact h0.symm
  have hnn : ∀ j ∈ (Finset.univ : Finset κ), 0 ≤ w j * (star u ⬝ᵥ (S j *ᵥ u)).re := fun j _ ↦ by
    have hpsd := (hS j).dotProduct_mulVec_nonneg u
    exact mul_nonneg (hw_nn j) (Complex.le_def.mp hpsd).1
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hre.symm j₀ (Finset.mem_univ j₀)
  have hj_re : (star u ⬝ᵥ (S j₀ *ᵥ u)).re = 0 := (mul_eq_zero.mp hterm).resolve_left hj₀.ne'
  rw [hSj₀, star_dotProduct_pureProjector_mulVec, Complex.ofReal_re, sq_eq_zero_iff,
    norm_eq_zero] at hj_re
  exact hj_re

private lemma horodecki_kernel_u_vanish {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {u : (Fin 2 → Fin 3) → ℂ} (h0 : star u ⬝ᵥ hVec0 = 0)
    (h1 : u ![0, 1] = 0) (h2 : u ![0, 2] = 0) (h3 : u ![1, 0] = 0)
    (h5 : u ![1, 2] = 0) (h7 : u ![2, 1] = 0) (hv1 : star u ⬝ᵥ hVec1 a = 0) :
    star u ⬝ᵥ (horodeckiUnnorm a *ᵥ u) = 0 := by
  rw [horodeckiUnnorm_eq_sum_pureProjector ha0 ha1, Matrix.add_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_add, dotProduct_smul,
    dotProduct_smul, star_dotProduct_pureProjector_mulVec, star_dotProduct_pureProjector_mulVec,
    h0, hv1, norm_zero, zero_pow two_ne_zero, Complex.ofReal_zero, smul_zero, add_zero, zero_add]
  dsimp [hDiagRest]
  simp only [Matrix.add_mulVec, dotProduct_add, star_dotProduct_pureProjector_mulVec]
  have hp : ∀ z : Fin 2 → Fin 3, u z = 0 → star u ⬝ᵥ Pi.single z (1 : ℂ) = 0 := fun z hz ↦ by
    rw [star_dotProduct_piSingle, hz, star_zero]
  rw [hp _ h1, hp _ h2, hp _ h3, hp _ h5, hp _ h7]
  simp

private lemma horodecki_pt_kernel_v_vanish {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {v : (Fin 2 → Fin 3) → ℂ} (h0 : v ![0, 0] = 0) (h4 : v ![1, 1] = 0)
    (h13 : v ![0, 1] + v ![1, 0] = 0) (h26 : v ![0, 2] + v ![2, 0] = 0)
    (h57 : v ![1, 2] + v ![2, 1] = 0) (hv2 : star v ⬝ᵥ hVec2 a = 0) :
    star v ⬝ᵥ (partialTransposeB (fun _ : Fin 2 ↦ Fin 3) (horodeckiUnnorm a) *ᵥ v) = 0 := by
  rw [partialTransposeB_horodeckiUnnorm_eq ha0 ha1, Matrix.add_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_add, dotProduct_smul,
    dotProduct_smul, star_dotProduct_pureProjector_mulVec, hv2, norm_zero, zero_pow two_ne_zero,
    Complex.ofReal_zero, add_zero]
  have hd : star v ⬝ᵥ (hPTDiag *ᵥ v) = 0 := by
    dsimp [hPTDiag]
    rw [Matrix.add_mulVec, dotProduct_add, star_dotProduct_pureProjector_mulVec,
      star_dotProduct_pureProjector_mulVec, star_dotProduct_piSingle, star_dotProduct_piSingle,
      h0, h4, star_zero]
    simp
  have hs : star v ⬝ᵥ (hPTSwap *ᵥ v) = 0 := by
    dsimp [hPTSwap]
    simp only [Matrix.add_mulVec, dotProduct_add, star_dotProduct_pureProjector_mulVec]
    have hpair : ∀ p q : Fin 2 → Fin 3, v p + v q = 0 →
        star v ⬝ᵥ Pi.single p (1 : ℂ) + star v ⬝ᵥ Pi.single q 1 = 0 := fun p q hpqv ↦ by
      rw [star_dotProduct_piSingle, star_dotProduct_piSingle, ← star_add, hpqv, star_zero]
    rw [hpair _ _ h13, hpair _ _ h26, hpair _ _ h57]
    simp
  rw [hd, hs, smul_zero, add_zero]

private lemma horodecki_kernel_equations_imp_zero {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {x y : Fin 3 → ℂ}
    (heq1 : x 0 * y 0 = x 1 * y 1)
    (heq2 : (Real.sqrt ((1 + a) / 2) : ℂ) * (x 0 * y 0) +
        (Real.sqrt ((1 - a) / 2) : ℂ) * (x 2 * y 0) -
        (Real.sqrt ((1 + a) / 2) : ℂ) * (x 2 * y 2) = 0)
    (heq3 : x 0 * star (y 1) = x 1 * star (y 0))
    (heq4 : x 1 * star (y 2) = x 2 * star (y 1))
    (heq5 : -((Real.sqrt ((1 + a) / 2) : ℂ) * (x 0 * star (y 2))) +
        (Real.sqrt ((1 + a) / 2) : ℂ) * (x 2 * star (y 0)) -
        (Real.sqrt ((1 - a) / 2) : ℂ) * (x 2 * star (y 2)) = 0) :
    x = 0 ∨ y = 0 := by
  set c : ℂ := (Real.sqrt ((1 + a) / 2) : ℂ)
  set d : ℂ := (Real.sqrt ((1 - a) / 2) : ℂ)
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne'
  have hd_ne : d ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne'
  have hc_star : star c = c := by simp [c]
  have hd_star : star d = d := by simp [d]
  have hx_eq : ∀ u : Fin 3 → ℂ, u 0 = 0 → u 1 = 0 → u 2 = 0 → u = 0 := fun u h0 h1 h2 ↦ by
    ext i; fin_cases i <;> assumption
  by_cases hx1 : x 1 = 0
  · rw [hx1, zero_mul] at heq1 heq3 heq4
    by_cases hy0 : y 0 = 0
    · rw [hy0, mul_zero, mul_zero, zero_add, sub_eq_zero] at heq2
      have hx2y2 : x 2 = 0 ∨ y 2 = 0 := by
        simpa [hc_ne, mul_assoc] using heq2
      rw [hy0, star_zero, mul_zero, mul_zero, add_zero] at heq5
      by_cases hy2 : y 2 = 0
      · by_cases hy1 : y 1 = 0
        · exact Or.inr (hx_eq y hy0 hy1 hy2)
        · have hs1 : star (y 1) ≠ 0 := fun h ↦ hy1 (star_eq_zero.mp h)
          have hx0 : x 0 = 0 := (mul_eq_zero.mp heq3).resolve_right hs1
          have hx2 : x 2 = 0 := (mul_eq_zero.mp heq4.symm).resolve_right hs1
          exact Or.inl (hx_eq x hx0 hx1 hx2)
      · have hx2 : x 2 = 0 := hx2y2.resolve_right hy2
        rw [hx2, zero_mul, mul_zero, sub_zero, neg_eq_zero, mul_eq_zero, mul_eq_zero] at heq5
        have hs2 : star (y 2) ≠ 0 := fun h ↦ hy2 (star_eq_zero.mp h)
        have hx0 : x 0 = 0 := ((heq5.resolve_left hc_ne).resolve_right hs2)
        exact Or.inl (hx_eq x hx0 hx1 hx2)
    · have hx0 : x 0 = 0 := (mul_eq_zero.mp heq1).resolve_right hy0
      rw [hx0, zero_mul, mul_zero] at heq2 heq5
      rw [zero_add] at heq2
      rw [neg_zero, zero_add] at heq5
      by_cases hx2 : x 2 = 0
      · exact Or.inl (hx_eq x hx0 hx1 hx2)
      · have hdy0 : d * y 0 = c * y 2 := by
          have : x 2 * (d * y 0 - c * y 2) = 0 := by linear_combination heq2
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hx2)
        have hcy0 : c * star (y 0) = d * star (y 2) := by
          have : x 2 * (c * star (y 0) - d * star (y 2)) = 0 := by linear_combination heq5
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hx2)
        have hdy0s : d * star (y 0) = c * star (y 2) := by
          have h := congrArg star hdy0
          simpa [star_mul', hc_star, hd_star] using h
        have hcd2 : (c ^ 2 - d ^ 2) * star (y 0) = 0 := by
          calc
            (c ^ 2 - d ^ 2) * star (y 0)
                = c * (c * star (y 0)) - d * (d * star (y 0)) := by ring
            _ = c * (d * star (y 2)) - d * (c * star (y 2)) := by rw [hcy0, hdy0s]
            _ = 0 := by ring
        have hcd_ne : c ^ 2 - d ^ 2 ≠ 0 := by
          have hsq : c ^ 2 - d ^ 2 = (a : ℂ) := by
            dsimp [c, d]
            rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith),
              Real.sq_sqrt (by linarith)]
            push_cast; ring
          rw [hsq]; exact Complex.ofReal_ne_zero.mpr ha0.ne'
        have hy0s : star (y 0) = 0 := (mul_eq_zero.mp hcd2).resolve_left hcd_ne
        exact absurd (star_eq_zero.mp hy0s) hy0
  · right
    have hcross : x 1 * (x 0 * star (y 2) - x 2 * star (y 0)) = 0 := by
      calc
        x 1 * (x 0 * star (y 2) - x 2 * star (y 0))
            = x 0 * (x 1 * star (y 2)) - x 2 * (x 1 * star (y 0)) := by ring
        _ = x 0 * (x 2 * star (y 1)) - x 2 * (x 0 * star (y 1)) := by rw [heq4, heq3]
        _ = 0 := by ring
    have h02 : x 0 * star (y 2) = x 2 * star (y 0) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hcross).resolve_left hx1)
    have hdx2y2 : d * (x 2 * star (y 2)) = 0 := by linear_combination -heq5 - c * h02
    have hx2y2 : x 2 = 0 ∨ y 2 = 0 := by
      rcases mul_eq_zero.mp ((mul_eq_zero.mp hdx2y2).resolve_left hd_ne) with h | h
      · exact Or.inl h
      · exact Or.inr (star_eq_zero.mp h)
    have hzero_x2 : x 2 = 0 → y = 0 := fun hx2 ↦ by
      rw [hx2, zero_mul] at heq4
      have hy2 : y 2 = 0 := star_eq_zero.mp ((mul_eq_zero.mp heq4).resolve_left hx1)
      simp only [hx2, zero_mul, mul_zero, add_zero, sub_zero] at heq2
      rcases mul_eq_zero.mp ((mul_eq_zero.mp heq2).resolve_left hc_ne) with hx0 | hy0
      · rw [hx0, zero_mul] at heq1 heq3
        have hy1 : y 1 = 0 := (mul_eq_zero.mp heq1.symm).resolve_left hx1
        have hy0 : y 0 = 0 := star_eq_zero.mp ((mul_eq_zero.mp heq3.symm).resolve_left hx1)
        exact hx_eq y hy0 hy1 hy2
      · rw [hy0, mul_zero] at heq1
        have hy1 : y 1 = 0 := (mul_eq_zero.mp heq1.symm).resolve_left hx1
        exact hx_eq y hy0 hy1 hy2
    rcases hx2y2 with hx2 | hy2
    · exact hzero_x2 hx2
    · rw [hy2, star_zero, mul_zero] at heq4
      rcases mul_eq_zero.mp heq4.symm with hx2 | hy1s
      · exact hzero_x2 hx2
      · have hy1 : y 1 = 0 := star_eq_zero.mp hy1s
        rw [hy1, star_zero, mul_zero] at heq3
        have hy0 : y 0 = 0 := star_eq_zero.mp ((mul_eq_zero.mp heq3.symm).resolve_left hx1)
        exact hx_eq y hy0 hy1 hy2

/-- For `0 < a < 1`, the Horodecki `3 × 3` state `horodeckiState a` is `2`-entangled (hence
bound entangled, since it also satisfies `IsPPT`). -/
theorem isKEntangled_horodeckiState {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    IsKEntangled (fun _ : Fin 2 ↦ Fin 3) 2 (horodeckiState a) := by
  let α : Fin 2 → Type := fun _ ↦ Fin 3
  refine isKEntangled_iff.mpr ⟨isDensityMatrix_horodeckiState ha0.le ha1.le, fun hmem ↦ ?_⟩
  rw [mem_kSeparableStates_iff] at hmem
  obtain ⟨κ, _, w, σ, hw_nn, hw_sum, hσ_mem, hdecomp⟩ :=
    mem_convexHull_iff_exists_fintype.mp hmem
  have hex_pos : ∃ j₀ : κ, 0 < w j₀ := by
    by_contra hall; push Not at hall
    have hle : ∑ j : κ, w j ≤ 0 := Finset.sum_nonpos fun j _ ↦ hall j
    linarith
  obtain ⟨j₀, hj₀⟩ := hex_pos
  have hσ_dm : ∀ j, (σ j).IsDensityMatrix := fun j ↦
    isDensityMatrix_of_mem_kSeparablePureStates (hσ_mem j)
  have hσ_psd : ∀ j, (σ j).PosSemidef := fun j ↦ (hσ_dm j).posSemidef
  have hσ_pt_psd : ∀ j, (partialTransposeB α (σ j)).PosSemidef := fun j ↦
    (isPPT_iff.mp (isPPT_of_mem_kSeparableStates
      (kSeparablePureStates_subset_kSeparableStates α 2 (hσ_mem j)))).2
  have hcard : IsKSeparablePure α (Fintype.card (Fin 2)) (σ j₀) := by
    simpa [Fintype.card_fin] using mem_kSeparablePureStates_iff.mp (hσ_mem j₀)
  obtain ⟨φ, hφ_norm, hσj₀⟩ := (isKSeparablePure_card_iff α (σ j₀)).mp hcard
  let ψ : (Fin 2 → Fin 3) → ℂ := fun z ↦ φ 0 (z 0) * φ 1 (z 1)
  have hσj₀' : σ j₀ = pureProjector ψ := by
    rw [hσj₀, ← pureProjector_prod_eq_piKronecker]
    congr 1; funext z; exact Fin.prod_univ_two _
  have hptj₀ : partialTransposeB α (σ j₀) =
      pureProjector (fun z ↦ φ 0 (z 0) * star (φ 1 (z 1))) := by
    rw [hσj₀']; exact partialTransposeB_pureProjector_mul (φ 0) (φ 1)
  have hM_pt : partialTransposeB α (horodeckiState a) =
      ∑ j : κ, w j • partialTransposeB α (σ j) := by
    conv_lhs => rw [← hdecomp]
    rw [partialTransposeB_sum]
    exact Finset.sum_congr rfl fun j _ ↦ partialTransposeB_real_smul α (w j) (σ j)
  have hker_u : ∀ u : (Fin 2 → Fin 3) → ℂ,
      star u ⬝ᵥ (horodeckiUnnorm a *ᵥ u) = 0 → star u ⬝ᵥ ψ = 0 := fun u hu ↦ by
    have hus : star u ⬝ᵥ (horodeckiState a *ᵥ u) = 0 := by
      rw [horodeckiState_def, Matrix.smul_mulVec, dotProduct_smul, hu, smul_zero]
    exact dotProduct_eq_zero_of_convex_psd hw_nn hσ_psd hdecomp.symm hj₀ hσj₀' hus
  have hker_v : ∀ v : (Fin 2 → Fin 3) → ℂ,
      star v ⬝ᵥ (partialTransposeB α (horodeckiUnnorm a) *ᵥ v) = 0 →
      star v ⬝ᵥ (fun z ↦ φ 0 (z 0) * star (φ 1 (z 1))) = 0 := fun v hv ↦ by
    have hvs : star v ⬝ᵥ (partialTransposeB α (horodeckiState a) *ᵥ v) = 0 := by
      rw [horodeckiState_def, partialTransposeB_real_smul, Matrix.smul_mulVec, dotProduct_smul,
        hv, smul_zero]
    exact dotProduct_eq_zero_of_convex_psd hw_nn hσ_pt_psd hM_pt hj₀ hptj₀ hvs
  set c : ℝ := Real.sqrt ((1 + a) / 2)
  set d : ℝ := Real.sqrt ((1 - a) / 2)
  let u₁ : (Fin 2 → Fin 3) → ℂ := Pi.single ![0, 0] 1 - Pi.single ![1, 1] 1
  let u₂ : (Fin 2 → Fin 3) → ℂ :=
    (c : ℂ) • Pi.single ![0, 0] 1 + (d : ℂ) • Pi.single ![2, 0] 1 -
      (c : ℂ) • Pi.single ![2, 2] 1
  let v₁ : (Fin 2 → Fin 3) → ℂ := Pi.single ![0, 1] 1 - Pi.single ![1, 0] 1
  let v₂ : (Fin 2 → Fin 3) → ℂ := Pi.single ![1, 2] 1 - Pi.single ![2, 1] 1
  let v₃ : (Fin 2 → Fin 3) → ℂ :=
    -((c : ℂ) • Pi.single ![0, 2] 1) + (c : ℂ) • Pi.single ![2, 0] 1 -
      (d : ℂ) • Pi.single ![2, 2] 1
  have hdot_u1 : star u₁ ⬝ᵥ ψ = 0 := hker_u u₁ (horodecki_kernel_u_vanish ha0.le ha1.le
    (by simp [u₁, dotProduct, sum_fin2_fin3, hVec0])
    (by simp [u₁]) (by simp [u₁]) (by simp [u₁]) (by simp [u₁]) (by simp [u₁])
    (by
      simp only [u₁, dotProduct, sum_fin2_fin3, hVec1, twoEntryVec, Pi.star_apply, Pi.sub_apply,
        Pi.single_apply]
      simp))
  have hdot_u2 : star u₂ ⬝ᵥ ψ = 0 := hker_u u₂ (horodecki_kernel_u_vanish ha0.le ha1.le
    (by
      simp only [u₂, dotProduct, sum_fin2_fin3, hVec0, Pi.star_apply, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      simp)
    (by simp [u₂]) (by simp [u₂]) (by simp [u₂]) (by simp [u₂]) (by simp [u₂])
    (by
      simp only [u₂, dotProduct, sum_fin2_fin3, hVec1, twoEntryVec, Pi.star_apply, Pi.sub_apply,
        Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      simp [c, d]; ring))
  have hdot_v1 : star v₁ ⬝ᵥ (fun z ↦ φ 0 (z 0) * star (φ 1 (z 1))) = 0 :=
    hker_v v₁ (horodecki_pt_kernel_v_vanish ha0.le ha1.le
      (by simp [v₁]) (by simp [v₁]) (by simp [v₁]) (by simp [v₁]) (by simp [v₁])
      (by
        simp only [v₁, dotProduct, sum_fin2_fin3, hVec2, twoEntryVec, Pi.star_apply, Pi.sub_apply,
          Pi.single_apply]
        simp))
  have hdot_v2 : star v₂ ⬝ᵥ (fun z ↦ φ 0 (z 0) * star (φ 1 (z 1))) = 0 :=
    hker_v v₂ (horodecki_pt_kernel_v_vanish ha0.le ha1.le
      (by simp [v₂]) (by simp [v₂]) (by simp [v₂]) (by simp [v₂]) (by simp [v₂])
      (by
        simp only [v₂, dotProduct, sum_fin2_fin3, hVec2, twoEntryVec, Pi.star_apply, Pi.sub_apply,
          Pi.single_apply]
        simp))
  have hdot_v3 : star v₃ ⬝ᵥ (fun z ↦ φ 0 (z 0) * star (φ 1 (z 1))) = 0 :=
    hker_v v₃ (horodecki_pt_kernel_v_vanish ha0.le ha1.le
      (by simp [v₃]) (by simp [v₃]) (by simp [v₃]) (by simp [v₃]) (by simp [v₃])
      (by
        simp only [v₃, dotProduct, sum_fin2_fin3, hVec2, twoEntryVec, Pi.star_apply, Pi.sub_apply,
          Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        simp [c, d]; ring))
  simp only [u₁, u₂, v₁, v₂, v₃, dotProduct, sum_fin2_fin3, ψ, Pi.star_apply, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.single_apply, smul_eq_mul]
    at hdot_u1 hdot_u2 hdot_v1 hdot_v2 hdot_v3
  have heq1 : φ 0 0 * φ 1 0 = φ 0 1 * φ 1 1 := by
    apply sub_eq_zero.mp; convert hdot_u1 using 1; simp; ring
  have heq2 : (c : ℂ) * (φ 0 0 * φ 1 0) + (d : ℂ) * (φ 0 2 * φ 1 0) -
      (c : ℂ) * (φ 0 2 * φ 1 2) = 0 := by
    convert hdot_u2 using 1; simp; ring
  have heq3 : φ 0 0 * star (φ 1 1) = φ 0 1 * star (φ 1 0) := by
    apply sub_eq_zero.mp; convert hdot_v1 using 1; simp; ring
  have heq4 : φ 0 1 * star (φ 1 2) = φ 0 2 * star (φ 1 1) := by
    apply sub_eq_zero.mp; convert hdot_v2 using 1; simp; ring
  have heq5 : -((c : ℂ) * (φ 0 0 * star (φ 1 2))) + (c : ℂ) * (φ 0 2 * star (φ 1 0)) -
      (d : ℂ) * (φ 0 2 * star (φ 1 2)) = 0 := by
    convert hdot_v3 using 1; simp; ring
  rcases horodecki_kernel_equations_imp_zero ha0 ha1 heq1 heq2 heq3 heq4 heq5 with h0 | h1
  · have h := hφ_norm 0; simp [h0] at h
  · have h := hφ_norm 1; simp [h1] at h

end BoundEntanglement

/-! ### 4. Separability at the boundary parameters `a = 0` and `a = 1` -/

section BoundarySeparable

/-- At `a = 0`, `horodeckiState 0` is a product pure state, hence `2`-separable. -/
theorem horodeckiState_zero_mem_kSeparableStates :
    horodeckiState 0 ∈ kSeparableStates (fun _ : Fin 2 ↦ Fin 3) 2 := by
  let α : Fin 2 → Type := fun _ ↦ Fin 3
  let φ₀ : Fin 3 → ℂ := ![0, 0, 1]
  let φ₁ : Fin 3 → ℂ := ![((1 / Real.sqrt 2 : ℝ) : ℂ), 0, ((1 / Real.sqrt 2 : ℝ) : ℂ)]
  have hnorm : ∀ i : Fin 2, ∑ x : Fin 3, ‖if i = 0 then φ₀ x else φ₁ x‖ ^ 2 = 1 := fun i ↦ by
    fin_cases i
    · simp [φ₀, Fin.sum_univ_three]
    · simp [φ₁, Fin.sum_univ_three, Complex.norm_real]
      norm_num
  have hpure : pureProjector (fun z : Fin 2 → Fin 3 ↦ φ₀ (z 0) * φ₁ (z 1)) ∈
      kSeparablePureStates α 2 := by
    refine mem_kSeparablePureStates_iff.mpr ?_
    have hcard : IsKSeparablePure α (Fintype.card (Fin 2))
        (pureProjector (fun z : Fin 2 → Fin 3 ↦ φ₀ (z 0) * φ₁ (z 1))) := by
      refine (isKSeparablePure_card_iff α _).mpr
        ⟨fun i x ↦ if i = 0 then φ₀ x else φ₁ x, hnorm, ?_⟩
      rw [← pureProjector_prod_eq_piKronecker]
      congr 1; funext z; simp [Fin.prod_univ_two]
    simpa [Fintype.card_fin] using hcard
  have heq : horodeckiState 0 = pureProjector (fun z : Fin 2 → Fin 3 ↦ φ₀ (z 0) * φ₁ (z 1)) := by
    have hinv : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    ext x y
    rw [horodeckiState_apply, horodeckiUnnorm_apply, pureProjector_apply]
    simp only [mul_zero, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Real.sqrt_one, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat, Complex.ofReal_zero]
    rcases fin2_fin3_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases fin2_fin3_cases y with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [φ₀, φ₁, hinv]
  rw [heq]
  exact kSeparablePureStates_subset_kSeparableStates α 2 hpure

private def cubeRootOmega : ℂ :=
  ((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I

private lemma cubeRootOmega_sq :
    cubeRootOmega ^ 2 = ((-1 / 2 : ℝ) : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  have hsq3 : ((Real.sqrt 3 * (1 / 2) : ℝ) : ℂ) ^ 2 = (3 / 4 : ℂ) := by
    rw [← Complex.ofReal_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  dsimp [cubeRootOmega]
  ring_nf
  rw [Complex.I_sq, hsq3]
  push_cast; ring

private lemma cubeRootOmega_cube : cubeRootOmega ^ 3 = 1 := by
  have hsq3 : ((Real.sqrt 3 * (1 / 2) : ℝ) : ℂ) ^ 2 = (3 / 4 : ℂ) := by
    rw [← Complex.ofReal_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [pow_succ, cubeRootOmega_sq, cubeRootOmega]
  ring_nf
  rw [Complex.I_sq, hsq3]
  push_cast; norm_num

private lemma one_add_cubeRootOmega_add_sq : 1 + cubeRootOmega + cubeRootOmega ^ 2 = 0 := by
  rw [cubeRootOmega_sq, cubeRootOmega]; push_cast; ring

private lemma star_cubeRootOmega : star cubeRootOmega = cubeRootOmega ^ 2 := by
  rw [cubeRootOmega_sq, cubeRootOmega, RCLike.star_def, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma norm_cubeRootOmega : ‖cubeRootOmega‖ = 1 := by
  have hsq : ‖cubeRootOmega‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, cubeRootOmega, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  nlinarith [norm_nonneg cubeRootOmega]

private def zeta3 (k : Fin 3) : ℂ := cubeRootOmega ^ k.val

private lemma zeta3_add (a b : Fin 3) : zeta3 (a + b) = zeta3 a * zeta3 b := by
  dsimp [zeta3]
  rw [← pow_add, Fin.val_add]
  have hdiv := Nat.div_add_mod (a.val + b.val) 3
  conv_rhs => rw [← hdiv, pow_add, pow_mul, cubeRootOmega_cube, one_pow, one_mul]

private lemma star_zeta3 (a : Fin 3) : star (zeta3 a) = zeta3 (-a) := by
  fin_cases a
  · simp [zeta3]
  · simp [zeta3, star_cubeRootOmega]
  · simp only [zeta3, star_pow, star_cubeRootOmega]
    rw [← pow_mul, show (2 : ℕ) * 2 = 3 + 1 by norm_num, pow_add, cubeRootOmega_cube, one_mul]
    rfl

private lemma norm_zeta3 (a : Fin 3) : ‖zeta3 a‖ = 1 := by
  dsimp [zeta3]; rw [norm_pow, norm_cubeRootOmega, one_pow]

private lemma sum_zeta3_mul (a : Fin 3) :
    ∑ j : Fin 3, zeta3 (a * j) = if a = 0 then (3 : ℂ) else 0 := by
  fin_cases a
  · simp [zeta3]
  · simpa [Fin.sum_univ_three, zeta3] using one_add_cubeRootOmega_add_sq
  · have h2 : 1 + cubeRootOmega ^ 2 + cubeRootOmega = 0 := by
      rw [← one_add_cubeRootOmega_add_sq]; ring
    simpa [Fin.sum_univ_three, zeta3] using h2

private def horodeckiOneVec (j k : Fin 3) (r : Fin 3) : ℂ :=
  ((1 / Real.sqrt 3 : ℝ) : ℂ) * zeta3 (if r = 1 then j else if r = 2 then k else 0)

private lemma conj_horodeckiOneVec (j k r : Fin 3) :
    (starRingEnd ℂ) (horodeckiOneVec j k r) =
      ((1 / Real.sqrt 3 : ℝ) : ℂ) * zeta3 (-(if r = 1 then j else if r = 2 then k else 0)) := by
  rw [← RCLike.star_def, horodeckiOneVec, star_mul', RCLike.star_def, Complex.conj_ofReal,
    ← RCLike.star_def, star_zeta3, mul_comm]

private lemma horodeckiOneVec_norm (j k : Fin 3) :
    ∑ r : Fin 3, ‖horodeckiOneVec j k r‖ ^ 2 = 1 := by
  simp only [horodeckiOneVec, norm_mul, norm_zeta3, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 3), div_pow, one_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Fin.sum_univ_three]
  norm_num

private def horodeckiOneWeight (r : Fin 3) : Fin 3 × Fin 3 :=
  (if r = 1 then 1 else 0, if r = 2 then 1 else 0)

private lemma horodeckiOne_cond_iff (x₀ x₁ y₀ y₁ : Fin 3) :
    ((horodeckiOneWeight x₀).1 - (horodeckiOneWeight x₁).1 -
        ((horodeckiOneWeight y₀).1 - (horodeckiOneWeight y₁).1) = 0 ∧
      (horodeckiOneWeight x₀).2 - (horodeckiOneWeight x₁).2 -
        ((horodeckiOneWeight y₀).2 - (horodeckiOneWeight y₁).2) = 0) ↔
    ((x₀ = y₀ ∧ x₁ = y₁) ∨ (x₀ = x₁ ∧ y₀ = y₁)) := by
  revert x₀ x₁ y₀ y₁; decide

/-- At `a = 1`, `horodeckiState 1` is a uniform mixture of `9` product pure states using cube
roots of unity, hence `horodeckiState 1 ∈ kSeparableStates _ 2`. -/
theorem horodeckiState_one_mem_kSeparableStates :
    horodeckiState 1 ∈ kSeparableStates (fun _ : Fin 2 ↦ Fin 3) 2 := by
  let α : Fin 2 → Type := fun _ ↦ Fin 3
  let σ : Fin 3 × Fin 3 → Matrix (Fin 2 → Fin 3) (Fin 2 → Fin 3) ℂ :=
    fun p ↦
      pureProjector (fun z ↦ horodeckiOneVec p.1 p.2 (z 0) * star (horodeckiOneVec p.1 p.2 (z 1)))
  have hσ_mem : ∀ p, σ p ∈ kSeparableStates α 2 := fun p ↦ by
    refine kSeparablePureStates_subset_kSeparableStates α 2 (mem_kSeparablePureStates_iff.mpr ?_)
    have hcard : IsKSeparablePure α (Fintype.card (Fin 2)) (σ p) := by
      refine (isKSeparablePure_card_iff α (σ p)).mpr
        ⟨fun i r ↦ if i = 0 then horodeckiOneVec p.1 p.2 r else star (horodeckiOneVec p.1 p.2 r),
          fun i ↦ ?_, ?_⟩
      · fin_cases i
        · simpa using horodeckiOneVec_norm p.1 p.2
        · simpa [norm_star] using horodeckiOneVec_norm p.1 p.2
      · dsimp [σ]; rw [← pureProjector_prod_eq_piKronecker]
        congr 1; funext z; simp [Fin.prod_univ_two]
    simpa [Fintype.card_fin] using hcard
  have hsum : horodeckiState 1 = ∑ p : Fin 3 × Fin 3, (1 / 9 : ℝ) • σ p := by
    have hsc : ((1 / Real.sqrt 3 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ) = (1 / 3 : ℂ) := by
      rw [← Complex.ofReal_mul, one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    ext x y
    rw [horodeckiState_apply, horodeckiUnnorm_apply, Matrix.sum_apply]
    simp only [Matrix.smul_apply, Complex.real_smul]
    have hterm : ∀ p : Fin 3 × Fin 3,
        σ p x y = (1 / 9 : ℂ) *
          (zeta3 (((horodeckiOneWeight (x 0)).1 - (horodeckiOneWeight (x 1)).1 -
            ((horodeckiOneWeight (y 0)).1 - (horodeckiOneWeight (y 1)).1)) * p.1) *
          zeta3 (((horodeckiOneWeight (x 0)).2 - (horodeckiOneWeight (x 1)).2 -
            ((horodeckiOneWeight (y 0)).2 - (horodeckiOneWeight (y 1)).2)) * p.2)) := by
      intro ⟨j, k⟩
      dsimp [σ]
      rw [pureProjector_apply]
      have hidx : ∀ r : Fin 3, (if r = 1 then j else if r = 2 then k else 0) =
          (horodeckiOneWeight r).1 * j + (horodeckiOneWeight r).2 * k := fun r ↦ by
        fin_cases r <;> simp [horodeckiOneWeight]
      simp only [RCLike.star_def, map_mul, Complex.conj_conj]
      rw [conj_horodeckiOneVec, conj_horodeckiOneVec, horodeckiOneVec, horodeckiOneVec,
        hidx, hidx, hidx, hidx]
      have hmul :
          (((1 / Real.sqrt 3 : ℝ) : ℂ) * zeta3 ((horodeckiOneWeight (x 0)).1 * j +
            (horodeckiOneWeight (x 0)).2 * k) * (((1 / Real.sqrt 3 : ℝ) : ℂ) *
            zeta3 (-((horodeckiOneWeight (x 1)).1 * j + (horodeckiOneWeight (x 1)).2 * k)))) *
          (((1 / Real.sqrt 3 : ℝ) : ℂ) * zeta3 (-((horodeckiOneWeight (y 0)).1 * j +
            (horodeckiOneWeight (y 0)).2 * k)) * (((1 / Real.sqrt 3 : ℝ) : ℂ) *
            zeta3 ((horodeckiOneWeight (y 1)).1 * j + (horodeckiOneWeight (y 1)).2 * k))) =
          (1 / 9 : ℂ) *
            (zeta3 ((horodeckiOneWeight (x 0)).1 * j + (horodeckiOneWeight (x 0)).2 * k) *
             zeta3 (-((horodeckiOneWeight (x 1)).1 * j + (horodeckiOneWeight (x 1)).2 * k)) *
             zeta3 (-((horodeckiOneWeight (y 0)).1 * j + (horodeckiOneWeight (y 0)).2 * k)) *
             zeta3 ((horodeckiOneWeight (y 1)).1 * j + (horodeckiOneWeight (y 1)).2 * k)) := by
        calc
          _ = ((((1 / Real.sqrt 3 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ)) *
              (((1 / Real.sqrt 3 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ))) *
              (zeta3 ((horodeckiOneWeight (x 0)).1 * j + (horodeckiOneWeight (x 0)).2 * k) *
               zeta3 (-((horodeckiOneWeight (x 1)).1 * j + (horodeckiOneWeight (x 1)).2 * k)) *
               zeta3 (-((horodeckiOneWeight (y 0)).1 * j + (horodeckiOneWeight (y 0)).2 * k)) *
               zeta3 ((horodeckiOneWeight (y 1)).1 * j + (horodeckiOneWeight (y 1)).2 * k)) := by
            ring
          _ = (1 / 9 : ℂ) * _ := by rw [hsc]; norm_num
      rw [hmul, ← zeta3_add, ← zeta3_add, ← zeta3_add, ← zeta3_add]
      have hmul3 : ∀ a0 a1 a2 a3 r : Fin 3,
          a0 * r + -(a1 * r) + -(a2 * r) + a3 * r = (a0 - a1 - (a2 - a3)) * r := by
        intro a0 a1 a2 a3 r; revert a0 a1 a2 a3 r; decide
      refine congrArg (fun t ↦ (1 / 9 : ℂ) * zeta3 t) ?_
      rw [← hmul3 _ _ _ _ j, ← hmul3 _ _ _ _ k]
      abel
    simp_rw [hterm]
    have hsum_eq :
        (∑ p : Fin 3 × Fin 3, ((1 / 9 : ℝ) : ℂ) * ((1 / 9 : ℂ) *
          (zeta3 (((horodeckiOneWeight (x 0)).1 - (horodeckiOneWeight (x 1)).1 -
            ((horodeckiOneWeight (y 0)).1 - (horodeckiOneWeight (y 1)).1)) * p.1) *
          zeta3 (((horodeckiOneWeight (x 0)).2 - (horodeckiOneWeight (x 1)).2 -
            ((horodeckiOneWeight (y 0)).2 - (horodeckiOneWeight (y 1)).2)) * p.2)))) =
        (1 / 9 : ℂ) * (1 / 9 : ℂ) *
          ((if (horodeckiOneWeight (x 0)).1 - (horodeckiOneWeight (x 1)).1 -
              ((horodeckiOneWeight (y 0)).1 - (horodeckiOneWeight (y 1)).1) = 0 then
              (3 : ℂ) else 0) *
           (if (horodeckiOneWeight (x 0)).2 - (horodeckiOneWeight (x 1)).2 -
              ((horodeckiOneWeight (y 0)).2 - (horodeckiOneWeight (y 1)).2) = 0 then
              (3 : ℂ) else 0)) := by
      rw [← Finset.mul_sum]
      simp_rw [← Finset.mul_sum]
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, sum_zeta3_mul, sum_zeta3_mul]
      push_cast; ring
    rw [hsum_eq, show (((8 * (1 : ℝ) + 1 : ℝ)⁻¹ : ℝ) : ℂ) = (1 / 9 : ℂ) by norm_num]
    have hcond : ((x = ![2, 0] ∧ y = ![2, 0]) ∨ (x = ![2, 2] ∧ y = ![2, 2])) →
        ((x = y) ∨ (x 0 = x 1 ∧ y 0 = y 1)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [exact Or.inl rfl; exact Or.inl rfl]
    by_cases h1 : (x = ![2, 0] ∧ y = ![2, 0]) ∨ (x = ![2, 2] ∧ y = ![2, 2])
    · have hxy := hcond h1
      have hc : (horodeckiOneWeight (x 0)).1 - (horodeckiOneWeight (x 1)).1 -
            ((horodeckiOneWeight (y 0)).1 - (horodeckiOneWeight (y 1)).1) = 0 ∧
          (horodeckiOneWeight (x 0)).2 - (horodeckiOneWeight (x 1)).2 -
            ((horodeckiOneWeight (y 0)).2 - (horodeckiOneWeight (y 1)).2) = 0 :=
        (horodeckiOne_cond_iff (x 0) (x 1) (y 0) (y 1)).mpr (by
          rcases hxy with rfl | ⟨h0, h1'⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨h0, h1'⟩)
      simp [h1, hc.1, hc.2]; norm_num
    · have hsq0 : (1 - (1 : ℝ) ^ 2) = 0 := by norm_num
      have hxy_iff : (x = y ∨ (x 0 = x 1 ∧ y 0 = y 1)) ↔
          ((x 0 = y 0 ∧ x 1 = y 1) ∨ (x 0 = x 1 ∧ y 0 = y 1)) := by
        rw [fin2_fin3_eq_iff]
      have h2022 : ((x = ![2, 0] ∧ y = ![2, 2]) ∨ (x = ![2, 2] ∧ y = ![2, 0])) →
          ¬(x = y ∨ (x 0 = x 1 ∧ y 0 = y 1)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), hsq0, Real.sqrt_zero, zero_div,
        Complex.ofReal_zero]
      by_cases hxy : (x 0 = y 0 ∧ x 1 = y 1) ∨ (x 0 = x 1 ∧ y 0 = y 1)
      · have hc := (horodeckiOne_cond_iff (x 0) (x 1) (y 0) (y 1)).mpr hxy
        have hxy' : x = y ∨ (x 0 = x 1 ∧ y 0 = y 1) := hxy_iff.mpr hxy
        have hn2022 : ¬((x = ![2, 0] ∧ y = ![2, 2]) ∨ (x = ![2, 2] ∧ y = ![2, 0])) :=
          fun h ↦ h2022 h hxy'
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn2022),
          ite_eq_left_iff.mpr (fun h ↦ absurd hxy' h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hc.1 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hc.2 h)]
        norm_num
      · have hnxy : ¬(x = y ∨ (x 0 = x 1 ∧ y 0 = y 1)) := fun h ↦ hxy (hxy_iff.mp h)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnxy), ite_self]
        have hnc : ¬((horodeckiOneWeight (x 0)).1 - (horodeckiOneWeight (x 1)).1 -
              ((horodeckiOneWeight (y 0)).1 - (horodeckiOneWeight (y 1)).1) = 0 ∧
            (horodeckiOneWeight (x 0)).2 - (horodeckiOneWeight (x 1)).2 -
              ((horodeckiOneWeight (y 0)).2 - (horodeckiOneWeight (y 1)).2) = 0) :=
          fun hc ↦ hxy ((horodeckiOne_cond_iff (x 0) (x 1) (y 0) (y 1)).mp hc)
        by_cases hca : (horodeckiOneWeight (x 0)).1 - (horodeckiOneWeight (x 1)).1 -
            ((horodeckiOneWeight (y 0)).1 - (horodeckiOneWeight (y 1)).1) = 0
        · have hcb : (horodeckiOneWeight (x 0)).2 - (horodeckiOneWeight (x 1)).2 -
              ((horodeckiOneWeight (y 0)).2 - (horodeckiOneWeight (y 1)).2) ≠ 0 :=
            fun h ↦ hnc ⟨hca, h⟩
          simp [hca, hcb]
        · simp [hca]
  rw [hsum]
  refine (convex_kSeparableStates α 2).sum_mem (fun _ _ ↦ by norm_num) ?_ (fun p _ ↦ hσ_mem p)
  simp [Finset.card_univ]

end BoundarySeparable

/-! ### 5. White-noise robustness link for Horodecki states -/

section WhiteNoiseHorodecki

/-- For `0 < a < 1`, the Horodecki state `horodeckiState a` has strictly positive white-noise
separability threshold. -/
theorem whiteNoiseThreshold_horodeckiState_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    0 < whiteNoiseThreshold (fun _ : Fin 2 ↦ Fin 3) 2 (horodeckiState a) := by
  let α : Fin 2 → Type := fun _ ↦ Fin 3
  have hk : 2 ≤ Fintype.card (Fin 2) := by simp
  have hleast := isLeast_whiteNoiseThreshold α hk (horodeckiState a)
  rcases hleast.1.1.1.eq_or_lt with h0 | hpos
  · have hmem : horodeckiState a ∈ kSeparableStates α 2 := by
      simpa [← h0, whiteNoiseState_zero] using hleast.1.2
    exact absurd hmem (isKEntangled_horodeckiState ha0 ha1).not_mem_kSeparableStates
  · exact hpos

/-- Below `whiteNoiseThreshold _ 2 (horodeckiState a)`, the depolarized Horodecki state
`whiteNoiseState _ (horodeckiState a) p` (`0 ≤ p`) is `2`-entangled. -/
theorem whiteNoiseState_horodeckiState_isKEntangled_of_lt_threshold {a p : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hp0 : 0 ≤ p)
    (hp_lt : p < whiteNoiseThreshold (fun _ : Fin 2 ↦ Fin 3) 2 (horodeckiState a)) :
    IsKEntangled (fun _ : Fin 2 ↦ Fin 3) 2
      (whiteNoiseState (fun _ : Fin 2 ↦ Fin 3) (horodeckiState a) p) := by
  let α : Fin 2 → Type := fun _ ↦ Fin 3
  have hk : 2 ≤ Fintype.card (Fin 2) := by simp
  have hp_le : p ≤ 1 := hp_lt.le.trans (whiteNoiseThreshold_mem_Icc α hk (horodeckiState a)).2
  refine isKEntangled_iff.mpr
    ⟨isDensityMatrix_whiteNoiseState α (isDensityMatrix_horodeckiState ha0 ha1) ⟨hp0, hp_le⟩,
      fun hmem ↦ ?_⟩
  have hle := (isLeast_whiteNoiseThreshold α hk (horodeckiState a)).2 ⟨⟨hp0, hp_le⟩, hmem⟩
  linarith

/-- Above `whiteNoiseThreshold _ 2 (horodeckiState a)`, the depolarized Horodecki state
`whiteNoiseState _ (horodeckiState a) p` (`p ≤ 1`) is `2`-separable. -/
theorem whiteNoiseState_horodeckiState_mem_kSeparableStates_of_ge_threshold {a p : ℝ}
    (hp_ge : whiteNoiseThreshold (fun _ : Fin 2 ↦ Fin 3) 2 (horodeckiState a) ≤ p)
    (hp_le : p ≤ 1) :
    whiteNoiseState (fun _ : Fin 2 ↦ Fin 3) (horodeckiState a) p ∈
      kSeparableStates (fun _ : Fin 2 ↦ Fin 3) 2 :=
  whiteNoiseState_mem_kSeparableStates_of_ge_threshold (by simp) (horodeckiState a) hp_ge hp_le

/-- Every white-noise depolarized Horodecki state (`0 ≤ a ≤ 1`, `0 ≤ p ≤ 1`) remains PPT. -/
theorem isPPT_whiteNoiseState_horodeckiState {a p : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsPPT (fun _ : Fin 2 ↦ Fin 3)
      (whiteNoiseState (fun _ : Fin 2 ↦ Fin 3) (horodeckiState a) p) := by
  let α : Fin 2 → Type := fun _ ↦ Fin 3
  rw [whiteNoiseState_def]
  exact (convex_isPPT α) (isPPT_horodeckiState ha0 ha1)
    (isPPT_of_mem_kSeparableStates (maximallyMixedState_mem_kSeparableStates α (by simp)))
    (sub_nonneg.mpr hp1) hp0 (sub_add_cancel 1 p)

/-- At `a = 0`, the white-noise threshold of `horodeckiState 0` is `0`. -/
theorem whiteNoiseThreshold_horodeckiState_zero_eq :
    whiteNoiseThreshold (fun _ : Fin 2 ↦ Fin 3) 2 (horodeckiState 0) = 0 := by
  let α : Fin 2 → Type := fun _ ↦ Fin 3
  have hk : 2 ≤ Fintype.card (Fin 2) := by simp
  have hleast := isLeast_whiteNoiseThreshold α hk (horodeckiState 0)
  refine le_antisymm ?_ hleast.1.1.1
  exact hleast.2 ⟨⟨le_rfl, zero_le_one⟩, by
    simpa [whiteNoiseState_zero] using horodeckiState_zero_mem_kSeparableStates⟩

/-- At `a = 1`, the white-noise threshold of `horodeckiState 1` is `0`. -/
theorem whiteNoiseThreshold_horodeckiState_one_eq :
    whiteNoiseThreshold (fun _ : Fin 2 ↦ Fin 3) 2 (horodeckiState 1) = 0 := by
  let α : Fin 2 → Type := fun _ ↦ Fin 3
  have hk : 2 ≤ Fintype.card (Fin 2) := by simp
  have hleast := isLeast_whiteNoiseThreshold α hk (horodeckiState 1)
  refine le_antisymm ?_ hleast.1.1.1
  exact hleast.2 ⟨⟨le_rfl, zero_le_one⟩, by
    simpa [whiteNoiseState_zero] using horodeckiState_one_mem_kSeparableStates⟩

end WhiteNoiseHorodecki

end Papers.arxiv_2507_17435
