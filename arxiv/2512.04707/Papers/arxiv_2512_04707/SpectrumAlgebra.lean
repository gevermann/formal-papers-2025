module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinghai Huo, Guangbin Ren, Irene Sabadini,
   "Octonionic Para-linear Self-Adjoint Operators and Spectral Decomposition",
   arXiv:2512.04707 (v1), https://arxiv.org/abs/2512.04707. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Compactness.Compact
public import Papers.arxiv_2512_04707.SpectralDecomposition

/-!
# Spectral Set and Bounded Octonionic Function Algebra

This module formalizes Subsection 11.1 of Qinghai Huo, Guangbin Ren, and Irene Sabadini,
*Octonionic Para-linear Self-Adjoint Operators and Spectral Decomposition* (`arXiv:2512.04707v1`),
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2512.04707».spectralSet`: the compact real spectral set
  `σ(T) := insert 0 (Set.range lam)` associated with a spectral family `lam : κ → ℝ` tending to
  `0` along `Filter.cofinite`, proved compact in `isCompact_spectralSet`.
- `Papers.«arxiv-2512.04707».BoundedOctFun`: the Banach space
  `lp (fun _ : S ↦ DivisionOctonionReal) ∞` of all bounded `𝕆`-valued functions on a domain
  `S : Set ℝ` equipped with the supremum norm `‖f‖ = ⨆ q : S, ‖f q‖`.
- `Papers.«arxiv-2512.04707».BoundedOctFun.instOctBimoduleBoundedOctFun`,
  `Papers.«arxiv-2512.04707».BoundedOctFun.instNormedOctBimoduleBoundedOctFun`,
  `Papers.«arxiv-2512.04707».BoundedOctFun.instOctAlgebraBoundedOctFun`,
  `Papers.«arxiv-2512.04707».BoundedOctFun.instOctInvolutiveAlgebraBoundedOctFun`: complete
  involutive Banach `𝕆`-algebra structure on `BoundedOctFun S`, with pointwise multiplication,
  pointwise conjugation `f^*(q) = star (f q)`, exact submultiplicativity `‖f * g‖ ≤ ‖f‖ * ‖g‖`,
  and isometric involution `‖f^*‖ = ‖f‖`.
- `Papers.«arxiv-2512.04707».BoundedOctFun.mem_reSubmodule_iff`: characterization of the
  associative real part `Re(BoundedOctFun S)` as bounded real-valued functions, together with
  `BoundedOctFun.ofRealFun`, `BoundedOctFun.coord`, `BoundedOctFun.eq_sum_coord`, and
  `BoundedOctFun.powVar` (`q ↦ q^k • 1` on bounded sets `S`).

## Source correspondence (`arXiv:2512.04707v1`)

- Subsection 11.1 (`251103Oselfadjoint.tex:1935-1960`, `\label{subsec:prelim}`):
  - `spectralSet`, `zero_mem_spectralSet`, `isCompact_spectralSet` (`:1944`).
  - `BoundedOctFun`, `instOctBimoduleBoundedOctFun`, `instNormedOctBimoduleBoundedOctFun`,
    `BoundedOctFun.octMul`, `BoundedOctFun.norm_octMul_le`, `BoundedOctFun.octStar`,
    `instOctAlgebraBoundedOctFun`, `instOctInvolutiveAlgebraBoundedOctFun` (`:1946-1960`).
  - `BoundedOctFun.mem_reSubmodule_iff`, `BoundedOctFun.ofRealFun`, `BoundedOctFun.coord`,
    `BoundedOctFun.eq_sum_coord` (`:1960`, `:2083`).

## Formalization notes

None for Subsection 11.1.
-/

public section

namespace Papers.arxiv_2512_04707

open Filter TauCeti
open scoped ENNReal Topology

/-! ### Compact Spectral Set `σ(T) = range λ ∪ {0}` -/

section SpectralSet

/-- The spectral set `σ(T) := insert 0 (Set.range lam)` (`251103Oselfadjoint.tex:1944`) associated
with the nonzero eigenvalue family `lam : κ → ℝ` of a compact self-adjoint para-linear operator. -/
def spectralSet {κ : Type*} (lam : κ → ℝ) : Set ℝ :=
  insert 0 (Set.range lam)

theorem spectralSet_def {κ : Type*} (lam : κ → ℝ) :
    spectralSet lam = insert 0 (Set.range lam) := by rfl

@[simp]
theorem mem_spectralSet_iff {κ : Type*} {lam : κ → ℝ} {q : ℝ} :
    q ∈ spectralSet lam ↔ q = 0 ∨ q ∈ Set.range lam := Iff.rfl

theorem zero_mem_spectralSet {κ : Type*} (lam : κ → ℝ) : (0 : ℝ) ∈ spectralSet lam :=
  Set.mem_insert 0 (Set.range lam)

theorem mem_spectralSet_apply {κ : Type*} (lam : κ → ℝ) (i : κ) :
    lam i ∈ spectralSet lam :=
  Set.mem_insert_of_mem 0 ⟨i, rfl⟩

/-- Compactness of `spectralSet lam` whenever `lam` tends to `0` along `Filter.cofinite`. -/
theorem isCompact_spectralSet {κ : Type*} {lam : κ → ℝ}
    (htend : Tendsto lam cofinite (𝓝 (0 : ℝ))) :
    IsCompact (spectralSet lam) :=
  htend.isCompact_insert_range_of_cofinite

theorem isClosed_spectralSet {κ : Type*} {lam : κ → ℝ}
    (htend : Tendsto lam cofinite (𝓝 (0 : ℝ))) :
    IsClosed (spectralSet lam) :=
  (isCompact_spectralSet htend).isClosed

theorem isBounded_spectralSet {κ : Type*} {lam : κ → ℝ}
    (htend : Tendsto lam cofinite (𝓝 (0 : ℝ))) :
    Bornology.IsBounded (spectralSet lam) :=
  (isCompact_spectralSet htend).isBounded

end SpectralSet

/-! ### Bounded `𝕆`-Valued Functions `ℛ = lp (fun _ : S ↦ 𝕆) ∞` -/

/-- The space `ℛ` (`251103Oselfadjoint.tex:1946`) of bounded `𝕆`-valued functions on a set
`S : Set ℝ`, realized as the canonical `ℓ^∞` space `lp (fun _ : S ↦ DivisionOctonionReal) ∞`. -/
abbrev BoundedOctFun (S : Set ℝ) : Type :=
  lp (fun _ : S ↦ DivisionOctonionReal) ∞

namespace BoundedOctFun

section BasicAPI

variable {S : Set ℝ}

/-- Construct an element of `BoundedOctFun S` from a function `f : S → 𝕆` bounded in norm by `C`.
-/
@[expose] noncomputable def mkOfBound (f : S → DivisionOctonionReal) (C : ℝ)
    (hC : ∀ q : S, ‖f q‖ ≤ C) : BoundedOctFun S :=
  ⟨f, memℓp_infty ⟨C, by rintro _ ⟨q, rfl⟩; exact hC q⟩⟩

@[simp]
theorem coe_mkOfBound (f : S → DivisionOctonionReal) (C : ℝ) (hC : ∀ q : S, ‖f q‖ ≤ C) (q : S) :
    (mkOfBound f C hC) q = f q := by rfl

/-- Construct an element of `BoundedOctFun S` from a function `f : ℝ → 𝕆` bounded on `S`. -/
@[expose] noncomputable def ofFunOn (f : ℝ → DivisionOctonionReal) (C : ℝ)
    (hC : ∀ q ∈ S, ‖f q‖ ≤ C) : BoundedOctFun S :=
  mkOfBound (fun q : S ↦ f q.1) C fun q ↦ hC q.1 q.2

@[simp]
theorem coe_ofFunOn (f : ℝ → DivisionOctonionReal) (C : ℝ) (hC : ∀ q ∈ S, ‖f q‖ ≤ C) (q : S) :
    ofFunOn f C hC q = f q.1 := by rfl

/-- Construct a bounded octonionic function from any continuous function on a compact set
`S : Set ℝ`. -/
@[expose] noncomputable def ofContinuousOn (hS : IsCompact S) (f : ℝ → DivisionOctonionReal)
    (hf : ContinuousOn f S) : BoundedOctFun S := by
  classical
  by_cases hne : S.Nonempty
  · exact ofFunOn f ‖f (Classical.choose (hS.exists_isMaxOn hne
      (continuous_norm.comp_continuousOn hf)))‖ fun q hq ↦
      (Classical.choose_spec (hS.exists_isMaxOn hne (continuous_norm.comp_continuousOn hf))).2 hq
  · exact ofFunOn f 0 fun q hq ↦ (hne ⟨q, hq⟩).elim

@[simp]
theorem coe_ofContinuousOn (hS : IsCompact S) (f : ℝ → DivisionOctonionReal)
    (hf : ContinuousOn f S) (q : S) :
    ofContinuousOn hS f hf q = f q.1 := by
  classical
  dsimp only [ofContinuousOn]
  split_ifs <;> rfl

/-- Constant octonionic function `q ↦ p` on `S`. -/
@[expose] noncomputable def const (p : DivisionOctonionReal) : BoundedOctFun S :=
  mkOfBound (fun _ ↦ p) ‖p‖ fun _ ↦ le_rfl

@[simp]
theorem coe_const (p : DivisionOctonionReal) (q : S) : (const (S := S) p) q = p := by rfl

theorem norm_const_le (p : DivisionOctonionReal) : ‖const (S := S) p‖ ≤ ‖p‖ :=
  lp.norm_le_of_forall_le (norm_nonneg p) fun _ ↦ le_rfl

@[simp]
theorem norm_const [Nonempty S] (p : DivisionOctonionReal) : ‖const (S := S) p‖ = ‖p‖ := by
  refine le_antisymm (norm_const_le p) ?_
  obtain ⟨q⟩ := ‹Nonempty S›
  simpa using lp.norm_apply_le_norm ENNReal.top_ne_zero (const (S := S) p) q

/-- Constant-`1` function `1 ∈ BoundedOctFun S`. -/
@[expose] noncomputable def one : BoundedOctFun S := const 1

@[simp]
theorem coe_one (q : S) : (one (S := S)) q = 1 := by rfl

/-- Pointwise evaluation bound `‖f q‖ ≤ ‖f‖`. -/
theorem norm_apply_le (f : BoundedOctFun S) (q : S) : ‖f q‖ ≤ ‖f‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero f q

/-- Supremum-norm characterization `‖f‖ = ⨆ q : S, ‖f q‖`. -/
theorem norm_eq_ciSup (f : BoundedOctFun S) : ‖f‖ = ⨆ q : S, ‖f q‖ :=
  lp.norm_eq_ciSup f

/-- Supremum-norm upper bound `‖f‖ ≤ C ↔ ∀ q : S, ‖f q‖ ≤ C` for `C ≥ 0`. -/
theorem norm_le_iff {f : BoundedOctFun S} {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ q : S, ‖f q‖ ≤ C :=
  ⟨fun h q ↦ (norm_apply_le f q).trans h, fun h ↦ lp.norm_le_of_forall_le hC h⟩

theorem norm_le_of_forall {f : BoundedOctFun S} {C : ℝ} (hC : 0 ≤ C) (h : ∀ q : S, ‖f q‖ ≤ C) :
    ‖f‖ ≤ C :=
  lp.norm_le_of_forall_le hC h

/-- Bounded-real-function embedding `ofRealFun (g : S → ℝ) C hC ∈ BoundedOctFun S`. -/
@[expose] noncomputable def ofRealFun (g : S → ℝ) (C : ℝ) (hC : ∀ q : S, |g q| ≤ C) :
    BoundedOctFun S :=
  mkOfBound (fun q ↦ g q • (1 : DivisionOctonionReal)) C fun q ↦ by
    have h1 : ‖(1 : DivisionOctonionReal)‖ = 1 := by rw [← octBasis_zero]; exact norm_octBasis 0
    rw [norm_smul, Real.norm_eq_abs, h1, mul_one]
    exact hC q

@[simp]
theorem coe_ofRealFun (g : S → ℝ) (C : ℝ) (hC : ∀ q : S, |g q| ≤ C) (q : S) :
    ofRealFun g C hC q = g q • (1 : DivisionOctonionReal) := by rfl

/-- Bounded monomial `q ↦ q ^ k • 1` on any bounded set `S : Set ℝ`. -/
@[expose] noncomputable def powVar (hS : Bornology.IsBounded S) (k : ℕ) : BoundedOctFun S := by
  classical
  by_cases hne : S.Nonempty
  · let r := Classical.choose (hS.subset_closedBall 0)
    have hr := Classical.choose_spec (hS.subset_closedBall 0)
    refine ofRealFun (fun q ↦ (q.1 : ℝ) ^ k) (r ^ k) fun q ↦ ?_
    have hq : |q.1| ≤ r := by simpa [Metric.mem_closedBall, Real.dist_eq] using hr q.2
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg q.1) hq k
  · exact ofRealFun (fun q ↦ (q.1 : ℝ) ^ k) 0 fun q ↦ (hne ⟨q.1, q.2⟩).elim

@[simp]
theorem coe_powVar (hS : Bornology.IsBounded S) (k : ℕ) (q : S) :
    powVar hS k q = (q.1 : ℝ) ^ k • (1 : DivisionOctonionReal) := by
  classical
  dsimp only [powVar]
  split_ifs <;> rfl

/-- `k`-th octonionic coordinate component `f_{(k)} ∈ BoundedOctFun S`
(`251103Oselfadjoint.tex:2083`) given by `q ↦ octRe (f q * star (octBasis k)) • 1`. -/
@[expose] noncomputable def coord (f : BoundedOctFun S) (k : Fin 8) : BoundedOctFun S :=
  ofRealFun (fun q ↦ octRe (f q * star (octBasis k))) ‖f‖ fun q ↦ by
    calc |octRe (f q * star (octBasis k))|
        = ‖octRe (f q * star (octBasis k))‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖f q * star (octBasis k)‖ := norm_octRe_le _
      _ = ‖f q‖ * ‖star (octBasis k)‖ := norm_mul _ _
      _ = ‖f q‖ := by rw [norm_star, norm_octBasis, mul_one]
      _ ≤ ‖f‖ := norm_apply_le f q

@[simp]
theorem coe_coord (f : BoundedOctFun S) (k : Fin 8) (q : S) :
    coord f k q = octRe (f q * star (octBasis k)) • (1 : DivisionOctonionReal) := by rfl

theorem norm_coord_le (f : BoundedOctFun S) (k : Fin 8) : ‖coord f k‖ ≤ ‖f‖ :=
  norm_le_of_forall (norm_nonneg f) fun q ↦ by
    have h1 : ‖(1 : DivisionOctonionReal)‖ = 1 := by rw [← octBasis_zero]; exact norm_octBasis 0
    rw [coe_coord, norm_smul, Real.norm_eq_abs, h1, mul_one]
    calc |octRe (f q * star (octBasis k))|
        = ‖octRe (f q * star (octBasis k))‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖f q * star (octBasis k)‖ := norm_octRe_le _
      _ = ‖f q‖ * ‖star (octBasis k)‖ := norm_mul _ _
      _ = ‖f q‖ := by rw [norm_star, norm_octBasis, mul_one]
      _ ≤ ‖f‖ := norm_apply_le f q

end BasicAPI

/-! ### `𝕆`-Bimodule Structure (`NormedOctBimodule`) on `BoundedOctFun S` -/

section BimoduleStructure

variable (S : Set ℝ)

/-- Left octonionic scalar multiplication on `BoundedOctFun S`. -/
@[expose] noncomputable def leftOctSMulFun :
    DivisionOctonionReal →ₗ[ℝ] BoundedOctFun S →ₗ[ℝ] BoundedOctFun S :=
  let mulL (p : DivisionOctonionReal) (f : BoundedOctFun S) : BoundedOctFun S :=
    mkOfBound (fun q ↦ p * f q) (‖p‖ * ‖f‖) fun q ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero f q)
        (norm_nonneg p)
  { toFun p :=
      { toFun := mulL p
        map_add' f g := lp.ext (funext fun q ↦ by
          change p * (f + g) q = (mulL p f + mulL p g) q
          rw [lp.coeFn_add, Pi.add_apply, mul_add]; rfl)
        map_smul' r f := lp.ext (funext fun q ↦ by
          change p * (r • f) q = (r • mulL p f) q
          rw [lp.coeFn_smul, Pi.smul_apply, mul_smul_comm]; rfl) }
    map_add' p₁ p₂ := LinearMap.ext fun f ↦ lp.ext (funext fun q ↦ by
      change (p₁ + p₂) * f q = (mulL p₁ f + mulL p₂ f) q
      rw [lp.coeFn_add, Pi.add_apply, add_mul]; rfl)
    map_smul' r p := LinearMap.ext fun f ↦ lp.ext (funext fun q ↦ by
      change (r • p) * f q = (r • mulL p f) q
      rw [lp.coeFn_smul, Pi.smul_apply, smul_mul_assoc]; rfl) }

/-- Right octonionic scalar multiplication on `BoundedOctFun S`. -/
@[expose] noncomputable def rightOctSMulFun :
    BoundedOctFun S →ₗ[ℝ] DivisionOctonionReal →ₗ[ℝ] BoundedOctFun S :=
  let mulR (f : BoundedOctFun S) (p : DivisionOctonionReal) : BoundedOctFun S :=
    mkOfBound (fun q ↦ f q * p) (‖f‖ * ‖p‖) fun q ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero f q)
        (norm_nonneg p)
  { toFun f :=
      { toFun := mulR f
        map_add' p₁ p₂ := lp.ext (funext fun q ↦ by
          change f q * (p₁ + p₂) = (mulR f p₁ + mulR f p₂) q
          rw [lp.coeFn_add, Pi.add_apply, mul_add]; rfl)
        map_smul' r p := lp.ext (funext fun q ↦ by
          change f q * (r • p) = (r • mulR f p) q
          rw [lp.coeFn_smul, Pi.smul_apply, mul_smul_comm]; rfl) }
    map_add' f g := LinearMap.ext fun p ↦ lp.ext (funext fun q ↦ by
      change (f + g) q * p = (mulR f p + mulR g p) q
      rw [lp.coeFn_add, Pi.add_apply, add_mul]; rfl)
    map_smul' r f := LinearMap.ext fun p ↦ lp.ext (funext fun q ↦ by
      change (r • f) q * p = (r • mulR f p) q
      rw [lp.coeFn_smul, Pi.smul_apply, smul_mul_assoc]; rfl) }

private theorem leftOctSMulFun_apply (p : DivisionOctonionReal) (f : BoundedOctFun S) (q : S) :
    (leftOctSMulFun S p f) q = p * f q := rfl

private theorem rightOctSMulFun_apply (f : BoundedOctFun S) (p : DivisionOctonionReal) (q : S) :
    (rightOctSMulFun S f p) q = f q * p := rfl

/-- Canonical pointwise `𝕆`-bimodule structure on `BoundedOctFun S`
(`251103Oselfadjoint.tex:1951`). -/
noncomputable instance instOctBimoduleBoundedOctFun : OctBimodule (BoundedOctFun S) where
  octSMulRight := rightOctSMulFun S
  octSMulRight_one f := lp.ext (funext fun q ↦ by
    rw [rightOctSMulFun_apply, mul_one])
  rightAssoc_swap f p q := lp.ext (funext fun x ↦ by
    simp only [lp.coeFn_sub, lp.coeFn_neg, Pi.sub_apply, Pi.neg_apply]
    change (f x * p) * q - f x * (p * q) = -((f x * q) * p - f x * (q * p))
    simpa [associator_apply] using associator_swap_right (f x) q p)
  octSMulLeft := leftOctSMulFun S
  octSMulLeft_one f := lp.ext (funext fun q ↦ by
    rw [leftOctSMulFun_apply, one_mul])
  leftAssoc_swap p q f := lp.ext (funext fun x ↦ by
    simp only [lp.coeFn_sub, lp.coeFn_neg, Pi.sub_apply, Pi.neg_apply]
    change (p * q) * f x - p * (q * f x) = -((q * p) * f x - q * (p * f x))
    simpa [associator_apply] using associator_swap_left q p (f x))
  leftAssoc_eq_midAssoc p q f := lp.ext (funext fun x ↦ by
    simp only [leftAssoc_def, lp.coeFn_sub, Pi.sub_apply]
    change p * q * f x - p * (q * f x) = q * f x * p - q * (f x * p)
    exact (associator_cycle_left p q (f x)).symm)
  midAssoc_eq_rightAssoc q f p := lp.ext (funext fun x ↦ by
    simp only [rightAssoc_def, lp.coeFn_sub, Pi.sub_apply]
    change q * f x * p - q * (f x * p) = f x * p * q - f x * (p * q)
    exact (associator_cycle_left q (f x) p).symm)

variable {S}

@[simp]
theorem coe_octSMulLeft (p : DivisionOctonionReal) (f : BoundedOctFun S) (q : S) :
    (p ▹ f) q = p * f q := rfl

@[simp]
theorem coe_octSMulRight (f : BoundedOctFun S) (p : DivisionOctonionReal) (q : S) :
    (f ◃ p) q = f q * p := rfl

/-- Exact norm multiplicativity on `BoundedOctFun S`: `‖p ▹ f‖ = ‖p‖ * ‖f‖` and
`‖f ◃ p‖ = ‖p‖ * ‖f‖`. -/
instance instNormedOctBimoduleBoundedOctFun : NormedOctBimodule (BoundedOctFun S) where
  norm_octSMulLeft_eq p f := by
    by_cases hp : p = 0
    · subst hp
      have h0 : (0 : DivisionOctonionReal) ▹ f = 0 := octSMulLeft_zero_left f
      rw [h0, norm_zero, norm_zero, zero_mul]
    · apply le_antisymm
      · exact norm_le_of_forall (mul_nonneg (norm_nonneg p) (norm_nonneg f)) fun q ↦ by
          rw [coe_octSMulLeft, norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_apply_le f q) (norm_nonneg p)
      · have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
        have hfin : ‖f‖ ≤ ‖p‖⁻¹ * ‖p ▹ f‖ := by
          refine norm_le_of_forall (mul_nonneg (inv_nonneg.mpr hp_pos.le) (norm_nonneg (p ▹ f)))
            fun q ↦ ?_
          have hle : ‖p‖ * ‖f q‖ ≤ ‖p ▹ f‖ := by
            rw [← norm_mul, ← coe_octSMulLeft p f q]
            exact norm_apply_le (p ▹ f) q
          exact (le_inv_mul_iff₀ hp_pos).mpr hle
        calc ‖p‖ * ‖f‖ ≤ ‖p‖ * (‖p‖⁻¹ * ‖p ▹ f‖) := mul_le_mul_of_nonneg_left hfin hp_pos.le
          _ = (‖p‖ * ‖p‖⁻¹) * ‖p ▹ f‖ := by ring
          _ = ‖p ▹ f‖ := by rw [mul_inv_cancel₀ hp_pos.ne', one_mul]
  norm_octSMulRight_eq p f := by
    by_cases hp : p = 0
    · subst hp
      have h0 : f ◃ (0 : DivisionOctonionReal) = 0 := octSMulRight_zero_right f
      rw [h0, norm_zero, norm_zero, zero_mul]
    · apply le_antisymm
      · exact norm_le_of_forall (mul_nonneg (norm_nonneg p) (norm_nonneg f)) fun q ↦ by
          rw [coe_octSMulRight, norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left (norm_apply_le f q) (norm_nonneg p)
      · have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
        have hfin : ‖f‖ ≤ ‖p‖⁻¹ * ‖f ◃ p‖ := by
          refine norm_le_of_forall (mul_nonneg (inv_nonneg.mpr hp_pos.le) (norm_nonneg (f ◃ p)))
            fun q ↦ ?_
          have hle : ‖p‖ * ‖f q‖ ≤ ‖f ◃ p‖ := by
            rw [mul_comm, ← norm_mul, ← coe_octSMulRight f p q]
            exact norm_apply_le (f ◃ p) q
          exact (le_inv_mul_iff₀ hp_pos).mpr hle
        calc ‖p‖ * ‖f‖ ≤ ‖p‖ * (‖p‖⁻¹ * ‖f ◃ p‖) := mul_le_mul_of_nonneg_left hfin hp_pos.le
          _ = (‖p‖ * ‖p‖⁻¹) * ‖f ◃ p‖ := by ring
          _ = ‖f ◃ p‖ := by rw [mul_inv_cancel₀ hp_pos.ne', one_mul]

/-- Characterization of `reSubmodule (BoundedOctFun S)`: `f ∈ Re ℛ` iff `∀ q, f q ∈ Re 𝕆`. -/
theorem mem_reSubmodule_iff {f : BoundedOctFun S} :
    f ∈ reSubmodule (BoundedOctFun S) ↔ ∀ q : S, f q ∈ reSubmodule DivisionOctonionReal := by
  rw [mem_reSubmodule_iff_comm]
  constructor
  · intro h q
    rw [mem_reSubmodule_iff_comm]
    intro p
    have hqp := congr_arg (fun g : BoundedOctFun S ↦ g q) (h p)
    simpa only [coe_octSMulLeft, coe_octSMulRight, octSMulLeft_oct_apply,
      octSMulRight_oct_apply] using hqp
  · intro h p
    refine lp.ext (funext fun q ↦ ?_)
    change (p ▹ f) q = (f ◃ p) q
    rw [coe_octSMulLeft, coe_octSMulRight]
    have hq := mem_reSubmodule_iff_comm.mp (h q) p
    simpa only [octSMulLeft_oct_apply, octSMulRight_oct_apply] using hq

theorem mem_reSubmodule_ofRealFun (g : S → ℝ) (C : ℝ) (hC : ∀ q : S, |g q| ≤ C) :
    ofRealFun g C hC ∈ reSubmodule (BoundedOctFun S) :=
  mem_reSubmodule_iff.mpr fun q ↦ mem_reSubmodule_oct_iff_exists_smul_one.mpr ⟨g q, rfl⟩

theorem mem_reSubmodule_coord (f : BoundedOctFun S) (k : Fin 8) :
    coord f k ∈ reSubmodule (BoundedOctFun S) :=
  mem_reSubmodule_ofRealFun _ _ _

theorem mem_reSubmodule_powVar (hS : Bornology.IsBounded S) (k : ℕ) :
    powVar hS k ∈ reSubmodule (BoundedOctFun S) :=
  mem_reSubmodule_iff.mpr fun q ↦ by
    rw [coe_powVar]
    exact mem_reSubmodule_oct_iff_exists_smul_one.mpr ⟨q.1 ^ k, rfl⟩

/-- Octonionic coordinate decomposition `f = ∑_{k=0}^7 coord f k ◃ octBasis k` in `BoundedOctFun S`
(`251103Oselfadjoint.tex:2083`). -/
theorem eq_sum_coord (f : BoundedOctFun S) :
    f = ∑ k : Fin 8, coord f k ◃ octBasis k := by
  refine lp.ext (funext fun q ↦ ?_)
  rw [lp.coeFn_sum, Finset.sum_apply]
  conv_lhs => rw [oct_eq_sum_octBasis (f q)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coe_octSMulRight, coe_coord, smul_mul_assoc, one_mul]

/-- Every real element `f ∈ Re(BoundedOctFun S)` satisfies `f q = octRe (f q) • 1` pointwise. -/
theorem apply_eq_octRe_smul_one_of_mem_reSubmodule {f : BoundedOctFun S}
    (hf : f ∈ reSubmodule (BoundedOctFun S)) (q : S) :
    f q = octRe (f q) • (1 : DivisionOctonionReal) :=
  mem_reSubmodule_oct_iff_eq_octRe_smul_one.mp (mem_reSubmodule_iff.mp hf q)

end BimoduleStructure

/-! ### Involutive Banach `𝕆`-Algebra Structure on `BoundedOctFun S` -/

section AlgebraStructure

variable (S : Set ℝ)

/-- Pointwise multiplication `(f, g) ↦ (q ↦ f q * g q)` on `BoundedOctFun S`
(`251103Oselfadjoint.tex:1955`). -/
@[expose] noncomputable def octMulFun :
    BoundedOctFun S →ₗ[ℝ] BoundedOctFun S →ₗ[ℝ] BoundedOctFun S :=
  let mulPt (f g : BoundedOctFun S) : BoundedOctFun S :=
    mkOfBound (fun q ↦ f q * g q) (‖f‖ * ‖g‖) fun q ↦ by
      rw [norm_mul]
      exact mul_le_mul (lp.norm_apply_le_norm ENNReal.top_ne_zero f q)
        (lp.norm_apply_le_norm ENNReal.top_ne_zero g q) (norm_nonneg _) (norm_nonneg f)
  { toFun f :=
      { toFun := mulPt f
        map_add' g₁ g₂ := lp.ext (funext fun q ↦ by
          change f q * (g₁ + g₂) q = (mulPt f g₁ + mulPt f g₂) q
          rw [lp.coeFn_add, Pi.add_apply, mul_add]; rfl)
        map_smul' r g := lp.ext (funext fun q ↦ by
          change f q * (r • g) q = (r • mulPt f g) q
          rw [lp.coeFn_smul, Pi.smul_apply, mul_smul_comm]; rfl) }
    map_add' f₁ f₂ := LinearMap.ext fun g ↦ lp.ext (funext fun q ↦ by
      change (f₁ + f₂) q * g q = (mulPt f₁ g + mulPt f₂ g) q
      rw [lp.coeFn_add, Pi.add_apply, add_mul]; rfl)
    map_smul' r f := LinearMap.ext fun g ↦ lp.ext (funext fun q ↦ by
      change (r • f) q * g q = (r • mulPt f g) q
      rw [lp.coeFn_smul, Pi.smul_apply, smul_mul_assoc]; rfl) }

private theorem octMulFun_apply (f g : BoundedOctFun S) (q : S) :
    (octMulFun S f g) q = f q * g q := rfl

/-- Pointwise conjugation involution `f^*(q) = star (f q)` on `BoundedOctFun S`
(`251103Oselfadjoint.tex:1957`). -/
@[expose] noncomputable def octInvFun : BoundedOctFun S →ₗ[ℝ] BoundedOctFun S where
  toFun f := mkOfBound (fun q ↦ star (f q)) ‖f‖ fun q ↦ by
    rw [norm_star]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero f q
  map_add' f g := lp.ext (funext fun q ↦ by
    simp only [coe_mkOfBound, lp.coeFn_add, Pi.add_apply, star_add])
  map_smul' r f := lp.ext (funext fun q ↦ by
    simp only [coe_mkOfBound, lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]
    rw [← octStarCLM_apply (r • f q), map_smul, octStarCLM_apply])

private theorem octInvFun_apply (f : BoundedOctFun S) (q : S) :
    (octInvFun S f) q = star (f q) := rfl

/-- `BoundedOctFun S` is an `𝕆`-algebra (`OctAlgebra`) under pointwise multiplication and unit
`one` (`251103Oselfadjoint.tex:1949-1960`). -/
noncomputable instance instOctAlgebraBoundedOctFun :
    OctAlgebra (BoundedOctFun S) where
  octMul := octMulFun S
  octUnit := one
  paraLinear_left f := by
    rw [isRightParaLinear_iff]
    intro p g
    refine lp.ext (funext fun q ↦ ?_)
    have hq : (0 : BoundedOctFun S) q = 0 :=
      congr_fun (lp.coeFn_zero (fun _ : S ↦ DivisionOctonionReal) ∞) q
    rw [hq]
    have hsec : (secondRightAssoc p (octMulFun S f) g) q = associator (f q) (g q) p := by
      rw [secondRightAssoc_def, lp.coeFn_sub, Pi.sub_apply]
      change (octMulFun S f g ◃ p) q - (octMulFun S f (g ◃ p)) q = associator (f q) (g q) p
      rw [coe_octSMulRight, octMulFun_apply, octMulFun_apply, coe_octSMulRight, associator_apply]
    have hre : (reProj (secondRightAssoc p (octMulFun S f) g)) q =
        reProj (associator (f q) (g q) p) := by
      rw [reProj_eq_formula, reProj_eq_formula]
      simp only [lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_sum, Pi.sub_apply, Pi.smul_apply,
        Finset.sum_apply, coe_octSMulRight, coe_octSMulLeft, hsec, octSMulLeft_oct_apply,
        octSMulRight_oct_apply]
    rw [hre, reProj_oct_eq, octRe_associator, zero_smul]
  paraLinear_right g := by
    rw [isLeftParaLinear_iff]
    intro p f
    refine lp.ext (funext fun q ↦ ?_)
    have hq : (0 : BoundedOctFun S) q = 0 :=
      congr_fun (lp.coeFn_zero (fun _ : S ↦ DivisionOctonionReal) ∞) q
    rw [hq]
    have hsec : (secondLeftAssoc p f ((octMulFun S).flip g)) q =
        associator p (f q) (g q) := by
      rw [secondLeftAssoc_def, lp.coeFn_sub, Pi.sub_apply]
      change (octMulFun S (p ▹ f) g) q - (p ▹ octMulFun S f g) q = associator p (f q) (g q)
      rw [octMulFun_apply, coe_octSMulLeft, coe_octSMulLeft, octMulFun_apply, associator_apply]
    have hre : (reProj (secondLeftAssoc p f ((octMulFun S).flip g))) q =
        reProj (associator p (f q) (g q)) := by
      rw [reProj_eq_formula, reProj_eq_formula]
      simp only [lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_sum, Pi.sub_apply, Pi.smul_apply,
        Finset.sum_apply, coe_octSMulRight, coe_octSMulLeft, hsec, octSMulLeft_oct_apply,
        octSMulRight_oct_apply]
    rw [hre, reProj_oct_eq, octRe_associator, zero_smul]
  octUnit_mem_re := mem_reSubmodule_iff.mpr fun q ↦ by
    rw [coe_one]
    exact one_mem_reSubmodule_oct
  mul_octSMul_unit_left p f := lp.ext (funext fun q ↦ by
    change (octMulFun S (p ▹ (one (S := S))) f) q = (p ▹ f) q
    rw [octMulFun_apply, coe_octSMulLeft, coe_octSMulLeft, coe_one, mul_one])
  mul_octSMul_unit_right f p := lp.ext (funext fun q ↦ by
    change (octMulFun S f (p ▹ (one (S := S)))) q = (f ◃ p) q
    rw [octMulFun_apply, coe_octSMulLeft, coe_octSMulRight, coe_one, mul_one])

/-- `BoundedOctFun S` is an involutive `𝕆`-algebra (`OctInvolutiveAlgebra`) under pointwise
conjugation `f^*(q) = star (f q)` (`251103Oselfadjoint.tex:1957-1960`). -/
noncomputable instance instOctInvolutiveAlgebraBoundedOctFun :
    OctInvolutiveAlgebra (BoundedOctFun S) where
  octInv := octInvFun S
  octInv_octSMulLeft r f := lp.ext (funext fun q ↦ by
    change (octInvFun S (r ▹ f)) q = ((octInvFun S f) ◃ star r) q
    rw [octInvFun_apply, coe_octSMulLeft, coe_octSMulRight, octInvFun_apply, star_mul])
  octInv_octSMulRight f r := lp.ext (funext fun q ↦ by
    change (octInvFun S (f ◃ r)) q = (star r ▹ (octInvFun S f)) q
    rw [octInvFun_apply, coe_octSMulRight, coe_octSMulLeft, octInvFun_apply, star_mul])
  octInv_octInv f := lp.ext (funext fun q ↦ by
    change (octInvFun S (octInvFun S f)) q = f q
    rw [octInvFun_apply, octInvFun_apply, star_star])
  octInv_octMul f g := lp.ext (funext fun q ↦ by
    change (octInvFun S (octMulFun S f g)) q =
      (octMulFun S (octInvFun S g) (octInvFun S f)) q
    rw [octInvFun_apply, octMulFun_apply, octMulFun_apply, octInvFun_apply, octInvFun_apply,
      star_mul])

variable {S}

@[simp]
theorem coe_octMul (f g : BoundedOctFun S) (q : S) :
    (OctAlgebra.octMul f g) q = f q * g q := rfl

@[simp]
theorem coe_octUnit (q : S) :
    (OctAlgebra.octUnit : BoundedOctFun S) q = 1 := rfl

@[simp]
theorem coe_octInv (f : BoundedOctFun S) (q : S) :
    (OctInvolutiveAlgebra.octInv f) q = star (f q) := rfl

/-- Submultiplicativity `‖OctAlgebra.octMul f g‖ ≤ ‖f‖ * ‖g‖` on `BoundedOctFun S`
(so `BoundedOctFun S` is a complete `𝕆`-involutive Banach algebra with constant `1`). -/
theorem norm_octMul_le (f g : BoundedOctFun S) :
    ‖OctAlgebra.octMul f g‖ ≤ ‖f‖ * ‖g‖ :=
  norm_le_of_forall (mul_nonneg (norm_nonneg f) (norm_nonneg g)) fun q ↦ by
    rw [coe_octMul, norm_mul]
    exact mul_le_mul (norm_apply_le f q) (norm_apply_le g q) (norm_nonneg _) (norm_nonneg f)

/-- Isometry of involution `‖OctInvolutiveAlgebra.octInv f‖ = ‖f‖` on `BoundedOctFun S`. -/
@[simp]
theorem norm_octInv (f : BoundedOctFun S) :
    ‖OctInvolutiveAlgebra.octInv f‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · exact norm_le_of_forall (norm_nonneg f) fun q ↦ by
      rw [coe_octInv, norm_star]; exact norm_apply_le f q
  · calc ‖f‖ = ‖OctInvolutiveAlgebra.octInv (OctInvolutiveAlgebra.octInv f)‖ := by
          rw [OctInvolutiveAlgebra.octInv_octInv]
      _ ≤ ‖OctInvolutiveAlgebra.octInv f‖ :=
          norm_le_of_forall (norm_nonneg _) fun q ↦ by
            rw [coe_octInv, norm_star]; exact norm_apply_le _ q

/-- `reProj` on `BoundedOctFun S` acts pointwise as `q ↦ reProj (f q) = octRe (f q) • 1`. -/
@[simp]
theorem coe_reProj (f : BoundedOctFun S) (q : S) :
    (reProj f) q = octRe (f q) • (1 : DivisionOctonionReal) := by
  rw [reProj_eq_formula, ← reProj_oct_eq (f q), reProj_eq_formula (f q)]
  simp only [lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_sum, Pi.sub_apply, Pi.smul_apply,
    Finset.sum_apply, coe_octSMulRight, coe_octSMulLeft]
  rfl

/-- Multiplication of `ofRealFun` elements corresponds to pointwise real multiplication. -/
theorem octMul_ofRealFun (g₁ g₂ : S → ℝ) (C₁ C₂ : ℝ)
    (h₁ : ∀ q : S, |g₁ q| ≤ C₁) (h₂ : ∀ q : S, |g₂ q| ≤ C₂) :
    OctAlgebra.octMul (ofRealFun g₁ C₁ h₁) (ofRealFun g₂ C₂ h₂) =
      ofRealFun (fun q ↦ g₁ q * g₂ q) (C₁ * C₂) fun q ↦ by
        rw [abs_mul]
        exact mul_le_mul (h₁ q) (h₂ q) (abs_nonneg _) ((abs_nonneg (g₁ q)).trans (h₁ q)) := by
  refine lp.ext (funext fun q ↦ ?_)
  rw [coe_octMul, coe_ofRealFun, coe_ofRealFun, coe_ofRealFun, smul_mul_assoc, mul_smul_comm,
    mul_one, smul_smul]

/-- Iterative real powers `(powVar hS 1)^k = powVar hS k` inside `BoundedOctFun S`. -/
theorem powVar_succ (hS : Bornology.IsBounded S) (k : ℕ) :
    OctAlgebra.octMul (powVar hS k) (powVar hS 1) = powVar hS (k + 1) := by
  refine lp.ext (funext fun q ↦ ?_)
  rw [coe_octMul, coe_powVar, coe_powVar, coe_powVar, pow_one, smul_mul_assoc, mul_smul_comm,
    mul_one, smul_smul, pow_succ]

theorem powVar_zero (hS : Bornology.IsBounded S) :
    powVar hS 0 = OctAlgebra.octUnit := by
  refine lp.ext (funext fun q ↦ ?_)
  rw [coe_powVar, pow_zero, one_smul, coe_octUnit]

end AlgebraStructure

end BoundedOctFun

end Papers.arxiv_2512_04707
