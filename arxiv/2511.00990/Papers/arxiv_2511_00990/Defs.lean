module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iryna Dubovets'ka, Mykhailo Moklyachuk,
   "Filtering of periodically correlated processes", arXiv:2511.00990,
   https://arxiv.org/abs/2511.00990. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Definitions for Filtering of Periodically Correlated Processes

Core definitions and canonical Hilbert-space operators for Iryna Dubovets'ka and
Mykhailo Moklyachuk, *Filtering of periodically correlated processes* (`arXiv:2511.00990`):

- **Hilbert spaces & conjugate-transpose calculus**: `SeqL2` (`ℓ₂(ℂ)`), `InnovSpace M` (`ℂ^M`),
  orthonormal basis `seqBasis`, entrywise conjugation involutions `conjSeqL2` and `conjInnov`,
  and operator transposes/conjugates `opTranspose`, `opConj`, `invOpTranspose`, `invOpConj`.
- **Periodically correlated processes & Fourier slices** (Section 2,
  `\label{eq01}`–`\label{eq04}`): `IsPeriodicallyCorrelated`, `periodSlice`, `sliceCorr`,
  `freqEnum`, `periodBasis`, `pcComponent`, and `HasSpectralDensity`.
- **Regularity, canonical factorizations & linear filtering** (Section 3,
  `\label{eq05}`–`\label{eq17}`): `pastSubspace`, `IsRegularSeq`, `IsSingularSeq`,
  `CoeffDecayCond`, `IsCausalFactorSeq`, `AdmitsCanonicalFactorization`, `IsInverseCausalFilter`,
  causal convolutions `causalConv`, `adjCausalConv`, `invFilterAdjConv`, mean-square error
  `meanSquareError`, and optimal filtering formulas `optSpecCharNoise`, `optMSENoise`,
  `optSpecCharSignal`, `optMSESignal`.
- **Minimax (robust) filtering & moment class** (Sections 4–5):
  `IsLeastFavorable`, `commonCausalClass`, `IsMinimaxSpecChar`, and `momentClassD00`.

## Source correspondence

- `\label{def1}`: `IsPeriodicallyCorrelated`
- `\label{eq01}`, `\label{eq02}`: `periodSlice`, `sliceCorr`
- `\label{eq03}`, `\label{eq04}`: `freqEnum`, `periodBasis`, `pcComponent`
- `\label{eq05}`: `CoeffDecayCond`
- `\label{def2}`: `pastSubspace`, `IsRegularSeq`, `IsSingularSeq`
- `\label{eq07}`, `\label{eq09}`: `IsCausalFactorSeq`,
  `AdmitsCanonicalFactorization`, `IsInverseCausalFilter`
- `\label{eq11}`–`\label{eq17}`: `meanSquareError`, `causalConv`, `adjCausalConv`,
  `invFilterAdjConv`, `optSpecCharNoise`, `optMSENoise`, `optSpecCharSignal`, `optMSESignal`
- `\label{def3}`, `\label{def4}`: `IsLeastFavorable`, `commonCausalClass`, `IsMinimaxSpecChar`
- Section 5 class `D_{0,0}`: `momentClassD00`

## Formalization notes

See `Papers/arxiv_2511_00990/README.md` (`## Formalization Notes`) for notes on the
continuous-to-discrete slice index shift in Section 3 and the diagonal Lagrange multiplier
system in Section 5.
-/

@[expose] public section

open scoped ComplexConjugate ENNReal
open MeasureTheory

namespace Papers.arxiv_2511_00990

/-! ### 1. Canonical Sequence and Innovation Hilbert Spaces -/

/-- The canonical complex sequence Hilbert space `ℓ₂(ℂ)`. -/
abbrev SeqL2 : Type := lp (fun _ : ℕ ↦ ℂ) 2

/-- The finite-dimensional complex innovation Hilbert space `ℂ^M` of multiplicity `M`. -/
abbrev InnovSpace (M : ℕ) : Type := EuclideanSpace ℂ (Fin M)

/-- The `k`-th standard orthonormal basis vector `e_k` of `ℓ₂(ℂ)` (0-indexed). -/
noncomputable def seqBasis (k : ℕ) : SeqL2 :=
  lp.single 2 k (1 : ℂ)

lemma seqBasis_def (k : ℕ) : seqBasis k = lp.single 2 k (1 : ℂ) := rfl

@[simp]
lemma seqBasis_apply (k n : ℕ) : seqBasis k n = if n = k then 1 else 0 := by
  classical
  rw [seqBasis_def]
  by_cases h : n = k
  · subst h
    simp
  · simp [lp.single_apply, h]

@[simp]
lemma inner_seqBasis_left (k : ℕ) (x : SeqL2) : inner ℂ (seqBasis k) x = x k := by
  rw [seqBasis_def, lp.inner_single_left]
  simp

@[simp]
lemma inner_seqBasis_right (x : SeqL2) (k : ℕ) :
    inner ℂ x (seqBasis k) = starRingEnd ℂ (x k) := by
  rw [← inner_conj_symm, inner_seqBasis_left]

@[simp]
lemma norm_seqBasis (k : ℕ) : ‖seqBasis k‖ = 1 := by
  rw [seqBasis_def, lp.norm_single]
  · simp
  · norm_num

/-- Entrywise complex conjugation on `ℓ₂(ℂ)`. -/
noncomputable def conjSeqL2 (x : SeqL2) : SeqL2 :=
  ⟨fun k ↦ starRingEnd ℂ (x k), by
    have hx : Memℓp (x : ℕ → ℂ) 2 := x.2
    rw [memℓp_gen_iff (by norm_num)] at hx
    exact (memℓp_gen_iff (by norm_num)).mpr (by simpa only [Complex.norm_conj] using hx)⟩

@[simp]
lemma conjSeqL2_apply (x : SeqL2) (k : ℕ) : conjSeqL2 x k = starRingEnd ℂ (x k) := rfl

@[simp]
lemma conjSeqL2_conjSeqL2 (x : SeqL2) : conjSeqL2 (conjSeqL2 x) = x := by
  ext k
  simp

@[simp]
lemma conjSeqL2_zero : conjSeqL2 (0 : SeqL2) = 0 := by
  ext k
  simp

@[simp]
lemma conjSeqL2_add (x y : SeqL2) : conjSeqL2 (x + y) = conjSeqL2 x + conjSeqL2 y := by
  ext k
  simp

@[simp]
lemma conjSeqL2_sub (x y : SeqL2) : conjSeqL2 (x - y) = conjSeqL2 x - conjSeqL2 y := by
  ext k
  simp

@[simp]
lemma conjSeqL2_smul (c : ℂ) (x : SeqL2) : conjSeqL2 (c • x) = star c • conjSeqL2 x := by
  ext k
  simp

@[simp]
lemma norm_conjSeqL2 (x : SeqL2) : ‖conjSeqL2 x‖ = ‖x‖ := by
  have h1 := lp.norm_rpow_eq_tsum (by norm_num) (conjSeqL2 x)
  have h2 := lp.norm_rpow_eq_tsum (by norm_num) x
  norm_num at h1 h2
  nlinarith [norm_nonneg (conjSeqL2 x), norm_nonneg x]

@[simp]
lemma inner_conjSeqL2 (x y : SeqL2) :
    inner ℂ (conjSeqL2 x) (conjSeqL2 y) = starRingEnd ℂ (inner ℂ x y) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have h : (fun i : ℕ ↦ inner ℂ (conjSeqL2 x i) (conjSeqL2 y i)) =
      fun i : ℕ ↦ starRingEnd ℂ (inner ℂ (x i) (y i)) := by
    ext k
    simp [mul_comm]
  rw [h, ← Complex.conj_tsum]

/-- Entrywise complex conjugation on `ℂ^M`. -/
noncomputable def conjInnov {M : ℕ} (v : InnovSpace M) : InnovSpace M :=
  WithLp.toLp 2 (fun m ↦ starRingEnd ℂ (v m))

@[simp]
lemma conjInnov_apply {M : ℕ} (v : InnovSpace M) (m : Fin M) :
    conjInnov v m = starRingEnd ℂ (v m) := rfl

@[simp]
lemma conjInnov_conjInnov {M : ℕ} (v : InnovSpace M) : conjInnov (conjInnov v) = v := by
  ext m
  simp

@[simp]
lemma conjInnov_zero {M : ℕ} : conjInnov (0 : InnovSpace M) = 0 := by
  ext m
  simp

@[simp]
lemma conjInnov_add {M : ℕ} (u v : InnovSpace M) :
    conjInnov (u + v) = conjInnov u + conjInnov v := by
  ext m
  simp

@[simp]
lemma conjInnov_sub {M : ℕ} (u v : InnovSpace M) :
    conjInnov (u - v) = conjInnov u - conjInnov v := by
  ext m
  simp

@[simp]
lemma conjInnov_smul {M : ℕ} (c : ℂ) (v : InnovSpace M) :
    conjInnov (c • v) = star c • conjInnov v := by
  ext m
  simp

@[simp]
lemma norm_conjInnov {M : ℕ} (v : InnovSpace M) : ‖conjInnov v‖ = ‖v‖ := by
  have h1 := EuclideanSpace.norm_sq_eq (conjInnov v)
  have h2 := EuclideanSpace.norm_sq_eq v
  simp only [conjInnov_apply, Complex.norm_conj] at h1
  nlinarith [norm_nonneg (conjInnov v), norm_nonneg v]

@[simp]
lemma inner_conjInnov {M : ℕ} (u v : InnovSpace M) :
    inner ℂ (conjInnov u) (conjInnov v) = starRingEnd ℂ (inner ℂ u v) := by
  simp [PiLp.inner_apply, conjInnov_apply, mul_comm]

/-- Transpose `Tᵀ : ℓ₂(ℂ) →L[ℂ] ℂ^M` of an operator `T : ℂ^M →L[ℂ] ℓ₂(ℂ)`, defined by
`Tᵀ x = conjInnov (T^* (conjSeqL2 x))`. -/
noncomputable def opTranspose {M : ℕ} (T : InnovSpace M →L[ℂ] SeqL2) :
    SeqL2 →L[ℂ] InnovSpace M :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ conjInnov (ContinuousLinearMap.adjoint T (conjSeqL2 x))
      map_add' := fun x y ↦ by simp
      map_smul' := fun c x ↦ by simp }
    ‖T‖ fun x ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_conjInnov]
      calc ‖ContinuousLinearMap.adjoint T (conjSeqL2 x)‖
          ≤ ‖ContinuousLinearMap.adjoint T‖ * ‖conjSeqL2 x‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖T‖ * ‖x‖ := by simp

@[simp]
lemma opTranspose_apply {M : ℕ} (T : InnovSpace M →L[ℂ] SeqL2) (x : SeqL2) :
    opTranspose T x = conjInnov (ContinuousLinearMap.adjoint T (conjSeqL2 x)) := rfl

/-- Entrywise complex conjugate `conj(T) : ℂ^M →L[ℂ] ℓ₂(ℂ)` of `T : ℂ^M →L[ℂ] ℓ₂(ℂ)`. -/
noncomputable def opConj {M : ℕ} (T : InnovSpace M →L[ℂ] SeqL2) :
    InnovSpace M →L[ℂ] SeqL2 :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ conjSeqL2 (T (conjInnov v))
      map_add' := fun u v ↦ by simp
      map_smul' := fun c v ↦ by simp }
    ‖T‖ fun v ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_conjSeqL2]
      calc ‖T (conjInnov v)‖ ≤ ‖T‖ * ‖conjInnov v‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖T‖ * ‖v‖ := by simp

@[simp]
lemma opConj_apply {M : ℕ} (T : InnovSpace M →L[ℂ] SeqL2) (v : InnovSpace M) :
    opConj T v = conjSeqL2 (T (conjInnov v)) := rfl

/-- Transpose `Bᵀ : ℂ^M →L[ℂ] ℓ₂(ℂ)` of an operator `B : ℓ₂(ℂ) →L[ℂ] ℂ^M`. -/
noncomputable def invOpTranspose {M : ℕ} (B : SeqL2 →L[ℂ] InnovSpace M) :
    InnovSpace M →L[ℂ] SeqL2 :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ conjSeqL2 (ContinuousLinearMap.adjoint B (conjInnov v))
      map_add' := fun u v ↦ by simp
      map_smul' := fun c v ↦ by simp }
    ‖B‖ fun v ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_conjSeqL2]
      calc ‖ContinuousLinearMap.adjoint B (conjInnov v)‖
          ≤ ‖ContinuousLinearMap.adjoint B‖ * ‖conjInnov v‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖B‖ * ‖v‖ := by simp

@[simp]
lemma invOpTranspose_apply {M : ℕ} (B : SeqL2 →L[ℂ] InnovSpace M) (v : InnovSpace M) :
    invOpTranspose B v = conjSeqL2 (ContinuousLinearMap.adjoint B (conjInnov v)) := rfl

/-- Entrywise complex conjugate `conj(B) : ℓ₂(ℂ) →L[ℂ] ℂ^M` of `B : ℓ₂(ℂ) →L[ℂ] ℂ^M`. -/
noncomputable def invOpConj {M : ℕ} (B : SeqL2 →L[ℂ] InnovSpace M) :
    SeqL2 →L[ℂ] InnovSpace M :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ conjInnov (B (conjSeqL2 x))
      map_add' := fun x y ↦ by simp
      map_smul' := fun c x ↦ by simp }
    ‖B‖ fun x ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_conjInnov]
      calc ‖B (conjSeqL2 x)‖ ≤ ‖B‖ * ‖conjSeqL2 x‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖B‖ * ‖x‖ := by simp

@[simp]
lemma invOpConj_apply {M : ℕ} (B : SeqL2 →L[ℂ] InnovSpace M) (x : SeqL2) :
    invOpConj B x = conjInnov (B (conjSeqL2 x)) := rfl

@[simp]
lemma adjoint_opTranspose {M : ℕ} (T : InnovSpace M →L[ℂ] SeqL2) :
    ContinuousLinearMap.adjoint (opTranspose T) = opConj T := by
  ext v : 1
  refine ext_inner_left ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, opTranspose_apply, opConj_apply]
  conv_lhs => rw [← conjInnov_conjInnov v]
  rw [inner_conjInnov, ContinuousLinearMap.adjoint_inner_left, ← inner_conjSeqL2,
    conjSeqL2_conjSeqL2]

@[simp]
lemma adjoint_invOpTranspose {M : ℕ} (B : SeqL2 →L[ℂ] InnovSpace M) :
    ContinuousLinearMap.adjoint (invOpTranspose B) = invOpConj B := by
  ext x : 1
  refine ext_inner_left ℂ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, invOpTranspose_apply, invOpConj_apply]
  conv_lhs => rw [← conjSeqL2_conjSeqL2 x]
  rw [inner_conjSeqL2, ContinuousLinearMap.adjoint_inner_left, ← inner_conjInnov,
    conjInnov_conjInnov]

lemma opTranspose_comp_invOpTranspose {M : ℕ} (T : InnovSpace M →L[ℂ] SeqL2)
    (B : SeqL2 →L[ℂ] InnovSpace M)
    (hBT : B.comp T = ContinuousLinearMap.id ℂ (InnovSpace M)) :
    (opTranspose T).comp (invOpTranspose B) = ContinuousLinearMap.id ℂ (InnovSpace M) := by
  ext v : 1
  simp only [ContinuousLinearMap.comp_apply, opTranspose_apply, invOpTranspose_apply,
    conjSeqL2_conjSeqL2, ContinuousLinearMap.id_apply]
  have hadj : ContinuousLinearMap.adjoint (B.comp T) =
      ContinuousLinearMap.id ℂ (InnovSpace M) := by
    rw [hBT]
    ext w : 1
    refine ext_inner_left ℂ fun u ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp
  rw [ContinuousLinearMap.adjoint_comp] at hadj
  have hv := congrArg (fun f ↦ f (conjInnov v)) hadj
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv
  rw [hv, conjInnov_conjInnov]

/-! ### 2. Periodically Correlated Processes and Spectral Densities (Section 2) -/

/-- A mean-square continuous stochastic process `ζ : ℝ → L₂(Ω, ℱ, P; ℂ)` with zero mean is
*periodically correlated* with period `T > 0` if its correlation function
`K(t + u, u) = E[ζ(t + u) conj(ζ(u))]` satisfies `K(t + u, u) = K(t + u + T, u + T)`
for all `t, u ∈ ℝ`. -/
structure IsPeriodicallyCorrelated {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ζ : ℝ → MeasureTheory.Lp ℂ 2 P) (T : ℝ) : Prop where
  /-- Positivity of the period `T > 0`. -/
  period_pos : 0 < T
  /-- Mean-square continuity of `ζ : ℝ → L₂(P; ℂ)`. -/
  mean_square_continuous : Continuous ζ
  /-- Zero expectation `E[ζ(t)] = 0` for every `t ∈ ℝ`. -/
  zero_mean : ∀ t : ℝ, ∫ ω, ζ t ω ∂P = 0
  /-- Periodicity of the two-argument correlation function `K(t + u, u) = K(t + u + T, u + T)`. -/
  periodic_corr : ∀ t u : ℝ,
    inner ℂ (ζ u) (ζ (t + u)) = inner ℂ (ζ (u + T)) (ζ (t + u + T))

/-- The `j`-th `T`-period segment `ζ_j(u) = ζ(u + jT)`. -/
noncomputable def periodSlice {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ζ : ℝ → MeasureTheory.Lp ℂ 2 P) (T : ℝ) (j : ℤ) (u : ℝ) : MeasureTheory.Lp ℂ 2 P :=
  ζ (u + (j : ℝ) * T)

lemma periodSlice_def {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ζ : ℝ → MeasureTheory.Lp ℂ 2 P) (T : ℝ) (j : ℤ) :
    periodSlice ζ T j = fun u ↦ ζ (u + (j : ℝ) * T) := rfl

@[simp]
lemma periodSlice_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ζ : ℝ → MeasureTheory.Lp ℂ 2 P) (T : ℝ) (j : ℤ) (u : ℝ) :
    periodSlice ζ T j u = ζ (u + (j : ℝ) * T) := rfl

/-- Correlation function `B_ζ(l, j) = ∫_0^T E[ζ(u + lT) conj(ζ(u + jT))] du` of the
induced `L₂([0, T); H)`-valued sequence (`Section 2`). -/
noncomputable def sliceCorr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ζ : ℝ → MeasureTheory.Lp ℂ 2 P) (T : ℝ) (l j : ℤ) : ℂ :=
  ∫ u in (0 : ℝ)..T, inner ℂ (periodSlice ζ T j u) (periodSlice ζ T l u)

lemma sliceCorr_def {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ζ : ℝ → MeasureTheory.Lp ℂ 2 P) (T : ℝ) (l j : ℤ) :
    sliceCorr ζ T l j =
      ∫ u in (0 : ℝ)..T, inner ℂ (periodSlice ζ T j u) (periodSlice ζ T l u) := rfl

/-- Signed frequency enumeration `k ↦ (-1)^{k+1} ⌊(k+1)/2⌋` mapping `0, 1, 2, 3, 4, ...`
bijectively onto `0, 1, -1, 2, -2, ...` (`Section 2`). -/
def freqEnum (k : ℕ) : ℤ :=
  (-1 : ℤ) ^ (k + 1) * (((k + 1) / 2 : ℕ) : ℤ)

lemma freqEnum_def (k : ℕ) :
    freqEnum k = (-1 : ℤ) ^ (k + 1) * (((k + 1) / 2 : ℕ) : ℤ) := rfl

/-- Orthonormal Fourier basis element `ẽ_k(u) = T^{-1/2} exp(2π i freqEnum(k) u / T)` on `[0, T)`
(`Section 2`). -/
noncomputable def periodBasis (T : ℝ) (k : ℕ) (u : ℝ) : ℂ :=
  (Real.sqrt T : ℂ)⁻¹ *
    Complex.exp (2 * Real.pi * Complex.I * (freqEnum k : ℂ) * (u : ℂ) / (T : ℂ))

lemma periodBasis_def (T : ℝ) (k : ℕ) :
    periodBasis T k = fun (u : ℝ) ↦
      (Real.sqrt T : ℂ)⁻¹ *
        Complex.exp (2 * Real.pi * Complex.I * (freqEnum k : ℂ) * (u : ℂ) / (T : ℂ)) := rfl

@[simp]
lemma periodBasis_apply (T : ℝ) (k : ℕ) (u : ℝ) :
    periodBasis T k u =
      (Real.sqrt T : ℂ)⁻¹ *
        Complex.exp (2 * Real.pi * Complex.I * (freqEnum k : ℂ) * (u : ℂ) / (T : ℂ)) := rfl

/-- The `(k, j)`-th Fourier component `ζ_{kj} = ⟨ζ_j, ẽ_k⟩` of the `T`-period slice `ζ_j`. -/
noncomputable def pcComponent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ζ : ℝ → MeasureTheory.Lp ℂ 2 P) (T : ℝ) (k : ℕ) (j : ℤ) (ω : Ω) : ℂ :=
  ∫ v in (0 : ℝ)..T, (periodSlice ζ T j v ω) * starRingEnd ℂ (periodBasis T k v)

lemma pcComponent_def {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ζ : ℝ → MeasureTheory.Lp ℂ 2 P) (T : ℝ) (k : ℕ) (j : ℤ) :
    pcComponent ζ T k j = fun ω ↦
      ∫ v in (0 : ℝ)..T, (periodSlice ζ T j v ω) * starRingEnd ℂ (periodBasis T k v) := rfl

@[simp]
lemma pcComponent_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ζ : ℝ → MeasureTheory.Lp ℂ 2 P) (T : ℝ) (k : ℕ) (j : ℤ) (ω : Ω) :
    pcComponent ζ T k j ω =
      ∫ v in (0 : ℝ)..T, (periodSlice ζ T j v ω) * starRingEnd ℂ (periodBasis T k v) := rfl

/-- An operator-valued function `f : ℝ → (ℓ₂(ℂ) →L[ℂ] ℓ₂(ℂ))` is the *spectral density* of a
stationary sequence with correlation operators `R : ℤ → (ℓ₂(ℂ) →L[ℂ] ℓ₂(ℂ))` if `f` is
`2π`-periodic, positive semidefinite, trace-integrable on `[-π, π]`, and satisfies
`⟨R(j) e_k, e_n⟩ = (2π)^{-1} ∫_{-π}^{π} e^{i j λ} ⟨f(λ) e_k, e_n⟩ dλ` (`Section 2`). -/
structure HasSpectralDensity (R : ℤ → (SeqL2 →L[ℂ] SeqL2))
    (f : ℝ → (SeqL2 →L[ℂ] SeqL2)) : Prop where
  /-- `2π`-periodicity in frequency `λ`. -/
  periodic : Function.Periodic f (2 * Real.pi)
  /-- Interval integrability of matrix elements on `[-π, π]`. -/
  integrable_entry : ∀ k n : ℕ,
    IntervalIntegrable (fun lam ↦ inner ℂ (seqBasis n) (f lam (seqBasis k)))
      MeasureTheory.volume (-Real.pi) Real.pi
  /-- Positive semidefiniteness of `f(λ)` on `ℓ₂(ℂ)` for all `λ ∈ ℝ`. -/
  positive_semidefinite : ∀ (lam : ℝ) (x : SeqL2),
    0 ≤ (inner ℂ x (f lam x)).re ∧ (inner ℂ x (f lam x)).im = 0
  /-- Fourier inversion relation for correlation operator entries. -/
  fourier_repr : ∀ (j : ℤ) (k n : ℕ),
    inner ℂ (seqBasis n) (R j (seqBasis k)) =
      ((2 * Real.pi : ℂ)⁻¹) *
        ∫ lam in (-Real.pi)..Real.pi,
          Complex.exp (Complex.I * (j : ℂ) * (lam : ℂ)) *
            inner ℂ (seqBasis n) (f lam (seqBasis k))
  /-- Trace-class integrability of the diagonal entries on `[-π, π]`. -/
  trace_summable :
    Summable (fun k : ℕ ↦
      ((2 * Real.pi : ℝ)⁻¹) *
        ∫ lam in (-Real.pi)..Real.pi, (inner ℂ (seqBasis k) (f lam (seqBasis k))).re)

/-! ### 3. Regularity, Canonical Factorizations, Causal Filters & MSE (Section 3) -/

/-- Closed linear subspace `H_ζ(n)` of `L₂(P; ℂ)` generated by `{ζ_{kj} : k ≥ 0, j ≤ n}`. -/
noncomputable def pastSubspace {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℕ → ℤ → MeasureTheory.Lp ℂ 2 P) (n : ℤ) :
    Submodule ℂ (MeasureTheory.Lp ℂ 2 P) :=
  Submodule.topologicalClosure
    (Submodule.span ℂ {x | ∃ (k : ℕ) (j : ℤ), j ≤ n ∧ x = X k j})

lemma pastSubspace_def {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℕ → ℤ → MeasureTheory.Lp ℂ 2 P) (n : ℤ) :
    pastSubspace X n =
      Submodule.topologicalClosure
        (Submodule.span ℂ {x | ∃ (k : ℕ) (j : ℤ), j ≤ n ∧ x = X k j}) := rfl

/-- A stationary sequence `{ζ_j, j ∈ ℤ}` is *regular* if `⋂_{n ∈ ℤ} H_ζ(n) = {0}`. -/
def IsRegularSeq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℕ → ℤ → MeasureTheory.Lp ℂ 2 P) : Prop :=
  (⨅ n : ℤ, pastSubspace X n) = ⊥

lemma isRegularSeq_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℕ → ℤ → MeasureTheory.Lp ℂ 2 P) :
    IsRegularSeq X ↔ (⨅ n : ℤ, pastSubspace X n) = ⊥ := Iff.rfl

/-- A stationary sequence `{ζ_j, j ∈ ℤ}` is *singular* if `⋂_{n ∈ ℤ} H_ζ(n) = H`. -/
def IsSingularSeq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℕ → ℤ → MeasureTheory.Lp ℂ 2 P) : Prop :=
  (⨅ n : ℤ, pastSubspace X n) = ⊤

lemma isSingularSeq_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℕ → ℤ → MeasureTheory.Lp ℂ 2 P) :
    IsSingularSeq X ↔ (⨅ n : ℤ, pastSubspace X n) = ⊤ := Iff.rfl

/-- Decay conditions `∑_{j=0}^∞ ‖a_j‖ < ∞` and `∑_{j=0}^∞ (j + 1) ‖a_j‖² < ∞` on the
target functional coefficients. -/
def CoeffDecayCond (a : ℕ → SeqL2) : Prop :=
  Summable (fun j : ℕ ↦ ‖a j‖) ∧ Summable (fun j : ℕ ↦ ((j + 1 : ℝ)) * ‖a j‖ ^ 2)

lemma coeffDecayCond_iff (a : ℕ → SeqL2) :
    CoeffDecayCond a ↔
      Summable (fun j : ℕ ↦ ‖a j‖) ∧ Summable (fun j : ℕ ↦ ((j + 1 : ℝ)) * ‖a j‖ ^ 2) :=
  Iff.rfl

/-- Square-summability condition `∑_{u=0}^∞ ‖φ(u)‖² < ∞` for a causal moving-average kernel
(`Section 3`). -/
def IsCausalFactorSeq {M : ℕ} (phi : ℕ → (InnovSpace M →L[ℂ] SeqL2)) : Prop :=
  Summable (fun u : ℕ ↦ ‖phi u‖ ^ 2)

/-- Canonical factorization `f(λ) = Φ(λ) Φ(λ)^*` with `Φ(λ) = ∑_{u=0}^∞ φ(u) e^{-i u λ}`. -/
structure AdmitsCanonicalFactorization {M : ℕ} (f : ℝ → (SeqL2 →L[ℂ] SeqL2))
    (phi : ℕ → (InnovSpace M →L[ℂ] SeqL2))
    (PhiLam : ℝ → (InnovSpace M →L[ℂ] SeqL2)) : Prop where
  /-- Square-summability of the causal factor sequence `φ(u)`. -/
  summable_sq : IsCausalFactorSeq phi
  /-- Frequency-domain series representation `Φ(λ) = ∑_{u=0}^∞ φ(u) e^{-i u λ}`. -/
  hasSum_freq : ∀ lam : ℝ,
    HasSum (fun u : ℕ ↦ Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) • phi u) (PhiLam lam)
  /-- Operator factorization `f(λ) = Φ(λ) Φ(λ)^*` for every `λ ∈ ℝ`. -/
  factor_eq : ∀ lam : ℝ, f lam = (PhiLam lam).comp (ContinuousLinearMap.adjoint (PhiLam lam))

/-- Causal inverse filter `b(λ) = ∑_{u=0}^∞ b(u) e^{-i u λ}` satisfying `b(λ) d(λ) = I_M`
(`Section 3`). -/
structure IsInverseCausalFilter {M : ℕ} (b : ℕ → (SeqL2 →L[ℂ] InnovSpace M))
    (BLam : ℝ → (SeqL2 →L[ℂ] InnovSpace M))
    (DLam : ℝ → (InnovSpace M →L[ℂ] SeqL2)) : Prop where
  /-- Square-summability of `b(u)`. -/
  summable_sq : Summable (fun u : ℕ ↦ ‖b u‖ ^ 2)
  /-- Frequency-domain series representation `b(λ) = ∑_{u=0}^∞ b(u) e^{-i u λ}`. -/
  hasSum_freq : ∀ lam : ℝ,
    HasSum (fun u : ℕ ↦ Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) • b u) (BLam lam)
  /-- Left-inverse identity `b(λ) d(λ) = I_M`. -/
  left_inv_eq : ∀ lam : ℝ, (BLam lam).comp (DLam lam) = ContinuousLinearMap.id ℂ (InnovSpace M)

/-- Causal convolution `(Φ a)_q = ∑_{l=0}^q φ(q - l)ᵀ a_l` (`Section 3`). -/
noncomputable def causalConv {M : ℕ} (phi : ℕ → (InnovSpace M →L[ℂ] SeqL2))
    (a : ℕ → SeqL2) (q : ℕ) : InnovSpace M :=
  ∑ l ∈ Finset.range (q + 1), opTranspose (phi (q - l)) (a l)

lemma causalConv_def {M : ℕ} (phi : ℕ → (InnovSpace M →L[ℂ] SeqL2)) (a : ℕ → SeqL2) :
    causalConv phi a = fun q ↦ ∑ l ∈ Finset.range (q + 1), opTranspose (phi (q - l)) (a l) := rfl

@[simp]
lemma causalConv_apply {M : ℕ} (phi : ℕ → (InnovSpace M →L[ℂ] SeqL2))
    (a : ℕ → SeqL2) (q : ℕ) :
    causalConv phi a q = ∑ l ∈ Finset.range (q + 1), opTranspose (phi (q - l)) (a l) := rfl

/-- Adjoint causal convolution `(Φ^* y)_j = ∑_{u=0}^∞ conj(φ(u)) y_{u + j}`. -/
noncomputable def adjCausalConv {M : ℕ} (phi : ℕ → (InnovSpace M →L[ℂ] SeqL2))
    (y : ℕ → InnovSpace M) (j : ℕ) : SeqL2 :=
  ∑' u : ℕ, opConj (phi u) (y (u + j))

lemma adjCausalConv_def {M : ℕ} (phi : ℕ → (InnovSpace M →L[ℂ] SeqL2))
    (y : ℕ → InnovSpace M) :
    adjCausalConv phi y = fun j ↦ ∑' u : ℕ, opConj (phi u) (y (u + j)) := rfl

@[simp]
lemma adjCausalConv_apply {M : ℕ} (phi : ℕ → (InnovSpace M →L[ℂ] SeqL2))
    (y : ℕ → InnovSpace M) (j : ℕ) :
    adjCausalConv phi y j = ∑' u : ℕ, opConj (phi u) (y (u + j)) := rfl

/-- Inverse-filter adjoint convolution `(B^* w)_l = ∑_{j=0}^∞ conj(b(j)) w_{l + j}`. -/
noncomputable def invFilterAdjConv {M : ℕ} (b : ℕ → (SeqL2 →L[ℂ] InnovSpace M))
    (w : ℕ → SeqL2) (l : ℕ) : InnovSpace M :=
  ∑' j : ℕ, invOpConj (b j) (w (l + j))

lemma invFilterAdjConv_def {M : ℕ} (b : ℕ → (SeqL2 →L[ℂ] InnovSpace M))
    (w : ℕ → SeqL2) :
    invFilterAdjConv b w = fun l ↦ ∑' j : ℕ, invOpConj (b j) (w (l + j)) := rfl

@[simp]
lemma invFilterAdjConv_apply {M : ℕ} (b : ℕ → (SeqL2 →L[ℂ] InnovSpace M))
    (w : ℕ → SeqL2) (l : ℕ) :
    invFilterAdjConv b w l = ∑' j : ℕ, invOpConj (b j) (w (l + j)) := rfl

/-- Squared `ℓ₂`-norm `‖x‖² = ∑_{q=0}^∞ ‖x_q‖²` of a sequence in a normed space (`Section 3`). -/
noncomputable def seqNormSq {E : Type*} [NormedAddCommGroup E] (x : ℕ → E) : ℝ :=
  ∑' q : ℕ, ‖x q‖ ^ 2

lemma seqNormSq_def {E : Type*} [NormedAddCommGroup E] (x : ℕ → E) :
    seqNormSq x = ∑' q : ℕ, ‖x q‖ ^ 2 := rfl

/-- Sequence inner product `⟨x, y⟩ = ∑_{q=0}^∞ ⟨y_q, x_q⟩` (`Section 3`). -/
noncomputable def seqInner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : ℕ → E) : ℂ :=
  ∑' q : ℕ, inner ℂ (y q) (x q)

lemma seqInner_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : ℕ → E) :
    seqInner x y = ∑' q : ℕ, inner ℂ (y q) (x q) := rfl

/-- Causal Fourier series evaluation `h(e^{iλ}) = ∑_{j=0}^∞ h_j e^{-i j λ}` (`Section 3`). -/
noncomputable def causalSpecEval (h : ℕ → SeqL2) (lam : ℝ) : SeqL2 :=
  ∑' j : ℕ, Complex.exp (-Complex.I * (j : ℂ) * (lam : ℂ)) • h j

lemma causalSpecEval_def (h : ℕ → SeqL2) :
    causalSpecEval h = fun (lam : ℝ) ↦
      ∑' j : ℕ, Complex.exp (-Complex.I * (j : ℂ) * (lam : ℂ)) • h j := rfl

/-- Real part of the spectral quadratic form `v(λ)ᵀ f(λ) conj(v(λ))` (`Section 3`). -/
noncomputable def spectralQuadForm (f : ℝ → (SeqL2 →L[ℂ] SeqL2))
    (v : ℝ → SeqL2) (lam : ℝ) : ℝ :=
  (inner ℂ (conjSeqL2 (v lam)) (f lam (conjSeqL2 (v lam)))).re

lemma spectralQuadForm_def (f : ℝ → (SeqL2 →L[ℂ] SeqL2)) (v : ℝ → SeqL2) (lam : ℝ) :
    spectralQuadForm f v lam =
      (inner ℂ (conjSeqL2 (v lam)) (f lam (conjSeqL2 (v lam)))).re := rfl

/-- Mean-square error `Δ(h; f, g)` of the linear filter with causal spectral characteristic `h`
under uncorrelated signal and noise spectral densities `f` and `g`. -/
noncomputable def meanSquareError (f g : ℝ → (SeqL2 →L[ℂ] SeqL2))
    (a h : ℕ → SeqL2) : ℝ :=
  ((2 * Real.pi)⁻¹) *
      (∫ lam in (-Real.pi)..Real.pi,
        spectralQuadForm f (fun l ↦ causalSpecEval a l - causalSpecEval h l) lam) +
    ((2 * Real.pi)⁻¹) *
      (∫ lam in (-Real.pi)..Real.pi,
        spectralQuadForm g (causalSpecEval h) lam)

lemma meanSquareError_def (f g : ℝ → (SeqL2 →L[ℂ] SeqL2)) (a h : ℕ → SeqL2) :
    meanSquareError f g a h =
      ((2 * Real.pi)⁻¹) *
          (∫ lam in (-Real.pi)..Real.pi,
            spectralQuadForm f (fun l ↦ causalSpecEval a l - causalSpecEval h l) lam) +
        ((2 * Real.pi)⁻¹) *
          (∫ lam in (-Real.pi)..Real.pi,
            spectralQuadForm g (causalSpecEval h) lam) := rfl

/-- Admissibility of a causal spectral characteristic `h` in `L₂⁻(f)` (`Section 3`):
`h` is `ℓ₁`-summable (so `causalSpecEval h` converges absolutely and continuously) and
`spectralQuadForm f (causalSpecEval h)` is integrable on `[-π, π]`. -/
def IsCausalAdmissible (f : ℝ → (SeqL2 →L[ℂ] SeqL2)) (h : ℕ → SeqL2) : Prop :=
  Summable (fun j : ℕ ↦ ‖h j‖) ∧
    IntervalIntegrable (fun lam ↦ spectralQuadForm f (causalSpecEval h) lam)
      MeasureTheory.volume (-Real.pi) Real.pi

/-- Minimum mean-square error `Δ(f, g) = inf_{h ∈ L₂⁻(f + g)} Δ(h; f, g)` over admissible
`ℓ₁`-summable causal spectral characteristics `h`. -/
noncomputable def optimalMSE (f g : ℝ → (SeqL2 →L[ℂ] SeqL2)) (a : ℕ → SeqL2) : ℝ :=
  sInf {meanSquareError f g a h |
    (h : ℕ → SeqL2) (_ : IsCausalAdmissible (fun lam ↦ f lam + g lam) h)}

lemma optimalMSE_def (f g : ℝ → (SeqL2 →L[ℂ] SeqL2)) (a : ℕ → SeqL2) :
    optimalMSE f g a =
      sInf {meanSquareError f g a h |
        (h : ℕ → SeqL2) (_ : IsCausalAdmissible (fun lam ↦ f lam + g lam) h)} := rfl

/-- Optimal spectral characteristic `h(f, g) = A(e^{iλ}) - b(λ)ᵀ S_g(e^{iλ})` computed from
the noise factorization `g = ψ ψ^*` and total inverse filter `b d = I_M`. -/
noncomputable def optSpecCharNoise {M : ℕ} (a : ℕ → SeqL2)
    (b : ℕ → (SeqL2 →L[ℂ] InnovSpace M))
    (psi : ℕ → (InnovSpace M →L[ℂ] SeqL2)) (j : ℕ) : SeqL2 :=
  a j -
    ∑ l ∈ Finset.range (j + 1),
      invOpTranspose (b (j - l))
        (invFilterAdjConv b (adjCausalConv psi (causalConv psi a)) l)

lemma optSpecCharNoise_def {M : ℕ} (a : ℕ → SeqL2)
    (b : ℕ → (SeqL2 →L[ℂ] InnovSpace M))
    (psi : ℕ → (InnovSpace M →L[ℂ] SeqL2)) :
    optSpecCharNoise a b psi = fun j ↦
      a j -
        ∑ l ∈ Finset.range (j + 1),
          invOpTranspose (b (j - l))
            (invFilterAdjConv b (adjCausalConv psi (causalConv psi a)) l) := rfl

/-- Optimal mean-square error `Δ(f, g) = ‖Ψ a‖² - ‖B^* Ψ^* Ψ a‖²` computed from the noise
factorization `g = ψ ψ^*`. -/
noncomputable def optMSENoise {M : ℕ} (a : ℕ → SeqL2)
    (b : ℕ → (SeqL2 →L[ℂ] InnovSpace M))
    (psi : ℕ → (InnovSpace M →L[ℂ] SeqL2)) : ℝ :=
  seqNormSq (causalConv psi a) -
    seqNormSq (invFilterAdjConv b (adjCausalConv psi (causalConv psi a)))

lemma optMSENoise_def {M : ℕ} (a : ℕ → SeqL2)
    (b : ℕ → (SeqL2 →L[ℂ] InnovSpace M))
    (psi : ℕ → (InnovSpace M →L[ℂ] SeqL2)) :
    optMSENoise a b psi =
      seqNormSq (causalConv psi a) -
        seqNormSq (invFilterAdjConv b (adjCausalConv psi (causalConv psi a))) := rfl

/-- Optimal spectral characteristic `h(f, g) = b(λ)ᵀ S_f(e^{iλ})` computed from the signal
factorization `f = φ φ^*` and total inverse filter `b d = I_M`. -/
noncomputable def optSpecCharSignal {M : ℕ} (a : ℕ → SeqL2)
    (b : ℕ → (SeqL2 →L[ℂ] InnovSpace M))
    (phi : ℕ → (InnovSpace M →L[ℂ] SeqL2)) (j : ℕ) : SeqL2 :=
  ∑ l ∈ Finset.range (j + 1),
    invOpTranspose (b (j - l))
      (invFilterAdjConv b (adjCausalConv phi (causalConv phi a)) l)

lemma optSpecCharSignal_def {M : ℕ} (a : ℕ → SeqL2)
    (b : ℕ → (SeqL2 →L[ℂ] InnovSpace M))
    (phi : ℕ → (InnovSpace M →L[ℂ] SeqL2)) :
    optSpecCharSignal a b phi = fun j ↦
      ∑ l ∈ Finset.range (j + 1),
        invOpTranspose (b (j - l))
          (invFilterAdjConv b (adjCausalConv phi (causalConv phi a)) l) := rfl

lemma optSpecCharNoise_eq_sub {M : ℕ} (a : ℕ → SeqL2)
    (b : ℕ → (SeqL2 →L[ℂ] InnovSpace M))
    (psi : ℕ → (InnovSpace M →L[ℂ] SeqL2)) (j : ℕ) :
    optSpecCharNoise a b psi j = a j - optSpecCharSignal a b psi j := rfl

/-- Optimal mean-square error `Δ(f, g) = ‖Φ a‖² - ‖B^* Φ^* Φ a‖²` computed from the signal
factorization `f = φ φ^*`. -/
noncomputable def optMSESignal {M : ℕ} (a : ℕ → SeqL2)
    (b : ℕ → (SeqL2 →L[ℂ] InnovSpace M))
    (phi : ℕ → (InnovSpace M →L[ℂ] SeqL2)) : ℝ :=
  seqNormSq (causalConv phi a) -
    seqNormSq (invFilterAdjConv b (adjCausalConv phi (causalConv phi a)))

lemma optMSESignal_def {M : ℕ} (a : ℕ → SeqL2)
    (b : ℕ → (SeqL2 →L[ℂ] InnovSpace M))
    (phi : ℕ → (InnovSpace M →L[ℂ] SeqL2)) :
    optMSESignal a b phi =
      seqNormSq (causalConv phi a) -
        seqNormSq (invFilterAdjConv b (adjCausalConv phi (causalConv phi a))) := rfl

/-! ### 4. Minimax (Robust) Filtering and Moment Class `D_{0,0}` (Sections 4–5) -/

/-- Least favorable pair of spectral densities `(f⁰, g⁰) ∈ D_f × D_g` maximizing the optimal
filtering mean-square error `Δ(f, g)` over `D_f × D_g`. -/
def IsLeastFavorable (Df Dg : Set (ℝ → (SeqL2 →L[ℂ] SeqL2)))
    (f0 g0 : ℝ → (SeqL2 →L[ℂ] SeqL2))
    (optDelta : (ℝ → (SeqL2 →L[ℂ] SeqL2)) → (ℝ → (SeqL2 →L[ℂ] SeqL2)) → ℝ) : Prop :=
  f0 ∈ Df ∧ g0 ∈ Dg ∧ ∀ f ∈ Df, ∀ g ∈ Dg, optDelta f g ≤ optDelta f0 g0

lemma isLeastFavorable_iff (Df Dg : Set (ℝ → (SeqL2 →L[ℂ] SeqL2)))
    (f0 g0 : ℝ → (SeqL2 →L[ℂ] SeqL2))
    (optDelta : (ℝ → (SeqL2 →L[ℂ] SeqL2)) → (ℝ → (SeqL2 →L[ℂ] SeqL2)) → ℝ) :
    IsLeastFavorable Df Dg f0 g0 optDelta ↔
      f0 ∈ Df ∧ g0 ∈ Dg ∧ ∀ f ∈ Df, ∀ g ∈ Dg, optDelta f g ≤ optDelta f0 g0 := Iff.rfl

/-- Common admissible causal class `H_D = ⋂_{(f, g) ∈ D_f × D_g} L₂⁻(f + g)`. -/
def commonCausalClass (Df Dg : Set (ℝ → (SeqL2 →L[ℂ] SeqL2))) : Set (ℕ → SeqL2) :=
  {h | ∀ f ∈ Df, ∀ g ∈ Dg, IsCausalAdmissible (fun lam ↦ f lam + g lam) h}

lemma mem_commonCausalClass_iff {Df Dg : Set (ℝ → (SeqL2 →L[ℂ] SeqL2))}
    {h : ℕ → SeqL2} :
    h ∈ commonCausalClass Df Dg ↔
      ∀ f ∈ Df, ∀ g ∈ Dg, IsCausalAdmissible (fun lam ↦ f lam + g lam) h := Iff.rfl

/-- Minimax (robust) spectral characteristic `h⁰ ∈ H_D` minimizing the worst-case mean-square
error `sup_{(f, g) ∈ D_f × D_g} Δ(h; f, g)` over `h ∈ H_D`. -/
def IsMinimaxSpecChar (Df Dg : Set (ℝ → (SeqL2 →L[ℂ] SeqL2)))
    (a : ℕ → SeqL2) (h0 : ℕ → SeqL2) : Prop :=
  h0 ∈ commonCausalClass Df Dg ∧
    BddAbove {meanSquareError f g a h0 | (f ∈ Df) (g ∈ Dg)} ∧
    ∀ h ∈ commonCausalClass Df Dg,
      BddAbove {meanSquareError f g a h | (f ∈ Df) (g ∈ Dg)} →
      sSup {meanSquareError f g a h0 | (f ∈ Df) (g ∈ Dg)} ≤
        sSup {meanSquareError f g a h | (f ∈ Df) (g ∈ Dg)}

/-- Saddle-point property `Δ(h⁰; f, g) ≤ Δ(h⁰; f⁰, g⁰) ≤ Δ(h; f⁰, g⁰)` for all `h ∈ H_D`,
`f ∈ D_f`, and `g ∈ D_g` (`Section 4`, lines 342–344). -/
def IsSaddlePoint (Df Dg : Set (ℝ → (SeqL2 →L[ℂ] SeqL2)))
    (a : ℕ → SeqL2) (h0 : ℕ → SeqL2)
    (f0 g0 : ℝ → (SeqL2 →L[ℂ] SeqL2)) : Prop :=
  h0 ∈ commonCausalClass Df Dg ∧
    f0 ∈ Df ∧
    g0 ∈ Dg ∧
    (∀ f ∈ Df, ∀ g ∈ Dg, meanSquareError f g a h0 ≤ meanSquareError f0 g0 a h0) ∧
    (∀ h ∈ commonCausalClass Df Dg, meanSquareError f0 g0 a h0 ≤ meanSquareError f0 g0 a h)

/-- Single-process second-moment spectral density class prescribing integrable quadratic forms and
coordinate variances `(2π)^{-1} ∫_{-π}^{π} f_{kk}(λ) dλ = p_k` (`Section 5`). -/
def momentDensityClass (p : ℕ → ℝ) : Set (ℝ → (SeqL2 →L[ℂ] SeqL2)) :=
  {f |
    (∀ (lam : ℝ) (x : SeqL2),
      0 ≤ (inner ℂ x (f lam x)).re ∧ (inner ℂ x (f lam x)).im = 0) ∧
    (∀ (v : ℝ → SeqL2), Continuous v →
      IntervalIntegrable (fun lam ↦ (inner ℂ (v lam) (f lam (v lam))).re)
        MeasureTheory.volume (-Real.pi) Real.pi) ∧
    (∀ k : ℕ,
      ((2 * Real.pi)⁻¹) *
          ∫ lam in (-Real.pi)..Real.pi, (inner ℂ (seqBasis k) (f lam (seqBasis k))).re =
        p k)}

lemma mem_momentDensityClass_iff {p : ℕ → ℝ} {f : ℝ → (SeqL2 →L[ℂ] SeqL2)} :
    f ∈ momentDensityClass p ↔
      (∀ (lam : ℝ) (x : SeqL2),
        0 ≤ (inner ℂ x (f lam x)).re ∧ (inner ℂ x (f lam x)).im = 0) ∧
      (∀ (v : ℝ → SeqL2), Continuous v →
        IntervalIntegrable (fun lam ↦ (inner ℂ (v lam) (f lam (v lam))).re)
          MeasureTheory.volume (-Real.pi) Real.pi) ∧
      (∀ k : ℕ,
        ((2 * Real.pi)⁻¹) *
            ∫ lam in (-Real.pi)..Real.pi, (inner ℂ (seqBasis k) (f lam (seqBasis k))).re =
          p k) := Iff.rfl

/-- Rank-one outer-product operator `u v^* : E₂ →L[ℂ] E₁` mapping `x ↦ ⟨v, x⟩ u`
(`Section 5`, lines 361–373). -/
noncomputable def rankOneOp {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (u : E₁) (v : E₂) : E₂ →L[ℂ] E₁ :=
  ContinuousLinearMap.smulRight (innerSL ℂ v) u

@[simp]
lemma rankOneOp_apply {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (u : E₁) (v x : E₂) :
    rankOneOp u v x = inner ℂ v x • u := rfl

lemma memℓp_diagSq_mul (α : ℕ → ℝ)
    (hα : BddAbove (Set.range fun k : ℕ ↦ (α k) ^ 2)) (x : SeqL2) :
    Memℓp (fun k : ℕ ↦ (((α k) ^ 2 : ℝ) : ℂ) * x k) 2 := by
  have hx : Memℓp (x : ℕ → ℂ) 2 := x.2
  rw [memℓp_gen_iff (by norm_num)] at hx
  refine (memℓp_gen_iff (by norm_num)).mpr ?_
  let M : ℝ := ⨆ k : ℕ, (α k) ^ 2
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    (hx.mul_left (M ^ (2 : ℝ)))
  have hle : (α k) ^ 2 ≤ M := le_ciSup hα k
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
    Real.mul_rpow (sq_nonneg _) (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (sq_nonneg _) hle (by positivity)) (by positivity)

/-- Bounded diagonal operator `{α_k² δ_{kn}}_{k,n=0}^∞` on `ℓ₂(ℂ)` (`Section 5`, lines 361–373). -/
noncomputable def diagSqOp (α : ℕ → ℝ)
    (hα : BddAbove (Set.range fun k : ℕ ↦ (α k) ^ 2)) : SeqL2 →L[ℂ] SeqL2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun k ↦ (((α k) ^ 2 : ℝ) : ℂ) * x k, memℓp_diagSq_mul α hα x⟩
      map_add' := fun x y ↦ by
        ext k
        change (((α k) ^ 2 : ℝ) : ℂ) * (x k + y k) =
          (((α k) ^ 2 : ℝ) : ℂ) * x k + (((α k) ^ 2 : ℝ) : ℂ) * y k
        ring
      map_smul' := fun c x ↦ by
        ext k
        change (((α k) ^ 2 : ℝ) : ℂ) * (c * x k) = c * ((((α k) ^ 2 : ℝ) : ℂ) * x k)
        ring }
    (⨆ k : ℕ, (α k) ^ 2) fun x ↦ by
      let M : ℝ := ⨆ k : ℕ, (α k) ^ 2
      have hM0 : 0 ≤ M := (sq_nonneg (α 0)).trans (le_ciSup hα 0)
      let y : SeqL2 := ⟨fun k ↦ (((α k) ^ 2 : ℝ) : ℂ) * x k, memℓp_diagSq_mul α hα x⟩
      change ‖y‖ ≤ M * ‖x‖
      have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) y
      have h2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
      norm_num at h1 h2
      have hsum_x : Summable (fun k : ℕ ↦ ‖x k‖ ^ 2) := by
        have hx : Memℓp (x : ℕ → ℂ) 2 := x.2
        rw [memℓp_gen_iff (by norm_num)] at hx
        simpa using hx
      have hsum_y : Summable (fun k : ℕ ↦ ‖y k‖ ^ 2) := by
        have hy : Memℓp (y : ℕ → ℂ) 2 := y.2
        rw [memℓp_gen_iff (by norm_num)] at hy
        simpa using hy
      have hle_tsum : (∑' k : ℕ, ‖y k‖ ^ 2) ≤ M ^ 2 * ∑' k : ℕ, ‖x k‖ ^ 2 := by
        rw [← tsum_mul_left]
        refine hsum_y.tsum_le_tsum (fun k ↦ ?_) (hsum_x.mul_left (M ^ 2))
        have hle : (α k) ^ 2 ≤ M := le_ciSup hα k
        change ‖(((α k) ^ 2 : ℝ) : ℂ) * x k‖ ^ 2 ≤ M ^ 2 * ‖x k‖ ^ 2
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (sq_nonneg _) hle 2) (sq_nonneg _)
      have hsq : ‖y‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
        rw [mul_pow, h1, h2]
        exact hle_tsum
      exact le_of_sq_le_sq hsq (mul_nonneg hM0 (norm_nonneg x))

@[simp]
lemma diagSqOp_apply (α : ℕ → ℝ) (hα : BddAbove (Set.range fun k : ℕ ↦ (α k) ^ 2))
    (x : SeqL2) (k : ℕ) :
    diagSqOp α hα x k = (((α k) ^ 2 : ℝ) : ℂ) * x k := rfl

lemma inner_seqBasis_diagSqOp (α : ℕ → ℝ) (hα : BddAbove (Set.range fun k : ℕ ↦ (α k) ^ 2))
    (k n : ℕ) :
    inner ℂ (seqBasis k) (diagSqOp α hα (seqBasis n)) =
      if k = n then (((α k) ^ 2 : ℝ) : ℂ) else 0 := by
  rw [inner_seqBasis_left, diagSqOp_apply, seqBasis_apply]
  by_cases h : k = n
  · subst h
    simp
  · simp [h]

/-- Moment-constrained spectral density class `D_{0,0}` prescribing integrable quadratic forms and
coordinate variances `(2π)^{-1} ∫_{-π}^{π} f_{kk}(λ) dλ = p_k` and
`(2π)^{-1} ∫_{-π}^{π} g_{kk}(λ) dλ = q_k` (`Section 5`). -/
def momentClassD00 (p q : ℕ → ℝ) :
    Set ((ℝ → (SeqL2 →L[ℂ] SeqL2)) × (ℝ → (SeqL2 →L[ℂ] SeqL2))) :=
  {fg |
    (∀ (lam : ℝ) (x : SeqL2),
      0 ≤ (inner ℂ x (fg.1 lam x)).re ∧ (inner ℂ x (fg.1 lam x)).im = 0) ∧
    (∀ (lam : ℝ) (x : SeqL2),
      0 ≤ (inner ℂ x (fg.2 lam x)).re ∧ (inner ℂ x (fg.2 lam x)).im = 0) ∧
    (∀ (v : ℝ → SeqL2), Continuous v →
      IntervalIntegrable (fun lam ↦ (inner ℂ (v lam) (fg.1 lam (v lam))).re)
        MeasureTheory.volume (-Real.pi) Real.pi) ∧
    (∀ (v : ℝ → SeqL2), Continuous v →
      IntervalIntegrable (fun lam ↦ (inner ℂ (v lam) (fg.2 lam (v lam))).re)
        MeasureTheory.volume (-Real.pi) Real.pi) ∧
    (∀ k : ℕ,
      ((2 * Real.pi)⁻¹) *
          ∫ lam in (-Real.pi)..Real.pi, (inner ℂ (seqBasis k) (fg.1 lam (seqBasis k))).re =
        p k) ∧
    (∀ k : ℕ,
      ((2 * Real.pi)⁻¹) *
          ∫ lam in (-Real.pi)..Real.pi, (inner ℂ (seqBasis k) (fg.2 lam (seqBasis k))).re =
        q k)}

lemma mem_momentClassD00_iff {p q : ℕ → ℝ}
    {fg : (ℝ → (SeqL2 →L[ℂ] SeqL2)) × (ℝ → (SeqL2 →L[ℂ] SeqL2))} :
    fg ∈ momentClassD00 p q ↔
      (∀ (lam : ℝ) (x : SeqL2),
        0 ≤ (inner ℂ x (fg.1 lam x)).re ∧ (inner ℂ x (fg.1 lam x)).im = 0) ∧
      (∀ (lam : ℝ) (x : SeqL2),
        0 ≤ (inner ℂ x (fg.2 lam x)).re ∧ (inner ℂ x (fg.2 lam x)).im = 0) ∧
      (∀ (v : ℝ → SeqL2), Continuous v →
        IntervalIntegrable (fun lam ↦ (inner ℂ (v lam) (fg.1 lam (v lam))).re)
          MeasureTheory.volume (-Real.pi) Real.pi) ∧
      (∀ (v : ℝ → SeqL2), Continuous v →
        IntervalIntegrable (fun lam ↦ (inner ℂ (v lam) (fg.2 lam (v lam))).re)
          MeasureTheory.volume (-Real.pi) Real.pi) ∧
      (∀ k : ℕ,
        ((2 * Real.pi)⁻¹) *
            ∫ lam in (-Real.pi)..Real.pi, (inner ℂ (seqBasis k) (fg.1 lam (seqBasis k))).re =
          p k) ∧
      (∀ k : ℕ,
        ((2 * Real.pi)⁻¹) *
            ∫ lam in (-Real.pi)..Real.pi, (inner ℂ (seqBasis k) (fg.2 lam (seqBasis k))).re =
          q k) := Iff.rfl

end Papers.arxiv_2511_00990
