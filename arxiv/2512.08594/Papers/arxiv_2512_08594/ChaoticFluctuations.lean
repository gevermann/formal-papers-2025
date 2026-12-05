module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Verhulst, "A conceptual model for
   growth by Capital-Education investments", arXiv:2512.08594v1 (2025-12-09),
   https://arxiv.org/abs/2512.08594v1. Original paper copyright (c) 2025 Ferdinand Verhulst,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2512_08594.Defs
import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Chaotic Fluctuations of Capital Investments and the NE9 System (`arXiv:2512.08594v1`)

Smoothness, equilibrium-free structure, coordinate divergence, maximal local flow, generalized
time-averaging properties, and global forward well-posedness with positive-quadrant compact
trapping for the chaotically modulated Capital–Education system in Ferdinand Verhulst, *A
conceptual model for growth by Capital-Education investments* (`arXiv:2512.08594v1`,
`Econmodel.tex`, 2025-12-09), formalized under standard Lean axioms.

## Main declarations

1. **Three-dimensional NE9 chaotic system**: `contDiff_ne9FieldWithParam`, `contDiff_ne9Field`,
   `ne9FieldWithParam_ne_zero`, `ne9Field_ne_zero`, `ne9FieldWithParam_zero_eq_zero_iff`,
   `divergence_ne9FieldWithParam`, `divergence_ne9Field`, `divergence_ne9Field_ne9Init`,
   `ne9Field_ne9Init`, `exists_maximalSolution_ne9Field`.
2. **Generalized non-periodic time average `timeAverage`**: `timeAverage_const`,
   `timeAverage_affine`, `timeAverage_mem_Icc`, `hasDerivAt_timeAverage`.
3. **Modulated Capital–Education ODE (`modulatedBasicField`)**:
   `existsUnique_globalForward_modulatedBasicField`, `existsUnique_globalForward_hypeCycle`,
   `existsUnique_globalForward_erraticPolicy`, `benchmark_hypeCycle_sin_witness`.

## Source correspondence

Corresponds to `arXiv:2512.08594v1` (`Econmodel.tex`, 2025-12-09), Subsection 2.2
(*Chaotic fluctuations of investments*, lines 364–418):
* Eq. `(13)` (`\label{sys1chaos}`, lines 390–394, 411–417) and Figure 4 (`\label{Ychaos}`,
  lines 365–379): `existsUnique_globalForward_modulatedBasicField`,
  `existsUnique_globalForward_hypeCycle`, `existsUnique_globalForward_erraticPolicy`,
  `benchmark_hypeCycle_sin_witness`.
* Eq. `(14)` (`\label{NE9}`, lines 395–401): `contDiff_ne9FieldWithParam`, `contDiff_ne9Field`,
  `ne9FieldWithParam_ne_zero`, `ne9Field_ne_zero`, `ne9FieldWithParam_zero_eq_zero_iff`,
  `divergence_ne9FieldWithParam`, `divergence_ne9Field`, `divergence_ne9Field_ne9Init`,
  `ne9Field_ne9Init`, `exists_maximalSolution_ne9Field`.
* Eq. `(15)` (`\label{average}`, lines 402–410): `timeAverage_const`, `timeAverage_affine`,
  `timeAverage_mem_Icc`, `hasDerivAt_timeAverage`.

## Formalization Notes

None in this subsection.
-/

public section

namespace Papers.arxiv_2512_08594

open PaperLib
open scoped Topology

/-! ### 1. Smoothness, no-equilibrium property, divergence, and local flow of NE9 -/

/-- The parametric NE9 vector field `ne9FieldWithParam a` is `C^∞` smooth on `Fin 3 → ℝ`. -/
theorem contDiff_ne9FieldWithParam (a : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (ne9FieldWithParam a) := by
  have hc : ∀ j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun u : Fin 3 → ℝ ↦ u j) :=
    fun j ↦ contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) j
  rw [contDiff_pi]
  intro i
  fin_cases i
  · change ContDiff ℝ (⊤ : ℕ∞) fun u : Fin 3 → ℝ ↦ ne9FieldWithParam a u 0
    rw [funext (ne9FieldWithParam_apply_zero a)]; exact hc 1
  · change ContDiff ℝ (⊤ : ℕ∞) fun u : Fin 3 → ℝ ↦ ne9FieldWithParam a u 1
    rw [funext (ne9FieldWithParam_apply_one a)]
    exact (hc 0).neg.sub ((hc 1).mul (hc 2))
  · change ContDiff ℝ (⊤ : ℕ∞) fun u : Fin 3 → ℝ ↦ ne9FieldWithParam a u 2
    rw [funext (ne9FieldWithParam_apply_two a)]
    exact (((hc 0).neg.mul (hc 2)).add (contDiff_const.mul ((hc 0).pow 2))).sub contDiff_const

/-- The chaotic NE9 vector field `ne9Field` (`a = 55 / 100`) is `C^∞` smooth on `Fin 3 → ℝ`. -/
theorem contDiff_ne9Field : ContDiff ℝ (⊤ : ℕ∞) ne9Field := by
  rw [ne9Field_def]; exact contDiff_ne9FieldWithParam (55 / 100)

/-- **No-equilibrium theorem for NE9**: for every nonzero parameter `a ≠ 0`, `ne9FieldWithParam a`
has no equilibrium points anywhere in `Fin 3 → ℝ`. -/
theorem ne9FieldWithParam_ne_zero {a : ℝ} (ha : a ≠ 0) (u : Fin 3 → ℝ) :
    ne9FieldWithParam a u ≠ 0 := by
  intro h
  have h0 : u 1 = 0 := by simpa [ne9FieldWithParam_apply_zero] using congrFun h 0
  have h1 : -u 0 - u 1 * u 2 = 0 := by simpa [ne9FieldWithParam_apply_one] using congrFun h 1
  have h2 : -u 0 * u 2 + 7 * u 0 ^ 2 - a = 0 := by
    simpa [ne9FieldWithParam_apply_two] using congrFun h 2
  have hu0 : u 0 = 0 := by rw [h0] at h1; linarith
  rw [hu0] at h2
  exact ha (by linarith)

/-- The chaotic NE9 vector field `ne9Field` (`a = 55 / 100`) vanishes nowhere on `Fin 3 → ℝ`. -/
theorem ne9Field_ne_zero (u : Fin 3 → ℝ) : ne9Field u ≠ 0 := by
  rw [ne9Field_def]; exact ne9FieldWithParam_ne_zero (by norm_num) u

/-- Degenerate equilibrium bifurcation at `a = 0`: `ne9FieldWithParam 0 u = 0` holds if and only
if `u` lies on the vertical coordinate axis `u 0 = 0 ∧ u 1 = 0`. -/
theorem ne9FieldWithParam_zero_eq_zero_iff (u : Fin 3 → ℝ) :
    ne9FieldWithParam 0 u = 0 ↔ u 0 = 0 ∧ u 1 = 0 := by
  constructor
  · intro h
    have h0 : u 1 = 0 := by simpa [ne9FieldWithParam_apply_zero] using congrFun h 0
    have h1 : -u 0 - u 1 * u 2 = 0 := by simpa [ne9FieldWithParam_apply_one] using congrFun h 1
    exact ⟨by rw [h0] at h1; linarith, h0⟩
  · rintro ⟨hu0, hu1⟩
    ext i; fin_cases i <;> simp [hu0, hu1]

/-- Coordinate divergence of `ne9FieldWithParam a`:
`∂(u₁)/∂u₀ + ∂(-u₀ - u₁ u₂)/∂u₁ + ∂(-u₀ u₂ + 7 u₀² - a)/∂u₂ = -u₀ - u₂`. -/
theorem divergence_ne9FieldWithParam (a : ℝ) (u : Fin 3 → ℝ) :
    Dynamics.divergence (ne9FieldWithParam a) u = -u 0 - u 2 := by
  rw [Dynamics.divergence_def, Fin.sum_univ_three]
  have hd : ∀ i : Fin 3, DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y i) u := fun i ↦
    (hasFDerivAt_apply (𝕜 := ℝ) i u).differentiableAt
  have h0 : Dynamics.partialDeriv 0 (fun y ↦ ne9FieldWithParam a y 0) u = 0 := by
    rw [show (fun y ↦ ne9FieldWithParam a y 0) = fun y : Fin 3 → ℝ ↦ y 1 from
      funext (ne9FieldWithParam_apply_zero a)]
    exact Dynamics.partialDeriv_coord_of_ne (by decide) u
  have h1 : Dynamics.partialDeriv 1 (fun y ↦ ne9FieldWithParam a y 1) u = -u 2 := by
    rw [show (fun y ↦ ne9FieldWithParam a y 1) = fun y : Fin 3 → ℝ ↦ -y 0 - y 1 * y 2 from
      funext (ne9FieldWithParam_apply_one a),
      Dynamics.partialDeriv_sub 1 (hd 0).fun_neg ((hd 1).fun_mul (hd 2)),
      Dynamics.partialDeriv_neg, Dynamics.partialDeriv_mul 1 (hd 1) (hd 2),
      Dynamics.partialDeriv_coord_of_ne (by decide), Dynamics.partialDeriv_coord_self,
      Dynamics.partialDeriv_coord_of_ne (by decide)]
    ring
  have h2 : Dynamics.partialDeriv 2 (fun y ↦ ne9FieldWithParam a y 2) u = -u 0 := by
    have hf : (fun y ↦ ne9FieldWithParam a y 2) =
        fun y : Fin 3 → ℝ ↦ (-y 0 * y 2 + 7 * (y 0 * y 0)) - a := by
      ext y; rw [ne9FieldWithParam_apply_two]; ring
    rw [hf,
      Dynamics.partialDeriv_sub 2
        (((hd 0).fun_neg.fun_mul (hd 2)).fun_add
          ((differentiableAt_const _).fun_mul ((hd 0).fun_mul (hd 0))))
        (differentiableAt_const a),
      Dynamics.partialDeriv_add 2 ((hd 0).fun_neg.fun_mul (hd 2))
        ((differentiableAt_const _).fun_mul ((hd 0).fun_mul (hd 0))),
      Dynamics.partialDeriv_mul 2 (hd 0).fun_neg (hd 2), Dynamics.partialDeriv_neg,
      Dynamics.partialDeriv_const_mul, Dynamics.partialDeriv_mul 2 (hd 0) (hd 0),
      Dynamics.partialDeriv_const, Dynamics.partialDeriv_coord_self,
      Dynamics.partialDeriv_coord_of_ne (by decide)]
    ring
  rw [h0, h1, h2]; ring

/-- Coordinate divergence of `ne9Field` at state `u : Fin 3 → ℝ`. -/
theorem divergence_ne9Field (u : Fin 3 → ℝ) :
    Dynamics.divergence ne9Field u = -u 0 - u 2 := by
  rw [ne9Field_def, divergence_ne9FieldWithParam]

/-- At the initial state `ne9Init = (1 / 2, 0, 0)`, `ne9Field` has negative divergence `-1 / 2`,
reflecting local phase-space volume contraction around `ne9Init`. -/
theorem divergence_ne9Field_ne9Init :
    Dynamics.divergence ne9Field ne9Init = -1 / 2 := by
  rw [divergence_ne9Field, ne9Init_apply_zero, ne9Init_apply_two]; norm_num

/-- Explicit initial velocity `ne9Field ne9Init = ![0, -1 / 2, 6 / 5]` at `ne9Init`. -/
theorem ne9Field_ne9Init : ne9Field ne9Init = ![0, -1 / 2, 6 / 5] := by
  ext i
  fin_cases i
  · simp
  · change ne9Field ne9Init 1 = (-1 / 2 : ℝ); simp; norm_num
  · change ne9Field ne9Init 2 = (6 / 5 : ℝ); simp; norm_num

/-- Existence, uniqueness, and blow-up alternative for the maximal smooth local trajectory of
`ne9Field` starting from `ne9Init`. -/
theorem exists_maximalSolution_ne9Field :
    ∃ (J : Set ℝ) (γ : ℝ → Fin 3 → ℝ),
      IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ γ 0 = ne9Init ∧
      (∀ t ∈ J, HasDerivAt γ (ne9Field (γ t)) t) ∧
      (∀ (I : Set ℝ) (δ : ℝ → Fin 3 → ℝ), IsOpen I → I.OrdConnected → (0 : ℝ) ∈ I →
        δ 0 = ne9Init → (∀ t ∈ I, HasDerivAt δ (ne9Field (δ t)) t) →
        I ⊆ J ∧ Set.EqOn δ γ I) ∧
      (∀ (T : ℝ) (δ : ℝ → Fin 3 → ℝ), 0 < T → δ 0 = ne9Init →
        (∀ t ∈ Set.Ico 0 T, HasDerivWithinAt δ (ne9Field (δ t)) (Set.Ici 0) t) →
        Set.Ico 0 T ⊆ J ∧ Set.EqOn δ γ (Set.Ico 0 T)) ∧
      (BddAbove J → ∀ K : Set (Fin 3 → ℝ), IsCompact K →
        ∀ᶠ t in 𝓝[<] (sSup J), γ t ∉ K) := by
  obtain ⟨J, γ, hJo, hJord, h0J, hγ0, hsol, huniqI, huniqT, hblow⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ
      ((contDiff_ne9Field.of_le (by simp)).contDiffOn) (Set.mem_univ ne9Init)
  exact ⟨J, γ, hJo, hJord, h0J, hγ0, fun t ht ↦ (hsol t ht).2,
    fun I δ hIo hIord h0I hδ0 hδ ↦ huniqI I δ hIo hIord h0I hδ0 fun t ht ↦ ⟨trivial, hδ t ht⟩,
    fun T δ hT hδ0 hδ ↦ huniqT T δ hT hδ0 fun t ht ↦ ⟨trivial, hδ t ht⟩,
    fun hbdd K hK ↦ hblow hbdd K hK (Set.subset_univ K)⟩

/-! ### 2. Generalized non-periodic time average `timeAverage` -/

/-- The generalized time average of a constant signal `c` equals `c` for every `t ≠ 0`. -/
theorem timeAverage_const (c : ℝ) {t : ℝ} (ht : t ≠ 0) :
    timeAverage (fun _ ↦ c) t = c := by
  rw [timeAverage_def, intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← mul_assoc,
    inv_mul_cancel₀ ht, one_mul]

/-- Affine linearity of `timeAverage`: the time average of the modulated capital investment fraction
`s_k + c * x(s)` equals `s_k + c * timeAverage x t`. -/
theorem timeAverage_affine (sK c : ℝ) {x : ℝ → ℝ} {t : ℝ} (ht : t ≠ 0)
    (hx : IntervalIntegrable x MeasureTheory.volume 0 t) :
    timeAverage (fun s ↦ sK + c * x s) t = sK + c * timeAverage x t := by
  rw [timeAverage_def, timeAverage_def,
    intervalIntegral.integral_add intervalIntegrable_const (hx.const_mul c),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul, sub_zero]
  field_simp [ht]

/-- Any continuous signal bounded between `m` and `M` on `[0, t]` (`t > 0`) has its time average
`timeAverage x t` in `[m, M]`. -/
theorem timeAverage_mem_Icc {x : ℝ → ℝ} {t m M : ℝ} (ht : 0 < t)
    (hx : ContinuousOn x (Set.Icc 0 t)) (hb : ∀ s ∈ Set.Icc 0 t, m ≤ x s ∧ x s ≤ M) :
    timeAverage x t ∈ Set.Icc m M := by
  have hxi : IntervalIntegrable x MeasureTheory.volume 0 t := hx.intervalIntegrable_of_Icc ht.le
  have hlo := intervalIntegral.integral_mono_on ht.le intervalIntegrable_const hxi
    fun s hs ↦ (hb s hs).1
  have hhi := intervalIntegral.integral_mono_on ht.le hxi intervalIntegrable_const
    fun s hs ↦ (hb s hs).2
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hlo hhi
  rw [Set.mem_Icc, timeAverage_def]
  exact ⟨by calc m = t⁻¹ * (t * m) := by field_simp [ht.ne']
    _ ≤ t⁻¹ * ∫ s in (0 : ℝ)..t, x s := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr ht.le),
    by calc t⁻¹ * ∫ s in (0 : ℝ)..t, x s ≤ t⁻¹ * (t * M) :=
        mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr ht.le)
      _ = M := by field_simp [ht.ne']⟩

/-- Relaxation differential equation for `timeAverage`: for continuous `x` and `t ≠ 0`,
`d/dt (timeAverage x t) = (x t - timeAverage x t) / t`. -/
theorem hasDerivAt_timeAverage {x : ℝ → ℝ} (hx : Continuous x) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (timeAverage x) ((x t - timeAverage x t) / t) t := by
  have hfun : timeAverage x = fun u ↦ u⁻¹ * ∫ s in (0 : ℝ)..u, x s :=
    funext fun u ↦ timeAverage_def x u
  have hint : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, x s) (x t) t :=
    intervalIntegral.integral_hasDerivAt_right (hx.intervalIntegrable 0 t)
      (hx.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 t)) hx.continuousAt
  rw [hfun]
  convert (hasDerivAt_inv ht).mul hint using 1
  dsimp only
  field_simp [ht]; ring

/-! ### 3. Global forward existence, uniqueness, and compact trapping for `modulatedBasicField` -/

private theorem basicEquil_identities {α β sK δK sR δR : ℝ}
    (hαβ : α + β < 1) (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < sR) (hδR : 0 < δR) :
    sK * cobbDouglasOutput α β (equilEducation α β sK δK sR δR)
        (equilCapital α β sK δK sR δR) = δK * equilCapital α β sK δK sR δR ∧
      sR * cobbDouglasOutput α β (equilEducation α β sK δK sR δR)
        (equilCapital α β sK δK sR δR) = δR * equilEducation α β sK δK sR δR := by
  have hqR : 0 < sR / δR := div_pos hsR hδR
  have hqK : 0 < sK / δK := div_pos hsK hδK
  have hden : 1 - α - β ≠ 0 := by linarith
  set qR := sR / δR; set qK := sK / δK; set c := (1 - α - β)⁻¹
  have hY : cobbDouglasOutput α β (equilEducation α β sK δK sR δR)
      (equilCapital α β sK δK sR δR) = qR ^ (α * c) * qK ^ (β * c) := by
    rw [cobbDouglasOutput_def, equilEducation_def, equilCapital_def,
      ← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg hqR.le _) (Real.rpow_nonneg hqK.le _)),
      ← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg hqR.le _) (Real.rpow_nonneg hqK.le _)),
      Real.mul_rpow (Real.rpow_nonneg hqR.le _) (Real.rpow_nonneg hqK.le _),
      Real.mul_rpow (Real.rpow_nonneg hqR.le _) (Real.rpow_nonneg hqK.le _),
      ← Real.rpow_mul hqR.le, ← Real.rpow_mul hqK.le,
      ← Real.rpow_mul hqR.le, ← Real.rpow_mul hqK.le]
    have hmul :
        qR ^ ((1 - β) * (c * α)) * qK ^ (β * (c * α)) *
          (qR ^ (α * (c * β)) * qK ^ ((1 - α) * (c * β))) =
        (qR ^ ((1 - β) * (c * α)) * qR ^ (α * (c * β))) *
          (qK ^ (β * (c * α)) * qK ^ ((1 - α) * (c * β))) := by ring
    rw [hmul, ← Real.rpow_add hqR, ← Real.rpow_add hqK]
    congr 1 <;> (congr 1; ring)
  constructor
  · have hexp : 1 + β * c = (1 - α) * c := by dsimp [c]; field_simp [hden]; ring
    have hK : equilCapital α β sK δK sR δR = qK * (qR ^ (α * c) * qK ^ (β * c)) := by
      rw [equilCapital_def, Real.mul_rpow (Real.rpow_nonneg hqR.le _) (Real.rpow_nonneg hqK.le _),
        ← Real.rpow_mul hqR.le, ← Real.rpow_mul hqK.le, ← hexp, Real.rpow_add hqK, Real.rpow_one]
      ring
    rw [hY, hK]; dsimp [qK]; field_simp [hδK.ne']
  · have hexp : 1 + α * c = (1 - β) * c := by dsimp [c]; field_simp [hden]; ring
    have hE : equilEducation α β sK δK sR δR = qR * (qR ^ (α * c) * qK ^ (β * c)) := by
      rw [equilEducation_def, Real.mul_rpow (Real.rpow_nonneg hqR.le _) (Real.rpow_nonneg hqK.le _),
        ← Real.rpow_mul hqR.le, ← Real.rpow_mul hqK.le, ← hexp, Real.rpow_add hqR, Real.rpow_one]
      ring
    rw [hY, hE]; dsimp [qR]; field_simp [hδR.ne']

private def boxClamp (a b u : ℝ) : ℝ := max a (min b u)

private theorem boxClamp_mem_Icc {a b : ℝ} (hab : a ≤ b) (u : ℝ) :
    boxClamp a b u ∈ Set.Icc a b := ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private theorem boxClamp_eq_self {a b u : ℝ} (hu : u ∈ Set.Icc a b) : boxClamp a b u = u := by
  dsimp [boxClamp]; rw [min_eq_right hu.2, max_eq_right hu.1]

private theorem boxClamp_eq_left {a b u : ℝ} (hab : a ≤ b) (hu : u ≤ a) : boxClamp a b u = a := by
  dsimp [boxClamp]; rw [min_eq_right (hu.trans hab), max_eq_left hu]

private theorem boxClamp_eq_right {a b u : ℝ} (hab : a ≤ b) (hu : b ≤ u) : boxClamp a b u = b := by
  dsimp [boxClamp]; rw [min_eq_left hu, max_eq_right hab]

private theorem abs_min_sub_le (b u v : ℝ) : |min b u - min b v| ≤ |u - v| := by
  rcases le_total b u with hu | hu <;> rcases le_total b v with hv | hv
  · rw [min_eq_left hu, min_eq_left hv, sub_self, abs_zero]; exact abs_nonneg _
  · rw [min_eq_left hu, min_eq_right hv, abs_of_nonneg (sub_nonneg.mpr hv)]
    linarith [le_abs_self (u - v)]
  · rw [min_eq_right hu, min_eq_left hv, abs_of_nonpos (sub_nonpos.mpr hu), abs_sub_comm]
    linarith [le_abs_self (v - u)]
  · rw [min_eq_right hu, min_eq_right hv]

private theorem abs_max_sub_le (a u v : ℝ) : |max a u - max a v| ≤ |u - v| := by
  rcases le_total a u with hu | hu <;> rcases le_total a v with hv | hv
  · rw [max_eq_right hu, max_eq_right hv]
  · rw [max_eq_right hu, max_eq_left hv, abs_of_nonneg (sub_nonneg.mpr hu)]
    linarith [le_abs_self (u - v)]
  · rw [max_eq_left hu, max_eq_right hv, abs_of_nonpos (sub_nonpos.mpr hv), abs_sub_comm]
    linarith [le_abs_self (v - u)]
  · rw [max_eq_left hu, max_eq_left hv, sub_self, abs_zero]; exact abs_nonneg _

private theorem abs_boxClamp_sub_le (a b u v : ℝ) :
    |boxClamp a b u - boxClamp a b v| ≤ |u - v| :=
  (abs_max_sub_le a (min b u) (min b v)).trans (abs_min_sub_le b u v)

private theorem abs_rpow_boxClamp_sub_le {r a b : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (ha : 0 < a) (hab : a ≤ b) (u v : ℝ) :
    |(boxClamp a b u) ^ r - (boxClamp a b v) ^ r| ≤ (r * a ^ (r - 1)) * |u - v| := by
  have hmvt : ‖(boxClamp a b u) ^ r - (boxClamp a b v) ^ r‖ ≤
      (r * a ^ (r - 1)) * ‖boxClamp a b u - boxClamp a b v‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z : ℝ ↦ z ^ r) (f' := fun z : ℝ ↦ r * z ^ (r - 1)) (s := Set.Icc a b)
      (fun z hz ↦ (Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le hz.1).ne')).hasDerivWithinAt)
      (fun z hz ↦ ?_) (convex_Icc a b) (boxClamp_mem_Icc hab v) (boxClamp_mem_Icc hab u)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr0.le (Real.rpow_nonneg (ha.le.trans hz.1) _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha hz.1 (by linarith)) hr0.le
  simpa only [Real.norm_eq_abs] using hmvt.trans
    (mul_le_mul_of_nonneg_left (abs_boxClamp_sub_le a b u v)
      (mul_nonneg hr0.le (Real.rpow_nonneg ha.le _)))

private noncomputable def clampedModulatedField
    (α β sK δK sR δR c : ℝ) (x : ℝ → ℝ) (aK bK aE bE : ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  modulatedBasicField α β sK δK sR δR c (fun τ ↦ x (max 0 τ)) t
    (boxClamp aK bK p.1, boxClamp aE bE p.2)

private theorem clampedModulatedField_eq_of_mem
    {α β sK δK sR δR c aK bK aE bE t : ℝ} {x : ℝ → ℝ} {p : ℝ × ℝ}
    (ht : 0 ≤ t) (hpK : p.1 ∈ Set.Icc aK bK) (hpE : p.2 ∈ Set.Icc aE bE) :
    clampedModulatedField α β sK δK sR δR c x aK bK aE bE t p =
      modulatedBasicField α β sK δK sR δR c x t p := by
  dsimp [clampedModulatedField]
  rw [boxClamp_eq_self hpK, boxClamp_eq_self hpE]
  ext <;> simp [max_eq_right ht]

private theorem continuous_uncurry_clampedModulatedField
    {α β sK δK sR δR c aK bK aE bE : ℝ} {x : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hx : Continuous x) :
    Continuous (Function.uncurry
      (clampedModulatedField α β sK δK sR δR c x aK bK aE bE)) := by
  have hcK : Continuous fun q : ℝ × (ℝ × ℝ) ↦ boxClamp aK bK q.2.1 :=
    continuous_const.max (continuous_const.min (continuous_fst.comp continuous_snd))
  have hcE : Continuous fun q : ℝ × (ℝ × ℝ) ↦ boxClamp aE bE q.2.2 :=
    continuous_const.max (continuous_const.min (continuous_snd.comp continuous_snd))
  have hcY : Continuous fun q : ℝ × (ℝ × ℝ) ↦
      cobbDouglasOutput α β (boxClamp aE bE q.2.2) (boxClamp aK bK q.2.1) := by
    rw [show (fun q : ℝ × (ℝ × ℝ) ↦
        cobbDouglasOutput α β (boxClamp aE bE q.2.2) (boxClamp aK bK q.2.1)) =
      fun q ↦ (boxClamp aE bE q.2.2) ^ α * (boxClamp aK bK q.2.1) ^ β from
      funext fun _ ↦ cobbDouglasOutput_def _ _ _ _]
    exact (hcE.rpow_const fun _ ↦ Or.inr hα.le).mul (hcK.rpow_const fun _ ↦ Or.inr hβ.le)
  have hcx : Continuous fun q : ℝ × (ℝ × ℝ) ↦ sK + c * x (max 0 q.1) :=
    continuous_const.add (continuous_const.mul (hx.comp (continuous_const.max continuous_fst)))
  have hfun2 : Function.uncurry (clampedModulatedField α β sK δK sR δR c x aK bK aE bE) =
      fun q : ℝ × (ℝ × ℝ) ↦
        ((sK + c * x (max 0 q.1)) *
            cobbDouglasOutput α β (boxClamp aE bE q.2.2) (boxClamp aK bK q.2.1) -
          δK * boxClamp aK bK q.2.1,
         sR * cobbDouglasOutput α β (boxClamp aE bE q.2.2) (boxClamp aK bK q.2.1) -
          δR * boxClamp aE bE q.2.2) := by
    ext q
    · dsimp [Function.uncurry, clampedModulatedField]; rw [modulatedBasicField_fst]
    · dsimp [Function.uncurry, clampedModulatedField]; rw [modulatedBasicField_snd]
  rw [hfun2]
  exact ((hcx.mul hcY).sub (continuous_const.mul hcK)).prodMk
    ((continuous_const.mul hcY).sub (continuous_const.mul hcE))

private theorem exists_lipschitz_clampedModulatedField
    {α β sK δK sR δR c s_min s_max aK bK aE bE : ℝ} {x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hδK : 0 < δK) (hsR : 0 < sR) (hδR : 0 < δR) (hs_min : 0 < s_min)
    (hs_bound : ∀ t ∈ Set.Ici (0 : ℝ), s_min ≤ sK + c * x t ∧ sK + c * x t ≤ s_max)
    (haK : 0 < aK) (habK : aK ≤ bK) (haE : 0 < aE) (habE : aE ≤ bE) :
    ∃ L : ℝ, ∀ (τ : ℝ) (p₁ p₂ : ℝ × ℝ),
      ‖clampedModulatedField α β sK δK sR δR c x aK bK aE bE τ p₁ -
        clampedModulatedField α β sK δK sR δR c x aK bK aE bE τ p₂‖ ≤ L * ‖p₁ - p₂‖ := by
  let LY : ℝ := bK ^ β * (α * aE ^ (α - 1)) + bE ^ α * (β * aK ^ (β - 1))
  have hs_max_pos : 0 ≤ s_max := (hs_min.le.trans (hs_bound 0 le_rfl).1).trans (hs_bound 0 le_rfl).2
  refine ⟨max (s_max * LY + δK) (sR * LY + δR), fun τ p₁ p₂ ↦ ?_⟩
  have hY_lip :
      |cobbDouglasOutput α β (boxClamp aE bE p₁.2) (boxClamp aK bK p₁.1) -
        cobbDouglasOutput α β (boxClamp aE bE p₂.2) (boxClamp aK bK p₂.1)| ≤
      LY * ‖p₁ - p₂‖ := by
    rw [cobbDouglasOutput_def, cobbDouglasOutput_def]
    set E₁ := boxClamp aE bE p₁.2; set E₂ := boxClamp aE bE p₂.2
    set K₁ := boxClamp aK bK p₁.1; set K₂ := boxClamp aK bK p₂.1
    have hK₁_le : |K₁ ^ β| ≤ bK ^ β := by
      rw [abs_of_nonneg (Real.rpow_nonneg (haK.le.trans (boxClamp_mem_Icc habK p₁.1).1) _)]
      exact Real.rpow_le_rpow (haK.le.trans (boxClamp_mem_Icc habK p₁.1).1)
        (boxClamp_mem_Icc habK p₁.1).2 hβ0.le
    have hE₂_le : |E₂ ^ α| ≤ bE ^ α := by
      rw [abs_of_nonneg (Real.rpow_nonneg (haE.le.trans (boxClamp_mem_Icc habE p₂.2).1) _)]
      exact Real.rpow_le_rpow (haE.le.trans (boxClamp_mem_Icc habE p₂.2).1)
        (boxClamp_mem_Icc habE p₂.2).2 hα0.le
    have hterm1 : |K₁ ^ β * (E₁ ^ α - E₂ ^ α)| ≤ bK ^ β * (α * aE ^ (α - 1)) * ‖p₁ - p₂‖ := by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul hK₁_le ((abs_rpow_boxClamp_sub_le hα0 hα1 haE habE p₁.2 p₂.2).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _)
          (mul_nonneg hα0.le (Real.rpow_nonneg haE.le _))))
        (abs_nonneg _) (Real.rpow_nonneg (haK.trans_le habK).le _)
    have hterm2 : |E₂ ^ α * (K₁ ^ β - K₂ ^ β)| ≤ bE ^ α * (β * aK ^ (β - 1)) * ‖p₁ - p₂‖ := by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul hE₂_le ((abs_rpow_boxClamp_sub_le hβ0 hβ1 haK habK p₁.1 p₂.1).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _)
          (mul_nonneg hβ0.le (Real.rpow_nonneg haK.le _))))
        (abs_nonneg _) (Real.rpow_nonneg (haE.trans_le habE).le _)
    rw [show E₁ ^ α * K₁ ^ β - E₂ ^ α * K₂ ^ β =
        K₁ ^ β * (E₁ ^ α - E₂ ^ α) + E₂ ^ α * (K₁ ^ β - K₂ ^ β) by ring]
    exact (abs_add_le _ _).trans (by dsimp [LY]; linarith)
  have hlin : ∀ {s sB δ z₁ z₂ : ℝ}, 0 ≤ sB → 0 < δ → |s| ≤ sB → |z₁ - z₂| ≤ ‖p₁ - p₂‖ →
      |s * (cobbDouglasOutput α β (boxClamp aE bE p₁.2) (boxClamp aK bK p₁.1) -
        cobbDouglasOutput α β (boxClamp aE bE p₂.2) (boxClamp aK bK p₂.1)) -
        δ * (z₁ - z₂)| ≤ (sB * LY + δ) * ‖p₁ - p₂‖ := by
    intro s sB δ z₁ z₂ hsB hδ hs hz
    have h1 : |s * (cobbDouglasOutput α β (boxClamp aE bE p₁.2) (boxClamp aK bK p₁.1) -
        cobbDouglasOutput α β (boxClamp aE bE p₂.2) (boxClamp aK bK p₂.1))| ≤
        sB * (LY * ‖p₁ - p₂‖) := by
      rw [abs_mul]; exact mul_le_mul hs hY_lip (abs_nonneg _) hsB
    have h2 : |δ * (z₁ - z₂)| ≤ δ * ‖p₁ - p₂‖ := by
      rw [abs_mul, abs_of_pos hδ]; exact mul_le_mul_of_nonneg_left hz hδ.le
    exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hsτ := hs_bound (max 0 τ) (le_max_left 0 τ)
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · rw [show (clampedModulatedField α β sK δK sR δR c x aK bK aE bE τ p₁ -
        clampedModulatedField α β sK δK sR δR c x aK bK aE bE τ p₂).1 =
        (sK + c * x (max 0 τ)) *
          (cobbDouglasOutput α β (boxClamp aE bE p₁.2) (boxClamp aK bK p₁.1) -
            cobbDouglasOutput α β (boxClamp aE bE p₂.2) (boxClamp aK bK p₂.1)) -
        δK * (boxClamp aK bK p₁.1 - boxClamp aK bK p₂.1) by
      simp only [Prod.fst_sub, clampedModulatedField, modulatedBasicField_fst]; ring,
      Real.norm_eq_abs]
    exact (hlin hs_max_pos hδK (abs_le.mpr ⟨by linarith [hs_min, hsτ.1], hsτ.2⟩)
      ((abs_boxClamp_sub_le aK bK p₁.1 p₂.1).trans (le_max_left _ _))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · rw [show (clampedModulatedField α β sK δK sR δR c x aK bK aE bE τ p₁ -
        clampedModulatedField α β sK δK sR δR c x aK bK aE bE τ p₂).2 =
        sR * (cobbDouglasOutput α β (boxClamp aE bE p₁.2) (boxClamp aK bK p₁.1) -
          cobbDouglasOutput α β (boxClamp aE bE p₂.2) (boxClamp aK bK p₂.1)) -
        δR * (boxClamp aE bE p₁.2 - boxClamp aE bE p₂.2) by
      simp only [Prod.snd_sub, clampedModulatedField, modulatedBasicField_snd]; ring,
      Real.norm_eq_abs]
    exact (hlin hsR.le hδR (le_of_eq (abs_of_pos hsR))
      ((abs_boxClamp_sub_le aE bE p₁.2 p₂.2).trans (le_max_right _ _))).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

private theorem cobbDouglasOutput_mono {α β E₁ E₂ K₁ K₂ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hE₁ : 0 ≤ E₁) (hE : E₁ ≤ E₂) (hK₁ : 0 ≤ K₁) (hK : K₁ ≤ K₂) :
    cobbDouglasOutput α β E₁ K₁ ≤ cobbDouglasOutput α β E₂ K₂ := by
  rw [cobbDouglasOutput_def, cobbDouglasOutput_def]
  exact mul_le_mul (Real.rpow_le_rpow hE₁ hE hα) (Real.rpow_le_rpow hK₁ hK hβ)
    (Real.rpow_nonneg hK₁ _) (Real.rpow_nonneg (hE₁.trans hE) _)

/-- **Global forward existence, uniqueness, and positive-quadrant compact trapping** for the
modulated Capital–Education ODE `modulatedBasicField`: whenever `0 < α, 0 < β, α + β < 1`,
`0 < δ_k, 0 < s_r, 0 < δ_r`, `x` is continuous, the effective capital investment fraction
`s_k + c * x t` stays within `[s_min, s_max]` with `s_min > 0` for all `t ≥ 0`, and `p₀` lies in
`posQuadrant`, there exists a unique forward trajectory `γ` on `[0, ∞)` staying inside a compact
positive rectangle `[K_lo, K_hi] × [E_lo, E_hi] ⊆ posQuadrant`. -/
theorem existsUnique_globalForward_modulatedBasicField
    {α β sK δK sR δR c s_min s_max : ℝ} {x : ℝ → ℝ} {p₀ : ℝ × ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1)
    (hδK : 0 < δK) (hsR : 0 < sR) (hδR : 0 < δR)
    (hx : Continuous x) (hs_min : 0 < s_min)
    (hs_bound : ∀ t ∈ Set.Ici (0 : ℝ), s_min ≤ sK + c * x t ∧ sK + c * x t ≤ s_max)
    (hp₀ : p₀ ∈ posQuadrant) :
    ∃ γ : ℝ → ℝ × ℝ,
      γ 0 = p₀ ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        γ t ∈ posQuadrant ∧
        HasDerivWithinAt γ (modulatedBasicField α β sK δK sR δR c x t (γ t)) (Set.Ici 0) t) ∧
      (∃ K_lo K_hi E_lo E_hi : ℝ,
        0 < K_lo ∧ K_lo ≤ K_hi ∧ 0 < E_lo ∧ E_lo ≤ E_hi ∧
        ∀ t ∈ Set.Ici (0 : ℝ),
          K_lo ≤ (γ t).1 ∧ (γ t).1 ≤ K_hi ∧ E_lo ≤ (γ t).2 ∧ (γ t).2 ≤ E_hi) ∧
      (∀ δ : ℝ → ℝ × ℝ, δ 0 = p₀ →
        (∀ t ∈ Set.Ici (0 : ℝ),
          δ t ∈ posQuadrant ∧
          HasDerivWithinAt δ (modulatedBasicField α β sK δK sR δR c x t (δ t)) (Set.Ici 0) t) →
        Set.EqOn δ γ (Set.Ici 0)) := by
  have hs_max : 0 < s_max := hs_min.trans_le ((hs_bound 0 le_rfl).1.trans (hs_bound 0 le_rfl).2)
  rw [mem_posQuadrant_iff] at hp₀
  set K_min := equilCapital α β s_min δK sR δR; set E_min := equilEducation α β s_min δK sR δR
  set K_max := equilCapital α β s_max δK sR δR; set E_max := equilEducation α β s_max δK sR δR
  have hK_min_pos : 0 < K_min := equilCapital_pos hs_min hδK hsR hδR
  have hE_min_pos : 0 < E_min := equilEducation_pos hs_min hδK hsR hδR
  have hK_max_pos : 0 < K_max := equilCapital_pos hs_max hδK hsR hδR
  have hE_max_pos : 0 < E_max := equilEducation_pos hs_max hδK hsR hδR
  let c_lo : ℝ := (1 / 2) * min 1 (min (p₀.1 / K_min) (p₀.2 / E_min))
  let c_hi : ℝ := 2 * max 1 (max (p₀.1 / K_max) (p₀.2 / E_max))
  have hc_lo_pos : 0 < c_lo := mul_pos (by norm_num)
    (lt_min one_pos (lt_min (div_pos hp₀.1 hK_min_pos) (div_pos hp₀.2 hE_min_pos)))
  have hc_lo_lt : c_lo < 1 := by
    dsimp [c_lo]; linarith [min_le_left 1 (min (p₀.1 / K_min) (p₀.2 / E_min))]
  have hc_hi_gt : 1 < c_hi := by
    dsimp [c_hi]; linarith [le_max_left 1 (max (p₀.1 / K_max) (p₀.2 / E_max))]
  let K_lo : ℝ := c_lo * K_min; let E_lo : ℝ := c_lo * E_min
  let K_hi : ℝ := c_hi * K_max; let E_hi : ℝ := c_hi * E_max
  have hK_lo_pos : 0 < K_lo := mul_pos hc_lo_pos hK_min_pos
  have hE_lo_pos : 0 < E_lo := mul_pos hc_lo_pos hE_min_pos
  have hp₀_K_lo : K_lo < p₀.1 := (lt_div_iff₀ hK_min_pos).mp (by
    dsimp [c_lo]; linarith [(min_le_right 1 (min (p₀.1 / K_min) (p₀.2 / E_min))).trans
      (min_le_left _ _), div_pos hp₀.1 hK_min_pos])
  have hp₀_E_lo : E_lo < p₀.2 := (lt_div_iff₀ hE_min_pos).mp (by
    dsimp [c_lo]; linarith [(min_le_right 1 (min (p₀.1 / K_min) (p₀.2 / E_min))).trans
      (min_le_right _ _), div_pos hp₀.2 hE_min_pos])
  have hp₀_K_hi : p₀.1 < K_hi := (div_lt_iff₀ hK_max_pos).mp (by
    dsimp [c_hi]; linarith [(le_max_left (p₀.1 / K_max) (p₀.2 / E_max)).trans
      (le_max_right 1 _), le_max_left 1 (max (p₀.1 / K_max) (p₀.2 / E_max))])
  have hp₀_E_hi : p₀.2 < E_hi := (div_lt_iff₀ hE_max_pos).mp (by
    dsimp [c_hi]; linarith [(le_max_right (p₀.1 / K_max) (p₀.2 / E_max)).trans
      (le_max_right 1 _), le_max_left 1 (max (p₀.1 / K_max) (p₀.2 / E_max))])
  have hK_le : K_lo ≤ K_hi := (hp₀_K_lo.trans hp₀_K_hi).le
  have hE_le : E_lo ≤ E_hi := (hp₀_E_lo.trans hp₀_E_hi).le
  set F := clampedModulatedField α β sK δK sR δR c x K_lo K_hi E_lo E_hi
  have hF_cont : Continuous (Function.uncurry F) :=
    continuous_uncurry_clampedModulatedField hα hβ hx
  obtain ⟨L, hF_lip⟩ := exists_lipschitz_clampedModulatedField hα (by linarith) hβ (by linarith)
    hδK hsR hδR hs_min hs_bound hK_lo_pos hK_le hE_lo_pos hE_le
  set γ : ℝ → ℝ × ℝ := ODE.nonautFlowGlobal F 0 p₀
  have hγ0 : γ 0 = p₀ := ODE.nonautFlowGlobal_init F 0 p₀
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (F t (γ t)) t :=
    ODE.hasDerivAt_nonautFlowGlobal hF_cont hF_lip 0 p₀
  have hγ_fst : ∀ s : ℝ, HasDerivAt (fun τ ↦ (γ τ).1) (F s (γ s)).1 s := fun s ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)
  have hγ_snd : ∀ s : ℝ, HasDerivAt (fun τ ↦ (γ τ).2) (F s (γ s)).2 s := fun s ↦
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)
  have heq_min := basicEquil_identities hαβ hs_min hδK hsR hδR
  have heq_max := basicEquil_identities hαβ hs_max hδK hsR hδR
  have hc_lo_rpow : c_lo < c_lo ^ (α + β) := by
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt hc_lo_pos hc_lo_lt hαβ
  have hc_hi_rpow : c_hi ^ (α + β) < c_hi := by
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hc_hi_gt hαβ
  have hY_lo : cobbDouglasOutput α β E_lo K_lo =
      c_lo ^ (α + β) * cobbDouglasOutput α β E_min K_min :=
    cobbDouglasOutput_smul_of_pos hc_lo_pos hE_min_pos.le hK_min_pos.le
  have hY_hi : cobbDouglasOutput α β E_hi K_hi =
      c_hi ^ (α + β) * cobbDouglasOutput α β E_max K_max :=
    cobbDouglasOutput_smul_of_pos (one_pos.trans hc_hi_gt) hE_max_pos.le hK_max_pos.le
  have hK_lt_hi : ∀ t ∈ Set.Ici (0 : ℝ), (γ t).1 < K_hi := by
    refine ODE.lt_of_hasDerivWithinAt_neg_of_ge_Ici
      (fun s _ ↦ (hγ_fst s).hasDerivWithinAt) (by rw [hγ0]; exact hp₀_K_hi) fun s hs hge ↦ ?_
    have hcE := boxClamp_mem_Icc hE_le (γ s).2
    have hY_le := cobbDouglasOutput_mono hα.le hβ.le (hE_lo_pos.le.trans hcE.1) hcE.2
      (hK_lo_pos.le.trans hK_le) le_rfl
    have hle1 := mul_le_mul (hs_bound s hs).2 hY_le
      (cobbDouglasOutput_nonneg (hE_lo_pos.le.trans hcE.1) (hK_lo_pos.le.trans hK_le)) hs_max.le
    have hval : (F s (γ s)).1 =
        (sK + c * x s) * cobbDouglasOutput α β (boxClamp E_lo E_hi (γ s).2) K_hi - δK * K_hi := by
      simp [F, clampedModulatedField, boxClamp_eq_right hK_le hge, max_eq_right hs]
    have htop : s_max * cobbDouglasOutput α β E_hi K_hi - δK * K_hi < 0 := by
      rw [hY_hi, show s_max * (c_hi ^ (α + β) * cobbDouglasOutput α β E_max K_max) - δK * K_hi =
        (c_hi ^ (α + β) - c_hi) * (δK * K_max) by
          dsimp [K_hi]; linear_combination c_hi ^ (α + β) * heq_max.1]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hc_hi_rpow) (mul_pos hδK hK_max_pos)
    linarith
  have hK_gt_lo : ∀ t ∈ Set.Ici (0 : ℝ), K_lo < (γ t).1 := fun t ht ↦ by
    have hneg := ODE.lt_of_hasDerivWithinAt_neg_of_ge_Ici
      (y := fun s ↦ -(γ s).1) (y' := fun s ↦ -(F s (γ s)).1) (B := -K_lo)
      (fun s _ ↦ (hγ_fst s).fun_neg.hasDerivWithinAt) (by rw [hγ0]; linarith) ?_ t ht
    · linarith
    · intro s hs hge
      have hcK0 : boxClamp K_lo K_hi (γ s).1 = K_lo := boxClamp_eq_left hK_le (by linarith)
      have hcE := boxClamp_mem_Icc hE_le (γ s).2
      have hY_ge := cobbDouglasOutput_mono hα.le hβ.le hE_lo_pos.le hcE.1 hK_lo_pos.le le_rfl
      have hge1 := mul_le_mul (hs_bound s hs).1 hY_ge
        (cobbDouglasOutput_nonneg hE_lo_pos.le hK_lo_pos.le) (hs_min.le.trans (hs_bound s hs).1)
      have hval : (F s (γ s)).1 =
          (sK + c * x s) * cobbDouglasOutput α β (boxClamp E_lo E_hi (γ s).2) K_lo -
            δK * K_lo := by
        simp [F, clampedModulatedField, hcK0, max_eq_right hs]
      have hbot : 0 < s_min * cobbDouglasOutput α β E_lo K_lo - δK * K_lo := by
        rw [hY_lo, show s_min * (c_lo ^ (α + β) * cobbDouglasOutput α β E_min K_min) - δK * K_lo =
          (c_lo ^ (α + β) - c_lo) * (δK * K_min) by
            dsimp [K_lo]; linear_combination c_lo ^ (α + β) * heq_min.1]
        exact mul_pos (sub_pos.mpr hc_lo_rpow) (mul_pos hδK hK_min_pos)
      linarith
  have hE_lt_hi : ∀ t ∈ Set.Ici (0 : ℝ), (γ t).2 < E_hi := by
    refine ODE.lt_of_hasDerivWithinAt_neg_of_ge_Ici
      (fun s _ ↦ (hγ_snd s).hasDerivWithinAt) (by rw [hγ0]; exact hp₀_E_hi) fun s _ hge ↦ ?_
    have hcK := boxClamp_mem_Icc hK_le (γ s).1
    have hY_le := cobbDouglasOutput_mono hα.le hβ.le (hE_lo_pos.le.trans hE_le) le_rfl
      (hK_lo_pos.le.trans hcK.1) hcK.2
    have hle1 := mul_le_mul_of_nonneg_left hY_le hsR.le
    have hval : (F s (γ s)).2 =
        sR * cobbDouglasOutput α β E_hi (boxClamp K_lo K_hi (γ s).1) - δR * E_hi := by
      simp [F, clampedModulatedField, boxClamp_eq_right hE_le hge]
    have htop : sR * cobbDouglasOutput α β E_hi K_hi - δR * E_hi < 0 := by
      rw [hY_hi, show sR * (c_hi ^ (α + β) * cobbDouglasOutput α β E_max K_max) - δR * E_hi =
        (c_hi ^ (α + β) - c_hi) * (δR * E_max) by
          dsimp [E_hi]; linear_combination c_hi ^ (α + β) * heq_max.2]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hc_hi_rpow) (mul_pos hδR hE_max_pos)
    linarith
  have hE_gt_lo : ∀ t ∈ Set.Ici (0 : ℝ), E_lo < (γ t).2 := fun t ht ↦ by
    have hneg := ODE.lt_of_hasDerivWithinAt_neg_of_ge_Ici
      (y := fun s ↦ -(γ s).2) (y' := fun s ↦ -(F s (γ s)).2) (B := -E_lo)
      (fun s _ ↦ (hγ_snd s).fun_neg.hasDerivWithinAt) (by rw [hγ0]; linarith) ?_ t ht
    · linarith
    · intro s _ hge
      have hcE0 : boxClamp E_lo E_hi (γ s).2 = E_lo := boxClamp_eq_left hE_le (by linarith)
      have hcK := boxClamp_mem_Icc hK_le (γ s).1
      have hY_ge := cobbDouglasOutput_mono hα.le hβ.le hE_lo_pos.le le_rfl hK_lo_pos.le hcK.1
      have hge1 := mul_le_mul_of_nonneg_left hY_ge hsR.le
      have hval : (F s (γ s)).2 =
          sR * cobbDouglasOutput α β E_lo (boxClamp K_lo K_hi (γ s).1) - δR * E_lo := by
        simp [F, clampedModulatedField, hcE0]
      have hbot : 0 < sR * cobbDouglasOutput α β E_lo K_lo - δR * E_lo := by
        rw [hY_lo, show sR * (c_lo ^ (α + β) * cobbDouglasOutput α β E_min K_min) - δR * E_lo =
          (c_lo ^ (α + β) - c_lo) * (δR * E_min) by
            dsimp [E_lo]; linear_combination c_lo ^ (α + β) * heq_min.2]
        exact mul_pos (sub_pos.mpr hc_lo_rpow) (mul_pos hδR hE_min_pos)
      linarith
  have hγ_box : ∀ t ∈ Set.Ici (0 : ℝ),
      K_lo ≤ (γ t).1 ∧ (γ t).1 ≤ K_hi ∧ E_lo ≤ (γ t).2 ∧ (γ t).2 ≤ E_hi := fun t ht ↦
    ⟨(hK_gt_lo t ht).le, (hK_lt_hi t ht).le, (hE_gt_lo t ht).le, (hE_lt_hi t ht).le⟩
  have hγ_sol : ∀ t ∈ Set.Ici (0 : ℝ),
      γ t ∈ posQuadrant ∧
      HasDerivWithinAt γ (modulatedBasicField α β sK δK sR δR c x t (γ t)) (Set.Ici 0) t := by
    intro t ht
    obtain ⟨h1, h2, h3, h4⟩ := hγ_box t ht
    refine ⟨mem_posQuadrant_iff.mpr ⟨hK_lo_pos.trans_le h1, hE_lo_pos.trans_le h3⟩, ?_⟩
    have hd := (hγ_deriv t).hasDerivWithinAt (s := Set.Ici 0)
    dsimp only [F] at hd
    rwa [clampedModulatedField_eq_of_mem ht ⟨h1, h2⟩ ⟨h3, h4⟩] at hd
  refine ⟨γ, hγ0, hγ_sol, ⟨K_lo, K_hi, E_lo, E_hi, hK_lo_pos, hK_le, hE_lo_pos, hE_le, hγ_box⟩,
    ?_⟩
  intro δ hδ0 hδ T hT
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hT) with rfl | hT_pos
  · exact hδ0.trans hγ0.symm
  · have hδ_cont : ContinuousOn δ (Set.Icc 0 T) := fun s hs ↦
      ((hδ s hs.1).2.mono Set.Icc_subset_Ici_self).continuousWithinAt
    have hγ_cont : ContinuousOn γ (Set.Icc 0 T) := fun s hs ↦
      ((hγ_sol s hs.1).2.mono Set.Icc_subset_Ici_self).continuousWithinAt
    have hIcc_ne : (Set.Icc (0 : ℝ) T).Nonempty := ⟨0, le_rfl, hT_pos.le⟩
    obtain ⟨t_kmin, ht_kmin, hkmin⟩ := isCompact_Icc.exists_isMinOn hIcc_ne
      (continuous_fst.comp_continuousOn hδ_cont)
    obtain ⟨t_kmax, _, hkmax⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne
      (continuous_fst.comp_continuousOn hδ_cont)
    obtain ⟨t_emin, ht_emin, hemin⟩ := isCompact_Icc.exists_isMinOn hIcc_ne
      (continuous_snd.comp_continuousOn hδ_cont)
    obtain ⟨t_emax, _, hemax⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne
      (continuous_snd.comp_continuousOn hδ_cont)
    let mK := min K_lo (δ t_kmin).1; let MK := max K_hi (δ t_kmax).1
    let mE := min E_lo (δ t_emin).2; let ME := max E_hi (δ t_emax).2
    have hmK_pos : 0 < mK := lt_min hK_lo_pos (mem_posQuadrant_iff.mp (hδ t_kmin ht_kmin.1).1).1
    have hmE_pos : 0 < mE := lt_min hE_lo_pos (mem_posQuadrant_iff.mp (hδ t_emin ht_emin.1).1).2
    have hmMK : mK ≤ MK := (min_le_left _ _).trans (hK_le.trans (le_max_left _ _))
    have hmME : mE ≤ ME := (min_le_left _ _).trans (hE_le.trans (le_max_left _ _))
    set G := clampedModulatedField α β sK δK sR δR c x mK MK mE ME
    have hG_cont : Continuous (Function.uncurry G) :=
      continuous_uncurry_clampedModulatedField hα hβ hx
    obtain ⟨LG, hG_lip⟩ := exists_lipschitz_clampedModulatedField hα (by linarith) hβ (by linarith)
      hδK hsR hδR hs_min hs_bound hmK_pos hmMK hmE_pos hmME
    have ht0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT_pos.le⟩
    have htT : T ∈ Set.Icc 0 T := ⟨hT_pos.le, le_rfl⟩
    have hδ_eq := ODE.eq_nonautFlow_of_hasDerivWithinAt ht0 hG_cont.continuousOn
      (fun τ _ ↦ hG_lip τ) hδ_cont hδ0
      (fun s hs ↦ by
        have hsK_mem : (δ s).1 ∈ Set.Icc mK MK :=
          ⟨(min_le_right _ _).trans (hkmin hs), (hkmax hs).trans (le_max_right _ _)⟩
        have hsE_mem : (δ s).2 ∈ Set.Icc mE ME :=
          ⟨(min_le_right _ _).trans (hemin hs), (hemax hs).trans (le_max_right _ _)⟩
        dsimp only [G]
        rw [clampedModulatedField_eq_of_mem hs.1 hsK_mem hsE_mem]
        exact (hδ s hs.1).2.mono Set.Icc_subset_Ici_self) htT
    have hγ_eq := ODE.eq_nonautFlow_of_hasDerivWithinAt ht0 hG_cont.continuousOn
      (fun τ _ ↦ hG_lip τ) hγ_cont hγ0
      (fun s hs ↦ by
        obtain ⟨b1, b2, b3, b4⟩ := hγ_box s hs.1
        have hsK_mem : (γ s).1 ∈ Set.Icc mK MK :=
          ⟨(min_le_left _ _).trans b1, b2.trans (le_max_left _ _)⟩
        have hsE_mem : (γ s).2 ∈ Set.Icc mE ME :=
          ⟨(min_le_left _ _).trans b3, b4.trans (le_max_left _ _)⟩
        dsimp only [G]
        rw [clampedModulatedField_eq_of_mem hs.1 hsK_mem hsE_mem]
        exact (hγ_sol s hs.1).2.mono Set.Icc_subset_Ici_self) htT
    exact hδ_eq.trans hγ_eq.symm

/-! ### 4. Hype-cycle (`c = 1 / 2`) and erratic-policy (`c = -(1 / 2)`) specializations -/

/-- Global forward existence, uniqueness, and compact positive trapping for the benchmark
**hype-cycle** scenario (`s_k = 2 / 5`, `c = 1 / 2`, `δ_r = 15 / 100`) for every continuous
signal `x` satisfying `|x t| ≤ 3 / 5` on `[0, ∞)` (`1 / 10 ≤ 2 / 5 + (1 / 2) * x t ≤ 7 / 10`). -/
theorem existsUnique_globalForward_hypeCycle {x : ℝ → ℝ} {p₀ : ℝ × ℝ}
    (hx : Continuous x) (hxb : ∀ t ∈ Set.Ici (0 : ℝ), |x t| ≤ 3 / 5) (hp₀ : p₀ ∈ posQuadrant) :
    ∃ γ : ℝ → ℝ × ℝ, γ 0 = p₀ ∧
      (∀ t ∈ Set.Ici (0 : ℝ), γ t ∈ posQuadrant ∧
        HasDerivWithinAt γ (modulatedBasicField benchmarkAlpha benchmarkBeta benchmarkSK
          benchmarkDeltaK benchmarkSR (15 / 100) (1 / 2) x t (γ t)) (Set.Ici 0) t) ∧
      (∃ K_lo K_hi E_lo E_hi : ℝ, 0 < K_lo ∧ K_lo ≤ K_hi ∧ 0 < E_lo ∧ E_lo ≤ E_hi ∧
        ∀ t ∈ Set.Ici (0 : ℝ),
          K_lo ≤ (γ t).1 ∧ (γ t).1 ≤ K_hi ∧ E_lo ≤ (γ t).2 ∧ (γ t).2 ≤ E_hi) ∧
      (∀ δ : ℝ → ℝ × ℝ, δ 0 = p₀ →
        (∀ t ∈ Set.Ici (0 : ℝ), δ t ∈ posQuadrant ∧
          HasDerivWithinAt δ (modulatedBasicField benchmarkAlpha benchmarkBeta benchmarkSK
            benchmarkDeltaK benchmarkSR (15 / 100) (1 / 2) x t (δ t)) (Set.Ici 0) t) →
        Set.EqOn δ γ (Set.Ici 0)) := by
  refine existsUnique_globalForward_modulatedBasicField (s_min := 1 / 10) (s_max := 7 / 10)
    (by rw [benchmarkAlpha_def]; norm_num) (by rw [benchmarkBeta_def]; norm_num)
    (by rw [benchmarkAlpha_def, benchmarkBeta_def]; norm_num)
    (by rw [benchmarkDeltaK_def]; norm_num) (by rw [benchmarkSR_def]; norm_num)
    (by norm_num) hx (by norm_num) ?_ hp₀
  intro t ht; obtain ⟨hlo, hhi⟩ := abs_le.mp (hxb t ht); rw [benchmarkSK_def]
  exact ⟨by linarith, by linarith⟩

/-- Global forward existence, uniqueness, and compact positive trapping for the benchmark
**erratic-policy** scenario (`s_k = 2 / 5`, `c = -(1 / 2)`, `δ_r = 15 / 100`) for every continuous
signal `x` satisfying `|x t| ≤ 3 / 5` on `[0, ∞)` (`1 / 10 ≤ 2 / 5 - (1 / 2) * x t ≤ 7 / 10`). -/
theorem existsUnique_globalForward_erraticPolicy {x : ℝ → ℝ} {p₀ : ℝ × ℝ}
    (hx : Continuous x) (hxb : ∀ t ∈ Set.Ici (0 : ℝ), |x t| ≤ 3 / 5) (hp₀ : p₀ ∈ posQuadrant) :
    ∃ γ : ℝ → ℝ × ℝ, γ 0 = p₀ ∧
      (∀ t ∈ Set.Ici (0 : ℝ), γ t ∈ posQuadrant ∧
        HasDerivWithinAt γ (modulatedBasicField benchmarkAlpha benchmarkBeta benchmarkSK
          benchmarkDeltaK benchmarkSR (15 / 100) (-(1 / 2)) x t (γ t)) (Set.Ici 0) t) ∧
      (∃ K_lo K_hi E_lo E_hi : ℝ, 0 < K_lo ∧ K_lo ≤ K_hi ∧ 0 < E_lo ∧ E_lo ≤ E_hi ∧
        ∀ t ∈ Set.Ici (0 : ℝ),
          K_lo ≤ (γ t).1 ∧ (γ t).1 ≤ K_hi ∧ E_lo ≤ (γ t).2 ∧ (γ t).2 ≤ E_hi) ∧
      (∀ δ : ℝ → ℝ × ℝ, δ 0 = p₀ →
        (∀ t ∈ Set.Ici (0 : ℝ), δ t ∈ posQuadrant ∧
          HasDerivWithinAt δ (modulatedBasicField benchmarkAlpha benchmarkBeta benchmarkSK
            benchmarkDeltaK benchmarkSR (15 / 100) (-(1 / 2)) x t (δ t)) (Set.Ici 0) t) →
        Set.EqOn δ γ (Set.Ici 0)) := by
  refine existsUnique_globalForward_modulatedBasicField (s_min := 1 / 10) (s_max := 7 / 10)
    (by rw [benchmarkAlpha_def]; norm_num) (by rw [benchmarkBeta_def]; norm_num)
    (by rw [benchmarkAlpha_def, benchmarkBeta_def]; norm_num)
    (by rw [benchmarkDeltaK_def]; norm_num) (by rw [benchmarkSR_def]; norm_num)
    (by norm_num) hx (by norm_num) ?_ hp₀
  intro t ht; obtain ⟨hlo, hhi⟩ := abs_le.mp (hxb t ht); rw [benchmarkSK_def]
  exact ⟨by linarith, by linarith⟩

/-- Hypothesis-free joint satisfiability witness instantiating
`existsUnique_globalForward_hypeCycle` on the oscillatory driver `x t = (3 / 5) * Real.sin t`
from `benchmarkInitPoint = (4, 1)`. -/
theorem benchmark_hypeCycle_sin_witness :
    ∃ γ : ℝ → ℝ × ℝ, γ 0 = benchmarkInitPoint ∧
      ∀ t ∈ Set.Ici (0 : ℝ), γ t ∈ posQuadrant ∧
        HasDerivWithinAt γ (modulatedBasicField benchmarkAlpha benchmarkBeta benchmarkSK
          benchmarkDeltaK benchmarkSR (15 / 100) (1 / 2) (fun s ↦ (3 / 5) * Real.sin s) t (γ t))
          (Set.Ici 0) t := by
  have hx : Continuous fun s : ℝ ↦ (3 / 5) * Real.sin s :=
    continuous_const.mul Real.continuous_sin
  have hxb : ∀ t ∈ Set.Ici (0 : ℝ), |(3 / 5 : ℝ) * Real.sin t| ≤ 3 / 5 := fun t _ ↦ by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 5)]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one t)
  have hp₀ : benchmarkInitPoint ∈ posQuadrant := by
    rw [mem_posQuadrant_iff, benchmarkInitPoint_fst, benchmarkInitPoint_snd]; norm_num
  obtain ⟨γ, h0, hsol, _, _⟩ := existsUnique_globalForward_hypeCycle hx hxb hp₀
  exact ⟨γ, h0, hsol⟩

end Papers.arxiv_2512_08594
