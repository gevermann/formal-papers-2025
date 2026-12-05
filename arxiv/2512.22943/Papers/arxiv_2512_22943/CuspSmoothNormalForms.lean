module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Remizov, "A Note on the Legendre
   Transformation", arXiv:2512.22943 (v3), https://arxiv.org/abs/2512.22943v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.WaveFront.CuspNormalForm
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import Papers.arxiv_2512_22943.Curves

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Smooth ($C^\infty$) Normal Forms for Cusps of Order Two and Three

Formalization of the smooth (`ContDiffAt ℝ ∞`) local diffeomorphism normal forms for cusps of
orders `(2, 3)` and `(3, 4)` from Section 1, Example 1 of Alexey Remizov, *A Note on the
Legendre Transformation* (`arXiv:2512.22943v3`, `Legendre.tex`, lines 90–91 and 112–114, citing
Bruce and Gaffney 1982), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_22943.cuspOrderTwo_isCusp32At`,
  `Papers.arxiv_2512_22943.cuspOrderTwo_smoothNormalForm`: any smooth (`ContDiffAt ℝ ∞`)
  planar curve `planarCurve φ ψ` with a cusp of order `2` at `0` satisfies `WaveFront.IsCusp32At`
  at `0` and admits local `C^∞` diffeomorphisms `Φ` of `EuclideanSpace ℝ (Fin 2)` and `τ` of `ℝ`
  bringing the germ to `(τ t ^ 2, τ t ^ 3)`.
- `Papers.arxiv_2512_22943.cuspOrderThree_isCusp43At`,
  `Papers.arxiv_2512_22943.cuspOrderThree_smoothNormalForm`: any smooth (`ContDiffAt ℝ ∞`)
  planar curve `planarCurve φ ψ` with a cusp of order `3` at `0` satisfies `WaveFront.IsCusp43At`
  at `0` and admits local `C^∞` diffeomorphisms `Φ` of `EuclideanSpace ℝ (Fin 2)` and `τ` of `ℝ`
  bringing the germ to `(τ t ^ 3, τ t ^ 4)`.
- `Papers.arxiv_2512_22943.not_analyticAt_pow_three_add_expNegInvGlue`,
  `Papers.arxiv_2512_22943.not_analyticAt_pow_four_add_expNegInvGlue`,
  `Papers.arxiv_2512_22943.cuspOrderTwo_smoothNormalForm_witness`,
  `Papers.arxiv_2512_22943.cuspOrderThree_smoothNormalForm_witness`: non-analytic `C^∞`
  non-vacuity witnesses perturbed by the flat smooth transition `expNegInvGlue`.

## Source correspondence

- `arXiv:2512.22943v3` (`Legendre.tex`, Section 1, lines 90–91, and Example 1, `\eqref{ide-29}`,
  lines 112–114): local `C^∞` diffeomorphism normal forms `(t^n, t^(n + 1))` for `n = 2, 3`.

## Formalization notes

None in Section 1.
-/

public section

noncomputable section

open Filter Topology
open scoped Asymptotics ContDiff InnerProductSpace Real

namespace Papers.arxiv_2512_22943

/-! ### Taylor-Jet Extraction for Smooth Cusps -/

private lemma eq_zero_of_mul_pow_isLittleO {c : ℝ} {k : ℕ}
    (ho : (fun t : ℝ ↦ c * t ^ k) =o[𝓝 0] (fun t : ℝ ↦ t ^ k)) : c = 0 := by
  by_contra hne
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (ho.bound (half_pos (abs_pos.mpr hne)))
  have hs := hr (y := r / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr_pos)]; exact half_lt_self hr_pos)
  simp only [Real.norm_eq_abs, abs_mul, abs_pow] at hs
  have hpow : 0 < |r / 2| ^ k := pow_pos (abs_pos.mpr (half_pos hr_pos).ne') k
  nlinarith [abs_pos.mpr hne]

private lemma isLittleO_pow_of_iteratedDeriv_eq_zero :
    ∀ (m : ℕ) (g : ℝ → ℝ), ContDiffAt ℝ m g 0 →
      (∀ j ≤ m, iteratedDeriv j g 0 = 0) →
      g =o[𝓝 0] (fun t : ℝ ↦ t ^ m)
  | 0, g, hg, h0 => by
    have hg0 : g 0 = 0 := by simpa [iteratedDeriv_zero] using h0 0 le_rfl
    simpa [pow_zero] using
      (Asymptotics.isLittleO_one_iff ℝ).mpr (by simpa [hg0] using hg.continuousAt.tendsto)
  | m + 1, g, hg, hm1 => by
    have hgm : ContDiffAt ℝ m (deriv g) 0 :=
      hg.derivWithin (m := m) (le_of_eq (Nat.cast_succ m).symm)
    have hder_o : deriv g =o[𝓝 0] (fun t : ℝ ↦ t ^ m) :=
      isLittleO_pow_of_iteratedDeriv_eq_zero m (deriv g) hgm fun j hj ↦ by
        simpa [iteratedDeriv_succ'] using hm1 (j + 1) (Nat.succ_le_succ hj)
    obtain ⟨u, hu, hgu⟩ := hg.contDiffOn le_rfl (by simp)
    obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp hu
    have hgu1 : ContDiffOn ℝ 1 g (Metric.ball 0 r) :=
      (hgu.mono hr).of_le (by rw [Nat.cast_succ]; exact le_add_self)
    have hnhds : 𝓝[Metric.ball (0 : ℝ) r] 0 = 𝓝 0 :=
      nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds 0 hr_pos)
    have hball := (convex_ball (0 : ℝ) r).isLittleO_pow_succ_real (Metric.mem_ball_self hr_pos)
      (fun x hx ↦ ((hgu1.differentiableOn_one x hx).differentiableAt
        (Metric.isOpen_ball.mem_nhds hx)).hasDerivAt.hasDerivWithinAt)
      (by simpa [hnhds] using hder_o)
    rw [hnhds] at hball
    have hg0 : g 0 = 0 := by simpa [iteratedDeriv_zero] using hm1 0 (Nat.zero_le _)
    simpa [hg0] using hball

private lemma iteratedDeriv_eq_of_sub_pow_isLittleO {f : ℝ → ℝ} {m : ℕ} {α : ℝ}
    (hf : ContDiffAt ℝ ∞ f 0)
    (ho : (fun s : ℝ ↦ f s - α * s ^ m) =o[𝓝 0] (fun s : ℝ ↦ s ^ m)) :
    (∀ j < m, iteratedDeriv j f 0 = 0) ∧ iteratedDeriv m f 0 = (m.factorial : ℝ) * α := by
  have hlt : ∀ k : ℕ, k ≤ m → ∀ j < k, iteratedDeriv j f 0 = 0 := by
    intro k hkm
    induction k with
    | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
    | succ k ih =>
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | rfl
      · exact ih (Nat.le_of_succ_le hkm) j hjlt
      · set c : ℝ := (j.factorial : ℝ)⁻¹ * iteratedDeriv j f 0
        let g : ℝ → ℝ := fun s ↦ f s - c * s ^ j
        have hg_cd : ContDiffAt ℝ j g 0 :=
          (hf.of_le (by simp)).sub (contDiffAt_const.mul (contDiffAt_id.pow j))
        have hg_van : ∀ i ≤ j, iteratedDeriv i g 0 = 0 := by
          intro i hij
          have hpow_cd : ContDiffAt ℝ i (fun s : ℝ ↦ c * s ^ j) 0 :=
            contDiffAt_const.mul (contDiffAt_id.pow j)
          rw [iteratedDeriv_fun_sub (hf.of_le (by simp)) hpow_cd,
            iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
          rcases hij.eq_or_lt with rfl | hilt
          · simp only [↓reduceIte]
            have hfac : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
            dsimp [c]
            rw [mul_comm ((i.factorial : ℝ)⁻¹), mul_assoc, inv_mul_cancel₀ hfac, mul_one, sub_self]
          · simp only [hilt.ne, ↓reduceIte, Nat.cast_zero, mul_zero, sub_zero]
            exact ih (Nat.le_of_succ_le hkm) i hilt
        have hg_o : g =o[𝓝 0] (fun s : ℝ ↦ s ^ j) :=
          isLittleO_pow_of_iteratedDeriv_eq_zero j g hg_cd hg_van
        have hf_o : f =o[𝓝 0] (fun s : ℝ ↦ s ^ j) := by
          have hmj : j < m := hkm
          have h1 : (fun s : ℝ ↦ f s - α * s ^ m) =o[𝓝 0] (fun s : ℝ ↦ s ^ j) :=
            ho.trans (Asymptotics.isLittleO_pow_pow hmj)
          have h2 : (fun s : ℝ ↦ α * s ^ m) =o[𝓝 0] (fun s : ℝ ↦ s ^ j) :=
            (Asymptotics.isLittleO_pow_pow hmj).const_mul_left α
          simpa using h1.add h2
        have hc_o : (fun s : ℝ ↦ c * s ^ j) =o[𝓝 0] (fun s : ℝ ↦ s ^ j) := by
          simpa [g] using hf_o.sub hg_o
        have hc0 : c = 0 := eq_zero_of_mul_pow_isLittleO hc_o
        have hfac : (j.factorial : ℝ)⁻¹ ≠ 0 :=
          inv_ne_zero (Nat.cast_ne_zero.mpr j.factorial_ne_zero)
        exact (mul_eq_zero.mp hc0).resolve_left hfac
  have hvan : ∀ j < m, iteratedDeriv j f 0 = 0 := hlt m le_rfl
  refine ⟨hvan, ?_⟩
  set c : ℝ := (m.factorial : ℝ)⁻¹ * iteratedDeriv m f 0
  let g : ℝ → ℝ := fun s ↦ f s - c * s ^ m
  have hg_cd : ContDiffAt ℝ m g 0 :=
    (hf.of_le (by simp)).sub (contDiffAt_const.mul (contDiffAt_id.pow m))
  have hg_van : ∀ i ≤ m, iteratedDeriv i g 0 = 0 := by
    intro i him
    have hpow_cd : ContDiffAt ℝ i (fun s : ℝ ↦ c * s ^ m) 0 :=
      contDiffAt_const.mul (contDiffAt_id.pow m)
    rw [iteratedDeriv_fun_sub (hf.of_le (by simp)) hpow_cd,
      iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
    rcases him.eq_or_lt with rfl | hilt
    · simp only [↓reduceIte]
      have hfac : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
      dsimp [c]
      rw [mul_comm ((i.factorial : ℝ)⁻¹), mul_assoc, inv_mul_cancel₀ hfac, mul_one, sub_self]
    · simp only [hilt.ne, ↓reduceIte, Nat.cast_zero, mul_zero, sub_zero]
      exact hvan i hilt
  have hg_o : g =o[𝓝 0] (fun s : ℝ ↦ s ^ m) :=
    isLittleO_pow_of_iteratedDeriv_eq_zero m g hg_cd hg_van
  have hc_o : (fun s : ℝ ↦ (c - α) * s ^ m) =o[𝓝 0] (fun s : ℝ ↦ s ^ m) :=
    (ho.sub hg_o).congr' (Filter.Eventually.of_forall fun s ↦ by dsimp only [g]; ring)
      (EventuallyEq.refl _ _)
  have hc_eq : c = α := sub_eq_zero.mp (eq_zero_of_mul_pow_isLittleO hc_o)
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  calc iteratedDeriv m f 0 = (m.factorial : ℝ) * c := by
        dsimp [c]; rw [← mul_assoc, mul_inv_cancel₀ hfac, one_mul]
    _ = (m.factorial : ℝ) * α := by rw [hc_eq]

private lemma iteratedDeriv_planarCurve_apply {φ ψ : ℝ → ℝ} (hφ : ContDiffAt ℝ ∞ φ 0)
    (hψ : ContDiffAt ℝ ∞ ψ 0) (k : ℕ) :
    iteratedDeriv k (planarCurve φ ψ) 0 0 = iteratedDeriv k φ 0 ∧
      iteratedDeriv k (planarCurve φ ψ) 0 1 = iteratedDeriv k ψ 0 := by
  have hγ : ContDiffAt ℝ ∞ (planarCurve φ ψ) 0 := contDiffAt_planarCurve_iff.mpr ⟨hφ, hψ⟩
  have h0 := ((EuclideanSpace.proj (0 : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).iteratedDeriv_comp_left hγ
    (by simp : ((k : ℕ) : WithTop ℕ∞) ≤ ∞)).symm
  have h1 := ((EuclideanSpace.proj (1 : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).iteratedDeriv_comp_left hγ
    (by simp : ((k : ℕ) : WithTop ℕ∞) ≤ ∞)).symm
  change iteratedDeriv k (planarCurve φ ψ) 0 0 =
    iteratedDeriv k (fun t ↦ planarCurve φ ψ t 0) 0 at h0
  change iteratedDeriv k (planarCurve φ ψ) 0 1 =
    iteratedDeriv k (fun t ↦ planarCurve φ ψ t 1) 0 at h1
  simp only [planarCurve_apply_zero] at h0
  simp only [planarCurve_apply_one] at h1
  exact ⟨h0, h1⟩

private lemma planarCurve_zero_of_hasCuspOrderAt {φ ψ : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hφ : ContDiffAt ℝ ∞ φ 0) (hψ : ContDiffAt ℝ ∞ ψ 0)
    (hcusp : HasCuspOrderAt (planarCurve φ ψ) n 0) :
    planarCurve φ ψ 0 = 0 := by
  obtain ⟨α, β, -, h0, h1⟩ := (hasCuspOrderAt_planarCurve_iff φ ψ n 0).mp hcusp
  simp only [zero_add] at h0 h1
  have hφ0 : φ 0 = 0 := by
    simpa [iteratedDeriv_zero] using (iteratedDeriv_eq_of_sub_pow_isLittleO hφ h0).1 0 (by omega)
  have hψ0 : ψ 0 = 0 := by
    simpa [iteratedDeriv_zero] using (iteratedDeriv_eq_of_sub_pow_isLittleO hψ h1).1 0 (by omega)
  ext i; fin_cases i
  · simp [hφ0]
  · simp [hψ0]

/-! ### Smooth Normal Forms for Cusps of Order Two and Three -/

/-- Any smooth (`ContDiffAt ℝ ∞`) planar curve `planarCurve φ ψ` with a cusp of order `2` at `0`
is an ordinary `(2, 3)`-cusp in the sense of `WaveFront.IsCusp32At`. -/
theorem cuspOrderTwo_isCusp32At {φ ψ : ℝ → ℝ}
    (hφ : ContDiffAt ℝ ∞ φ 0) (hψ : ContDiffAt ℝ ∞ ψ 0)
    (hcusp : HasCuspOrderAt (planarCurve φ ψ) 2 0) :
    WaveFront.IsCusp32At (planarCurve φ ψ) 0 := by
  obtain ⟨α, β, hαβ, h0, h1⟩ := (hasCuspOrderAt_planarCurve_iff φ ψ 2 0).mp hcusp
  simp only [zero_add] at h0 h1
  obtain ⟨hφ_van, hφ2⟩ := iteratedDeriv_eq_of_sub_pow_isLittleO hφ h0
  obtain ⟨hψ_van, hψ3⟩ := iteratedDeriv_eq_of_sub_pow_isLittleO hψ h1
  have hα : α ≠ 0 := left_ne_zero_of_mul hαβ
  have hβ : β ≠ 0 := right_ne_zero_of_mul hαβ
  have hγ : ContDiffAt ℝ ∞ (planarCurve φ ψ) 0 := contDiffAt_planarCurve_iff.mpr ⟨hφ, hψ⟩
  have h1_eq : deriv (planarCurve φ ψ) 0 = 0 := by
    obtain ⟨c0, c1⟩ := iteratedDeriv_planarCurve_apply hφ hψ 1
    rw [← iteratedDeriv_one]
    ext i; fin_cases i
    · exact c0.trans (hφ_van 1 (by decide))
    · exact c1.trans (hψ_van 1 (by decide))
  have h2_coords := iteratedDeriv_planarCurve_apply hφ hψ 2
  have h3_coords := iteratedDeriv_planarCurve_apply hφ hψ 3
  have h2_0 : iteratedDeriv 2 (planarCurve φ ψ) 0 0 = 2 * α := by
    rw [h2_coords.1, hφ2]; norm_num [Nat.factorial]
  have h2_1 : iteratedDeriv 2 (planarCurve φ ψ) 0 1 = 0 := by
    rw [h2_coords.2, hψ_van 2 (by decide)]
  have h3_1 : iteratedDeriv 3 (planarCurve φ ψ) 0 1 = 6 * β := by
    rw [h3_coords.2, hψ3]; norm_num [Nat.factorial]
  have h2_ne : iteratedDeriv 2 (planarCurve φ ψ) 0 ≠ 0 := fun hzero ↦ by
    have hzero0 : iteratedDeriv 2 (planarCurve φ ψ) 0 0 = 0 := by rw [hzero, PiLp.zero_apply]
    exact hα (by linarith)
  have hdet : WaveFront.curveDet2 (iteratedDeriv 2 (planarCurve φ ψ) 0)
      (iteratedDeriv 3 (planarCurve φ ψ) 0) ≠ 0 := by
    rw [WaveFront.curveDet2_apply, h2_0, h2_1, h3_1, zero_mul, sub_zero]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hα) (mul_ne_zero (by norm_num) hβ)
  exact WaveFront.isCusp32At_of_jet hγ h1_eq h2_ne hdet

/-- Every smooth (`ContDiffAt ℝ ∞`) planar curve `planarCurve φ ψ` having a cusp of order `2` at
`0` can be brought to the normal form `(τ t ^ 2, τ t ^ 3)` by local `C^∞` diffeomorphisms of the
target plane and source parameter. -/
theorem cuspOrderTwo_smoothNormalForm {φ ψ : ℝ → ℝ}
    (hφ : ContDiffAt ℝ ∞ φ 0) (hψ : ContDiffAt ℝ ∞ ψ 0)
    (hcusp : HasCuspOrderAt (planarCurve φ ψ) 2 0) :
    ∃ (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
        (τ : OpenPartialHomeomorph ℝ ℝ),
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ Φ.source ∧ Φ 0 = 0 ∧
      ContDiffAt ℝ ∞ Φ 0 ∧ ContDiffAt ℝ ∞ Φ.symm 0 ∧
      0 ∈ τ.source ∧ τ 0 = 0 ∧ ContDiffAt ℝ ∞ τ 0 ∧ ContDiffAt ℝ ∞ τ.symm 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), Φ (planarCurve φ ψ t) = !₂[τ t ^ 2, τ t ^ 3] := by
  have hγ0 : planarCurve φ ψ 0 = 0 := planarCurve_zero_of_hasCuspOrderAt (by decide) hφ hψ hcusp
  have hm0 : WaveFront.cuspModel 2 3 0 = 0 := by
    ext i; fin_cases i <;> simp
  obtain ⟨τ, Φ, hτ_src, hτ0, hτ_cd, hτ_symm, hΦ_src, hΦ0, hΦ_cd, hΦ_symm, hev⟩ :=
    (WaveFront.isCusp32At_iff_exists (planarCurve φ ψ) 0).mp
      (cuspOrderTwo_isCusp32At hφ hψ hcusp)
  rw [hγ0] at hΦ_src hΦ0 hΦ_cd
  rw [hm0] at hΦ0 hΦ_symm
  refine ⟨Φ, τ, hΦ_src, hΦ0, hΦ_cd, hΦ_symm, hτ_src, hτ0, hτ_cd, hτ_symm, ?_⟩
  filter_upwards [hev] with t ht
  rw [ht]
  ext i; fin_cases i <;> simp

/-- Any smooth (`ContDiffAt ℝ ∞`) planar curve `planarCurve φ ψ` with a cusp of order `3` at `0`
is a `(3, 4)`-cusp in the sense of `WaveFront.IsCusp43At`. -/
theorem cuspOrderThree_isCusp43At {φ ψ : ℝ → ℝ}
    (hφ : ContDiffAt ℝ ∞ φ 0) (hψ : ContDiffAt ℝ ∞ ψ 0)
    (hcusp : HasCuspOrderAt (planarCurve φ ψ) 3 0) :
    WaveFront.IsCusp43At (planarCurve φ ψ) 0 := by
  obtain ⟨α, β, hαβ, h0, h1⟩ := (hasCuspOrderAt_planarCurve_iff φ ψ 3 0).mp hcusp
  simp only [zero_add] at h0 h1
  obtain ⟨hφ_van, hφ3⟩ := iteratedDeriv_eq_of_sub_pow_isLittleO hφ h0
  obtain ⟨hψ_van, hψ4⟩ := iteratedDeriv_eq_of_sub_pow_isLittleO hψ h1
  have hα : α ≠ 0 := left_ne_zero_of_mul hαβ
  have hβ : β ≠ 0 := right_ne_zero_of_mul hαβ
  have hγ : ContDiffAt ℝ ∞ (planarCurve φ ψ) 0 := contDiffAt_planarCurve_iff.mpr ⟨hφ, hψ⟩
  have h1_eq : deriv (planarCurve φ ψ) 0 = 0 := by
    obtain ⟨c0, c1⟩ := iteratedDeriv_planarCurve_apply hφ hψ 1
    rw [← iteratedDeriv_one]
    ext i; fin_cases i
    · exact c0.trans (hφ_van 1 (by decide))
    · exact c1.trans (hψ_van 1 (by decide))
  have h2_eq : iteratedDeriv 2 (planarCurve φ ψ) 0 = 0 := by
    obtain ⟨c0, c1⟩ := iteratedDeriv_planarCurve_apply hφ hψ 2
    ext i; fin_cases i
    · simp [c0, hφ_van 2 (by decide)]
    · simp [c1, hψ_van 2 (by decide)]
  have h3_coords := iteratedDeriv_planarCurve_apply hφ hψ 3
  have h4_coords := iteratedDeriv_planarCurve_apply hφ hψ 4
  have h3_0 : iteratedDeriv 3 (planarCurve φ ψ) 0 0 = 6 * α := by
    rw [h3_coords.1, hφ3]; norm_num [Nat.factorial]
  have h3_1 : iteratedDeriv 3 (planarCurve φ ψ) 0 1 = 0 := by
    rw [h3_coords.2, hψ_van 3 (by decide)]
  have h4_1 : iteratedDeriv 4 (planarCurve φ ψ) 0 1 = 24 * β := by
    rw [h4_coords.2, hψ4]; norm_num [Nat.factorial]
  have h3_ne : iteratedDeriv 3 (planarCurve φ ψ) 0 ≠ 0 := fun hzero ↦ by
    have hzero0 : iteratedDeriv 3 (planarCurve φ ψ) 0 0 = 0 := by rw [hzero, PiLp.zero_apply]
    exact hα (by linarith)
  have hdet : WaveFront.curveDet2 (iteratedDeriv 3 (planarCurve φ ψ) 0)
      (iteratedDeriv 4 (planarCurve φ ψ) 0) ≠ 0 := by
    rw [WaveFront.curveDet2_apply, h3_0, h3_1, h4_1, zero_mul, sub_zero]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hα) (mul_ne_zero (by norm_num) hβ)
  exact WaveFront.isCusp43At_of_jet hγ h1_eq h2_eq h3_ne hdet

/-- Every smooth (`ContDiffAt ℝ ∞`) planar curve `planarCurve φ ψ` having a cusp of order `3` at
`0` can be brought to the normal form `(τ t ^ 3, τ t ^ 4)` by local `C^∞` diffeomorphisms of the
target plane and source parameter. -/
theorem cuspOrderThree_smoothNormalForm {φ ψ : ℝ → ℝ}
    (hφ : ContDiffAt ℝ ∞ φ 0) (hψ : ContDiffAt ℝ ∞ ψ 0)
    (hcusp : HasCuspOrderAt (planarCurve φ ψ) 3 0) :
    ∃ (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
        (τ : OpenPartialHomeomorph ℝ ℝ),
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ Φ.source ∧ Φ 0 = 0 ∧
      ContDiffAt ℝ ∞ Φ 0 ∧ ContDiffAt ℝ ∞ Φ.symm 0 ∧
      0 ∈ τ.source ∧ τ 0 = 0 ∧ ContDiffAt ℝ ∞ τ 0 ∧ ContDiffAt ℝ ∞ τ.symm 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), Φ (planarCurve φ ψ t) = !₂[τ t ^ 3, τ t ^ 4] := by
  have hγ0 : planarCurve φ ψ 0 = 0 := planarCurve_zero_of_hasCuspOrderAt (by decide) hφ hψ hcusp
  have hm0 : WaveFront.cuspModel 3 4 0 = 0 := by
    ext i; fin_cases i <;> simp
  obtain ⟨τ, Φ, hτ_src, hτ0, hτ_cd, hτ_symm, hΦ_src, hΦ0, hΦ_cd, hΦ_symm, hev⟩ :=
    (WaveFront.isCusp43At_iff_exists (planarCurve φ ψ) 0).mp
      (cuspOrderThree_isCusp43At hφ hψ hcusp)
  rw [hγ0] at hΦ_src hΦ0 hΦ_cd
  rw [hm0] at hΦ0 hΦ_symm
  refine ⟨Φ, τ, hΦ_src, hΦ0, hΦ_cd, hΦ_symm, hτ_src, hτ0, hτ_cd, hτ_symm, ?_⟩
  filter_upwards [hev] with t ht
  rw [ht]
  ext i; fin_cases i <;> simp

/-! ### Non-Analytic $C^\infty$ Non-Vacuity Witnesses -/

private lemma expNegInvGlue_isLittleO_pow (k : ℕ) :
    expNegInvGlue =o[𝓝 0] (fun t : ℝ ↦ t ^ k) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have htend :=
      expNegInvGlue.tendsto_polynomial_inv_mul_zero ((Polynomial.X : Polynomial ℝ) ^ k)
    refine htend.congr fun t ↦ ?_
    rw [Polynomial.eval_pow, Polynomial.eval_X, inv_pow, mul_comm, ← div_eq_mul_inv]
  · filter_upwards with t ht
    rw [eq_zero_of_pow_eq_zero ht, expNegInvGlue.zero]

private lemma not_analyticAt_pow_add_expNegInvGlue (k : ℕ) :
    ¬ AnalyticAt ℝ (fun t : ℝ ↦ t ^ k + expNegInvGlue t) 0 := by
  intro h
  have hpoly : AnalyticAt ℝ (fun t : ℝ ↦ t ^ k) 0 := analyticAt_id.pow k
  have hglue : AnalyticAt ℝ expNegInvGlue 0 := by
    simpa only [add_sub_cancel_left] using h.fun_sub hpoly
  exact expNegInvGlue.not_analyticAt_zero hglue

/-- The perturbed cusp coordinate `t ↦ t ^ 3 + expNegInvGlue t` is not real-analytic at `0`. -/
theorem not_analyticAt_pow_three_add_expNegInvGlue :
    ¬ AnalyticAt ℝ (fun t : ℝ ↦ t ^ 3 + expNegInvGlue t) 0 :=
  not_analyticAt_pow_add_expNegInvGlue 3

/-- The perturbed cusp coordinate `t ↦ t ^ 4 + expNegInvGlue t` is not real-analytic at `0`. -/
theorem not_analyticAt_pow_four_add_expNegInvGlue :
    ¬ AnalyticAt ℝ (fun t : ℝ ↦ t ^ 4 + expNegInvGlue t) 0 :=
  not_analyticAt_pow_add_expNegInvGlue 4

/-- Non-analytic `C^∞` non-vacuity witness for `cuspOrderTwo_smoothNormalForm` on
`(t ^ 2, t ^ 3 + expNegInvGlue t)`. -/
theorem cuspOrderTwo_smoothNormalForm_witness :
    ∃ (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
        (τ : OpenPartialHomeomorph ℝ ℝ),
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ Φ.source ∧ Φ 0 = 0 ∧
      ContDiffAt ℝ ∞ Φ 0 ∧ ContDiffAt ℝ ∞ Φ.symm 0 ∧
      0 ∈ τ.source ∧ τ 0 = 0 ∧ ContDiffAt ℝ ∞ τ 0 ∧ ContDiffAt ℝ ∞ τ.symm 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ),
        Φ (planarCurve (· ^ 2) (fun t ↦ t ^ 3 + expNegInvGlue t) t) = !₂[τ t ^ 2, τ t ^ 3] := by
  refine cuspOrderTwo_smoothNormalForm (contDiffAt_id.pow 2)
    ((contDiffAt_id.pow 3).add (expNegInvGlue.contDiff (n := ⊤)).contDiffAt) ?_
  rw [hasCuspOrderAt_planarCurve_iff]
  refine ⟨1, 1, by norm_num, by simp, ?_⟩
  simpa only [zero_add, one_mul, add_sub_cancel_left] using expNegInvGlue_isLittleO_pow 3

/-- Non-analytic `C^∞` non-vacuity witness for `cuspOrderThree_smoothNormalForm` on
`(t ^ 3, t ^ 4 + expNegInvGlue t)`. -/
theorem cuspOrderThree_smoothNormalForm_witness :
    ∃ (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
        (τ : OpenPartialHomeomorph ℝ ℝ),
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ Φ.source ∧ Φ 0 = 0 ∧
      ContDiffAt ℝ ∞ Φ 0 ∧ ContDiffAt ℝ ∞ Φ.symm 0 ∧
      0 ∈ τ.source ∧ τ 0 = 0 ∧ ContDiffAt ℝ ∞ τ 0 ∧ ContDiffAt ℝ ∞ τ.symm 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ),
        Φ (planarCurve (· ^ 3) (fun t ↦ t ^ 4 + expNegInvGlue t) t) = !₂[τ t ^ 3, τ t ^ 4] := by
  refine cuspOrderThree_smoothNormalForm (contDiffAt_id.pow 3)
    ((contDiffAt_id.pow 4).add (expNegInvGlue.contDiff (n := ⊤)).contDiffAt) ?_
  rw [hasCuspOrderAt_planarCurve_iff]
  refine ⟨1, 1, by norm_num, by simp, ?_⟩
  simpa only [zero_add, one_mul, add_sub_cancel_left] using expNegInvGlue_isLittleO_pow 4

end Papers.arxiv_2512_22943

end
