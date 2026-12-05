module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter A. Perry, "The modified
   Novikov-Veslov Equation and the Inverse Scattering Transform", arXiv:2511.20579,
   https://arxiv.org/abs/2511.20579. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20579.ScatteringMaps
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Bounds


/-!
# Evolution Equation for a Real-Valued Phase Function

This module formalizes Section 3 (`\label{sec:evolution}`, eqs. `\eqref{phase.moves}`–
`\eqref{etabar.is}`) of Peter A. Perry, *The Modified Novikov-Veselov Equation and the Inverse
Scattering Transform* (`arXiv:2511.20579v1`):

- The auxiliary dual $\overline{\partial}$-problem (`\eqref{DSII.dual}` and `\eqref{DSII.dual.-z}`).
- The sesquilinear inner product
  $\langle f, g \rangle = \frac{1}{\pi}\int_{\mathbb{C}} \overline{f(k)}g(k)\,dA(k)$ and the
  representation $u(t) = \langle e_k \overline{r}, \nu_1 \rangle$.
- The integral operators $T_k$, $T_k^*$, and $T_k^\sharp$ (`\eqref{DSII.inverse.sol}`,
  `\eqref{how.ut.moves}`, `\eqref{Tk.sharp.-z}`), the intertwining identity
  $T_k^*(e_k \overline{r} g) = e_k \overline{r}(T_k^\sharp g)$, the time-derivative commutator
  $[\partial_t, T_k]\nu_1 = -\frac{i}{4}\overline{\partial}_k^{-1}
  (e_k \overline{r}[\varphi, \partial_k^{-1}](e_{-k} r \nu_1))$,
  and the resolvent identities `\eqref{u.move.line3}` and `\eqref{u.move.line2}`.
- The evolution formula
  $\dot{u}(t) = \frac{2i}{\pi} \int_{\mathbb{C}} \varphi(k)\eta(z,k)\,dA(k)$
  (`\eqref{the.way.u.moves}`, `\eqref{more.u.moves}`, `\eqref{what.eta.is}`) and the exact
  $\overline{\partial}_k$-derivative identities
  $\eta(z,k) = \overline{\partial}_k[\nu_2^\sharp(-z,k)\nu_1(z,k)]$ (`\eqref{eta.is}`) and
  $\overline{\eta(z,k)} = \overline{\partial}_k[\nu_1^\sharp(-z,k)\nu_2(z,k)]$
  (`\eqref{etabar.is}`).
-/

namespace Papers.arxiv_2511_20579

open Complex MeasureTheory Filter Topology
open scoped ContDiff SchwartzMap

public noncomputable section

private theorem conjWirtingerDeriv_mul_apply_one' {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    TauCeti.conjWirtingerDeriv (fun w ↦ f w * g w) z 1 =
      f z * TauCeti.conjWirtingerDeriv g z 1 + g z * TauCeti.conjWirtingerDeriv f z 1 := by
  change TauCeti.conjWirtingerDeriv (f * g) z 1 = _
  rw [TauCeti.conjWirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply,
    TauCeti.conjWirtingerDeriv_apply, fderiv_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-! ### Auxiliary Dual Scattering Problem (`\eqref{DSII.dual}`, `\eqref{DSII.dual.-z}`) -/

/-- A solution $(\nu_1^\sharp(z, \cdot), \nu_2^\sharp(z, \cdot))$ to the auxiliary dual
$\overline{\partial}$-problem `\eqref{DSII.dual}` at `z : ℂ` for scattering data `r : 𝓢(ℂ, ℂ)`. -/
@[expose] def DualScatteringSolution (r : 𝓢(ℂ, ℂ)) (z : ℂ) (ν₁Sharp ν₂Sharp : ℂ → ℂ) : Prop :=
  ContDiff ℝ 1 ν₁Sharp ∧ ContDiff ℝ 1 ν₂Sharp ∧
    (∀ k : ℂ, TauCeti.conjWirtingerDeriv ν₁Sharp k 1 =
      (2 : ℂ)⁻¹ * phaseKernel k z * r k * starRingEnd ℂ (ν₂Sharp k)) ∧
    (∀ k : ℂ, TauCeti.conjWirtingerDeriv ν₂Sharp k 1 =
      (2 : ℂ)⁻¹ * phaseKernel k z * r k * starRingEnd ℂ (ν₁Sharp k)) ∧
    Tendsto (fun k : ℂ ↦ ν₁Sharp k - 1) (cocompact ℂ) (𝓝 0) ∧
    Tendsto ν₂Sharp (cocompact ℂ) (𝓝 0)

/-- Characterization lemma for `DualScatteringSolution`. -/
theorem dualScatteringSolution_iff (r : 𝓢(ℂ, ℂ)) (z : ℂ) (ν₁Sharp ν₂Sharp : ℂ → ℂ) :
    DualScatteringSolution r z ν₁Sharp ν₂Sharp ↔
      ContDiff ℝ 1 ν₁Sharp ∧ ContDiff ℝ 1 ν₂Sharp ∧
        (∀ k : ℂ, TauCeti.conjWirtingerDeriv ν₁Sharp k 1 =
          (2 : ℂ)⁻¹ * phaseKernel k z * r k * starRingEnd ℂ (ν₂Sharp k)) ∧
        (∀ k : ℂ, TauCeti.conjWirtingerDeriv ν₂Sharp k 1 =
          (2 : ℂ)⁻¹ * phaseKernel k z * r k * starRingEnd ℂ (ν₁Sharp k)) ∧
        Tendsto (fun k : ℂ ↦ ν₁Sharp k - 1) (cocompact ℂ) (𝓝 0) ∧
        Tendsto ν₂Sharp (cocompact ℂ) (𝓝 0) :=
  Iff.rfl

/-- The trivial scattering data `r = 0` has the exact dual scattering solution `(1, 0)`. -/
theorem dualScatteringSolution_zero (z : ℂ) :
    DualScatteringSolution 0 z (fun _ ↦ 1) (fun _ ↦ 0) := by
  refine ⟨contDiff_const, contDiff_const, fun k ↦ ?_, fun k ↦ ?_, ?_, ?_⟩
  · simp [differentiableAt_const, DifferentiableAt.conjWirtingerDeriv_eq_zero]
  · simp [differentiableAt_const, DifferentiableAt.conjWirtingerDeriv_eq_zero]
  · simp
  · exact tendsto_const_nhds

/-- System `\eqref{DSII.dual}` for `r` coincides with `\eqref{DSII.inverse}` for `conj r`
(corresponding to the conjugate potential $u^\sharp = \overline{u}$ via Lemma 3.1(iii)). -/
theorem dualScatteringSolution_iff_inverseScatteringSolution (r : 𝓢(ℂ, ℂ)) (z : ℂ)
    (ν₁Sharp ν₂Sharp : ℂ → ℂ) :
    DualScatteringSolution r z ν₁Sharp ν₂Sharp ↔
      InverseScatteringSolution (SchwartzMap.conjSchwartz r) z ν₁Sharp ν₂Sharp := by
  simp only [DualScatteringSolution, inverseScatteringSolution_iff, SchwartzMap.conjSchwartz_apply,
    starRingEnd_self_apply]

/-- Characterization of `DualScatteringSolution r (-z)` matching `\eqref{DSII.dual.-z}`:
$\overline{\partial}_k \nu_1^\sharp(-z, k) =
\frac{1}{2} e_{-k}(z) r(k) \overline{\nu_2^\sharp(-z, k)}$ and
$\overline{\partial}_k \nu_2^\sharp(-z, k) =
\frac{1}{2} e_{-k}(z) r(k) \overline{\nu_1^\sharp(-z, k)}$. -/
theorem dualScatteringSolution_neg_arg_iff (r : 𝓢(ℂ, ℂ)) (z : ℂ)
    (ν₁Sharp ν₂Sharp : ℂ → ℂ) :
    DualScatteringSolution r (-z) ν₁Sharp ν₂Sharp ↔
      ContDiff ℝ 1 ν₁Sharp ∧ ContDiff ℝ 1 ν₂Sharp ∧
        (∀ k : ℂ, TauCeti.conjWirtingerDeriv ν₁Sharp k 1 =
          (2 : ℂ)⁻¹ * phaseKernel (-k) z * r k * starRingEnd ℂ (ν₂Sharp k)) ∧
        (∀ k : ℂ, TauCeti.conjWirtingerDeriv ν₂Sharp k 1 =
          (2 : ℂ)⁻¹ * phaseKernel (-k) z * r k * starRingEnd ℂ (ν₁Sharp k)) ∧
        Tendsto (fun k : ℂ ↦ ν₁Sharp k - 1) (cocompact ℂ) (𝓝 0) ∧
        Tendsto ν₂Sharp (cocompact ℂ) (𝓝 0) := by
  have hpk : ∀ k : ℂ, phaseKernel k (-z) = phaseKernel (-k) z := fun k ↦ by
    rw [phaseKernel_neg_right, phaseKernel_neg_left]
  simp only [DualScatteringSolution, hpk]

/-! ### Sesquilinear Inner Product & Integral Representation (`\eqref{phase.moves}`) -/

/-- The normalized planar sesquilinear inner product
$\langle f, g \rangle = \frac{1}{\pi} \int_{\mathbb{C}} \overline{f(k)} g(k)\,dA(k)$
(Section 3, p. 4 of `arXiv:2511.20579v1`). -/
@[expose] def innerProd (f g : ℂ → ℂ) : ℂ :=
  (Real.pi : ℂ)⁻¹ * ∫ k : ℂ, starRingEnd ℂ (f k) * g k

/-- Defining formula for `innerProd`. -/
theorem innerProd_apply (f g : ℂ → ℂ) :
    innerProd f g = (Real.pi : ℂ)⁻¹ * ∫ k : ℂ, starRingEnd ℂ (f k) * g k :=
  rfl

theorem innerProd_conj_symm (f g : ℂ → ℂ) :
    starRingEnd ℂ (innerProd f g) = innerProd g f := by
  simp only [innerProd, map_mul, map_inv₀, Complex.conj_ofReal, ← integral_conj]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  rw [starRingEnd_self_apply, mul_comm]

/-- Representation $u(z) = \langle e_k(z) \overline{r}, \nu_1(z, \cdot) \rangle$ of the inverse
scattering transform (`\eqref{DSII.inverse.map}`, Section 3, p. 4). -/
theorem inverseScatteringTransform_eq_innerProd (r : 𝓢(ℂ, ℂ))
    (ν₁ : ℂ → ℂ → ℂ) (z : ℂ) :
    inverseScatteringTransform r ν₁ z =
      innerProd (fun k ↦ phaseKernel k z * starRingEnd ℂ (r k)) (ν₁ z) := by
  simp only [inverseScatteringTransform_apply, innerProd]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  rw [map_mul, conj_phaseKernel, starRingEnd_self_apply]

/-! ### Scattering Integral Operators & Commutators
(`\eqref{DSII.inverse.sol}`–`\eqref{u.move.line2}`) -/

/-- The integral operator
$T_k f = \frac{1}{4}\overline{\partial}_k^{-1}(e_k \overline{r}\partial_k^{-1}(e_{-k} r f))$
of Section 3 (`\eqref{DSII.inverse.sol}`). -/
@[expose] def scatteringOp (r : ℂ → ℂ) (z : ℂ) (f : ℂ → ℂ) (k : ℂ) : ℂ :=
  (4 : ℂ)⁻¹ * dbarInv (fun w ↦
    phaseKernel w z * starRingEnd ℂ (r w) *
      dInv (fun ζ ↦ phaseKernel (-ζ) z * r ζ * f ζ) w) k

/-- Defining formula for `scatteringOp`. -/
theorem scatteringOp_apply (r : ℂ → ℂ) (z : ℂ) (f : ℂ → ℂ) (k : ℂ) :
    scatteringOp r z f k =
      (4 : ℂ)⁻¹ * dbarInv (fun w ↦
        phaseKernel w z * starRingEnd ℂ (r w) *
          dInv (fun ζ ↦ phaseKernel (-ζ) z * r ζ * f ζ) w) k :=
  rfl

/-- The formal adjoint operator
$T_k^* f = \frac{1}{4} e_k \overline{r} \overline{\partial}_k^{-1}(r e_{-k} \partial_k^{-1} f)$
of `\eqref{how.ut.moves}`. -/
@[expose] def scatteringOpAdj (r : ℂ → ℂ) (z : ℂ) (f : ℂ → ℂ) (k : ℂ) : ℂ :=
  (4 : ℂ)⁻¹ * phaseKernel k z * starRingEnd ℂ (r k) *
    dbarInv (fun w ↦ r w * phaseKernel (-w) z * dInv f w) k

/-- Defining formula for `scatteringOpAdj`. -/
theorem scatteringOpAdj_apply (r : ℂ → ℂ) (z : ℂ) (f : ℂ → ℂ) (k : ℂ) :
    scatteringOpAdj r z f k =
      (4 : ℂ)⁻¹ * phaseKernel k z * starRingEnd ℂ (r k) *
        dbarInv (fun w ↦ r w * phaseKernel (-w) z * dInv f w) k :=
  rfl

/-- The dual integral operator
$(T_k^\sharp f)(-z, \cdot) =
\frac{1}{4}\overline{\partial}_k^{-1}(e_{-k} r \partial_k^{-1}(e_k \overline{r} f))$
of `\eqref{Tk.sharp.-z}`. -/
@[expose] def scatteringOpSharp (r : ℂ → ℂ) (z : ℂ) (f : ℂ → ℂ) (k : ℂ) : ℂ :=
  (4 : ℂ)⁻¹ * dbarInv (fun w ↦
    phaseKernel (-w) z * r w *
      dInv (fun ζ ↦ phaseKernel ζ z * starRingEnd ℂ (r ζ) * f ζ) w) k

/-- Defining formula for `scatteringOpSharp`. -/
theorem scatteringOpSharp_apply (r : ℂ → ℂ) (z : ℂ) (f : ℂ → ℂ) (k : ℂ) :
    scatteringOpSharp r z f k =
      (4 : ℂ)⁻¹ * dbarInv (fun w ↦
        phaseKernel (-w) z * r w *
          dInv (fun ζ ↦ phaseKernel ζ z * starRingEnd ℂ (r ζ) * f ζ) w) k :=
  rfl

/-- Exact intertwining $T_k^*(e_k \overline{r} g) = e_k \overline{r} (T_k^\sharp g)$ connecting
`\eqref{how.ut.moves}` with `\eqref{u.move.line3}` and `\eqref{u.move.line2}`. -/
theorem scatteringOpAdj_intertwine_sharp (r : ℂ → ℂ) (z : ℂ) (g : ℂ → ℂ) (k : ℂ) :
    scatteringOpAdj r z (fun w ↦ phaseKernel w z * starRingEnd ℂ (r w) * g w) k =
      phaseKernel k z * starRingEnd ℂ (r k) * scatteringOpSharp r z g k := by
  simp only [scatteringOpAdj, scatteringOpSharp]
  have hfun : (fun w ↦ r w * phaseKernel (-w) z *
      dInv (fun ζ ↦ phaseKernel ζ z * starRingEnd ℂ (r ζ) * g ζ) w) =
      fun w ↦ phaseKernel (-w) z * r w *
        dInv (fun ζ ↦ phaseKernel ζ z * starRingEnd ℂ (r ζ) * g ζ) w := by
    funext w
    ring
  rw [hfun]
  ring

/-- Uniformly bounded derivatives of all orders for `w ↦ phaseKernel w z`. -/
theorem phaseKernel_left_pos_hasTemperateGrowth (z : ℂ) :
    (fun w : ℂ ↦ phaseKernel w z).HasTemperateGrowth := by
  let L : ℂ →L[ℝ] ℂ :=
    starRingEnd ℂ z • Complex.conjCLE.toContinuousLinearMap - z • ContinuousLinearMap.id ℝ ℂ
  have hfn : (fun w : ℂ ↦ phaseKernel w z) = Complex.exp ∘ L := by
    funext w
    simp [phaseKernel_apply, L, smul_eq_mul, mul_comm]
  let B : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ) := ((ContinuousLinearMap.mul ℝ ℂ).flip.comp L).flip
  have hfderiv : fderiv ℝ (Complex.exp ∘ L) = B ∘ (Complex.exp ∘ L) := by
    funext w
    ext v
    let hfd := ((Complex.hasDerivAt_exp (L w)).hasFDerivAt.restrictScalars ℝ).comp w
      (ContinuousLinearMap.hasFDerivAt L (x := w))
    rw [hfd.fderiv]
    simp [B, smul_eq_mul]
  have hcd : ContDiff ℝ ∞ (Complex.exp ∘ L) :=
    Complex.contDiff_exp.comp (ContinuousLinearMap.contDiff L)
  have hbound : ∀ n : ℕ, ∃ C : ℝ, ∀ w : ℂ,
      ‖iteratedFDeriv ℝ n (Complex.exp ∘ L) w‖ ≤ C := by
    intro n
    induction n with
    | zero =>
        refine ⟨1, fun w ↦ ?_⟩
        rw [norm_iteratedFDeriv_zero]
        change ‖(Complex.exp ∘ L) w‖ ≤ 1
        rw [← hfn]
        exact (norm_phaseKernel w z).le
    | succ n ih =>
        obtain ⟨C, hC⟩ := ih
        refine ⟨‖B‖ * max C 0, fun w ↦ ?_⟩
        rw [← norm_iteratedFDeriv_fderiv, hfderiv]
        calc ‖iteratedFDeriv ℝ n (B ∘ (Complex.exp ∘ L)) w‖
            ≤ ‖B‖ * ‖iteratedFDeriv ℝ n (Complex.exp ∘ L) w‖ :=
              ContinuousLinearMap.norm_iteratedFDeriv_comp_left B hcd.contDiffAt (by simp)
          _ ≤ ‖B‖ * max C 0 :=
              mul_le_mul_of_nonneg_left ((hC w).trans (le_max_left _ _)) (norm_nonneg _)
  rw [hfn]
  refine ⟨hcd, fun n ↦ ?_⟩
  obtain ⟨C, hC⟩ := hbound n
  refine ⟨0, C, fun w ↦ ?_⟩
  simpa using hC w

/-- Uniformly bounded derivatives of all orders for `w ↦ phaseKernel (-w) z`. -/
theorem phaseKernel_left_hasTemperateGrowth (z : ℂ) :
    (fun w : ℂ ↦ phaseKernel (-w) z).HasTemperateGrowth :=
  (phaseKernel_left_pos_hasTemperateGrowth z).comp
    (-ContinuousLinearMap.id ℝ ℂ).hasTemperateGrowth

private theorem dInv_hasTemperateGrowth (f : 𝓢(ℂ, ℂ)) :
    (dInv f).HasTemperateGrowth := by
  have heq : dInv f = fun w ↦
      Complex.conjCLE.toContinuousLinearMap
        (TauCeti.cauchyTransform (SchwartzMap.conjSchwartz f) w) := by
    funext w
    rw [dInv_apply, ← starRingEnd_self_apply (Complex.conjCauchyTransform (f : ℂ → ℂ) w),
      Complex.conj_conjCauchyTransform]
    rfl
  rw [heq]
  exact Complex.conjCLE.toContinuousLinearMap.hasTemperateGrowth.comp
    (SchwartzMap.hasTemperateGrowth_cauchyTransform (SchwartzMap.conjSchwartz f))

private theorem dbarInv_const_mul (c : ℂ) (f : ℂ → ℂ) (k : ℂ) :
    dbarInv (fun w ↦ c * f w) k = c * dbarInv f k := by
  simp only [dbarInv_apply, TauCeti.cauchyTransform_apply, smul_eq_mul]
  have h : (fun w ↦ (k - w)⁻¹ * (c * f w)) = fun w ↦ c * ((k - w)⁻¹ * f w) := by
    funext w; ring
  rw [h, integral_const_mul]
  ring

private theorem dInv_const_mul (c : ℂ) (f : ℂ → ℂ) (w : ℂ) :
    dInv (fun ζ ↦ c * f ζ) w = c * dInv f w := by
  simp only [dInv_apply, Complex.conjCauchyTransform_apply]
  have h : (fun ζ ↦ (starRingEnd ℂ (w - ζ))⁻¹ * (c * f ζ)) =
      fun ζ ↦ c * ((starRingEnd ℂ (w - ζ))⁻¹ * f ζ) := by
    funext ζ; ring
  rw [h, integral_const_mul]
  ring

/-- Time-derivative commutator identity
$[\partial_t, T_k]\nu_1 = -\frac{i}{4}\overline{\partial}_k^{-1}
(e_k \overline{r}[\varphi, \partial_k^{-1}](e_{-k} r \nu_1))$
for $r(t, k) = e^{it\varphi(k)} r_0(k)$ with real-valued $\varphi$
(`\eqref{how.ut.moves}`, p. 5). -/
theorem scatteringOp_comm_time {r₀ : 𝓢(ℂ, ℂ)} {φ : ℂ → ℂ}
    (hφ_tg : φ.HasTemperateGrowth) (z : ℂ) (ν₁ : 𝓢(ℂ, ℂ)) (k : ℂ) :
    let r : ℂ → ℂ := fun w ↦ r₀ w
    let rdot : ℂ → ℂ := fun w ↦ Complex.I * φ w * r₀ w
    let rbardot : ℂ → ℂ := fun w ↦ -Complex.I * φ w * starRingEnd ℂ (r₀ w)
    (4 : ℂ)⁻¹ * dbarInv (fun w ↦ phaseKernel w z * rbardot w *
        dInv (fun ζ ↦ phaseKernel (-ζ) z * r ζ * ν₁ ζ) w) k +
      (4 : ℂ)⁻¹ * dbarInv (fun w ↦ phaseKernel w z * starRingEnd ℂ (r w) *
        dInv (fun ζ ↦ phaseKernel (-ζ) z * rdot ζ * ν₁ ζ) w) k =
      -Complex.I * (4 : ℂ)⁻¹ * dbarInv (fun w ↦ phaseKernel w z * starRingEnd ℂ (r w) *
        (φ w * dInv (fun ζ ↦ phaseKernel (-ζ) z * r ζ * ν₁ ζ) w -
          dInv (fun ζ ↦ φ ζ * (phaseKernel (-ζ) z * r ζ * ν₁ ζ)) w)) k := by
  intro r rdot rbardot
  have hpk_pos := phaseKernel_left_pos_hasTemperateGrowth z
  have hpk_neg := phaseKernel_left_hasTemperateGrowth z
  let g : 𝓢(ℂ, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun ζ ↦ phaseKernel (-ζ) z)
      (SchwartzMap.smulLeftCLM ℂ (r₀ : ℂ → ℂ) ν₁)
  have hg_apply : ∀ ζ : ℂ, g ζ = phaseKernel (-ζ) z * r ζ * ν₁ ζ := by
    intro ζ
    simp only [g, r, SchwartzMap.smulLeftCLM_apply_apply hpk_neg,
      SchwartzMap.smulLeftCLM_apply_apply r₀.hasTemperateGrowth, smul_eq_mul]
    ring
  let φg : 𝓢(ℂ, ℂ) := SchwartzMap.smulLeftCLM ℂ φ g
  have hφg_apply : ∀ ζ : ℂ, φg ζ = φ ζ * (phaseKernel (-ζ) z * r ζ * ν₁ ζ) := by
    intro ζ
    simp only [φg, SchwartzMap.smulLeftCLM_apply_apply hφ_tg, smul_eq_mul, hg_apply]
  let e_rbar : 𝓢(ℂ, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun w ↦ phaseKernel w z) (SchwartzMap.conjSchwartz r₀)
  have herbar_apply : ∀ w : ℂ, e_rbar w = phaseKernel w z * starRingEnd ℂ (r w) := by
    intro w
    simp only [e_rbar, r, SchwartzMap.smulLeftCLM_apply_apply hpk_pos,
      SchwartzMap.conjSchwartz_apply, smul_eq_mul]
  let A : 𝓢(ℂ, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun w ↦ φ w * dInv g w) e_rbar
  have hA_tg : (fun w : ℂ ↦ φ w * dInv g w).HasTemperateGrowth :=
    hφ_tg.mul (dInv_hasTemperateGrowth g)
  have hA_apply : ∀ w : ℂ,
      A w = phaseKernel w z * starRingEnd ℂ (r w) * (φ w * dInv g w) := by
    intro w
    simp only [A, SchwartzMap.smulLeftCLM_apply_apply hA_tg, herbar_apply, smul_eq_mul]
    ring
  let B : 𝓢(ℂ, ℂ) := SchwartzMap.smulLeftCLM ℂ (dInv φg) e_rbar
  have hB_apply : ∀ w : ℂ,
      B w = phaseKernel w z * starRingEnd ℂ (r w) * dInv φg w := by
    intro w
    simp only [B, SchwartzMap.smulLeftCLM_apply_apply (dInv_hasTemperateGrowth φg),
      herbar_apply, smul_eq_mul]
    ring
  have hterm1 :
      dbarInv (fun w ↦ phaseKernel w z * rbardot w *
        dInv (fun ζ ↦ phaseKernel (-ζ) z * r ζ * ν₁ ζ) w) k =
        -Complex.I * dbarInv A k := by
    have hfun : (fun w ↦ phaseKernel w z * rbardot w *
        dInv (fun ζ ↦ phaseKernel (-ζ) z * r ζ * ν₁ ζ) w) =
        fun w ↦ (-Complex.I) * A w := by
      funext w
      have hg_fun : (fun ζ ↦ phaseKernel (-ζ) z * r ζ * ν₁ ζ) = (g : ℂ → ℂ) :=
        funext fun ζ ↦ (hg_apply ζ).symm
      rw [hg_fun, hA_apply w]
      dsimp only [rbardot, r]
      ring
    rw [hfun, dbarInv_const_mul]
  have hterm2 :
      dbarInv (fun w ↦ phaseKernel w z * starRingEnd ℂ (r w) *
        dInv (fun ζ ↦ phaseKernel (-ζ) z * rdot ζ * ν₁ ζ) w) k =
        Complex.I * dbarInv B k := by
    have hfun : (fun w ↦ phaseKernel w z * starRingEnd ℂ (r w) *
        dInv (fun ζ ↦ phaseKernel (-ζ) z * rdot ζ * ν₁ ζ) w) =
        fun w ↦ Complex.I * B w := by
      funext w
      have hinner : dInv (fun ζ ↦ phaseKernel (-ζ) z * rdot ζ * ν₁ ζ) w =
          Complex.I * dInv φg w := by
        have h1 : (fun ζ ↦ phaseKernel (-ζ) z * rdot ζ * ν₁ ζ) =
            fun ζ ↦ Complex.I * φg ζ := by
          funext ζ
          rw [hφg_apply ζ]
          dsimp only [rdot, r]
          ring
        rw [h1, dInv_const_mul]
      rw [hinner, hB_apply w]
      ring
    rw [hfun, dbarInv_const_mul]
  have hrhs :
      dbarInv (fun w ↦ phaseKernel w z * starRingEnd ℂ (r w) *
        (φ w * dInv (fun ζ ↦ phaseKernel (-ζ) z * r ζ * ν₁ ζ) w -
          dInv (fun ζ ↦ φ ζ * (phaseKernel (-ζ) z * r ζ * ν₁ ζ)) w)) k =
        dbarInv A k - dbarInv B k := by
    have hfun : (fun w ↦ phaseKernel w z * starRingEnd ℂ (r w) *
        (φ w * dInv (fun ζ ↦ phaseKernel (-ζ) z * r ζ * ν₁ ζ) w -
          dInv (fun ζ ↦ φ ζ * (phaseKernel (-ζ) z * r ζ * ν₁ ζ)) w)) =
        ((A - B : 𝓢(ℂ, ℂ)) : ℂ → ℂ) := by
      funext w
      have hg_fun : (fun ζ ↦ phaseKernel (-ζ) z * r ζ * ν₁ ζ) = (g : ℂ → ℂ) :=
        funext fun ζ ↦ (hg_apply ζ).symm
      have hφg_fun : (fun ζ ↦ φ ζ * (phaseKernel (-ζ) z * r ζ * ν₁ ζ)) = (φg : ℂ → ℂ) :=
        funext fun ζ ↦ (hφg_apply ζ).symm
      rw [hg_fun, hφg_fun, sub_apply, hA_apply w, hB_apply w]
      ring
    rw [hfun]
    exact SchwartzMap.cauchyTransform_sub A B k
  rw [hterm1, hterm2, hrhs]
  ring

/-! ### Solution & Resolvent Identities
(`\eqref{DSII.inverse.sol}`, `\eqref{u.move.line3}`, `\eqref{u.move.line2}`) -/

/-- Integral fixed-point system for `\eqref{DSII.inverse}` (`\eqref{DSII.inverse.sol}`, p. 4). -/
@[expose] def InverseScatteringFixedPoint (r : ℂ → ℂ) (z : ℂ) (ν₁ ν₂ : ℂ → ℂ) : Prop :=
  (∀ k : ℂ, ν₁ k = 1 + (2 : ℂ)⁻¹ *
    dbarInv (fun w ↦ phaseKernel w z * starRingEnd ℂ (r w) * starRingEnd ℂ (ν₂ w)) k) ∧
  (∀ k : ℂ, ν₂ k = (2 : ℂ)⁻¹ *
    dbarInv (fun w ↦ phaseKernel w z * starRingEnd ℂ (r w) * starRingEnd ℂ (ν₁ w)) k)

/-- Characterization lemma for `InverseScatteringFixedPoint`. -/
theorem inverseScatteringFixedPoint_iff (r : ℂ → ℂ) (z : ℂ) (ν₁ ν₂ : ℂ → ℂ) :
    InverseScatteringFixedPoint r z ν₁ ν₂ ↔
      (∀ k : ℂ, ν₁ k = 1 + (2 : ℂ)⁻¹ *
        dbarInv (fun w ↦ phaseKernel w z * starRingEnd ℂ (r w) * starRingEnd ℂ (ν₂ w)) k) ∧
      (∀ k : ℂ, ν₂ k = (2 : ℂ)⁻¹ *
        dbarInv (fun w ↦ phaseKernel w z * starRingEnd ℂ (r w) * starRingEnd ℂ (ν₁ w)) k) :=
  Iff.rfl

/-- **Equation `\eqref{DSII.inverse.sol}`**: iterating the coupled integral system yields the
fixed-point equation $\nu_1 = 1 + T_k \nu_1$ (i.e. $(I - T_k)\nu_1 = 1$). -/
theorem inverseScatteringFixedPoint_eq_scatteringOp {r : ℂ → ℂ} {z : ℂ} {ν₁ ν₂ : ℂ → ℂ}
    (h : InverseScatteringFixedPoint r z ν₁ ν₂) (k : ℂ) :
    ν₁ k = 1 + scatteringOp r z ν₁ k := by
  rcases h with ⟨h1, h2⟩
  rw [h1 k]
  congr 1
  have hinner : (fun w ↦ phaseKernel w z * starRingEnd ℂ (r w) * starRingEnd ℂ (ν₂ w)) =
      fun w ↦ ((2 : ℂ)⁻¹) * (phaseKernel w z * starRingEnd ℂ (r w) *
        dInv (fun ζ ↦ phaseKernel (-ζ) z * r ζ * ν₁ ζ) w) := by
    funext w
    rw [h2 w, map_mul, map_inv₀, map_ofNat, conj_dbarInv]
    have hconj_arg : (fun ζ ↦ starRingEnd ℂ
        (phaseKernel ζ z * starRingEnd ℂ (r ζ) * starRingEnd ℂ (ν₁ ζ))) =
        fun ζ ↦ phaseKernel (-ζ) z * r ζ * ν₁ ζ := by
      funext ζ
      simp only [map_mul, conj_phaseKernel, starRingEnd_self_apply]
    rw [hconj_arg]
    ring
  rw [hinner, dbarInv_const_mul]
  simp only [scatteringOp]
  ring

/-- Integral fixed-point system for `\eqref{DSII.dual.-z}` (`\eqref{nu1.sharp.sol.-z}`,
`\eqref{nu2.sharp.sol.-z}`, p. 5). -/
@[expose] def DualScatteringFixedPoint (r : ℂ → ℂ) (z : ℂ) (ν₁Sharp ν₂Sharp : ℂ → ℂ) : Prop :=
  (∀ k : ℂ, ν₁Sharp k = 1 + (2 : ℂ)⁻¹ *
    dbarInv (fun w ↦ phaseKernel (-w) z * r w * starRingEnd ℂ (ν₂Sharp w)) k) ∧
  (∀ k : ℂ, ν₂Sharp k = (2 : ℂ)⁻¹ *
    dbarInv (fun w ↦ phaseKernel (-w) z * r w * starRingEnd ℂ (ν₁Sharp w)) k)

/-- Characterization lemma for `DualScatteringFixedPoint`. -/
theorem dualScatteringFixedPoint_iff (r : ℂ → ℂ) (z : ℂ) (ν₁Sharp ν₂Sharp : ℂ → ℂ) :
    DualScatteringFixedPoint r z ν₁Sharp ν₂Sharp ↔
      (∀ k : ℂ, ν₁Sharp k = 1 + (2 : ℂ)⁻¹ *
        dbarInv (fun w ↦ phaseKernel (-w) z * r w * starRingEnd ℂ (ν₂Sharp w)) k) ∧
      (∀ k : ℂ, ν₂Sharp k = (2 : ℂ)⁻¹ *
        dbarInv (fun w ↦ phaseKernel (-w) z * r w * starRingEnd ℂ (ν₁Sharp w)) k) :=
  Iff.rfl

/-- **Equation `\eqref{nu1.sharp.sol.-z}`**: iterating `\eqref{DSII.dual.-z}` yields
$\nu_1^\sharp(-z, \cdot) = 1 + T_k^\sharp \nu_1^\sharp(-z, \cdot)$. -/
theorem dualScatteringFixedPoint_eq_scatteringOpSharp {r : ℂ → ℂ} {z : ℂ}
    {ν₁Sharp ν₂Sharp : ℂ → ℂ} (h : DualScatteringFixedPoint r z ν₁Sharp ν₂Sharp) (k : ℂ) :
    ν₁Sharp k = 1 + scatteringOpSharp r z ν₁Sharp k := by
  rcases h with ⟨h1, h2⟩
  rw [h1 k]
  congr 1
  have hinner : (fun w ↦ phaseKernel (-w) z * r w * starRingEnd ℂ (ν₂Sharp w)) =
      fun w ↦ ((2 : ℂ)⁻¹) * (phaseKernel (-w) z * r w *
        dInv (fun ζ ↦ phaseKernel ζ z * starRingEnd ℂ (r ζ) * ν₁Sharp ζ) w) := by
    funext w
    rw [h2 w, map_mul, map_inv₀, map_ofNat, conj_dbarInv]
    have hconj_arg : (fun ζ ↦ starRingEnd ℂ
        (phaseKernel (-ζ) z * r ζ * starRingEnd ℂ (ν₁Sharp ζ))) =
        fun ζ ↦ phaseKernel ζ z * starRingEnd ℂ (r ζ) * ν₁Sharp ζ := by
      funext ζ
      simp only [map_mul, conj_phaseKernel, neg_neg, starRingEnd_self_apply]
    rw [hconj_arg]
    ring
  rw [hinner, dbarInv_const_mul]
  simp only [scatteringOpSharp]
  ring

/-- **Resolvent & dual identities `\eqref{u.move.line3}` and `\eqref{u.move.line2}`**:
for $\rho = e_k \overline{r} \nu_1^\sharp(-z, \cdot)$ solving $(I - T_k^*)\rho = e_k \overline{r}$,
(i) $\frac{1}{4}\overline{\partial}_k^{-1}(e_{-k} r \partial_k^{-1} \rho) =
\nu_1^\sharp(-z, \cdot) - 1$
and (ii) $\overline{\frac{1}{2}\partial_k^{-1}\rho} = \nu_2^\sharp(-z, \cdot)$. -/
theorem resolvent_intertwine_dual {r : ℂ → ℂ} {z : ℂ} {ν₁Sharp ν₂Sharp : ℂ → ℂ}
    (h : DualScatteringFixedPoint r z ν₁Sharp ν₂Sharp) :
    let ρ : ℂ → ℂ := fun k ↦ phaseKernel k z * starRingEnd ℂ (r k) * ν₁Sharp k
    (∀ k : ℂ, ρ k - scatteringOpAdj r z ρ k = phaseKernel k z * starRingEnd ℂ (r k)) ∧
      (∀ k : ℂ, (4 : ℂ)⁻¹ * dbarInv (fun w ↦ phaseKernel (-w) z * r w * dInv ρ w) k =
        ν₁Sharp k - 1) ∧
      (∀ k : ℂ, starRingEnd ℂ ((2 : ℂ)⁻¹ * dInv ρ k) = ν₂Sharp k) := by
  intro ρ
  have hsharp := dualScatteringFixedPoint_eq_scatteringOpSharp h
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hintw : scatteringOpAdj r z ρ k =
        phaseKernel k z * starRingEnd ℂ (r k) * scatteringOpSharp r z ν₁Sharp k :=
      scatteringOpAdj_intertwine_sharp r z ν₁Sharp k
    rw [hintw]
    dsimp only [ρ]
    linear_combination phaseKernel k z * starRingEnd ℂ (r k) * hsharp k
  · have h3 : (4 : ℂ)⁻¹ * dbarInv (fun w ↦ phaseKernel (-w) z * r w * dInv ρ w) k =
        scatteringOpSharp r z ν₁Sharp k := rfl
    rw [h3]
    linear_combination -hsharp k
  · rw [map_mul, map_inv₀, map_ofNat, conj_dInv, h.2 k]
    have hconj_ρ : (fun w ↦ starRingEnd ℂ (ρ w)) =
        fun w ↦ phaseKernel (-w) z * r w * starRingEnd ℂ (ν₁Sharp w) := by
      funext w
      simp only [ρ, map_mul, conj_phaseKernel, starRingEnd_self_apply]
    rw [hconj_ρ]

/-- **Reduction from `\eqref{how.ut.moves}` to `\eqref{the.way.u.moves}`**: substituting
`\eqref{u.move.line3}` and `\eqref{u.move.line2}` into `\eqref{how.ut.moves}` for real-valued
$\varphi$ cancels the `1` in $\nu_1^\sharp(-z, \cdot) - 1$ against
$i\langle e_k \varphi \overline{r}, \nu_1\rangle$ and yields `\eqref{the.way.u.moves}`. -/
theorem how_ut_moves_eq_the_way_u_moves {r φ : ℂ → ℂ}
    (hφ_real : ∀ k : ℂ, starRingEnd ℂ (φ k) = φ k)
    {ν₁ ν₂ ν₁SharpNeg ν₂SharpNeg : ℂ → ℂ → ℂ} {z : ℂ}
    (hν : InverseScatteringFixedPoint r z (ν₁ z) (ν₂ z))
    (hνSharp : DualScatteringFixedPoint r z (ν₁SharpNeg z) (ν₂SharpNeg z))
    (hint1 : Integrable (fun k : ℂ ↦
      starRingEnd ℂ (ν₁SharpNeg z k) * (φ k * phaseKernel (-k) z * r k * ν₁ z k)) volume)
    (hint2 : Integrable (fun k : ℂ ↦ φ k * phaseKernel (-k) z * r k * ν₁ z k) volume) :
    let ρ : ℂ → ℂ := fun k ↦ phaseKernel k z * starRingEnd ℂ (r k) * ν₁SharpNeg z k
    Complex.I * innerProd (fun k ↦ phaseKernel k z * φ k * starRingEnd ℂ (r k)) (ν₁ z) +
      (Complex.I / 4) * innerProd (dInv ρ)
        (fun k ↦ phaseKernel k z * starRingEnd ℂ (r k) * φ k *
          dInv (fun ζ ↦ phaseKernel (-ζ) z * r ζ * ν₁ z ζ) k) +
      (Complex.I / 4) * innerProd
        (dbarInv (fun w ↦ phaseKernel (-w) z * r w * dInv ρ w))
        (fun k ↦ phaseKernel (-k) z * r k * φ k * ν₁ z k) =
      Complex.I * innerProd (fun k ↦ starRingEnd ℂ (ν₂SharpNeg z k))
        (fun k ↦ φ k * phaseKernel k z * starRingEnd ℂ (r k) * starRingEnd ℂ (ν₂ z k)) +
      Complex.I * innerProd (ν₁SharpNeg z)
        (fun k ↦ φ k * phaseKernel (-k) z * r k * ν₁ z k) := by
  intro ρ
  obtain ⟨_, hline3, hline2⟩ := resolvent_intertwine_dual hνSharp
  have hν2_conj : ∀ k : ℂ,
      (2 : ℂ)⁻¹ * dInv (fun ζ ↦ phaseKernel (-ζ) z * r ζ * ν₁ z ζ) k =
        starRingEnd ℂ (ν₂ z k) := by
    intro k
    rw [hν.2 k, map_mul, map_inv₀, map_ofNat, conj_dbarInv]
    have harg : (fun ζ ↦ starRingEnd ℂ
        (phaseKernel ζ z * starRingEnd ℂ (r ζ) * starRingEnd ℂ (ν₁ z ζ))) =
        fun ζ ↦ phaseKernel (-ζ) z * r ζ * ν₁ z ζ := by
      funext ζ
      simp only [map_mul, conj_phaseKernel, starRingEnd_self_apply]
    rw [harg]
  have hterm2 :
      (Complex.I / 4) * innerProd (dInv ρ)
        (fun k ↦ phaseKernel k z * starRingEnd ℂ (r k) * φ k *
          dInv (fun ζ ↦ phaseKernel (-ζ) z * r ζ * ν₁ z ζ) k) =
      Complex.I * innerProd (fun k ↦ starRingEnd ℂ (ν₂SharpNeg z k))
        (fun k ↦ φ k * phaseKernel k z * starRingEnd ℂ (r k) * starRingEnd ℂ (ν₂ z k)) := by
    simp only [innerProd]
    have hfun : (fun k : ℂ ↦ starRingEnd ℂ (dInv ρ k) *
        (phaseKernel k z * starRingEnd ℂ (r k) * φ k *
          dInv (fun ζ ↦ phaseKernel (-ζ) z * r ζ * ν₁ z ζ) k)) =
        fun k : ℂ ↦ 4 * (starRingEnd ℂ (starRingEnd ℂ (ν₂SharpNeg z k)) *
          (φ k * phaseKernel k z * starRingEnd ℂ (r k) * starRingEnd ℂ (ν₂ z k))) := by
      funext k
      have hl2 := hline2 k
      rw [map_mul, map_inv₀, map_ofNat] at hl2
      have hdInv_ρ : starRingEnd ℂ (dInv ρ k) = 2 * ν₂SharpNeg z k := by
        linear_combination 2 * hl2
      have hdInv_ν : dInv (fun ζ ↦ phaseKernel (-ζ) z * r ζ * ν₁ z ζ) k =
          2 * starRingEnd ℂ (ν₂ z k) := by
        linear_combination 2 * hν2_conj k
      rw [hdInv_ρ, hdInv_ν, starRingEnd_self_apply]
      ring
    rw [hfun, integral_const_mul]
    ring
  have hterm3 :
      Complex.I * innerProd (fun k ↦ phaseKernel k z * φ k * starRingEnd ℂ (r k)) (ν₁ z) +
        (Complex.I / 4) * innerProd
          (dbarInv (fun w ↦ phaseKernel (-w) z * r w * dInv ρ w))
          (fun k ↦ phaseKernel (-k) z * r k * φ k * ν₁ z k) =
      Complex.I * innerProd (ν₁SharpNeg z)
        (fun k ↦ φ k * phaseKernel (-k) z * r k * ν₁ z k) := by
    simp only [innerProd]
    have h1 :
        (fun k : ℂ ↦ starRingEnd ℂ (phaseKernel k z * φ k * starRingEnd ℂ (r k)) * ν₁ z k) =
        fun k : ℂ ↦ φ k * phaseKernel (-k) z * r k * ν₁ z k := by
      funext k
      simp only [map_mul, conj_phaseKernel, hφ_real k, starRingEnd_self_apply]
      ring
    have h2 :
        (fun k : ℂ ↦
          starRingEnd ℂ (dbarInv (fun w ↦ phaseKernel (-w) z * r w * dInv ρ w) k) *
            (phaseKernel (-k) z * r k * φ k * ν₁ z k)) =
        fun k : ℂ ↦ 4 * (starRingEnd ℂ (ν₁SharpNeg z k) *
          (φ k * phaseKernel (-k) z * r k * ν₁ z k)) -
          4 * (φ k * phaseKernel (-k) z * r k * ν₁ z k) := by
      funext k
      have hl3 := hline3 k
      have hdbar : dbarInv (fun w ↦ phaseKernel (-w) z * r w * dInv ρ w) k =
          4 * (ν₁SharpNeg z k - 1) := by
        linear_combination 4 * hl3
      rw [hdbar, map_mul, map_ofNat, map_sub, map_one]
      ring
    rw [h1, h2, integral_sub (hint1.const_mul 4) (hint2.const_mul 4),
      integral_const_mul, integral_const_mul]
    ring
  linear_combination hterm2 + hterm3

/-! ### Evolution Formula and Exact `\bar\partial_k`-Derivatives
(`\eqref{the.way.u.moves}`–`\eqref{etabar.is}`) -/

/-- The kernel $\eta(z, k) =
\frac{1}{2}\nu_2^\sharp(-z,k) e_k(z)\overline{r(k)}\overline{\nu_2(z,k)} +
\frac{1}{2} e_{-k}(z) r(k)\overline{\nu_1^\sharp(-z,k)}\nu_1(z,k)$
defined in `\eqref{what.eta.is}`. -/
@[expose] def etaKernel (r : ℂ → ℂ) (ν₁ ν₂ ν₁SharpNeg ν₂SharpNeg : ℂ → ℂ → ℂ) (z k : ℂ) : ℂ :=
  ν₂SharpNeg z k *
      ((2 : ℂ)⁻¹ * phaseKernel k z * starRingEnd ℂ (r k) * starRingEnd ℂ (ν₂ z k)) +
    (2 : ℂ)⁻¹ * phaseKernel (-k) z * r k * starRingEnd ℂ (ν₁SharpNeg z k) * ν₁ z k

/-- Defining formula for `etaKernel`. -/
theorem etaKernel_apply (r : ℂ → ℂ) (ν₁ ν₂ ν₁SharpNeg ν₂SharpNeg : ℂ → ℂ → ℂ) (z k : ℂ) :
    etaKernel r ν₁ ν₂ ν₁SharpNeg ν₂SharpNeg z k =
      ν₂SharpNeg z k *
          ((2 : ℂ)⁻¹ * phaseKernel k z * starRingEnd ℂ (r k) * starRingEnd ℂ (ν₂ z k)) +
        (2 : ℂ)⁻¹ * phaseKernel (-k) z * r k * starRingEnd ℂ (ν₁SharpNeg z k) * ν₁ z k :=
  rfl

/-- **Equations `\eqref{the.way.u.moves}` and `\eqref{more.u.moves}`**:
$i\langle \overline{\nu_2^\sharp(-z,\cdot)},
\varphi e_k \overline{r}\overline{\nu_2(z,\cdot)}\rangle +
i\langle \nu_1^\sharp(-z,\cdot), \varphi e_{-k} r \nu_1(z,\cdot)\rangle =
\frac{2i}{\pi}\int_{\mathbb{C}} \varphi(k)\eta(z,k)\,dA(k)$. -/
theorem evolution_innerProd_eq_integral (r φ : ℂ → ℂ)
    (ν₁ ν₂ ν₁SharpNeg ν₂SharpNeg : ℂ → ℂ → ℂ) (z : ℂ)
    (hint1 : Integrable (fun k : ℂ ↦
      ν₂SharpNeg z k * (φ k * phaseKernel k z * starRingEnd ℂ (r k) * starRingEnd ℂ (ν₂ z k)))
      volume)
    (hint2 : Integrable (fun k : ℂ ↦
      starRingEnd ℂ (ν₁SharpNeg z k) * (φ k * phaseKernel (-k) z * r k * ν₁ z k)) volume) :
    Complex.I * innerProd (fun k ↦ starRingEnd ℂ (ν₂SharpNeg z k))
        (fun k ↦ φ k * phaseKernel k z * starRingEnd ℂ (r k) * starRingEnd ℂ (ν₂ z k)) +
      Complex.I * innerProd (ν₁SharpNeg z)
        (fun k ↦ φ k * phaseKernel (-k) z * r k * ν₁ z k) =
      (2 * Complex.I / (Real.pi : ℂ)) *
        ∫ k : ℂ, φ k * etaKernel r ν₁ ν₂ ν₁SharpNeg ν₂SharpNeg z k := by
  simp only [innerProd]
  have h1 : (fun k : ℂ ↦ starRingEnd ℂ (starRingEnd ℂ (ν₂SharpNeg z k)) *
      (φ k * phaseKernel k z * starRingEnd ℂ (r k) * starRingEnd ℂ (ν₂ z k))) =
      fun k : ℂ ↦ ν₂SharpNeg z k *
        (φ k * phaseKernel k z * starRingEnd ℂ (r k) * starRingEnd ℂ (ν₂ z k)) := by
    funext k
    rw [starRingEnd_self_apply]
  rw [h1]
  have hfact : Complex.I * ((Real.pi : ℂ)⁻¹ * ∫ k : ℂ,
      ν₂SharpNeg z k * (φ k * phaseKernel k z * starRingEnd ℂ (r k) * starRingEnd ℂ (ν₂ z k))) +
      Complex.I * ((Real.pi : ℂ)⁻¹ * ∫ k : ℂ,
        starRingEnd ℂ (ν₁SharpNeg z k) * (φ k * phaseKernel (-k) z * r k * ν₁ z k)) =
      (Real.pi : ℂ)⁻¹ * Complex.I *
        ((∫ k : ℂ,
          ν₂SharpNeg z k * (φ k * phaseKernel k z * starRingEnd ℂ (r k) * starRingEnd ℂ (ν₂ z k))) +
         (∫ k : ℂ,
          starRingEnd ℂ (ν₁SharpNeg z k) * (φ k * phaseKernel (-k) z * r k * ν₁ z k))) := by
    ring
  rw [hfact, ← integral_add hint1 hint2]
  have hsum : (fun k : ℂ ↦
      ν₂SharpNeg z k * (φ k * phaseKernel k z * starRingEnd ℂ (r k) * starRingEnd ℂ (ν₂ z k)) +
        starRingEnd ℂ (ν₁SharpNeg z k) * (φ k * phaseKernel (-k) z * r k * ν₁ z k)) =
      fun k : ℂ ↦ 2 * (φ k * etaKernel r ν₁ ν₂ ν₁SharpNeg ν₂SharpNeg z k) := by
    funext k
    simp only [etaKernel]
    ring
  rw [hsum, integral_const_mul]
  ring

/-- **Equation `\eqref{eta.is}`**: for $(\nu_1, \nu_2)$ solving `\eqref{DSII.inverse}` at `z` and
$(\nu_1^\sharp(-z, \cdot), \nu_2^\sharp(-z, \cdot))$ solving `\eqref{DSII.dual.-z}`,
$\eta(z, k) = \overline{\partial}_k[\nu_2^\sharp(-z, k) \nu_1(z, k)]$. -/
theorem etaKernel_eq_conjWirtingerDeriv {r : 𝓢(ℂ, ℂ)} {z : ℂ}
    {ν₁ ν₂ ν₁SharpNeg ν₂SharpNeg : ℂ → ℂ → ℂ}
    (hν : InverseScatteringSolution r z (ν₁ z) (ν₂ z))
    (hνSharp : DualScatteringSolution r (-z) (ν₁SharpNeg z) (ν₂SharpNeg z)) (k : ℂ) :
    etaKernel r ν₁ ν₂ ν₁SharpNeg ν₂SharpNeg z k =
      TauCeti.conjWirtingerDeriv (fun w ↦ ν₂SharpNeg z w * ν₁ z w) k 1 := by
  rcases hν with ⟨hcd1, _, heq1, _, _, _⟩
  rw [dualScatteringSolution_neg_arg_iff] at hνSharp
  rcases hνSharp with ⟨_, hcd2S, _, heq2S, _, _⟩
  have hd1 : DifferentiableAt ℝ (ν₁ z) k := (hcd1.differentiable one_ne_zero).differentiableAt
  have hd2S : DifferentiableAt ℝ (ν₂SharpNeg z) k :=
    (hcd2S.differentiable one_ne_zero).differentiableAt
  rw [conjWirtingerDeriv_mul_apply_one' hd2S hd1, heq1 k, heq2S k]
  simp only [etaKernel]
  ring

/-- **Equation `\eqref{etabar.is}`**: under the same hypotheses,
$\overline{\eta(z, k)} = \overline{\partial}_k[\nu_1^\sharp(-z, k) \nu_2(z, k)]$. -/
theorem conj_etaKernel_eq_conjWirtingerDeriv {r : 𝓢(ℂ, ℂ)} {z : ℂ}
    {ν₁ ν₂ ν₁SharpNeg ν₂SharpNeg : ℂ → ℂ → ℂ}
    (hν : InverseScatteringSolution r z (ν₁ z) (ν₂ z))
    (hνSharp : DualScatteringSolution r (-z) (ν₁SharpNeg z) (ν₂SharpNeg z)) (k : ℂ) :
    starRingEnd ℂ (etaKernel r ν₁ ν₂ ν₁SharpNeg ν₂SharpNeg z k) =
      TauCeti.conjWirtingerDeriv (fun w ↦ ν₁SharpNeg z w * ν₂ z w) k 1 := by
  rcases hν with ⟨_, hcd2, _, heq2, _, _⟩
  rw [dualScatteringSolution_neg_arg_iff] at hνSharp
  rcases hνSharp with ⟨hcd1S, _, heq1S, _, _, _⟩
  have hd2 : DifferentiableAt ℝ (ν₂ z) k := (hcd2.differentiable one_ne_zero).differentiableAt
  have hd1S : DifferentiableAt ℝ (ν₁SharpNeg z) k :=
    (hcd1S.differentiable one_ne_zero).differentiableAt
  rw [conjWirtingerDeriv_mul_apply_one' hd1S hd2, heq2 k, heq1S k]
  simp only [etaKernel, map_add, map_mul, map_inv₀, map_ofNat,
    conj_phaseKernel, neg_neg, starRingEnd_self_apply]
  ring

/-! ### Time Differentiation of $u(t) = \mathcal{I}(e^{it\varphi} r_0)$
(`main.tex:240-342`, `\eqref{how.ut.moves}`, `\eqref{more.u.moves}`) -/

/-- Time derivative $\partial_t r(t, k) = i \varphi(k) r(t, k)$ of the evolved scattering data
$r(t, k) = e^{i t \varphi(k)} r_0(k)$ (`\eqref{phase.moves}`). -/
theorem hasDerivAt_evolvedScatteringData (φ r₀ : ℂ → ℂ) (k : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ evolvedScatteringData φ r₀ s k)
      (Complex.I * φ k * evolvedScatteringData φ r₀ t k) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ) * φ k) (Complex.I * φ k) t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I).mul_const (φ k)
  have hexp := hlin.cexp
  have hmul := hexp.mul_const (r₀ k)
  have hval : Complex.exp (Complex.I * (t : ℂ) * φ k) * (Complex.I * φ k) * r₀ k =
      Complex.I * φ k * evolvedScatteringData φ r₀ t k := by
    rw [evolvedScatteringData_apply]
    ring
  simpa only [evolvedScatteringData_apply, hval] using hmul

/-- **Product-rule differentiation of $u(t) = \langle e_k \overline{r}, \nu_1 \rangle$**
(`main.tex:242-250`): differentiating $u(t, z) = \mathcal{I}(r(t))(z)$ under the integral sign
for $r(t, k) = e^{i t \varphi(k)} r_0(k)$ yields
$$\dot{u}(t_0, z) = i\langle e_k(z)\varphi\overline{r(t_0)}, \nu_1(t_0, z, \cdot)\rangle +
\langle e_k(z)\overline{r(t_0)}, \dot{\nu}_1(z, \cdot)\rangle.$$ -/
theorem hasDerivAt_inverseScatteringTransform_evolved
    {φ r₀ : ℂ → ℂ} (hφ_real : ∀ k : ℂ, starRingEnd ℂ (φ k) = φ k)
    {r : ℝ → 𝓢(ℂ, ℂ)} (hr_eq : ∀ (t : ℝ) (k : ℂ), r t k = evolvedScatteringData φ r₀ t k)
    {ν₁ : ℝ → ℂ → ℂ → ℂ} {ν₁Dot : ℂ → ℂ → ℂ} {z : ℂ} {t₀ : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 t₀)
    (hmeas : ∀ᶠ t : ℝ in 𝓝 t₀,
      AEStronglyMeasurable (fun k : ℂ ↦ phaseKernel (-k) z * r t k * ν₁ t z k) volume)
    (hint₀ : Integrable (fun k : ℂ ↦ phaseKernel (-k) z * r t₀ k * ν₁ t₀ z k) volume)
    (hint_term1 : Integrable
      (fun k : ℂ ↦ phaseKernel (-k) z * (Complex.I * φ k * r t₀ k * ν₁ t₀ z k)) volume)
    (hint_term2 : Integrable
      (fun k : ℂ ↦ phaseKernel (-k) z * (r t₀ k * ν₁Dot z k)) volume)
    {bound : ℂ → ℝ}
    (hbound : ∀ᵐ k : ℂ ∂volume, ∀ t ∈ s,
      ‖phaseKernel (-k) z *
        (Complex.I * φ k * r t k * ν₁ t z k + r t k * ν₁Dot z k)‖ ≤ bound k)
    (hint_bound : Integrable bound volume)
    (hν₁_deriv : ∀ᵐ k : ℂ ∂volume, ∀ t ∈ s,
      HasDerivAt (fun τ : ℝ ↦ ν₁ τ z k) (ν₁Dot z k) t) :
    HasDerivAt (fun t : ℝ ↦ inverseScatteringTransform (r t) (ν₁ t) z)
      (Complex.I * innerProd
          (fun k : ℂ ↦ phaseKernel k z * φ k * starRingEnd ℂ (r t₀ k)) (ν₁ t₀ z) +
        innerProd (fun k : ℂ ↦ phaseKernel k z * starRingEnd ℂ (r t₀ k)) (ν₁Dot z)) t₀ := by
  let F : ℝ → ℂ → ℂ := fun t k ↦ phaseKernel (-k) z * r t k * ν₁ t z k
  let F' : ℝ → ℂ → ℂ := fun t k ↦
    phaseKernel (-k) z * (Complex.I * φ k * r t k * ν₁ t z k + r t k * ν₁Dot z k)
  have hmeas' : AEStronglyMeasurable (F' t₀) volume := by
    have hrew : F' t₀ = (fun k : ℂ ↦
        phaseKernel (-k) z * (Complex.I * φ k * r t₀ k * ν₁ t₀ z k)) +
        fun k : ℂ ↦ phaseKernel (-k) z * (r t₀ k * ν₁Dot z k) := by
      ext k; simp only [F', Pi.add_apply]; ring
    rw [hrew]
    exact (hint_term1.add hint_term2).aestronglyMeasurable
  have hderiv_ae : ∀ᵐ k : ℂ ∂volume, ∀ t ∈ s, HasDerivAt (fun τ : ℝ ↦ F τ k) (F' t k) t := by
    filter_upwards [hν₁_deriv] with k hk t ht
    have hr_deriv : HasDerivAt (fun τ : ℝ ↦ r τ k) (Complex.I * φ k * r t k) t := by
      have hrew : (fun τ : ℝ ↦ r τ k) = fun τ : ℝ ↦ evolvedScatteringData φ r₀ τ k :=
        funext fun τ ↦ hr_eq τ k
      rw [hrew, hr_eq t k]
      exact hasDerivAt_evolvedScatteringData φ r₀ k t
    have hprod : HasDerivAt (fun τ : ℝ ↦ F τ k) (F' t k) t := by
      have hp := (hr_deriv.const_mul (phaseKernel (-k) z)).mul (hk t ht)
      have hval : phaseKernel (-k) z * (Complex.I * φ k * r t k) * ν₁ t z k +
          phaseKernel (-k) z * r t k * ν₁Dot z k = F' t k := by
        dsimp only [F']
        ring
      have hfun : ((fun y : ℝ ↦ phaseKernel (-k) z * r y k) * fun τ : ℝ ↦ ν₁ τ z k) =
          fun τ : ℝ ↦ F τ k := by
        funext τ; simp only [Pi.mul_apply, F]
      rw [hfun, hval] at hp
      exact hp
    exact hprod
  obtain ⟨_, hint_deriv⟩ :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le
      hs hmeas hint₀ hmeas' hbound hint_bound hderiv_ae
  have hconst := hint_deriv.const_mul ((Real.pi : ℂ)⁻¹)
  have hrew_fn : (fun t : ℝ ↦ (Real.pi : ℂ)⁻¹ * ∫ k : ℂ, F t k) =
      fun t : ℝ ↦ inverseScatteringTransform (r t) (ν₁ t) z := rfl
  rw [hrew_fn] at hconst
  have hrew_int : ∫ k : ℂ, F' t₀ k =
      (∫ k : ℂ, phaseKernel (-k) z * (Complex.I * φ k * r t₀ k * ν₁ t₀ z k)) +
      (∫ k : ℂ, phaseKernel (-k) z * (r t₀ k * ν₁Dot z k)) := by
    have hrew : F' t₀ = fun k : ℂ ↦
        phaseKernel (-k) z * (Complex.I * φ k * r t₀ k * ν₁ t₀ z k) +
        phaseKernel (-k) z * (r t₀ k * ν₁Dot z k) := by
      funext k; dsimp only [F']; ring
    rw [hrew, integral_add hint_term1 hint_term2]
  rw [hrew_int] at hconst
  have h1 : (Real.pi : ℂ)⁻¹ *
      ∫ k : ℂ, phaseKernel (-k) z * (Complex.I * φ k * r t₀ k * ν₁ t₀ z k) =
      Complex.I * innerProd
        (fun k : ℂ ↦ phaseKernel k z * φ k * starRingEnd ℂ (r t₀ k)) (ν₁ t₀ z) := by
    simp only [innerProd]
    have hfun : (fun k : ℂ ↦ phaseKernel (-k) z * (Complex.I * φ k * r t₀ k * ν₁ t₀ z k)) =
        fun k : ℂ ↦ Complex.I *
          (starRingEnd ℂ (phaseKernel k z * φ k * starRingEnd ℂ (r t₀ k)) * ν₁ t₀ z k) := by
      funext k
      simp only [map_mul, conj_phaseKernel, hφ_real k, starRingEnd_self_apply]
      ring
    rw [hfun, integral_const_mul]
    ring
  have h2 : (Real.pi : ℂ)⁻¹ * ∫ k : ℂ, phaseKernel (-k) z * (r t₀ k * ν₁Dot z k) =
      innerProd (fun k : ℂ ↦ phaseKernel k z * starRingEnd ℂ (r t₀ k)) (ν₁Dot z) := by
    simp only [innerProd]
    have hfun : (fun k : ℂ ↦ phaseKernel (-k) z * (r t₀ k * ν₁Dot z k)) =
        fun k : ℂ ↦ starRingEnd ℂ (phaseKernel k z * starRingEnd ℂ (r t₀ k)) * ν₁Dot z k := by
      funext k
      simp only [map_mul, conj_phaseKernel, starRingEnd_self_apply]
      ring
    rw [hfun]
  have hsum : (Real.pi : ℂ)⁻¹ *
      ((∫ k : ℂ, phaseKernel (-k) z * (Complex.I * φ k * r t₀ k * ν₁ t₀ z k)) +
       (∫ k : ℂ, phaseKernel (-k) z * (r t₀ k * ν₁Dot z k))) =
      Complex.I * innerProd
          (fun k : ℂ ↦ phaseKernel k z * φ k * starRingEnd ℂ (r t₀ k)) (ν₁ t₀ z) +
        innerProd (fun k : ℂ ↦ phaseKernel k z * starRingEnd ℂ (r t₀ k)) (ν₁Dot z) := by
    calc (Real.pi : ℂ)⁻¹ *
          ((∫ k : ℂ, phaseKernel (-k) z * (Complex.I * φ k * r t₀ k * ν₁ t₀ z k)) +
           (∫ k : ℂ, phaseKernel (-k) z * (r t₀ k * ν₁Dot z k)))
        = ((Real.pi : ℂ)⁻¹ *
            ∫ k : ℂ, phaseKernel (-k) z * (Complex.I * φ k * r t₀ k * ν₁ t₀ z k)) +
          ((Real.pi : ℂ)⁻¹ *
            ∫ k : ℂ, phaseKernel (-k) z * (r t₀ k * ν₁Dot z k)) := by ring
      _ = _ := by rw [h1, h2]
  rwa [hsum] at hconst

/-- Sesquilinear Fubini adjoint identity $\langle \overline{\partial}_k^{-1} f, g\rangle =
-\langle f, \partial_k^{-1} g\rangle$ on $\mathbb{C}$. -/
theorem innerProd_dbarInv_eq_neg_dInv {f g : ℂ → ℂ}
    (hfub : Integrable
      (Function.uncurry fun k ζ : ℂ ↦ (starRingEnd ℂ (k - ζ))⁻¹ * starRingEnd ℂ (f ζ) * g k)
      (volume.prod volume)) :
    innerProd (dbarInv f) g = -innerProd f (dInv g) := by
  simp only [innerProd, dbarInv_apply, TauCeti.cauchyTransform_apply,
    dInv_apply, Complex.conjCauchyTransform_apply, smul_eq_mul]
  have h1 : (fun k : ℂ ↦ starRingEnd ℂ ((Real.pi : ℂ)⁻¹ * ∫ ζ : ℂ, (k - ζ)⁻¹ * f ζ) * g k) =
      fun k : ℂ ↦ (Real.pi : ℂ)⁻¹ *
        ∫ ζ : ℂ, (starRingEnd ℂ (k - ζ))⁻¹ * starRingEnd ℂ (f ζ) * g k := by
    funext k
    calc starRingEnd ℂ ((Real.pi : ℂ)⁻¹ * ∫ ζ : ℂ, (k - ζ)⁻¹ * f ζ) * g k
        = (Real.pi : ℂ)⁻¹ *
            ((∫ ζ : ℂ, (starRingEnd ℂ (k - ζ))⁻¹ * starRingEnd ℂ (f ζ)) * g k) := by
          simp only [map_mul, map_inv₀, Complex.conj_ofReal, ← integral_conj]; ring
      _ = (Real.pi : ℂ)⁻¹ *
            ∫ ζ : ℂ, (starRingEnd ℂ (k - ζ))⁻¹ * starRingEnd ℂ (f ζ) * g k := by
          rw [← integral_mul_const]
  have h2 : (fun ζ : ℂ ↦ starRingEnd ℂ (f ζ) *
      ((Real.pi : ℂ)⁻¹ * ∫ k : ℂ, (starRingEnd ℂ (ζ - k))⁻¹ * g k)) =
      fun ζ : ℂ ↦ -(Real.pi : ℂ)⁻¹ *
        ∫ k : ℂ, (starRingEnd ℂ (k - ζ))⁻¹ * starRingEnd ℂ (f ζ) * g k := by
    funext ζ
    have hl : starRingEnd ℂ (f ζ) * ((Real.pi : ℂ)⁻¹ * ∫ k : ℂ, (starRingEnd ℂ (ζ - k))⁻¹ * g k) =
        ∫ k : ℂ, starRingEnd ℂ (f ζ) * ((Real.pi : ℂ)⁻¹ * ((starRingEnd ℂ (ζ - k))⁻¹ * g k)) := by
      simp only [← mul_assoc, ← integral_const_mul]
    have hr : -(Real.pi : ℂ)⁻¹ *
        ∫ k : ℂ, (starRingEnd ℂ (k - ζ))⁻¹ * starRingEnd ℂ (f ζ) * g k =
        ∫ k : ℂ, -(Real.pi : ℂ)⁻¹ * ((starRingEnd ℂ (k - ζ))⁻¹ * starRingEnd ℂ (f ζ) * g k) :=
      (integral_const_mul (-(Real.pi : ℂ)⁻¹) _).symm
    rw [hl, hr]
    congr 1
    funext k
    have hsub_conj : starRingEnd ℂ (k - ζ) = -starRingEnd ℂ (ζ - k) := by
      simp only [map_sub]; ring
    rw [hsub_conj, inv_neg]
    ring
  rw [h1, h2, integral_const_mul, integral_const_mul, integral_integral_swap hfub]
  ring

/-- Sesquilinear Fubini adjoint identity $\langle \partial_k^{-1} f, g\rangle =
-\langle f, \overline{\partial}_k^{-1} g\rangle$ on $\mathbb{C}$. -/
theorem innerProd_dInv_eq_neg_dbarInv {f g : ℂ → ℂ}
    (hfub : Integrable
      (Function.uncurry fun k ζ : ℂ ↦ (k - ζ)⁻¹ * starRingEnd ℂ (f ζ) * g k)
      (volume.prod volume)) :
    innerProd (dInv f) g = -innerProd f (dbarInv g) := by
  simp only [innerProd, dInv_apply, Complex.conjCauchyTransform_apply,
    dbarInv_apply, TauCeti.cauchyTransform_apply, smul_eq_mul]
  have h1 : (fun k : ℂ ↦
      starRingEnd ℂ ((Real.pi : ℂ)⁻¹ * ∫ ζ : ℂ, (starRingEnd ℂ (k - ζ))⁻¹ * f ζ) * g k) =
      fun k : ℂ ↦ (Real.pi : ℂ)⁻¹ *
        ∫ ζ : ℂ, (k - ζ)⁻¹ * starRingEnd ℂ (f ζ) * g k := by
    funext k
    calc starRingEnd ℂ ((Real.pi : ℂ)⁻¹ * ∫ ζ : ℂ, (starRingEnd ℂ (k - ζ))⁻¹ * f ζ) * g k
        = (Real.pi : ℂ)⁻¹ *
            ((∫ ζ : ℂ, (k - ζ)⁻¹ * starRingEnd ℂ (f ζ)) * g k) := by
          simp only [map_mul, map_inv₀, Complex.conj_ofReal, starRingEnd_self_apply,
            ← integral_conj]; ring
      _ = (Real.pi : ℂ)⁻¹ *
            ∫ ζ : ℂ, (k - ζ)⁻¹ * starRingEnd ℂ (f ζ) * g k := by
          rw [← integral_mul_const]
  have h2 : (fun ζ : ℂ ↦ starRingEnd ℂ (f ζ) *
      ((Real.pi : ℂ)⁻¹ * ∫ k : ℂ, (ζ - k)⁻¹ * g k)) =
      fun ζ : ℂ ↦ -(Real.pi : ℂ)⁻¹ *
        ∫ k : ℂ, (k - ζ)⁻¹ * starRingEnd ℂ (f ζ) * g k := by
    funext ζ
    have hl : starRingEnd ℂ (f ζ) * ((Real.pi : ℂ)⁻¹ * ∫ k : ℂ, (ζ - k)⁻¹ * g k) =
        ∫ k : ℂ, starRingEnd ℂ (f ζ) * ((Real.pi : ℂ)⁻¹ * ((ζ - k)⁻¹ * g k)) := by
      simp only [← mul_assoc, ← integral_const_mul]
    have hr : -(Real.pi : ℂ)⁻¹ *
        ∫ k : ℂ, (k - ζ)⁻¹ * starRingEnd ℂ (f ζ) * g k =
        ∫ k : ℂ, -(Real.pi : ℂ)⁻¹ * ((k - ζ)⁻¹ * starRingEnd ℂ (f ζ) * g k) :=
      (integral_const_mul (-(Real.pi : ℂ)⁻¹) _).symm
    rw [hl, hr]
    congr 1
    funext k
    have hsub : k - ζ = -(ζ - k) := by ring
    rw [hsub, inv_neg]
    ring
  rw [h1, h2, integral_const_mul, integral_const_mul, integral_integral_swap hfub]
  ring

/-- Adjoint pairing $\langle T_k^* \rho, g\rangle = \langle \rho, T_k g\rangle$ (`main.tex:327`). -/
theorem innerProd_scatteringOpAdj_eq (r : ℂ → ℂ) (z : ℂ) (ρ g : ℂ → ℂ)
    (hfub1 : Integrable
      (Function.uncurry fun k ζ : ℂ ↦
        (starRingEnd ℂ (k - ζ))⁻¹ *
          starRingEnd ℂ (r ζ * phaseKernel (-ζ) z * dInv ρ ζ) *
          (phaseKernel (-k) z * r k * g k))
      (volume.prod volume))
    (hfub2 : Integrable
      (Function.uncurry fun k ζ : ℂ ↦
        (k - ζ)⁻¹ * starRingEnd ℂ (ρ ζ) *
          (phaseKernel k z * starRingEnd ℂ (r k) *
            dInv (fun w ↦ phaseKernel (-w) z * r w * g w) k))
      (volume.prod volume)) :
    innerProd (scatteringOpAdj r z ρ) g = innerProd ρ (scatteringOp r z g) := by
  have hstep1 : innerProd (scatteringOpAdj r z ρ) g =
      (4 : ℂ)⁻¹ * innerProd (dbarInv (fun ζ ↦ r ζ * phaseKernel (-ζ) z * dInv ρ ζ))
        (fun k ↦ phaseKernel (-k) z * r k * g k) := by
    simp only [innerProd, scatteringOpAdj]
    have hrew : (fun k : ℂ ↦ starRingEnd ℂ ((4 : ℂ)⁻¹ * phaseKernel k z * starRingEnd ℂ (r k) *
          dbarInv (fun w ↦ r w * phaseKernel (-w) z * dInv ρ w) k) * g k) =
        fun k : ℂ ↦ (4 : ℂ)⁻¹ * (starRingEnd ℂ
          (dbarInv (fun w ↦ r w * phaseKernel (-w) z * dInv ρ w) k) *
          (phaseKernel (-k) z * r k * g k)) := by
      funext k
      simp only [map_mul, map_inv₀, map_ofNat, conj_phaseKernel, starRingEnd_self_apply]
      ring
    rw [hrew, integral_const_mul]
    ring
  have hstep2 : innerProd (fun ζ ↦ r ζ * phaseKernel (-ζ) z * dInv ρ ζ)
      (dInv (fun w ↦ phaseKernel (-w) z * r w * g w)) =
      innerProd (dInv ρ)
        (fun k ↦ phaseKernel k z * starRingEnd ℂ (r k) *
          dInv (fun w ↦ phaseKernel (-w) z * r w * g w) k) := by
    simp only [innerProd]
    congr 1
    congr 1
    funext k
    simp only [map_mul, conj_phaseKernel, neg_neg]
    ring
  have hstep3 : (4 : ℂ)⁻¹ * innerProd ρ
      (dbarInv (fun k ↦ phaseKernel k z * starRingEnd ℂ (r k) *
        dInv (fun w ↦ phaseKernel (-w) z * r w * g w) k)) =
      innerProd ρ (scatteringOp r z g) := by
    simp only [innerProd, scatteringOp]
    have hrew : (fun k : ℂ ↦ starRingEnd ℂ (ρ k) * ((4 : ℂ)⁻¹ *
          dbarInv (fun w ↦ phaseKernel w z * starRingEnd ℂ (r w) *
            dInv (fun ζ ↦ phaseKernel (-ζ) z * r ζ * g ζ) w) k)) =
        fun k : ℂ ↦ (4 : ℂ)⁻¹ * (starRingEnd ℂ (ρ k) *
          dbarInv (fun w ↦ phaseKernel w z * starRingEnd ℂ (r w) *
            dInv (fun ζ ↦ phaseKernel (-ζ) z * r ζ * g ζ) w) k) := by
      funext k; ring
    rw [hrew, integral_const_mul]
    ring
  rw [hstep1, innerProd_dbarInv_eq_neg_dInv hfub1, hstep2,
    innerProd_dInv_eq_neg_dbarInv hfub2, neg_neg, hstep3]

/-- **End-to-End Section 3 Evolution Formula (`\eqref{more.u.moves}`)**:
for $u(t, z) = \mathcal{I}(r(t))(z)$ with $r(t, k) = e^{i t \varphi(k)} r_0(k)$, real-valued
$\varphi$, inverse/dual fixed-point solutions $(\nu_1, \nu_2)$ and $(\nu_1^\sharp, \nu_2^\sharp)$,
and time derivative $\dot{\nu}_1$ satisfying $(I - T_k)\dot{\nu}_1 = [\partial_t, T_k]\nu_1$
(`main.tex:273-290`),
$$\text{HasDerivAt}\left(t \mapsto \mathcal{I}(r(t))(z)\right)
\left(\frac{2i}{\pi}\int_{\mathbb{C}} \varphi(k)\eta(z, k)\,dA(k)\right) t_0.$$ -/
theorem hasDerivAt_evolved_mNV_integral
    {φ r₀ : ℂ → ℂ} (hφ_real : ∀ k : ℂ, starRingEnd ℂ (φ k) = φ k)
    {r : ℝ → 𝓢(ℂ, ℂ)} (hr_eq : ∀ (t : ℝ) (k : ℂ), r t k = evolvedScatteringData φ r₀ t k)
    {ν₁ : ℝ → ℂ → ℂ → ℂ} {ν₂ ν₁SharpNeg ν₂SharpNeg ν₁Dot : ℂ → ℂ → ℂ}
    {z : ℂ} {t₀ : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 t₀)
    (hmeas : ∀ᶠ t : ℝ in 𝓝 t₀,
      AEStronglyMeasurable (fun k : ℂ ↦ phaseKernel (-k) z * r t k * ν₁ t z k) volume)
    (hint₀ : Integrable (fun k : ℂ ↦ phaseKernel (-k) z * r t₀ k * ν₁ t₀ z k) volume)
    (hint_term1 : Integrable
      (fun k : ℂ ↦ phaseKernel (-k) z * (Complex.I * φ k * r t₀ k * ν₁ t₀ z k)) volume)
    (hint_term2 : Integrable
      (fun k : ℂ ↦ phaseKernel (-k) z * (r t₀ k * ν₁Dot z k)) volume)
    {bound : ℂ → ℝ}
    (hbound : ∀ᵐ k : ℂ ∂volume, ∀ t ∈ s,
      ‖phaseKernel (-k) z *
        (Complex.I * φ k * r t k * ν₁ t z k + r t k * ν₁Dot z k)‖ ≤ bound k)
    (hint_bound : Integrable bound volume)
    (hν₁_deriv : ∀ᵐ k : ℂ ∂volume, ∀ t ∈ s,
      HasDerivAt (fun τ : ℝ ↦ ν₁ τ z k) (ν₁Dot z k) t)
    (hν : InverseScatteringFixedPoint (r t₀) z (ν₁ t₀ z) (ν₂ z))
    (hνSharp : DualScatteringFixedPoint (r t₀) z (ν₁SharpNeg z) (ν₂SharpNeg z))
    (hdot_res : ∀ k : ℂ,
      ν₁Dot z k - scatteringOp (r t₀) z (ν₁Dot z) k =
        -(Complex.I / 4) * dbarInv (fun w ↦
          phaseKernel w z * starRingEnd ℂ (r t₀ w) *
            (φ w * dInv (fun ζ ↦ phaseKernel (-ζ) z * r t₀ ζ * ν₁ t₀ z ζ) w -
              dInv (fun ζ ↦ phaseKernel (-ζ) z * r t₀ ζ * φ ζ * ν₁ t₀ z ζ) w)) k)
    (hint_adj : innerProd (scatteringOpAdj (r t₀) z
      (fun k ↦ phaseKernel k z * starRingEnd ℂ (r t₀ k) * ν₁SharpNeg z k)) (ν₁Dot z) =
      innerProd (fun k ↦ phaseKernel k z * starRingEnd ℂ (r t₀ k) * ν₁SharpNeg z k)
        (scatteringOp (r t₀) z (ν₁Dot z)))
    (hint_comm1 : innerProd
      (fun k ↦ phaseKernel k z * starRingEnd ℂ (r t₀ k) * ν₁SharpNeg z k)
      (dbarInv (fun w ↦ phaseKernel w z * starRingEnd ℂ (r t₀ w) *
        (φ w * dInv (fun ζ ↦ phaseKernel (-ζ) z * r t₀ ζ * ν₁ t₀ z ζ) w -
          dInv (fun ζ ↦ phaseKernel (-ζ) z * r t₀ ζ * φ ζ * ν₁ t₀ z ζ) w))) =
      -innerProd (dInv (fun k ↦ phaseKernel k z * starRingEnd ℂ (r t₀ k) * ν₁SharpNeg z k))
        (fun w ↦ phaseKernel w z * starRingEnd ℂ (r t₀ w) *
          (φ w * dInv (fun ζ ↦ phaseKernel (-ζ) z * r t₀ ζ * ν₁ t₀ z ζ) w -
            dInv (fun ζ ↦ phaseKernel (-ζ) z * r t₀ ζ * φ ζ * ν₁ t₀ z ζ) w)))
    (hint_comm2 : innerProd
      (dInv (fun k ↦ phaseKernel k z * starRingEnd ℂ (r t₀ k) * ν₁SharpNeg z k))
      (fun w ↦ phaseKernel w z * starRingEnd ℂ (r t₀ w) *
        dInv (fun ζ ↦ phaseKernel (-ζ) z * r t₀ ζ * φ ζ * ν₁ t₀ z ζ) w) =
      -innerProd (dbarInv (fun w ↦ phaseKernel (-w) z * r t₀ w *
        dInv (fun k ↦ phaseKernel k z * starRingEnd ℂ (r t₀ k) * ν₁SharpNeg z k) w))
        (fun ζ ↦ phaseKernel (-ζ) z * r t₀ ζ * φ ζ * ν₁ t₀ z ζ))
    (hint_sub_comm : Integrable (fun w : ℂ ↦
      starRingEnd ℂ (dInv
        (fun k ↦ phaseKernel k z * starRingEnd ℂ (r t₀ k) * ν₁SharpNeg z k) w) *
      (phaseKernel w z * starRingEnd ℂ (r t₀ w) *
        (φ w * dInv (fun ζ ↦ phaseKernel (-ζ) z * r t₀ ζ * ν₁ t₀ z ζ) w))) volume)
    (hint_sub_comm2 : Integrable (fun w : ℂ ↦
      starRingEnd ℂ (dInv
        (fun k ↦ phaseKernel k z * starRingEnd ℂ (r t₀ k) * ν₁SharpNeg z k) w) *
      (phaseKernel w z * starRingEnd ℂ (r t₀ w) *
        dInv (fun ζ ↦ phaseKernel (-ζ) z * r t₀ ζ * φ ζ * ν₁ t₀ z ζ) w)) volume)
    (hint_sub_res : Integrable (fun k : ℂ ↦
      starRingEnd ℂ (phaseKernel k z * starRingEnd ℂ (r t₀ k) * ν₁SharpNeg z k) *
        ν₁Dot z k) volume)
    (hint_sub_res2 : Integrable (fun k : ℂ ↦
      starRingEnd ℂ (scatteringOpAdj (r t₀) z
        (fun w ↦ phaseKernel w z * starRingEnd ℂ (r t₀ w) * ν₁SharpNeg z w) k) *
        ν₁Dot z k) volume)
    (hint_sub_dot : Integrable (fun k : ℂ ↦
      starRingEnd ℂ (phaseKernel k z * starRingEnd ℂ (r t₀ k) * ν₁SharpNeg z k) *
        scatteringOp (r t₀) z (ν₁Dot z) k) volume)
    (hint1 : Integrable (fun k : ℂ ↦
      ν₂SharpNeg z k *
        (φ k * phaseKernel k z * starRingEnd ℂ (r t₀ k) * starRingEnd ℂ (ν₂ z k))) volume)
    (hint2 : Integrable (fun k : ℂ ↦
      starRingEnd ℂ (ν₁SharpNeg z k) *
        (φ k * phaseKernel (-k) z * r t₀ k * ν₁ t₀ z k)) volume)
    (hint3 : Integrable (fun k : ℂ ↦ φ k * phaseKernel (-k) z * r t₀ k * ν₁ t₀ z k) volume) :
    HasDerivAt (fun t : ℝ ↦ inverseScatteringTransform (r t) (ν₁ t) z)
      ((2 * Complex.I / (Real.pi : ℂ)) *
        ∫ k : ℂ, φ k * etaKernel (r t₀) (ν₁ t₀) ν₂ ν₁SharpNeg ν₂SharpNeg z k) t₀ := by
  have hbase := hasDerivAt_inverseScatteringTransform_evolved hφ_real hr_eq hs hmeas hint₀
    hint_term1 hint_term2 hbound hint_bound hν₁_deriv
  let ρ : ℂ → ℂ := fun k ↦ phaseKernel k z * starRingEnd ℂ (r t₀ k) * ν₁SharpNeg z k
  obtain ⟨hline1, _, _⟩ := resolvent_intertwine_dual hνSharp
  have hdot_pair : innerProd (fun k : ℂ ↦ phaseKernel k z * starRingEnd ℂ (r t₀ k)) (ν₁Dot z) =
      (Complex.I / 4) * innerProd (dInv ρ)
        (fun k ↦ phaseKernel k z * starRingEnd ℂ (r t₀ k) * φ k *
          dInv (fun ζ ↦ phaseKernel (-ζ) z * r t₀ ζ * ν₁ t₀ z ζ) k) +
      (Complex.I / 4) * innerProd
        (dbarInv (fun w ↦ phaseKernel (-w) z * r t₀ w * dInv ρ w))
        (fun k ↦ phaseKernel (-k) z * r t₀ k * φ k * ν₁ t₀ z k) := by
    have h1 : innerProd (fun k : ℂ ↦ phaseKernel k z * starRingEnd ℂ (r t₀ k)) (ν₁Dot z) =
        innerProd (fun k : ℂ ↦ ρ k - scatteringOpAdj (r t₀) z ρ k) (ν₁Dot z) := by
      simp only [innerProd]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
      have hk := hline1 k
      dsimp only [ρ] at hk ⊢
      rw [hk]
    have h2 : innerProd (fun k : ℂ ↦ ρ k - scatteringOpAdj (r t₀) z ρ k) (ν₁Dot z) =
        innerProd ρ (ν₁Dot z) - innerProd (scatteringOpAdj (r t₀) z ρ) (ν₁Dot z) := by
      simp only [innerProd]
      have hrew : (fun k : ℂ ↦ starRingEnd ℂ (ρ k - scatteringOpAdj (r t₀) z ρ k) * ν₁Dot z k) =
          fun k : ℂ ↦ starRingEnd ℂ (ρ k) * ν₁Dot z k -
            starRingEnd ℂ (scatteringOpAdj (r t₀) z ρ k) * ν₁Dot z k := by
        funext k; simp only [map_sub]; ring
      rw [hrew, integral_sub hint_sub_res hint_sub_res2]
      ring
    have h3 : innerProd ρ (ν₁Dot z) - innerProd ρ (scatteringOp (r t₀) z (ν₁Dot z)) =
        innerProd ρ (fun k ↦ ν₁Dot z k - scatteringOp (r t₀) z (ν₁Dot z) k) := by
      simp only [innerProd]
      have hrew :
          (fun k : ℂ ↦ starRingEnd ℂ (ρ k) * (ν₁Dot z k - scatteringOp (r t₀) z (ν₁Dot z) k)) =
          fun k : ℂ ↦ starRingEnd ℂ (ρ k) * ν₁Dot z k -
            starRingEnd ℂ (ρ k) * scatteringOp (r t₀) z (ν₁Dot z) k := by
        funext k; ring
      rw [hrew, integral_sub hint_sub_res hint_sub_dot]
      ring
    have h4 : innerProd ρ (fun k : ℂ ↦ ν₁Dot z k - scatteringOp (r t₀) z (ν₁Dot z) k) =
        -(Complex.I / 4) * innerProd ρ (dbarInv (fun w ↦
          phaseKernel w z * starRingEnd ℂ (r t₀ w) *
            (φ w * dInv (fun ζ ↦ phaseKernel (-ζ) z * r t₀ ζ * ν₁ t₀ z ζ) w -
              dInv (fun ζ ↦ phaseKernel (-ζ) z * r t₀ ζ * φ ζ * ν₁ t₀ z ζ) w))) := by
      simp only [innerProd]
      have hrew : (fun k : ℂ ↦
            starRingEnd ℂ (ρ k) * (ν₁Dot z k - scatteringOp (r t₀) z (ν₁Dot z) k)) =
          fun k : ℂ ↦ -(Complex.I / 4) * (starRingEnd ℂ (ρ k) * dbarInv (fun w ↦
            phaseKernel w z * starRingEnd ℂ (r t₀ w) *
              (φ w * dInv (fun ζ ↦ phaseKernel (-ζ) z * r t₀ ζ * ν₁ t₀ z ζ) w -
                dInv (fun ζ ↦ phaseKernel (-ζ) z * r t₀ ζ * φ ζ * ν₁ t₀ z ζ) w)) k) := by
        funext k
        rw [hdot_res k]
        ring
      rw [hrew, integral_const_mul]
      ring
    have h5 : innerProd (dInv ρ)
        (fun w ↦ phaseKernel w z * starRingEnd ℂ (r t₀ w) *
          (φ w * dInv (fun ζ ↦ phaseKernel (-ζ) z * r t₀ ζ * ν₁ t₀ z ζ) w -
            dInv (fun ζ ↦ phaseKernel (-ζ) z * r t₀ ζ * φ ζ * ν₁ t₀ z ζ) w)) =
        innerProd (dInv ρ)
          (fun w ↦ phaseKernel w z * starRingEnd ℂ (r t₀ w) * φ w *
            dInv (fun ζ ↦ phaseKernel (-ζ) z * r t₀ ζ * ν₁ t₀ z ζ) w) -
        innerProd (dInv ρ)
          (fun w ↦ phaseKernel w z * starRingEnd ℂ (r t₀ w) *
            dInv (fun ζ ↦ phaseKernel (-ζ) z * r t₀ ζ * φ ζ * ν₁ t₀ z ζ) w) := by
      simp only [innerProd]
      have hrew : (fun w : ℂ ↦ starRingEnd ℂ (dInv ρ w) *
          (phaseKernel w z * starRingEnd ℂ (r t₀ w) *
            (φ w * dInv (fun ζ ↦ phaseKernel (-ζ) z * r t₀ ζ * ν₁ t₀ z ζ) w -
              dInv (fun ζ ↦ phaseKernel (-ζ) z * r t₀ ζ * φ ζ * ν₁ t₀ z ζ) w))) =
          fun w : ℂ ↦
            starRingEnd ℂ (dInv ρ w) * (phaseKernel w z * starRingEnd ℂ (r t₀ w) *
              (φ w * dInv (fun ζ ↦ phaseKernel (-ζ) z * r t₀ ζ * ν₁ t₀ z ζ) w)) -
            starRingEnd ℂ (dInv ρ w) * (phaseKernel w z * starRingEnd ℂ (r t₀ w) *
              dInv (fun ζ ↦ phaseKernel (-ζ) z * r t₀ ζ * φ ζ * ν₁ t₀ z ζ) w) := by
        funext w; ring
      rw [hrew, integral_sub hint_sub_comm hint_sub_comm2, mul_sub]
      dsimp only [ρ]
      simp only [mul_assoc]
    rw [h1, h2, hint_adj, h3, h4, hint_comm1, h5, hint_comm2]
    ring
  have htot :
      Complex.I * innerProd
          (fun k : ℂ ↦ phaseKernel k z * φ k * starRingEnd ℂ (r t₀ k)) (ν₁ t₀ z) +
        innerProd (fun k : ℂ ↦ phaseKernel k z * starRingEnd ℂ (r t₀ k)) (ν₁Dot z) =
      (2 * Complex.I / (Real.pi : ℂ)) *
        ∫ k : ℂ, φ k * etaKernel (r t₀) (ν₁ t₀) ν₂ ν₁SharpNeg ν₂SharpNeg z k := by
    rw [hdot_pair]
    have h12 := how_ut_moves_eq_the_way_u_moves hφ_real hν hνSharp hint2 hint3
    dsimp only [ρ] at h12 ⊢
    linear_combination h12 + evolution_innerProd_eq_integral _ _ _ _ _ _ _ hint1 hint2
  rwa [htot] at hbase

end

end Papers.arxiv_2511_20579
