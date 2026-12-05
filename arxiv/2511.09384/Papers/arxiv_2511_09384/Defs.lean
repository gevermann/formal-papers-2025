module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx, "Enabling
   Smart Radio Environments in the Frequency Domain With Movable Signals", arXiv:2511.09384
   (v2), https://arxiv.org/abs/2511.09384. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Diagonal

/-!
# Frequency-Domain Smart Radio Environments: System Models and Definitions

Canonical definitions and basic properties for frequency-domain smart radio environments (SREs)
enabled by movable signals and fixed intelligent surfaces (FISs), covering:
- the two-ray multipath channel model (Section I),
- uniform linear array (ULA) geometry, line-of-sight (LoS) MISO channel vectors, uniform and
  equal-gain precoders, steering vectors, radiation patterns, and received power (Section II),
- non-line-of-sight (NLoS) FIS-aided SISO channels, diagonal phase-shift matrices, spectral norm
  bounds, and received power (Section III).

## Main declarations

- `Papers.arxiv_2511_09384.twoRayChannel`: two-ray LoS + NLoS channel response.
- `Papers.arxiv_2511_09384.ulaElementPos`: ULA element coordinate $x_n = (n - (N+1)/2) d_A$.
- `Papers.arxiv_2511_09384.losChannelVec`: far-field LoS channel vector
  $\mathbf{h}(\lambda,\theta)$.
- `Papers.arxiv_2511_09384.rowColInner`: bilinear row-column pairing $\mathbf{h}\mathbf{w}$.
- `Papers.arxiv_2511_09384.losReceivedPower`: LoS MISO received power
  $P_T |\mathbf{h}\mathbf{w}|^2$.
- `Papers.arxiv_2511_09384.uniformPrecoder`: fixed uniform precoder $\mathbf{1}/\sqrt{N}$.
- `Papers.arxiv_2511_09384.fisPhaseMatrix`: diagonal phase-shift matrix
  $\boldsymbol{\Theta}$.
- `Papers.arxiv_2511_09384.nlosChannel`: FIS-aided NLoS channel
  $\mathbf{h}_R \boldsymbol{\Theta} \mathbf{h}_T - \mathbf{h}_R \mathbf{h}_T$.
- `Papers.arxiv_2511_09384.nlosReceivedPower`: NLoS SISO received power $P_T |h|^2$.

## Source correspondence

- Source: `arXiv:2511.09384v2` (`main.tex`), Sections I, II-A,
  II-B, II-C, III-A, and III-B (Eqs. (1)–(5) and (17)–(20)).
-/

public section

namespace Papers.arxiv_2511_09384

open scoped Matrix

/-! ### Section I: Two-Ray Multipath Channel Model -/

/-- Two-ray multipath channel response combining a line-of-sight (LoS) path with path gain
`α_rt` and distance `d_rt` and a reflected non-line-of-sight (NLoS) path with path gain
`α_rot`, reflection coefficient `Γ`, and distances `d_ro`, `d_ot` at carrier frequency `f`
and speed of light `c`. -/
noncomputable def twoRayChannel (α_rt α_rot Γ : ℂ) (c f d_rt d_ro d_ot : ℝ) : ℂ :=
  α_rt * Complex.exp (-Complex.I * (2 * Real.pi * (f * d_rt / c))) +
    α_rot * Complex.exp (-Complex.I * (2 * Real.pi * (f * d_ro / c))) * Γ *
      Complex.exp (-Complex.I * (2 * Real.pi * (f * d_ot / c)))

lemma twoRayChannel_def (α_rt α_rot Γ : ℂ) (c f d_rt d_ro d_ot : ℝ) :
    twoRayChannel α_rt α_rot Γ c f d_rt d_ro d_ot =
      α_rt * Complex.exp (-Complex.I * (2 * Real.pi * (f * d_rt / c))) +
        α_rot * Complex.exp (-Complex.I * (2 * Real.pi * (f * d_ro / c))) * Γ *
          Complex.exp (-Complex.I * (2 * Real.pi * (f * d_ot / c))) := by
  rfl

/-- The two-ray channel depends on the reflected path distances only through their sum
`d_ro + d_ot`. -/
theorem twoRayChannel_eq_add_dist (α_rt α_rot Γ : ℂ) (c f d_rt d_ro d_ot : ℝ) :
    twoRayChannel α_rt α_rot Γ c f d_rt d_ro d_ot =
      α_rt * Complex.exp (-Complex.I * (2 * Real.pi * (f * d_rt / c))) +
        α_rot * Γ * Complex.exp (-Complex.I * (2 * Real.pi * (f * (d_ro + d_ot) / c))) := by
  rw [twoRayChannel_def]
  congr 1
  calc
    α_rot * Complex.exp (-Complex.I * (2 * Real.pi * (f * d_ro / c))) * Γ *
        Complex.exp (-Complex.I * (2 * Real.pi * (f * d_ot / c)))
      = α_rot * Γ * (Complex.exp (-Complex.I * (2 * Real.pi * (f * d_ro / c))) *
          Complex.exp (-Complex.I * (2 * Real.pi * (f * d_ot / c)))) := by ring
    _ = α_rot * Γ * Complex.exp (-Complex.I * (2 * Real.pi * (f * (d_ro + d_ot) / c))) := by
          rw [← Complex.exp_add]
          congr 2
          ring

/-- Triangle inequality upper bound on the two-ray channel magnitude. -/
theorem norm_twoRayChannel_le (α_rt α_rot Γ : ℂ) (c f d_rt d_ro d_ot : ℝ) :
    ‖twoRayChannel α_rt α_rot Γ c f d_rt d_ro d_ot‖ ≤ ‖α_rt‖ + ‖α_rot‖ * ‖Γ‖ := by
  rw [twoRayChannel_eq_add_dist]
  have h1 : ‖α_rt * Complex.exp (-Complex.I * (2 * Real.pi * (f * d_rt / c)))‖ = ‖α_rt‖ := by
    have harg : -Complex.I * (2 * Real.pi * (f * d_rt / c)) =
        ↑(-(2 * Real.pi * (f * d_rt / c))) * Complex.I := by push_cast; ring
    rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one]
  have h2 :
      ‖α_rot * Γ * Complex.exp (-Complex.I * (2 * Real.pi * (f * (d_ro + d_ot) / c)))‖ =
        ‖α_rot‖ * ‖Γ‖ := by
    have harg : -Complex.I * (2 * Real.pi * (f * (d_ro + d_ot) / c)) =
        ↑(-(2 * Real.pi * (f * (d_ro + d_ot) / c))) * Complex.I := by push_cast; ring
    rw [norm_mul, norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one]
  calc
    ‖α_rt * Complex.exp (-Complex.I * (2 * Real.pi * (f * d_rt / c))) +
        α_rot * Γ * Complex.exp (-Complex.I * (2 * Real.pi * (f * (d_ro + d_ot) / c)))‖
      ≤ ‖α_rt * Complex.exp (-Complex.I * (2 * Real.pi * (f * d_rt / c)))‖ +
          ‖α_rot * Γ * Complex.exp (-Complex.I * (2 * Real.pi * (f * (d_ro + d_ot) / c)))‖ :=
        norm_add_le _ _
    _ = ‖α_rt‖ + ‖α_rot‖ * ‖Γ‖ := by rw [h1, h2]

/-! ### Section II: LoS MISO System Model -/

/-- Coordinate along the $x$-axis of the `n`-th element (0-indexed `n : Fin N`, corresponding
to $1$-indexed $n+1 \in \{1, \dots, N\}$) of an `N`-element uniform linear array (ULA) centered
at the origin with inter-element spacing `d_A`. -/
noncomputable def ulaElementPos (N : ℕ) (d_A : ℝ) (n : Fin N) : ℝ :=
  ((n.1 + 1 : ℝ) - ((N : ℝ) + 1) / 2) * d_A

lemma ulaElementPos_def (N : ℕ) (d_A : ℝ) (n : Fin N) :
    ulaElementPos N d_A n = ((n.1 + 1 : ℝ) - ((N : ℝ) + 1) / 2) * d_A := by
  rfl

/-- Symmetric elements of the centered ULA have opposite $x$-coordinates. -/
theorem ulaElementPos_rev (N : ℕ) (d_A : ℝ) (n : Fin N) :
    ulaElementPos N d_A n.rev = -ulaElementPos N d_A n := by
  simp only [ulaElementPos_def, Fin.val_rev]
  have hcast : ((N - (n.1 + 1) : ℕ) : ℝ) = (N : ℝ) - ((n.1 : ℝ) + 1) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hcast]
  ring

/-- The centered ULA element positions sum to zero. -/
theorem sum_ulaElementPos_eq_zero (N : ℕ) (d_A : ℝ) :
    ∑ n : Fin N, ulaElementPos N d_A n = 0 := by
  have hrev :
      ∑ n : Fin N, ulaElementPos N d_A n = ∑ n : Fin N, ulaElementPos N d_A n.rev := by
    exact (Equiv.sum_comp Fin.revPerm (fun n : Fin N ↦ ulaElementPos N d_A n)).symm
  have hneg :
      ∑ n : Fin N, ulaElementPos N d_A n.rev = -∑ n : Fin N, ulaElementPos N d_A n := by
    simp [ulaElementPos_rev, Finset.sum_neg_distrib]
  linarith

/-- Far-field distance `d_n = d - x_n sin(θ)` between the `n`-th ULA element and a receiver
at center distance `d` and direction `θ` from the array normal. -/
noncomputable def losDistance (N : ℕ) (d_A d θ : ℝ) (n : Fin N) : ℝ :=
  d - ulaElementPos N d_A n * Real.sin θ

lemma losDistance_def (N : ℕ) (d_A d θ : ℝ) (n : Fin N) :
    losDistance N d_A d θ n = d - ulaElementPos N d_A n * Real.sin θ := by
  rfl

/-- Far-field LoS channel vector $\mathbf{h} \in \mathbb{C}^N$ at wavelength `lam` and angle
`θ`, with $n$-th entry $\exp(-j \frac{2\pi}{\lambda} d_n)$. -/
noncomputable def losChannelVec (N : ℕ) (d_A d θ lam : ℝ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun n : Fin N ↦
    Complex.exp (-Complex.I * (2 * Real.pi / lam * losDistance N d_A d θ n))

@[simp]
lemma losChannelVec_apply (N : ℕ) (d_A d θ lam : ℝ) (n : Fin N) :
    (losChannelVec N d_A d θ lam).ofLp n =
      Complex.exp (-Complex.I * (2 * Real.pi / lam * losDistance N d_A d θ n)) := by
  rfl

/-- Far-field LoS channel vector parameterized by carrier frequency `f` and speed of light `c`
via $\lambda = c / f$. -/
noncomputable def losChannelVecOfFreq (N : ℕ) (d_A d θ c f : ℝ) : EuclideanSpace ℂ (Fin N) :=
  losChannelVec N d_A d θ (c / f)

lemma losChannelVecOfFreq_def (N : ℕ) (d_A d θ c f : ℝ) :
    losChannelVecOfFreq N d_A d θ c f = losChannelVec N d_A d θ (c / f) := by
  rfl

/-- Every entry of the LoS channel vector has unit modulus. -/
theorem norm_losChannelVec_apply (N : ℕ) (d_A d θ lam : ℝ) (n : Fin N) :
    ‖(losChannelVec N d_A d θ lam).ofLp n‖ = 1 := by
  rw [losChannelVec_apply]
  have harg : -Complex.I * (2 * Real.pi / lam * losDistance N d_A d θ n) =
      ↑(-(2 * Real.pi / lam * losDistance N d_A d θ n)) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Squared $\ell_2$-norm of the $N$-element LoS channel vector equals $N$. -/
@[simp]
theorem norm_sq_losChannelVec (N : ℕ) (d_A d θ lam : ℝ) :
    ‖losChannelVec N d_A d θ lam‖ ^ 2 = (N : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  have hentry (n : Fin N) : ‖(losChannelVec N d_A d θ lam).ofLp n‖ ^ 2 = 1 := by
    rw [norm_losChannelVec_apply, one_pow]
  simp only [hentry, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Unconjugated bilinear row-column pairing $\mathbf{h}\mathbf{w} = \sum_{n=1}^N h_n w_n$
for a row channel vector `h` and column precoder `w`. -/
noncomputable def rowColInner {N : ℕ} (h w : EuclideanSpace ℂ (Fin N)) : ℂ :=
  ∑ n : Fin N, h.ofLp n * w.ofLp n

lemma rowColInner_def {N : ℕ} (h w : EuclideanSpace ℂ (Fin N)) :
    rowColInner h w = ∑ n : Fin N, h.ofLp n * w.ofLp n := by
  rfl

/-- Cauchy-Schwarz inequality $|\mathbf{h}\mathbf{w}| \le \|\mathbf{h}\| \|\mathbf{w}\|$
for the bilinear row-column product. -/
theorem norm_rowColInner_le {N : ℕ} (h w : EuclideanSpace ℂ (Fin N)) :
    ‖rowColInner h w‖ ≤ ‖h‖ * ‖w‖ := by
  let hConj : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 fun n ↦ star (h.ofLp n)
  have hinner : inner ℂ hConj w = rowColInner h w := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, rowColInner_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [hConj, mul_comm]
  have hnorm : ‖hConj‖ = ‖h‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp [hConj]
  rw [← hinner, ← hnorm]
  exact norm_inner_le_norm hConj w

/-- LoS MISO received signal $y = \mathbf{h}\mathbf{w}s + n$. -/
noncomputable def losReceivedSignal {N : ℕ} (h w : EuclideanSpace ℂ (Fin N))
    (s noise : ℂ) : ℂ :=
  rowColInner h w * s + noise

lemma losReceivedSignal_def {N : ℕ} (h w : EuclideanSpace ℂ (Fin N)) (s noise : ℂ) :
    losReceivedSignal h w s noise = rowColInner h w * s + noise := by
  rfl

/-- LoS MISO received signal power $P_R = P_T |\mathbf{h}\mathbf{w}|^2$. -/
noncomputable def losReceivedPower {N : ℕ} (P_T : ℝ) (h w : EuclideanSpace ℂ (Fin N)) : ℝ :=
  P_T * ‖rowColInner h w‖ ^ 2

lemma losReceivedPower_def {N : ℕ} (P_T : ℝ) (h w : EuclideanSpace ℂ (Fin N)) :
    losReceivedPower P_T h w = P_T * ‖rowColInner h w‖ ^ 2 := by
  rfl

/-- Fixed uniform precoder $\mathbf{w} = \mathbf{1}/\sqrt{N}$. -/
noncomputable def uniformPrecoder (N : ℕ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun _ : Fin N ↦ (1 : ℂ) / (Real.sqrt N : ℂ)

@[simp]
lemma uniformPrecoder_apply (N : ℕ) (n : Fin N) :
    (uniformPrecoder N).ofLp n = (1 : ℂ) / (Real.sqrt N : ℂ) := by
  rfl

/-- The uniform precoder has unit $\ell_2$-norm whenever $N > 0$. -/
theorem norm_sq_uniformPrecoder {N : ℕ} (hN : 0 < N) :
    ‖uniformPrecoder N‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hentry (n : Fin N) : ‖(uniformPrecoder N).ofLp n‖ ^ 2 = ((N : ℝ))⁻¹ := by
    rw [uniformPrecoder_apply, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  simp only [hentry, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  exact mul_inv_cancel₀ hN'

/-- Continuous equal-gain transmission (EGT) precoder
$[\mathbf{w}^\star]_n = e^{-j \arg([\mathbf{h}]_n)} / \sqrt{N}$. -/
noncomputable def losEgtPrecoder {N : ℕ} (h : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun n : Fin N ↦
    Complex.exp (-Complex.I * (Complex.arg (h.ofLp n) : ℂ)) / (Real.sqrt N : ℂ)

@[simp]
lemma losEgtPrecoder_apply {N : ℕ} (h : EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    (losEgtPrecoder h).ofLp n =
      Complex.exp (-Complex.I * (Complex.arg (h.ofLp n) : ℂ)) / (Real.sqrt N : ℂ) := by
  rfl

/-- Continuous EGT precoder has unit $\ell_2$-norm whenever $N > 0$. -/
theorem norm_sq_losEgtPrecoder {N : ℕ} (hN : 0 < N) (h : EuclideanSpace ℂ (Fin N)) :
    ‖losEgtPrecoder h‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hentry (n : Fin N) : ‖(losEgtPrecoder h).ofLp n‖ ^ 2 = ((N : ℝ))⁻¹ := by
    rw [losEgtPrecoder_apply, norm_div]
    have harg : -Complex.I * (Complex.arg (h.ofLp n) : ℂ) =
        ↑(-Complex.arg (h.ofLp n)) * Complex.I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  simp only [hentry, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  exact mul_inv_cancel₀ hN'

/-- Array steering vector $\mathbf{a}(\theta)$ with $n$-th entry
$e^{j \frac{2\pi}{\lambda} n d_A \sin(\theta)} / \sqrt{N}$ (0-indexed $n \in \{0, \dots, N-1\}$). -/
noncomputable def ulaSteeringVec (N : ℕ) (d_A θ lam : ℝ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun n : Fin N ↦
    Complex.exp (Complex.I * (2 * Real.pi / lam * (n.1 : ℝ) * d_A * Real.sin θ)) /
      (Real.sqrt N : ℂ)

@[simp]
lemma ulaSteeringVec_apply (N : ℕ) (d_A θ lam : ℝ) (n : Fin N) :
    (ulaSteeringVec N d_A θ lam).ofLp n =
      Complex.exp (Complex.I * (2 * Real.pi / lam * (n.1 : ℝ) * d_A * Real.sin θ)) /
        (Real.sqrt N : ℂ) := by
  rfl

/-- LoS radiation pattern $R(\theta) = |\mathbf{a}(\theta)\mathbf{w}|^2$ with
$\mathbf{w} = \mathbf{1}/\sqrt{N}$. -/
noncomputable def losRadiationPattern (N : ℕ) (d_A θ lam : ℝ) : ℝ :=
  ‖rowColInner (ulaSteeringVec N d_A θ lam) (uniformPrecoder N)‖ ^ 2

lemma losRadiationPattern_def (N : ℕ) (d_A θ lam : ℝ) :
    losRadiationPattern N d_A θ lam =
      ‖rowColInner (ulaSteeringVec N d_A θ lam) (uniformPrecoder N)‖ ^ 2 := by
  rfl

/-- At broadside ($\theta = 0$), the LoS radiation pattern equals $1$ for every
wavelength $\lambda$ and $N > 0$. -/
theorem losRadiationPattern_zero {N : ℕ} (hN : 0 < N) (d_A lam : ℝ) :
    losRadiationPattern N d_A 0 lam = 1 := by
  rw [losRadiationPattern_def, rowColInner_def]
  have hentry (n : Fin N) :
      (ulaSteeringVec N d_A 0 lam).ofLp n * (uniformPrecoder N).ofLp n = (1 : ℂ) / (N : ℂ) := by
    rw [ulaSteeringVec_apply, uniformPrecoder_apply, Real.sin_zero]
    have hzero : Complex.I * (2 * Real.pi / lam * (n.1 : ℝ) * d_A * (0 : ℝ)) = 0 := by
      push_cast
      ring
    have hsqrt : ((Real.sqrt N : ℂ) * (Real.sqrt N : ℂ)) = (N : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg N)
    rw [hzero, Complex.exp_zero, div_mul_div_comm, one_mul, hsqrt]
  simp only [hentry, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [mul_one_div_cancel hN', norm_one, one_pow]

/-! ### Section III: NLoS FIS-Aided System Model -/

/-- Diagonal phase-shift matrix
$\boldsymbol{\Theta} = \mathrm{diag}(e^{j\phi_1}, \dots, e^{j\phi_N})$
of an $N$-element reflecting surface. -/
noncomputable def fisPhaseMatrix (N : ℕ) (ϕ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun n ↦ Complex.exp (Complex.I * (ϕ n : ℂ))

lemma fisPhaseMatrix_def (N : ℕ) (ϕ : Fin N → ℝ) :
    fisPhaseMatrix N ϕ = Matrix.diagonal fun n ↦ Complex.exp (Complex.I * (ϕ n : ℂ)) := by
  rfl

@[simp]
lemma fisPhaseMatrix_apply_same (N : ℕ) (ϕ : Fin N → ℝ) (n : Fin N) :
    fisPhaseMatrix N ϕ n n = Complex.exp (Complex.I * (ϕ n : ℂ)) := by
  simp [fisPhaseMatrix_def]

@[simp]
lemma fisPhaseMatrix_apply_ne (N : ℕ) (ϕ : Fin N → ℝ) {i j : Fin N} (hij : i ≠ j) :
    fisPhaseMatrix N ϕ i j = 0 := by
  simp [fisPhaseMatrix_def, hij]

/-- Every diagonal phase-shift matrix is unitary:
$\boldsymbol{\Theta}^H \boldsymbol{\Theta} = I$. -/
theorem conjTranspose_mul_fisPhaseMatrix (N : ℕ) (ϕ : Fin N → ℝ) :
    (fisPhaseMatrix N ϕ)ᴴ * fisPhaseMatrix N ϕ = 1 := by
  ext i j
  rw [fisPhaseMatrix_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  simp only [Matrix.diagonal_apply, Pi.star_apply, Complex.star_def, ← Complex.exp_conj]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Matrix.one_apply_eq, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add]
    have hzero : -Complex.I * (ϕ i : ℂ) + Complex.I * (ϕ i : ℂ) = 0 := by ring
    rw [hzero, Complex.exp_zero]
  · simp [hij]

/-- Spectral norm (`Matrix.l2OpNorm`) of any diagonal phase-shift matrix is at most $1$. -/
theorem l2OpNorm_fisPhaseMatrix_le_one (N : ℕ) (ϕ : Fin N → ℝ) :
    Matrix.l2OpNorm (fisPhaseMatrix N ϕ) ≤ 1 :=
  Matrix.l2OpNorm_le_one_of_conjTranspose_mul_self (conjTranspose_mul_fisPhaseMatrix N ϕ)

/-- Spectral norm (`Matrix.l2OpNorm`) of any diagonal phase-shift matrix equals $1$ when $N > 0$. -/
theorem l2OpNorm_fisPhaseMatrix {N : ℕ} (hN : 0 < N) (ϕ : Fin N → ℝ) :
    Matrix.l2OpNorm (fisPhaseMatrix N ϕ) = 1 := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  refine le_antisymm (l2OpNorm_fisPhaseMatrix_le_one N ϕ) ?_
  have h0 := Matrix.norm_entry_le_l2OpNorm (fisPhaseMatrix N ϕ) ⟨0, hN⟩ ⟨0, hN⟩
  rw [fisPhaseMatrix_apply_same, Complex.norm_exp_I_mul_ofReal] at h0
  exact h0

/-- Far-field LoS channel vector $\mathbf{h}_R$ between the FIS and the receiver. -/
noncomputable def nlosRxChannelVec (N : ℕ) (d_A d_R θ_R lam : ℝ) : EuclideanSpace ℂ (Fin N) :=
  losChannelVec N d_A d_R θ_R lam

lemma nlosRxChannelVec_def (N : ℕ) (d_A d_R θ_R lam : ℝ) :
    nlosRxChannelVec N d_A d_R θ_R lam = losChannelVec N d_A d_R θ_R lam := by
  rfl

/-- Far-field LoS channel vector $\mathbf{h}_T$ between the transmitter and the FIS. -/
noncomputable def nlosTxChannelVec (N : ℕ) (d_A d_T θ_T lam : ℝ) : EuclideanSpace ℂ (Fin N) :=
  losChannelVec N d_A d_T θ_T lam

lemma nlosTxChannelVec_def (N : ℕ) (d_A d_T θ_T lam : ℝ) :
    nlosTxChannelVec N d_A d_T θ_T lam = losChannelVec N d_A d_T θ_T lam := by
  rfl

/-- NLoS FIS-aided SISO channel
$h = \mathbf{h}_R \boldsymbol{\Theta} \mathbf{h}_T - \mathbf{h}_R \mathbf{h}_T$
accounting for the structural specular reflection $-\mathbf{h}_R \mathbf{h}_T$. -/
noncomputable def nlosChannel {N : ℕ} (h_R h_T : EuclideanSpace ℂ (Fin N))
    (Θ : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  (∑ i : Fin N, ∑ j : Fin N, h_R.ofLp i * Θ i j * h_T.ofLp j) - rowColInner h_R h_T

lemma nlosChannel_def {N : ℕ} (h_R h_T : EuclideanSpace ℂ (Fin N))
    (Θ : Matrix (Fin N) (Fin N) ℂ) :
    nlosChannel h_R h_T Θ =
      (∑ i : Fin N, ∑ j : Fin N, h_R.ofLp i * Θ i j * h_T.ofLp j) - rowColInner h_R h_T := by
  rfl

/-- Simplification of the NLoS channel for a diagonal phase-shift matrix
$\boldsymbol{\Theta} = \mathrm{diag}(e^{j\phi_1}, \dots, e^{j\phi_N})$. -/
theorem nlosChannel_fisPhaseMatrix {N : ℕ} (h_R h_T : EuclideanSpace ℂ (Fin N))
    (ϕ : Fin N → ℝ) :
    nlosChannel h_R h_T (fisPhaseMatrix N ϕ) =
      (∑ n : Fin N, h_R.ofLp n * Complex.exp (Complex.I * (ϕ n : ℂ)) * h_T.ofLp n) -
        rowColInner h_R h_T := by
  rw [nlosChannel_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [fisPhaseMatrix_apply_ne N ϕ hji.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Fixing $\boldsymbol{\Theta} = -\mathbf{I}$ yields $h = -2\mathbf{h}_R\mathbf{h}_T$. -/
theorem nlosChannel_neg_one {N : ℕ} (h_R h_T : EuclideanSpace ℂ (Fin N)) :
    nlosChannel h_R h_T (-1 : Matrix (Fin N) (Fin N) ℂ) = -2 * rowColInner h_R h_T := by
  rw [nlosChannel_def, rowColInner_def]
  have hsum :
      (∑ i : Fin N, ∑ j : Fin N, h_R.ofLp i * (-1 : Matrix (Fin N) (Fin N) ℂ) i j * h_T.ofLp j) =
        -∑ i : Fin N, h_R.ofLp i * h_T.ofLp i := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Matrix.one_apply_ne hji.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hsum]
  ring

/-- NLoS FIS-aided received signal power
$P_R = P_T |\mathbf{h}_R \boldsymbol{\Theta} \mathbf{h}_T - \mathbf{h}_R \mathbf{h}_T|^2$. -/
noncomputable def nlosReceivedPower {N : ℕ} (P_T : ℝ) (h_R h_T : EuclideanSpace ℂ (Fin N))
    (Θ : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  P_T * ‖nlosChannel h_R h_T Θ‖ ^ 2

lemma nlosReceivedPower_def {N : ℕ} (P_T : ℝ) (h_R h_T : EuclideanSpace ℂ (Fin N))
    (Θ : Matrix (Fin N) (Fin N) ℂ) :
    nlosReceivedPower P_T h_R h_T Θ = P_T * ‖nlosChannel h_R h_T Θ‖ ^ 2 := by
  rfl

/-- NLoS radiation pattern $R(\theta_R) = |\mathbf{a}(\theta_R)\mathbf{a}(\theta_T)^T|^2$. -/
noncomputable def nlosRadiationPattern (N : ℕ) (d_A θ_R θ_T lam : ℝ) : ℝ :=
  ‖rowColInner (ulaSteeringVec N d_A θ_R lam) (ulaSteeringVec N d_A θ_T lam)‖ ^ 2

lemma nlosRadiationPattern_def (N : ℕ) (d_A θ_R θ_T lam : ℝ) :
    nlosRadiationPattern N d_A θ_R θ_T lam =
      ‖rowColInner (ulaSteeringVec N d_A θ_R lam) (ulaSteeringVec N d_A θ_T lam)‖ ^ 2 := by
  rfl

/-- In the specular reflection direction $\theta_R = -\theta_T$, the NLoS FIS radiation pattern
achieves its peak value $1$ at every wavelength $\lambda$ when $N > 0$. -/
theorem nlosRadiationPattern_neg {N : ℕ} (hN : 0 < N) (d_A θ_T lam : ℝ) :
    nlosRadiationPattern N d_A (-θ_T) θ_T lam = 1 := by
  rw [nlosRadiationPattern_def, rowColInner_def]
  have hentry (n : Fin N) :
      (ulaSteeringVec N d_A (-θ_T) lam).ofLp n * (ulaSteeringVec N d_A θ_T lam).ofLp n =
        (1 : ℂ) / (N : ℂ) := by
    rw [ulaSteeringVec_apply, ulaSteeringVec_apply, Real.sin_neg, div_mul_div_comm,
      ← Complex.exp_add]
    have hzero :
        Complex.I * (2 * Real.pi / lam * (n.1 : ℝ) * d_A * ↑(-Real.sin θ_T)) +
          Complex.I * (2 * Real.pi / lam * (n.1 : ℝ) * d_A * ↑(Real.sin θ_T)) = 0 := by
      push_cast
      ring
    have hsqrt : ((Real.sqrt N : ℂ) * (Real.sqrt N : ℂ)) = (N : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg N)
    rw [hzero, Complex.exp_zero, hsqrt]
  simp only [hentry, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [mul_one_div_cancel hN', norm_one, one_pow]

end Papers.arxiv_2511_09384
