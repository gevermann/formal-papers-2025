module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bora Bozkurt, Hasan Atalay Gunel, Mohaned
   Chraiti, Ibrahim Hokelek, Ali Gorcin, Ali Ghrayeb, "Theoretical and Experimental Assessment
   of Large Beam Codebook at mmWave Devices: How Much is Enough?", arXiv:2505.09162 (v1),
   https://arxiv.org/abs/2505.09162. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_09162.ULACoverage

/-!
# URA Angular Coverage of a Steering Vector (`arXiv:2505.09162v1`, Section III-B)

This module formalizes Section III-B of Bozkurt et al. (`arXiv:2505.09162v1`), including:

* The $N_1 \times N_2$ Uniform Rectangular Array (URA) manifold vector
  $\mathbf{a}(\theta_1, \theta_2) = \beta \mathbf{v}_1(\theta_1, \theta_2) \otimes
  \mathbf{v}_2(\theta_1, \theta_2)$ (Eqs. (27)–(29)), URA array gain
  $G(\mathbf{w}, \theta_1, \theta_2)$ (Eq. (30)), and maximum array gain $N_1 N_2 |\beta|^2$.
* The URA gain degradation ratio $D_{\theta_1, \theta_2}(\Delta_1, \Delta_2)$ (Eqs. (31)–(33))
  and its factorization into the product of 1D ULA/Dirichlet-kernel factors (Eqs. (34)–(35)).
* The coordinate bijection between direction cosines $(x, y) \in [-1, 1]^2$ and rotation angles
  $(\theta_x, \theta_y) \in [-\pi/2, \pi/2]^2$ via $(x, y) = (\sin\theta_x, \sin\theta_y)$
  (Eqs. (36)–(41)), together with the rotation-angle degradation ratio
  $\bar{D}_{\theta_x, \theta_y}(\Delta_x, \Delta_y)$ (Eqs. (40)–(45)).
* **Lemma 2** (`lemma2_ura_phase_coverage`): for $\gamma_{\mathrm{f}} > 1$, the unique root
  $\alpha^*_{\mathrm{URA}}(\gamma_{\mathrm{f}}) \in [0, \pi]$ of
  $\frac{\sin(\alpha)}{\alpha} = \frac{1}{\sqrt[4]{\gamma_{\mathrm{f}}}}$ guarantees
  $\prod_{i=1,2} \frac{1}{N_i} \frac{|\sin(N_i \bar{z}_i / 2)|}{|\sin(\bar{z}_i / 2)|} \ge
  \frac{1}{\sqrt{\gamma_{\mathrm{f}}}}$ (Eq. (46)) and
  $\bar{D}_{\theta_x, \theta_y}(\Delta_x, \Delta_y) \ge \frac{1}{\gamma_{\mathrm{f}}}$ whenever
  $\bar{z}_i \in [-\frac{2}{N_i}\alpha^*_{\mathrm{URA}}(\gamma_{\mathrm{f}}),
  \frac{2}{N_i}\alpha^*_{\mathrm{URA}}(\gamma_{\mathrm{f}})]$ for $i \in \{1, 2\}$.
* The 2D URA angular coverage bounds $[\mathrm{L}\Delta_x, \mathrm{U}\Delta_x] \times
  [\mathrm{L}\Delta_y, \mathrm{U}\Delta_y]$ (Eqs. (48)–(51)).
-/

@[expose] public section

namespace Papers.arxiv_2505_09162

open scoped BigOperators
open Complex Real Finset Set

/-! ## Section III-B: URA Array Manifold, Steering Vector, and Array Gain (Eqs. (27)–(30)) -/

/-- Horizontal directional phase progression $(n : \mathbb{R}) \frac{2\pi}{\lambda} d_1 u$ for
direction cosine $u$ at horizontal index $n$. -/
noncomputable def uraAxisPhase (d lam u : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * (2 * Real.pi / lam) * d * u

/-- Horizontal URA component vector $\mathbf{v}_1(\theta_1, \theta_2) \in \mathbb{C}^{N_1}$ with
direction cosine $\sin(\theta_2) \cos(\theta_1)$ (Eq. (28)). -/
noncomputable def uraHorizVec (N₁ : ℕ) (d₁ lam θ₁ θ₂ : ℝ) (n : Fin N₁) : ℂ :=
  Complex.exp (Complex.I * (uraAxisPhase d₁ lam (Real.sin θ₂ * Real.cos θ₁) n : ℂ))

/-- Vertical URA component vector $\mathbf{v}_2(\theta_1, \theta_2) \in \mathbb{C}^{N_2}$ with
direction cosine $\sin(\theta_2) \sin(\theta_1)$ (Eq. (29)). -/
noncomputable def uraVertVec (N₂ : ℕ) (d₂ lam θ₁ θ₂ : ℝ) (m : Fin N₂) : ℂ :=
  Complex.exp (Complex.I * (uraAxisPhase d₂ lam (Real.sin θ₂ * Real.sin θ₁) m : ℂ))

/-- The $N_1 \times N_2$ URA array manifold $\mathbf{a}(\theta_1, \theta_2) =
\beta \mathbf{v}_1(\theta_1, \theta_2) \otimes \mathbf{v}_2(\theta_1, \theta_2)$ (Eq. (27)). -/
noncomputable def uraManifoldVec (N₁ N₂ : ℕ) (β : ℂ) (d₁ d₂ lam θ₁ θ₂ : ℝ)
    (nm : Fin N₁ × Fin N₂) : ℂ :=
  β * uraHorizVec N₁ d₁ lam θ₁ θ₂ nm.1 * uraVertVec N₂ d₂ lam θ₁ θ₂ nm.2

/-- The $N_1 \times N_2$ URA analog steering vector $\mathbf{w}(\phi)$ normalized by
$1 / \sqrt{N_1 N_2}$ (Eq. (30)). -/
noncomputable def uraSteeringVec (N₁ N₂ : ℕ) (φ : Fin N₁ × Fin N₂ → ℝ)
    (nm : Fin N₁ × Fin N₂) : ℂ :=
  ((1 / Real.sqrt ((N₁ : ℝ) * (N₂ : ℝ)) : ℝ) : ℂ) * Complex.exp (-Complex.I * (φ nm : ℂ))

/-- Matched URA phase profile at azimuth-elevation angle pair $(\theta_1, \theta_2)$. -/
noncomputable def uraMatchedPhase (N₁ N₂ : ℕ) (d₁ d₂ lam θ₁ θ₂ : ℝ)
    (nm : Fin N₁ × Fin N₂) : ℝ :=
  uraAxisPhase d₁ lam (Real.sin θ₂ * Real.cos θ₁) nm.1 +
    uraAxisPhase d₂ lam (Real.sin θ₂ * Real.sin θ₁) nm.2

/-- The URA antenna array gain $G(\mathbf{w}, \theta_1, \theta_2)$ (Eq. (30)). -/
noncomputable def uraArrayGain (N₁ N₂ : ℕ) (β : ℂ) (d₁ d₂ lam : ℝ)
    (φ : Fin N₁ × Fin N₂ → ℝ) (θ₁ θ₂ : ℝ) : ℝ :=
  ‖∑ nm : Fin N₁ × Fin N₂, uraManifoldVec N₁ N₂ β d₁ d₂ lam θ₁ θ₂ nm *
      uraSteeringVec N₁ N₂ φ nm‖ ^ 2

/-- Expansion of the URA array gain matching the second equality of Eq. (30). -/
theorem uraArrayGain_eq {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (β : ℂ)
    (d₁ d₂ lam : ℝ) (φ : Fin N₁ × Fin N₂ → ℝ) (θ₁ θ₂ : ℝ) :
    uraArrayGain N₁ N₂ β d₁ d₂ lam φ θ₁ θ₂ =
      (‖β‖ ^ 2 / ((N₁ : ℝ) * (N₂ : ℝ))) *
        ‖∑ nm : Fin N₁ × Fin N₂,
          Complex.exp
            (Complex.I *
              ((uraMatchedPhase N₁ N₂ d₁ d₂ lam θ₁ θ₂ nm - φ nm : ℝ) : ℂ))‖ ^ 2 := by
  have hN1r : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr hN₁
  have hN2r : (0 : ℝ) < (N₂ : ℝ) := Nat.cast_pos.mpr hN₂
  have hNprod : (0 : ℝ) < (N₁ : ℝ) * (N₂ : ℝ) := mul_pos hN1r hN2r
  unfold uraArrayGain uraManifoldVec uraHorizVec uraVertVec uraSteeringVec uraMatchedPhase
  have hterm : ∀ nm : Fin N₁ × Fin N₂,
      β * Complex.exp (Complex.I * (uraAxisPhase d₁ lam (Real.sin θ₂ * Real.cos θ₁) nm.1 : ℂ)) *
        Complex.exp (Complex.I * (uraAxisPhase d₂ lam (Real.sin θ₂ * Real.sin θ₁) nm.2 : ℂ)) *
        (((1 / Real.sqrt ((N₁ : ℝ) * (N₂ : ℝ)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (φ nm : ℂ))) =
      (β * ((1 / Real.sqrt ((N₁ : ℝ) * (N₂ : ℝ)) : ℝ) : ℂ)) *
        Complex.exp
          (Complex.I *
            ((uraAxisPhase d₁ lam (Real.sin θ₂ * Real.cos θ₁) nm.1 +
                uraAxisPhase d₂ lam (Real.sin θ₂ * Real.sin θ₁) nm.2 - φ nm : ℝ) : ℂ)) := by
    intro nm
    have hexp :
        Complex.exp (Complex.I * (uraAxisPhase d₁ lam (Real.sin θ₂ * Real.cos θ₁) nm.1 : ℂ)) *
          Complex.exp (Complex.I * (uraAxisPhase d₂ lam (Real.sin θ₂ * Real.sin θ₁) nm.2 : ℂ)) *
          Complex.exp (-Complex.I * (φ nm : ℂ)) =
        Complex.exp
          (Complex.I *
            ((uraAxisPhase d₁ lam (Real.sin θ₂ * Real.cos θ₁) nm.1 +
                uraAxisPhase d₂ lam (Real.sin θ₂ * Real.sin θ₁) nm.2 - φ nm : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      β * Complex.exp (Complex.I * (uraAxisPhase d₁ lam (Real.sin θ₂ * Real.cos θ₁) nm.1 : ℂ)) *
          Complex.exp (Complex.I * (uraAxisPhase d₂ lam (Real.sin θ₂ * Real.sin θ₁) nm.2 : ℂ)) *
          (((1 / Real.sqrt ((N₁ : ℝ) * (N₂ : ℝ)) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (φ nm : ℂ)))
        = (β * ((1 / Real.sqrt ((N₁ : ℝ) * (N₂ : ℝ)) : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * (uraAxisPhase d₁ lam (Real.sin θ₂ * Real.cos θ₁) nm.1 : ℂ)) *
              Complex.exp (Complex.I * (uraAxisPhase d₂ lam (Real.sin θ₂ * Real.sin θ₁) nm.2 : ℂ)) *
              Complex.exp (-Complex.I * (φ nm : ℂ))) := by ring
      _ = (β * ((1 / Real.sqrt ((N₁ : ℝ) * (N₂ : ℝ)) : ℝ) : ℂ)) *
            Complex.exp
              (Complex.I *
                ((uraAxisPhase d₁ lam (Real.sin θ₂ * Real.cos θ₁) nm.1 +
                    uraAxisPhase d₂ lam (Real.sin θ₂ * Real.sin θ₁) nm.2 - φ nm : ℝ) : ℂ)) := by
            rw [hexp]
  simp_rw [hterm, ← Finset.mul_sum, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt ((N₁ : ℝ) * (N₂ : ℝ))),
    div_pow, one_pow, Real.sq_sqrt (le_of_lt hNprod)]
  ring

/-- Upper bound on the URA array gain: $G(\mathbf{w}, \theta_1, \theta_2) \le N_1 N_2 |\beta|^2$
(Section III-B, p. 4). -/
theorem uraArrayGain_le_max {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (β : ℂ)
    (d₁ d₂ lam : ℝ) (φ : Fin N₁ × Fin N₂ → ℝ) (θ₁ θ₂ : ℝ) :
    uraArrayGain N₁ N₂ β d₁ d₂ lam φ θ₁ θ₂ ≤ (N₁ : ℝ) * (N₂ : ℝ) * ‖β‖ ^ 2 := by
  have hN1r : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr hN₁
  have hN2r : (0 : ℝ) < (N₂ : ℝ) := Nat.cast_pos.mpr hN₂
  rw [uraArrayGain_eq hN₁ hN₂]
  have hsum :
      ‖∑ nm : Fin N₁ × Fin N₂,
        Complex.exp
          (Complex.I *
            ((uraMatchedPhase N₁ N₂ d₁ d₂ lam θ₁ θ₂ nm - φ nm : ℝ) : ℂ))‖ ≤
        (N₁ : ℝ) * (N₂ : ℝ) := by
    calc
      ‖∑ nm : Fin N₁ × Fin N₂,
          Complex.exp
            (Complex.I *
              ((uraMatchedPhase N₁ N₂ d₁ d₂ lam θ₁ θ₂ nm - φ nm : ℝ) : ℂ))‖
        ≤ ∑ nm : Fin N₁ × Fin N₂,
            ‖Complex.exp
              (Complex.I *
                ((uraMatchedPhase N₁ N₂ d₁ d₂ lam θ₁ θ₂ nm - φ nm : ℝ) : ℂ))‖ :=
          norm_sum_le _ _
      _ = ∑ _nm : Fin N₁ × Fin N₂, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun nm _ => ?_
          exact Complex.norm_exp_I_mul_ofReal _
      _ = (N₁ : ℝ) * (N₂ : ℝ) := by simp
  have hsq :
      ‖∑ nm : Fin N₁ × Fin N₂,
        Complex.exp
          (Complex.I *
            ((uraMatchedPhase N₁ N₂ d₁ d₂ lam θ₁ θ₂ nm - φ nm : ℝ) : ℂ))‖ ^ 2 ≤
        ((N₁ : ℝ) * (N₂ : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hsum 2
  calc
    (‖β‖ ^ 2 / ((N₁ : ℝ) * (N₂ : ℝ))) *
        ‖∑ nm : Fin N₁ × Fin N₂,
          Complex.exp
            (Complex.I *
              ((uraMatchedPhase N₁ N₂ d₁ d₂ lam θ₁ θ₂ nm - φ nm : ℝ) : ℂ))‖ ^ 2
      ≤ (‖β‖ ^ 2 / ((N₁ : ℝ) * (N₂ : ℝ))) * ((N₁ : ℝ) * (N₂ : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (N₁ : ℝ) * (N₂ : ℝ) * ‖β‖ ^ 2 := by
        field_simp [ne_of_gt hN1r, ne_of_gt hN2r]

/-- The matched URA steering phase profile achieves the maximum array gain $N_1 N_2 |\beta|^2$
(Section III-B, p. 4). -/
theorem uraArrayGain_matched {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (β : ℂ)
    (d₁ d₂ lam θ₁ θ₂ : ℝ) :
    uraArrayGain N₁ N₂ β d₁ d₂ lam (uraMatchedPhase N₁ N₂ d₁ d₂ lam θ₁ θ₂) θ₁ θ₂ =
      (N₁ : ℝ) * (N₂ : ℝ) * ‖β‖ ^ 2 := by
  have hN1r : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr hN₁
  have hN2r : (0 : ℝ) < (N₂ : ℝ) := Nat.cast_pos.mpr hN₂
  rw [uraArrayGain_eq hN₁ hN₂]
  simp only [sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Complex.norm_natCast]
  push_cast
  field_simp [ne_of_gt hN1r, ne_of_gt hN2r]

/-! ## Section III-B: URA Degradation Ratio and Factorization (Eqs. (31)–(35)) -/

/-- The normalized 2D URA array gain ratio
$\frac{1}{(N_1 N_2)^2} \left|\sum_{m=0}^{N_2-1} \sum_{n=0}^{N_1-1} e^{j m z_2} e^{j n z_1}\right|^2$
from Eq. (31). -/
noncomputable def uraGainRatio (N₁ N₂ : ℕ) (z₁ z₂ : ℝ) : ℝ :=
  (1 / ((N₁ : ℝ) * (N₂ : ℝ)) ^ 2) *
    ‖∑ m : Fin N₂, ∑ n : Fin N₁,
      Complex.exp (Complex.I * (((m : ℕ) : ℝ) * z₂ : ℂ)) *
        Complex.exp (Complex.I * (((n : ℕ) : ℝ) * z₁ : ℂ))‖ ^ 2

/-- Horizontal URA phase deviation $z_1$ between incident direction $(\theta_1 + \Delta_1,
\theta_2 + \Delta_2)$ and steered direction $(\theta_1, \theta_2)$ consistent with Eq. (28)
(the source displays in Eqs. (32)–(33) accidentally swap $\theta_1$ and $\theta_2$ relative to
Eqs. (28)–(29)). -/
noncomputable def uraAzElPhaseDev₁ (d₁ lam θ₁ θ₂ Δ₁ Δ₂ : ℝ) : ℝ :=
  (2 * Real.pi / lam) * d₁ *
    (Real.sin (θ₂ + Δ₂) * Real.cos (θ₁ + Δ₁) - Real.sin θ₂ * Real.cos θ₁)

/-- Vertical URA phase deviation $z_2$ between incident direction $(\theta_1 + \Delta_1,
\theta_2 + \Delta_2)$ and steered direction $(\theta_1, \theta_2)$ consistent with Eq. (29)
(the source displays in Eqs. (32)–(33) accidentally swap $\theta_1$ and $\theta_2$ relative to
Eqs. (28)–(29)). -/
noncomputable def uraAzElPhaseDev₂ (d₂ lam θ₁ θ₂ Δ₁ Δ₂ : ℝ) : ℝ :=
  (2 * Real.pi / lam) * d₂ *
    (Real.sin (θ₂ + Δ₂) * Real.sin (θ₁ + Δ₁) - Real.sin θ₂ * Real.sin θ₁)

/-- Exact derivation of Eq. (31) (`How_much_V7_subm.tex:417-423`): the ratio of the URA array gain
at $(\theta_1 + \Delta_1, \theta_2 + \Delta_2)$ under the matched steering vector
$\mathbf{w}_{\theta_1, \theta_2}$ to the maximum array gain $N_1 N_2 |\beta|^2$ equals
`uraGainRatio N₁ N₂ z₁ z₂`. -/
theorem uraArrayGain_matched_div_eq_uraGainRatio {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    {β : ℂ} (hβ : β ≠ 0) (d₁ d₂ lam θ₁ θ₂ Δ₁ Δ₂ : ℝ) :
    uraArrayGain N₁ N₂ β d₁ d₂ lam (uraMatchedPhase N₁ N₂ d₁ d₂ lam θ₁ θ₂)
        (θ₁ + Δ₁) (θ₂ + Δ₂) /
      uraArrayGain N₁ N₂ β d₁ d₂ lam (uraMatchedPhase N₁ N₂ d₁ d₂ lam θ₁ θ₂) θ₁ θ₂ =
      uraGainRatio N₁ N₂ (uraAzElPhaseDev₁ d₁ lam θ₁ θ₂ Δ₁ Δ₂)
        (uraAzElPhaseDev₂ d₂ lam θ₁ θ₂ Δ₁ Δ₂) := by
  have hN1r : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr hN₁
  have hN2r : (0 : ℝ) < (N₂ : ℝ) := Nat.cast_pos.mpr hN₂
  have hβnorm : (0 : ℝ) < ‖β‖ ^ 2 := by positivity
  rw [uraArrayGain_matched hN₁ hN₂, uraArrayGain_eq hN₁ hN₂]
  unfold uraGainRatio
  have hsum :
      (∑ nm : Fin N₁ × Fin N₂,
        Complex.exp (Complex.I * ((uraMatchedPhase N₁ N₂ d₁ d₂ lam (θ₁ + Δ₁) (θ₂ + Δ₂) nm -
          uraMatchedPhase N₁ N₂ d₁ d₂ lam θ₁ θ₂ nm : ℝ) : ℂ))) =
      ∑ m : Fin N₂, ∑ n : Fin N₁,
        Complex.exp (Complex.I * (((m : ℕ) : ℝ) * uraAzElPhaseDev₂ d₂ lam θ₁ θ₂ Δ₁ Δ₂ : ℂ)) *
          Complex.exp (Complex.I * (((n : ℕ) : ℝ) * uraAzElPhaseDev₁ d₁ lam θ₁ θ₂ Δ₁ Δ₂ : ℂ)) := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [← Complex.exp_add]
    congr 1
    unfold uraMatchedPhase uraAxisPhase uraAzElPhaseDev₁ uraAzElPhaseDev₂
    push_cast
    ring
  rw [hsum]
  set S := ‖∑ m : Fin N₂, ∑ n : Fin N₁,
    Complex.exp (Complex.I * (((m : ℕ) : ℝ) * uraAzElPhaseDev₂ d₂ lam θ₁ θ₂ Δ₁ Δ₂ : ℂ)) *
      Complex.exp (Complex.I * (((n : ℕ) : ℝ) * uraAzElPhaseDev₁ d₁ lam θ₁ θ₂ Δ₁ Δ₂ : ℂ))‖ ^ 2
  field_simp [ne_of_gt hN1r, ne_of_gt hN2r, ne_of_gt hβnorm]

/-- Product factorization of the 2D URA gain ratio into 1D ULA gain ratios (Eq. (34)):
$\mathrm{uraGainRatio}(N_1, N_2, z_1, z_2) =
  \mathrm{ulaGainRatio}(N_1, z_1) \cdot \mathrm{ulaGainRatio}(N_2, z_2)$. -/
theorem uraGainRatio_eq_mul (N₁ N₂ : ℕ) (z₁ z₂ : ℝ) :
    uraGainRatio N₁ N₂ z₁ z₂ = ulaGainRatio N₁ z₁ * ulaGainRatio N₂ z₂ := by
  unfold uraGainRatio
  rw [ulaGainRatio_def, ulaGainRatio_def]
  have hsum :
      (∑ m : Fin N₂, ∑ n : Fin N₁,
        Complex.exp (Complex.I * (((m : ℕ) : ℝ) * z₂ : ℂ)) *
          Complex.exp (Complex.I * (((n : ℕ) : ℝ) * z₁ : ℂ))) =
      (∑ m : Fin N₂, Complex.exp (Complex.I * (((m : ℕ) : ℝ) * z₂ : ℂ))) *
        (∑ n : Fin N₁, Complex.exp (Complex.I * (((n : ℕ) : ℝ) * z₁ : ℂ))) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
  rw [hsum, norm_mul, mul_pow]
  ring

/-- Second closed-form identity of Eq. (34): when $1 - \cos(z_1) \ne 0$ and $1 - \cos(z_2) \ne 0$,
$\mathrm{uraGainRatio}(N_1, N_2, z_1, z_2) =
  \frac{1}{(N_1 N_2)^2} \prod_{i=1}^2 \frac{1 - \cos(N_i z_i)}{1 - \cos(z_i)}$. -/
theorem uraGainRatio_eq_one_sub_cos_mul (N₁ N₂ : ℕ) {z₁ z₂ : ℝ}
    (hz₁ : 1 - Real.cos z₁ ≠ 0) (hz₂ : 1 - Real.cos z₂ ≠ 0) :
    uraGainRatio N₁ N₂ z₁ z₂ =
      (1 / ((N₁ : ℝ) * (N₂ : ℝ)) ^ 2) *
        (((1 - Real.cos ((N₁ : ℝ) * z₁)) / (1 - Real.cos z₁)) *
          ((1 - Real.cos ((N₂ : ℝ) * z₂)) / (1 - Real.cos z₂))) := by
  rw [uraGainRatio_eq_mul, ulaGainRatio_eq_one_sub_cos_div N₁ hz₁,
    ulaGainRatio_eq_one_sub_cos_div N₂ hz₂]
  ring

/-- Third closed-form identity of Eq. (34): when $\sin(z_1 / 2) \ne 0$ and $\sin(z_2 / 2) \ne 0$,
$\mathrm{uraGainRatio}(N_1, N_2, z_1, z_2) =
  \left(\prod_{i=1}^2 \frac{1}{N_i} \frac{\sin(N_i z_i / 2)}{\sin(z_i / 2)}\right)^2$. -/
theorem uraGainRatio_eq_sin_div_sin_mul_sq (N₁ N₂ : ℕ) {z₁ z₂ : ℝ}
    (hz₁ : Real.sin (z₁ / 2) ≠ 0) (hz₂ : Real.sin (z₂ / 2) ≠ 0) :
    uraGainRatio N₁ N₂ z₁ z₂ =
      ((Real.sin ((N₁ : ℝ) * z₁ / 2) / ((N₁ : ℝ) * Real.sin (z₁ / 2))) *
        (Real.sin ((N₂ : ℝ) * z₂ / 2) / ((N₂ : ℝ) * Real.sin (z₂ / 2)))) ^ 2 := by
  rw [uraGainRatio_eq_mul, ulaGainRatio_eq_sin_div_sin_sq N₁ hz₁,
    ulaGainRatio_eq_sin_div_sin_sq N₂ hz₂, mul_pow]

/-- Exact relation between `uraGainRatio` and the product of `dirichletKernelNorm` factors
(Eqs. (34)–(35)). -/
theorem dirichletKernelNorm_mul_sq_eq_uraGainRatio {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    {z₁ z₂ : ℝ} (hz₁ : Real.sin (z₁ / 2) ≠ 0 ∨ z₁ = 0)
    (hz₂ : Real.sin (z₂ / 2) ≠ 0 ∨ z₂ = 0) :
    (dirichletKernelNorm N₁ z₁ * dirichletKernelNorm N₂ z₂) ^ 2 =
      uraGainRatio N₁ N₂ z₁ z₂ := by
  rw [mul_pow, dirichletKernelNorm_sq_eq_ulaGainRatio hN₁ hz₁,
    dirichletKernelNorm_sq_eq_ulaGainRatio hN₂ hz₂, uraGainRatio_eq_mul]

/-- Equivalence of the 2D degradation constraint $\bar{D} \ge 1/\gamma_{\mathrm{f}}$ and the
Dirichlet-kernel product inequality $\prod_{i=1}^2 \frac{1}{N_i}
\frac{|\sin(N_i \bar{z}_i / 2)|}{|\sin(\bar{z}_i / 2)|} \ge \frac{1}{\sqrt{\gamma_{\mathrm{f}}}}$
(Eq. (35) and Eq. (45)). -/
theorem uraGainRatio_ge_iff_dirichletKernelNorm_mul_ge {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    {γ_f z₁ z₂ : ℝ} (hγ : 0 < γ_f)
    (hz₁ : Real.sin (z₁ / 2) ≠ 0 ∨ z₁ = 0) (hz₂ : Real.sin (z₂ / 2) ≠ 0 ∨ z₂ = 0) :
    1 / γ_f ≤ uraGainRatio N₁ N₂ z₁ z₂ ↔
      1 / Real.sqrt γ_f ≤ dirichletKernelNorm N₁ z₁ * dirichletKernelNorm N₂ z₂ := by
  rw [← dirichletKernelNorm_mul_sq_eq_uraGainRatio hN₁ hN₂ hz₁ hz₂]
  have hprod_nonneg : 0 ≤ dirichletKernelNorm N₁ z₁ * dirichletKernelNorm N₂ z₂ :=
    mul_nonneg (dirichletKernelNorm_nonneg N₁ z₁) (dirichletKernelNorm_nonneg N₂ z₂)
  have hsqrt_nonneg : 0 ≤ 1 / Real.sqrt γ_f := by positivity
  have hsq : (1 / Real.sqrt γ_f) ^ 2 = 1 / γ_f := by
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hγ)]
  rw [← hsq]
  exact ⟨fun h => le_of_pow_le_pow_left₀ (by norm_num) hprod_nonneg h,
    fun h => pow_le_pow_left₀ hsqrt_nonneg h 2⟩

/-! ## Section III-B: Direction-Cosine and Rotation-Angle Coordinate System (Eqs. (36)–(45)) -/

/-- Azimuth-elevation to Cartesian direction-cosine mapping
$(x, y) = (\sin(\theta_2)\cos(\theta_1), \sin(\theta_2)\sin(\theta_1))$ (Eqs. (36)–(37)). -/
noncomputable def azElToDirCos (θ₁ θ₂ : ℝ) : ℝ × ℝ :=
  (Real.sin θ₂ * Real.cos θ₁, Real.sin θ₂ * Real.sin θ₁)

/-- The direction cosines $(x, y) = \mathrm{azElToDirCos}(\theta_1, \theta_2)$ lie in the closed
unit disk $x^2 + y^2 = \sin^2(\theta_2) \le 1$. -/
theorem azElToDirCos_sq_add_sq (θ₁ θ₂ : ℝ) :
    (azElToDirCos θ₁ θ₂).1 ^ 2 + (azElToDirCos θ₁ θ₂).2 ^ 2 = Real.sin θ₂ ^ 2 ∧
      (azElToDirCos θ₁ θ₂).1 ^ 2 + (azElToDirCos θ₁ θ₂).2 ^ 2 ≤ 1 := by
  unfold azElToDirCos
  have h :
      (Real.sin θ₂ * Real.cos θ₁) ^ 2 + (Real.sin θ₂ * Real.sin θ₁) ^ 2 =
        Real.sin θ₂ ^ 2 * (Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2) := by ring
  rw [h, Real.cos_sq_add_sin_sq, mul_one]
  exact ⟨rfl, Real.sin_sq_le_one θ₂⟩

/-- Rotation-angle to Cartesian direction-cosine mapping
$(x, y) = (\sin(\theta_x), \sin(\theta_y))$, aligned with Eqs. (40)–(44) (reconciling the
$\theta_x \leftrightarrow \theta_y$ swap between Eqs. (38)–(39) and Eqs. (40)–(41)). -/
noncomputable def rotAnglesToDirCos (θ_x θ_y : ℝ) : ℝ × ℝ :=
  (Real.sin θ_x, Real.sin θ_y)

/-- Inverse mapping from Cartesian direction cosines $(x, y) \in [-1, 1]^2$ to rotation angles
$(\theta_x, \theta_y) = (\arcsin(x), \arcsin(y)) \in [-\pi/2, \pi/2]^2$ (Section III-B, p. 5). -/
noncomputable def dirCosToRotAngles (x y : ℝ) : ℝ × ℝ :=
  (Real.arcsin x, Real.arcsin y)

/-- One-to-one correspondence between $(\theta_x, \theta_y) \in [-\pi/2, \pi/2]^2$ and
$(x, y) \in [-1, 1]^2$ (Section III-B, p. 5, Eqs. (38)–(39)). -/
theorem dirCosToRotAngles_rotAnglesToDirCos {θ_x θ_y : ℝ}
    (hx : θ_x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hy : θ_y ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    dirCosToRotAngles (rotAnglesToDirCos θ_x θ_y).1 (rotAnglesToDirCos θ_x θ_y).2 =
      (θ_x, θ_y) := by
  unfold dirCosToRotAngles rotAnglesToDirCos
  ext <;> simp [Real.arcsin_sin hx.1 hx.2, Real.arcsin_sin hy.1 hy.2]

theorem rotAnglesToDirCos_dirCosToRotAngles {x y : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    rotAnglesToDirCos (dirCosToRotAngles x y).1 (dirCosToRotAngles x y).2 = (x, y) := by
  unfold rotAnglesToDirCos dirCosToRotAngles
  ext <;> simp [Real.sin_arcsin hx.1 hx.2, Real.sin_arcsin hy.1 hy.2]

/-- Exact characterization of the image of the azimuth-elevation map inside rotation-angle space:
a pair $(\theta_x, \theta_y)$ corresponds to some azimuth-elevation pair $(\theta_1, \theta_2)$
under Eqs. (36)–(39) if and only if $\sin^2(\theta_x) + \sin^2(\theta_y) \le 1$. -/
theorem exists_azEl_iff_sin_sq_add_sin_sq_le_one (θ_x θ_y : ℝ) :
    (∃ θ₁ θ₂ : ℝ, azElToDirCos θ₁ θ₂ = rotAnglesToDirCos θ_x θ_y) ↔
      Real.sin θ_x ^ 2 + Real.sin θ_y ^ 2 ≤ 1 := by
  constructor
  · rintro ⟨θ₁, θ₂, h⟩
    have hle := (azElToDirCos_sq_add_sq θ₁ θ₂).2
    rw [h] at hle
    unfold rotAnglesToDirCos at hle
    linarith
  · intro hle
    let z : ℂ := ⟨Real.sin θ_x, Real.sin θ_y⟩
    have hnorm_sq : ‖z‖ ^ 2 = Real.sin θ_x ^ 2 + Real.sin θ_y ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      dsimp [z]
      ring
    have hnorm_le_one : ‖z‖ ≤ 1 := by
      have hsq : ‖z‖ ^ 2 ≤ 1 ^ 2 := by linarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
    refine ⟨z.arg, Real.arcsin ‖z‖, ?_⟩
    unfold azElToDirCos rotAnglesToDirCos
    have hsin : Real.sin (Real.arcsin ‖z‖) = ‖z‖ :=
      Real.sin_arcsin (by linarith [norm_nonneg z]) hnorm_le_one
    rw [hsin]
    ext
    · dsimp
      by_cases hz : z = 0
      · have hx0 : Real.sin θ_x = 0 := by
          have := congrArg Complex.re hz
          simpa [z] using this
        simp [hz, hx0]
      · rw [Complex.cos_arg hz]
        have hnpos : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
        field_simp [hnpos]
        rfl
    · dsimp
      rw [Complex.sin_arg]
      by_cases hz : z = 0
      · have hy0 : Real.sin θ_y = 0 := by
          have := congrArg Complex.im hz
          simpa [z] using this
        simp [hz, hy0]
      · have hnpos : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
        field_simp [hnpos]
        rfl

/-- Clarifying counterexample to the unrestricted bijection claim on $[-\pi/2, \pi/2]^2$
(`How_much_V7_subm.tex:452`): $(\theta_x, \theta_y) = (\pi/2, \pi/2)$ lies in $[-\pi/2, \pi/2]^2$
but has $\sin^2(\theta_x) + \sin^2(\theta_y) = 2 > 1$, so it does not correspond to any real
azimuth-elevation pair $(\theta_1, \theta_2)$ on the unit sphere (the true bijection is between
the unit disk $x^2 + y^2 \le 1$ and the subset $\{\sin^2\theta_x + \sin^2\theta_y \le 1\} \subseteq
[-\pi/2, \pi/2]^2$). -/
theorem not_exists_azEl_of_rotAngles_pi_div_two :
    ¬ ∃ θ₁ θ₂ : ℝ, azElToDirCos θ₁ θ₂ = rotAnglesToDirCos (Real.pi / 2) (Real.pi / 2) := by
  rw [exists_azEl_iff_sin_sq_add_sin_sq_le_one]
  norm_num [Real.sin_pi_div_two]

/-- Horizontal URA component vector $\mathbf{v}_1(\theta_x)$ in rotation-angle coordinates
(`How_much_V7_subm.tex:463`). -/
noncomputable def uraRotHorizVec (N₁ : ℕ) (d₁ lam θ_x : ℝ) (n : Fin N₁) : ℂ :=
  Complex.exp (Complex.I * (uraAxisPhase d₁ lam (Real.sin θ_x) n : ℂ))

/-- Vertical URA component vector $\mathbf{v}_2(\theta_y)$ in rotation-angle coordinates
(`How_much_V7_subm.tex:464`). -/
noncomputable def uraRotVertVec (N₂ : ℕ) (d₂ lam θ_y : ℝ) (m : Fin N₂) : ℂ :=
  Complex.exp (Complex.I * (uraAxisPhase d₂ lam (Real.sin θ_y) m : ℂ))

/-- The $N_1 \times N_2$ URA array manifold in rotation-angle coordinates
$\beta \mathbf{v}_1(\theta_x) \otimes \mathbf{v}_2(\theta_y)$ (`How_much_V7_subm.tex:462-465`). -/
noncomputable def uraRotManifoldVec (N₁ N₂ : ℕ) (β : ℂ) (d₁ d₂ lam θ_x θ_y : ℝ)
    (nm : Fin N₁ × Fin N₂) : ℂ :=
  β * uraRotHorizVec N₁ d₁ lam θ_x nm.1 * uraRotVertVec N₂ d₂ lam θ_y nm.2

/-- Matched URA phase profile at rotation-angle pair $(\theta_x, \theta_y)$. -/
noncomputable def uraRotMatchedPhase (N₁ N₂ : ℕ) (d₁ d₂ lam θ_x θ_y : ℝ)
    (nm : Fin N₁ × Fin N₂) : ℝ :=
  uraAxisPhase d₁ lam (Real.sin θ_x) nm.1 + uraAxisPhase d₂ lam (Real.sin θ_y) nm.2

/-- The URA array gain in rotation-angle coordinates (`How_much_V7_subm.tex:462-468`). -/
noncomputable def uraRotArrayGain (N₁ N₂ : ℕ) (β : ℂ) (d₁ d₂ lam : ℝ)
    (φ : Fin N₁ × Fin N₂ → ℝ) (θ_x θ_y : ℝ) : ℝ :=
  ‖∑ nm : Fin N₁ × Fin N₂, uraRotManifoldVec N₁ N₂ β d₁ d₂ lam θ_x θ_y nm *
      uraSteeringVec N₁ N₂ φ nm‖ ^ 2

/-- Equivalence between `uraRotArrayGain` and `uraArrayGain` whenever
`azElToDirCos θ₁ θ₂ = rotAnglesToDirCos θ_x θ_y`, i.e.,
$\sin\theta_x = \sin\theta_2 \cos\theta_1$ and $\sin\theta_y = \sin\theta_2 \sin\theta_1$.
Both `rotAnglesToDirCos` and `uraRotHorizVec`/`uraRotVertVec` follow the convention of
Eqs. (40)–(44) so that $\bar{z}_1, \bar{z}_2$ match Eqs. (43)–(44). -/
theorem uraRotArrayGain_eq_uraArrayGain (N₁ N₂ : ℕ) (β : ℂ) (d₁ d₂ lam : ℝ)
    (φ : Fin N₁ × Fin N₂ → ℝ) {θ₁ θ₂ θ_x θ_y : ℝ}
    (hx : Real.sin θ_x = Real.sin θ₂ * Real.cos θ₁)
    (hy : Real.sin θ_y = Real.sin θ₂ * Real.sin θ₁) :
    uraRotArrayGain N₁ N₂ β d₁ d₂ lam φ θ_x θ_y =
      uraArrayGain N₁ N₂ β d₁ d₂ lam φ θ₁ θ₂ := by
  unfold uraRotArrayGain uraArrayGain uraRotManifoldVec uraManifoldVec
    uraRotHorizVec uraHorizVec uraRotVertVec uraVertVec
  rw [hx, hy]

/-- Expansion of `uraRotArrayGain` matching Eq. (30) in rotation-angle coordinates. -/
theorem uraRotArrayGain_eq {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (β : ℂ)
    (d₁ d₂ lam : ℝ) (φ : Fin N₁ × Fin N₂ → ℝ) (θ_x θ_y : ℝ) :
    uraRotArrayGain N₁ N₂ β d₁ d₂ lam φ θ_x θ_y =
      (‖β‖ ^ 2 / ((N₁ : ℝ) * (N₂ : ℝ))) *
        ‖∑ nm : Fin N₁ × Fin N₂,
          Complex.exp
            (Complex.I *
              ((uraRotMatchedPhase N₁ N₂ d₁ d₂ lam θ_x θ_y nm - φ nm : ℝ) : ℂ))‖ ^ 2 := by
  have hN1r : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr hN₁
  have hN2r : (0 : ℝ) < (N₂ : ℝ) := Nat.cast_pos.mpr hN₂
  have hNprod : (0 : ℝ) < (N₁ : ℝ) * (N₂ : ℝ) := mul_pos hN1r hN2r
  unfold uraRotArrayGain uraRotManifoldVec uraRotHorizVec uraRotVertVec
    uraSteeringVec uraRotMatchedPhase
  have hterm : ∀ nm : Fin N₁ × Fin N₂,
      β * Complex.exp (Complex.I * (uraAxisPhase d₁ lam (Real.sin θ_x) nm.1 : ℂ)) *
        Complex.exp (Complex.I * (uraAxisPhase d₂ lam (Real.sin θ_y) nm.2 : ℂ)) *
        (((1 / Real.sqrt ((N₁ : ℝ) * (N₂ : ℝ)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (φ nm : ℂ))) =
      (β * ((1 / Real.sqrt ((N₁ : ℝ) * (N₂ : ℝ)) : ℝ) : ℂ)) *
        Complex.exp
          (Complex.I *
            ((uraAxisPhase d₁ lam (Real.sin θ_x) nm.1 +
                uraAxisPhase d₂ lam (Real.sin θ_y) nm.2 - φ nm : ℝ) : ℂ)) := by
    intro nm
    have hexp :
        Complex.exp (Complex.I * (uraAxisPhase d₁ lam (Real.sin θ_x) nm.1 : ℂ)) *
          Complex.exp (Complex.I * (uraAxisPhase d₂ lam (Real.sin θ_y) nm.2 : ℂ)) *
          Complex.exp (-Complex.I * (φ nm : ℂ)) =
        Complex.exp
          (Complex.I *
            ((uraAxisPhase d₁ lam (Real.sin θ_x) nm.1 +
                uraAxisPhase d₂ lam (Real.sin θ_y) nm.2 - φ nm : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      β * Complex.exp (Complex.I * (uraAxisPhase d₁ lam (Real.sin θ_x) nm.1 : ℂ)) *
          Complex.exp (Complex.I * (uraAxisPhase d₂ lam (Real.sin θ_y) nm.2 : ℂ)) *
          (((1 / Real.sqrt ((N₁ : ℝ) * (N₂ : ℝ)) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (φ nm : ℂ)))
        = (β * ((1 / Real.sqrt ((N₁ : ℝ) * (N₂ : ℝ)) : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * (uraAxisPhase d₁ lam (Real.sin θ_x) nm.1 : ℂ)) *
              Complex.exp (Complex.I * (uraAxisPhase d₂ lam (Real.sin θ_y) nm.2 : ℂ)) *
              Complex.exp (-Complex.I * (φ nm : ℂ))) := by ring
      _ = (β * ((1 / Real.sqrt ((N₁ : ℝ) * (N₂ : ℝ)) : ℝ) : ℂ)) *
            Complex.exp
              (Complex.I *
                ((uraAxisPhase d₁ lam (Real.sin θ_x) nm.1 +
                    uraAxisPhase d₂ lam (Real.sin θ_y) nm.2 - φ nm : ℝ) : ℂ)) := by
            rw [hexp]
  simp_rw [hterm, ← Finset.mul_sum, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt ((N₁ : ℝ) * (N₂ : ℝ))),
    div_pow, one_pow, Real.sq_sqrt (le_of_lt hNprod)]
  ring

/-- The matched rotation-angle URA steering phase profile achieves $N_1 N_2 |\beta|^2$. -/
theorem uraRotArrayGain_matched {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (β : ℂ)
    (d₁ d₂ lam θ_x θ_y : ℝ) :
    uraRotArrayGain N₁ N₂ β d₁ d₂ lam (uraRotMatchedPhase N₁ N₂ d₁ d₂ lam θ_x θ_y) θ_x θ_y =
      (N₁ : ℝ) * (N₂ : ℝ) * ‖β‖ ^ 2 := by
  have hN1r : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr hN₁
  have hN2r : (0 : ℝ) < (N₂ : ℝ) := Nat.cast_pos.mpr hN₂
  rw [uraRotArrayGain_eq hN₁ hN₂]
  simp only [sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Complex.norm_natCast]
  push_cast
  field_simp [ne_of_gt hN1r, ne_of_gt hN2r]

/-- The URA array gain ratio $\bar{D}_{\theta_x, \theta_y}(\Delta_x, \Delta_y)$ in rotation-angle
coordinates (Eqs. (42)–(44)), where
$\bar{z}_1 = \frac{2\pi}{\lambda} d_1 (\sin(\theta_x + \Delta_x) - \sin(\theta_x))$ and
$\bar{z}_2 = \frac{2\pi}{\lambda} d_2 (\sin(\theta_y + \Delta_y) - \sin(\theta_y))$. -/
noncomputable def uraDeviationGainRatio (N₁ N₂ : ℕ) (d₁ d₂ lam θ_x θ_y Δ_x Δ_y : ℝ) : ℝ :=
  uraGainRatio N₁ N₂ (ulaPhaseDev d₁ lam θ_x Δ_x) (ulaPhaseDev d₂ lam θ_y Δ_y)

/-- Exact derivation of $\bar{D}_{\theta_x, \theta_y}(\Delta_x, \Delta_y)$
(`How_much_V7_subm.tex:466-474`) directly from `uraRotArrayGain`. -/
theorem uraRotArrayGain_matched_div_eq_uraDeviationGainRatio {N₁ N₂ : ℕ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) {β : ℂ} (hβ : β ≠ 0) (d₁ d₂ lam θ_x θ_y Δ_x Δ_y : ℝ) :
    uraRotArrayGain N₁ N₂ β d₁ d₂ lam (uraRotMatchedPhase N₁ N₂ d₁ d₂ lam θ_x θ_y)
        (θ_x + Δ_x) (θ_y + Δ_y) /
      uraRotArrayGain N₁ N₂ β d₁ d₂ lam (uraRotMatchedPhase N₁ N₂ d₁ d₂ lam θ_x θ_y) θ_x θ_y =
      uraDeviationGainRatio N₁ N₂ d₁ d₂ lam θ_x θ_y Δ_x Δ_y := by
  have hN1r : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr hN₁
  have hN2r : (0 : ℝ) < (N₂ : ℝ) := Nat.cast_pos.mpr hN₂
  have hβnorm : (0 : ℝ) < ‖β‖ ^ 2 := by positivity
  rw [uraRotArrayGain_matched hN₁ hN₂, uraRotArrayGain_eq hN₁ hN₂]
  unfold uraDeviationGainRatio uraGainRatio
  have hsum :
      (∑ nm : Fin N₁ × Fin N₂,
        Complex.exp (Complex.I * ((uraRotMatchedPhase N₁ N₂ d₁ d₂ lam (θ_x + Δ_x) (θ_y + Δ_y) nm -
          uraRotMatchedPhase N₁ N₂ d₁ d₂ lam θ_x θ_y nm : ℝ) : ℂ))) =
      ∑ m : Fin N₂, ∑ n : Fin N₁,
        Complex.exp (Complex.I * (((m : ℕ) : ℝ) * ulaPhaseDev d₂ lam θ_y Δ_y : ℂ)) *
          Complex.exp (Complex.I * (((n : ℕ) : ℝ) * ulaPhaseDev d₁ lam θ_x Δ_x : ℂ)) := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [← Complex.exp_add]
    congr 1
    unfold uraRotMatchedPhase uraAxisPhase
    rw [ulaPhaseDev_def, ulaPhaseDev_def]
    push_cast
    ring
  rw [hsum]
  set S := ‖∑ m : Fin N₂, ∑ n : Fin N₁,
    Complex.exp (Complex.I * (((m : ℕ) : ℝ) * ulaPhaseDev d₂ lam θ_y Δ_y : ℂ)) *
      Complex.exp (Complex.I * (((n : ℕ) : ℝ) * ulaPhaseDev d₁ lam θ_x Δ_x : ℂ))‖ ^ 2
  field_simp [ne_of_gt hN1r, ne_of_gt hN2r, ne_of_gt hβnorm]

theorem uraDeviationGainRatio_eq_mul (N₁ N₂ : ℕ) (d₁ d₂ lam θ_x θ_y Δ_x Δ_y : ℝ) :
    uraDeviationGainRatio N₁ N₂ d₁ d₂ lam θ_x θ_y Δ_x Δ_y =
      ulaDeviationGainRatio N₁ d₁ lam θ_x Δ_x * ulaDeviationGainRatio N₂ d₂ lam θ_y Δ_y :=
  uraGainRatio_eq_mul N₁ N₂ _ _

/-! ## Section III-B: Lemma 2 and 2D URA Angular Coverage Bounds (Eqs. (46)–(51)) -/

/-- The unique root $\alpha^*_{\mathrm{URA}}(\gamma_{\mathrm{f}}) \in [0, \pi]$ of
$\frac{\sin(\alpha)}{\alpha} = \frac{1}{\sqrt[4]{\gamma_{\mathrm{f}}}}$ from Lemma 2. -/
noncomputable def uraAlphaStar (γ_f : ℝ) : ℝ :=
  sincRootIcc (1 / Real.sqrt (Real.sqrt γ_f))

private theorem fourthRoot_inv_mem_Ioo {γ_f : ℝ} (hγ : 1 < γ_f) :
    0 < 1 / Real.sqrt (Real.sqrt γ_f) ∧ 1 / Real.sqrt (Real.sqrt γ_f) < 1 := by
  have h1 : 1 < Real.sqrt γ_f := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) hγ
  have h2 : 1 < Real.sqrt (Real.sqrt γ_f) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) h1
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr h2⟩

/-- For $\gamma_{\mathrm{f}} > 1$, $\alpha^*_{\mathrm{URA}}(\gamma_{\mathrm{f}}) \in (0, \pi)$. -/
theorem uraAlphaStar_mem_Ioo {γ_f : ℝ} (hγ : 1 < γ_f) :
    uraAlphaStar γ_f ∈ Set.Ioo 0 Real.pi := by
  rcases fourthRoot_inv_mem_Ioo hγ with ⟨hc0, hc1⟩
  exact sincRootIcc_mem_Ioo hc0 hc1

theorem uraAlphaStar_pos {γ_f : ℝ} (hγ : 1 < γ_f) : 0 < uraAlphaStar γ_f :=
  (uraAlphaStar_mem_Ioo hγ).1

theorem uraAlphaStar_lt_pi {γ_f : ℝ} (hγ : 1 < γ_f) : uraAlphaStar γ_f < Real.pi :=
  (uraAlphaStar_mem_Ioo hγ).2

@[simp]
theorem sinc_uraAlphaStar {γ_f : ℝ} (hγ : 1 < γ_f) :
    Real.sinc (uraAlphaStar γ_f) = 1 / Real.sqrt (Real.sqrt γ_f) := by
  rcases fourthRoot_inv_mem_Ioo hγ with ⟨hc0, hc1⟩
  exact sinc_sincRootIcc hc0 hc1

/-- Explicit $\frac{\sin(\alpha^*)}{\alpha^*} = \frac{1}{\sqrt[4]{\gamma_{\mathrm{f}}}}$ equation
from Lemma 2. -/
theorem sin_div_uraAlphaStar {γ_f : ℝ} (hγ : 1 < γ_f) :
    Real.sin (uraAlphaStar γ_f) / uraAlphaStar γ_f = 1 / Real.sqrt (Real.sqrt γ_f) := by
  rw [← Real.sinc_of_ne_zero (ne_of_gt (uraAlphaStar_pos hγ)), sinc_uraAlphaStar hγ]

/-- Uniqueness of $\alpha^*_{\mathrm{URA}}(\gamma_{\mathrm{f}})$ in $[0, \pi]$ (Lemma 2):
for $\alpha \in [0, \pi]$,
$\mathrm{sinc}(\alpha) = \frac{1}{\sqrt[4]{\gamma_{\mathrm{f}}}} \iff
  \alpha = \alpha^*_{\mathrm{URA}}(\gamma_{\mathrm{f}})$. -/
theorem sinc_eq_fourthRoot_inv_iff {γ_f α : ℝ} (hγ : 1 < γ_f)
    (hα : α ∈ Set.Icc 0 Real.pi) :
    Real.sinc α = 1 / Real.sqrt (Real.sqrt γ_f) ↔ α = uraAlphaStar γ_f := by
  rcases fourthRoot_inv_mem_Ioo hγ with ⟨hc0, hc1⟩
  exact sinc_eq_iff_eq_sincRootIcc hc0 hc1 hα

/-- Key inequality in the proof of Lemma 2 (p. 5): since $|\sin(z / 2)| \le |z / 2|$, the
normalized Dirichlet kernel is bounded below by $|\mathrm{sinc}(N z / 2)|$. -/
theorem abs_sinc_le_dirichletKernelNorm {N : ℕ} (hN : 0 < N) (z : ℝ) :
    |Real.sinc ((N : ℝ) * z / 2)| ≤ dirichletKernelNorm N z := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [dirichletKernelNorm_def]
  split_ifs with hsin
  · exact Real.abs_sinc_le_one _
  · by_cases hz : z = 0
    · subst hz
      simp at hsin
    · have hNz : (N : ℝ) * z / 2 ≠ 0 := by
        have hNr' : (N : ℝ) ≠ 0 := ne_of_gt hNr
        exact div_ne_zero (mul_ne_zero hNr' hz) (by norm_num)
      rw [Real.sinc_of_ne_zero hNz, abs_div]
      have habs_pos : 0 < (N : ℝ) * |Real.sin (z / 2)| :=
        mul_pos hNr (abs_pos.mpr hsin)
      have habs_le : (N : ℝ) * |Real.sin (z / 2)| ≤ |(N : ℝ) * z / 2| := by
        have h1 : |Real.sin (z / 2)| ≤ |z / 2| := Real.abs_sin_le_abs
        have h2 : (N : ℝ) * |Real.sin (z / 2)| ≤ (N : ℝ) * |z / 2| :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt hNr)
        have h3 : (N : ℝ) * |z / 2| = |(N : ℝ) * z / 2| := by
          have hdiv : (N : ℝ) * z / 2 = (N : ℝ) * (z / 2) := by ring
          rw [hdiv, abs_mul, abs_of_pos hNr]
        linarith
      exact div_le_div_of_nonneg_left (abs_nonneg _) habs_pos habs_le

/-- Single-axis bound in the proof of Lemma 2 (Eq. (47)): for
$\bar{z} \in [-\frac{2}{N}\alpha^*_{\mathrm{URA}}(\gamma_{\mathrm{f}}),
\frac{2}{N}\alpha^*_{\mathrm{URA}}(\gamma_{\mathrm{f}})]$,
$\mathrm{dirichletKernelNorm}(N, \bar{z}) \ge \mathrm{sinc}(N \bar{z} / 2) \ge
  1 / \sqrt[4]{\gamma_{\mathrm{f}}}$. -/
theorem fourthRoot_inv_le_dirichletKernelNorm {N : ℕ} (hN : 0 < N) {γ_f z : ℝ} (hγ : 1 < γ_f)
    (hz : z ∈ Set.Icc (-(2 / (N : ℝ)) * uraAlphaStar γ_f) ((2 / (N : ℝ)) * uraAlphaStar γ_f)) :
    1 / Real.sqrt (Real.sqrt γ_f) ≤ dirichletKernelNorm N z := by
  rcases fourthRoot_inv_mem_Ioo hγ with ⟨hc0, hc1⟩
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNz : (N : ℝ) * z / 2 ∈ Set.Icc (-uraAlphaStar γ_f) (uraAlphaStar γ_f) := by
    rcases hz with ⟨hl, hu⟩
    have hl' := mul_le_mul_of_nonneg_left hl (le_of_lt hNr)
    have hu' := mul_le_mul_of_nonneg_left hu (le_of_lt hNr)
    have h1 : (N : ℝ) * (-(2 / (N : ℝ)) * uraAlphaStar γ_f) = -2 * uraAlphaStar γ_f := by
      field_simp [ne_of_gt hNr]
    have h2 : (N : ℝ) * ((2 / (N : ℝ)) * uraAlphaStar γ_f) = 2 * uraAlphaStar γ_f := by
      field_simp [ne_of_gt hNr]
    rw [h1] at hl'
    rw [h2] at hu'
    exact ⟨by linarith, by linarith⟩
  have hsinc : 1 / Real.sqrt (Real.sqrt γ_f) ≤ Real.sinc ((N : ℝ) * z / 2) :=
    le_sinc_of_mem_Icc_sincRootIcc hc0 hc1 hNz
  have habs : Real.sinc ((N : ℝ) * z / 2) ≤ |Real.sinc ((N : ℝ) * z / 2)| := le_abs_self _
  exact le_trans hsinc (le_trans habs (abs_sinc_le_dirichletKernelNorm hN z))

/-- **Lemma 2** (`arXiv:2505.09162v1`, Section III-B, Eq. (46)):
For $\gamma_{\mathrm{f}} > 1$, $N_1, N_2 \ge 1$, and
$\bar{z}_i \in [-\frac{2}{N_i}\alpha^*_{\mathrm{URA}}(\gamma_{\mathrm{f}}),
\frac{2}{N_i}\alpha^*_{\mathrm{URA}}(\gamma_{\mathrm{f}})]$ ($i = 1, 2$), where
$\alpha^*_{\mathrm{URA}}(\gamma_{\mathrm{f}})$ is the unique root in $[0, \pi]$ of
$\frac{\sin(\alpha)}{\alpha} = \frac{1}{\sqrt[4]{\gamma_{\mathrm{f}}}}$, the inequality
$$\prod_{i=1,2} \frac{1}{N_i} \frac{|\sin(N_i \bar{z}_i / 2)|}{|\sin(\bar{z}_i / 2)|} \ge
  \frac{1}{\sqrt{\gamma_{\mathrm{f}}}}$$
holds. -/
theorem lemma2_ura_phase_coverage {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    {γ_f z₁ z₂ : ℝ} (hγ : 1 < γ_f)
    (hz₁ : z₁ ∈ Set.Icc (-(2 / (N₁ : ℝ)) * uraAlphaStar γ_f) ((2 / (N₁ : ℝ)) * uraAlphaStar γ_f))
    (hz₂ : z₂ ∈ Set.Icc (-(2 / (N₂ : ℝ)) * uraAlphaStar γ_f) ((2 / (N₂ : ℝ)) * uraAlphaStar γ_f)) :
    1 / Real.sqrt γ_f ≤ dirichletKernelNorm N₁ z₁ * dirichletKernelNorm N₂ z₂ := by
  have h1 := fourthRoot_inv_le_dirichletKernelNorm hN₁ hγ hz₁
  have h2 := fourthRoot_inv_le_dirichletKernelNorm hN₂ hγ hz₂
  have hmul :
      (1 / Real.sqrt (Real.sqrt γ_f)) * (1 / Real.sqrt (Real.sqrt γ_f)) ≤
        dirichletKernelNorm N₁ z₁ * dirichletKernelNorm N₂ z₂ :=
    mul_le_mul h1 h2 (by positivity) (dirichletKernelNorm_nonneg N₁ z₁)
  have hsq :
      (1 / Real.sqrt (Real.sqrt γ_f)) * (1 / Real.sqrt (Real.sqrt γ_f)) = 1 / Real.sqrt γ_f := by
    have hpos : 0 ≤ Real.sqrt γ_f := Real.sqrt_nonneg γ_f
    calc
      (1 / Real.sqrt (Real.sqrt γ_f)) * (1 / Real.sqrt (Real.sqrt γ_f))
        = 1 / (Real.sqrt (Real.sqrt γ_f) * Real.sqrt (Real.sqrt γ_f)) := by ring
      _ = 1 / Real.sqrt γ_f := by rw [Real.mul_self_sqrt hpos]
  rwa [hsq] at hmul

/-- Literal fraction form of **Lemma 2** (`arXiv:2505.09162v1`, Section III-B, Eq. (46)):
when $\bar{z}_1, \bar{z}_2 \ne 0$ lie in the Lemma 2 box
$[-\frac{2}{N_i}\alpha^*_{\mathrm{URA}}(\gamma_{\mathrm{f}}),
\frac{2}{N_i}\alpha^*_{\mathrm{URA}}(\gamma_{\mathrm{f}})]$, the denominators
$\sin(\bar{z}_i / 2)$ are nonzero and
$$\left(\frac{1}{N_1}\frac{|\sin(N_1 \bar{z}_1 / 2)|}{|\sin(\bar{z}_1 / 2)|}\right)
  \left(\frac{1}{N_2}\frac{|\sin(N_2 \bar{z}_2 / 2)|}{|\sin(\bar{z}_2 / 2)|}\right) \ge
  \frac{1}{\sqrt{\gamma_{\mathrm{f}}}}.$$ -/
theorem lemma2_ura_phase_coverage_of_ne_zero {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    {γ_f z₁ z₂ : ℝ} (hγ : 1 < γ_f) (hz₁0 : z₁ ≠ 0) (hz₂0 : z₂ ≠ 0)
    (hz₁ : z₁ ∈ Set.Icc (-(2 / (N₁ : ℝ)) * uraAlphaStar γ_f) ((2 / (N₁ : ℝ)) * uraAlphaStar γ_f))
    (hz₂ : z₂ ∈ Set.Icc (-(2 / (N₂ : ℝ)) * uraAlphaStar γ_f) ((2 / (N₂ : ℝ)) * uraAlphaStar γ_f)) :
    1 / Real.sqrt γ_f ≤
      (1 / (N₁ : ℝ) * (|Real.sin ((N₁ : ℝ) * z₁ / 2)| / |Real.sin (z₁ / 2)|)) *
        (1 / (N₂ : ℝ) * (|Real.sin ((N₂ : ℝ) * z₂ / 2)| / |Real.sin (z₂ / 2)|)) := by
  have hsin_ne : ∀ {N : ℕ} (hN : 0 < N) {z : ℝ}, z ≠ 0 →
      z ∈ Set.Icc (-(2 / (N : ℝ)) * uraAlphaStar γ_f) ((2 / (N : ℝ)) * uraAlphaStar γ_f) →
        Real.sin (z / 2) ≠ 0 := by
    intro N hN z hz0 hz
    have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hαlt : uraAlphaStar γ_f < Real.pi := uraAlphaStar_lt_pi hγ
    have hαpos : 0 < uraAlphaStar γ_f := uraAlphaStar_pos hγ
    have habs : |z / 2| < Real.pi := by
      have h1 : |z| ≤ (2 / (N : ℝ)) * uraAlphaStar γ_f := by
        rw [abs_le]
        exact ⟨by linarith [hz.1], hz.2⟩
      have h1' : (2 / (N : ℝ)) * uraAlphaStar γ_f = 2 * (uraAlphaStar γ_f / (N : ℝ)) := by ring
      have h2 : |z / 2| ≤ uraAlphaStar γ_f / (N : ℝ) := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have h3 : uraAlphaStar γ_f / (N : ℝ) ≤ uraAlphaStar γ_f :=
        div_le_self (le_of_lt hαpos) hNr
      exact lt_of_le_of_lt (le_trans h2 h3) hαlt
    rcases lt_or_gt_of_ne hz0 with hlt | hgt
    · have hneg : z / 2 < 0 := by linarith
      rw [abs_of_neg hneg] at habs
      exact ne_of_lt (Real.sin_neg_of_neg_of_neg_pi_lt hneg (by linarith))
    · have hpos : 0 < z / 2 := by linarith
      rw [abs_of_pos hpos] at habs
      exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos habs)
  have hmain := lemma2_ura_phase_coverage hN₁ hN₂ hγ hz₁ hz₂
  have h1 : dirichletKernelNorm N₁ z₁ =
      1 / (N₁ : ℝ) * (|Real.sin ((N₁ : ℝ) * z₁ / 2)| / |Real.sin (z₁ / 2)|) := by
    simp [dirichletKernelNorm_def, hsin_ne hN₁ hz₁0 hz₁]
    ring
  have h2 : dirichletKernelNorm N₂ z₂ =
      1 / (N₂ : ℝ) * (|Real.sin ((N₂ : ℝ) * z₂ / 2)| / |Real.sin (z₂ / 2)|) := by
    simp [dirichletKernelNorm_def, hsin_ne hN₂ hz₂0 hz₂]
    ring
  rwa [h1, h2] at hmain

/-- Corollary of **Lemma 2**: when
$\bar{z}_i \in [-\frac{2}{N_i}\alpha^*_{\mathrm{URA}}(\gamma_{\mathrm{f}}),
\frac{2}{N_i}\alpha^*_{\mathrm{URA}}(\gamma_{\mathrm{f}})]$ for $i \in \{1, 2\}$, the 2D URA gain
ratio satisfies
$\mathrm{uraGainRatio}(N_1, N_2, \bar{z}_1, \bar{z}_2) \ge 1/\gamma_{\mathrm{f}}$. -/
theorem uraGainRatio_ge_of_mem_lemma2_box {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    {γ_f z₁ z₂ : ℝ} (hγ : 1 < γ_f)
    (hz₁ : z₁ ∈ Set.Icc (-(2 / (N₁ : ℝ)) * uraAlphaStar γ_f) ((2 / (N₁ : ℝ)) * uraAlphaStar γ_f))
    (hz₂ : z₂ ∈ Set.Icc (-(2 / (N₂ : ℝ)) * uraAlphaStar γ_f) ((2 / (N₂ : ℝ)) * uraAlphaStar γ_f)) :
    1 / γ_f ≤ uraGainRatio N₁ N₂ z₁ z₂ := by
  have hsin_or_zero : ∀ {N : ℕ} (hN : 0 < N) {z : ℝ},
      z ∈ Set.Icc (-(2 / (N : ℝ)) * uraAlphaStar γ_f) ((2 / (N : ℝ)) * uraAlphaStar γ_f) →
        Real.sin (z / 2) ≠ 0 ∨ z = 0 := by
    intro N hN z hz
    by_cases hz0 : z = 0
    · exact Or.inr hz0
    · left
      have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hαlt : uraAlphaStar γ_f < Real.pi := uraAlphaStar_lt_pi hγ
      have hαpos : 0 < uraAlphaStar γ_f := uraAlphaStar_pos hγ
      have habs : |z / 2| < Real.pi := by
        have h1 : |z| ≤ (2 / (N : ℝ)) * uraAlphaStar γ_f := by
          rw [abs_le]
          exact ⟨by linarith [hz.1], hz.2⟩
        have h1' : (2 / (N : ℝ)) * uraAlphaStar γ_f = 2 * (uraAlphaStar γ_f / (N : ℝ)) := by ring
        have h2 : |z / 2| ≤ uraAlphaStar γ_f / (N : ℝ) := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        have h3 : uraAlphaStar γ_f / (N : ℝ) ≤ uraAlphaStar γ_f :=
          div_le_self (le_of_lt hαpos) hNr
        exact lt_of_le_of_lt (le_trans h2 h3) hαlt
      rcases lt_or_gt_of_ne hz0 with hlt | hgt
      · have hneg : z / 2 < 0 := by linarith
        rw [abs_of_neg hneg] at habs
        exact ne_of_lt (Real.sin_neg_of_neg_of_neg_pi_lt hneg (by linarith))
      · have hpos : 0 < z / 2 := by linarith
        rw [abs_of_pos hpos] at habs
        exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos habs)
  exact (uraGainRatio_ge_iff_dirichletKernelNorm_mul_ge hN₁ hN₂ (by linarith)
    (hsin_or_zero hN₁ hz₁) (hsin_or_zero hN₂ hz₂)).mpr
    (lemma2_ura_phase_coverage hN₁ hN₂ hγ hz₁ hz₂)

/-- The URA sine-domain half-width
$\frac{\alpha^*_{\mathrm{URA}}(\gamma_{\mathrm{f}}) \lambda}{\pi d_i N_i}$ from Eqs. (48)–(49). -/
noncomputable def uraSinRadius (N : ℕ) (d lam γ_f : ℝ) : ℝ :=
  (uraAlphaStar γ_f * lam) / (Real.pi * d * (N : ℝ))

theorem uraSinRadius_pos {N : ℕ} (hN : 0 < N) {d lam γ_f : ℝ}
    (hd : 0 < d) (hlam : 0 < lam) (hγ : 1 < γ_f) :
    0 < uraSinRadius N d lam γ_f := by
  unfold uraSinRadius
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hα : 0 < uraAlphaStar γ_f := uraAlphaStar_pos hγ
  positivity

/-- The URA lower angular deviation bound
$\arcsin\left(\frac{-\alpha^* \lambda}{\pi d_i N_i} + \sin(\theta)\right) - \theta$
from Eqs. (50)–(51). -/
noncomputable def uraLowerDelta (N : ℕ) (d lam γ_f θ : ℝ) : ℝ :=
  Real.arcsin (-uraSinRadius N d lam γ_f + Real.sin θ) - θ

theorem uraLowerDelta_def (N : ℕ) (d lam γ_f θ : ℝ) :
    uraLowerDelta N d lam γ_f θ = Real.arcsin (-uraSinRadius N d lam γ_f + Real.sin θ) - θ := rfl

/-- The URA upper angular deviation bound
$\arcsin\left(\frac{\alpha^* \lambda}{\pi d_i N_i} + \sin(\theta)\right) - \theta$
from Eqs. (50)–(51). -/
noncomputable def uraUpperDelta (N : ℕ) (d lam γ_f θ : ℝ) : ℝ :=
  Real.arcsin (uraSinRadius N d lam γ_f + Real.sin θ) - θ

theorem uraUpperDelta_def (N : ℕ) (d lam γ_f θ : ℝ) :
    uraUpperDelta N d lam γ_f θ = Real.arcsin (uraSinRadius N d lam γ_f + Real.sin θ) - θ := rfl

/-- Equivalence of the URA phase-deviation bound
$\bar{z}_i \in [-\frac{2}{N_i}\alpha^*_{\mathrm{URA}}, \frac{2}{N_i}\alpha^*_{\mathrm{URA}}]$ and
the sine bound Eqs. (48)–(49). -/
theorem uraPhaseDev_mem_Icc_iff_sin_mem_Icc {N : ℕ} (hN : 0 < N) {d lam γ_f θ Δ : ℝ}
    (hd : 0 < d) (hlam : 0 < lam) :
    ulaPhaseDev d lam θ Δ ∈
        Set.Icc (-(2 / (N : ℝ)) * uraAlphaStar γ_f) ((2 / (N : ℝ)) * uraAlphaStar γ_f) ↔
      Real.sin (θ + Δ) ∈
        Set.Icc (-uraSinRadius N d lam γ_f + Real.sin θ)
          (uraSinRadius N d lam γ_f + Real.sin θ) := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hfac : (0 : ℝ) < (2 * Real.pi / lam) * d := by positivity
  rw [ulaPhaseDev_def]
  unfold uraSinRadius
  simp only [Set.mem_Icc]
  have hrel :
      ((2 / (N : ℝ)) * uraAlphaStar γ_f) / ((2 * Real.pi / lam) * d) =
        (uraAlphaStar γ_f * lam) / (Real.pi * d * (N : ℝ)) := by
    field_simp [ne_of_gt hNr, ne_of_gt hd, ne_of_gt hlam, ne_of_gt hpi]
  constructor
  · rintro ⟨hl, hu⟩
    have hl0 : -((2 / (N : ℝ)) * uraAlphaStar γ_f) ≤
        (2 * Real.pi / lam) * d * (Real.sin (θ + Δ) - Real.sin θ) := by linarith
    have hl' : -((2 / (N : ℝ)) * uraAlphaStar γ_f) / ((2 * Real.pi / lam) * d) ≤
        Real.sin (θ + Δ) - Real.sin θ := (div_le_iff₀' hfac).mpr hl0
    have hu' : Real.sin (θ + Δ) - Real.sin θ ≤
        ((2 / (N : ℝ)) * uraAlphaStar γ_f) / ((2 * Real.pi / lam) * d) :=
      (le_div_iff₀' hfac).mpr hu
    rw [neg_div, hrel] at hl'
    rw [hrel] at hu'
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hl, hu⟩
    have hl' : -((uraAlphaStar γ_f * lam) / (Real.pi * d * (N : ℝ))) ≤
        Real.sin (θ + Δ) - Real.sin θ := by linarith
    have hu' : Real.sin (θ + Δ) - Real.sin θ ≤
        (uraAlphaStar γ_f * lam) / (Real.pi * d * (N : ℝ)) := by linarith
    rw [← hrel, ← neg_div, div_le_iff₀' hfac] at hl'
    rw [← hrel, le_div_iff₀' hfac] at hu'
    exact ⟨by linarith, hu'⟩

/-- Equivalence of the URA angular deviation bound Eqs. (50)–(51) and the sine bound
Eqs. (48)–(49) across the **entire** visibility interval $[-\pi/2, \pi/2]$ (including near
end-fire $\theta = \pm \pi/2$, where `Real.arcsin` automatically clamps endpoints outside
$[-1, 1]$). -/
theorem uraDelta_mem_Icc_iff_sin_mem_Icc {N : ℕ} (hN : 0 < N) {d lam γ_f θ Δ : ℝ}
    (hd : 0 < d) (hlam : 0 < lam) (hγ : 1 < γ_f)
    (hvis : θ + Δ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    Δ ∈ Set.Icc (uraLowerDelta N d lam γ_f θ) (uraUpperDelta N d lam γ_f θ) ↔
      Real.sin (θ + Δ) ∈
        Set.Icc (-uraSinRadius N d lam γ_f + Real.sin θ)
          (uraSinRadius N d lam γ_f + Real.sin θ) := by
  have hrad : 0 < uraSinRadius N d lam γ_f := uraSinRadius_pos hN hd hlam hγ
  have h1 :
      Δ ∈ Set.Icc (uraLowerDelta N d lam γ_f θ) (uraUpperDelta N d lam γ_f θ) ↔
        θ + Δ ∈ Set.Icc (Real.arcsin (-uraSinRadius N d lam γ_f + Real.sin θ))
          (Real.arcsin (uraSinRadius N d lam γ_f + Real.sin θ)) := by
    unfold uraLowerDelta uraUpperDelta
    simp only [Set.mem_Icc]
    constructor <;> rintro ⟨hl, hu⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [h1]
  exact arcsin_interval_mem_iff_sin_mem hrad hvis

/-- Main 2D URA Angular Coverage Theorem (Eqs. (48)–(51) combined with Lemma 2):
whenever $\Delta_x \in [\mathrm{L}\Delta_x, \mathrm{U}\Delta_x]$ and
$\Delta_y \in [\mathrm{L}\Delta_y, \mathrm{U}\Delta_y]$ within the visibility region
$[-\pi/2, \pi/2]^2$, the URA gain ratio satisfies
$\bar{D}_{\theta_x, \theta_y}(\Delta_x, \Delta_y) \ge 1/\gamma_{\mathrm{f}}$ (with no interior
endpoint restriction on $\theta_x$ or $\theta_y$). -/
theorem uraDeviationGainRatio_ge_of_mem_coverageBox {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    {d₁ d₂ lam γ_f θ_x θ_y Δ_x Δ_y : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hlam : 0 < lam) (hγ : 1 < γ_f)
    (hvis_x : θ_x + Δ_x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hvis_y : θ_y + Δ_y ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hΔx : Δ_x ∈ Set.Icc (uraLowerDelta N₁ d₁ lam γ_f θ_x) (uraUpperDelta N₁ d₁ lam γ_f θ_x))
    (hΔy : Δ_y ∈ Set.Icc (uraLowerDelta N₂ d₂ lam γ_f θ_y) (uraUpperDelta N₂ d₂ lam γ_f θ_y)) :
    1 / γ_f ≤ uraDeviationGainRatio N₁ N₂ d₁ d₂ lam θ_x θ_y Δ_x Δ_y := by
  have hsin_x := (uraDelta_mem_Icc_iff_sin_mem_Icc hN₁ hd₁ hlam hγ hvis_x).mp hΔx
  have hsin_y := (uraDelta_mem_Icc_iff_sin_mem_Icc hN₂ hd₂ hlam hγ hvis_y).mp hΔy
  have hz₁ := (uraPhaseDev_mem_Icc_iff_sin_mem_Icc hN₁ hd₁ hlam).mpr hsin_x
  have hz₂ := (uraPhaseDev_mem_Icc_iff_sin_mem_Icc hN₂ hd₂ hlam).mpr hsin_y
  exact uraGainRatio_ge_of_mem_lemma2_box hN₁ hN₂ hγ hz₁ hz₂

end Papers.arxiv_2505_09162
