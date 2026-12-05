module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wilten Nicola, "The Coupling Strength Is a Scale
Parameter in Threshold Power-Law Reservoirs and Does Not Influence Training Accuracy",
arXiv:2512.01006 (v1), https://arxiv.org/abs/2512.01006. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2512_01006/README.md.
-/

public import Papers.arxiv_2512_01006.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Scale-Parameter Conjugacy and Qualitative Dynamical Invariance

This module formalizes the scale-parameter conjugacy of initial (untrained) non-ReLU threshold
power-law recurrent neural networks ($k \ne 1$) and its consequences for qualitative network
dynamics across positive coupling strengths, following Wilten Nicola, *The Coupling Strength Is a
Scale Parameter in Threshold Power-Law Reservoirs and Does Not Influence Training Accuracy*
(`arXiv:2512.01006v1`). Sharp bifurcation contrasts at the linear ReLU boundary ($k = 1$) and in
classical sigmoidal ($\tanh$) rate networks are formalized in
`Papers.arxiv_2512_01006.BifurcationContrasts`.

## Main declarations

- **Scale-parameter conjugacy of untrained reservoirs**:
  - `Papers.arxiv_2512_01006.inv_sub_one_add_one_sub_mul`: exponent cancellation identity
    $(k - 1)^{-1} + 1 - k (k - 1)^{-1} = 0$ for $k \ne 1$.
  - `Papers.arxiv_2512_01006.smul_reservoirVecField_eq`,
    `Papers.arxiv_2512_01006.smul_reservoirVecField_rescaled`: positive scalar equivariance of
    `Papers.arxiv_2512_01006.reservoirVecField` under $g^{1 / (k - 1)}$ and
    $(g_1 / g_2)^{1 / (k - 1)}$ for $k \ne 1$.
  - `Papers.arxiv_2512_01006.lemma1_isReservoirSolOn_iff`,
    `Papers.arxiv_2512_01006.lemma1_isReservoirSol_iff`: equivalence between trajectories at
    coupling $g > 0$ and rescaled trajectories $t \mapsto g^{1 / (k - 1)} \bm{z}(t)$ at unit
    coupling for $k \ne 1$.
  - `Papers.arxiv_2512_01006.isReservoirSolOn_rescaled_iff`,
    `Papers.arxiv_2512_01006.isReservoirSol_rescaled_iff`: trajectory equivalence between any two
    positive coupling strengths $g_1, g_2 > 0$ for $k \ne 1$.
  - `Papers.arxiv_2512_01006.reservoirSolOnEquiv`,
    `Papers.arxiv_2512_01006.reservoirSolEquiv`: bundled equivalences between solution spaces
    at positive couplings $g_1$ and $g_2$.
- **Qualitative dynamical invariance across positive couplings**:
  - `Papers.arxiv_2512_01006.IsReservoirEquilibrium`,
    `Papers.arxiv_2512_01006.isReservoirEquilibrium_zero`,
    `Papers.arxiv_2512_01006.isReservoirEquilibrium_iff_const_sol`,
    `Papers.arxiv_2512_01006.isReservoirEquilibrium_rescaled_iff`: equilibria of the initial
    reservoir and their rescaling correspondence.
  - `Papers.arxiv_2512_01006.isReservoirSol_and_periodic_rescaled_iff`: rescaling invariance of
    $P$-periodic global reservoir trajectories.
  - `Papers.arxiv_2512_01006.IsLyapunovStableReservoirEq`,
    `Papers.arxiv_2512_01006.isLyapunovStableReservoirEq_rescaled_iff`,
    `Papers.arxiv_2512_01006.not_isLyapunovStableReservoirEq_zero_iff`: forward Lyapunov stability
    of reservoir equilibria, rescaling equivalence, and coupling-independence of origin
    instability.
  - `Papers.arxiv_2512_01006.reservoirBasinOfAttraction`,
    `Papers.arxiv_2512_01006.reservoirBasinOfAttraction_rescaled`: forward basin of attraction and
    exact scaling of basins under $(g_1 / g_2)^{1 / (k - 1)}$.
  - `Papers.arxiv_2512_01006.tendsto_lyapunovRate_sub_zero_of_smul`,
    `Papers.arxiv_2512_01006.isReservoirSolOn_and_tendsto_lyapunovRate_rescaled`: invariance of
    asymptotic exponential trajectory-separation rates under positive amplitude rescaling.

## Source correspondence

- Lemma 1 and Equation `\label{sys1}` (`openwork.tex`, lines 111–128) and Figure 1D (line 225):
  `Papers.arxiv_2512_01006.inv_sub_one_add_one_sub_mul`,
  `Papers.arxiv_2512_01006.smul_reservoirVecField_eq`,
  `Papers.arxiv_2512_01006.smul_reservoirVecField_rescaled`,
  `Papers.arxiv_2512_01006.lemma1_isReservoirSolOn_iff`,
  `Papers.arxiv_2512_01006.lemma1_isReservoirSol_iff`,
  `Papers.arxiv_2512_01006.isReservoirSolOn_rescaled_iff`,
  `Papers.arxiv_2512_01006.isReservoirSol_rescaled_iff`,
  `Papers.arxiv_2512_01006.reservoirSolOnEquiv`,
  `Papers.arxiv_2512_01006.reservoirSolEquiv`.
- Qualitative dynamical invariance of equilibria, periodic trajectories, basins of attraction,
  origin instability, and chaotic separation rates (`openwork.tex`, Introduction line 59, Results
  lines 129–130 and 143, Discussion line 176):
  `Papers.arxiv_2512_01006.IsReservoirEquilibrium`,
  `Papers.arxiv_2512_01006.isReservoirEquilibrium_rescaled_iff`,
  `Papers.arxiv_2512_01006.isReservoirSol_and_periodic_rescaled_iff`,
  `Papers.arxiv_2512_01006.IsLyapunovStableReservoirEq`,
  `Papers.arxiv_2512_01006.isLyapunovStableReservoirEq_rescaled_iff`,
  `Papers.arxiv_2512_01006.not_isLyapunovStableReservoirEq_zero_iff`,
  `Papers.arxiv_2512_01006.reservoirBasinOfAttraction`,
  `Papers.arxiv_2512_01006.reservoirBasinOfAttraction_rescaled`,
  `Papers.arxiv_2512_01006.tendsto_lyapunovRate_sub_zero_of_smul`,
  `Papers.arxiv_2512_01006.isReservoirSolOn_and_tendsto_lyapunovRate_rescaled`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Metric Real Set
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2512_01006

/-! ## Scale-Parameter Conjugacy of Untrained Reservoirs -/

/-- Algebraic exponent cancellation identity $(k - 1)^{-1} + 1 - k (k - 1)^{-1} = 0$ for every
exponent $k \ne 1$. -/
theorem inv_sub_one_add_one_sub_mul {k : ℝ} (hk : k ≠ 1) :
    (k - 1)⁻¹ + 1 - k * (k - 1)⁻¹ = 0 := by
  have hk1 : k - 1 ≠ 0 := sub_ne_zero.mpr hk
  field_simp [hk1]
  ring

/-- Positive scalar equivariance of the initial reservoir vector field to unit coupling: for
$g > 0$ and $k \ne 1$, multiplying `Papers.arxiv_2512_01006.reservoirVecField k g ω z` by
$g^{1 / (k - 1)}$ equals evaluating the unit-coupling vector field
`Papers.arxiv_2512_01006.reservoirVecField k 1 ω` at $g^{1 / (k - 1)} \bm{z}$. -/
theorem smul_reservoirVecField_eq {k g : ℝ} (hg : 0 < g) (hk : k ≠ 1) {N : ℕ}
    (ω : Matrix (Fin N) (Fin N) ℝ) (z : Fin N → ℝ) :
    g ^ (1 / (k - 1)) • reservoirVecField k g ω z =
      reservoirVecField k 1 ω (g ^ (1 / (k - 1)) • z) := by
  set α : ℝ := 1 / (k - 1)
  have hc : 0 < g ^ α := rpow_pos_of_pos hg α
  have hexp : α + 1 = α * k := by
    have hid := inv_sub_one_add_one_sub_mul hk
    dsimp [α]
    rw [one_div]
    linarith
  have hpow : g ^ α * g = (g ^ α) ^ k := by
    calc g ^ α * g = g ^ α * g ^ (1 : ℝ) := by rw [rpow_one]
      _ = g ^ (α + 1) := (rpow_add hg α 1).symm
      _ = g ^ (α * k) := by rw [hexp]
      _ = (g ^ α) ^ k := rpow_mul hg.le α k
  rw [reservoirVecField_def, reservoirVecField_def, firingRateVec_smul_of_pos hc,
    Matrix.mulVec_smul, one_smul, smul_add, smul_neg, smul_smul, hpow]

/-- Two-coupling vector-field scaling identity: for $g_1, g_2 > 0$ and $k \ne 1$, rescaling the
coupling-$g_1$ reservoir vector field by $(g_1 / g_2)^{1 / (k - 1)}$ yields the coupling-$g_2$
reservoir vector field evaluated at $(g_1 / g_2)^{1 / (k - 1)} \bm{z}$. -/
theorem smul_reservoirVecField_rescaled {k g₁ g₂ : ℝ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hk : k ≠ 1)
    {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (z : Fin N → ℝ) :
    (g₁ / g₂) ^ (1 / (k - 1)) • reservoirVecField k g₁ ω z =
      reservoirVecField k g₂ ω ((g₁ / g₂) ^ (1 / (k - 1)) • z) := by
  set α : ℝ := 1 / (k - 1)
  set q : ℝ := g₁ / g₂
  have hdiv : 0 < q := div_pos hg₁ hg₂
  have hc : 0 < q ^ α := rpow_pos_of_pos hdiv α
  have hexp : α + 1 = α * k := by
    have hid := inv_sub_one_add_one_sub_mul hk
    dsimp [α]
    rw [one_div]
    linarith
  have hpow : q ^ α * g₁ = g₂ * (q ^ α) ^ k := by
    have hg₁_eq : g₁ = g₂ * q := (mul_div_cancel₀ g₁ hg₂.ne').symm
    calc q ^ α * g₁ = g₂ * (q ^ α * q ^ (1 : ℝ)) := by
          rw [rpow_one, hg₁_eq]
          ring
      _ = g₂ * q ^ (α + 1) := by rw [← rpow_add hdiv α 1]
      _ = g₂ * q ^ (α * k) := by rw [hexp]
      _ = g₂ * (q ^ α) ^ k := by rw [rpow_mul hdiv.le α k]
  rw [reservoirVecField_def, reservoirVecField_def, firingRateVec_smul_of_pos hc,
    Matrix.mulVec_smul, smul_add, smul_neg, smul_smul, smul_smul, hpow]

/-- Two-coupling local trajectory equivalence: for $g_1, g_2 > 0$ and $k \ne 1$, a curve `z` solves
the initial reservoir ODE on `s` at coupling $g_1$ if and only if
$t \mapsto (g_1 / g_2)^{1 / (k - 1)} \bm{z}(t)$ solves the initial reservoir ODE on `s` at coupling
$g_2$. -/
theorem isReservoirSolOn_rescaled_iff {k g₁ g₂ : ℝ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hk : k ≠ 1)
    {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (z : ℝ → Fin N → ℝ) (s : Set ℝ) :
    IsReservoirSolOn k g₁ ω z s ↔
      IsReservoirSolOn k g₂ ω (fun t ↦ (g₁ / g₂) ^ (1 / (k - 1)) • z t) s := by
  set c : ℝ := (g₁ / g₂) ^ (1 / (k - 1))
  have hc : c ≠ 0 := (rpow_pos_of_pos (div_pos hg₁ hg₂) _).ne'
  rw [isReservoirSolOn_iff, isReservoirSolOn_iff]
  constructor
  · intro hz t ht
    have h : HasDerivWithinAt (fun u ↦ c • z u) (c • reservoirVecField k g₁ ω (z t)) s t :=
      (hz t ht).const_smul c
    rwa [smul_reservoirVecField_rescaled hg₁ hg₂ hk ω (z t)] at h
  · intro hy t ht
    have h : HasDerivWithinAt (fun u ↦ c⁻¹ • (c • z u))
        (c⁻¹ • reservoirVecField k g₂ ω (c • z t)) s t :=
      (hy t ht).const_smul c⁻¹
    have hfn : (fun u ↦ c⁻¹ • (c • z u)) = z := funext fun u ↦ inv_smul_smul₀ hc (z u)
    rwa [hfn, ← smul_reservoirVecField_rescaled hg₁ hg₂ hk ω (z t), inv_smul_smul₀ hc] at h

/-- Two-coupling global trajectory equivalence: for $g_1, g_2 > 0$ and $k \ne 1$, a curve `z`
globally solves the initial reservoir ODE at coupling $g_1$ if and only if
$t \mapsto (g_1 / g_2)^{1 / (k - 1)} \bm{z}(t)$ globally solves the initial reservoir ODE at
coupling $g_2$. -/
theorem isReservoirSol_rescaled_iff {k g₁ g₂ : ℝ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hk : k ≠ 1)
    {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (z : ℝ → Fin N → ℝ) :
    IsReservoirSol k g₁ ω z ↔
      IsReservoirSol k g₂ ω (fun t ↦ (g₁ / g₂) ^ (1 / (k - 1)) • z t) := by
  set c : ℝ := (g₁ / g₂) ^ (1 / (k - 1))
  have hc : c ≠ 0 := (rpow_pos_of_pos (div_pos hg₁ hg₂) _).ne'
  rw [isReservoirSol_iff, isReservoirSol_iff]
  constructor
  · intro hz t
    have h : HasDerivAt (fun u ↦ c • z u) (c • reservoirVecField k g₁ ω (z t)) t :=
      (hz t).const_smul c
    rwa [smul_reservoirVecField_rescaled hg₁ hg₂ hk ω (z t)] at h
  · intro hy t
    have h : HasDerivAt (fun u ↦ c⁻¹ • (c • z u))
        (c⁻¹ • reservoirVecField k g₂ ω (c • z t)) t :=
      (hy t).const_smul c⁻¹
    have hfn : (fun u ↦ c⁻¹ • (c • z u)) = z := funext fun u ↦ inv_smul_smul₀ hc (z u)
    rwa [hfn, ← smul_reservoirVecField_rescaled hg₁ hg₂ hk ω (z t), inv_smul_smul₀ hc] at h

/-- Rescaling equivalence to unit coupling on a time subset `s`: for $g > 0$ and $k \ne 1$, `z`
solves the initial reservoir ODE at coupling $g$ on `s` if and only if
$t \mapsto g^{1 / (k - 1)} \bm{z}(t)$ solves the unit-coupling reservoir ODE on `s`. -/
theorem lemma1_isReservoirSolOn_iff {k g : ℝ} (hg : 0 < g) (hk : k ≠ 1) {N : ℕ}
    (ω : Matrix (Fin N) (Fin N) ℝ) (z : ℝ → Fin N → ℝ) (s : Set ℝ) :
    IsReservoirSolOn k g ω z s ↔
      IsReservoirSolOn k 1 ω (fun t ↦ g ^ (1 / (k - 1)) • z t) s := by
  simpa only [div_one] using isReservoirSolOn_rescaled_iff hg zero_lt_one hk ω z s

/-- Global rescaling equivalence to unit coupling: for $g > 0$ and $k \ne 1$, `z` globally solves
the initial reservoir ODE at coupling $g$ if and only if $t \mapsto g^{1 / (k - 1)} \bm{z}(t)$
globally solves the unit-coupling reservoir ODE. -/
theorem lemma1_isReservoirSol_iff {k g : ℝ} (hg : 0 < g) (hk : k ≠ 1) {N : ℕ}
    (ω : Matrix (Fin N) (Fin N) ℝ) (z : ℝ → Fin N → ℝ) :
    IsReservoirSol k g ω z ↔
      IsReservoirSol k 1 ω (fun t ↦ g ^ (1 / (k - 1)) • z t) := by
  simpa only [div_one] using isReservoirSol_rescaled_iff hg zero_lt_one hk ω z

private lemma div_rpow_mul_swap_eq_one {g₁ g₂ : ℝ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (α : ℝ) :
    (g₂ / g₁) ^ α * (g₁ / g₂) ^ α = 1 := by
  rw [← mul_rpow (div_nonneg hg₂.le hg₁.le) (div_nonneg hg₁.le hg₂.le),
    div_mul_div_cancel₀ hg₁.ne', div_self hg₂.ne', one_rpow]

/-- Bundled equivalence between the space of local reservoir trajectories on `s` at coupling
$g_1 > 0$ and at coupling $g_2 > 0$ when $k \ne 1$, given by amplitude rescaling
$z \mapsto (t \mapsto (g_1 / g_2)^{1 / (k - 1)} \bm{z}(t))$. -/
noncomputable def reservoirSolOnEquiv {k g₁ g₂ : ℝ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hk : k ≠ 1)
    {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (s : Set ℝ) :
    {z // IsReservoirSolOn k g₁ ω z s} ≃ {y // IsReservoirSolOn k g₂ ω y s} where
  toFun z := ⟨fun t ↦ (g₁ / g₂) ^ (1 / (k - 1)) • z.1 t,
    (isReservoirSolOn_rescaled_iff hg₁ hg₂ hk ω z.1 s).mp z.2⟩
  invFun y := ⟨fun t ↦ (g₂ / g₁) ^ (1 / (k - 1)) • y.1 t,
    (isReservoirSolOn_rescaled_iff hg₂ hg₁ hk ω y.1 s).mp y.2⟩
  left_inv z := by
    ext t i
    dsimp only
    rw [smul_smul, div_rpow_mul_swap_eq_one hg₁ hg₂, one_smul]
  right_inv y := by
    ext t i
    dsimp only
    rw [smul_smul, div_rpow_mul_swap_eq_one hg₂ hg₁, one_smul]

@[simp, grind =]
theorem reservoirSolOnEquiv_apply {k g₁ g₂ : ℝ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hk : k ≠ 1)
    {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (s : Set ℝ)
    (z : {z // IsReservoirSolOn k g₁ ω z s}) :
    (reservoirSolOnEquiv hg₁ hg₂ hk ω s z : ℝ → Fin N → ℝ) =
      fun t ↦ (g₁ / g₂) ^ (1 / (k - 1)) • z.1 t :=
  rfl

@[simp, grind =]
theorem reservoirSolOnEquiv_symm_apply {k g₁ g₂ : ℝ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hk : k ≠ 1)
    {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (s : Set ℝ)
    (y : {y // IsReservoirSolOn k g₂ ω y s}) :
    ((reservoirSolOnEquiv hg₁ hg₂ hk ω s).symm y : ℝ → Fin N → ℝ) =
      fun t ↦ (g₂ / g₁) ^ (1 / (k - 1)) • y.1 t :=
  rfl

/-- Reversing the coupling order in `Papers.arxiv_2512_01006.reservoirSolOnEquiv` yields its
inverse equivalence. -/
theorem reservoirSolOnEquiv_symm {k g₁ g₂ : ℝ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hk : k ≠ 1)
    {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (s : Set ℝ) :
    (reservoirSolOnEquiv hg₁ hg₂ hk ω s).symm = reservoirSolOnEquiv hg₂ hg₁ hk ω s :=
  rfl

/-- Bundled equivalence between the space of global reservoir trajectories at coupling $g_1 > 0$
and at coupling $g_2 > 0$ when $k \ne 1$, given by amplitude rescaling
$z \mapsto (t \mapsto (g_1 / g_2)^{1 / (k - 1)} \bm{z}(t))$. -/
noncomputable def reservoirSolEquiv {k g₁ g₂ : ℝ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hk : k ≠ 1)
    {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) :
    {z // IsReservoirSol k g₁ ω z} ≃ {y // IsReservoirSol k g₂ ω y} where
  toFun z := ⟨fun t ↦ (g₁ / g₂) ^ (1 / (k - 1)) • z.1 t,
    (isReservoirSol_rescaled_iff hg₁ hg₂ hk ω z.1).mp z.2⟩
  invFun y := ⟨fun t ↦ (g₂ / g₁) ^ (1 / (k - 1)) • y.1 t,
    (isReservoirSol_rescaled_iff hg₂ hg₁ hk ω y.1).mp y.2⟩
  left_inv z := by
    ext t i
    dsimp only
    rw [smul_smul, div_rpow_mul_swap_eq_one hg₁ hg₂, one_smul]
  right_inv y := by
    ext t i
    dsimp only
    rw [smul_smul, div_rpow_mul_swap_eq_one hg₂ hg₁, one_smul]

@[simp, grind =]
theorem reservoirSolEquiv_apply {k g₁ g₂ : ℝ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hk : k ≠ 1)
    {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (z : {z // IsReservoirSol k g₁ ω z}) :
    (reservoirSolEquiv hg₁ hg₂ hk ω z : ℝ → Fin N → ℝ) =
      fun t ↦ (g₁ / g₂) ^ (1 / (k - 1)) • z.1 t :=
  rfl

@[simp, grind =]
theorem reservoirSolEquiv_symm_apply {k g₁ g₂ : ℝ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hk : k ≠ 1)
    {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (y : {y // IsReservoirSol k g₂ ω y}) :
    ((reservoirSolEquiv hg₁ hg₂ hk ω).symm y : ℝ → Fin N → ℝ) =
      fun t ↦ (g₂ / g₁) ^ (1 / (k - 1)) • y.1 t :=
  rfl

/-- Reversing the coupling order in `Papers.arxiv_2512_01006.reservoirSolEquiv` yields its
inverse equivalence. -/
theorem reservoirSolEquiv_symm {k g₁ g₂ : ℝ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hk : k ≠ 1)
    {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) :
    (reservoirSolEquiv hg₁ hg₂ hk ω).symm = reservoirSolEquiv hg₂ hg₁ hk ω :=
  rfl

/-! ## Qualitative Dynamical Invariance Across Positive Couplings -/

/-- Predicate asserting that `zEq : Fin N → ℝ` is an equilibrium point of the initial (untrained)
threshold power-law reservoir $\dot{\bm{z}} = -\bm{z} + g\,\bm{\omega} f_k(\bm{z})$. -/
def IsReservoirEquilibrium (k g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (zEq : Fin N → ℝ) : Prop :=
  reservoirVecField k g ω zEq = 0

/-- Defining equality for `Papers.arxiv_2512_01006.IsReservoirEquilibrium`. -/
theorem isReservoirEquilibrium_def (k g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (zEq : Fin N → ℝ) :
    IsReservoirEquilibrium k g ω zEq = (reservoirVecField k g ω zEq = 0) :=
  rfl

@[simp, grind =]
theorem isReservoirEquilibrium_iff {k g : ℝ} {N : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    {zEq : Fin N → ℝ} :
    IsReservoirEquilibrium k g ω zEq ↔ reservoirVecField k g ω zEq = 0 :=
  Iff.rfl

/-- The non-firing state $\bm{z} = 0$ is an equilibrium point of the initial reservoir for all
exponents $k$, coupling strengths $g$, and weight matrices $\bm{\omega}$. -/
theorem isReservoirEquilibrium_zero (k g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) :
    IsReservoirEquilibrium k g ω 0 := by
  simp

/-- A state `zEq` is an equilibrium of the initial reservoir if and only if the constant trajectory
`fun _ ↦ zEq` globally solves the initial reservoir ODE. -/
theorem isReservoirEquilibrium_iff_const_sol {k g : ℝ} {N : ℕ}
    (ω : Matrix (Fin N) (Fin N) ℝ) (zEq : Fin N → ℝ) :
    IsReservoirEquilibrium k g ω zEq ↔ IsReservoirSol k g ω (fun _ ↦ zEq) := by
  rw [isReservoirEquilibrium_iff, isReservoirSol_iff]
  constructor
  · intro h t
    rw [h]
    exact hasDerivAt_const t zEq
  · intro h
    exact (h 0).unique (hasDerivAt_const 0 zEq)

/-- Rescaling invariance of reservoir equilibria: for $g_1, g_2 > 0$ and $k \ne 1$, `zEq` is an
equilibrium at coupling $g_1$ if and only if $(g_1 / g_2)^{1 / (k - 1)} \bm{z}_{\mathrm{eq}}$ is an
equilibrium at coupling $g_2$. -/
theorem isReservoirEquilibrium_rescaled_iff {k g₁ g₂ : ℝ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hk : k ≠ 1) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (zEq : Fin N → ℝ) :
    IsReservoirEquilibrium k g₁ ω zEq ↔
      IsReservoirEquilibrium k g₂ ω ((g₁ / g₂) ^ (1 / (k - 1)) • zEq) := by
  have hc : (g₁ / g₂) ^ (1 / (k - 1)) ≠ 0 := (rpow_pos_of_pos (div_pos hg₁ hg₂) _).ne'
  rw [isReservoirEquilibrium_iff, isReservoirEquilibrium_iff,
    ← smul_reservoirVecField_rescaled hg₁ hg₂ hk, smul_eq_zero_iff_right hc]

/-- Rescaling invariance of periodic reservoir trajectories: for $g_1, g_2 > 0$, $k \ne 1$, and any
period $P \in \mathbb{R}$, a curve `z` is a $P$-periodic global reservoir solution at coupling
$g_1$ if and only if $t \mapsto (g_1 / g_2)^{1 / (k - 1)} \bm{z}(t)$ is a $P$-periodic global
reservoir solution at coupling $g_2$. -/
theorem isReservoirSol_and_periodic_rescaled_iff {k g₁ g₂ : ℝ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hk : k ≠ 1) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (z : ℝ → Fin N → ℝ) (P : ℝ) :
    IsReservoirSol k g₁ ω z ∧ Function.Periodic z P ↔
      IsReservoirSol k g₂ ω (fun t ↦ (g₁ / g₂) ^ (1 / (k - 1)) • z t) ∧
        Function.Periodic (fun t ↦ (g₁ / g₂) ^ (1 / (k - 1)) • z t) P := by
  refine and_congr (isReservoirSol_rescaled_iff hg₁ hg₂ hk ω z) ?_
  set c : ℝ := (g₁ / g₂) ^ (1 / (k - 1))
  have hc : c ≠ 0 := (rpow_pos_of_pos (div_pos hg₁ hg₂) _).ne'
  constructor
  · intro hp t
    exact congrArg (c • ·) (hp t)
  · intro hp t
    simpa only [inv_smul_smul₀ hc] using congrArg (c⁻¹ • ·) (hp t)

/-- Forward Lyapunov stability of an equilibrium `zEq` of the initial reservoir on $[0, \infty)$:
`zEq` is a reservoir equilibrium and for every $\varepsilon > 0$ there exists $\delta > 0$ such
that every forward reservoir solution on $[0, \infty)$ starting within norm distance $\delta$ of
`zEq` remains within norm distance $\varepsilon$ of `zEq` for all $t \ge 0$. -/
def IsLyapunovStableReservoirEq (k g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (zEq : Fin N → ℝ) : Prop :=
  IsReservoirEquilibrium k g ω zEq ∧
    ∀ ε > 0, ∃ δ > 0, ∀ z : ℝ → Fin N → ℝ,
      IsReservoirSolOn k g ω z (Set.Ici 0) → ‖z 0 - zEq‖ < δ → ∀ t ≥ 0, ‖z t - zEq‖ < ε

/-- Defining equality for `Papers.arxiv_2512_01006.IsLyapunovStableReservoirEq`. -/
theorem isLyapunovStableReservoirEq_def (k g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (zEq : Fin N → ℝ) :
    IsLyapunovStableReservoirEq k g ω zEq =
      (IsReservoirEquilibrium k g ω zEq ∧
        ∀ ε > 0, ∃ δ > 0, ∀ z : ℝ → Fin N → ℝ,
          IsReservoirSolOn k g ω z (Set.Ici 0) → ‖z 0 - zEq‖ < δ → ∀ t ≥ 0, ‖z t - zEq‖ < ε) :=
  rfl

private lemma isLyapunovStableReservoirEq_rescaled_imp {k g₁ g₂ : ℝ} (hg₁ : 0 < g₁)
    (hg₂ : 0 < g₂) (hk : k ≠ 1) {N : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ} {zEq : Fin N → ℝ}
    (h : IsLyapunovStableReservoirEq k g₁ ω zEq) :
    IsLyapunovStableReservoirEq k g₂ ω ((g₁ / g₂) ^ (1 / (k - 1)) • zEq) := by
  set α : ℝ := 1 / (k - 1)
  set c : ℝ := (g₁ / g₂) ^ α
  set c' : ℝ := (g₂ / g₁) ^ α
  have hc : 0 < c := rpow_pos_of_pos (div_pos hg₁ hg₂) α
  have hc' : 0 < c' := rpow_pos_of_pos (div_pos hg₂ hg₁) α
  have hcc' : c * c' = 1 := div_rpow_mul_swap_eq_one hg₂ hg₁ α
  have hc'c : c' * c = 1 := div_rpow_mul_swap_eq_one hg₁ hg₂ α
  refine ⟨(isReservoirEquilibrium_rescaled_iff hg₁ hg₂ hk ω zEq).mp h.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := h.2 (c' * ε) (mul_pos hc' hε)
  refine ⟨c * δ, mul_pos hc hδ_pos, fun y hy hy0 t ht ↦ ?_⟩
  let z : ℝ → Fin N → ℝ := fun s ↦ c' • y s
  have hz : IsReservoirSolOn k g₁ ω z (Set.Ici 0) :=
    (isReservoirSolOn_rescaled_iff hg₂ hg₁ hk ω y (Set.Ici 0)).mp hy
  have hz0 : ‖z 0 - zEq‖ < δ := by
    have heq : z 0 - zEq = c' • (y 0 - c • zEq) := by
      simp [z, smul_sub, smul_smul, hc'c]
    rw [heq, norm_smul, Real.norm_of_nonneg hc'.le]
    calc c' * ‖y 0 - c • zEq‖ < c' * (c * δ) := mul_lt_mul_of_pos_left hy0 hc'
      _ = (c' * c) * δ := (mul_assoc c' c δ).symm
      _ = δ := by rw [hc'c, one_mul]
  have hzt := hδ z hz hz0 t ht
  have heqt : y t - c • zEq = c • (z t - zEq) := by
    simp [z, smul_sub, smul_smul, hcc']
  rw [heqt, norm_smul, Real.norm_of_nonneg hc.le]
  calc c * ‖z t - zEq‖ < c * (c' * ε) := mul_lt_mul_of_pos_left hzt hc
    _ = (c * c') * ε := (mul_assoc c c' ε).symm
    _ = ε := by rw [hcc', one_mul]

/-- Rescaling invariance of forward Lyapunov stability: for $g_1, g_2 > 0$ and $k \ne 1$, an
equilibrium `zEq` is Lyapunov stable at coupling $g_1$ if and only if
$(g_1 / g_2)^{1 / (k - 1)} \bm{z}_{\mathrm{eq}}$ is Lyapunov stable at coupling $g_2$. -/
theorem isLyapunovStableReservoirEq_rescaled_iff {k g₁ g₂ : ℝ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hk : k ≠ 1) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (zEq : Fin N → ℝ) :
    IsLyapunovStableReservoirEq k g₁ ω zEq ↔
      IsLyapunovStableReservoirEq k g₂ ω ((g₁ / g₂) ^ (1 / (k - 1)) • zEq) := by
  constructor
  · exact isLyapunovStableReservoirEq_rescaled_imp hg₁ hg₂ hk
  · intro h
    simpa only [smul_smul, div_rpow_mul_swap_eq_one hg₁ hg₂, one_smul] using
      isLyapunovStableReservoirEq_rescaled_imp hg₂ hg₁ hk h

/-- Coupling-independence of origin instability: for $k \ne 1$ and $g_1, g_2 > 0$, the non-firing
equilibrium $\bm{z} = 0$ fails to be Lyapunov stable at coupling $g_1$ if and only if it fails to
be Lyapunov stable at coupling $g_2$. -/
theorem not_isLyapunovStableReservoirEq_zero_iff {k g₁ g₂ : ℝ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hk : k ≠ 1) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) :
    ¬ IsLyapunovStableReservoirEq k g₁ ω 0 ↔ ¬ IsLyapunovStableReservoirEq k g₂ ω 0 := by
  refine not_congr ?_
  simpa only [smul_zero] using isLyapunovStableReservoirEq_rescaled_iff hg₁ hg₂ hk ω 0

/-- Forward basin of attraction of `zEq` for the initial reservoir: the set of initial states
`z₀ : Fin N → ℝ` admitting at least one forward trajectory on $[0, \infty)$ and such that every
forward reservoir trajectory on $[0, \infty)$ starting at `z₀` converges to `zEq` as
$t \to +\infty$. -/
def reservoirBasinOfAttraction (k g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (zEq : Fin N → ℝ) : Set (Fin N → ℝ) :=
  {z₀ | (∃ z, z 0 = z₀ ∧ IsReservoirSolOn k g ω z (Set.Ici 0)) ∧
    ∀ z, z 0 = z₀ → IsReservoirSolOn k g ω z (Set.Ici 0) →
      Filter.Tendsto z Filter.atTop (nhds zEq)}

/-- Defining formula for `Papers.arxiv_2512_01006.reservoirBasinOfAttraction`. -/
theorem reservoirBasinOfAttraction_def (k g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (zEq : Fin N → ℝ) :
    reservoirBasinOfAttraction k g ω zEq =
      {z₀ | (∃ z, z 0 = z₀ ∧ IsReservoirSolOn k g ω z (Set.Ici 0)) ∧
        ∀ z, z 0 = z₀ → IsReservoirSolOn k g ω z (Set.Ici 0) →
          Filter.Tendsto z Filter.atTop (nhds zEq)} :=
  rfl

@[simp, grind =]
theorem mem_reservoirBasinOfAttraction_iff {k g : ℝ} {N : ℕ}
    {ω : Matrix (Fin N) (Fin N) ℝ} {zEq z₀ : Fin N → ℝ} :
    z₀ ∈ reservoirBasinOfAttraction k g ω zEq ↔
      (∃ z, z 0 = z₀ ∧ IsReservoirSolOn k g ω z (Set.Ici 0)) ∧
        ∀ z, z 0 = z₀ → IsReservoirSolOn k g ω z (Set.Ici 0) →
          Filter.Tendsto z Filter.atTop (nhds zEq) :=
  Iff.rfl

private lemma image_reservoirBasinOfAttraction_subset_rescaled {k g₁ g₂ : ℝ} (hg₁ : 0 < g₁)
    (hg₂ : 0 < g₂) (hk : k ≠ 1) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (zEq : Fin N → ℝ) :
    (fun z ↦ (g₁ / g₂) ^ (1 / (k - 1)) • z) '' reservoirBasinOfAttraction k g₁ ω zEq ⊆
      reservoirBasinOfAttraction k g₂ ω ((g₁ / g₂) ^ (1 / (k - 1)) • zEq) := by
  set α : ℝ := 1 / (k - 1)
  set c : ℝ := (g₁ / g₂) ^ α
  set c' : ℝ := (g₂ / g₁) ^ α
  have hc'c : c' * c = 1 := div_rpow_mul_swap_eq_one hg₁ hg₂ α
  have hcc' : c * c' = 1 := div_rpow_mul_swap_eq_one hg₂ hg₁ α
  rintro _ ⟨z₀, ⟨⟨z, hz0, hzsol⟩, hconv⟩, rfl⟩
  refine ⟨⟨fun t ↦ c • z t, congrArg (c • ·) hz0,
    (isReservoirSolOn_rescaled_iff hg₁ hg₂ hk ω z (Set.Ici 0)).mp hzsol⟩, ?_⟩
  intro y hy0 hysol
  have hz'sol : IsReservoirSolOn k g₁ ω (fun t ↦ c' • y t) (Set.Ici 0) :=
    (isReservoirSolOn_rescaled_iff hg₂ hg₁ hk ω y (Set.Ici 0)).mp hysol
  have hz'0 : (fun t ↦ c' • y t) 0 = z₀ := by
    simp [hy0, smul_smul, hc'c]
  have htend := ((continuous_const_smul c).tendsto zEq).comp (hconv _ hz'0 hz'sol)
  simpa only [Function.comp_def, smul_smul, hcc', one_smul] using htend

/-- Basin-of-attraction scaling identity: for $g_1, g_2 > 0$ and $k \ne 1$, the basin of attraction
of the rescaled state $(g_1 / g_2)^{1 / (k - 1)} \bm{z}_{\mathrm{eq}}$ at coupling $g_2$ is the
image under $\bm{z} \mapsto (g_1 / g_2)^{1 / (k - 1)} \bm{z}$ of the basin of attraction of `zEq`
at coupling $g_1$. -/
theorem reservoirBasinOfAttraction_rescaled {k g₁ g₂ : ℝ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hk : k ≠ 1) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (zEq : Fin N → ℝ) :
    reservoirBasinOfAttraction k g₂ ω ((g₁ / g₂) ^ (1 / (k - 1)) • zEq) =
      (fun z ↦ (g₁ / g₂) ^ (1 / (k - 1)) • z) '' reservoirBasinOfAttraction k g₁ ω zEq := by
  refine Subset.antisymm ?_ (image_reservoirBasinOfAttraction_subset_rescaled hg₁ hg₂ hk ω zEq)
  intro y₀ hy₀
  have himg := image_reservoirBasinOfAttraction_subset_rescaled hg₂ hg₁ hk ω
    ((g₁ / g₂) ^ (1 / (k - 1)) • zEq) ⟨y₀, hy₀, rfl⟩
  rw [smul_smul, div_rpow_mul_swap_eq_one hg₁ hg₂, one_smul] at himg
  refine ⟨(g₂ / g₁) ^ (1 / (k - 1)) • y₀, himg, ?_⟩
  dsimp only
  rw [smul_smul, div_rpow_mul_swap_eq_one hg₂ hg₁, one_smul]

/-- Positive scalar rescaling cancels out of asymptotic exponential trajectory-separation
(Lyapunov) rates: for any $c > 0$ and trajectories `z₁`, `z₂` that are eventually distinct as
$t \to +\infty$, the difference between $t^{-1} \log \|c \bm{z}_1(t) - c \bm{z}_2(t)\|$ and
$t^{-1} \log \|\bm{z}_1(t) - \bm{z}_2(t)\|$ tends to $0$ as $t \to +\infty$. -/
theorem tendsto_lyapunovRate_sub_zero_of_smul {c : ℝ} (hc : 0 < c) {N : ℕ}
    {z₁ z₂ : ℝ → Fin N → ℝ} (hne : ∀ᶠ t in Filter.atTop, z₁ t ≠ z₂ t) :
    Filter.Tendsto
      (fun t : ℝ ↦ t⁻¹ * Real.log ‖c • z₁ t - c • z₂ t‖ - t⁻¹ * Real.log ‖z₁ t - z₂ t‖)
      Filter.atTop (nhds 0) := by
  have hev : (fun t : ℝ ↦ t⁻¹ * Real.log ‖c • z₁ t - c • z₂ t‖ - t⁻¹ * Real.log ‖z₁ t - z₂ t‖) =ᶠ[
      Filter.atTop] fun t : ℝ ↦ t⁻¹ * Real.log c := by
    filter_upwards [hne] with t ht
    have hnorm : ‖z₁ t - z₂ t‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr ht)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc.le, Real.log_mul hc.ne' hnorm]
    ring
  have hlim : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log c) Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using tendsto_inv_atTop_zero.mul_const (Real.log c)
  exact hlim.congr' hev.symm

/-- Transport of eventually distinct forward reservoir trajectories and their asymptotic
logarithmic separation rate from coupling $g_1 > 0$ to coupling $g_2 > 0$ for $k \ne 1$: the
rescaled curves $t \mapsto (g_1 / g_2)^{1 / (k - 1)} \bm{z}_i(t)$ solve the coupling-$g_2$
reservoir ODE on $[0, \infty)$ and have the same asymptotic exponential separation rate as `z₁`,
`z₂`. -/
theorem isReservoirSolOn_and_tendsto_lyapunovRate_rescaled {k g₁ g₂ : ℝ} (hg₁ : 0 < g₁)
    (hg₂ : 0 < g₂) (hk : k ≠ 1) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    {z₁ z₂ : ℝ → Fin N → ℝ} (hz₁ : IsReservoirSolOn k g₁ ω z₁ (Set.Ici 0))
    (hz₂ : IsReservoirSolOn k g₁ ω z₂ (Set.Ici 0))
    (hne : ∀ᶠ t in Filter.atTop, z₁ t ≠ z₂ t) :
    IsReservoirSolOn k g₂ ω (fun t ↦ (g₁ / g₂) ^ (1 / (k - 1)) • z₁ t) (Set.Ici 0) ∧
      IsReservoirSolOn k g₂ ω (fun t ↦ (g₁ / g₂) ^ (1 / (k - 1)) • z₂ t) (Set.Ici 0) ∧
      Filter.Tendsto
        (fun t : ℝ ↦
          t⁻¹ * Real.log ‖(g₁ / g₂) ^ (1 / (k - 1)) • z₁ t - (g₁ / g₂) ^ (1 / (k - 1)) • z₂ t‖ -
            t⁻¹ * Real.log ‖z₁ t - z₂ t‖)
        Filter.atTop (nhds 0) :=
  ⟨(isReservoirSolOn_rescaled_iff hg₁ hg₂ hk ω z₁ (Set.Ici 0)).mp hz₁,
    (isReservoirSolOn_rescaled_iff hg₁ hg₂ hk ω z₂ (Set.Ici 0)).mp hz₂,
    tendsto_lyapunovRate_sub_zero_of_smul (rpow_pos_of_pos (div_pos hg₁ hg₂) _) hne⟩

end Papers.arxiv_2512_01006
