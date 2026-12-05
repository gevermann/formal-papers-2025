module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Clemens
   Thalhammer, Alexander Uhlmann, "Competing edge and bulk localisation in non-reciprocal
   disordered systems", arXiv:2507.02096 (v2), https://arxiv.org/abs/2507.02096v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Nonreciprocal Subwavelength Resonator Arrays and Gauge Capacitance Symmetrisation

Formalization of Sections 2.1 and 2.2 of Ammari, Barandun, Thalhammer, and
Uhlmann, *Competing edge and bulk localisation in non-reciprocal disordered systems*
(`arXiv:2507.02096v2`).

## Main declarations

- `zeta`, `zeta_pos`, `zeta_neg_div_zeta`: the gauge capacitance factor
  $\zeta(z) = z / (1 - e^{-z}) > 0$ and its reflection ratio
  $\zeta(-z) / \zeta(z) = e^{-z}$.
- `ResonatorChain`, `ResonatorChain.leftEndpoint`, `ResonatorChain.rightEndpoint`: one-dimensional
  chain of $N$ disjoint subwavelength resonators with lengths $\ell_i > 0$, spacings $s_i > 0$,
  wave speeds $v_i > 0$, and imaginary gauge potentials $\gamma_i \in \mathbb{R}$.
- `ResonatorChain.gaugeCapacitanceMatrix`,
  `ResonatorChain.materialMatrix`, `ResonatorChain.genGaugeCapacitanceMatrix`:
  gauge capacitance matrix $C^\gamma$, material matrix
  $V$, and generalised gauge capacitance matrix
  $\mathcal{C}^\gamma = V C^\gamma$.
- `ResonatorChain.symmGaugeCapacitanceMatrix`, `ResonatorChain.transformMatrix`,
  `ResonatorChain.transformMatrix_inv_mul_gaugeCapacitance_mul`,
  `ResonatorChain.eigenvector_symm_iff`, `ResonatorChain.transformWeight_eq_exp_decay`,
  `ResonatorChain.symmWeightedCapacitance`:
  symmetrised gauge capacitance matrix $J^\gamma$, diagonal similarity
  $J^\gamma = R^{-1} C^\gamma R$, exponential decay formula, and symmetric similarity
  $V^{1/2} J^\gamma V^{1/2} \sim \mathcal{C}^\gamma$.

## Source correspondence

- `\label{def:zeta}`, `\label{eq:ch}`: Section 2.1
  (`IsCoupledResonanceSolution` and `IsCapacitancePotential` are formalized in
  `Papers.arxiv_2507_02096.CapacitancePotential`, and high-contrast asymptotics
  `\label{thm:gauge}` in `Papers.arxiv_2507_02096.ResonanceAsymptotics`).
- `\label{eq:symmcapmat}`, `\label{eq:rdecay}`: Section 2.2.

## Formalization notes

- The gauge capacitance factor and gauge capacitance matrix are extended continuously by
  $\zeta(0) = 1$ for all
  $\gamma \in \mathbb{R}^N$, avoiding any $\gamma \ne 0$ restriction (`main.tex:156`) and
  strictly generalizing the standing paper assumption $\gamma_i > 0$ (`main.tex:128`); see
  `Papers/arxiv_2507_02096/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2507_02096

/-! ### Gauge Capacitance Factor `\zeta(z)` -/

/-- The gauge capacitance function $\zeta(z) = z / (1 - e^{-z})$ extended continuously by
$\zeta(0) = 1$. -/
def zeta (z : ℝ) : ℝ :=
  if z = 0 then 1 else z / (1 - Real.exp (-z))

/-- Definitional formula for `zeta`. -/
lemma zeta_def (z : ℝ) :
    zeta z = if z = 0 then 1 else z / (1 - Real.exp (-z)) := by rfl

/-- Evaluation of `zeta` at `0`. -/
@[simp] lemma zeta_zero : zeta 0 = 1 := by simp [zeta_def]

/-- Evaluation of `zeta` at a nonzero argument `z ≠ 0`. -/
lemma zeta_of_ne_zero {z : ℝ} (hz : z ≠ 0) :
    zeta z = z / (1 - Real.exp (-z)) := by simp [zeta_def, hz]

/-- Strict positivity $\zeta(z) > 0$ for every $z \in \mathbb{R}$. -/
theorem zeta_pos (z : ℝ) : 0 < zeta z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [zeta_of_ne_zero hz]
    rcases lt_trichotomy z 0 with hlt | rfl | hgt
    · have hexp : 1 < Real.exp (-z) := Real.one_lt_exp_iff.mpr (neg_pos.mpr hlt)
      exact div_pos_of_neg_of_neg hlt (sub_neg.mpr hexp)
    · exact absurd rfl hz
    · have hexp : Real.exp (-z) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hgt)
      exact div_pos hgt (sub_pos.mpr hexp)

/-- Nonvanishing $\zeta(z) \ne 0$ for every $z \in \mathbb{R}$. -/
lemma zeta_ne_zero (z : ℝ) : zeta z ≠ 0 := (zeta_pos z).ne'

/-- Reflection ratio $\zeta(-z) / \zeta(z) = e^{-z}$ for all $z \in \mathbb{R}$. -/
theorem zeta_neg_div_zeta (z : ℝ) : zeta (-z) / zeta z = Real.exp (-z) := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
    rw [zeta_of_ne_zero hnz, zeta_of_ne_zero hz, neg_neg, Real.exp_neg]
    have he0 : Real.exp z ≠ 0 := Real.exp_ne_zero z
    have h1 : 1 - Real.exp z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      rcases lt_trichotomy z 0 with hlt | rfl | hgt
      · linarith [Real.exp_lt_one_iff.mpr hlt]
      · exact hz rfl
      · linarith [Real.one_lt_exp_iff.mpr hgt]
    have h2 : 1 - (Real.exp z)⁻¹ ≠ 0 := by
      intro h
      apply h1
      have hinv : (Real.exp z)⁻¹ = 1 := (sub_eq_zero.mp h).symm
      exact sub_eq_zero.mpr (inv_eq_one.mp hinv).symm
    field_simp [hz, he0, h1, h2]
    ring

/-- Multiplicative form $\zeta(-z) = e^{-z} \zeta(z)$ for all $z \in \mathbb{R}$. -/
lemma zeta_neg_eq_exp_mul_zeta (z : ℝ) : zeta (-z) = Real.exp (-z) * zeta z := by
  rw [← zeta_neg_div_zeta z, div_mul_cancel₀ _ (zeta_ne_zero z)]

/-- Product identity $\zeta(z) \zeta(-z) = e^{-z} \zeta(z)^2$. -/
lemma zeta_mul_zeta_neg (z : ℝ) : zeta z * zeta (-z) = Real.exp (-z) * zeta z ^ 2 := by
  rw [zeta_neg_eq_exp_mul_zeta]; ring

/-! ### Resonator Chains, Coupled ODEs, and Gauge Capacitance Matrices -/

/-- A one-dimensional chain of $N$ disjoint subwavelength resonators $D_i = (x_i^{\mathsf{L}},
x_i^{\mathsf{R}})$ characterized by lengths $\ell_i > 0$, spacings $s_i > 0$, wave speeds
$v_i > 0$, and imaginary gauge potentials $\gamma_i \in \mathbb{R}$. -/
@[ext] structure ResonatorChain (N : ℕ) where
  /-- Resonator lengths $\ell_i > 0$. -/
  ell : Fin N → ℝ
  /-- Spacings $s_i > 0$ after each resonator ($s_{N-1}$ serves as right boundary spacing). -/
  spacing : Fin N → ℝ
  /-- Wave speeds $v_i > 0$ inside the resonators. -/
  speed : Fin N → ℝ
  /-- Imaginary gauge potentials $\gamma_i \in \mathbb{R}$ inside the resonators. -/
  gamma : Fin N → ℝ
  /-- Positivity of resonator lengths. -/
  ell_pos : ∀ i, 0 < ell i
  /-- Positivity of inter-resonator spacings. -/
  spacing_pos : ∀ i, 0 < spacing i
  /-- Positivity of wave speeds. -/
  speed_pos : ∀ i, 0 < speed i

namespace ResonatorChain

variable {N : ℕ} (c : ResonatorChain N)

/-- Left extremity $x_i^{\mathsf{L}}$ of the $i$-th resonator, anchored at
$x_0^{\mathsf{L}} = 0$. -/
def leftEndpoint (i : Fin N) : ℝ :=
  ∑ j ∈ Finset.filter (· < i) Finset.univ, (c.ell j + c.spacing j)

lemma leftEndpoint_def (i : Fin N) :
    c.leftEndpoint i =
      ∑ j ∈ Finset.filter (· < i) Finset.univ, (c.ell j + c.spacing j) := by rfl

/-- Right extremity $x_i^{\mathsf{R}} = x_i^{\mathsf{L}} + \ell_i$ of the $i$-th resonator. -/
def rightEndpoint (i : Fin N) : ℝ :=
  c.leftEndpoint i + c.ell i

lemma rightEndpoint_def (i : Fin N) :
    c.rightEndpoint i = c.leftEndpoint i + c.ell i := by rfl

/-- The $i$-th open resonator interval $D_i = (x_i^{\mathsf{L}}, x_i^{\mathsf{R}})$. -/
def resonatorInterval (i : Fin N) : Set ℝ :=
  Set.Ioo (c.leftEndpoint i) (c.rightEndpoint i)

lemma resonatorInterval_def (i : Fin N) :
    c.resonatorInterval i = Set.Ioo (c.leftEndpoint i) (c.rightEndpoint i) := by rfl

/-- The union $\mathcal{D} = \bigcup_{i=1}^N D_i$ of all subwavelength resonators. -/
def domain : Set ℝ :=
  ⋃ i : Fin N, c.resonatorInterval i

lemma domain_def : c.domain = ⋃ i : Fin N, c.resonatorInterval i := by rfl

/-- The first resonator starts at the origin $x_0^{\mathsf{L}} = 0$. -/
lemma leftEndpoint_zero (hN : 0 < N) : c.leftEndpoint ⟨0, hN⟩ = 0 := by
  have hempty : Finset.filter (· < (⟨0, hN⟩ : Fin N)) Finset.univ = ∅ := by
    ext j; simp [Fin.lt_def]
  simp [leftEndpoint, hempty]

/-- Every resonator has strictly positive length $x_i^{\mathsf{L}} < x_i^{\mathsf{R}}$. -/
lemma leftEndpoint_lt_rightEndpoint (i : Fin N) : c.leftEndpoint i < c.rightEndpoint i := by
  rw [rightEndpoint]; linarith [c.ell_pos i]

/-- Successive resonators are separated by $x_{i+1}^{\mathsf{L}} - x_i^{\mathsf{R}} = s_i > 0$. -/
lemma leftEndpoint_succ_eq (i : ℕ) (hi : i + 1 < N) :
    c.leftEndpoint ⟨i + 1, hi⟩ = c.rightEndpoint ⟨i, Nat.lt_of_succ_lt hi⟩ +
      c.spacing ⟨i, Nat.lt_of_succ_lt hi⟩ := by
  have hsplit : Finset.filter (· < (⟨i + 1, hi⟩ : Fin N)) Finset.univ =
      insert ⟨i, Nat.lt_of_succ_lt hi⟩
        (Finset.filter (· < (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin N)) Finset.univ) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      Fin.ext_iff]
    omega
  rw [leftEndpoint, hsplit, Finset.sum_insert]
  · simp [rightEndpoint, leftEndpoint]; ring
  · simp [Fin.lt_def]

/-- Strict ordering $x_i^{\mathsf{R}} < x_{i+1}^{\mathsf{L}}$ between adjacent resonators. -/
lemma rightEndpoint_lt_leftEndpoint_succ (i : ℕ) (hi : i + 1 < N) :
    c.rightEndpoint ⟨i, Nat.lt_of_succ_lt hi⟩ < c.leftEndpoint ⟨i + 1, hi⟩ := by
  rw [c.leftEndpoint_succ_eq i hi]
  linarith [c.spacing_pos ⟨i, Nat.lt_of_succ_lt hi⟩]

/-- The tridiagonal gauge capacitance matrix $C^\gamma \in \mathbb{R}^{N \times N}$ with negative
off-diagonal coupling entries on adjacent sites $j = i \pm 1$. -/
def gaugeCapacitanceMatrix : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if _hN : N ≤ 1 then 0
    else if _hi : (i : ℕ) = (j : ℕ) then
      if _h0 : (i : ℕ) = 0 then
        zeta (c.gamma i * c.ell i) / c.spacing i
      else if _hlast : (i : ℕ) = N - 1 then
        zeta (-c.gamma i * c.ell i) / c.spacing ⟨(i : ℕ) - 1, by omega⟩
      else
        zeta (-c.gamma i * c.ell i) / c.spacing ⟨(i : ℕ) - 1, by omega⟩ +
          zeta (c.gamma i * c.ell i) / c.spacing i
    else if _hsup : (i : ℕ) + 1 = (j : ℕ) then
      -(zeta (c.gamma i * c.ell i) / c.spacing i)
    else if _hsub : (j : ℕ) + 1 = (i : ℕ) then
      -(zeta (-c.gamma i * c.ell i) / c.spacing j)
    else 0

lemma gaugeCapacitanceMatrix_apply (i j : Fin N) :
    c.gaugeCapacitanceMatrix i j =
      if _hN : N ≤ 1 then 0
      else if _hi : (i : ℕ) = (j : ℕ) then
        if _h0 : (i : ℕ) = 0 then
          zeta (c.gamma i * c.ell i) / c.spacing i
        else if _hlast : (i : ℕ) = N - 1 then
          zeta (-c.gamma i * c.ell i) / c.spacing ⟨(i : ℕ) - 1, by omega⟩
        else
          zeta (-c.gamma i * c.ell i) / c.spacing ⟨(i : ℕ) - 1, by omega⟩ +
            zeta (c.gamma i * c.ell i) / c.spacing i
      else if _hsup : (i : ℕ) + 1 = (j : ℕ) then
        -(zeta (c.gamma i * c.ell i) / c.spacing i)
      else if _hsub : (j : ℕ) + 1 = (i : ℕ) then
        -(zeta (-c.gamma i * c.ell i) / c.spacing j)
      else 0 := by rfl

/-- The diagonal material matrix $V = \mathrm{diag}(v_1^2/\ell_1, \dots, v_N^2/\ell_N)$. -/
def materialMatrix : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i ↦ c.speed i ^ 2 / c.ell i

lemma materialMatrix_def :
    c.materialMatrix = Matrix.diagonal fun i ↦ c.speed i ^ 2 / c.ell i := by rfl

@[simp] lemma materialMatrix_apply_same (i : Fin N) :
    c.materialMatrix i i = c.speed i ^ 2 / c.ell i := by
  simp [materialMatrix]

/-- The generalised gauge capacitance matrix $\mathcal{C}^\gamma = V C^\gamma$. -/
def genGaugeCapacitanceMatrix : Matrix (Fin N) (Fin N) ℝ :=
  c.materialMatrix * c.gaugeCapacitanceMatrix

lemma genGaugeCapacitanceMatrix_def :
    c.genGaugeCapacitanceMatrix = c.materialMatrix * c.gaugeCapacitanceMatrix := by rfl

/-- Constant vectors lie in the kernel of $C^\gamma$: $C^\gamma \mathbf{1} = 0$. -/
theorem gaugeCapacitanceMatrix_mulVec_one :
    c.gaugeCapacitanceMatrix.mulVec (fun _ ↦ 1) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply]
  by_cases hN : N ≤ 1
  · simp [gaugeCapacitanceMatrix_apply, hN]
  · by_cases h0 : (i : ℕ) = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [hi0]
      let i1 : Fin N := ⟨1, by omega⟩
      have huniv : (Finset.univ : Finset (Fin N)) =
          insert ⟨0, by omega⟩ (insert i1 (Finset.univ \ {⟨0, by omega⟩, i1})) := by
        ext j; simp; tauto
      rw [huniv, Finset.sum_insert, Finset.sum_insert]
      · have hrest : ∑ j ∈ Finset.univ \ {⟨0, by omega⟩, i1},
            c.gaugeCapacitanceMatrix ⟨0, by omega⟩ j = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, not_or, Fin.ext_iff, i1] at hj
          simp [gaugeCapacitanceMatrix_apply, hN, show (0 : ℕ) ≠ (j : ℕ) by omega,
            show (1 : ℕ) ≠ (j : ℕ) by omega]
        rw [hrest]
        simp [gaugeCapacitanceMatrix_apply, hN, i1]
      · simp [Fin.ext_iff, i1]
      · simp [Fin.ext_iff, i1]
    · by_cases hlast : (i : ℕ) = N - 1
      · let iprev : Fin N := ⟨(i : ℕ) - 1, by omega⟩
        have huniv : (Finset.univ : Finset (Fin N)) =
            insert iprev (insert i (Finset.univ \ {iprev, i})) := by
          ext j; simp; tauto
        rw [huniv, Finset.sum_insert, Finset.sum_insert]
        · have hrest : ∑ j ∈ Finset.univ \ {iprev, i},
              c.gaugeCapacitanceMatrix i j = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, not_or, Fin.ext_iff, iprev] at hj
            simp [gaugeCapacitanceMatrix_apply, hN, show (i : ℕ) ≠ (j : ℕ) by omega,
              show (i : ℕ) + 1 ≠ (j : ℕ) by omega, show (j : ℕ) + 1 ≠ (i : ℕ) by omega]
          have hsub_entry : c.gaugeCapacitanceMatrix i iprev =
              -(zeta (-c.gamma i * c.ell i) / c.spacing iprev) := by
            have hne : (i : ℕ) ≠ (iprev : ℕ) := by simp [iprev]; omega
            have hnsup : (i : ℕ) + 1 ≠ (iprev : ℕ) := by simp [iprev]; omega
            have hsub : (iprev : ℕ) + 1 = (i : ℕ) := by simp [iprev]; omega
            simp only [gaugeCapacitanceMatrix_apply, hN, hne, hnsup, hsub, ↓reduceDIte]
          have hdiag_entry : c.gaugeCapacitanceMatrix i i =
              zeta (-c.gamma i * c.ell i) / c.spacing iprev := by
            rw [gaugeCapacitanceMatrix_apply]
            simp only [hN, ↓reduceDIte, hlast, show ¬(N - 1 = 0) by omega]
            congr 2; ext; dsimp [iprev]; omega
          rw [hrest, hsub_entry, hdiag_entry]
          ring
        · simp [Fin.ext_iff, iprev]
        · simp [Fin.ext_iff, iprev]; omega
      · have hi_lt : (i : ℕ) + 1 < N := by omega
        let iprev : Fin N := ⟨(i : ℕ) - 1, by omega⟩
        let inext : Fin N := ⟨(i : ℕ) + 1, hi_lt⟩
        have huniv : (Finset.univ : Finset (Fin N)) =
            insert iprev (insert i (insert inext (Finset.univ \ {iprev, i, inext}))) := by
          ext j; simp; tauto
        rw [huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert]
        · have hrest : ∑ j ∈ Finset.univ \ {iprev, i, inext},
              c.gaugeCapacitanceMatrix i j = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, not_or, Fin.ext_iff, iprev, inext] at hj
            simp [gaugeCapacitanceMatrix_apply, hN, show (i : ℕ) ≠ (j : ℕ) by omega,
              show (i : ℕ) + 1 ≠ (j : ℕ) by omega, show (j : ℕ) + 1 ≠ (i : ℕ) by omega]
          have hsub_entry : c.gaugeCapacitanceMatrix i iprev =
              -(zeta (-c.gamma i * c.ell i) / c.spacing iprev) := by
            have hne : (i : ℕ) ≠ (iprev : ℕ) := by simp [iprev]; omega
            have hnsup : (i : ℕ) + 1 ≠ (iprev : ℕ) := by simp [iprev]; omega
            have hsub : (iprev : ℕ) + 1 = (i : ℕ) := by simp [iprev]; omega
            simp only [gaugeCapacitanceMatrix_apply, hN, hne, hnsup, hsub, ↓reduceDIte]
          have hdiag_entry : c.gaugeCapacitanceMatrix i i =
              zeta (-c.gamma i * c.ell i) / c.spacing iprev +
                zeta (c.gamma i * c.ell i) / c.spacing i := by
            rw [gaugeCapacitanceMatrix_apply]
            simp only [hN, ↓reduceDIte, h0, hlast]
            rfl
          have hsup_entry : c.gaugeCapacitanceMatrix i inext =
              -(zeta (c.gamma i * c.ell i) / c.spacing i) := by
            have hne : (i : ℕ) ≠ (inext : ℕ) := by simp [inext]
            have hsup : (i : ℕ) + 1 = (inext : ℕ) := by simp [inext]
            simp only [gaugeCapacitanceMatrix_apply, hN, hne, hsup, ↓reduceDIte]
          rw [hrest, hsub_entry, hdiag_entry, hsup_entry]
          ring
        · simp [Fin.ext_iff, inext]
        · simp [Fin.ext_iff, iprev, inext]
        · simp [Fin.ext_iff, iprev, inext]; omega

/-- Constant vectors lie in the kernel of $\mathcal{C}^\gamma = V C^\gamma$. -/
theorem genGaugeCapacitanceMatrix_mulVec_one :
    c.genGaugeCapacitanceMatrix.mulVec (fun _ ↦ 1) = 0 := by
  rw [genGaugeCapacitanceMatrix_def, ← Matrix.mulVec_mulVec, c.gaugeCapacitanceMatrix_mulVec_one,
    Matrix.mulVec_zero]

/-! ### Symmetrisation of the Gauge Capacitance Matrix -/

/-- Off-diagonal coupling coefficient $\bm{s}^{(i)} = \sqrt{\zeta(\gamma_i \ell_i)
\zeta(-\gamma_{i+1}\ell_{i+1}) / s_i^2} > 0$. -/
def symmOffDiag (i : Fin N) (hi : (i : ℕ) + 1 < N) : ℝ :=
  Real.sqrt (zeta (c.gamma i * c.ell i) *
    zeta (-c.gamma ⟨(i : ℕ) + 1, hi⟩ * c.ell ⟨(i : ℕ) + 1, hi⟩) / c.spacing i ^ 2)

lemma symmOffDiag_def (i : Fin N) (hi : (i : ℕ) + 1 < N) :
    c.symmOffDiag i hi =
      Real.sqrt (zeta (c.gamma i * c.ell i) *
        zeta (-c.gamma ⟨(i : ℕ) + 1, hi⟩ * c.ell ⟨(i : ℕ) + 1, hi⟩) / c.spacing i ^ 2) := by rfl

/-- Positivity $\bm{s}^{(i)} > 0$ of the symmetrised off-diagonal entries. -/
lemma symmOffDiag_pos (i : Fin N) (hi : (i : ℕ) + 1 < N) :
    0 < c.symmOffDiag i hi := by
  rw [symmOffDiag, Real.sqrt_pos]
  exact div_pos (mul_pos (zeta_pos _) (zeta_pos _)) (sq_pos_of_pos (c.spacing_pos i))

/-- Explicit ratio form $\bm{s}^{(i)} = \sqrt{\zeta(\gamma_i\ell_i)\zeta(-\gamma_{i+1}\ell_{i+1})} /
s_i$. -/
lemma symmOffDiag_eq_sqrt_div (i : Fin N) (hi : (i : ℕ) + 1 < N) :
    c.symmOffDiag i hi =
      Real.sqrt (zeta (c.gamma i * c.ell i) *
        zeta (-c.gamma ⟨(i : ℕ) + 1, hi⟩ * c.ell ⟨(i : ℕ) + 1, hi⟩)) / c.spacing i := by
  rw [symmOffDiag, Real.sqrt_div (mul_nonneg (zeta_pos _).le (zeta_pos _).le),
    Real.sqrt_sq (c.spacing_pos i).le]

/-- Symmetrised gauge capacitance matrix $J^\gamma \in \mathbb{R}^{N \times N}$. -/
def symmGaugeCapacitanceMatrix : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if _hN : N ≤ 1 then 0
    else if (i : ℕ) = (j : ℕ) then c.gaugeCapacitanceMatrix i i
    else if _hsup : (i : ℕ) + 1 = (j : ℕ) then
      -(c.symmOffDiag i (by omega))
    else if _hsub : (j : ℕ) + 1 = (i : ℕ) then
      -(c.symmOffDiag j (by omega))
    else 0

lemma symmGaugeCapacitanceMatrix_apply (i j : Fin N) :
    c.symmGaugeCapacitanceMatrix i j =
      if _hN : N ≤ 1 then 0
      else if (i : ℕ) = (j : ℕ) then c.gaugeCapacitanceMatrix i i
      else if _hsup : (i : ℕ) + 1 = (j : ℕ) then
        -(c.symmOffDiag i (by omega))
      else if _hsub : (j : ℕ) + 1 = (i : ℕ) then
        -(c.symmOffDiag j (by omega))
      else 0 := by rfl

@[simp] lemma symmGaugeCapacitanceMatrix_diag (i : Fin N) :
    c.symmGaugeCapacitanceMatrix i i = c.gaugeCapacitanceMatrix i i := by
  by_cases hN : N ≤ 1
  · simp [symmGaugeCapacitanceMatrix_apply, gaugeCapacitanceMatrix_apply, hN]
  · simp [symmGaugeCapacitanceMatrix_apply, hN]

/-- Symmetry $(J^\gamma)^\top = J^\gamma$ of the symmetrised gauge capacitance matrix. -/
theorem isSymm_symmGaugeCapacitanceMatrix :
    c.symmGaugeCapacitanceMatrix.IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, symmGaugeCapacitanceMatrix, Matrix.of_apply]
  by_cases hN : N ≤ 1
  · simp [hN]
  · simp only [hN, ↓reduceDIte]
    by_cases hij : (i : ℕ) = (j : ℕ)
    · have hfin : j = i := Fin.ext hij.symm
      simp [hij, hfin]
    · have hji : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hij h.symm
      simp only [hij, hji, ↓reduceIte]
      by_cases hsup : (i : ℕ) + 1 = (j : ℕ)
      · have hnot1 : ¬((j : ℕ) + 1 = (i : ℕ)) := by omega
        simp [hsup, hnot1]
      · simp only [hsup, ↓reduceDIte]

/-- Hermitian property of `symmGaugeCapacitanceMatrix` over $\mathbb{R}$. -/
theorem isHermitian_symmGaugeCapacitanceMatrix :
    c.symmGaugeCapacitanceMatrix.IsHermitian :=
  c.isSymm_symmGaugeCapacitanceMatrix

/-- Recursive diagonal similarity weight $\bm{r}^{(i)}$. -/
def transformWeight : ℕ → ℝ
  | 0 => if h : 0 < N then Real.sqrt (zeta (-c.gamma ⟨0, h⟩ * c.ell ⟨0, h⟩)) else 1
  | k + 1 =>
      if hk : k + 1 < N then
        Real.sqrt (zeta (-c.gamma ⟨k + 1, hk⟩ * c.ell ⟨k + 1, hk⟩) /
          zeta (c.gamma ⟨k, Nat.lt_of_succ_lt hk⟩ * c.ell ⟨k, Nat.lt_of_succ_lt hk⟩)) *
          transformWeight k
      else 1

lemma transformWeight_zero :
    c.transformWeight 0 =
      if h : 0 < N then Real.sqrt (zeta (-c.gamma ⟨0, h⟩ * c.ell ⟨0, h⟩)) else 1 := by rfl

lemma transformWeight_succ (k : ℕ) :
    c.transformWeight (k + 1) =
      if hk : k + 1 < N then
        Real.sqrt (zeta (-c.gamma ⟨k + 1, hk⟩ * c.ell ⟨k + 1, hk⟩) /
          zeta (c.gamma ⟨k, Nat.lt_of_succ_lt hk⟩ * c.ell ⟨k, Nat.lt_of_succ_lt hk⟩)) *
          c.transformWeight k
      else 1 := by rfl

/-- Strict positivity $\bm{r}^{(i)} > 0$ of every transformation weight. -/
lemma transformWeight_pos (k : ℕ) : 0 < c.transformWeight k := by
  induction k with
  | zero =>
    simp only [transformWeight]
    split_ifs with h
    · exact Real.sqrt_pos.mpr (zeta_pos _)
    · exact zero_lt_one
  | succ k ih =>
    simp only [transformWeight]
    split_ifs with hk
    · exact mul_pos (Real.sqrt_pos.mpr (div_pos (zeta_pos _) (zeta_pos _))) ih
    · exact zero_lt_one

/-- Diagonal transformation matrix $R = \mathrm{diag}(\bm{r}^{(1)}, \dots, \bm{r}^{(N)})$. -/
def transformMatrix : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i : Fin N ↦ c.transformWeight i

lemma transformMatrix_def :
    c.transformMatrix = Matrix.diagonal fun i : Fin N ↦ c.transformWeight i := by rfl

@[simp] lemma transformMatrix_apply_same (i : Fin N) :
    c.transformMatrix i i = c.transformWeight i := by
  simp [transformMatrix]

/-- Closed-form exponential decay of the transformation weights:
$\bm{r}^{(i+1)} = \sqrt{\zeta(-\gamma_{i+1}\ell_{i+1})}
e^{-\frac{1}{2}\sum_{k=1}^i \gamma_k \ell_k}$. -/
theorem transformWeight_eq_exp_decay (i : ℕ) (hi : i < N) :
    c.transformWeight i =
      Real.sqrt (zeta (-c.gamma ⟨i, hi⟩ * c.ell ⟨i, hi⟩)) *
        Real.exp (-(1 / 2 : ℝ) * ∑ k ∈ Finset.filter (fun j : Fin N ↦ (j : ℕ) < i) Finset.univ,
          c.gamma k * c.ell k) := by
  induction i with
  | zero =>
    simp [transformWeight, hi]
  | succ k ih =>
    have hk : k < N := Nat.lt_of_succ_lt hi
    have hsplit : Finset.filter (fun j : Fin N ↦ (j : ℕ) < k + 1) Finset.univ =
        insert ⟨k, hk⟩ (Finset.filter (fun j : Fin N ↦ (j : ℕ) < k) Finset.univ) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem :
        (⟨k, hk⟩ : Fin N) ∉ Finset.filter (fun j : Fin N ↦ (j : ℕ) < k) Finset.univ := by
      simp
    rw [c.transformWeight_succ]
    simp only [hi, ↓reduceDIte]
    rw [ih hk, hsplit, Finset.sum_insert hnotmem]
    have hratio : zeta (-c.gamma ⟨k, hk⟩ * c.ell ⟨k, hk⟩) /
        zeta (c.gamma ⟨k, hk⟩ * c.ell ⟨k, hk⟩) =
        Real.exp (-(c.gamma ⟨k, hk⟩ * c.ell ⟨k, hk⟩)) := by
      rw [neg_mul]
      exact zeta_neg_div_zeta (c.gamma ⟨k, hk⟩ * c.ell ⟨k, hk⟩)
    have hsqrt_exp : Real.sqrt (Real.exp (-(c.gamma ⟨k, hk⟩ * c.ell ⟨k, hk⟩))) =
        Real.exp (-(1 / 2 : ℝ) * (c.gamma ⟨k, hk⟩ * c.ell ⟨k, hk⟩)) := by
      refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.exp_pos _).le).mp ?_
      rw [Real.sq_sqrt (Real.exp_pos _).le, ← Real.exp_nat_mul]
      congr 1
      ring
    have hsqrt_ratio : Real.sqrt (zeta (-c.gamma ⟨k + 1, hi⟩ * c.ell ⟨k + 1, hi⟩) /
        zeta (c.gamma ⟨k, hk⟩ * c.ell ⟨k, hk⟩)) *
        Real.sqrt (zeta (-c.gamma ⟨k, hk⟩ * c.ell ⟨k, hk⟩)) =
        Real.sqrt (zeta (-c.gamma ⟨k + 1, hi⟩ * c.ell ⟨k + 1, hi⟩)) *
          Real.exp (-(1 / 2 : ℝ) * (c.gamma ⟨k, hk⟩ * c.ell ⟨k, hk⟩)) := by
      have ha : 0 ≤ zeta (-c.gamma ⟨k + 1, hi⟩ * c.ell ⟨k + 1, hi⟩) := (zeta_pos _).le
      have hb : 0 < zeta (c.gamma ⟨k, hk⟩ * c.ell ⟨k, hk⟩) := zeta_pos _
      rw [← Real.sqrt_mul (div_nonneg ha hb.le), div_mul_eq_mul_div, mul_div_assoc,
        Real.sqrt_mul ha, hratio, hsqrt_exp]
    calc Real.sqrt (zeta (-c.gamma ⟨k + 1, hi⟩ * c.ell ⟨k + 1, hi⟩) /
            zeta (c.gamma ⟨k, hk⟩ * c.ell ⟨k, hk⟩)) *
          (Real.sqrt (zeta (-c.gamma ⟨k, hk⟩ * c.ell ⟨k, hk⟩)) *
            Real.exp (-(1 / 2 : ℝ) *
              ∑ x ∈ Finset.filter (fun j : Fin N ↦ (j : ℕ) < k) Finset.univ,
                c.gamma x * c.ell x))
        = (Real.sqrt (zeta (-c.gamma ⟨k + 1, hi⟩ * c.ell ⟨k + 1, hi⟩) /
              zeta (c.gamma ⟨k, hk⟩ * c.ell ⟨k, hk⟩)) *
            Real.sqrt (zeta (-c.gamma ⟨k, hk⟩ * c.ell ⟨k, hk⟩))) *
          Real.exp (-(1 / 2 : ℝ) *
            ∑ x ∈ Finset.filter (fun j : Fin N ↦ (j : ℕ) < k) Finset.univ,
              c.gamma x * c.ell x) := by
          ring
      _ = Real.sqrt (zeta (-c.gamma ⟨k + 1, hi⟩ * c.ell ⟨k + 1, hi⟩)) *
            (Real.exp (-(1 / 2 : ℝ) * (c.gamma ⟨k, hk⟩ * c.ell ⟨k, hk⟩)) *
              Real.exp (-(1 / 2 : ℝ) *
                ∑ x ∈ Finset.filter (fun j : Fin N ↦ (j : ℕ) < k) Finset.univ,
                  c.gamma x * c.ell x)) := by
          rw [hsqrt_ratio]; ring
      _ = Real.sqrt (zeta (-c.gamma ⟨k + 1, hi⟩ * c.ell ⟨k + 1, hi⟩)) *
            Real.exp (-(1 / 2 : ℝ) * (c.gamma ⟨k, hk⟩ * c.ell ⟨k, hk⟩ +
              ∑ x ∈ Finset.filter (fun j : Fin N ↦ (j : ℕ) < k) Finset.univ,
                c.gamma x * c.ell x)) := by
          rw [← Real.exp_add]; congr 2; ring

/-- Intertwining identity $C^\gamma R = R J^\gamma$. -/
theorem gaugeCapacitanceMatrix_mul_transformMatrix :
    c.gaugeCapacitanceMatrix * c.transformMatrix =
      c.transformMatrix * c.symmGaugeCapacitanceMatrix := by
  ext i j
  simp only [transformMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hij : (i : ℕ) = (j : ℕ)
  · have hfin : i = j := Fin.ext hij
    subst hfin
    rw [c.symmGaugeCapacitanceMatrix_diag]
    exact mul_comm _ _
  · simp only [gaugeCapacitanceMatrix, symmGaugeCapacitanceMatrix, Matrix.of_apply]
    by_cases hN : N ≤ 1
    · simp [hN]
    · simp only [hN, hij, ↓reduceDIte, ↓reduceIte]
      by_cases hsup : (i : ℕ) + 1 = (j : ℕ)
      · simp only [hsup, ↓reduceDIte]
        have hi' : (i : ℕ) + 1 < N := hsup ▸ j.2
        have hfin : (⟨(i : ℕ) + 1, hi'⟩ : Fin N) = j := Fin.ext hsup
        have hstep : c.transformWeight (j : ℕ) =
            Real.sqrt (zeta (-c.gamma j * c.ell j) / zeta (c.gamma i * c.ell i)) *
              c.transformWeight (i : ℕ) := by
          rw [← hsup, c.transformWeight_succ]
          simp only [hi', ↓reduceDIte, hfin]
        rw [hstep, c.symmOffDiag_eq_sqrt_div i hi', hfin]
        have ha : 0 < zeta (c.gamma i * c.ell i) := zeta_pos _
        have hsqrt : Real.sqrt (zeta (-c.gamma j * c.ell j) / zeta (c.gamma i * c.ell i)) *
            zeta (c.gamma i * c.ell i) =
            Real.sqrt (zeta (c.gamma i * c.ell i) * zeta (-c.gamma j * c.ell j)) := by
          have hb : 0 < zeta (-c.gamma j * c.ell j) := zeta_pos _
          refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          field_simp [ha.ne']
        calc -(zeta (c.gamma i * c.ell i) / c.spacing i) *
              (Real.sqrt (zeta (-c.gamma j * c.ell j) / zeta (c.gamma i * c.ell i)) *
                c.transformWeight (i : ℕ))
            = -((Real.sqrt (zeta (-c.gamma j * c.ell j) / zeta (c.gamma i * c.ell i)) *
                  zeta (c.gamma i * c.ell i)) / c.spacing i) * c.transformWeight (i : ℕ) := by ring
          _ = c.transformWeight (i : ℕ) *
                -(Real.sqrt (zeta (c.gamma i * c.ell i) * zeta (-c.gamma j * c.ell j)) /
                  c.spacing i) := by rw [hsqrt]; ring
      · simp only [hsup, ↓reduceDIte]
        by_cases hsub : (j : ℕ) + 1 = (i : ℕ)
        · simp only [hsub, ↓reduceDIte]
          have hj' : (j : ℕ) + 1 < N := hsub ▸ i.2
          have hfin : (⟨(j : ℕ) + 1, hj'⟩ : Fin N) = i := Fin.ext hsub
          have hstep : c.transformWeight (i : ℕ) =
              Real.sqrt (zeta (-c.gamma i * c.ell i) / zeta (c.gamma j * c.ell j)) *
                c.transformWeight (j : ℕ) := by
            rw [← hsub, c.transformWeight_succ]
            simp only [hj', ↓reduceDIte, hfin]
          rw [hstep, c.symmOffDiag_eq_sqrt_div j hj', hfin]
          have ha : 0 < zeta (c.gamma j * c.ell j) := zeta_pos _
          have hb : 0 < zeta (-c.gamma i * c.ell i) := zeta_pos _
          have hsqrt : Real.sqrt (zeta (-c.gamma i * c.ell i) / zeta (c.gamma j * c.ell j)) *
              Real.sqrt (zeta (c.gamma j * c.ell j) * zeta (-c.gamma i * c.ell i)) =
              zeta (-c.gamma i * c.ell i) := by
            refine (sq_eq_sq₀ (by positivity) hb.le).mp ?_
            rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
            field_simp [ha.ne']
          calc -(zeta (-c.gamma i * c.ell i) / c.spacing j) * c.transformWeight (j : ℕ)
              = -((Real.sqrt (zeta (-c.gamma i * c.ell i) / zeta (c.gamma j * c.ell j)) *
                    Real.sqrt (zeta (c.gamma j * c.ell j) * zeta (-c.gamma i * c.ell i))) /
                  c.spacing j) * c.transformWeight (j : ℕ) := by rw [hsqrt]
            _ = Real.sqrt (zeta (-c.gamma i * c.ell i) / zeta (c.gamma j * c.ell j)) *
                  c.transformWeight (j : ℕ) *
                  -(Real.sqrt (zeta (c.gamma j * c.ell j) * zeta (-c.gamma i * c.ell i)) /
                    c.spacing j) := by ring
        · simp [hsub]

/-- Invertibility of `transformMatrix` via `IsUnit c.transformMatrix.det`. -/
theorem isUnit_det_transformMatrix : IsUnit c.transformMatrix.det := by
  rw [transformMatrix, Matrix.det_diagonal]
  exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (c.transformWeight_pos i).ne')

/-- Similarity relation $J^\gamma = R^{-1} C^\gamma R$. -/
theorem transformMatrix_inv_mul_gaugeCapacitance_mul :
    c.transformMatrix⁻¹ * c.gaugeCapacitanceMatrix * c.transformMatrix =
      c.symmGaugeCapacitanceMatrix := by
  rw [Matrix.mul_assoc, c.gaugeCapacitanceMatrix_mul_transformMatrix, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ c.isUnit_det_transformMatrix, Matrix.one_mul]

/-- Eigenvector correspondence $V J^\gamma \bm{v} = \lambda \bm{v} \iff
V C^\gamma (R \bm{v}) = \lambda (R \bm{v})$. -/
theorem eigenvector_symm_iff (lambda : ℝ) (v : Fin N → ℝ) :
    (c.materialMatrix * c.symmGaugeCapacitanceMatrix).mulVec v = lambda • v ↔
      c.genGaugeCapacitanceMatrix.mulVec (c.transformMatrix.mulVec v) =
        lambda • (c.transformMatrix.mulVec v) := by
  have hcomm : c.materialMatrix * c.transformMatrix = c.transformMatrix * c.materialMatrix := by
    ext i j
    simp only [materialMatrix, transformMatrix, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply]
    split_ifs <;> ring
  have hconj : c.genGaugeCapacitanceMatrix * c.transformMatrix =
      c.transformMatrix * (c.materialMatrix * c.symmGaugeCapacitanceMatrix) := by
    calc c.genGaugeCapacitanceMatrix * c.transformMatrix
        = c.materialMatrix * (c.gaugeCapacitanceMatrix * c.transformMatrix) := by
          rw [genGaugeCapacitanceMatrix, Matrix.mul_assoc]
      _ = c.materialMatrix * (c.transformMatrix * c.symmGaugeCapacitanceMatrix) := by
          rw [c.gaugeCapacitanceMatrix_mul_transformMatrix]
      _ = (c.materialMatrix * c.transformMatrix) * c.symmGaugeCapacitanceMatrix := by
          rw [Matrix.mul_assoc]
      _ = (c.transformMatrix * c.materialMatrix) * c.symmGaugeCapacitanceMatrix := by
          rw [hcomm]
      _ = c.transformMatrix * (c.materialMatrix * c.symmGaugeCapacitanceMatrix) := by
          rw [Matrix.mul_assoc]
  have hrhs : c.genGaugeCapacitanceMatrix.mulVec (c.transformMatrix.mulVec v) =
      c.transformMatrix.mulVec ((c.materialMatrix * c.symmGaugeCapacitanceMatrix).mulVec v) := by
    rw [Matrix.mulVec_mulVec, hconj, ← Matrix.mulVec_mulVec]
  rw [hrhs]
  constructor
  · intro h; rw [h, Matrix.mulVec_smul]
  · intro h
    have hunit : IsUnit c.transformMatrix :=
      (Matrix.isUnit_iff_isUnit_det _).mpr c.isUnit_det_transformMatrix
    exact (Matrix.mulVec_injective_of_isUnit hunit)
      (by simpa only [Matrix.mulVec_smul] using h)

/-- Square root of the material matrix
$V^{1/2} = \mathrm{diag}(v_1 / \sqrt{\ell_1}, \dots, v_N / \sqrt{\ell_N})$. -/
def sqrtMaterialMatrix : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i ↦ c.speed i / Real.sqrt (c.ell i)

lemma sqrtMaterialMatrix_def :
    c.sqrtMaterialMatrix = Matrix.diagonal fun i ↦ c.speed i / Real.sqrt (c.ell i) := by rfl

@[simp] lemma sqrtMaterialMatrix_apply_same (i : Fin N) :
    c.sqrtMaterialMatrix i i = c.speed i / Real.sqrt (c.ell i) := by
  simp [sqrtMaterialMatrix]

/-- Invertibility of $V^{1/2}$ via `IsUnit c.sqrtMaterialMatrix.det`. -/
theorem isUnit_det_sqrtMaterialMatrix : IsUnit c.sqrtMaterialMatrix.det := by
  rw [sqrtMaterialMatrix, Matrix.det_diagonal]
  exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦
    div_ne_zero (c.speed_pos i).ne' (Real.sqrt_pos.mpr (c.ell_pos i)).ne')

/-- The symmetric matrix $V^{1/2} J^\gamma V^{1/2}$ similar to $\mathcal{C}^\gamma = V C^\gamma$.
-/
def symmWeightedCapacitance : Matrix (Fin N) (Fin N) ℝ :=
  c.sqrtMaterialMatrix * c.symmGaugeCapacitanceMatrix * c.sqrtMaterialMatrix

lemma symmWeightedCapacitance_def :
    c.symmWeightedCapacitance =
      c.sqrtMaterialMatrix * c.symmGaugeCapacitanceMatrix * c.sqrtMaterialMatrix := by rfl

/-- Symmetry $(V^{1/2} J^\gamma V^{1/2})^\top = V^{1/2} J^\gamma V^{1/2}$. -/
theorem isSymm_symmWeightedCapacitance :
    c.symmWeightedCapacitance.IsSymm := by
  rw [symmWeightedCapacitance, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    c.isSymm_symmGaugeCapacitanceMatrix, sqrtMaterialMatrix, Matrix.diagonal_transpose,
    Matrix.mul_assoc]

/-- Hermitian property of `symmWeightedCapacitance` over $\mathbb{R}$. -/
theorem isHermitian_symmWeightedCapacitance :
    c.symmWeightedCapacitance.IsHermitian :=
  c.isSymm_symmWeightedCapacitance

/-- Identity $V^{1/2} V^{1/2} = V$. -/
lemma sqrtMaterialMatrix_mul_self :
    c.sqrtMaterialMatrix * c.sqrtMaterialMatrix = c.materialMatrix := by
  ext i j
  simp only [sqrtMaterialMatrix, materialMatrix, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply]
  split_ifs with h
  · subst h
    rw [div_mul_div_comm, Real.mul_self_sqrt (c.ell_pos i).le, sq]
  · rfl

/-- Similarity $V^{1/2} J^\gamma V^{1/2} = (V^{1/2} R)^{-1} \mathcal{C}^\gamma (V^{1/2} R)$. -/
theorem symmWeightedCapacitance_similar_genGaugeCapacitance :
    (c.sqrtMaterialMatrix * c.transformMatrix)⁻¹ * c.genGaugeCapacitanceMatrix *
      (c.sqrtMaterialMatrix * c.transformMatrix) = c.symmWeightedCapacitance := by
  have hVR_unit : IsUnit (c.sqrtMaterialMatrix * c.transformMatrix).det := by
    rw [Matrix.det_mul]
    exact c.isUnit_det_sqrtMaterialMatrix.mul c.isUnit_det_transformMatrix
  have hcomm : c.sqrtMaterialMatrix * c.transformMatrix =
      c.transformMatrix * c.sqrtMaterialMatrix := by
    ext i j
    simp only [sqrtMaterialMatrix, transformMatrix, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply]
    split_ifs <;> ring
  have hprod : c.genGaugeCapacitanceMatrix * (c.sqrtMaterialMatrix * c.transformMatrix) =
      (c.sqrtMaterialMatrix * c.transformMatrix) * c.symmWeightedCapacitance := by
    calc c.genGaugeCapacitanceMatrix * (c.sqrtMaterialMatrix * c.transformMatrix)
        = (c.sqrtMaterialMatrix * c.sqrtMaterialMatrix) *
            (c.gaugeCapacitanceMatrix * (c.transformMatrix * c.sqrtMaterialMatrix)) := by
          rw [c.sqrtMaterialMatrix_mul_self, genGaugeCapacitanceMatrix, Matrix.mul_assoc, hcomm]
      _ = (c.sqrtMaterialMatrix * c.sqrtMaterialMatrix) *
            ((c.gaugeCapacitanceMatrix * c.transformMatrix) * c.sqrtMaterialMatrix) := by
          rw [Matrix.mul_assoc c.gaugeCapacitanceMatrix]
      _ = (c.sqrtMaterialMatrix * c.sqrtMaterialMatrix) *
            ((c.transformMatrix * c.symmGaugeCapacitanceMatrix) * c.sqrtMaterialMatrix) := by
          rw [c.gaugeCapacitanceMatrix_mul_transformMatrix]
      _ = ((c.sqrtMaterialMatrix * c.sqrtMaterialMatrix) * c.transformMatrix) *
            (c.symmGaugeCapacitanceMatrix * c.sqrtMaterialMatrix) := by
          simp only [Matrix.mul_assoc]
      _ = (c.sqrtMaterialMatrix * (c.sqrtMaterialMatrix * c.transformMatrix)) *
            (c.symmGaugeCapacitanceMatrix * c.sqrtMaterialMatrix) := by
          rw [Matrix.mul_assoc c.sqrtMaterialMatrix c.sqrtMaterialMatrix]
      _ = (c.sqrtMaterialMatrix * (c.transformMatrix * c.sqrtMaterialMatrix)) *
            (c.symmGaugeCapacitanceMatrix * c.sqrtMaterialMatrix) := by
          rw [hcomm]
      _ = ((c.sqrtMaterialMatrix * c.transformMatrix) * c.sqrtMaterialMatrix) *
            (c.symmGaugeCapacitanceMatrix * c.sqrtMaterialMatrix) := by
          rw [← Matrix.mul_assoc c.sqrtMaterialMatrix c.transformMatrix]
      _ = (c.sqrtMaterialMatrix * c.transformMatrix) * c.symmWeightedCapacitance := by
          simp only [symmWeightedCapacitance, Matrix.mul_assoc]
  rw [Matrix.mul_assoc, hprod, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hVR_unit,
    Matrix.one_mul]

end ResonatorChain

end Papers.arxiv_2507_02096
