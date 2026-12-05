module

public import Papers.arxiv_2506_10354.LpGeometry
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Variational Characterization of the $\ell_p$ Projection (Lemma 1 / `lem:var-characterization`)

Defines the proximal shrinkage operator $\Psi_{p, \lambda}(t)$ as the unique nonnegative solution
to $\psi + \lambda \psi^{p-1} = t$ for $p \in (1, \infty)$, $\lambda \ge 0$, $t \ge 0$, together
with the data-dependent Lagrange multiplier $\lambda^\star(y)$, and proves Lemma
`lem:var-characterization`: the Euclidean projection $\Pi_{\mathsf{B}_p^d}(y)$ satisfies
$\Pi_{\mathsf{B}_p^d}(y)_i = \mathrm{sign}(y_i) \Psi_{p, \lambda^\star}(|y_i|)$ with
$\lambda^\star = \inf\{\lambda \ge 0 \mid \sum_{i=1}^d \Psi_{p, \lambda}(|y_i|)^p \le 1\}$.

## Main declarations

- `Papers.«arxiv-2506.10354».proxShrink`
- `Papers.«arxiv-2506.10354».proxShrink_eq_spec`, `proxShrink_unique`
- `Papers.«arxiv-2506.10354».proxShrink_isMinOn`
- `Papers.«arxiv-2506.10354».lambdaStar`
- `Papers.«arxiv-2506.10354».mleProj_unitLpBall_apply` (Lemma `lem:var-characterization`)
- `Papers.«arxiv-2506.10354».abs_eq_abs_mleProj_add_lambdaStar`
- `Papers.«arxiv-2506.10354».lambdaStar_eq_lpNorm_sub_of_not_mem`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2506.10354`), Section 2.2.1
(proximal operator and Lemma `lem:var-characterization`), Section 4.5 (proof of Lemma
`lem:var-characterization`), and display `eqn:lambda-equation-prop-easy` in Section 4.3.
-/

open scoped ENNReal NNReal RealInnerProductSpace
open Filter Topology

namespace Papers.arxiv_2506_10354

open Convex (lpNorm lpNorm_nonneg lpNorm_ofReal_rpow_eq_sum)

public section

/-! ### Proximal Shrinkage Operator $\Psi_{p, \lambda}(t)$ -/

private lemma existsUnique_proxShrink {p lam t : ℝ} (hp : 1 < p) (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    ∃! ψ : ℝ, 0 ≤ ψ ∧ ψ + lam * ψ ^ (p - 1) = t := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let g : ℝ → ℝ := fun u ↦ u + lam * u ^ (p - 1)
  have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
    continuousOn_id.add
      (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp1.le))
  have hg0 : g 0 = 0 := by simp [g, Real.zero_rpow hp1.ne']
  have hgt : t ≤ g t := by
    have : 0 ≤ lam * t ^ (p - 1) := mul_nonneg hlam (Real.rpow_nonneg ht _)
    dsimp [g]; linarith
  have hmem : t ∈ Set.Icc (g 0) (g t) := ⟨by rw [hg0]; exact ht, hgt⟩
  obtain ⟨ψ, hψ_mem, hψ_eq⟩ := intermediate_value_Icc ht hg_cont hmem
  refine ⟨ψ, ⟨hψ_mem.1, hψ_eq⟩, fun u ⟨hu0, hu_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy u ψ with hlt | rfl | hgt'
  · have hpow : u ^ (p - 1) ≤ ψ ^ (p - 1) := Real.rpow_le_rpow hu0 hlt.le hp1.le
    have : g u < g ψ := by dsimp [g]; nlinarith
    linarith [show g u = t from hu_eq, show g ψ = t from hψ_eq]
  · rfl
  · have hpow : ψ ^ (p - 1) ≤ u ^ (p - 1) := Real.rpow_le_rpow hψ_mem.1 hgt'.le hp1.le
    have : g ψ < g u := by dsimp [g]; nlinarith
    linarith [show g u = t from hu_eq, show g ψ = t from hψ_eq]

/-- The proximal shrinkage operator
$\Psi_{p, \lambda}(t) = \mathrm{prox}_{(\lambda/p)(\cdot)^p}(t)$:
for $p > 1$, $\lambda \ge 0$, $t \ge 0$, the unique nonnegative solution $\psi$ to
$\psi + \lambda \psi^{p-1} = t$ (defaulting to $0$ outside that domain). -/
noncomputable def proxShrink (p lam t : ℝ) : ℝ := by
  classical
  exact if h : 1 < p ∧ 0 ≤ lam ∧ 0 ≤ t then
    (existsUnique_proxShrink h.1 h.2.1 h.2.2).exists.choose
  else
    0

lemma proxShrink_nonneg (p lam t : ℝ) : 0 ≤ proxShrink p lam t := by
  classical
  unfold proxShrink
  split_ifs with h
  · exact (existsUnique_proxShrink h.1 h.2.1 h.2.2).exists.choose_spec.1
  · exact le_rfl

lemma proxShrink_eq_spec {p lam t : ℝ} (hp : 1 < p) (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    proxShrink p lam t + lam * (proxShrink p lam t) ^ (p - 1) = t := by
  classical
  have h : 1 < p ∧ 0 ≤ lam ∧ 0 ≤ t := ⟨hp, hlam, ht⟩
  unfold proxShrink
  split_ifs
  exact (existsUnique_proxShrink hp hlam ht).exists.choose_spec.2

lemma proxShrink_unique {p lam t u : ℝ} (hp : 1 < p) (hlam : 0 ≤ lam) (ht : 0 ≤ t)
    (hu : 0 ≤ u) (heq : u + lam * u ^ (p - 1) = t) :
    u = proxShrink p lam t := by
  classical
  have h : 1 < p ∧ 0 ≤ lam ∧ 0 ≤ t := ⟨hp, hlam, ht⟩
  unfold proxShrink
  split_ifs
  exact (existsUnique_proxShrink hp hlam ht).unique ⟨hu, heq⟩
    (existsUnique_proxShrink hp hlam ht).exists.choose_spec

lemma proxShrink_le_self {p lam t : ℝ} (hp : 1 < p) (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    proxShrink p lam t ≤ t := by
  have hspec := proxShrink_eq_spec hp hlam ht
  have hnn : 0 ≤ lam * (proxShrink p lam t) ^ (p - 1) :=
    mul_nonneg hlam (Real.rpow_nonneg (proxShrink_nonneg p lam t) _)
  linarith

lemma proxShrink_zero_left {p t : ℝ} (hp : 1 < p) (ht : 0 ≤ t) :
    proxShrink p 0 t = t :=
  (proxShrink_unique hp le_rfl ht ht (by ring)).symm

lemma proxShrink_zero_right {p lam : ℝ} (hp : 1 < p) (hlam : 0 ≤ lam) :
    proxShrink p lam 0 = 0 := by
  have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  exact (proxShrink_unique hp hlam le_rfl le_rfl (by simp [Real.zero_rpow hp1])).symm

lemma proxShrink_pos {p lam t : ℝ} (hp : 1 < p) (hlam : 0 ≤ lam) (ht : 0 < t) :
    0 < proxShrink p lam t := by
  have hnn := proxShrink_nonneg p lam t
  rcases hnn.eq_or_lt with h0 | hpos
  · exfalso
    have hspec := proxShrink_eq_spec hp hlam ht.le
    rw [← h0, Real.zero_rpow (sub_pos.mpr hp).ne', mul_zero, zero_add] at hspec
    linarith
  · exact hpos

lemma proxShrink_antitone {p t : ℝ} (hp : 1 < p) (ht : 0 ≤ t) {lam₁ lam₂ : ℝ}
    (h1 : 0 ≤ lam₁) (h12 : lam₁ ≤ lam₂) :
    proxShrink p lam₂ t ≤ proxShrink p lam₁ t := by
  have h2 : 0 ≤ lam₂ := h1.trans h12
  have hs1 := proxShrink_eq_spec hp h1 ht
  have hs2 := proxShrink_eq_spec hp h2 ht
  by_contra hlt
  push Not at hlt
  have hpow : (proxShrink p lam₁ t) ^ (p - 1) ≤ (proxShrink p lam₂ t) ^ (p - 1) :=
    Real.rpow_le_rpow (proxShrink_nonneg p lam₁ t) hlt.le (sub_pos.mpr hp).le
  have hmul : lam₁ * (proxShrink p lam₁ t) ^ (p - 1) ≤ lam₂ * (proxShrink p lam₂ t) ^ (p - 1) :=
    mul_le_mul h12 hpow (Real.rpow_nonneg (proxShrink_nonneg p lam₁ t) _) h2
  linarith

lemma proxShrink_strictAnti {p t : ℝ} (hp : 1 < p) (ht : 0 < t) {lam₁ lam₂ : ℝ}
    (h1 : 0 ≤ lam₁) (h12 : lam₁ < lam₂) :
    proxShrink p lam₂ t < proxShrink p lam₁ t := by
  have h2 : 0 ≤ lam₂ := h1.trans h12.le
  have hs1 := proxShrink_eq_spec hp h1 ht.le
  have hs2 := proxShrink_eq_spec hp h2 ht.le
  have hpos2 := proxShrink_pos hp h2 ht
  by_contra hle
  push Not at hle
  have hpow : (proxShrink p lam₁ t) ^ (p - 1) ≤ (proxShrink p lam₂ t) ^ (p - 1) :=
    Real.rpow_le_rpow (proxShrink_nonneg p lam₁ t) hle (sub_pos.mpr hp).le
  have hpow2_pos : 0 < (proxShrink p lam₂ t) ^ (p - 1) := Real.rpow_pos_of_pos hpos2 _
  have hmul : lam₁ * (proxShrink p lam₁ t) ^ (p - 1) < lam₂ * (proxShrink p lam₂ t) ^ (p - 1) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow h1) (mul_lt_mul_of_pos_right h12 hpow2_pos)
  linarith

/-- Global Lipschitz bound of $\lambda \mapsto \Psi_{p, \lambda}(t)$ on $[0, \infty)$:
$|\Psi_{p,\lambda_1}(t) - \Psi_{p,\lambda_2}(t)| \le t^{p-1} |\lambda_1 - \lambda_2|$. -/
lemma abs_proxShrink_sub_le {p t lam₁ lam₂ : ℝ} (hp : 1 < p) (ht : 0 ≤ t)
    (h1 : 0 ≤ lam₁) (h2 : 0 ≤ lam₂) :
    |proxShrink p lam₁ t - proxShrink p lam₂ t| ≤ t ^ (p - 1) * |lam₁ - lam₂| := by
  have hstep : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      proxShrink p a t - proxShrink p b t ≤ t ^ (p - 1) * (b - a) := fun {a b} ha hab ↦ by
    have hb : 0 ≤ b := ha.trans hab
    have hsa := proxShrink_eq_spec hp ha ht
    have hsb := proxShrink_eq_spec hp hb ht
    have hanti := proxShrink_antitone hp ht ha hab
    have hpow_le : (proxShrink p b t) ^ (p - 1) ≤ (proxShrink p a t) ^ (p - 1) :=
      Real.rpow_le_rpow (proxShrink_nonneg p b t) hanti (sub_pos.mpr hp).le
    have hpow_t : (proxShrink p b t) ^ (p - 1) ≤ t ^ (p - 1) :=
      Real.rpow_le_rpow (proxShrink_nonneg p b t) (proxShrink_le_self hp hb ht) (sub_pos.mpr hp).le
    have hdiff : proxShrink p a t - proxShrink p b t +
        a * ((proxShrink p a t) ^ (p - 1) - (proxShrink p b t) ^ (p - 1)) =
        (b - a) * (proxShrink p b t) ^ (p - 1) := by linarith
    have hnn : 0 ≤ a * ((proxShrink p a t) ^ (p - 1) - (proxShrink p b t) ^ (p - 1)) :=
      mul_nonneg ha (sub_nonneg.mpr hpow_le)
    have hba : (b - a) * (proxShrink p b t) ^ (p - 1) ≤ t ^ (p - 1) * (b - a) := by
      rw [mul_comm (t ^ (p - 1))]
      exact mul_le_mul_of_nonneg_left hpow_t (sub_nonneg.mpr hab)
    linarith
  rcases le_total lam₁ lam₂ with h12 | h21
  · rw [abs_of_nonneg (sub_nonneg.mpr (proxShrink_antitone hp ht h1 h12)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12)]
    exact hstep h1 h12
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (proxShrink_antitone hp ht h2 h21)),
      abs_of_nonneg (sub_nonneg.mpr h21)]
    exact hstep h2 h21

lemma continuousOn_proxShrink {p t : ℝ} (hp : 1 < p) (ht : 0 ≤ t) :
    ContinuousOn (fun lam ↦ proxShrink p lam t) (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro lam₁ hlam₁ ε hε
  refine ⟨ε / (t ^ (p - 1) + 1), div_pos hε (by positivity), fun lam₂ hlam₂ hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  calc |proxShrink p lam₂ t - proxShrink p lam₁ t|
      ≤ t ^ (p - 1) * |lam₂ - lam₁| := abs_proxShrink_sub_le hp ht hlam₂ hlam₁
    _ ≤ (t ^ (p - 1) + 1) * |lam₂ - lam₁| := by nlinarith [abs_nonneg (lam₂ - lam₁)]
    _ < (t ^ (p - 1) + 1) * (ε / (t ^ (p - 1) + 1)) :=
        mul_lt_mul_of_pos_left hdist (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

lemma proxShrink_le_div_rpow {p lam t : ℝ} (hp : 1 < p) (hlam : 0 < lam) (ht : 0 ≤ t) :
    proxShrink p lam t ≤ (t / lam) ^ (p - 1)⁻¹ := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hspec := proxShrink_eq_spec hp hlam.le ht
  have hnn := proxShrink_nonneg p lam t
  have hpow : (proxShrink p lam t) ^ (p - 1) ≤ t / lam := by
    rw [le_div_iff₀ hlam]
    linarith
  calc proxShrink p lam t = ((proxShrink p lam t) ^ (p - 1)) ^ (p - 1)⁻¹ := by
        rw [← Real.rpow_mul hnn, mul_inv_cancel₀ hp1.ne', Real.rpow_one]
    _ ≤ (t / lam) ^ (p - 1)⁻¹ :=
        Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hpow (inv_nonneg.mpr hp1.le)

/-- Proximal optimality (display in Section 2.2.1): $\Psi_{p,\lambda}(t)$ minimizes
$x \mapsto \frac{1}{2}(x - t)^2 + \frac{\lambda}{p} |x|^p$ over $x \in \mathbb{R}$. -/
theorem proxShrink_isMinOn {p lam t : ℝ} (hp : 1 < p) (hlam : 0 ≤ lam) (ht : 0 ≤ t) (x : ℝ) :
    (2⁻¹ : ℝ) * (proxShrink p lam t - t) ^ 2 + (lam / p) * |proxShrink p lam t| ^ p ≤
      (2⁻¹ : ℝ) * (x - t) ^ 2 + (lam / p) * |x| ^ p := by
  set ψ := proxShrink p lam t
  have hψ0 : 0 ≤ ψ := proxShrink_nonneg p lam t
  have hspec : ψ + lam * ψ ^ (p - 1) = t := proxShrink_eq_spec hp hlam ht
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < holderConjReal p := holderConjReal_pos hp
  have hyoung : |x| * ψ ^ (p - 1) ≤
      |x| ^ p / p + (ψ ^ (p - 1)) ^ holderConjReal p / holderConjReal p :=
    Real.young_inequality_of_nonneg (abs_nonneg x) (Real.rpow_nonneg hψ0 _)
      (Real.holderConjugate_iff.mpr ⟨hp, inv_add_inv_holderConjReal (by linarith) hp.ne'⟩)
  have hpow_conj : (ψ ^ (p - 1)) ^ holderConjReal p = ψ ^ p := by
    rw [← Real.rpow_mul hψ0, holderConjReal_def, mul_div_cancel₀ _ (sub_pos.mpr hp).ne']
  rw [hpow_conj] at hyoung
  have hinv := inv_add_inv_holderConjReal (by linarith : p ≠ 0) hp.ne'
  have hψ_div : ψ ^ p / holderConjReal p = ψ ^ p - ψ ^ p / p := by
    have : ψ ^ p * (p⁻¹ + (holderConjReal p)⁻¹) = ψ ^ p := by rw [hinv, mul_one]
    simp only [div_eq_mul_inv] at this ⊢
    linarith
  rw [hψ_div] at hyoung
  have hconv_ineq : ψ ^ (p - 1) * (x - ψ) ≤ (|x| ^ p - ψ ^ p) / p := by
    have h1 : x * ψ ^ (p - 1) ≤ |x| * ψ ^ (p - 1) :=
      mul_le_mul_of_nonneg_right (le_abs_self x) (Real.rpow_nonneg hψ0 _)
    have h2 : ψ ^ (p - 1) * ψ = ψ ^ p := by
      rcases hψ0.eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow hp_pos.ne', mul_zero]
      · rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
    have h3 : ψ ^ (p - 1) * (x - ψ) = x * ψ ^ (p - 1) - ψ ^ p := by
      rw [mul_sub, mul_comm (ψ ^ (p - 1)) x, h2]
    rw [h3, sub_div]
    linarith
  have hquad : (2⁻¹ : ℝ) * (x - t) ^ 2 - (2⁻¹ : ℝ) * (ψ - t) ^ 2 =
      (ψ - t) * (x - ψ) + (2⁻¹ : ℝ) * (x - ψ) ^ 2 := by ring
  have hlam_eq : ψ - t = -(lam * ψ ^ (p - 1)) := by linarith
  rw [abs_of_nonneg hψ0]
  have hmul := mul_le_mul_of_nonneg_left hconv_ineq hlam
  have hsq : 0 ≤ (2⁻¹ : ℝ) * (x - ψ) ^ 2 := by positivity
  have hdiv : lam * ((|x| ^ p - ψ ^ p) / p) = (lam / p) * |x| ^ p - (lam / p) * ψ ^ p := by ring
  rw [hdiv] at hmul
  have hsub : (ψ - t) * (x - ψ) = -(lam * (ψ ^ (p - 1) * (x - ψ))) := by
    rw [hlam_eq]; ring
  linarith

/-! ### Data-Dependent Lagrange Multiplier $\lambda^\star$ and Lemma `lem:var-characterization` -/

/-- The $\ell_p^p$ constraint functional
$\Phi_{p, y}(\lambda) = \sum_{i=1}^d \Psi_{p,\lambda}(|y_i|)^p$. -/
noncomputable def proxSum {d : ℕ} (p : ℝ) (y : EuclideanSpace ℝ (Fin d)) (lam : ℝ) : ℝ :=
  ∑ i : Fin d, (proxShrink p lam |y i|) ^ p

/-- The minimal nonnegative Lagrange multiplier
$\lambda^\star(y) = \inf \{\lambda \ge 0 \mid \sum_{i=1}^d \Psi_{p, \lambda}(|y_i|)^p \le 1\}$
from Lemma `lem:var-characterization` (display (495)). -/
noncomputable def lambdaStar {d : ℕ} (p : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf {lam : ℝ | 0 ≤ lam ∧ proxSum p y lam ≤ 1}

lemma lambdaStar_def {d : ℕ} (p : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    lambdaStar p y = sInf {lam : ℝ | 0 ≤ lam ∧ proxSum p y lam ≤ 1} := by
  rfl

private lemma continuousOn_proxSum {d : ℕ} {p : ℝ} (hp : 1 < p) (y : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (proxSum p y) (Set.Ici 0) := by
  unfold proxSum
  exact continuousOn_finsetSum Finset.univ fun i _ ↦
    (continuousOn_proxShrink hp (abs_nonneg (y i))).rpow_const fun _ _ ↦ Or.inr (by linarith)

private lemma exists_proxSum_le_one {d : ℕ} {p : ℝ} (hp : 1 < p) (y : EuclideanSpace ℝ (Fin d)) :
    ∃ lam > 0, proxSum p y lam ≤ 1 := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp_pos : 0 < p := by linarith
  set M : ℝ := lpNorm ∞ y + 1
  have hM : 0 < M := by linarith [lpNorm_nonneg ∞ y]
  set lam : ℝ := M * ((d : ℝ) + 1) ^ ((p - 1) / p)
  have hlam : 0 < lam := mul_pos hM (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨lam, hlam, ?_⟩
  unfold proxSum
  calc ∑ i : Fin d, (proxShrink p lam |y i|) ^ p
      ≤ ∑ _i : Fin d, ((M / lam) ^ (p - 1)⁻¹) ^ p := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi : |y i| ≤ M := by linarith [abs_le_lpNorm_top y i]
        have h1 : proxShrink p lam |y i| ≤ (M / lam) ^ (p - 1)⁻¹ :=
          (proxShrink_le_div_rpow hp hlam (abs_nonneg _)).trans
            (Real.rpow_le_rpow (div_nonneg (abs_nonneg _) hlam.le)
              (div_le_div_of_nonneg_right hi hlam.le) (inv_nonneg.mpr hp1.le))
        exact Real.rpow_le_rpow (proxShrink_nonneg _ _ _) h1 hp_pos.le
    _ = (d : ℝ) * ((d : ℝ) + 1)⁻¹ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        congr 1
        have hdiv : M / lam = (((d : ℝ) + 1) ^ ((p - 1) / p))⁻¹ := by
          dsimp [lam]
          rw [div_mul_eq_div_div, div_self hM.ne', one_div]
        rw [hdiv, ← Real.rpow_mul (by positivity),
          ← Real.rpow_neg (by positivity), ← Real.rpow_mul (by positivity)]
        have hexp : -((p - 1) / p) * ((p - 1)⁻¹ * p) = -1 := by
          field_simp [hp1.ne', hp_pos.ne']
        rw [hexp, Real.rpow_neg_one]
    _ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]
        linarith

lemma lambdaStar_nonneg {d : ℕ} {p : ℝ} (hp : 1 < p) (y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ lambdaStar p y := by
  rw [lambdaStar_def]
  obtain ⟨lam, hlam, hle⟩ := exists_proxSum_le_one hp y
  exact le_csInf ⟨lam, hlam.le, hle⟩ fun _ hx ↦ hx.1

lemma lambdaStar_eq_zero_of_mem {d : ℕ} {p : ℝ} (hp : 1 < p) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ unitLpBall d (ENNReal.ofReal p)) :
    lambdaStar p y = 0 := by
  have hp_pos : 0 < p := by linarith
  rw [mem_unitLpBall_iff] at hy
  have hsum0 : proxSum p y 0 ≤ 1 := by
    unfold proxSum
    have heq : ∑ i : Fin d, (proxShrink p 0 |y i|) ^ p = lpNorm (ENNReal.ofReal p) y ^ p := by
      rw [lpNorm_ofReal_rpow_eq_sum hp_pos]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [proxShrink_zero_left hp (abs_nonneg _)]
    rw [heq]
    calc lpNorm (ENNReal.ofReal p) y ^ p ≤ 1 ^ p :=
          Real.rpow_le_rpow (lpNorm_nonneg _ _) hy hp_pos.le
      _ = 1 := Real.one_rpow p
  exact le_antisymm (csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨le_rfl, hsum0⟩) (lambdaStar_nonneg hp y)

lemma lambdaStar_pos_and_proxSum_eq_one {d : ℕ} {p : ℝ} (hp : 1 < p)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∉ unitLpBall d (ENNReal.ofReal p)) :
    0 < lambdaStar p y ∧ proxSum p y (lambdaStar p y) = 1 := by
  have hp_pos : 0 < p := by linarith
  have hy_gt : 1 < lpNorm (ENNReal.ofReal p) y := not_le.mp (by rwa [mem_unitLpBall_iff] at hy)
  have hsum0_gt : 1 < proxSum p y 0 := by
    unfold proxSum
    have heq : ∑ i : Fin d, (proxShrink p 0 |y i|) ^ p = lpNorm (ENNReal.ofReal p) y ^ p := by
      rw [lpNorm_ofReal_rpow_eq_sum hp_pos]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [proxShrink_zero_left hp (abs_nonneg _)]
    rw [heq]
    calc (1 : ℝ) = 1 ^ p := (Real.one_rpow p).symm
      _ < lpNorm (ENNReal.ofReal p) y ^ p := Real.rpow_lt_rpow zero_le_one hy_gt hp_pos
  have hy_ne : ∃ i₀ : Fin d, y i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have : y = 0 := by ext i; exact hall i
    subst this
    exact hy (zero_mem_unitLpBall _)
  obtain ⟨i₀, hi₀⟩ := hy_ne
  have hstrict : ∀ {a b : ℝ}, 0 ≤ a → a < b → proxSum p y b < proxSum p y a := fun {a b} ha hab ↦ by
    unfold proxSum
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · exact Real.rpow_le_rpow (proxShrink_nonneg _ _ _)
        (proxShrink_antitone hp (abs_nonneg _) ha hab.le) hp_pos.le
    · exact Real.rpow_lt_rpow (proxShrink_nonneg _ _ _)
        (proxShrink_strictAnti hp (abs_pos.mpr hi₀) ha hab) hp_pos
  obtain ⟨Λ, hΛ_pos, hΛ_le⟩ := exists_proxSum_le_one hp y
  have hmem : (1 : ℝ) ∈ Set.Icc (proxSum p y Λ) (proxSum p y 0) := ⟨hΛ_le, hsum0_gt.le⟩
  obtain ⟨lam₀, hlam₀_mem, hlam₀_eq⟩ := intermediate_value_Icc' hΛ_pos.le
    ((continuousOn_proxSum hp y).mono (fun _ hx ↦ hx.1)) hmem
  have hlam₀_pos : 0 < lam₀ := by
    rcases hlam₀_mem.1.eq_or_lt with h0 | hpos
    · linarith [h0 ▸ hlam₀_eq]
    · exact hpos
  have hlam_eq : lambdaStar p y = lam₀ := by
    rw [lambdaStar_def]
    apply le_antisymm
    · exact csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨hlam₀_pos.le, hlam₀_eq.le⟩
    · refine le_csInf ⟨lam₀, hlam₀_pos.le, hlam₀_eq.le⟩ fun lam ⟨hlam0, hlam_le⟩ ↦ ?_
      by_contra hlt
      push Not at hlt
      have := hstrict hlam0 hlt
      linarith
  rw [hlam_eq]
  exact ⟨hlam₀_pos, hlam₀_eq⟩

private noncomputable def rsign (t : ℝ) : ℝ :=
  if 0 < t then 1 else if t < 0 then -1 else 0

private lemma rsign_of_pos {t : ℝ} (ht : 0 < t) : rsign t = 1 := by simp [rsign, ht]
private lemma rsign_of_neg {t : ℝ} (ht : t < 0) : rsign t = -1 := by
  simp [rsign, not_lt.mpr ht.le, ht]
private lemma rsign_zero : rsign 0 = 0 := by simp [rsign]
private lemma rsign_mul_abs (t : ℝ) : rsign t * |t| = t := by
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · rw [rsign_of_neg hneg, abs_of_neg hneg]; ring
  · simp [rsign_zero]
  · rw [rsign_of_pos hpos, abs_of_pos hpos, one_mul]

/-- **Lemma `lem:var-characterization`** (Variational characterization of the MLE for
$p \in (1, \infty)$): for every $y \in \mathbb{R}^d$ and $i \in [d]$,
$$\Pi_{\mathsf{B}_p^d}(y)_i = \mathrm{sign}(y_i)\,\Psi_{p, \lambda^\star(y)}(|y_i|).$$ -/
theorem mleProj_unitLpBall_apply {d : ℕ} {p : ℝ} (hp : 1 < p) (y : EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    mleProj (unitLpBall d (ENNReal.ofReal p)) y i =
      (if 0 < y i then (1 : ℝ) else if y i < 0 then -1 else 0) *
        proxShrink p (lambdaStar p y) |y i| := by
  change mleProj (unitLpBall d (ENNReal.ofReal p)) y i =
    rsign (y i) * proxShrink p (lambdaStar p y) |y i|
  have hp_pos : 0 < p := by linarith
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le
  have hcl : IsClosed (unitLpBall d (ENNReal.ofReal p)) := by
    rw [unitLpBall_def]; exact isClosed_lpBall d _ 1
  have hconv : Convex ℝ (unitLpBall d (ENNReal.ofReal p)) := by
    rw [unitLpBall_def]; exact convex_lpBall d hp1 1
  by_cases hy : y ∈ unitLpBall d (ENNReal.ofReal p)
  · rw [mleProj_eq_self_of_mem hcl hy, lambdaStar_eq_zero_of_mem hp hy,
      proxShrink_zero_left hp (abs_nonneg _), rsign_mul_abs]
  · obtain ⟨hlam_pos, hsum_eq⟩ := lambdaStar_pos_and_proxSum_eq_one hp hy
    set lam := lambdaStar p y
    let x : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 fun j : Fin d ↦ rsign (y j) * proxShrink p lam |y j|
    have hxi_abs : ∀ j : Fin d, |x j| = proxShrink p lam |y j| := fun j ↦ by
      change |rsign (y j) * proxShrink p lam (|y j|)| = _
      rcases lt_trichotomy (y j) 0 with hneg | hzero | hpos
      · rw [rsign_of_neg hneg, neg_one_mul, abs_neg, abs_of_nonneg (proxShrink_nonneg _ _ _)]
      · rw [hzero, rsign_zero, zero_mul, abs_zero, proxShrink_zero_right hp hlam_pos.le]
      · rw [rsign_of_pos hpos, one_mul, abs_of_nonneg (proxShrink_nonneg _ _ _)]
    have hx_mem : x ∈ unitLpBall d (ENNReal.ofReal p) := by
      rw [mem_unitLpBall_iff, lpNorm_ofReal hp_pos]
      have hsum : ∑ j : Fin d, |x j| ^ p = 1 := by
        simpa only [proxSum, hxi_abs] using hsum_eq
      rw [hsum, Real.one_rpow]
    have hx_eq : x = mleProj (unitLpBall d (ENNReal.ofReal p)) y := by
      rw [eq_mleProj_iff_inner_le_zero ⟨0, zero_mem_unitLpBall _⟩ hcl hconv]
      refine ⟨hx_mem, fun θ hθ ↦ ?_⟩
      rw [mem_unitLpBall_iff] at hθ
      have hdiff : ∀ j : Fin d, y j - x j = lam * (rsign (y j) * |x j| ^ (p - 1)) := fun j ↦ by
        have hspec := proxShrink_eq_spec hp hlam_pos.le (abs_nonneg (y j))
        rw [← hxi_abs j] at hspec
        have h1 : rsign (y j) * |y j| = y j := rsign_mul_abs (y j)
        have h2 : x j = rsign (y j) * |x j| := by
          change rsign (y j) * proxShrink p lam |y j| = _
          rw [hxi_abs j]
        calc y j - x j = rsign (y j) * |y j| - rsign (y j) * |x j| := by rw [h1, ← h2]
          _ = rsign (y j) * (|y j| - |x j|) := by ring
          _ = rsign (y j) * (lam * |x j| ^ (p - 1)) := by congr 1; linarith
          _ = lam * (rsign (y j) * |x j| ^ (p - 1)) := by ring
      let w : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 fun j : Fin d ↦ rsign (y j) * |x j| ^ (p - 1)
      have hw_norm : lpNorm (ENNReal.ofReal (holderConjReal p)) w = 1 := by
        rw [lpNorm_ofReal (holderConjReal_pos hp)]
        have hsum : ∑ j : Fin d, |w j| ^ holderConjReal p = 1 := by
          have hterm : ∀ j : Fin d, |w j| ^ holderConjReal p = |x j| ^ p := fun j ↦ by
            change |rsign (y j) * (|x j| ^ (p - 1))| ^ holderConjReal p = _
            rcases lt_trichotomy (y j) 0 with hneg | hzero | hpos
            · rw [rsign_of_neg hneg, neg_one_mul, abs_neg,
                abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
                ← Real.rpow_mul (abs_nonneg _), holderConjReal_def,
                mul_div_cancel₀ _ (sub_pos.mpr hp).ne']
            · have hx0 : |x j| = 0 := by
                rw [hxi_abs j, hzero, abs_zero, proxShrink_zero_right hp hlam_pos.le]
              rw [hzero, rsign_zero, zero_mul, abs_zero, hx0,
                Real.zero_rpow (holderConjReal_pos hp).ne', Real.zero_rpow hp_pos.ne']
            · rw [rsign_of_pos hpos, one_mul,
                abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
                ← Real.rpow_mul (abs_nonneg _), holderConjReal_def,
                mul_div_cancel₀ _ (sub_pos.mpr hp).ne']
          simp_rw [hterm, hxi_abs]
          exact hsum_eq
        rw [hsum, Real.one_rpow]
      have hinner_eq : ⟪y - x, θ - x⟫ = lam * (⟪θ, w⟫ - 1) := by
        rw [PiLp.inner_apply, PiLp.inner_apply]
        have hx_inner : ∑ j : Fin d, x j * w j = 1 := by
          have hterm : ∀ j : Fin d, x j * w j = |x j| ^ p := fun j ↦ by
            change (rsign (y j) * proxShrink p lam |y j|) *
                (rsign (y j) * |x j| ^ (p - 1)) = _
            rw [← hxi_abs j]
            rcases lt_trichotomy (y j) 0 with hneg | hzero | hpos
            · rw [rsign_of_neg hneg]
              have hxpos : 0 < |x j| := by
                rw [hxi_abs j]; exact proxShrink_pos hp hlam_pos.le (abs_pos.mpr hneg.ne)
              have : (-1 * |x j|) * (-1 * |x j| ^ (p - 1)) = |x j| ^ (p - 1) * |x j| := by ring
              rw [this, ← Real.rpow_add_one hxpos.ne', sub_add_cancel]
            · have hx0 : |x j| = 0 := by
                rw [hxi_abs j, hzero, abs_zero, proxShrink_zero_right hp hlam_pos.le]
              rw [hzero, rsign_zero, hx0, Real.zero_rpow hp_pos.ne']
              ring
            · rw [rsign_of_pos hpos]
              have hxpos : 0 < |x j| := by
                rw [hxi_abs j]; exact proxShrink_pos hp hlam_pos.le (abs_pos.mpr hpos.ne')
              have : (1 * |x j|) * (1 * |x j| ^ (p - 1)) = |x j| ^ (p - 1) * |x j| := by ring
              rw [this, ← Real.rpow_add_one hxpos.ne', sub_add_cancel]
          simp_rw [hterm, hxi_abs]
          exact hsum_eq
        calc ∑ j : Fin d, ⟪(y - x) j, (θ - x) j⟫
            = ∑ j : Fin d, lam * (θ j * w j - x j * w j) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, hdiff j]
              change (θ j - x j) * (lam * w j) = _
              ring
          _ = lam * (∑ j : Fin d, θ j * w j - ∑ j : Fin d, x j * w j) := by
              rw [← Finset.mul_sum, Finset.sum_sub_distrib]
          _ = lam * ((∑ j : Fin d, ⟪θ j, w j⟫) - 1) := by
              rw [hx_inner]
              congr 2
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp [mul_comm]
      rw [hinner_eq]
      have hholder : ⟪θ, w⟫ ≤ 1 := by
        calc ⟪θ, w⟫ ≤ lpNorm (ENNReal.ofReal p) θ * lpNorm (ENNReal.ofReal (holderConjReal p)) w :=
              inner_le_lpNorm_mul_lpNorm hp θ w
          _ ≤ 1 * 1 := by
              rw [hw_norm]
              exact mul_le_mul_of_nonneg_right hθ zero_le_one
          _ = 1 := one_mul 1
      nlinarith
    rw [← hx_eq]

/-- Fixed-point coordinate equation (display (503)):
$|y_i| = |\Pi_{\mathsf{B}_p^d}(y)_i| + \lambda^\star(y) |\Pi_{\mathsf{B}_p^d}(y)_i|^{p-1}$. -/
theorem abs_eq_abs_mleProj_add_lambdaStar {d : ℕ} {p : ℝ} (hp : 1 < p)
    (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |y i| = |mleProj (unitLpBall d (ENNReal.ofReal p)) y i| +
      lambdaStar p y * |mleProj (unitLpBall d (ENNReal.ofReal p)) y i| ^ (p - 1) := by
  have hlam : 0 ≤ lambdaStar p y := lambdaStar_nonneg hp y
  have habs : |mleProj (unitLpBall d (ENNReal.ofReal p)) y i| =
      proxShrink p (lambdaStar p y) |y i| := by
    rw [mleProj_unitLpBall_apply hp y i]
    change |rsign (y i) * proxShrink p (lambdaStar p y) (|y i|)| = _
    rcases lt_trichotomy (y i) 0 with hneg | hzero | hpos
    · rw [rsign_of_neg hneg, neg_one_mul, abs_neg, abs_of_nonneg (proxShrink_nonneg _ _ _)]
    · rw [hzero, rsign_zero, zero_mul, abs_zero, proxShrink_zero_right hp hlam]
    · rw [rsign_of_pos hpos, one_mul, abs_of_nonneg (proxShrink_nonneg _ _ _)]
  rw [habs, proxShrink_eq_spec hp hlam (abs_nonneg (y i))]

/-- Coordinatewise difference magnitude: $|y_i - \Pi_{\mathsf{B}_p^d}(y)_i| =
\lambda^\star(y) |\Pi_{\mathsf{B}_p^d}(y)_i|^{p-1}$. -/
theorem abs_sub_mleProj_eq_lambdaStar_mul {d : ℕ} {p : ℝ} (hp : 1 < p)
    (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |y i - mleProj (unitLpBall d (ENNReal.ofReal p)) y i| =
      lambdaStar p y * |mleProj (unitLpBall d (ENNReal.ofReal p)) y i| ^ (p - 1) := by
  have hlam : 0 ≤ lambdaStar p y := lambdaStar_nonneg hp y
  have happly := mleProj_unitLpBall_apply hp y i
  have hfixed := abs_eq_abs_mleProj_add_lambdaStar hp y i
  set ψ := proxShrink p (lambdaStar p y) |y i|
  have hψ_nn : 0 ≤ ψ := proxShrink_nonneg _ _ _
  have hψ_le : ψ ≤ |y i| := proxShrink_le_self hp hlam (abs_nonneg _)
  have habs_diff : |y i - mleProj (unitLpBall d (ENNReal.ofReal p)) y i| = |y i| - ψ := by
    rw [happly]
    change |y i - rsign (y i) * ψ| = _
    rcases lt_trichotomy (y i) 0 with hneg | hzero | hpos
    · rw [rsign_of_neg hneg, neg_one_mul, sub_neg_eq_add, abs_of_neg hneg]
      rw [abs_of_nonpos (by linarith [abs_of_neg hneg])]
      ring
    · rw [hzero, rsign_zero, zero_mul, sub_zero, abs_zero]
      have : ψ = 0 := by dsimp [ψ]; rw [hzero, abs_zero, proxShrink_zero_right hp hlam]
      linarith
    · rw [rsign_of_pos hpos, one_mul, abs_of_pos hpos]
      rw [abs_of_nonneg (by linarith [abs_of_pos hpos])]
  have habs_proj : |mleProj (unitLpBall d (ENNReal.ofReal p)) y i| = ψ := by
    rw [happly]
    change |rsign (y i) * ψ| = _
    rcases lt_trichotomy (y i) 0 with hneg | hzero | hpos
    · rw [rsign_of_neg hneg, neg_one_mul, abs_neg, abs_of_nonneg hψ_nn]
    · rw [hzero, rsign_zero, zero_mul, abs_zero]
      symm; dsimp [ψ]; rw [hzero, abs_zero, proxShrink_zero_right hp hlam]
    · rw [rsign_of_pos hpos, one_mul, abs_of_nonneg hψ_nn]
  rw [habs_diff, habs_proj]
  rw [habs_proj] at hfixed
  linarith

/-- Sign preservation: if $y_i \le 0$ then $\Pi_{\mathsf{B}_p^d}(y)_i \le 0$, and if $y_i \ge 0$
then $\Pi_{\mathsf{B}_p^d}(y)_i \ge 0$. -/
lemma mleProj_unitLpBall_nonpos_of_nonpos {d : ℕ} {p : ℝ} (hp : 1 < p)
    (y : EuclideanSpace ℝ (Fin d)) {i : Fin d} (hyi : y i ≤ 0) :
    mleProj (unitLpBall d (ENNReal.ofReal p)) y i ≤ 0 := by
  rw [mleProj_unitLpBall_apply hp y i]
  change rsign (y i) * proxShrink p (lambdaStar p y) |y i| ≤ 0
  rcases hyi.lt_or_eq with hlt | heq
  · rw [rsign_of_neg hlt, neg_one_mul]
    linarith [proxShrink_nonneg p (lambdaStar p y) |y i|]
  · rw [heq, rsign_zero, zero_mul]

lemma mleProj_unitLpBall_nonneg_of_nonneg {d : ℕ} {p : ℝ} (hp : 1 < p)
    (y : EuclideanSpace ℝ (Fin d)) {i : Fin d} (hyi : 0 ≤ y i) :
    0 ≤ mleProj (unitLpBall d (ENNReal.ofReal p)) y i := by
  rw [mleProj_unitLpBall_apply hp y i]
  change 0 ≤ rsign (y i) * proxShrink p (lambdaStar p y) |y i|
  rcases hyi.lt_or_eq with hlt | heq
  · rw [rsign_of_pos hlt, one_mul]
    exact proxShrink_nonneg p (lambdaStar p y) |y i|
  · rw [← heq, rsign_zero, zero_mul]

/-- Display `eqn:lambda-equation-prop-easy`: when $y \notin \mathsf{B}_p^d$,
$\lambda^\star(y) = \|y - \Pi_{\mathsf{B}_p^d}(y)\|_q$ (and $\|\Pi_{\mathsf{B}_p^d}(y)\|_p = 1$). -/
theorem lambdaStar_eq_lpNorm_sub_of_not_mem {d : ℕ} {p : ℝ} (hp : 1 < p)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∉ unitLpBall d (ENNReal.ofReal p)) :
    lambdaStar p y = lpNorm (ENNReal.ofReal (holderConjReal p))
      (y - mleProj (unitLpBall d (ENNReal.ofReal p)) y) := by
  obtain ⟨hlam_pos, hsum_eq⟩ := lambdaStar_pos_and_proxSum_eq_one hp hy
  have hq_pos : 0 < holderConjReal p := holderConjReal_pos hp
  rw [lpNorm_ofReal hq_pos]
  have hsum :
      ∑ i : Fin d, |(y - mleProj (unitLpBall d (ENNReal.ofReal p)) y) i| ^ holderConjReal p =
      (lambdaStar p y) ^ holderConjReal p := by
    have hterm : ∀ i : Fin d,
        |(y - mleProj (unitLpBall d (ENNReal.ofReal p)) y) i| ^ holderConjReal p =
          (lambdaStar p y) ^ holderConjReal p *
            (proxShrink p (lambdaStar p y) |y i|) ^ p := fun i ↦ by
      change |y i - mleProj (unitLpBall d (ENNReal.ofReal p)) y i| ^ holderConjReal p = _
      rw [abs_sub_mleProj_eq_lambdaStar_mul hp y i,
        Real.mul_rpow hlam_pos.le (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (abs_nonneg _), holderConjReal_def,
        mul_div_cancel₀ _ (sub_pos.mpr hp).ne']
      congr 2
      rw [mleProj_unitLpBall_apply hp y i]
      change |rsign (y i) * proxShrink p (lambdaStar p y) (|y i|)| = _
      rcases lt_trichotomy (y i) 0 with hneg | hzero | hpos
      · rw [rsign_of_neg hneg, neg_one_mul, abs_neg, abs_of_nonneg (proxShrink_nonneg _ _ _)]
      · rw [hzero, rsign_zero, zero_mul, abs_zero, proxShrink_zero_right hp hlam_pos.le]
      · rw [rsign_of_pos hpos, one_mul, abs_of_nonneg (proxShrink_nonneg _ _ _)]
    simp_rw [hterm, ← Finset.mul_sum]
    change (lambdaStar p y) ^ holderConjReal p * proxSum p y (lambdaStar p y) = _
    rw [hsum_eq, mul_one]
  rw [hsum, ← Real.rpow_mul hlam_pos.le, mul_inv_cancel₀ hq_pos.ne', Real.rpow_one]

end

end Papers.arxiv_2506_10354
