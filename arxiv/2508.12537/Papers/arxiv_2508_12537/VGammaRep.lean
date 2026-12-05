module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Sergeev, "On algebraic structures
   underlying the rational Kashiwara-Miwa-type models", arXiv:2508.12537 (v1),
   https://arxiv.org/abs/2508.12537v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12537.FockCoproduct
public import Papers.arxiv_2508_12537.VForm
public import PaperLib.Analysis.QCalculus.BaileyPsi
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Representation $\mathbb{V}_\gamma$ and Decomposition $\mathbb{F} \oplus \mathbb{F}$ (Sections
5.1–5.4)

Formalization of Sections 5.1–5.4 of Sergey Sergeev, *On algebraic structures underlying the
rational Kashiwara-Miwa-type models* (`arXiv:2508.12537v1`), under standard Lean axioms:

- **Section 5.1 (`w2-1`, `Vrep`)**: The bilateral lattice representation
  $\pi_{\omega,\mu}^{(\gamma)}$ on $\mathbb{Z} \to \mathbb{C}$, `GenQOscillator.RepTuple`, and
  `VFormAction` on $\mathbb{S} = \{\gamma q^m : m \in \mathbb{Z}\}$.
- **Section 5.2 (Proposition 5.1, `F2V`)**: Decomposition $\mathbb{V}_\gamma = \mathbb{F}_+ \oplus
  \mathbb{F}_-$, ladder actions, completeness, orthogonality, and reduction at $\gamma = q^{1/2}$.
- **Section 5.3 (`V-V-1`, `V-sum`)**: Intertwining kernel $V_x^{(\epsilon)}(m, m')$, bilinear
  expansion, summation/orthogonality law via Bailey's ${}_6\psi_6$, and projections
  $\mathcal{P}^{(\pm)}$.
- **Section 5.4**: Normalisation constant $M_\gamma$ via the quintuple product identity and
  bilateral $\mathbb{V}_\gamma$ expansion of the 3-$j$ symbols $\{a, b, c\}$.
-/

public section

namespace Papers.arxiv_2508_12537

open Complex TauCeti QCalculus Filter Topology

/-! ### Common private helpers -/

private lemma norm_sq_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; nlinarith [norm_nonneg q]

private lemma tsum_int_shift (f : ℤ → ℂ) (k : ℤ) : (∑' m : ℤ, f (m + k)) = ∑' m : ℤ, f m :=
  (Equiv.addRight k).tsum_eq f

private lemma qBracket_sq_ne_one {z : ℂ} (hbr : qBracket z ≠ 0) : z ^ 2 ≠ 1 := fun h =>
  hbr (by rw [qBracket_def, sub_eq_zero]; exact eq_inv_of_mul_eq_one_left (by simpa [sq] using h))

private lemma cpow_half_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [sq, ← Complex.cpow_add _ _ hz]; norm_num

private lemma cpow_half_ne_zero {z : ℂ} (hz : z ≠ 0) : z ^ (1 / 2 : ℂ) ≠ 0 := fun h => by
  have h2 := cpow_half_sq z; rw [h] at h2; exact hz (by simpa using h2.symm)

private lemma one_sub_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {n : ℕ} (hn : n ≠ 0) :
    1 - q ^ n ≠ 0 := fun h => by
  have h1 : ‖q ^ n‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
  have h2 : ‖q ^ n‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq hn
  linarith

private lemma qh_sq_shift {qh : ℂ} (hqh0 : qh ≠ 0) (m : ℤ) :
    (qh ^ ((m + 1) ^ 2) = qh ^ (m ^ 2) * qh * (qh ^ 2) ^ m) ∧
    (qh ^ ((m - 1) ^ 2) = qh ^ (m ^ 2) * qh * ((qh ^ 2) ^ m)⁻¹) := by
  refine ⟨?_, ?_⟩
  · rw [← zpow_natCast qh 2, ← zpow_mul, ← zpow_add_one₀ hqh0, ← zpow_add₀ hqh0]; congr 1; ring
  · rw [← zpow_natCast qh 2, ← zpow_mul, ← zpow_neg, ← zpow_add_one₀ hqh0, ← zpow_add₀ hqh0]
    congr 1; ring

private lemma summable_int_q_quad_gamma {r g : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (hg : 0 < g)
    (c : ℤ) (hc : 1 ≤ c) (s : ℤ) :
    Summable (fun m : ℤ => r ^ (c * m * m) * g ^ (s * m)) := by
  by_cases hr' : r = 0
  · subst hr'
    refine summable_of_ne_finset_zero (s := {0}) fun m hm => ?_
    have hm0 : m ≠ 0 := by simpa using hm
    rw [zero_zpow _ (mul_ne_zero (mul_ne_zero (by omega) hm0) hm0), zero_mul]
  · have hpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr')
    have hrc : r ^ c < 1 := by
      lift c to ℕ using (by omega); rw [zpow_natCast]; exact pow_lt_one₀ hr0 hr (by omega)
    have hrc_pos : 0 < r ^ c := zpow_pos hpos c
    have hq : ‖(r ^ c) ^ 2‖ < 1 := by rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith
    refine (QCalculus.summable_norm_jacobi_triple_product (q := (r ^ c) ^ 2)
      (z := r ^ c * g ^ s) hq (mul_ne_zero hrc_pos.ne' (zpow_ne_zero s hg.ne'))).congr fun m => ?_
    rw [norm_mul, norm_mul, norm_zpow, norm_zpow, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
      Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (mul_nonneg hrc_pos.le (zpow_nonneg
        hg.le _)), mul_zpow, ← zpow_mul r c m, ← zpow_mul g s m, ← zpow_natCast (r ^ c) 2,
      ← zpow_mul (r ^ c), ← zpow_mul r c, ← mul_assoc, ← zpow_add₀ hpos.ne']
    have hdvd : (2 : ℤ) ∣ m * (m - 1) := by
      rcases Int.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨j * (j + j - 1), by ring⟩
      · exact ⟨(2 * j + 1) * j, by ring⟩
    have hexp : c * ((2 : ℕ) * (m * (m - 1) / 2)) + c * m = c * m * m := by
      have := Int.mul_ediv_cancel' hdvd; push_cast; linear_combination c * this
    rw [hexp, mul_comm s m]

/-! ### Section 5.1: Representation $\pi_{\omega,\mu}^{(\gamma)}$ on $\mathbb{Z} \to \mathbb{C}$ -/

section Section51

/-- Lattice basis vector $|m\rangle$ in $\mathbb{Z} \to \mathbb{C}$ (Section 5.1, eq. `w2-1`). -/
def vGammaBasisVec (m : ℤ) : ℤ → ℂ := fun n => if n = m then 1 else 0

theorem vGammaBasisVec_def (m : ℤ) :
    vGammaBasisVec m = fun n => if n = m then 1 else 0 := by rfl

@[simp]
theorem vGammaBasisVec_apply (m n : ℤ) :
    vGammaBasisVec m n = if n = m then 1 else 0 := by rfl

theorem vGammaBasisVec_self (m : ℤ) : vGammaBasisVec m m = 1 := by simp

theorem vGammaBasisVec_ne {m n : ℤ} (h : n ≠ m) : vGammaBasisVec m n = 0 := by simp [h]

/-- Weyl multiplication operator $\boldsymbol{u} |m\rangle = \gamma q^m |m\rangle$ (`w2-1`). -/
noncomputable def vGammaU (q γ : ℂ) : Module.End ℂ (ℤ → ℂ) where
  toFun f n := γ * q ^ n * f n
  map_add' _ _ := by ext n; simp [mul_add]
  map_smul' _ _ := by ext n; simp [mul_left_comm]

theorem vGammaU_apply_fn (q γ : ℂ) (f : ℤ → ℂ) :
    vGammaU q γ f = fun n => γ * q ^ n * f n := by rfl

@[simp]
theorem vGammaU_apply (q γ : ℂ) (f : ℤ → ℂ) (n : ℤ) :
    vGammaU q γ f n = γ * q ^ n * f n := by rfl

/-- Weyl shift operator $\boldsymbol{v} |m\rangle = |m + 1\rangle$ (`w2-1`). -/
def vGammaVOp : Module.End ℂ (ℤ → ℂ) where
  toFun f n := f (n - 1)
  map_add' _ _ := by ext n; rfl
  map_smul' _ _ := by ext n; rfl

@[simp]
theorem vGammaVOp_apply (f : ℤ → ℂ) (n : ℤ) : vGammaVOp f n = f (n - 1) := by rfl

/-- Weyl commutation $\boldsymbol{u}\boldsymbol{v} = q \boldsymbol{v}\boldsymbol{u}$ (`w2-1`). -/
theorem vGammaU_mul_vGammaVOp {q : ℂ} (hq0 : q ≠ 0) (γ : ℂ) :
    vGammaU q γ * vGammaVOp = q • (vGammaVOp * vGammaU q γ) := by
  ext f n
  simp only [mul_apply_eq_comp, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    vGammaU_apply, vGammaVOp_apply]
  rw [show q ^ n = q * q ^ (n - 1) by rw [← zpow_one_add₀ hq0]; congr 1; ring]; ring

/-- Operator $\pi_{\omega,\mu}^{(\gamma)}(\mathcal{K}_0)$ on $\mathbb{Z} \to \mathbb{C}$
(`Vrep`). -/
noncomputable def vGammaK0 (q γ : ℂ) : Module.End ℂ (ℤ → ℂ) where
  toFun f n := f (n - 1) / qBracket (γ * q ^ (n - 1)) - f (n + 1) / qBracket (γ * q ^ (n + 1))
  map_add' _ _ := by ext n; simp [add_div]; ring
  map_smul' _ _ := by ext n; simp [mul_div_assoc, mul_sub]

@[simp]
theorem vGammaK0_apply (q γ : ℂ) (f : ℤ → ℂ) (n : ℤ) :
    vGammaK0 q γ f n =
      f (n - 1) / qBracket (γ * q ^ (n - 1)) - f (n + 1) / qBracket (γ * q ^ (n + 1)) := by rfl

/-- Operator $\pi_{\omega,\mu}^{(\gamma)}(\mathcal{K}) = \omega \mathcal{K}_0$ (`Vrep`). -/
noncomputable def vGammaK (q γ ω : ℂ) : Module.End ℂ (ℤ → ℂ) := ω • vGammaK0 q γ

theorem vGammaK_def (q γ ω : ℂ) : vGammaK q γ ω = ω • vGammaK0 q γ := by rfl

@[simp]
theorem vGammaK_apply (q γ ω : ℂ) (f : ℤ → ℂ) (n : ℤ) :
    vGammaK q γ ω f n = ω * vGammaK0 q γ f n := by rfl

/-- Operator $\pi_{\omega,\mu}^{(\gamma)}(\mathcal{K}') = \omega^{-1} \mathcal{K}_0$ (`Vrep`). -/
noncomputable def vGammaKPrime (q γ ω : ℂ) : Module.End ℂ (ℤ → ℂ) := ω⁻¹ • vGammaK0 q γ

theorem vGammaKPrime_def (q γ ω : ℂ) : vGammaKPrime q γ ω = ω⁻¹ • vGammaK0 q γ := by rfl

@[simp]
theorem vGammaKPrime_apply (q γ ω : ℂ) (f : ℤ → ℂ) (n : ℤ) :
    vGammaKPrime q γ ω f n = ω⁻¹ * vGammaK0 q γ f n := by rfl

/-- Operator $\pi_{\omega,\mu}^{(\gamma)}(\mathcal{E}^+)$ on $\mathbb{Z} \to \mathbb{C}$
(`Vrep`). -/
noncomputable def vGammaEPlus (q γ μ : ℂ) : Module.End ℂ (ℤ → ℂ) where
  toFun f n :=
    μ⁻¹ * (γ * q ^ (n + 1) / qBracket (γ * q ^ (n + 1)) * f (n + 1) -
      (γ * q ^ (n - 1))⁻¹ / qBracket (γ * q ^ (n - 1)) * f (n - 1))
  map_add' _ _ := by ext n; simp; ring
  map_smul' _ _ := by ext n; simp; ring

@[simp]
theorem vGammaEPlus_apply (q γ μ : ℂ) (f : ℤ → ℂ) (n : ℤ) :
    vGammaEPlus q γ μ f n =
      μ⁻¹ * (γ * q ^ (n + 1) / qBracket (γ * q ^ (n + 1)) * f (n + 1) -
        (γ * q ^ (n - 1))⁻¹ / qBracket (γ * q ^ (n - 1)) * f (n - 1)) := by rfl

/-- Operator $\pi_{\omega,\mu}^{(\gamma)}(\mathcal{E}^-)$ on $\mathbb{Z} \to \mathbb{C}$
(`Vrep`). -/
noncomputable def vGammaEMinus (q γ μ : ℂ) : Module.End ℂ (ℤ → ℂ) where
  toFun f n :=
    μ * (γ * q ^ (n - 1) / qBracket (γ * q ^ (n - 1)) * f (n - 1) -
      (γ * q ^ (n + 1))⁻¹ / qBracket (γ * q ^ (n + 1)) * f (n + 1))
  map_add' _ _ := by ext n; simp; ring
  map_smul' _ _ := by ext n; simp; ring

@[simp]
theorem vGammaEMinus_apply (q γ μ : ℂ) (f : ℤ → ℂ) (n : ℤ) :
    vGammaEMinus q γ μ f n =
      μ * (γ * q ^ (n - 1) / qBracket (γ * q ^ (n - 1)) * f (n - 1) -
        (γ * q ^ (n + 1))⁻¹ / qBracket (γ * q ^ (n + 1)) * f (n + 1)) := by rfl

theorem vGammaK0_basisVec (q γ : ℂ) (m : ℤ) :
    vGammaK0 q γ (vGammaBasisVec m) =
      (qBracket (γ * q ^ m))⁻¹ • (vGammaBasisVec (m + 1) - vGammaBasisVec (m - 1)) := by
  ext n; simp only [vGammaK0_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, vGammaBasisVec_apply]
  split_ifs <;> first | omega | simp_all [div_eq_mul_inv]

theorem vGammaEPlus_basisVec (q γ μ : ℂ) (m : ℤ) :
    vGammaEPlus q γ μ (vGammaBasisVec m) =
      (μ⁻¹ * (qBracket (γ * q ^ m))⁻¹) •
        ((γ * q ^ m) • vGammaBasisVec (m - 1) - (γ * q ^ m)⁻¹ • vGammaBasisVec (m + 1)) := by
  ext n
  simp only [vGammaEPlus_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, vGammaBasisVec_apply]
  by_cases h1 : n = m - 1
  · subst h1
    simp only [show m - 1 + 1 = m by ring, show m - 1 - 1 ≠ m by omega,
      show m - 1 ≠ m + 1 by omega, ↓reduceIte, mul_one, mul_zero, sub_zero, div_eq_mul_inv]; ring
  · by_cases h2 : n = m + 1
    · subst h2
      simp only [show m + 1 + 1 ≠ m by omega, show m + 1 - 1 = m by ring,
        show m + 1 ≠ m - 1 by omega, ↓reduceIte, mul_one, mul_zero, zero_sub, div_eq_mul_inv]; ring
    · simp only [show n + 1 ≠ m by omega, show n - 1 ≠ m by omega, h1, h2, ↓reduceIte,
        mul_zero, sub_self]

theorem vGammaEMinus_basisVec (q γ μ : ℂ) (m : ℤ) :
    vGammaEMinus q γ μ (vGammaBasisVec m) =
      (μ * (qBracket (γ * q ^ m))⁻¹) •
        ((γ * q ^ m) • vGammaBasisVec (m + 1) - (γ * q ^ m)⁻¹ • vGammaBasisVec (m - 1)) := by
  ext n
  simp only [vGammaEMinus_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, vGammaBasisVec_apply]
  by_cases h1 : n = m + 1
  · subst h1
    simp only [show m + 1 - 1 = m by ring, show m + 1 + 1 ≠ m by omega,
      show m + 1 ≠ m - 1 by omega, ↓reduceIte, mul_one, mul_zero, sub_zero, div_eq_mul_inv]; ring
  · by_cases h2 : n = m - 1
    · subst h2
      simp only [show m - 1 - 1 ≠ m by omega, show m - 1 + 1 = m by ring,
        show m - 1 ≠ m + 1 by omega, ↓reduceIte, mul_one, mul_zero, zero_sub, div_eq_mul_inv]; ring
    · simp only [show n - 1 ≠ m by omega, show n + 1 ≠ m by omega, h1, h2, ↓reduceIte,
        mul_zero, sub_self]

private lemma vGamma_rel_setup {q γ : ℂ} (hq0 : q ≠ 0) (hγ0 : γ ≠ 0)
    (hbr : ∀ m : ℤ, qBracket (γ * q ^ m) ≠ 0) (n : ℤ) :
    let ξ := γ * q ^ n
    (ξ ≠ 0) ∧ (γ * q ^ (n + 1) = q * ξ) ∧ (γ * q ^ (n - 1) = q⁻¹ * ξ) ∧
    (γ * q ^ (n - 1 - 1) = q⁻¹ ^ 2 * ξ) ∧ (γ * q ^ (n + 1 + 1) = q ^ 2 * ξ) ∧
    (ξ ^ 2 - 1 ≠ 0) ∧ (q ^ 2 * ξ ^ 2 - 1 ≠ 0) ∧ (ξ ^ 2 - q ^ 2 ≠ 0) ∧
    (qBracket ξ = (ξ ^ 2 - 1) / ξ) ∧ (qBracket (q * ξ) = (q ^ 2 * ξ ^ 2 - 1) / (q * ξ)) ∧
    (qBracket (q⁻¹ * ξ) = (ξ ^ 2 - q ^ 2) / (q * ξ)) ∧
    (qBracket (q ^ 2 * ξ) ≠ 0) ∧ (qBracket (q⁻¹ ^ 2 * ξ) ≠ 0) := by
  intro ξ
  have hξ : ξ ≠ 0 := mul_ne_zero hγ0 (zpow_ne_zero n hq0)
  have h1 : γ * q ^ (n + 1) = q * ξ := by dsimp [ξ]; rw [zpow_add_one₀ hq0]; ring
  have h2 : γ * q ^ (n - 1) = q⁻¹ * ξ := by dsimp [ξ]; rw [zpow_sub_one₀ hq0]; ring
  have h5 : γ * q ^ (n - 1 - 1) = q⁻¹ ^ 2 * ξ := by
    dsimp [ξ]; rw [zpow_sub_one₀ hq0, zpow_sub_one₀ hq0]; ring
  have h6 : γ * q ^ (n + 1 + 1) = q ^ 2 * ξ := by
    dsimp [ξ]; rw [zpow_add_one₀ hq0, zpow_add_one₀ hq0]; ring
  have hq0b : qBracket ξ = (ξ ^ 2 - 1) / ξ := by rw [qBracket_def]; field_simp [hξ]
  have hq1b : qBracket (q * ξ) = (q ^ 2 * ξ ^ 2 - 1) / (q * ξ) := by
    rw [qBracket_def]; field_simp [hq0, hξ]
  have hq_1b : qBracket (q⁻¹ * ξ) = (ξ ^ 2 - q ^ 2) / (q * ξ) := by
    rw [qBracket_def]; field_simp [hq0, hξ]
  have hp0 : ξ ^ 2 - 1 ≠ 0 := fun h => by
    have := hbr n; rw [hq0b, h, zero_div] at this; exact this rfl
  have hp1 : q ^ 2 * ξ ^ 2 - 1 ≠ 0 := fun h => by
    have := h1 ▸ hbr (n + 1); rw [hq1b, h, zero_div] at this; exact this rfl
  have hp_1 : ξ ^ 2 - q ^ 2 ≠ 0 := fun h => by
    have := h2 ▸ hbr (n - 1); rw [hq_1b, h, zero_div] at this; exact this rfl
  exact ⟨hξ, h1, h2, h5, h6, hp0, hp1, hp_1, hq0b, hq1b, hq_1b,
    h6 ▸ hbr (n + 1 + 1), h5 ▸ hbr (n - 1 - 1)⟩

private lemma vGamma_rels {q γ μ : ℂ} (hq0 : q ≠ 0) (hγ0 : γ ≠ 0) (hμ0 : μ ≠ 0)
    (hbr : ∀ m : ℤ, qBracket (γ * q ^ m) ≠ 0) :
    (vGammaK0 q γ * vGammaEPlus q γ μ = q • (vGammaEPlus q γ μ * vGammaK0 q γ)) ∧
    (vGammaK0 q γ * vGammaEMinus q γ μ = q⁻¹ • (vGammaEMinus q γ μ * vGammaK0 q γ)) ∧
    (vGammaEPlus q γ μ * vGammaEMinus q γ μ = 1 - q⁻¹ • (vGammaK0 q γ * vGammaK0 q γ)) ∧
    (vGammaEMinus q γ μ * vGammaEPlus q γ μ = 1 - q • (vGammaK0 q γ * vGammaK0 q γ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    ext f n
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, LinearMap.smul_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vGammaK0_apply, vGammaEPlus_apply,
      vGammaEMinus_apply]
    obtain ⟨hξ, h1, h2, h5, h6, hp0, hp1, hp_1, hq0b, hq1b, hq_1b, hb2, hb_2⟩ :=
      vGamma_rel_setup hq0 hγ0 hbr n
    simp only [h1, h2, h5, h6, show n - 1 + 1 = n by ring, show n + 1 - 1 = n by ring,
      hq0b, hq1b, hq_1b]
    generalize γ * q ^ n = ξ at hξ hp0 hp1 hp_1 hb2 hb_2 ⊢
    have hp1' : ξ ^ 2 * q ^ 2 - 1 ≠ 0 := by rwa [mul_comm]
    field_simp [hq0, hγ0, hμ0, hξ, hp0, hp1, hp1', hp_1, hb2, hb_2]; ring)

/-- The `GenQOscillator.RepTuple` for $\pi_{\omega,\mu}^{(\gamma)}$ on $\mathbb{Z} \to \mathbb{C}$
(Section 5.1, eq. `Vrep`). -/
noncomputable def vGammaRepTuple {q γ ω μ : ℂ} (hq0 : q ≠ 0) (hγ0 : γ ≠ 0) (hω0 : ω ≠ 0)
    (hμ0 : μ ≠ 0) (hbr : ∀ m : ℤ, qBracket (γ * q ^ m) ≠ 0) :
    GenQOscillator.RepTuple (Units.mk0 q hq0) (Module.End ℂ (ℤ → ℂ)) where
  ep := vGammaEPlus q γ μ
  em := vGammaEMinus q γ μ
  k := vGammaK q γ ω
  kp := vGammaKPrime q γ ω
  k_ep := by
    rw [vGammaK_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Units.val_mk0,
      (vGamma_rels hq0 hγ0 hμ0 hbr).1, smul_comm]
  k_em := by
    rw [vGammaK_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Units.val_inv_eq_inv_val,
      Units.val_mk0, (vGamma_rels hq0 hγ0 hμ0 hbr).2.1, smul_comm]
  kp_ep := by
    rw [vGammaKPrime_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Units.val_mk0,
      (vGamma_rels hq0 hγ0 hμ0 hbr).1, smul_comm]
  kp_em := by
    rw [vGammaKPrime_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Units.val_inv_eq_inv_val,
      Units.val_mk0, (vGamma_rels hq0 hγ0 hμ0 hbr).2.1, smul_comm]
  k_kp := by
    rw [vGammaK_def, vGammaKPrime_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_smul, mul_comm ω ω⁻¹]
  ep_em := by
    rw [vGammaK_def, vGammaKPrime_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      smul_smul, mul_assoc, mul_inv_cancel₀ hω0, mul_one, Units.val_inv_eq_inv_val, Units.val_mk0]
    exact (vGamma_rels hq0 hγ0 hμ0 hbr).2.2.1
  em_ep := by
    rw [vGammaK_def, vGammaKPrime_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      smul_smul, mul_assoc, mul_inv_cancel₀ hω0, mul_one, Units.val_mk0]
    exact (vGamma_rels hq0 hγ0 hμ0 hbr).2.2.2

/-- Algebra homomorphism $\pi_{\omega,\mu}^{(\gamma)} : \mathcal{O}_q[\mathcal{K},\mathcal{K}']
\to \mathrm{End}_{\mathbb{C}}(\mathbb{Z} \to \mathbb{C})$ (Section 5.1, eq. `Vrep`). -/
noncomputable def vGammaHom {q γ ω μ : ℂ} (hq0 : q ≠ 0) (hγ0 : γ ≠ 0) (hω0 : ω ≠ 0)
    (hμ0 : μ ≠ 0) (hbr : ∀ m : ℤ, qBracket (γ * q ^ m) ≠ 0) :
    GenQOscillator ℂ (Units.mk0 q hq0) →ₐ[ℂ] Module.End ℂ (ℤ → ℂ) :=
  GenQOscillator.lift (vGammaRepTuple hq0 hγ0 hω0 hμ0 hbr)

/-- Extension of the lattice basis $|m\rangle$ to `ℂˣ → (ℤ → ℂ)` supported on
$\mathbb{S} = \{\gamma q^m : m \in \mathbb{Z}\}$ (eq. 5.3). -/
noncomputable def vGammaLatticeState (q γ : ℂ) (ξ : ℂˣ) : ℤ → ℂ :=
  @dite _ (∃ m : ℤ, γ * q ^ m = (ξ : ℂ)) (Classical.propDecidable _)
    (fun h => vGammaBasisVec h.choose) (fun _ => 0)

theorem vGammaLatticeState_eq_basis {q γ : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hγ0 : γ ≠ 0)
    (m : ℤ) :
    vGammaLatticeState q γ (Units.mk0 (γ * q ^ m) (mul_ne_zero hγ0 (zpow_ne_zero m hq0))) =
      vGammaBasisVec m := by
  classical
  have hex : ∃ k : ℤ, γ * q ^ k = ((Units.mk0 (γ * q ^ m)
      (mul_ne_zero hγ0 (zpow_ne_zero m hq0)) : ℂˣ) : ℂ) := ⟨m, rfl⟩
  rw [vGammaLatticeState]; split_ifs with h
  · have hnorm : ‖q‖ ^ h.choose = ‖q‖ ^ m := by
      rw [← norm_zpow, ← norm_zpow, mul_left_cancel₀ hγ0 h.choose_spec]
    have hpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    have heq : h.choose = m := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd hnorm (ne_of_gt (zpow_lt_zpow_right_of_lt_one₀ hpos hq hlt))
      · exact absurd hnorm (ne_of_lt (zpow_lt_zpow_right_of_lt_one₀ hpos hq hgt))
    rw [heq]
  · exact absurd hex h

/-- Verification that $\pi_{\omega,\mu}^{(\gamma)}$ satisfies `VFormAction` with $A \equiv 1$
on the lattice $\mathbb{S} = \{\gamma q^m : m \in \mathbb{Z}\}$ (Section 5.1, eqs. `Vrep`, 5.3). -/
theorem vGamma_vFormAction {q γ ω μ : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hγ0 : γ ≠ 0)
    (hω0 : ω ≠ 0) (hμ0 : μ ≠ 0) (hbr : ∀ m : ℤ, qBracket (γ * q ^ m) ≠ 0) :
    VFormAction (vGammaRepTuple hq0 hγ0 hω0 hμ0 hbr) (Units.mk0 ω hω0) (Units.mk0 μ hμ0)
      (vGammaLatticeState q γ) (fun _ => 1) := by
  have hshift : ∀ (ξ : ℂˣ), (¬ ∃ m : ℤ, γ * q ^ m = (ξ : ℂ)) →
      (¬ ∃ m : ℤ, γ * q ^ m = (Units.mk0 q hq0 * ξ : ℂˣ)) ∧
      (¬ ∃ m : ℤ, γ * q ^ m = ((Units.mk0 q hq0)⁻¹ * ξ : ℂˣ)) := fun ξ hno =>
    ⟨fun ⟨m, hm⟩ => hno ⟨m - 1, by
      simp only [Units.val_mul, Units.val_mk0] at hm
      rw [zpow_sub_one₀ hq0]; apply mul_left_cancel₀ hq0
      calc q * (γ * (q ^ m * q⁻¹)) = γ * q ^ m * (q * q⁻¹) := by ring
        _ = q * (ξ : ℂ) := by rw [mul_inv_cancel₀ hq0, mul_one, hm]⟩,
    fun ⟨m, hm⟩ => hno ⟨m + 1, by
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0] at hm
      rw [zpow_add_one₀ hq0]; apply mul_left_cancel₀ (inv_ne_zero hq0)
      calc q⁻¹ * (γ * (q ^ m * q)) = γ * q ^ m * (q⁻¹ * q) := by ring
        _ = q⁻¹ * (ξ : ℂ) := by rw [inv_mul_cancel₀ hq0, mul_one, hm]⟩⟩
  have hmk : ∀ m : ℤ, ∀ (ξ : ℂˣ), (ξ : ℂ) = γ * q ^ m →
      vGammaLatticeState q γ ξ = vGammaBasisVec m := fun m ξ hξ => by
    rw [show ξ = Units.mk0 (γ * q ^ m) (mul_ne_zero hγ0 (zpow_ne_zero m hq0)) from Units.ext hξ]
    exact vGammaLatticeState_eq_basis hq hq0 hγ0 m
  have hzero : ∀ (ξ : ℂˣ), (¬ ∃ m : ℤ, γ * q ^ m = (ξ : ℂ)) → vGammaLatticeState q γ ξ = 0 :=
    fun ξ hno => by simp only [vGammaLatticeState, hno, ↓reduceDIte]
  refine ⟨fun ξ _ => ?_, fun ξ _ => ?_, fun ξ _ => ?_, fun ξ _ => ?_⟩ <;> (
    by_cases hex : ∃ m : ℤ, γ * q ^ m = (ξ : ℂ)
    · obtain ⟨m, hm⟩ := hex
      have hp : ((Units.mk0 q hq0 * ξ : ℂˣ) : ℂ) = γ * q ^ (m + 1) := by
        simp [Units.val_mul, ← hm, zpow_add_one₀ hq0]; ring
      have hm1 : (((Units.mk0 q hq0)⁻¹ * ξ : ℂˣ) : ℂ) = γ * q ^ (m - 1) := by
        simp [Units.val_mul, Units.val_inv_eq_inv_val, ← hm, zpow_sub_one₀ hq0]; ring
      rw [hmk m ξ hm.symm, hmk (m + 1) _ hp, hmk (m - 1) _ hm1, ← hm]
      simp [vGammaRepTuple, vGammaK_def, vGammaKPrime_def, vGammaK0_basisVec,
        vGammaEPlus_basisVec, vGammaEMinus_basisVec, smul_smul]
    · obtain ⟨hp, hm1⟩ := hshift ξ hex
      rw [hzero ξ hex, hzero _ hp, hzero _ hm1]; simp)

end Section51

/-! ### Section 5.2: Decomposition $\mathbb{V}_\gamma = \mathbb{F} \oplus \mathbb{F}$ (Prop. 5.1) -/

section Section52

/-- Normalisation scalar $N_\gamma = -2 \mathsf{H}(\gamma; q)$ (Section 5.2, eq. 5.5). -/
noncomputable def normVGamma (qh γ : ℂ) : ℂ := -2 * thetaH (qh ^ 2) γ

theorem normVGamma_def (qh γ : ℂ) : normVGamma qh γ = -2 * thetaH (qh ^ 2) γ := by rfl

/-- Wavefunction factor $\chi_{(\epsilon, a), m}$ (Section 5.2, eq. `F2V`). -/
noncomputable def vGammaChi (qh γ ε : ℂ) (a : ℕ) (m : ℤ) : ℂ :=
  ε ^ ((a : ℤ) + m) * γ ^ m * qh ^ (a ^ 2 : ℕ) * qh ^ (m ^ 2) *
    polyP (qh ^ 2) a (γ * (qh ^ 2) ^ m) / fockSqrtPoch (qh ^ 2) a

theorem vGammaChi_def (qh γ ε : ℂ) (a : ℕ) (m : ℤ) :
    vGammaChi qh γ ε a m =
      ε ^ ((a : ℤ) + m) * γ ^ m * qh ^ (a ^ 2 : ℕ) * qh ^ (m ^ 2) *
        polyP (qh ^ 2) a (γ * (qh ^ 2) ^ m) / fockSqrtPoch (qh ^ 2) a := by rfl

/-- Dual wavefunction factor $\overline{\chi}_{m, (\epsilon, a)}$ (Section 5.2, eq. `F2V`). -/
noncomputable def vGammaChiBar (qh γ ε : ℂ) (m : ℤ) (a : ℕ) : ℂ :=
  (-ε) ^ ((a : ℤ) + m) * γ ^ m * qh ^ (a ^ 2 + 2 * a : ℕ) * qh ^ (m ^ 2) *
    polyP (qh ^ 2) a (γ * (qh ^ 2) ^ m) / fockSqrtPoch (qh ^ 2) a

theorem vGammaChiBar_def (qh γ ε : ℂ) (m : ℤ) (a : ℕ) :
    vGammaChiBar qh γ ε m a =
      (-ε) ^ ((a : ℤ) + m) * γ ^ m * qh ^ (a ^ 2 + 2 * a : ℕ) * qh ^ (m ^ 2) *
        polyP (qh ^ 2) a (γ * (qh ^ 2) ^ m) / fockSqrtPoch (qh ^ 2) a := by rfl

theorem vGammaChiBar_eq_mul_vGammaChi (qh γ ε : ℂ) (m : ℤ) (a : ℕ) :
    vGammaChiBar qh γ ε m a = (-1 : ℂ) ^ ((a : ℤ) + m) * (qh ^ 2) ^ a * vGammaChi qh γ ε a m := by
  rw [vGammaChiBar_def, vGammaChi_def, show (-ε) = (-1 : ℂ) * ε by ring, mul_zpow, pow_add,
    ← pow_mul]; ring

/-- Matrix element $\langle \epsilon, a | \mu, m \rangle$ (Section 5.2, eq. `F2V`). -/
noncomputable def vGammaBra (qh γ ε μ : ℂ) (a : ℕ) (m : ℤ) : ℂ :=
  (normVGamma qh γ)⁻¹ * μ ^ a * vGammaChi qh γ ε a m

theorem vGammaBra_def (qh γ ε μ : ℂ) (a : ℕ) (m : ℤ) :
    vGammaBra qh γ ε μ a m = (normVGamma qh γ)⁻¹ * μ ^ a * vGammaChi qh γ ε a m := by rfl

/-- Dual matrix element $\langle \mu, m | \epsilon, a \rangle$ (Section 5.2, eq. `F2V`). -/
noncomputable def vGammaKet (qh γ ε μ : ℂ) (m : ℤ) (a : ℕ) : ℂ :=
  μ⁻¹ ^ a * vGammaChiBar qh γ ε m a

theorem vGammaKet_def (qh γ ε μ : ℂ) (m : ℤ) (a : ℕ) :
    vGammaKet qh γ ε μ m a = μ⁻¹ ^ a * vGammaChiBar qh γ ε m a := by rfl

/-- The Fock state $|\epsilon, a\rangle = \sum_{m \in \mathbb{Z}} |\mu, m\rangle [\gamma q^m]
\langle \mu, m | \epsilon, a \rangle$ in $\mathbb{Z} \to \mathbb{C}$ (Proposition 5.1). -/
noncomputable def vGammaFockVec (qh γ ε μ : ℂ) (a : ℕ) : ℤ → ℂ :=
  fun m => qBracket (γ * (qh ^ 2) ^ m) * vGammaKet qh γ ε μ m a

theorem vGammaFockVec_def (qh γ ε μ : ℂ) (a : ℕ) :
    vGammaFockVec qh γ ε μ a = fun m => qBracket (γ * (qh ^ 2) ^ m) * vGammaKet qh γ ε μ m a := by
  rfl

@[simp]
theorem vGammaFockVec_apply (qh γ ε μ : ℂ) (a : ℕ) (m : ℤ) :
    vGammaFockVec qh γ ε μ a m = qBracket (γ * (qh ^ 2) ^ m) * vGammaKet qh γ ε μ m a := by rfl

private lemma vGamma_polyP_rels {qh γ : ℂ} (hqh0 : qh ≠ 0) (hγ0 : γ ≠ 0)
    (hbr : ∀ m : ℤ, qBracket (γ * (qh ^ 2) ^ m) ≠ 0) (n : ℕ) (m : ℤ) :
    let q := qh ^ 2
    let ξ := γ * q ^ m
    (polyP q (n + 1) ξ * qBracket ξ =
      q ^ (-(n : ℤ)) * (ξ ^ 2 * polyP q n (γ * q ^ (m + 1)) -
        (ξ⁻¹) ^ 2 * polyP q n (γ * q ^ (m - 1)))) ∧
    ((1 - q ^ (-(2 * ((n + 1 : ℕ) : ℤ)))) * polyP q n ξ * qBracket ξ =
      q ^ (-((n + 1 : ℕ) : ℤ)) * (polyP q (n + 1) (γ * q ^ (m + 1)) -
        polyP q (n + 1) (γ * q ^ (m - 1)))) ∧
    (polyP q n ξ * qBracket ξ =
      q ^ (-(n : ℤ)) * (ξ * polyP q n (γ * q ^ (m + 1)) -
        ξ⁻¹ * polyP q n (γ * q ^ (m - 1)))) := by
  intro q ξ
  have hq0 : q ≠ 0 := pow_ne_zero 2 hqh0
  have hξ0 : ξ ≠ 0 := mul_ne_zero hγ0 (zpow_ne_zero m hq0)
  have hξ1 : ξ ^ 2 ≠ 1 := qBracket_sq_ne_one (hbr m)
  have hup : q * ξ = γ * q ^ (m + 1) := by dsimp [ξ]; rw [zpow_add_one₀ hq0]; ring
  have hdn : ξ / q = γ * q ^ (m - 1) := by dsimp [ξ]; rw [zpow_sub_one₀ hq0, div_eq_mul_inv]; ring
  refine ⟨by have h := (eq_div_iff (hbr m)).mp (polyP_rec_first hq0 hξ0 hξ1 n); rwa [hup, hdn] at h,
    by have h := (eq_div_iff (hbr m)).mp (polyP_rec_backward hq0 hξ0 hξ1 n)
       rw [hup, hdn] at h; simpa only [Nat.cast_add, Nat.cast_one] using h,
    by have h := (eq_div_iff (hbr m)).mp (polyP_diff_hom hq0 hξ0 hξ1 n); rwa [hup, hdn] at h⟩

private lemma neg_eps_ne_zero {ε : ℂ} (hε : ε ^ 2 = 1) : -ε ≠ 0 := fun h => by
  rw [neg_eq_zero.mp h] at hε; norm_num at hε

private lemma neg_eps_inv {ε : ℂ} (hε : ε ^ 2 = 1) : (-ε)⁻¹ = -ε :=
  inv_eq_of_mul_eq_one_right (by rw [← sq, neg_sq, hε])

/-- Proposition 5.1 (eigenvalue equation): $\mathcal{K}_0 |\epsilon, a\rangle =
\epsilon q^{a + 1/2} |\epsilon, a\rangle$ (eq. 5.6). -/
theorem vGammaK0_vGammaFockVec {qh γ ε μ : ℂ} (hqh0 : qh ≠ 0) (hγ0 : γ ≠ 0) (hε : ε ^ 2 = 1)
    (hbr : ∀ m : ℤ, qBracket (γ * (qh ^ 2) ^ m) ≠ 0) (a : ℕ) :
    vGammaK0 (qh ^ 2) γ (vGammaFockVec qh γ ε μ a) =
      (ε * qh * (qh ^ 2) ^ a) • vGammaFockVec qh γ ε μ a := by
  ext m; have hq0 := pow_ne_zero 2 hqh0; have hne := neg_eps_ne_zero hε
  simp only [vGammaK0_apply, vGammaFockVec_apply, Pi.smul_apply, smul_eq_mul,
    mul_div_cancel_left₀ _ (hbr (m - 1)), mul_div_cancel_left₀ _ (hbr (m + 1)),
    vGammaKet_def, vGammaChiBar_def]
  have hhom := (vGamma_polyP_rels hqh0 hγ0 hbr a m).2.2
  have hεm : (-ε) ^ ((a : ℤ) + (m - 1)) = (-ε) ^ ((a : ℤ) + m) * (-ε) := by
    rw [show (a : ℤ) + (m - 1) = ((a : ℤ) + m) - 1 by ring, zpow_sub_one₀ hne, neg_eps_inv hε]
  have hεp : (-ε) ^ ((a : ℤ) + (m + 1)) = (-ε) ^ ((a : ℤ) + m) * (-ε) := by
    rw [show (a : ℤ) + (m + 1) = ((a : ℤ) + m) + 1 by ring, zpow_add_one₀ hne]
  obtain ⟨hqp, hqm⟩ := qh_sq_shift hqh0 m
  rw [hεm, hεp, hqm, hqp, zpow_sub_one₀ hγ0 m, zpow_add_one₀ hγ0 m]
  have hqa : (qh ^ 2) ^ a * (qh ^ 2) ^ (-(a : ℤ)) = 1 := by
    rw [← zpow_natCast (qh ^ 2) a, ← zpow_add₀ hq0, add_neg_cancel, zpow_zero]
  have hdiff : (γ * (qh ^ 2) ^ m)⁻¹ * polyP (qh ^ 2) a (γ * (qh ^ 2) ^ (m - 1)) -
      (γ * (qh ^ 2) ^ m) * polyP (qh ^ 2) a (γ * (qh ^ 2) ^ (m + 1)) =
      -((qh ^ 2) ^ a * (polyP (qh ^ 2) a (γ * (qh ^ 2) ^ m) * qBracket (γ * (qh ^ 2) ^ m))) := by
    rw [hhom, ← mul_assoc, hqa, one_mul]; ring
  have hinv : γ⁻¹ * ((qh ^ 2) ^ m)⁻¹ = (γ * (qh ^ 2) ^ m)⁻¹ :=
    (mul_inv_rev _ _).symm.trans (by ring)
  linear_combination (μ⁻¹ ^ a * ((-ε) ^ ((a : ℤ) + m) * (-ε) * γ ^ m *
    qh ^ (a ^ 2 + 2 * a) * (qh ^ (m ^ 2) * qh) / fockSqrtPoch (qh ^ 2) a)) *
    (polyP (qh ^ 2) a (γ * (qh ^ 2) ^ (m - 1)) * hinv + hdiff)

/-- Proposition 5.1 (raising action): $\mathcal{E}^+ |\epsilon, a\rangle =
\sqrt{1 - q^{2a+2}} |\epsilon, a+1\rangle$ (eq. 5.6). -/
theorem vGammaEPlus_vGammaFockVec {qh γ ε μ : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (hγ0 : γ ≠ 0)
    (hε : ε ^ 2 = 1) (hμ0 : μ ≠ 0) (hbr : ∀ m : ℤ, qBracket (γ * (qh ^ 2) ^ m) ≠ 0) (a : ℕ) :
    vGammaEPlus (qh ^ 2) γ μ (vGammaFockVec qh γ ε μ a) =
      ((1 - (qh ^ 2) ^ (2 * a + 2)) ^ (1 / 2 : ℂ)) • vGammaFockVec qh γ ε μ (a + 1) := by
  ext m; have hq := norm_sq_lt_one hqh; have hq0 := pow_ne_zero 2 hqh0
  have hne := neg_eps_ne_zero hε
  simp only [vGammaEPlus_apply, vGammaFockVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, mul_comm (γ * (qh ^ 2) ^ (m + 1)), mul_assoc,
    mul_div_cancel_left₀ _ (hbr (m + 1)), div_mul_eq_mul_div,
    mul_comm ((γ * (qh ^ 2) ^ (m - 1))⁻¹), mul_assoc, mul_div_cancel_left₀ _ (hbr (m - 1))]
  simp only [vGammaKet_def, vGammaChiBar_def, fockSqrtPoch_succ]
  have hrec := (vGamma_polyP_rels hqh0 hγ0 hbr a m).1
  have hsp := fockSqrtPoch_ne_zero hq a
  have hrt := cpow_half_ne_zero (one_sub_pow_ne_zero hq (by omega : 2 * a + 2 ≠ 0))
  have hεp : (-ε) ^ ((a : ℤ) + (m + 1)) = (-ε) ^ (((a + 1 : ℕ) : ℤ) + m) := by
    congr 1; push_cast; ring
  have hεm : (-ε) ^ ((a : ℤ) + (m - 1)) = (-ε) ^ (((a + 1 : ℕ) : ℤ) + m) := by
    rw [show (a : ℤ) + (m - 1) = (((a + 1 : ℕ) : ℤ) + m) - 2 by push_cast; ring,
      zpow_sub₀ hne, zpow_two, ← sq, neg_sq, hε, div_one]
  obtain ⟨hqp, hqm⟩ := qh_sq_shift hqh0 m
  have hqa : qh ^ ((a + 1) ^ 2 + 2 * (a + 1)) =
      qh ^ (a ^ 2 + 2 * a) * qh * (qh ^ 2) * (qh ^ 2) ^ a := by
    rw [← pow_mul qh 2 a, ← pow_succ qh (a ^ 2 + 2 * a), ← pow_add, ← pow_add]; congr 1; ring
  have hqa_inv : (qh ^ 2) ^ a * (qh ^ 2) ^ (-(a : ℤ)) = 1 := by
    rw [← zpow_natCast (qh ^ 2) a, ← zpow_add₀ hq0, add_neg_cancel, zpow_zero]
  have hstep : (γ * (qh ^ 2) ^ m) ^ 2 * polyP (qh ^ 2) a (γ * (qh ^ 2) ^ (m + 1)) -
      ((γ * (qh ^ 2) ^ m)⁻¹) ^ 2 * polyP (qh ^ 2) a (γ * (qh ^ 2) ^ (m - 1)) =
      (qh ^ 2) ^ a * (polyP (qh ^ 2) (a + 1) (γ * (qh ^ 2) ^ m) * qBracket (γ * (qh ^ 2) ^ m)) := by
    rw [hrec, ← mul_assoc, hqa_inv, one_mul]
  rw [hεp, hεm, hqp, hqm, zpow_add_one₀ hγ0 m, zpow_sub_one₀ hγ0 m, hqa, pow_succ' μ⁻¹ a]
  have h1 : γ * (qh ^ 2) ^ (m + 1) = γ * (qh ^ 2) ^ m * qh ^ 2 := by rw [zpow_add_one₀ hq0]; ring
  have h2 : (γ * (qh ^ 2) ^ (m - 1))⁻¹ = (γ * (qh ^ 2) ^ m)⁻¹ * qh ^ 2 := by
    rw [zpow_sub_one₀ hq0]; field_simp [hq0, hγ0, zpow_ne_zero m hq0]
  have h3 : μ⁻¹ * (μ⁻¹ ^ a * ((-ε) ^ (((a + 1 : ℕ) : ℤ) + m) * (γ ^ m * γ) * qh ^ (a ^ 2 + 2 * a) *
        (qh ^ (m ^ 2) * qh * (qh ^ 2) ^ m) * polyP (qh ^ 2) a (γ * (qh ^ 2) ^ (m + 1)) /
        fockSqrtPoch (qh ^ 2) a) * (γ * (qh ^ 2) ^ (m + 1)) -
      μ⁻¹ ^ a * ((-ε) ^ (((a + 1 : ℕ) : ℤ) + m) * (γ ^ m * γ⁻¹) * qh ^ (a ^ 2 + 2 * a) *
        (qh ^ (m ^ 2) * qh * ((qh ^ 2) ^ m)⁻¹) * polyP (qh ^ 2) a (γ * (qh ^ 2) ^ (m - 1)) /
        fockSqrtPoch (qh ^ 2) a) * (γ * (qh ^ 2) ^ (m - 1))⁻¹) =
      μ⁻¹ * μ⁻¹ ^ a * (-ε) ^ (((a + 1 : ℕ) : ℤ) + m) * γ ^ m * qh ^ (a ^ 2 + 2 * a) *
        qh * qh ^ 2 * qh ^ (m ^ 2) *
        ((γ * (qh ^ 2) ^ m) ^ 2 * polyP (qh ^ 2) a (γ * (qh ^ 2) ^ (m + 1)) -
         ((γ * (qh ^ 2) ^ m)⁻¹) ^ 2 * polyP (qh ^ 2) a (γ * (qh ^ 2) ^ (m - 1))) /
        fockSqrtPoch (qh ^ 2) a := by
    rw [h1, h2]; field_simp [hγ0, zpow_ne_zero m hq0, hsp]
  rw [h3, hstep]; field_simp [hsp, hrt]

/-- Proposition 5.1 (vacuum annihilation): $\mathcal{E}^- |\epsilon, 0\rangle = 0$ (eq. 5.6). -/
theorem vGammaEMinus_vGammaFockVec_zero {qh γ ε μ : ℂ} (hqh0 : qh ≠ 0) (hγ0 : γ ≠ 0)
    (hε : ε ^ 2 = 1) (hbr : ∀ m : ℤ, qBracket (γ * (qh ^ 2) ^ m) ≠ 0) :
    vGammaEMinus (qh ^ 2) γ μ (vGammaFockVec qh γ ε μ 0) = 0 := by
  ext m; have hq0 := pow_ne_zero 2 hqh0; have hne := neg_eps_ne_zero hε
  simp only [vGammaEMinus_apply, vGammaFockVec_apply, Pi.zero_apply]
  rw [div_mul_eq_mul_div, mul_comm (γ * (qh ^ 2) ^ (m - 1)), mul_assoc,
    mul_div_cancel_left₀ _ (hbr (m - 1)), div_mul_eq_mul_div,
    mul_comm ((γ * (qh ^ 2) ^ (m + 1))⁻¹), mul_assoc, mul_div_cancel_left₀ _ (hbr (m + 1))]
  simp only [vGammaKet_def, vGammaChiBar_def, pow_zero, Nat.cast_zero, zero_add,
    Nat.zero_pow (by decide : 0 < 2), mul_zero, add_zero, polyP_zero, fockSqrtPoch_zero,
    div_one, one_mul, mul_one]
  obtain ⟨hqp, hqm⟩ := qh_sq_shift hqh0 m
  rw [zpow_sub_one₀ hne m, neg_eps_inv hε, zpow_add_one₀ hne m, hqm, hqp,
    zpow_sub_one₀ hγ0 m, zpow_add_one₀ hγ0 m, zpow_sub_one₀ hq0 m, zpow_add_one₀ hq0 m]
  field_simp [hq0, hγ0, zpow_ne_zero m hq0]; ring

/-- Proposition 5.1 (lowering action): $\mathcal{E}^- |\epsilon, a+1\rangle =
\sqrt{1 - q^{2a+2}} |\epsilon, a\rangle$ (eq. 5.6). -/
theorem vGammaEMinus_vGammaFockVec_succ {qh γ ε μ : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0)
    (hγ0 : γ ≠ 0) (hε : ε ^ 2 = 1) (hμ0 : μ ≠ 0)
    (hbr : ∀ m : ℤ, qBracket (γ * (qh ^ 2) ^ m) ≠ 0) (a : ℕ) :
    vGammaEMinus (qh ^ 2) γ μ (vGammaFockVec qh γ ε μ (a + 1)) =
      ((1 - (qh ^ 2) ^ (2 * a + 2)) ^ (1 / 2 : ℂ)) • vGammaFockVec qh γ ε μ a := by
  ext m; have hq := norm_sq_lt_one hqh; have hq0 := pow_ne_zero 2 hqh0
  have hne := neg_eps_ne_zero hε
  simp only [vGammaEMinus_apply, vGammaFockVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, mul_comm (γ * (qh ^ 2) ^ (m - 1)), mul_assoc,
    mul_div_cancel_left₀ _ (hbr (m - 1)), div_mul_eq_mul_div,
    mul_comm ((γ * (qh ^ 2) ^ (m + 1))⁻¹), mul_assoc, mul_div_cancel_left₀ _ (hbr (m + 1))]
  simp only [vGammaKet_def, vGammaChiBar_def, fockSqrtPoch_succ]
  have hrec := (vGamma_polyP_rels hqh0 hγ0 hbr a m).2.1
  have hsp := fockSqrtPoch_ne_zero hq a
  have hrt := cpow_half_ne_zero (one_sub_pow_ne_zero hq (by omega : 2 * a + 2 ≠ 0))
  have hεm : (-ε) ^ (((a + 1 : ℕ) : ℤ) + (m - 1)) = (-ε) ^ ((a : ℤ) + m) := by
    congr 1; push_cast; ring
  have hεp : (-ε) ^ (((a + 1 : ℕ) : ℤ) + (m + 1)) = (-ε) ^ ((a : ℤ) + m) := by
    rw [show ((a + 1 : ℕ) : ℤ) + (m + 1) = ((a : ℤ) + m) + 2 by push_cast; ring,
      zpow_add₀ hne, zpow_two, ← sq, neg_sq, hε, mul_one]
  obtain ⟨hqp, hqm⟩ := qh_sq_shift hqh0 m
  have hqa : qh ^ ((a + 1) ^ 2 + 2 * (a + 1)) * qh * (qh ^ 2) ^ (a + 1) =
      qh ^ (a ^ 2 + 2 * a) * qh ^ 2 * (qh ^ 2) ^ (2 * a + 2) := by
    rw [← pow_mul qh 2 (a + 1), ← pow_mul qh 2 (2 * a + 2), ← pow_succ, ← pow_add, ← pow_add,
      ← pow_add]; congr 1; ring
  have hneg_pow : (qh ^ 2) ^ (2 * a + 2) * (1 - (qh ^ 2) ^ (-(2 * ((a + 1 : ℕ) : ℤ)))) =
      -(1 - (qh ^ 2) ^ (2 * a + 2)) := by
    rw [mul_sub, mul_one, ← zpow_natCast (qh ^ 2), ← zpow_add₀ hq0,
      show ((2 * a + 2 : ℕ) : ℤ) + -(2 * ((a + 1 : ℕ) : ℤ)) = 0 by push_cast; ring, zpow_zero]
    ring
  have hqa_inv : (qh ^ 2) ^ (a + 1) * (qh ^ 2) ^ (-((a + 1 : ℕ) : ℤ)) = 1 := by
    rw [← zpow_natCast (qh ^ 2) (a + 1), ← zpow_add₀ hq0, add_neg_cancel, zpow_zero]
  have hstep : polyP (qh ^ 2) (a + 1) (γ * (qh ^ 2) ^ (m - 1)) -
      polyP (qh ^ 2) (a + 1) (γ * (qh ^ 2) ^ (m + 1)) =
      -((qh ^ 2) ^ (a + 1) * ((1 - (qh ^ 2) ^ (-(2 * ((a + 1 : ℕ) : ℤ)))) *
        polyP (qh ^ 2) a (γ * (qh ^ 2) ^ m) * qBracket (γ * (qh ^ 2) ^ m))) := by
    rw [hrec, ← mul_assoc, hqa_inv, one_mul]; ring
  rw [hεm, hεp, hqm, hqp, zpow_sub_one₀ hγ0 m, zpow_add_one₀ hγ0 m, pow_succ' μ⁻¹ a]
  have hsh1 : γ * (qh ^ 2) ^ (m - 1) = γ * (qh ^ 2) ^ m * (qh ^ 2)⁻¹ := by
    rw [zpow_sub_one₀ hq0]; ring
  have hsh2 : γ * (qh ^ 2) ^ (m + 1) = γ * (qh ^ 2) ^ m * qh ^ 2 := by
    rw [zpow_add_one₀ hq0]; ring
  have h1 : γ * (qh ^ 2) ^ (m - 1) * polyP (qh ^ 2) (a + 1) (γ * (qh ^ 2) ^ (m - 1)) *
        ((qh ^ 2) ^ m)⁻¹ * γ⁻¹ -
      (γ * (qh ^ 2) ^ (m + 1))⁻¹ * polyP (qh ^ 2) (a + 1) (γ * (qh ^ 2) ^ (m + 1)) *
        (qh ^ 2) ^ m * γ =
      (qh ^ 2)⁻¹ * (polyP (qh ^ 2) (a + 1) (γ * (qh ^ 2) ^ (m - 1)) -
        polyP (qh ^ 2) (a + 1) (γ * (qh ^ 2) ^ (m + 1))) := by
    rw [hsh1, hsh2]; field_simp [hq0, hγ0, zpow_ne_zero m hq0]
  have h2 : qh ^ ((a + 1) ^ 2 + 2 * (a + 1)) * qh * (qh ^ 2)⁻¹ * (qh ^ 2) ^ (a + 1) *
      (1 - (qh ^ 2) ^ (-(2 * ((a + 1 : ℕ) : ℤ)))) =
      -(qh ^ (a ^ 2 + 2 * a) * (1 - (qh ^ 2) ^ (2 * a + 2))) := by
    calc _ = (qh ^ 2)⁻¹ * (qh ^ ((a + 1) ^ 2 + 2 * (a + 1)) * qh * (qh ^ 2) ^ (a + 1)) *
          (1 - (qh ^ 2) ^ (-(2 * ((a + 1 : ℕ) : ℤ)))) := by ring
      _ = qh ^ (a ^ 2 + 2 * a) * ((qh ^ 2) ^ (2 * a + 2) *
            (1 - (qh ^ 2) ^ (-(2 * ((a + 1 : ℕ) : ℤ))))) := by rw [hqa]; field_simp [hq0]
      _ = _ := by rw [hneg_pow]; ring
  have hLHS : μ * (μ⁻¹ * μ⁻¹ ^ a * ((-ε) ^ ((a : ℤ) + m) * (γ ^ m * γ⁻¹) *
        qh ^ ((a + 1) ^ 2 + 2 * (a + 1)) * (qh ^ (m ^ 2) * qh * ((qh ^ 2) ^ m)⁻¹) *
        polyP (qh ^ 2) (a + 1) (γ * (qh ^ 2) ^ (m - 1)) /
        (fockSqrtPoch (qh ^ 2) a * (1 - (qh ^ 2) ^ (2 * a + 2)) ^ (1 / 2 : ℂ))) *
        (γ * (qh ^ 2) ^ (m - 1)) -
      μ⁻¹ * μ⁻¹ ^ a * ((-ε) ^ ((a : ℤ) + m) * (γ ^ m * γ) * qh ^ ((a + 1) ^ 2 + 2 * (a + 1)) *
        (qh ^ (m ^ 2) * qh * (qh ^ 2) ^ m) * polyP (qh ^ 2) (a + 1) (γ * (qh ^ 2) ^ (m + 1)) /
        (fockSqrtPoch (qh ^ 2) a * (1 - (qh ^ 2) ^ (2 * a + 2)) ^ (1 / 2 : ℂ))) *
        (γ * (qh ^ 2) ^ (m + 1))⁻¹) =
      μ⁻¹ ^ a * (-ε) ^ ((a : ℤ) + m) * γ ^ m * qh ^ ((a + 1) ^ 2 + 2 * (a + 1)) * qh ^ (m ^ 2) *
        qh * (γ * (qh ^ 2) ^ (m - 1) * polyP (qh ^ 2) (a + 1) (γ * (qh ^ 2) ^ (m - 1)) *
          ((qh ^ 2) ^ m)⁻¹ * γ⁻¹ -
        (γ * (qh ^ 2) ^ (m + 1))⁻¹ * polyP (qh ^ 2) (a + 1) (γ * (qh ^ 2) ^ (m + 1)) *
          (qh ^ 2) ^ m * γ) /
        (fockSqrtPoch (qh ^ 2) a * (1 - (qh ^ 2) ^ (2 * a + 2)) ^ (1 / 2 : ℂ)) := by
    field_simp [hμ0, hsp, hrt]
  rw [hLHS, h1, hstep]
  have hnum : μ⁻¹ ^ a * (-ε) ^ ((a : ℤ) + m) * γ ^ m * qh ^ ((a + 1) ^ 2 + 2 * (a + 1)) *
      qh ^ (m ^ 2) * qh * ((qh ^ 2)⁻¹ * -((qh ^ 2) ^ (a + 1) *
        ((1 - (qh ^ 2) ^ (-(2 * ((a + 1 : ℕ) : ℤ)))) * polyP (qh ^ 2) a (γ * (qh ^ 2) ^ m) *
          qBracket (γ * (qh ^ 2) ^ m)))) =
      μ⁻¹ ^ a * (-ε) ^ ((a : ℤ) + m) * γ ^ m * qh ^ (a ^ 2 + 2 * a) * qh ^ (m ^ 2) *
        (1 - (qh ^ 2) ^ (2 * a + 2)) * polyP (qh ^ 2) a (γ * (qh ^ 2) ^ m) *
        qBracket (γ * (qh ^ 2) ^ m) := by
    linear_combination -μ⁻¹ ^ a * (-ε) ^ ((a : ℤ) + m) * γ ^ m * qh ^ (m ^ 2) *
      polyP (qh ^ 2) a (γ * (qh ^ 2) ^ m) * qBracket (γ * (qh ^ 2) ^ m) * h2
  rw [hnum]
  set r : ℂ := (1 - (qh ^ 2) ^ (2 * a + 2)) ^ (1 / 2 : ℂ)
  have hr2 : 1 - (qh ^ 2) ^ (2 * a + 2) = r ^ 2 := (cpow_half_sq _).symm
  rw [hr2]; field_simp [hsp, hrt]

/-- Proposition 5.1 (creation formula): $|\epsilon, a\rangle =
((\mathcal{E}^+)^a / \sqrt{(q^2; q^2)_a}) |\epsilon, 0\rangle$ (eq. 5.6). -/
theorem vGammaFockVec_eq_ePlus_pow {qh γ ε μ : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (hγ0 : γ ≠ 0)
    (hε : ε ^ 2 = 1) (hμ0 : μ ≠ 0) (hbr : ∀ m : ℤ, qBracket (γ * (qh ^ 2) ^ m) ≠ 0) (a : ℕ) :
    vGammaFockVec qh γ ε μ a =
      (fockSqrtPoch (qh ^ 2) a)⁻¹ • ((vGammaEPlus (qh ^ 2) γ μ ^ a) (vGammaFockVec qh γ ε μ 0))
        := by
  induction a with
  | zero => simp [fockSqrtPoch_zero]
  | succ a ih =>
    have hq := norm_sq_lt_one hqh
    have hrt := cpow_half_ne_zero (one_sub_pow_ne_zero hq (by omega : 2 * a + 2 ≠ 0))
    have hstep := vGammaEPlus_vGammaFockVec hqh hqh0 hγ0 hε hμ0 hbr a
    rw [ih, map_smul] at hstep
    rw [pow_succ' (vGammaEPlus (qh ^ 2) γ μ) a, mul_apply_eq_comp, fockSqrtPoch_succ, mul_inv]
    apply smul_right_injective (ℤ → ℂ) hrt; dsimp only
    rw [← hstep, smul_smul, mul_comm (fockSqrtPoch (qh ^ 2) a)⁻¹, ← mul_assoc,
      mul_inv_cancel₀ hrt, one_mul]

/-- Reduction of $N_\gamma$ at $\gamma = q^{1/2}$: $N_{q^{1/2}} = 2 N_F$ (eq. 5.5). -/
theorem normVGamma_qh {qh : ℂ} (hqh0 : qh ≠ 0) : normVGamma qh qh = 2 * normFock qh := by
  rw [normVGamma_def, normFock_def, thetaH_def, bigTheta4Const_def, bigTheta4_def, mul_one,
    inv_one, mul_one, show (qh ^ 2) ^ 2 * qh⁻¹ ^ 2 = qh ^ 2 by field_simp [hqh0]]; ring

/-- Reduction of $\chi_{(\epsilon, a), m}$ at $\gamma = q^{1/2}$: symmetric combination recovers
$\chi_{a, m}$ for $\epsilon = +1$ (Section 5.2, eq. 5.8). -/
theorem vGammaChi_qh_symm_pos {qh : ℂ} (hqh0 : qh ≠ 0) (a : ℕ) (m : ℤ) :
    (1 / 2 : ℂ) * (vGammaChi qh qh 1 a m + vGammaChi qh qh 1 a (-1 - m)) = fockChi qh a m := by
  have h1 : ∀ k : ℤ, vGammaChi qh qh 1 a k = fockChi qh a k := fun k => by
    rw [vGammaChi_def, fockChi_def, one_zpow, one_mul,
      show qh * (qh ^ 2) ^ k = qh ^ (2 * k + 1) by
        rw [← zpow_natCast qh 2, ← zpow_mul, ← zpow_one_add₀ hqh0]; congr 1; ring]
    have hkp : qh ^ k * qh ^ (k ^ 2) = qh ^ (k * (k + 1)) := by
      rw [← zpow_add₀ hqh0]; congr 1; ring
    linear_combination (qh ^ (a ^ 2) * polyP (qh ^ 2) a (qh ^ (2 * k + 1)) /
      fockSqrtPoch (qh ^ 2) a) * hkp
  rw [h1 m, h1 (-1 - m), fockChi_reflect]; ring

/-- At $\gamma = q^{1/2}$, the antisymmetric $\epsilon = -1$ component vanishes on symmetric
combinations $\frac{1}{2}(|\mu, m\rangle + |\mu, -1-m\rangle)$ (Section 5.2, eq. 5.8). -/
theorem vGammaChi_qh_symm_neg {qh : ℂ} (hqh0 : qh ≠ 0) (a : ℕ) (m : ℤ) :
    (1 / 2 : ℂ) * (vGammaChi qh qh (-1) a m + vGammaChi qh qh (-1) a (-1 - m)) = 0 := by
  have h1 : ∀ k : ℤ, vGammaChi qh qh (-1) a k = (-1 : ℂ) ^ ((a : ℤ) + k) * fockChi qh a k :=
    fun k => by
      rw [vGammaChi_def, fockChi_def,
        show qh * (qh ^ 2) ^ k = qh ^ (2 * k + 1) by
          rw [← zpow_natCast qh 2, ← zpow_mul, ← zpow_one_add₀ hqh0]; congr 1; ring]
      have hkp : qh ^ k * qh ^ (k ^ 2) = qh ^ (k * (k + 1)) := by
        rw [← zpow_add₀ hqh0]; congr 1; ring
      linear_combination ((-1 : ℂ) ^ ((a : ℤ) + k) * qh ^ (a ^ 2) *
        polyP (qh ^ 2) a (qh ^ (2 * k + 1)) / fockSqrtPoch (qh ^ 2) a) * hkp
  rw [h1 m, h1 (-1 - m), fockChi_reflect,
    show (-1 : ℂ) ^ ((a : ℤ) + (-1 - m)) = -((-1 : ℂ) ^ ((a : ℤ) + m)) by
      have hne : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      rw [show (a : ℤ) + (-1 - m) = ((a : ℤ) + m) - (2 * m + 1) by ring, zpow_sub₀ hne,
        zpow_add_one₀ hne, zpow_mul, zpow_two, ← sq, neg_one_sq, one_zpow, one_mul, div_neg,
        div_one]]; ring

theorem vGammaBra_qh_symm_pos {qh : ℂ} (hqh0 : qh ≠ 0) (μ : ℂ) (a : ℕ) (m : ℤ) :
    vGammaBra qh qh 1 μ a m + vGammaBra qh qh 1 μ a (-1 - m) = fockKet qh 1 μ a m := by
  rw [vGammaBra_def, vGammaBra_def, normVGamma_qh hqh0, fockKet_def, div_one, ← mul_add,
    show vGammaChi qh qh 1 a m + vGammaChi qh qh 1 a (-1 - m) = 2 * fockChi qh a m by
      linear_combination congr_arg (2 * ·) (vGammaChi_qh_symm_pos hqh0 a m), mul_inv]; ring

theorem vGammaBra_qh_symm_neg {qh : ℂ} (hqh0 : qh ≠ 0) (μ : ℂ) (a : ℕ) (m : ℤ) :
    vGammaBra qh qh (-1) μ a m + vGammaBra qh qh (-1) μ a (-1 - m) = 0 := by
  rw [vGammaBra_def, vGammaBra_def, ← mul_add,
    show vGammaChi qh qh (-1) a m + vGammaChi qh qh (-1) a (-1 - m) = 0 by
      linear_combination congr_arg (2 * ·) (vGammaChi_qh_symm_neg hqh0 a m), mul_zero]

private lemma summable_vGamma_polyP {qh γ : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (hγ0 : γ ≠ 0)
    (c : ℤ) (hc : 1 ≤ c) (a b d : ℕ) (s sa sb sd : ℤ) (σ : ℂ) (hσ : ‖σ‖ = 1) :
    Summable (fun m : ℤ => σ ^ m * qh ^ (c * m ^ 2 + s * m) * γ ^ (c * m) *
      polyP (qh ^ 2) a (γ * (qh ^ 2) ^ (m + sa)) * polyP (qh ^ 2) b (γ * (qh ^ 2) ^ (m + sb)) *
      polyP (qh ^ 2) d (γ * (qh ^ 2) ^ (m + sd))) := by
  have hpos := norm_pos_iff.mpr hqh0; have hgpos := norm_pos_iff.mpr hγ0
  simp only [polyP_def, Finset.mul_sum, Finset.sum_mul]
  refine summable_sum fun kd _ => summable_sum fun kb _ => summable_sum fun ka _ => ?_
  set ea : ℤ := (2 * ka : ℤ) - (a : ℤ)
  set eb : ℤ := (2 * kb : ℤ) - (b : ℤ)
  set ed : ℤ := (2 * kd : ℤ) - (d : ℤ)
  set s' : ℤ := s + 2 * (ea + eb + ed)
  set C : ℂ := γ ^ (ea + eb + ed) * qh ^ (2 * (sa * ea + sb * eb + sd * ed)) *
    ((qh ^ 2) ^ (-(2 * (ka * (a - ka)) : ℤ)) * QAnalogue.qBinom ((qh ^ 2) ^ 2) a ka) *
    ((qh ^ 2) ^ (-(2 * (kb * (b - kb)) : ℤ)) * QAnalogue.qBinom ((qh ^ 2) ^ 2) b kb) *
    ((qh ^ 2) ^ (-(2 * (kd * (d - kd)) : ℤ)) * QAnalogue.qBinom ((qh ^ 2) ^ 2) d kd)
  have hbase : Summable (fun m : ℤ => σ ^ m * qh ^ (c * m ^ 2 + s' * m) * γ ^ (c * m)) := by
    refine ((summable_int_q_quad_gamma (norm_nonneg qh) hqh
      (mul_pos (zpow_pos hpos s') (zpow_pos hgpos c)) c hc 1).congr fun m => ?_).of_norm
    simp only [norm_mul, norm_zpow, hσ, one_zpow, one_mul, mul_zpow, ← zpow_mul, ← mul_assoc,
      ← zpow_add₀ hpos.ne', show c * m ^ 2 + s' * m = c * m * m + s' * m by ring]
  refine (hbase.mul_left C).congr fun m => ?_
  have hq1 : qh ^ (c * m ^ 2 + s * m) * ((qh ^ 2) ^ (m + sa)) ^ ea *
      ((qh ^ 2) ^ (m + sb)) ^ eb * ((qh ^ 2) ^ (m + sd)) ^ ed =
      qh ^ (2 * (sa * ea + sb * eb + sd * ed)) * qh ^ (c * m ^ 2 + s' * m) := by
    simp only [← zpow_natCast qh 2, ← zpow_mul, ← zpow_add₀ hqh0, s']; congr 1; push_cast; ring
  have hg1 : γ ^ ea * γ ^ eb * γ ^ ed = γ ^ (ea + eb + ed) := by simp only [← zpow_add₀ hγ0]
  simp only [C, mul_zpow]
  calc _ = (qh ^ (2 * (sa * ea + sb * eb + sd * ed)) * qh ^ (c * m ^ 2 + s' * m)) *
        (γ ^ (ea + eb + ed)) * (σ ^ m * γ ^ (c * m)) *
        ((qh ^ 2) ^ (-(2 * (ka * (a - ka)) : ℤ)) * QAnalogue.qBinom ((qh ^ 2) ^ 2) a ka) *
        ((qh ^ 2) ^ (-(2 * (kb * (b - kb)) : ℤ)) * QAnalogue.qBinom ((qh ^ 2) ^ 2) b kb) *
        ((qh ^ 2) ^ (-(2 * (kd * (d - kd)) : ℤ)) * QAnalogue.qBinom ((qh ^ 2) ^ 2) d kd) := by
          ring
    _ = _ := by rw [← hq1, ← hg1]; ring

private lemma vGamma_orth_int {qh γ σ : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (hγ0 : γ ≠ 0)
    (hσ : σ ^ 2 = 1) (hbr : ∀ m : ℤ, qBracket (γ * (qh ^ 2) ^ m) ≠ 0) (a b : ℕ) :
    (∑' m : ℤ, σ ^ m * (qh ^ 2) ^ (m ^ 2) * γ ^ (2 * m) * qBracket (γ * (qh ^ 2) ^ m) *
      polyP (qh ^ 2) a (γ * (qh ^ 2) ^ m) * polyP (qh ^ 2) b (γ * (qh ^ 2) ^ m)) =
      if a = b ∧ σ = -1 then
        normVGamma qh γ * (qh ^ 2) ^ (-((a * (a + 1) : ℕ) : ℤ)) *
          (-1 : ℂ) ^ a * qPochhammer ((qh ^ 2) ^ 2) ((qh ^ 2) ^ 2) a
      else 0 := by
  have hq := norm_sq_lt_one hqh; have hq0 := pow_ne_zero 2 hqh0
  have hσ0 : σ ≠ 0 := fun h => by rw [h] at hσ; norm_num at hσ
  have hσn : ‖σ‖ = 1 := by
    have h1 : ‖σ‖ ^ 2 = 1 := by rw [← norm_pow, hσ, norm_one]
    nlinarith [norm_nonneg σ]
  have hσ_inv : σ⁻¹ = σ := inv_eq_of_mul_eq_one_right (by simpa [sq] using hσ)
  set I : ℕ → ℕ → ℂ := fun x y => ∑' m : ℤ, σ ^ m * (qh ^ 2) ^ (m ^ 2) * γ ^ (2 * m) *
    qBracket (γ * (qh ^ 2) ^ m) * polyP (qh ^ 2) x (γ * (qh ^ 2) ^ m) *
    polyP (qh ^ 2) y (γ * (qh ^ 2) ^ m)
  have hsum : ∀ (x y : ℕ) (s sx sy : ℤ),
      Summable fun m : ℤ => σ ^ m * qh ^ (2 * m ^ 2 + s * m) * γ ^ (2 * m) *
        polyP (qh ^ 2) x (γ * (qh ^ 2) ^ (m + sx)) *
        polyP (qh ^ 2) y (γ * (qh ^ 2) ^ (m + sy)) := fun x y s sx sy => by
    simpa only [polyP_zero, mul_one] using
      summable_vGamma_polyP hqh hqh0 hγ0 2 (by norm_num) x y 0 s sx sy 0 σ hσn
  have hI00 : I 0 0 = if σ = -1 then normVGamma qh γ else 0 := by
    have hrew : ∀ m : ℤ, σ ^ m * (qh ^ 2) ^ (m ^ 2) * γ ^ (2 * m) * qBracket (γ * (qh ^ 2) ^ m) *
        polyP (qh ^ 2) 0 (γ * (qh ^ 2) ^ m) * polyP (qh ^ 2) 0 (γ * (qh ^ 2) ^ m) =
        γ * (σ ^ m * qh ^ (2 * m ^ 2 + 2 * m) * γ ^ (2 * m)) -
        γ⁻¹ * (σ ^ m * qh ^ (2 * m ^ 2 + (-2) * m) * γ ^ (2 * m)) := fun m => by
      rw [polyP_zero, qBracket_def, ← zpow_natCast qh 2, ← zpow_mul, ← zpow_mul, Nat.cast_ofNat,
        zpow_add₀ hqh0 (2 * m ^ 2) (2 * m), zpow_add₀ hqh0 (2 * m ^ 2) (-2 * m),
        show qh ^ (-2 * m) = (qh ^ (2 * m))⁻¹ by rw [← zpow_neg]; congr 1; ring, mul_inv]; ring
    have hs1 : Summable fun m : ℤ => σ ^ m * qh ^ (2 * m ^ 2 + 2 * m) * γ ^ (2 * m) := by
      simpa only [polyP_zero, mul_one] using hsum 0 0 2 0 0
    have hs2 : Summable fun m : ℤ => σ ^ m * qh ^ (2 * m ^ 2 + (-2) * m) * γ ^ (2 * m) := by
      simpa only [polyP_zero, mul_one] using hsum 0 0 (-2) 0 0
    change ∑' m, _ = _; simp_rw [hrew]
    rw [(hs1.mul_left γ).tsum_sub (hs2.mul_left γ⁻¹)]
    rw [← tsum_int_shift (fun m : ℤ => γ * (σ ^ m * qh ^ (2 * m ^ 2 + 2 * m) * γ ^ (2 * m))) (-1)]
    have hsh : ∀ m : ℤ, γ * (σ ^ (m + -1) * qh ^ (2 * (m + -1) ^ 2 + 2 * (m + -1)) *
        γ ^ (2 * (m + -1))) =
        σ * (γ⁻¹ * (σ ^ m * qh ^ (2 * m ^ 2 + (-2) * m) * γ ^ (2 * m))) := fun m => by
      rw [zpow_add₀ hσ0, zpow_neg_one, hσ_inv, show 2 * (m + -1) ^ 2 + 2 * (m + -1) =
        2 * m ^ 2 + (-2) * m by ring, show 2 * (m + -1) = 2 * m - 2 by ring, zpow_sub₀ hγ0,
        zpow_two]; field_simp [hγ0]
    simp_rw [hsh, tsum_mul_left]
    rw [show ∀ S : ℂ, σ * S - S = (σ - 1) * S from fun _ => by ring]
    rcases sq_eq_one_iff.mp hσ with rfl | rfl
    · rw [sub_self, zero_mul, (ite_eq_right_iff (p := (1 : ℂ) = -1)).mpr (by norm_num)]
    · simp only [↓reduceIte, normVGamma_def, thetaH_eq_tsum hq hγ0,
        show (-1 - 1 : ℂ) = -2 by ring]; congr 1
      rw [← tsum_mul_left]; refine tsum_congr fun m => ?_
      rw [← zpow_natCast qh 2, ← zpow_mul,
        show ((2 : ℕ) : ℤ) * (m * (m - 1)) = 2 * m ^ 2 + (-2) * m by push_cast; ring,
        zpow_sub_one₀ hγ0]; ring
  have hshift_step : ∀ (x y : ℕ), I (x + 1) y =
      (qh ^ 2) ^ (-(x : ℤ)) * (σ * (qh ^ 2)⁻¹) * ∑' m : ℤ,
        σ ^ m * (qh ^ 2) ^ (m ^ 2) * γ ^ (2 * m) *
        polyP (qh ^ 2) x (γ * (qh ^ 2) ^ m) *
        (polyP (qh ^ 2) y (γ * (qh ^ 2) ^ (m - 1)) - polyP (qh ^ 2) y (γ * (qh ^ 2) ^ (m + 1))) :=
    fun x y => by
      have hrew : ∀ m : ℤ, σ ^ m * (qh ^ 2) ^ (m ^ 2) * γ ^ (2 * m) * qBracket (γ * (qh ^ 2) ^ m) *
          polyP (qh ^ 2) (x + 1) (γ * (qh ^ 2) ^ m) * polyP (qh ^ 2) y (γ * (qh ^ 2) ^ m) =
          (qh ^ 2) ^ (-(x : ℤ)) *
            (γ ^ 2 * (σ ^ m * qh ^ (2 * m ^ 2 + 4 * m) * γ ^ (2 * m) *
              polyP (qh ^ 2) x (γ * (qh ^ 2) ^ (m + 1)) * polyP (qh ^ 2) y (γ * (qh ^ 2) ^ (m +
                0))) -
            γ⁻¹ ^ 2 * (σ ^ m * qh ^ (2 * m ^ 2 + (-4) * m) * γ ^ (2 * m) *
              polyP (qh ^ 2) x (γ * (qh ^ 2) ^ (m + (-1))) *
              polyP (qh ^ 2) y (γ * (qh ^ 2) ^ (m + 0)))) := fun m => by
        have hrec := (vGamma_polyP_rels hqh0 hγ0 hbr x m).1
        have h1 : (γ * (qh ^ 2) ^ m) ^ 2 * qh ^ (2 * m ^ 2) = γ ^ 2 * qh ^ (2 * m ^ 2 + 4 * m) := by
          rw [mul_pow, ← zpow_natCast qh 2, ← zpow_mul, ← zpow_natCast (qh ^ _) 2, ← zpow_mul,
            mul_assoc, ← zpow_add₀ hqh0]; congr 2; push_cast; ring
        have h2 : ((γ * (qh ^ 2) ^ m)⁻¹) ^ 2 * qh ^ (2 * m ^ 2) =
            γ⁻¹ ^ 2 * qh ^ (2 * m ^ 2 + (-4) * m) := by
          rw [mul_inv, mul_pow, ← zpow_natCast qh 2, ← zpow_mul, ← zpow_neg,
            ← zpow_natCast (qh ^ _) 2, ← zpow_mul, mul_assoc, ← zpow_add₀ hqh0]
          congr 2; push_cast; ring
        simp only [add_zero, show m + -1 = m - 1 by ring]
        rw [show σ ^ m * (qh ^ 2) ^ (m ^ 2) * γ ^ (2 * m) * qBracket (γ * (qh ^ 2) ^ m) *
              polyP (qh ^ 2) (x + 1) (γ * (qh ^ 2) ^ m) * polyP (qh ^ 2) y (γ * (qh ^ 2) ^ m) =
            σ ^ m * qh ^ (2 * m ^ 2) * γ ^ (2 * m) *
              (polyP (qh ^ 2) (x + 1) (γ * (qh ^ 2) ^ m) * qBracket (γ * (qh ^ 2) ^ m)) *
              polyP (qh ^ 2) y (γ * (qh ^ 2) ^ m) by
          rw [← zpow_natCast qh 2, ← zpow_mul, Nat.cast_ofNat]; ring, hrec]
        linear_combination (qh ^ 2) ^ (-(x : ℤ)) * σ ^ m * γ ^ (2 * m) *
          polyP (qh ^ 2) y (γ * (qh ^ 2) ^ m) *
          (polyP (qh ^ 2) x (γ * (qh ^ 2) ^ (m + 1)) * h1 -
           polyP (qh ^ 2) x (γ * (qh ^ 2) ^ (m - 1)) * h2)
      change ∑' m, _ = _; simp_rw [hrew, tsum_mul_left]
      rw [((hsum x y 4 1 0).mul_left (γ ^ 2)).tsum_sub ((hsum x y (-4) (-1) 0).mul_left (γ⁻¹ ^ 2)),
        ← tsum_int_shift (fun m : ℤ => γ ^ 2 * (σ ^ m * qh ^ (2 * m ^ 2 + 4 * m) * γ ^ (2 * m) *
          polyP (qh ^ 2) x (γ * (qh ^ 2) ^ (m + 1)) * polyP (qh ^ 2) y (γ * (qh ^ 2) ^ (m +
            0)))) (-1),
        ← tsum_int_shift (fun m : ℤ => γ⁻¹ ^ 2 * (σ ^ m * qh ^ (2 * m ^ 2 +
          (-4) * m) * γ ^ (2 * m) *
          polyP (qh ^ 2) x (γ * (qh ^ 2) ^ (m + -1)) * polyP (qh ^ 2) y (γ * (qh ^ 2) ^ (m +
            0)))) 1]
      have hsh1 : ∀ m : ℤ, γ ^ 2 * (σ ^ (m + -1) * qh ^ (2 * (m + -1) ^ 2 + 4 * (m + -1)) *
          γ ^ (2 * (m + -1)) * polyP (qh ^ 2) x (γ * (qh ^ 2) ^ (m + -1 + 1)) *
          polyP (qh ^ 2) y (γ * (qh ^ 2) ^ (m + -1 + 0))) =
          σ * (qh ^ 2)⁻¹ * (σ ^ m * qh ^ (2 * m ^ 2 + 0 * m) * γ ^ (2 * m) *
            polyP (qh ^ 2) x (γ * (qh ^ 2) ^ (m + 0)) *
            polyP (qh ^ 2) y (γ * (qh ^ 2) ^ (m + -1))) := fun m => by
        rw [zpow_add₀ hσ0, zpow_neg_one, hσ_inv,
          show qh ^ (2 * (m + -1) ^ 2 + 4 * (m + -1)) = (qh ^ 2)⁻¹ * qh ^ (2 * m ^ 2 + 0 * m) by
            rw [← zpow_natCast qh 2, ← zpow_neg, ← zpow_add₀ hqh0]; congr 1; ring,
          show m + -1 + 1 = m + 0 by ring, show m + -1 + 0 = m + -1 by ring]
        have hg : γ ^ 2 * γ ^ (2 * (m + -1)) = γ ^ (2 * m) := by
          rw [← zpow_natCast γ 2, ← zpow_add₀ hγ0]; congr 1; ring
        linear_combination σ ^ m * σ * (qh ^ 2)⁻¹ * qh ^ (2 * m ^ 2 + 0 * m) *
          polyP (qh ^ 2) x (γ * (qh ^ 2) ^ (m + 0)) * polyP (qh ^ 2) y (γ * (qh ^ 2) ^ (m + -1)) *
          hg
      have hsh2 : ∀ m : ℤ, γ⁻¹ ^ 2 * (σ ^ (m + 1) * qh ^ (2 * (m + 1) ^ 2 + (-4) * (m + 1)) *
          γ ^ (2 * (m + 1)) * polyP (qh ^ 2) x (γ * (qh ^ 2) ^ (m + 1 + -1)) *
          polyP (qh ^ 2) y (γ * (qh ^ 2) ^ (m + 1 + 0))) =
          σ * (qh ^ 2)⁻¹ * (σ ^ m * qh ^ (2 * m ^ 2 + 0 * m) * γ ^ (2 * m) *
            polyP (qh ^ 2) x (γ * (qh ^ 2) ^ (m + 0)) *
            polyP (qh ^ 2) y (γ * (qh ^ 2) ^ (m + 1))) := fun m => by
        rw [zpow_add_one₀ hσ0 m,
          show qh ^ (2 * (m + 1) ^ 2 + (-4) * (m + 1)) = (qh ^ 2)⁻¹ * qh ^ (2 * m ^ 2 + 0 * m) by
            rw [← zpow_natCast qh 2, ← zpow_neg, ← zpow_add₀ hqh0]; congr 1; ring,
          show m + 1 + -1 = m + 0 by ring, show m + 1 + 0 = m + 1 by ring]
        have hg : γ⁻¹ ^ 2 * γ ^ (2 * (m + 1)) = γ ^ (2 * m) := by
          rw [inv_pow, ← zpow_natCast γ 2, ← zpow_neg, ← zpow_add₀ hγ0]; congr 1; ring
        linear_combination σ ^ m * σ * (qh ^ 2)⁻¹ * qh ^ (2 * m ^ 2 + 0 * m) *
          polyP (qh ^ 2) x (γ * (qh ^ 2) ^ (m + 0)) * polyP (qh ^ 2) y (γ * (qh ^ 2) ^ (m + 1)) *
          hg
      simp_rw [hsh1, hsh2, tsum_mul_left, ← mul_sub, ← mul_assoc,
        ← (hsum x y 0 0 (-1)).tsum_sub (hsum x y 0 0 1)]
      congr 1; refine tsum_congr fun m => ?_
      rw [show qh ^ (2 * m ^ 2 + 0 * m) = (qh ^ 2) ^ (m ^ 2) by
        rw [← zpow_natCast qh 2, ← zpow_mul]; congr 1; ring, add_zero, show m + -1 = m - 1 by ring]
      ring
  have hIsym : ∀ x y, I x y = I y x := fun x y => tsum_congr fun m => by ring
  change I a b = _
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa [qPochhammer_zero] using hI00
    | succ b => rw [hIsym, hshift_step b 0]; simp [polyP_zero]
  | succ a ih =>
    cases b with
    | zero => rw [hshift_step a 0]; simp [polyP_zero]
    | succ b =>
      rw [hshift_step a (b + 1)]
      have hbw_term : ∀ m : ℤ, σ ^ m * (qh ^ 2) ^ (m ^ 2) * γ ^ (2 * m) *
          polyP (qh ^ 2) a (γ * (qh ^ 2) ^ m) *
          (polyP (qh ^ 2) (b + 1) (γ * (qh ^ 2) ^ (m - 1)) -
            polyP (qh ^ 2) (b + 1) (γ * (qh ^ 2) ^ (m + 1))) =
          (-(qh ^ 2) ^ ((b + 1 : ℕ) : ℤ) * (1 - (qh ^ 2) ^ (-(2 * ((b + 1 : ℕ) : ℤ))))) *
            (σ ^ m * (qh ^ 2) ^ (m ^ 2) * γ ^ (2 * m) * qBracket (γ * (qh ^ 2) ^ m) *
              polyP (qh ^ 2) a (γ * (qh ^ 2) ^ m) * polyP (qh ^ 2) b (γ * (qh ^ 2) ^ m)) :=
        fun m => by
          have h := congrArg ((qh ^ 2) ^ ((b +
            1 : ℕ) : ℤ) * ·) (vGamma_polyP_rels hqh0 hγ0 hbr b m).2.1
          rw [← mul_assoc ((qh ^ 2) ^ ((b + 1 : ℕ) : ℤ)) ((qh ^ 2) ^ (-((b + 1 : ℕ) : ℤ))),
            ← zpow_add₀ hq0, add_neg_cancel, zpow_zero, one_mul] at h
          linear_combination σ ^ m * (qh ^ 2) ^ (m ^ 2) * γ ^ (2 * m) *
            polyP (qh ^ 2) a (γ * (qh ^ 2) ^ m) * h
      simp_rw [hbw_term, tsum_mul_left]; rw [← mul_assoc]; change _ * I a b = _; rw [ih b]
      split_ifs with h1 h2 h2
      · rcases h1 with ⟨rfl, rfl⟩
        rw [qPochhammer_succ, pow_succ]
        have hqmul : (qh ^ 2) ^ (-(a : ℤ)) * (-1 * (qh ^ 2)⁻¹) *
            (-((qh ^ 2) ^ ((a + 1 : ℕ) : ℤ) * (1 - (qh ^ 2) ^ (-(2 * ((a + 1 : ℕ) : ℤ)))))) *
            (qh ^ 2) ^ (-((a * (a + 1) : ℕ) : ℤ)) =
            -(qh ^ 2) ^ (-(((a + 1) * (a + 1 + 1) : ℕ) : ℤ)) *
              (1 - (qh ^ 2) ^ 2 * ((qh ^ 2) ^ 2) ^ a) := by
          have h1 : (qh ^ 2) ^ (-(a : ℤ)) * (qh ^ 2)⁻¹ * (qh ^ 2) ^ ((a + 1 : ℕ) : ℤ) = 1 := by
            rw [← zpow_neg_one, ← zpow_add₀ hq0, ← zpow_add₀ hq0,
              show -(a : ℤ) + -1 + ((a + 1 : ℕ) : ℤ) = 0 by push_cast; ring, zpow_zero]
          have h2 : (qh ^ 2) ^ (-((a * (a + 1) : ℕ) : ℤ)) =
              (qh ^ 2) ^ (-(((a + 1) * (a + 1 + 1) : ℕ) : ℤ)) * (qh ^ 2) ^ (2 * (a + 1)) := by
            rw [← zpow_natCast (qh ^ 2), ← zpow_add₀ hq0]; congr 1; push_cast; ring
          have h3 : (qh ^ 2) ^ (2 * (a + 1)) * (1 - (qh ^ 2) ^ (-(2 * ((a + 1 : ℕ) : ℤ)))) =
              -(1 - (qh ^ 2) ^ 2 * ((qh ^ 2) ^ 2) ^ a) := by
            rw [mul_sub, mul_one, ← zpow_natCast (qh ^ 2), ← zpow_add₀ hq0,
              show ((2 * (a + 1) : ℕ) : ℤ) + -(2 * ((a + 1 : ℕ) : ℤ)) = 0 by push_cast; ring,
              zpow_zero, zpow_natCast, ← pow_succ' ((qh ^ 2) ^ 2) a,
              ← pow_mul (qh ^ 2) 2 (a + 1)]; ring
          calc _ = ((qh ^ 2) ^ (-(a : ℤ)) * (qh ^ 2)⁻¹ * (qh ^ 2) ^ ((a + 1 : ℕ) : ℤ)) *
                ((qh ^ 2) ^ (-((a * (a + 1) : ℕ) : ℤ)) *
                  (1 - (qh ^ 2) ^ (-(2 * ((a + 1 : ℕ) : ℤ))))) := by ring
            _ = (qh ^ 2) ^ (-(((a + 1) * (a + 1 + 1) : ℕ) : ℤ)) *
                  ((qh ^ 2) ^ (2 * (a + 1)) *
                    (1 - (qh ^ 2) ^ (-(2 * ((a + 1 : ℕ) : ℤ))))) := by rw [h1, one_mul, h2]; ring
            _ = _ := by rw [h3]; ring
        calc _ = normVGamma qh γ * (-1 : ℂ) ^ a * qPochhammer ((qh ^ 2) ^ 2) ((qh ^ 2) ^ 2) a *
              ((qh ^ 2) ^ (-(a : ℤ)) * (-1 * (qh ^ 2)⁻¹) *
                (-((qh ^ 2) ^ ((a + 1 : ℕ) : ℤ) * (1 - (qh ^ 2) ^ (-(2 * ((a + 1 : ℕ) : ℤ)))))) *
                (qh ^ 2) ^ (-((a * (a + 1) : ℕ) : ℤ))) := by ring
          _ = _ := by rw [hqmul]; ring
      · exact absurd ⟨by omega, h1.2⟩ h2
      · exact absurd ⟨by omega, h2.2⟩ h1
      · simp

/-- Proposition 5.1 (orthogonality): $\sum_{m \in \mathbb{Z}} \langle \epsilon, a | \mu, m \rangle
[\gamma q^m] \langle \mu, m | \epsilon', a' \rangle = \delta_{\epsilon, \epsilon'} \delta_{a, a'}$
(Section 5.2, eq. 5.7). -/
theorem vGamma_orthogonality {qh γ ε ε' μ : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (hγ0 : γ ≠ 0)
    (hε : ε ^ 2 = 1) (hε' : ε' ^ 2 = 1) (hμ0 : μ ≠ 0)
    (hbr : ∀ m : ℤ, qBracket (γ * (qh ^ 2) ^ m) ≠ 0) (hH : thetaH (qh ^ 2) γ ≠ 0) (a a' : ℕ) :
    (∑' m : ℤ, vGammaBra qh γ ε μ a m * qBracket (γ * (qh ^ 2) ^ m) *
      vGammaKet qh γ ε' μ m a') = if ε = ε' ∧ a = a' then 1 else 0 := by
  have hq := norm_sq_lt_one hqh
  have hN0 : normVGamma qh γ ≠ 0 := by rw [normVGamma_def]; exact mul_ne_zero (by norm_num) hH
  have hσ : (-(ε * ε')) ^ 2 = 1 := by rw [neg_sq, mul_pow, hε, hε', one_mul]
  have hterm : ∀ m : ℤ, vGammaBra qh γ ε μ a m * qBracket (γ * (qh ^ 2) ^ m) *
      vGammaKet qh γ ε' μ m a' =
      ((normVGamma qh γ)⁻¹ * μ ^ a * μ⁻¹ ^ a' * ε ^ a * (-ε') ^ a' *
        qh ^ (a ^ 2 + a' ^ 2 + 2 * a') / (fockSqrtPoch (qh ^ 2) a * fockSqrtPoch (qh ^ 2) a')) *
      ((-(ε * ε')) ^ m * (qh ^ 2) ^ (m ^ 2) * γ ^ (2 * m) * qBracket (γ * (qh ^ 2) ^ m) *
        polyP (qh ^ 2) a (γ * (qh ^ 2) ^ m) * polyP (qh ^ 2) a' (γ * (qh ^ 2) ^ m)) := fun m => by
    rw [vGammaBra_def, vGammaKet_def, vGammaChi_def, vGammaChiBar_def]
    have hε0 : ε ≠ 0 := fun h => by rw [h] at hε; norm_num at hε
    have h1 : ε ^ ((a : ℤ) + m) * (-ε') ^ ((a' : ℤ) + m) =
        ε ^ a * (-ε') ^ a' * (-(ε * ε')) ^ m := by
      rw [zpow_add₀ hε0, zpow_add₀ (neg_eps_ne_zero hε'), zpow_natCast, zpow_natCast,
        show -(ε * ε') = ε * (-ε') by ring, mul_zpow]; ring
    have h2 : qh ^ (m ^ 2) * qh ^ (m ^ 2) = (qh ^ 2) ^ (m ^ 2) := by
      rw [← zpow_add₀ hqh0, ← zpow_natCast qh 2, ← zpow_mul]; congr 1; ring
    have h3 : γ ^ m * γ ^ m = γ ^ (2 * m) := by rw [← zpow_add₀ hγ0]; congr 1; ring
    have h4 : qh ^ (a ^ 2) * qh ^ (a' ^ 2 + 2 * a') = qh ^ (a ^ 2 + a' ^ 2 + 2 * a') := by
      rw [← pow_add]; congr 1; ring
    rw [show (normVGamma qh γ)⁻¹ * μ ^ a * (ε ^ ((a : ℤ) + m) * γ ^ m * qh ^ (a ^ 2) *
          qh ^ (m ^ 2) * polyP (qh ^ 2) a (γ * (qh ^ 2) ^ m) / fockSqrtPoch (qh ^ 2) a) *
          qBracket (γ * (qh ^ 2) ^ m) * (μ⁻¹ ^ a' * ((-ε') ^ ((a' : ℤ) + m) * γ ^ m *
          qh ^ (a' ^ 2 + 2 * a') * qh ^ (m ^ 2) * polyP (qh ^ 2) a' (γ * (qh ^ 2) ^ m) /
          fockSqrtPoch (qh ^ 2) a')) =
        (normVGamma qh γ)⁻¹ * μ ^ a * μ⁻¹ ^ a' * (ε ^ ((a : ℤ) + m) * (-ε') ^ ((a' : ℤ) + m)) *
          (qh ^ (m ^ 2) * qh ^ (m ^ 2)) * (γ ^ m * γ ^ m) *
          (qh ^ (a ^ 2) * qh ^ (a' ^ 2 + 2 * a')) * qBracket (γ * (qh ^ 2) ^ m) *
          polyP (qh ^ 2) a (γ * (qh ^ 2) ^ m) * polyP (qh ^ 2) a' (γ * (qh ^ 2) ^ m) /
          (fockSqrtPoch (qh ^ 2) a * fockSqrtPoch (qh ^ 2) a') by ring, h1, h2, h3, h4]; ring
  simp_rw [hterm, tsum_mul_left, vGamma_orth_int hqh hqh0 hγ0 hσ hbr a a']
  have hiff : -(ε * ε') = -1 ↔ ε = ε' :=
    ⟨fun h => by
      have h2 := congrArg (ε * ·) (neg_inj.mp h)
      rw [← mul_assoc, ← sq, hε, one_mul, mul_one] at h2; exact h2.symm,
     by rintro rfl; rw [← sq, hε]⟩
  split_ifs with h1 h2 h2
  · rcases h2 with ⟨rfl, rfl⟩
    have hμ : μ ^ a * μ⁻¹ ^ a = 1 := by rw [← mul_pow, mul_inv_cancel₀ hμ0, one_pow]
    have hεa : ε ^ a * (-ε) ^ a = (-1 : ℂ) ^ a := by
      rw [← mul_pow, show ε * -ε = -(ε ^ 2) by ring, hε]
    have hqp : qh ^ (a ^ 2 + a ^ 2 + 2 * a) * (qh ^ 2) ^ (-((a * (a + 1) : ℕ) : ℤ)) = 1 := by
      rw [← zpow_natCast qh, ← zpow_natCast qh 2, ← zpow_mul, ← zpow_add₀ hqh0,
        show ((a ^ 2 + a ^ 2 + 2 * a : ℕ) : ℤ) + (2 : ℕ) * -((a * (a + 1) : ℕ) : ℤ) = 0 by
          push_cast; ring, zpow_zero]
    have hneg : (-1 : ℂ) ^ a * (-1 : ℂ) ^ a = 1 := by rw [← mul_pow]; norm_num
    rw [← sq (fockSqrtPoch (qh ^ 2) a), fockSqrtPoch_sq]
    have hp0 : qPochhammer ((qh ^ 2) ^ 2) ((qh ^ 2) ^ 2) a ≠ 0 := by
      rw [← fockSqrtPoch_sq]; exact pow_ne_zero 2 (fockSqrtPoch_ne_zero hq a)
    calc _ = ((normVGamma qh γ)⁻¹ * normVGamma qh γ) *
          (qPochhammer ((qh ^ 2) ^ 2) ((qh ^ 2) ^ 2) a /
            qPochhammer ((qh ^ 2) ^ 2) ((qh ^ 2) ^ 2) a) *
          (μ ^ a * μ⁻¹ ^ a) * ((ε ^ a * (-ε) ^ a) * (-1 : ℂ) ^ a) *
          (qh ^ (a ^ 2 + a ^ 2 + 2 * a) * (qh ^ 2) ^ (-((a * (a + 1) : ℕ) : ℤ))) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ hN0, div_self hp0, hμ, hεa, hneg, hqp]; ring
  · exact absurd ⟨hiff.mp h1.2, h1.1⟩ h2
  · exact absurd ⟨h2.2, hiff.mpr h2.1⟩ h1
  · simp

end Section52

/-! ### Section 5.3: Intertwining Operator $V_x^{(\epsilon)}(m, m')$ and Projections -/

section Section53

/-- Intertwining kernel $V_x^{(\epsilon)}(m, m')$ (Section 5.3, eq. `V-V-1`). -/
noncomputable def vGammaV (qh γ ε x : ℂ) (m m' : ℤ) : ℂ :=
  (normVGamma qh γ)⁻¹ * (-ε) ^ m * ε ^ m' * qh ^ (m ^ 2 + m' ^ 2) * γ ^ (m + m') *
    (qPochhammerInf (x⁻¹ * γ ^ 2 * (qh ^ 2) ^ (2 + m + m')) ((qh ^ 2) ^ 2) *
      qPochhammerInf (x⁻¹ * γ⁻¹ ^ 2 * (qh ^ 2) ^ (2 - m - m')) ((qh ^ 2) ^ 2) *
      qPochhammerInf (x⁻¹ * (qh ^ 2) ^ (2 + m - m')) ((qh ^ 2) ^ 2) *
      qPochhammerInf (x⁻¹ * (qh ^ 2) ^ (2 - m + m')) ((qh ^ 2) ^ 2) /
      qPochhammerInf ((qh ^ 2) ^ 2 / x ^ 2) ((qh ^ 2) ^ 2))

theorem vGammaV_def (qh γ ε x : ℂ) (m m' : ℤ) :
    vGammaV qh γ ε x m m' =
      (normVGamma qh γ)⁻¹ * (-ε) ^ m * ε ^ m' * qh ^ (m ^ 2 + m' ^ 2) * γ ^ (m + m') *
        (qPochhammerInf (x⁻¹ * γ ^ 2 * (qh ^ 2) ^ (2 + m + m')) ((qh ^ 2) ^ 2) *
          qPochhammerInf (x⁻¹ * γ⁻¹ ^ 2 * (qh ^ 2) ^ (2 - m - m')) ((qh ^ 2) ^ 2) *
          qPochhammerInf (x⁻¹ * (qh ^ 2) ^ (2 + m - m')) ((qh ^ 2) ^ 2) *
          qPochhammerInf (x⁻¹ * (qh ^ 2) ^ (2 - m + m')) ((qh ^ 2) ^ 2) /
          qPochhammerInf ((qh ^ 2) ^ 2 / x ^ 2) ((qh ^ 2) ^ 2)) := by rfl

/-- Bilinear expansion of $V_{\mu/\mu'}^{(\epsilon)}(m, m')$ (Section 5.3, eq. 5.9–5.10). -/
theorem vGammaV_eq_tsum {qh γ ε μ μ' : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (hγ0 : γ ≠ 0)
    (hε : ε ^ 2 = 1) (hμ0 : μ ≠ 0) (hμ'0 : μ' ≠ 0) (hx : ‖qh ^ 2‖ < ‖μ / μ'‖) (m m' : ℤ) :
    (∑' a : ℕ, vGammaKet qh γ ε μ m a * vGammaBra qh γ ε μ' a m') =
      vGammaV qh γ ε (μ / μ') m m' := by
  have hq := norm_sq_lt_one hqh; have hq0 := pow_ne_zero 2 hqh0
  have hε0 : ε ≠ 0 := fun h => by rw [h] at hε; norm_num at hε
  set q := qh ^ 2; set x := μ / μ'
  have hx0 : x ≠ 0 := div_ne_zero hμ0 hμ'0
  have hz : ‖q ^ 2 / x‖ < ‖q‖ := by
    rw [norm_div, norm_pow, div_lt_iff₀ (norm_pos_iff.mpr hx0)]; nlinarith [norm_pos_iff.mpr hq0]
  have hbil := polyP_bilinear_gen_fun hq hq0 (mul_ne_zero hγ0 (zpow_ne_zero m hq0))
    (mul_ne_zero hγ0 (zpow_ne_zero m' hq0)) hz
  have hterm : ∀ a : ℕ, vGammaKet qh γ ε μ m a * vGammaBra qh γ ε μ' a m' =
      ((normVGamma qh γ)⁻¹ * (-ε) ^ m * ε ^ m' * qh ^ (m ^ 2 + m' ^ 2) * γ ^ (m + m')) *
      ((-1 : ℂ) ^ a * q ^ (a * (a - 1)) * ((q ^ 2 / x) ^ a / qPochhammer (q ^ 2) (q ^ 2) a) *
        polyP q a (γ * q ^ m) * polyP q a (γ * q ^ m')) := fun a => by
    rw [vGammaKet_def, vGammaBra_def, vGammaChiBar_def, vGammaChi_def]
    have h1 : (-ε) ^ ((a : ℤ) + m) * ε ^ ((a : ℤ) + m') = (-1 : ℂ) ^ a * (-ε) ^ m * ε ^ m' := by
      rw [zpow_add₀ (neg_eps_ne_zero hε), zpow_add₀ hε0, zpow_natCast, zpow_natCast]
      have hεa : (-ε) ^ a * ε ^ a = (-1 : ℂ) ^ a := by
        rw [← mul_pow, show -ε * ε = -(ε ^ 2) by ring, hε]
      linear_combination (-ε) ^ m * ε ^ m' * hεa
    have h2 : μ⁻¹ ^ a * μ' ^ a = x⁻¹ ^ a := by rw [← mul_pow, show x⁻¹ = μ⁻¹ * μ' by simp [x]; ring]
    have h3 : qh ^ (a ^ 2 + 2 * a) * qh ^ (a ^ 2) = q ^ (a * (a - 1)) * (q ^ 2) ^ a := by
      rw [← pow_add, show q = qh ^ 2 from rfl, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1; rcases a with _ | a <;> [simp; (simp only [Nat.add_sub_cancel]; ring)]
    have h4 : qh ^ (m ^ 2) * qh ^ (m' ^ 2) = qh ^ (m ^ 2 + m' ^ 2) := (zpow_add₀ hqh0 _ _).symm
    have h5 : γ ^ m * γ ^ m' = γ ^ (m + m') := (zpow_add₀ hγ0 _ _).symm
    rw [div_pow, show (q ^ 2) ^ a / x ^ a = (q ^ 2) ^ a * x⁻¹ ^ a by rw [inv_pow, div_eq_mul_inv]]
    calc _ = (normVGamma qh γ)⁻¹ * (μ⁻¹ ^ a * μ' ^ a) * ((-ε) ^ ((a : ℤ) + m) * ε ^ ((a : ℤ) +
      m')) *
          (qh ^ (m ^ 2) * qh ^ (m' ^ 2)) * (γ ^ m * γ ^ m') *
          (qh ^ (a ^ 2 + 2 * a) * qh ^ (a ^ 2)) * polyP q a (γ * q ^ m) *
          polyP q a (γ * q ^ m') / (fockSqrtPoch q a ^ 2) := by ring
      _ = _ := by rw [h1, h2, h3, h4, h5, fockSqrtPoch_sq]; ring
  simp_rw [hterm, tsum_mul_left, hbil, vGammaV_def]
  rw [show q ^ 2 / x * (γ * q ^ m) * (γ * q ^ m') = x⁻¹ * γ ^ 2 * q ^ (2 + m + m') by
      rw [zpow_add₀ hq0, zpow_add₀ hq0, zpow_two, div_eq_mul_inv]; ring,
    show q ^ 2 / x / (γ * q ^ m * (γ * q ^ m')) = x⁻¹ * γ⁻¹ ^ 2 * q ^ (2 - m - m') by
      rw [zpow_sub₀ hq0, zpow_sub₀ hq0, zpow_two]
      field_simp [hq0, hγ0, hx0, zpow_ne_zero m hq0, zpow_ne_zero m' hq0],
    show q ^ 2 / x * (γ * q ^ m) / (γ * q ^ m') = x⁻¹ * q ^ (2 + m - m') by
      rw [zpow_sub₀ hq0, zpow_add₀ hq0, zpow_two]; field_simp [hq0, hγ0, hx0, zpow_ne_zero m' hq0],
    show q ^ 2 / x * (γ * q ^ m') / (γ * q ^ m) = x⁻¹ * q ^ (2 - m + m') by
      rw [zpow_add₀ hq0, zpow_sub₀ hq0, zpow_two]; field_simp [hq0, hγ0, hx0, zpow_ne_zero m hq0],
    show (q ^ 2 / x) ^ 2 / q ^ 2 = q ^ 2 / x ^ 2 by field_simp [hq0, hx0]]

theorem thetaH_mul_zpow {q γ : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hγ0 : γ ≠ 0) (m : ℤ) :
    thetaH q (γ * q ^ m) = (-1 : ℂ) ^ m * q ^ (-(m ^ 2)) * γ ^ (-(2 * m)) * thetaH q γ := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show γ * q ^ ((n : ℤ) + 1) = q * (γ * q ^ (n : ℤ)) by rw [zpow_add_one₀ hq0]; ring,
      thetaH_mul_q hq hq0 (mul_ne_zero hγ0 (zpow_ne_zero _ hq0)), ih, mul_inv, mul_pow]
    have h1 : (-1 : ℂ) ^ ((n : ℤ) + 1) = -((-1 : ℂ) ^ (n : ℤ)) := by
      rw [zpow_add_one₀ (neg_ne_zero.mpr one_ne_zero)]; ring
    have h2 : q ^ (-(((n : ℤ) + 1) ^ 2)) = q⁻¹ * ((q ^ (n : ℤ))⁻¹) ^ 2 * q ^ (-((n : ℤ) ^ 2)) := by
      rw [← zpow_neg, ← zpow_natCast _ 2, ← zpow_mul, ← zpow_neg_one, ← zpow_add₀ hq0,
        ← zpow_add₀ hq0]; congr 1; ring
    have h3 : γ ^ (-(2 * ((n : ℤ) + 1))) = γ⁻¹ ^ 2 * γ ^ (-(2 * (n : ℤ))) := by
      rw [inv_pow, ← zpow_natCast γ 2, ← zpow_neg, ← zpow_add₀ hγ0]; congr 1; ring
    rw [h1, h2, h3]; ring
  | pred n ih =>
    have hstep := thetaH_mul_q hq hq0 (mul_ne_zero hγ0 (zpow_ne_zero (-(n : ℤ) - 1) hq0))
    rw [show q * (γ * q ^ (-(n : ℤ) - 1)) = γ * q ^ (-(n : ℤ)) by
      rw [zpow_sub_one₀ hq0]; field_simp [hq0], ih] at hstep
    have hc : (-q⁻¹ * (γ * q ^ (-(n : ℤ) - 1))⁻¹ ^ 2) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hq0))
        (pow_ne_zero 2 (inv_ne_zero (mul_ne_zero hγ0 (zpow_ne_zero _ hq0))))
    apply mul_left_cancel₀ hc; rw [← hstep, mul_inv, mul_pow]
    have h1 : (-1 : ℂ) ^ (-(n : ℤ) - 1) = -((-1 : ℂ) ^ (-(n : ℤ))) := by
      rw [zpow_sub_one₀ (neg_ne_zero.mpr one_ne_zero)]; norm_num
    have h2 : q⁻¹ * ((q ^ (-(n : ℤ) - 1))⁻¹) ^ 2 * q ^ (-((-(n : ℤ) - 1) ^ 2)) =
        q ^ (-((-(n : ℤ)) ^ 2)) := by
      rw [← zpow_neg, ← zpow_natCast _ 2, ← zpow_mul, ← zpow_neg_one, ← zpow_add₀ hq0,
        ← zpow_add₀ hq0]; congr 1; ring
    have h3 : γ⁻¹ ^ 2 * γ ^ (-(2 * (-(n : ℤ) - 1))) = γ ^ (-(2 * -(n : ℤ))) := by
      rw [inv_pow, ← zpow_natCast γ 2, ← zpow_neg, ← zpow_add₀ hγ0]; congr 1; ring
    symm; rw [h1]
    calc _ = (-1 : ℂ) ^ (-(n : ℤ)) *
          (q⁻¹ * ((q ^ (-(n : ℤ) - 1))⁻¹) ^ 2 * q ^ (-((-(n : ℤ) - 1) ^ 2))) *
          (γ⁻¹ ^ 2 * γ ^ (-(2 * (-(n : ℤ) - 1)))) * thetaH q γ := by ring
      _ = _ := by rw [h2, h3]

private lemma qPochhammerInf_zpow_neg_nat {Q : ℂ} (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) (k : ℕ) :
    qPochhammerInf (Q ^ (-(k : ℤ))) Q = 0 := by
  rw [qPochhammerInf_eq_qPochhammer_mul hQ _ k, ← zpow_natCast Q k, ← zpow_add₀ hQ0,
    neg_add_cancel, zpow_zero, qPochhammerInf_one_left, mul_zero]

/-- Projection matrix $\mathcal{P}_{m, m'}^{(\epsilon)} = [\gamma q^m] V_1^{(\epsilon)}(m, m')$
(Section 5.3, eq. 5.12). -/
noncomputable def vGammaProj (qh γ ε : ℂ) (m m' : ℤ) : ℂ :=
  qBracket (γ * (qh ^ 2) ^ m) * vGammaV qh γ ε 1 m m'

theorem vGammaProj_def (qh γ ε : ℂ) (m m' : ℤ) :
    vGammaProj qh γ ε m m' = qBracket (γ * (qh ^ 2) ^ m) * vGammaV qh γ ε 1 m m' := by rfl

/-- Partition of unity $\mathcal{P}^{(+)} + \mathcal{P}^{(-)} = I$ (Section 5.3, eq. 5.12). -/
theorem vGammaProj_add {qh γ : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (hγ0 : γ ≠ 0)
    (hH : thetaH (qh ^ 2) γ ≠ 0) (m m' : ℤ) :
    vGammaProj qh γ 1 m m' + vGammaProj qh γ (-1) m m' = if m = m' then 1 else 0 := by
  have hq := norm_sq_lt_one hqh; have hq2 := norm_sq_lt_one hq
  have hq0 := pow_ne_zero 2 hqh0; have hq20 := pow_ne_zero 2 hq0
  simp only [vGammaProj_def, vGammaV_def, inv_one, one_pow, div_one, one_mul, ← mul_add]
  by_cases hmm : m = m'
  · subst hmm
    simp only [↓reduceIte, one_zpow, mul_one, show 2 + m - m = 2 by ring,
      show 2 - m + m = 2 by ring, zpow_two, ← sq]
    have hneg : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
      rw [← mul_zpow, show (-1 : ℂ) * -1 = 1 by norm_num, one_zpow]
    have hp0 := qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
    have hH2 : thetaH (qh ^ 2) (γ * (qh ^ 2) ^ m) =
        -qBracket (γ * (qh ^ 2) ^ m) *
          qPochhammerInf (γ ^ 2 * (qh ^ 2) ^ (2 + m + m)) ((qh ^ 2) ^ 2) *
          qPochhammerInf (γ⁻¹ ^ 2 * (qh ^ 2) ^ (2 - m - m)) ((qh ^ 2) ^ 2) *
          qPochhammerInf ((qh ^ 2) ^ 2) ((qh ^ 2) ^ 2) := by
      rw [thetaH_def, qPochhammerInf_eq_mul_shift hq2]
      have ha : (γ * (qh ^ 2) ^ m) ^ 2 * (qh ^ 2) ^ 2 = γ ^ 2 * (qh ^ 2) ^ (2 + m + m) := by
        rw [mul_pow, mul_assoc, ← zpow_natCast ((qh ^ 2) ^ m) 2, ← zpow_mul,
          ← zpow_natCast (qh ^ 2) 2, ← zpow_add₀ hq0]; congr 2; ring
      have hb : (qh ^ 2) ^ 2 * (γ * (qh ^ 2) ^ m)⁻¹ ^ 2 = γ⁻¹ ^ 2 * (qh ^ 2) ^ (2 - m - m) := by
        rw [mul_inv, mul_pow, mul_left_comm, ← zpow_neg, ← zpow_natCast ((qh ^ 2) ^ (-m)) 2,
          ← zpow_mul, ← zpow_natCast (qh ^ 2) 2, ← zpow_add₀ hq0]; congr 2; ring
      have hc : (γ * (qh ^ 2) ^ m)⁻¹ * (1 - (γ * (qh ^ 2) ^ m) ^ 2) =
          -qBracket (γ * (qh ^ 2) ^ m) := by
        rw [qBracket_def]; field_simp [hγ0, zpow_ne_zero m hq0]; ring
      rw [ha, hb]; linear_combination
        qPochhammerInf (γ ^ 2 * (qh ^ 2) ^ (2 + m + m)) ((qh ^ 2) ^ 2) *
          qPochhammerInf (γ⁻¹ ^ 2 * (qh ^ 2) ^ (2 - m - m)) ((qh ^ 2) ^ 2) *
          qPochhammerInf ((qh ^ 2) ^ 2) ((qh ^ 2) ^ 2) * hc
    have hHsh := hH2 ▸ thetaH_mul_zpow hq hq0 hγ0 m
    rw [neg_neg, one_zpow, mul_one, mul_div_cancel_right₀ _ hp0,
      show qh ^ (m ^ 2 + m ^ 2) = (qh ^ 2) ^ (m ^ 2) by
        rw [← zpow_natCast qh 2, ← zpow_mul]; congr 1; ring,
      show m + m = 2 * m by ring, normVGamma_def]
    have hprod : (-1 : ℂ) ^ m * (qh ^ 2) ^ (m ^ 2) * γ ^ (2 * m) *
        ((-1 : ℂ) ^ m * (qh ^ 2) ^ (-(m ^ 2)) * γ ^ (-(2 * m))) = 1 := by
      calc _ = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * ((qh ^ 2) ^ (m ^ 2) * (qh ^ 2) ^ (-(m ^ 2))) *
            (γ ^ (2 * m) * γ ^ (-(2 * m))) := by ring
        _ = 1 := by rw [hneg, ← zpow_add₀ hq0, ← zpow_add₀ hγ0, add_neg_cancel, add_neg_cancel,
            zpow_zero, zpow_zero]; ring
    have hqprod : qBracket (γ * (qh ^ 2) ^ m) *
        (qPochhammerInf (γ ^ 2 * (qh ^ 2) ^ (2 + m + m)) ((qh ^ 2) ^ 2) *
          qPochhammerInf (γ⁻¹ ^ 2 * (qh ^ 2) ^ (2 - m - m)) ((qh ^ 2) ^ 2) *
          qPochhammerInf ((qh ^ 2) ^ 2) ((qh ^ 2) ^ 2)) =
        -((-1 : ℂ) ^ m * (qh ^ 2) ^ (-(m ^ 2)) * γ ^ (-(2 * m)) * thetaH (qh ^ 2) γ) := by
      linear_combination -hHsh
    calc _ = 2 * (-2 * thetaH (qh ^ 2) γ)⁻¹ * (-1 : ℂ) ^ m * (qh ^ 2) ^ (m ^ 2) * γ ^ (2 * m) *
          (qBracket (γ * (qh ^ 2) ^ m) *
            (qPochhammerInf (γ ^ 2 * (qh ^ 2) ^ (2 + m + m)) ((qh ^ 2) ^ 2) *
              qPochhammerInf (γ⁻¹ ^ 2 * (qh ^ 2) ^ (2 - m - m)) ((qh ^ 2) ^ 2) *
              qPochhammerInf ((qh ^ 2) ^ 2) ((qh ^ 2) ^ 2))) := by ring
      _ = 2 * (-2 * thetaH (qh ^ 2) γ)⁻¹ * (-thetaH (qh ^ 2) γ) *
          ((-1 : ℂ) ^ m * (qh ^ 2) ^ (m ^ 2) * γ ^ (2 * m) *
            ((-1 : ℂ) ^ m * (qh ^ 2) ^ (-(m ^ 2)) * γ ^ (-(2 * m)))) := by rw [hqprod]; ring
      _ = 1 := by rw [hprod]; field_simp [hH]
  · simp only [hmm, ↓reduceIte]
    rcases Int.even_or_odd (m - m') with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk0 : k ≠ 0 := fun h => hmm (by omega)
      have hzero : qPochhammerInf ((qh ^ 2) ^ (2 + m - m')) ((qh ^ 2) ^ 2) *
          qPochhammerInf ((qh ^ 2) ^ (2 - m + m')) ((qh ^ 2) ^ 2) = 0 := by
        rcases lt_or_gt_of_ne hk0 with hlt | hgt
        · lift (-1 - k) to ℕ using (by omega) with j hj
          rw [show (qh ^ 2) ^ (2 + m - m') = ((qh ^ 2) ^ 2) ^ (-(j : ℤ)) by
            rw [← zpow_natCast (qh ^ 2) 2, ← zpow_mul]; congr 1; omega,
            qPochhammerInf_zpow_neg_nat hq2 hq20 j, zero_mul]
        · lift (k - 1) to ℕ using (by omega) with j hj
          rw [show (qh ^ 2) ^ (2 - m + m') = ((qh ^ 2) ^ 2) ^ (-(j : ℤ)) by
            rw [← zpow_natCast (qh ^ 2) 2, ← zpow_mul]; congr 1; omega,
            qPochhammerInf_zpow_neg_nat hq2 hq20 j, mul_zero]
      have hfrac : qPochhammerInf (γ ^ 2 * (qh ^ 2) ^ (2 + m + m')) ((qh ^ 2) ^ 2) *
          qPochhammerInf (γ⁻¹ ^ 2 * (qh ^ 2) ^ (2 - m - m')) ((qh ^ 2) ^ 2) *
          qPochhammerInf ((qh ^ 2) ^ (2 + m - m')) ((qh ^ 2) ^ 2) *
          qPochhammerInf ((qh ^ 2) ^ (2 - m + m')) ((qh ^ 2) ^ 2) = 0 := by
        linear_combination qPochhammerInf (γ ^ 2 * (qh ^ 2) ^ (2 + m + m')) ((qh ^ 2) ^ 2) *
          qPochhammerInf (γ⁻¹ ^ 2 * (qh ^ 2) ^ (2 - m - m')) ((qh ^ 2) ^ 2) * hzero
      rw [hfrac, zero_div, mul_zero, mul_zero, add_zero, mul_zero]
    · have hsign : (-1 : ℂ) ^ m * (1 : ℂ) ^ m' + (- -1 : ℂ) ^ m * (-1 : ℂ) ^ m' = 0 := by
        rw [neg_neg, one_zpow, one_zpow, mul_one, one_mul, show m = m' + (2 * k + 1) by omega,
          zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_add_one₀ (neg_ne_zero.mpr one_ne_zero),
          zpow_mul, zpow_two, ← sq, neg_one_sq, one_zpow]; ring
      linear_combination qBracket (γ * (qh ^ 2) ^ m) * (normVGamma qh γ)⁻¹ *
        qh ^ (m ^ 2 + m' ^ 2) * γ ^ (m + m') *
        (qPochhammerInf (γ ^ 2 * (qh ^ 2) ^ (2 + m + m')) ((qh ^ 2) ^ 2) *
          qPochhammerInf (γ⁻¹ ^ 2 * (qh ^ 2) ^ (2 - m - m')) ((qh ^ 2) ^ 2) *
          qPochhammerInf ((qh ^ 2) ^ (2 + m - m')) ((qh ^ 2) ^ 2) *
          qPochhammerInf ((qh ^ 2) ^ (2 - m + m')) ((qh ^ 2) ^ 2) /
          qPochhammerInf ((qh ^ 2) ^ 2) ((qh ^ 2) ^ 2)) * hsign

/-- Proposition 5.1 (completeness): $\sum_{a=0}^\infty \sum_{\epsilon = \pm 1}
\langle \mu, m | \epsilon, a \rangle \langle \epsilon, a | \mu, m' \rangle =
\delta_{m, m'} / [\gamma q^m]$ (Section 5.2, eq. 5.7). -/
theorem vGamma_completeness {qh γ μ : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (hγ0 : γ ≠ 0)
    (hμ0 : μ ≠ 0) (hbr : ∀ m : ℤ, qBracket (γ * (qh ^ 2) ^ m) ≠ 0)
    (hH : thetaH (qh ^ 2) γ ≠ 0) (m m' : ℤ) :
    (∑' a : ℕ, (vGammaKet qh γ 1 μ m a * vGammaBra qh γ 1 μ a m' +
      vGammaKet qh γ (-1) μ m a * vGammaBra qh γ (-1) μ a m')) =
      if m = m' then (qBracket (γ * (qh ^ 2) ^ m))⁻¹ else 0 := by
  have hx1 : ‖qh ^ 2‖ < ‖μ / μ‖ := by rw [div_self hμ0, norm_one]; exact norm_sq_lt_one hqh
  have hrel : ∀ a : ℕ, vGammaKet qh γ (-1) μ m a * vGammaBra qh γ (-1) μ a m' =
      (-1 : ℂ) ^ (m + m') * (vGammaKet qh γ 1 μ m a * vGammaBra qh γ 1 μ a m') := fun a => by
    simp only [vGammaKet_def, vGammaBra_def, vGammaChiBar_def, vGammaChi_def, neg_neg, one_zpow,
      one_mul]
    have hne : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have h1 : (-1 : ℂ) ^ ((a : ℤ) + m') = (-1 : ℂ) ^ (m + m') * (-1 : ℂ) ^ ((a : ℤ) + m) := by
      rw [← zpow_add₀ hne, show m + m' + ((a : ℤ) + m) = ((a : ℤ) + m') + 2 * m by ring,
        zpow_add₀ hne ((a : ℤ) + m') (2 * m), zpow_mul, zpow_two, ← sq, neg_one_sq, one_zpow,
        mul_one]
    rw [h1]; ring
  have hv1 := vGammaV_eq_tsum (ε := 1) hqh hqh0 hγ0 (by norm_num) hμ0 hμ0 hx1 m m'
  rw [div_self hμ0] at hv1
  simp_rw [hrel, show ∀ x : ℂ, x + (-1 : ℂ) ^ (m + m') * x = (1 + (-1 : ℂ) ^ (m + m')) * x
    from fun _ => by ring, tsum_mul_left, hv1]
  have hvrel : vGammaV qh γ (-1) 1 m m' = (-1 : ℂ) ^ (m + m') * vGammaV qh γ 1 1 m m' := by
    simp only [vGammaV_def, neg_neg, one_zpow, mul_one]
    have hne : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have h1 : (-1 : ℂ) ^ m' = (-1 : ℂ) ^ (m + m') * (-1 : ℂ) ^ m := by
      rw [← zpow_add₀ hne, show m + m' + m = m' + 2 * m by ring,
        zpow_add₀ hne m' (2 * m), zpow_mul, zpow_two, ← sq, neg_one_sq, one_zpow, mul_one]
    rw [h1]; ring
  apply mul_left_cancel₀ (hbr m)
  have hadd := vGammaProj_add hqh hqh0 hγ0 hH m m'
  rw [vGammaProj_def, vGammaProj_def, hvrel] at hadd
  calc qBracket (γ * (qh ^ 2) ^ m) * ((1 + (-1 : ℂ) ^ (m + m')) * vGammaV qh γ 1 1 m m')
      = qBracket (γ * (qh ^ 2) ^ m) * vGammaV qh γ 1 1 m m' +
        qBracket (γ * (qh ^ 2) ^ m) * ((-1 : ℂ) ^ (m + m') * vGammaV qh γ 1 1 m m') := by ring
    _ = if m = m' then 1 else 0 := hadd
    _ = _ := by split_ifs; · exact (mul_inv_cancel₀ (hbr m)).symm
                · simp

theorem qPochhammerInf_mul_zpow_eq_div {a Q : ℂ} (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (ha : qPochhammerInf a Q ≠ 0) (k : ℤ) :
    qPochhammerInf (a * Q ^ k) Q = qPochhammerInf a Q / qPochhammerZ a Q k := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, qPochhammerZ_natCast]
    have h := qPochhammerInf_eq_qPochhammer_mul hQ a n
    have hp : qPochhammer a Q n ≠ 0 := fun h0 => ha (by rw [h, h0, zero_mul])
    exact eq_div_of_mul_eq hp (by rw [mul_comm, ← h])
  | negSucc n =>
    rw [Int.negSucc_eq, show -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) by push_cast; ring,
      qPochhammerZ_neg_natCast, div_inv_eq_mul, mul_comm]
    have h := qPochhammerInf_eq_qPochhammer_mul hQ (a * Q ^ (-((n + 1 : ℕ) : ℤ))) (n + 1)
    rw [mul_assoc, ← zpow_natCast Q (n + 1), ← zpow_add₀ hQ0, neg_add_cancel, zpow_zero,
      mul_one] at h
    rw [mul_comm (Q ^ _) a, mul_comm (qPochhammerInf a Q)]; exact h

theorem qPochhammerInf_mul_zpow_neg_eq {a Q : ℂ} (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) (ha0 : a ≠ 0)
    (ha : qPochhammerInf a Q ≠ 0) (k : ℤ) :
    qPochhammerInf (a * Q ^ (-k)) Q =
      qPochhammerInf a Q * qPochhammerZ (Q / a) Q k * (-a / Q) ^ k * Q ^ (-(k * (k - 1) / 2)) := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, qPochhammerZ_natCast]
    have h1 := qPochhammerInf_eq_qPochhammer_mul hQ (a * Q ^ (-(n : ℤ))) n
    rw [mul_assoc, ← zpow_natCast Q n, ← zpow_add₀ hQ0, neg_add_cancel, zpow_zero, mul_one] at h1
    have h2 := qPochhammerZ_neg_natCast_eq_div hQ0 ha0 n
    rw [qPochhammerZ_neg_natCast] at h2
    have h3 : qPochhammer (a * Q ^ (-(n : ℤ))) Q n =
        qPochhammer (Q / a) Q n * (-a / Q) ^ n * Q ^ (-((n.choose 2 : ℕ) : ℤ)) := by
      have hinv := congrArg Inv.inv h2; rw [inv_inv] at hinv
      rw [hinv, inv_div, div_pow, div_pow, zpow_neg, zpow_natCast]
      have hqn0 : Q ^ n ≠ 0 := pow_ne_zero n hQ0
      have han0 : a ^ n ≠ 0 := pow_ne_zero n ha0
      have hqcn0 : Q ^ n.choose 2 ≠ 0 := pow_ne_zero _ hQ0
      have hneg : (-Q) ^ n = (-1 : ℂ) ^ n * Q ^ n := by rw [← mul_pow, neg_one_mul]
      have hneg2 : (-a) ^ n = (-1 : ℂ) ^ n * a ^ n := by rw [← mul_pow, neg_one_mul]
      rw [hneg, hneg2]; field_simp [hqn0, han0, hqcn0]
      rw [← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow, mul_one]
    rw [h1, h3, show ((n : ℤ) * ((n : ℤ) - 1) / 2) = (n.choose 2 : ℤ) by
      rw [Nat.choose_two_right]; cases n with
      | zero => simp
      | succ m =>
        rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring, mul_comm]; norm_cast
        simp [mul_comm]]
    ring
  | negSucc n =>
    set m : ℕ := n + 1
    rw [Int.negSucc_eq, show -((n : ℤ) + 1) = -(m : ℤ) by push_cast [m]; ring,
      neg_neg, zpow_natCast]
    have h1 := qPochhammerInf_eq_qPochhammer_mul hQ a m
    have hpa : qPochhammer a Q m ≠ 0 := fun h0 => ha (by rw [h1, h0, zero_mul])
    have h2 := qPochhammerZ_neg_natCast_eq_div hQ0 (div_ne_zero hQ0 ha0) m
    rw [show Q / (Q / a) = a by field_simp [hQ0, ha0],
      show -Q / (Q / a) = -a by field_simp [hQ0, ha0]] at h2
    have h3 : qPochhammerInf (a * Q ^ m) Q = qPochhammerInf a Q / qPochhammer a Q m :=
      eq_div_of_mul_eq hpa (by rw [mul_comm, ← h1])
    rw [h3, h2]
    have hneg_pow : (-a) ^ m * (-a / Q) ^ (-(m : ℤ)) = Q ^ m := by
      rw [zpow_neg, zpow_natCast, div_pow,
        inv_div]; field_simp [pow_ne_zero m (neg_ne_zero.mpr ha0)]
    have hq_exp : Q ^ m * Q ^ m.choose 2 * Q ^ (-((-(m : ℤ)) * (-(m : ℤ) - 1) / 2)) = 1 := by
      rw [← zpow_natCast Q m, ← zpow_natCast Q (m.choose 2), ← zpow_add₀ hQ0, ← zpow_add₀ hQ0]
      suffices h : (m : ℤ) + (m.choose 2 : ℤ) + -(-(m : ℤ) * (-(m : ℤ) - 1) / 2) = 0 by
        rw [h, zpow_zero]
      have hch : 2 * (m.choose 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
        have hd : 2 ∣ m * (m - 1) := (Nat.even_mul_pred_self m).two_dvd
        have hmul : 2 * m.choose 2 = m * (m - 1) := by
          rw [Nat.choose_two_right, Nat.mul_div_cancel' hd]
        have hcast : (2 : ℤ) * (m.choose 2 : ℤ) = (m : ℤ) * ((m - 1 : ℕ) : ℤ) := by
          exact_mod_cast hmul
        rw [hcast, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      have hdvd : (2 : ℤ) ∣ (-(m : ℤ)) * (-(m : ℤ) - 1) := by
        rw [show -(m : ℤ) * (-(m : ℤ) - 1) = (m : ℤ) * ((m : ℤ) + 1) by ring]
        rcases Int.even_or_odd (m : ℤ) with ⟨j, hj⟩ | ⟨j, hj⟩
        · exact ⟨j * (m + 1), by rw [hj]; ring⟩
        · exact ⟨(m : ℤ) * (j + 1), by rw [hj]; ring⟩
      have hdiv := Int.mul_ediv_cancel' hdvd; linarith
    calc qPochhammerInf a Q / qPochhammer a Q m
        = (qPochhammerInf a Q / qPochhammer a Q m) * 1 := (mul_one _).symm
      _ = (qPochhammerInf a Q / qPochhammer a Q m) *
            (((-a) ^ m * (-a / Q) ^ (-(m : ℤ))) * Q ^ m.choose 2 *
              Q ^ (-(-(m : ℤ) * (-(m : ℤ) - 1) / 2))) := by rw [hneg_pow, hq_exp]
      _ = _ := by ring

theorem vGammaV_shift_gamma {qh γ ε x : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (hγ0 : γ ≠ 0)
    (hε : ε ^ 2 = 1) (m m' : ℤ) :
    (vGammaV qh γ ε x m (m' + 1) = vGammaV qh (γ * qh ^ 2) ε x (m - 1) m') ∧
    (vGammaV qh γ ε x (m + 1) m' = vGammaV qh (γ * qh ^ 2) ε x m (m' - 1)) ∧
    (vGammaV qh (γ * qh ^ 2) ε x (m - 1) (m' - 1) = vGammaV qh γ ε x m m') := by
  have hq := norm_sq_lt_one hqh; have hq0 := pow_ne_zero 2 hqh0
  have hε0 : ε ≠ 0 := fun h => by rw [h] at hε; norm_num at hε
  have hne := neg_eps_ne_zero hε
  have hεinv : ε⁻¹ = ε := inv_eq_of_mul_eq_one_right (by simpa [sq] using hε)
  have hN : normVGamma qh (γ * qh ^ 2) = -(qh ^ 2)⁻¹ * γ⁻¹ ^ 2 * normVGamma qh γ := by
    rw [normVGamma_def, normVGamma_def, mul_comm γ (qh ^ 2), thetaH_mul_q hq hq0 hγ0]; ring
  have hNinv : (normVGamma qh (γ * qh ^ 2))⁻¹ = -(qh ^ 2) * γ ^ 2 * (normVGamma qh γ)⁻¹ := by
    rw [hN, mul_inv, mul_inv, inv_neg, inv_inv, inv_pow, inv_inv]
  have harg : ∀ a b : ℤ,
      (x⁻¹ * (γ * qh ^ 2) ^ 2 * (qh ^ 2) ^ (2 + a + b) =
        x⁻¹ * γ ^ 2 * (qh ^ 2) ^ (2 + (a + 1) + (b + 1))) ∧
      (x⁻¹ * (γ * qh ^ 2)⁻¹ ^ 2 * (qh ^ 2) ^ (2 - a - b) =
        x⁻¹ * γ⁻¹ ^ 2 * (qh ^ 2) ^ (2 - (a + 1) - (b + 1))) :=
    fun a b => ⟨by
      rw [mul_pow, mul_assoc x⁻¹, mul_assoc (γ ^ 2), ← zpow_natCast (qh ^ 2) 2, ← zpow_add₀ hq0,
        ← mul_assoc]; congr 2; ring,
    by
      rw [mul_inv, mul_pow, mul_assoc x⁻¹, mul_assoc (γ⁻¹ ^ 2), inv_pow (qh ^ 2),
        ← zpow_natCast (qh ^ 2) 2, ← zpow_neg, ← zpow_add₀ hq0, ← mul_assoc]; congr 2; ring⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [vGammaV_def, hNinv, (harg (m - 1) m').1, (harg (m - 1) m').2,
      show m - 1 + 1 = m by ring, show 2 + (m - 1) - m' = 2 + m - (m' + 1) by ring,
      show 2 - (m - 1) + m' = 2 - m + (m' + 1) by ring]
    have h1 : (-ε) ^ (m - 1) = (-ε) ^ m * (-ε) := by rw [zpow_sub_one₀ hne, neg_eps_inv hε]
    have h2 : ε ^ (m' + 1) = ε ^ m' * ε := zpow_add_one₀ hε0 m'
    have h3 : qh ^ 2 * qh ^ ((m - 1) ^ 2 + m' ^ 2) * (qh ^ 2) ^ (m - 1 + m') =
        qh ^ (m ^ 2 + (m' + 1) ^ 2) := by
      rw [← zpow_natCast qh 2, ← zpow_mul, ← zpow_add₀ hqh0, ← zpow_add₀ hqh0]; congr 1; ring
    have h4 : γ ^ 2 * γ ^ (m - 1 + m') = γ ^ (m + (m' + 1)) := by
      rw [← zpow_natCast γ 2, ← zpow_add₀ hγ0]; congr 1; ring
    rw [h1, h2, mul_zpow]
    linear_combination (normVGamma qh γ)⁻¹ * (-ε) ^ m * ε ^ m' * ε *
      (qPochhammerInf (x⁻¹ * γ ^ 2 * (qh ^ 2) ^ (2 + m + (m' + 1))) ((qh ^ 2) ^ 2) *
        qPochhammerInf (x⁻¹ * γ⁻¹ ^ 2 * (qh ^ 2) ^ (2 - m - (m' + 1))) ((qh ^ 2) ^ 2) *
        qPochhammerInf (x⁻¹ * (qh ^ 2) ^ (2 + m - (m' + 1))) ((qh ^ 2) ^ 2) *
        qPochhammerInf (x⁻¹ * (qh ^ 2) ^ (2 - m + (m' + 1))) ((qh ^ 2) ^ 2) /
        qPochhammerInf ((qh ^ 2) ^ 2 / x ^ 2) ((qh ^ 2) ^ 2)) *
      (γ ^ (m + (m' + 1)) * h3.symm + qh ^ 2 * qh ^ ((m - 1) ^ 2 + m' ^ 2) *
        (qh ^ 2) ^ (m - 1 + m') * h4.symm)
  · simp only [vGammaV_def, hNinv, (harg m (m' - 1)).1, (harg m (m' - 1)).2,
      show m' - 1 + 1 = m' by ring, show 2 + m - (m' - 1) = 2 + (m + 1) - m' by ring,
      show 2 - m + (m' - 1) = 2 - (m + 1) + m' by ring]
    have h1 : (-ε) ^ (m + 1) = (-ε) ^ m * (-ε) := zpow_add_one₀ hne m
    have h2 : ε ^ (m' - 1) = ε ^ m' * ε := by rw [zpow_sub_one₀ hε0, hεinv]
    have h3 : qh ^ 2 * qh ^ (m ^ 2 + (m' - 1) ^ 2) * (qh ^ 2) ^ (m + (m' - 1)) =
        qh ^ ((m + 1) ^ 2 + m' ^ 2) := by
      rw [← zpow_natCast qh 2, ← zpow_mul, ← zpow_add₀ hqh0, ← zpow_add₀ hqh0]; congr 1; ring
    have h4 : γ ^ 2 * γ ^ (m + (m' - 1)) = γ ^ (m + 1 + m') := by
      rw [← zpow_natCast γ 2, ← zpow_add₀ hγ0]; congr 1; ring
    rw [h1, h2, mul_zpow]
    linear_combination -(normVGamma qh γ)⁻¹ * (-ε) ^ m * ε ^ m' * ε *
      (qPochhammerInf (x⁻¹ * γ ^ 2 * (qh ^ 2) ^ (2 + (m + 1) + m')) ((qh ^ 2) ^ 2) *
        qPochhammerInf (x⁻¹ * γ⁻¹ ^ 2 * (qh ^ 2) ^ (2 - (m + 1) - m')) ((qh ^ 2) ^ 2) *
        qPochhammerInf (x⁻¹ * (qh ^ 2) ^ (2 + (m + 1) - m')) ((qh ^ 2) ^ 2) *
        qPochhammerInf (x⁻¹ * (qh ^ 2) ^ (2 - (m + 1) + m')) ((qh ^ 2) ^ 2) /
        qPochhammerInf ((qh ^ 2) ^ 2 / x ^ 2) ((qh ^ 2) ^ 2)) *
      (γ ^ (m + 1 + m') * h3.symm + qh ^ 2 * qh ^ (m ^ 2 + (m' - 1) ^ 2) *
        (qh ^ 2) ^ (m + (m' - 1)) * h4.symm)
  · simp only [vGammaV_def, hNinv, (harg (m - 1) (m' - 1)).1, (harg (m - 1) (m' - 1)).2,
      show m - 1 + 1 = m by ring, show m' - 1 + 1 = m' by ring,
      show 2 + (m - 1) - (m' - 1) = 2 + m - m' by ring,
      show 2 - (m - 1) + (m' - 1) = 2 - m + m' by ring]
    have h1 : (-ε) ^ (m - 1) * ε ^ (m' - 1) = -((-ε) ^ m * ε ^ m') := by
      rw [zpow_sub_one₀ hne, neg_eps_inv hε, zpow_sub_one₀ hε0, hεinv]
      linear_combination -((-ε) ^ m * ε ^ m') * hε
    have h3 : qh ^ 2 * qh ^ ((m - 1) ^ 2 + (m' - 1) ^ 2) * (qh ^ 2) ^ (m - 1 + (m' - 1)) =
        qh ^ (m ^ 2 + m' ^ 2) := by
      rw [← zpow_natCast qh 2, ← zpow_mul, ← zpow_add₀ hqh0, ← zpow_add₀ hqh0]; congr 1; ring
    have h4 : γ ^ 2 * γ ^ (m - 1 + (m' - 1)) = γ ^ (m + m') := by
      rw [← zpow_natCast γ 2, ← zpow_add₀ hγ0]; congr 1; ring
    rw [mul_zpow]
    calc _ = (normVGamma qh γ)⁻¹ * (-((-ε) ^ (m - 1) * ε ^ (m' - 1))) *
          (qh ^ 2 * qh ^ ((m - 1) ^ 2 + (m' - 1) ^ 2) * (qh ^ 2) ^ (m - 1 + (m' - 1))) *
          (γ ^ 2 * γ ^ (m - 1 + (m' - 1))) *
          (qPochhammerInf (x⁻¹ * γ ^ 2 * (qh ^ 2) ^ (2 + m + m')) ((qh ^ 2) ^ 2) *
            qPochhammerInf (x⁻¹ * γ⁻¹ ^ 2 * (qh ^ 2) ^ (2 - m - m')) ((qh ^ 2) ^ 2) *
            qPochhammerInf (x⁻¹ * (qh ^ 2) ^ (2 + m - m')) ((qh ^ 2) ^ 2) *
            qPochhammerInf (x⁻¹ * (qh ^ 2) ^ (2 - m + m')) ((qh ^ 2) ^ 2) /
            qPochhammerInf ((qh ^ 2) ^ 2 / x ^ 2) ((qh ^ 2) ^ 2)) := by ring
      _ = _ := by rw [h1, neg_neg, h3, h4]; ring

end Section53

end Papers.arxiv_2508_12537
