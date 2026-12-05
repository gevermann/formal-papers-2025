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
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fock Space Clebsch–Gordan Coefficients and Orthogonality (Section 4.3)

Formalization of Section 4.3 (Clebsch–Gordan coefficients `FKG`, vacuum equations `vac1`,
ladder actions `fep`/`fem`, radial double-sum `AFnorm`, diagonal inner product, and
circle-integral orthogonality `FKGn`) of Sergey Sergeev, *On algebraic structures underlying
the rational Kashiwara-Miwa-type models* (`arXiv:2508.12537v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2508_12537

open Complex TauCeti QCalculus Filter Topology

private lemma norm_sq_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; nlinarith [norm_nonneg q]

private lemma qPochhammer_q4_ne_zero {qh : ℂ} (hqh : ‖qh‖ < 1) (n : ℕ) :
    qPochhammer ((qh ^ 2) ^ 2) ((qh ^ 2) ^ 2) n ≠ 0 := by
  rw [← fockSqrtPoch_sq]; exact pow_ne_zero 2 (fockSqrtPoch_ne_zero (norm_sq_lt_one hqh) n)

private lemma summable_int_q_quad {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (k : ℤ) :
    Summable (fun m : ℤ => r ^ (m * m) * r ^ (k * m)) := by
  by_cases hr' : r = 0
  · subst hr'; exact summable_of_ne_finset_zero (s := {0}) fun m hm => by
      rw [zero_zpow _ (mul_ne_zero (by simpa using hm) (by simpa using hm)), zero_mul]
  · have hpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr')
    refine (QCalculus.summable_norm_jacobi_triple_product (q := r ^ 2) (z := r ^ (k + 1))
      (by rw [Real.norm_of_nonneg (sq_nonneg r)]; nlinarith) (zpow_ne_zero _ hpos.ne')).congr
      fun m => ?_
    rw [norm_mul, norm_mul, norm_zpow, norm_zpow, norm_zpow, norm_neg, norm_one, one_zpow,
      one_mul, Real.norm_of_nonneg (sq_nonneg r), Real.norm_of_nonneg (zpow_nonneg hr0 _),
      ← zpow_natCast r 2, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hpos.ne', ← zpow_add₀ hpos.ne']
    congr 1; have hdvd : (2 : ℤ) ∣ m * (m - 1) := by
      rcases Int.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨j * (j + j - 1), by ring⟩
      · exact ⟨(2 * j + 1) * j, by ring⟩
    push_cast; linear_combination Int.mul_ediv_cancel' hdvd

private lemma qPochhammer_lb {Q : ℂ} (hQ : ‖Q‖ < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, δ ≤ ‖qPochhammer Q Q n‖ := by
  have hinf : 0 < ‖qPochhammerInf Q Q‖ :=
    norm_pos_iff.mpr (qPochhammerInf_ne_zero_of_norm_lt_one hQ hQ)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((TauCeti.tendsto_qPochhammer hQ Q).norm.eventually (lt_mem_nhds (half_lt_self hinf)))
  let S : Finset ℝ := insert (‖qPochhammerInf Q Q‖ / 2)
    ((Finset.range N).image fun m => ‖qPochhammer Q Q m‖)
  refine ⟨S.min' (Finset.insert_nonempty _ _),
    (Finset.lt_min'_iff S _).mpr fun y hy => ?_, fun m => ?_⟩
  · rcases Finset.mem_insert.mp hy with rfl | hy'; · positivity
    rcases Finset.mem_image.mp hy' with ⟨m, _, rfl⟩
    exact norm_pos_iff.mpr (qPochhammer_ne_zero_iff.mpr fun k _ h => by
      have hn : ‖Q * Q ^ k‖ < 1 := by
        rw [norm_mul, norm_pow]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
          (pow_le_one₀ (norm_nonneg _) hQ.le) (norm_nonneg _)) (by simpa using hQ)
      rw [h, norm_one] at hn; exact lt_irrefl 1 hn)
  · by_cases hm : m < N
    · exact Finset.min'_le S _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hm)))
    · exact le_trans (Finset.min'_le S _ (Finset.mem_insert_self _ _)) (hN m (not_lt.mp hm)).le

/-! ### Section 4.3: Clebsch–Gordan Coefficients (`FKG`), Ladder Equations, and `FKGn` -/

/-- Clebsch–Gordan ket coefficient $\langle a, b |\!| \omega, c \rangle$ (`FKG`). -/
noncomputable def fockCGKet (qh lam₁ lam₂ ω₁ ω₂ ω : ℂ) (a b c : ℕ) : ℂ :=
  (lam₁⁻¹ * (ω / ω₂)) ^ a * (lam₂⁻¹ * (ω₁ / ω)) ^ b * (-(qh ^ 2) * (ω₂ / ω₁)) ^ c *
    fockBrace qh a b c /
      (fockSqrtPoch (qh ^ 2) a * fockSqrtPoch (qh ^ 2) b * fockSqrtPoch (qh ^ 2) c)

theorem fockCGKet_def (qh lam₁ lam₂ ω₁ ω₂ ω : ℂ) (a b c : ℕ) :
    fockCGKet qh lam₁ lam₂ ω₁ ω₂ ω a b c =
      (lam₁⁻¹ * (ω / ω₂)) ^ a * (lam₂⁻¹ * (ω₁ / ω)) ^ b * (-(qh ^ 2) * (ω₂ / ω₁)) ^ c *
        fockBrace qh a b c /
          (fockSqrtPoch (qh ^ 2) a * fockSqrtPoch (qh ^ 2) b * fockSqrtPoch (qh ^ 2) c) := by rfl

/-- Dual Clebsch–Gordan bra coefficient $\langle \omega, c |\!| a, b \rangle$ (`FKG`). -/
noncomputable def fockCGBra (qh lam₁ lam₂ ω₁ ω₂ ω : ℂ) (c a b : ℕ) : ℂ :=
  (lam₁⁻¹ * (ω / ω₂))⁻¹ ^ a * (lam₂⁻¹ * (ω₁ / ω))⁻¹ ^ b * (-(qh ^ 2) * (ω₁ / ω₂)) ^ c *
    fockBrace qh a b c /
      (fockSqrtPoch (qh ^ 2) a * fockSqrtPoch (qh ^ 2) b * fockSqrtPoch (qh ^ 2) c)

theorem fockCGBra_def (qh lam₁ lam₂ ω₁ ω₂ ω : ℂ) (c a b : ℕ) :
    fockCGBra qh lam₁ lam₂ ω₁ ω₂ ω c a b =
      (lam₁⁻¹ * (ω / ω₂))⁻¹ ^ a * (lam₂⁻¹ * (ω₁ / ω))⁻¹ ^ b * (-(qh ^ 2) * (ω₁ / ω₂)) ^ c *
        fockBrace qh a b c /
          (fockSqrtPoch (qh ^ 2) a * fockSqrtPoch (qh ^ 2) b * fockSqrtPoch (qh ^ 2) c) := by rfl

theorem fockCGKet_vac {qh lam₁ lam₂ ω₁ ω₂ ω : ℂ} (hqh : ‖qh‖ < 1) (a b : ℕ) :
    fockCGKet qh lam₁ lam₂ ω₁ ω₂ ω a b 0 =
      (lam₁⁻¹ * (ω / ω₂)) ^ a * (lam₂⁻¹ * (ω₁ / ω)) ^ b * (qh ^ 2) ^ (a * b) /
        (fockSqrtPoch (qh ^ 2) a * fockSqrtPoch (qh ^ 2) b) := by
  rw [fockCGKet_def, fockBrace_zero_right hqh, fockSqrtPoch_zero]; ring

private lemma sqrt_one_sub_mul_self {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    ((1 - q ^ (2 * n + 2)) ^ (1 / 2 : ℂ)) ^ 2 = 1 - q ^ (2 * n + 2) := by
  have h1 := fockSqrtPoch_sq q (n + 1); rw [fockSqrtPoch_succ, mul_pow, fockSqrtPoch_sq,
    qPochhammer_succ, ← pow_succ', ← pow_mul] at h1
  have hne : qPochhammer (q ^ 2) (q ^ 2) n ≠ 0 := by
    rw [← fockSqrtPoch_sq]; exact pow_ne_zero 2 (fockSqrtPoch_ne_zero hq n)
  exact mul_left_cancel₀ hne (by convert h1 using 2)

/-- Left co-product actions $\Delta(\mathcal{E}^-)$, $\Delta(\mathcal{K})$, $\Delta(\mathcal{E}^+)$
on occupation-number wavefunctions $\psi(a, b) = \langle a, b | \psi \rangle$. -/
noncomputable def fockCoprodEmLeft (qh lam₁ lam₂ ω₁ ω₂ : ℂ) (ψ : ℕ → ℕ → ℂ) (a b : ℕ) : ℂ :=
  lam₁ * lam₂ * (1 - (qh ^ 2) ^ (2 * a + 2)) ^ (1 / 2 : ℂ) *
      (1 - (qh ^ 2) ^ (2 * b + 2)) ^ (1 / 2 : ℂ) * ψ (a + 1) (b + 1) -
    (ω₁ * qh * (qh ^ 2) ^ a) * (ω₂⁻¹ * qh * (qh ^ 2) ^ b) * ψ a b

theorem fockCoprodEmLeft_def (qh lam₁ lam₂ ω₁ ω₂ : ℂ) (ψ : ℕ → ℕ → ℂ) (a b : ℕ) :
    fockCoprodEmLeft qh lam₁ lam₂ ω₁ ω₂ ψ a b =
      lam₁ * lam₂ * (1 - (qh ^ 2) ^ (2 * a + 2)) ^ (1 / 2 : ℂ) *
          (1 - (qh ^ 2) ^ (2 * b + 2)) ^ (1 / 2 : ℂ) * ψ (a + 1) (b + 1) -
        (ω₁ * qh * (qh ^ 2) ^ a) * (ω₂⁻¹ * qh * (qh ^ 2) ^ b) * ψ a b := by rfl

/-- Left co-product action of $\Delta(\mathcal{K})$ on Fock tensor wavefunctions $\psi(a, b)$. -/
noncomputable def fockCoprodKLeft (qh lam₁ lam₂ ω₁ ω₂ : ℂ) (ψ : ℕ → ℕ → ℂ) (a b : ℕ) : ℂ :=
  (ω₁ * qh * (qh ^ 2) ^ a) *
      (if b = 0 then 0 else lam₂⁻¹ * (1 - (qh ^ 2) ^ (2 * (b - 1) + 2)) ^ (1 / 2 : ℂ) *
        ψ a (b - 1)) +
    lam₁ * (1 - (qh ^ 2) ^ (2 * a + 2)) ^ (1 / 2 : ℂ) * (ω₂ * qh * (qh ^ 2) ^ b) * ψ (a + 1) b

theorem fockCoprodKLeft_def (qh lam₁ lam₂ ω₁ ω₂ : ℂ) (ψ : ℕ → ℕ → ℂ) (a b : ℕ) :
    fockCoprodKLeft qh lam₁ lam₂ ω₁ ω₂ ψ a b =
      (ω₁ * qh * (qh ^ 2) ^ a) *
          (if b = 0 then 0 else lam₂⁻¹ * (1 - (qh ^ 2) ^ (2 * (b - 1) + 2)) ^ (1 / 2 : ℂ) *
            ψ a (b - 1)) +
        lam₁ * (1 - (qh ^ 2) ^ (2 * a + 2)) ^ (1 / 2 : ℂ) * (ω₂ * qh * (qh ^ 2) ^ b) *
          ψ (a + 1) b := by rfl

/-- Left co-product action of $\Delta(\mathcal{E}_+)$ on Fock tensor wavefunctions $\psi(a, b)$. -/
noncomputable def fockCoprodEpLeft (qh lam₁ lam₂ ω₁ ω₂ : ℂ) (ψ : ℕ → ℕ → ℂ) (a b : ℕ) : ℂ :=
  (if a = 0 ∨ b = 0 then 0 else
    lam₁⁻¹ * lam₂⁻¹ * (1 - (qh ^ 2) ^ (2 * (a - 1) + 2)) ^ (1 / 2 : ℂ) *
      (1 - (qh ^ 2) ^ (2 * (b - 1) + 2)) ^ (1 / 2 : ℂ) * ψ (a - 1) (b - 1)) -
    (ω₁⁻¹ * qh * (qh ^ 2) ^ a) * (ω₂ * qh * (qh ^ 2) ^ b) * ψ a b

theorem fockCoprodEpLeft_def (qh lam₁ lam₂ ω₁ ω₂ : ℂ) (ψ : ℕ → ℕ → ℂ) (a b : ℕ) :
    fockCoprodEpLeft qh lam₁ lam₂ ω₁ ω₂ ψ a b =
      (if a = 0 ∨ b = 0 then 0 else
        lam₁⁻¹ * lam₂⁻¹ * (1 - (qh ^ 2) ^ (2 * (a - 1) + 2)) ^ (1 / 2 : ℂ) *
          (1 - (qh ^ 2) ^ (2 * (b - 1) + 2)) ^ (1 / 2 : ℂ) * ψ (a - 1) (b - 1)) -
        (ω₁⁻¹ * qh * (qh ^ 2) ^ a) * (ω₂ * qh * (qh ^ 2) ^ b) * ψ a b := by rfl

/-- Right co-product actions on dual wavefunctions
$\varphi(a, b) = \langle \varphi | a, b \rangle$. -/
noncomputable def fockCoprodEpRight (qh lam₁ lam₂ ω₁ ω₂ : ℂ) (φ : ℕ → ℕ → ℂ) (a b : ℕ) : ℂ :=
  lam₁⁻¹ * lam₂⁻¹ * (1 - (qh ^ 2) ^ (2 * a + 2)) ^ (1 / 2 : ℂ) *
      (1 - (qh ^ 2) ^ (2 * b + 2)) ^ (1 / 2 : ℂ) * φ (a + 1) (b + 1) -
    (ω₁⁻¹ * qh * (qh ^ 2) ^ a) * (ω₂ * qh * (qh ^ 2) ^ b) * φ a b

theorem fockCoprodEpRight_def (qh lam₁ lam₂ ω₁ ω₂ : ℂ) (φ : ℕ → ℕ → ℂ) (a b : ℕ) :
    fockCoprodEpRight qh lam₁ lam₂ ω₁ ω₂ φ a b =
      lam₁⁻¹ * lam₂⁻¹ * (1 - (qh ^ 2) ^ (2 * a + 2)) ^ (1 / 2 : ℂ) *
          (1 - (qh ^ 2) ^ (2 * b + 2)) ^ (1 / 2 : ℂ) * φ (a + 1) (b + 1) -
        (ω₁⁻¹ * qh * (qh ^ 2) ^ a) * (ω₂ * qh * (qh ^ 2) ^ b) * φ a b := by rfl

/-- Right co-product action of $\Delta(\mathcal{K})$ on dual wavefunctions $\varphi(a, b)$. -/
noncomputable def fockCoprodKRight (qh lam₁ lam₂ ω₁ ω₂ : ℂ) (φ : ℕ → ℕ → ℂ) (a b : ℕ) : ℂ :=
  (ω₁ * qh * (qh ^ 2) ^ a) * lam₂⁻¹ * (1 - (qh ^ 2) ^ (2 * b + 2)) ^ (1 / 2 : ℂ) * φ a (b + 1) +
    (if a = 0 then 0 else lam₁ * (1 - (qh ^ 2) ^ (2 * (a - 1) + 2)) ^ (1 / 2 : ℂ) *
      (ω₂ * qh * (qh ^ 2) ^ b) * φ (a - 1) b)

theorem fockCoprodKRight_def (qh lam₁ lam₂ ω₁ ω₂ : ℂ) (φ : ℕ → ℕ → ℂ) (a b : ℕ) :
    fockCoprodKRight qh lam₁ lam₂ ω₁ ω₂ φ a b =
      (ω₁ * qh * (qh ^ 2) ^ a) * lam₂⁻¹ * (1 - (qh ^ 2) ^ (2 * b + 2)) ^ (1 / 2 : ℂ) *
          φ a (b + 1) +
        (if a = 0 then 0 else lam₁ * (1 - (qh ^ 2) ^ (2 * (a - 1) + 2)) ^ (1 / 2 : ℂ) *
          (ω₂ * qh * (qh ^ 2) ^ b) * φ (a - 1) b) := by rfl

/-- Right co-product action of $\Delta(\mathcal{E}_-)$ on dual wavefunctions $\varphi(a, b)$. -/
noncomputable def fockCoprodEmRight (qh lam₁ lam₂ ω₁ ω₂ : ℂ) (φ : ℕ → ℕ → ℂ) (a b : ℕ) : ℂ :=
  (if a = 0 ∨ b = 0 then 0 else
    lam₁ * lam₂ * (1 - (qh ^ 2) ^ (2 * (a - 1) + 2)) ^ (1 / 2 : ℂ) *
      (1 - (qh ^ 2) ^ (2 * (b - 1) + 2)) ^ (1 / 2 : ℂ) * φ (a - 1) (b - 1)) -
    (ω₁ * qh * (qh ^ 2) ^ a) * (ω₂⁻¹ * qh * (qh ^ 2) ^ b) * φ a b

theorem fockCoprodEmRight_def (qh lam₁ lam₂ ω₁ ω₂ : ℂ) (φ : ℕ → ℕ → ℂ) (a b : ℕ) :
    fockCoprodEmRight qh lam₁ lam₂ ω₁ ω₂ φ a b =
      (if a = 0 ∨ b = 0 then 0 else
        lam₁ * lam₂ * (1 - (qh ^ 2) ^ (2 * (a - 1) + 2)) ^ (1 / 2 : ℂ) *
          (1 - (qh ^ 2) ^ (2 * (b - 1) + 2)) ^ (1 / 2 : ℂ) * φ (a - 1) (b - 1)) -
        (ω₁ * qh * (qh ^ 2) ^ a) * (ω₂⁻¹ * qh * (qh ^ 2) ^ b) * φ a b := by rfl

/-- Vacuum annihilation $\Delta(\mathcal{E}^-) |\!| \omega, 0 \rangle = 0$ (`vac1`). -/
theorem fockCGKet_vac_em {qh lam₁ lam₂ ω₁ ω₂ ω : ℂ} (hqh : ‖qh‖ < 1)
    (hl1 : lam₁ ≠ 0) (hl2 : lam₂ ≠ 0) (hω : ω ≠ 0) (hω2 : ω₂ ≠ 0) (a b : ℕ) :
    fockCoprodEmLeft qh lam₁ lam₂ ω₁ ω₂ (fun i j => fockCGKet qh lam₁ lam₂ ω₁ ω₂ ω i j 0) a b =
      0 := by
  set q := qh ^ 2; have hq : ‖q‖ < 1 := norm_sq_lt_one hqh
  dsimp only [fockCoprodEmLeft]; simp only [fockCGKet_vac hqh]
  change lam₁ * lam₂ * (1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ) * (1 - q ^ (2 * b + 2)) ^ (1 / 2 : ℂ) *
      ((lam₁⁻¹ * (ω / ω₂)) ^ (a + 1) * (lam₂⁻¹ * (ω₁ / ω)) ^ (b + 1) * q ^ ((a + 1) * (b + 1)) /
        (fockSqrtPoch q (a + 1) * fockSqrtPoch q (b + 1))) -
    (ω₁ * qh * q ^ a) * (ω₂⁻¹ * qh * q ^ b) *
      ((lam₁⁻¹ * (ω / ω₂)) ^ a * (lam₂⁻¹ * (ω₁ / ω)) ^ b * q ^ (a * b) /
        (fockSqrtPoch q a * fockSqrtPoch q b)) = 0
  rw [fockSqrtPoch_succ q a, fockSqrtPoch_succ q b, pow_succ _ a, pow_succ _ b]
  have h1 : (1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ) ≠ 0 := by
    have := fockSqrtPoch_ne_zero hq (a + 1); rw [fockSqrtPoch_succ] at this
    exact right_ne_zero_of_mul this
  have h2 : (1 - q ^ (2 * b + 2)) ^ (1 / 2 : ℂ) ≠ 0 := by
    have := fockSqrtPoch_ne_zero hq (b + 1); rw [fockSqrtPoch_succ] at this
    exact right_ne_zero_of_mul this
  have hp : q ^ ((a + 1) * (b + 1)) = q ^ (a * b) * q ^ a * q ^ b * q := by
    rw [← pow_add, ← pow_add, ← pow_succ]; congr 1; ring
  rw [hp]; field_simp [fockSqrtPoch_ne_zero hq a, fockSqrtPoch_ne_zero hq b, h1, h2, hl1, hl2, hω,
    hω2]; rw [show q = qh ^ 2 from rfl]; ring

/-- Vacuum eigenvalue equation $\Delta(\mathcal{K}) |\!| \omega, 0 \rangle = \omega q^{1/2}
|\!| \omega, 0 \rangle$ (`vac1`). -/
theorem fockCGKet_vac_k {qh lam₁ lam₂ ω₁ ω₂ ω : ℂ} (hqh : ‖qh‖ < 1)
    (hl1 : lam₁ ≠ 0) (hl2 : lam₂ ≠ 0) (hω : ω ≠ 0) (hω1 : ω₁ ≠ 0) (hω2 : ω₂ ≠ 0) (a b : ℕ) :
    fockCoprodKLeft qh lam₁ lam₂ ω₁ ω₂ (fun i j => fockCGKet qh lam₁ lam₂ ω₁ ω₂ ω i j 0) a b =
      ω * qh * fockCGKet qh lam₁ lam₂ ω₁ ω₂ ω a b 0 := by
  set q := qh ^ 2; have hq : ‖q‖ < 1 := norm_sq_lt_one hqh
  dsimp only [fockCoprodKLeft]
  have h1 : (1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ) ≠ 0 := by
    have := fockSqrtPoch_ne_zero hq (a + 1); rw [fockSqrtPoch_succ] at this
    exact right_ne_zero_of_mul this
  rcases b with _ | b'
  · simp only [↓reduceIte, mul_zero, zero_add, fockCGKet_vac hqh, fockSqrtPoch_succ,
      fockSqrtPoch_zero, pow_succ, pow_zero, mul_one]
    change lam₁ * (1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ) * (ω₂ * qh) *
        ((lam₁⁻¹ * (ω / ω₂)) ^ a * (lam₁⁻¹ * (ω / ω₂)) /
          (fockSqrtPoch q a * (1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ))) =
      ω * qh * ((lam₁⁻¹ * (ω / ω₂)) ^ a / fockSqrtPoch q a)
    field_simp [fockSqrtPoch_ne_zero hq a, h1, hl1, hω2]
  · change ω₁ * qh * q ^ a * (lam₂⁻¹ * (1 - q ^ (2 * b' + 2)) ^ (1 / 2 : ℂ) *
        fockCGKet qh lam₁ lam₂ ω₁ ω₂ ω a b' 0) +
      lam₁ * (1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ) * (ω₂ * qh * q ^ (b' + 1)) *
        fockCGKet qh lam₁ lam₂ ω₁ ω₂ ω (a + 1) (b' + 1) 0 =
      ω * qh * fockCGKet qh lam₁ lam₂ ω₁ ω₂ ω a (b' + 1) 0
    simp only [fockCGKet_vac hqh]
    rw [show qh ^ 2 = q from rfl, fockSqrtPoch_succ q a, fockSqrtPoch_succ q b',
      pow_succ (lam₁⁻¹ * (ω / ω₂)) a, pow_succ (lam₂⁻¹ * (ω₁ / ω)) b', pow_succ q b']
    have hsq := sqrt_one_sub_mul_self hq b'
    have h2 : (1 - q ^ (2 * b' + 2)) ^ (1 / 2 : ℂ) ≠ 0 := by
      have := fockSqrtPoch_ne_zero hq (b' + 1); rw [fockSqrtPoch_succ] at this
      exact right_ne_zero_of_mul this
    have hp1 : q ^ (a * (b' + 1)) = q ^ (a * b') * q ^ a := by rw [mul_add, mul_one, pow_add]
    have hp2 : q ^ ((a + 1) * (b' + 1)) = q ^ (a * b') * q ^ a * (q ^ b' * q) := by
      rw [← pow_succ q b', ← pow_add, ← pow_add, show (a + 1) * (b' + 1) = a * b' + a + (b' + 1) by
        ring]
    have hp3 : q ^ (2 * b' + 2) = (q ^ b' * q) ^ 2 := by
      rw [mul_pow, ← pow_mul q b' 2, ← pow_add]; congr 1; ring
    rw [hp1, hp2]
    set s2 := (1 - q ^ (2 * b' + 2)) ^ (1 / 2 : ℂ)
    set u := (lam₁⁻¹ * (ω / ω₂)) ^ a * (lam₂⁻¹ * (ω₁ / ω)) ^ b' * q ^ (a * b')
    have hL1 : ω₁ * qh * q ^ a * (lam₂⁻¹ * s2 * (u / (fockSqrtPoch q a * fockSqrtPoch q b'))) =
        ω * qh * (lam₂⁻¹ * (ω₁ / ω)) * (s2 ^ 2 * q ^ a * u) /
          (fockSqrtPoch q a * (fockSqrtPoch q b' * s2)) := by
      field_simp [fockSqrtPoch_ne_zero hq a, fockSqrtPoch_ne_zero hq b', h2, hl2, hω]
    have hL2 : lam₁ * (1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ) * (ω₂ * qh * (q ^ b' * q)) *
          ((lam₁⁻¹ * (ω / ω₂)) ^ a * (lam₁⁻¹ * (ω / ω₂)) *
            ((lam₂⁻¹ * (ω₁ / ω)) ^ b' * (lam₂⁻¹ * (ω₁ / ω))) *
            (q ^ (a * b') * q ^ a * (q ^ b' * q)) /
            (fockSqrtPoch q a * (1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ) *
              (fockSqrtPoch q b' * s2))) =
        ω * qh * (lam₂⁻¹ * (ω₁ / ω)) * ((q ^ b' * q) ^ 2 * q ^ a * u) /
          (fockSqrtPoch q a * (fockSqrtPoch q b' * s2)) := by
      dsimp only [u]
      field_simp [fockSqrtPoch_ne_zero hq a, fockSqrtPoch_ne_zero hq b', h1, h2, hl1, hl2, hω, hω2]
    have hR : ω * qh * ((lam₁⁻¹ * (ω / ω₂)) ^ a *
          ((lam₂⁻¹ * (ω₁ / ω)) ^ b' * (lam₂⁻¹ * (ω₁ / ω))) * (q ^ (a * b') * q ^ a) /
          (fockSqrtPoch q a * (fockSqrtPoch q b' * s2))) =
        ω * qh * (lam₂⁻¹ * (ω₁ / ω)) * (1 * q ^ a * u) /
          (fockSqrtPoch q a * (fockSqrtPoch q b' * s2)) := by dsimp only [u]; ring
    rw [hL1, hL2, hR, ← add_div]
    congr 1; linear_combination ω * qh * (lam₂⁻¹ * (ω₁ / ω)) * q ^ a * u *
      (hsq - congrArg (1 - ·) hp3)

/-- Ladder raising action $\Delta(\mathcal{E}^+) |\!| \omega, c \rangle =
\sqrt{1 - q^{2c+2}} |\!| \omega, c+1 \rangle$ (`fep`). -/
theorem fockCGKet_fep {qh lam₁ lam₂ ω₁ ω₂ ω : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0)
    (hl1 : lam₁ ≠ 0) (hl2 : lam₂ ≠ 0) (hω : ω ≠ 0) (hω1 : ω₁ ≠ 0) (hω2 : ω₂ ≠ 0) (a b c : ℕ) :
    fockCoprodEpLeft qh lam₁ lam₂ ω₁ ω₂ (fun i j => fockCGKet qh lam₁ lam₂ ω₁ ω₂ ω i j c) a b =
      (1 - (qh ^ 2) ^ (2 * c + 2)) ^ (1 / 2 : ℂ) * fockCGKet qh lam₁ lam₂ ω₁ ω₂ ω a b (c + 1) := by
  set q := qh ^ 2; have hq : ‖q‖ < 1 := norm_sq_lt_one hqh; have hq0 : q ≠ 0 := pow_ne_zero 2 hqh0
  dsimp only [fockCoprodEpLeft]
  rw [fockCGKet_def, fockCGKet_def, fockCGKet_def, fockBrace_rec hqh hqh0,
    fockSqrtPoch_succ _ c, pow_succ _ c]
  have hc : (1 - q ^ (2 * c + 2)) ^ (1 / 2 : ℂ) ≠ 0 := by
    have := fockSqrtPoch_ne_zero hq (c + 1); rw [fockSqrtPoch_succ] at this
    exact right_ne_zero_of_mul this
  split_ifs with hab
  · simp only [zero_sub, sub_zero]; rw [pow_add (qh ^ 2) a b]
    change -(ω₁⁻¹ * qh * q ^ a * (ω₂ * qh * q ^ b) *
        ((lam₁⁻¹ * (ω / ω₂)) ^ a * (lam₂⁻¹ * (ω₁ / ω)) ^ b * (-q * (ω₂ / ω₁)) ^ c *
          fockBrace qh a b c / (fockSqrtPoch q a * fockSqrtPoch q b * fockSqrtPoch q c))) =
      (1 - q ^ (2 * c + 2)) ^ (1 / 2 : ℂ) *
        ((lam₁⁻¹ * (ω / ω₂)) ^ a * (lam₂⁻¹ * (ω₁ / ω)) ^ b *
          ((-q * (ω₂ / ω₁)) ^ c * (-q * (ω₂ / ω₁))) *
          (q ^ a * q ^ b * fockBrace qh a b c) /
          (fockSqrtPoch q a * fockSqrtPoch q b *
            (fockSqrtPoch q c * (1 - q ^ (2 * c + 2)) ^ (1 / 2 : ℂ))))
    field_simp [fockSqrtPoch_ne_zero hq a, fockSqrtPoch_ne_zero hq b, fockSqrtPoch_ne_zero hq c,
      hc, hω1]; rfl
  · push Not at hab; obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hab.1
    obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hab.2
    simp only [Nat.succ_sub_one, fockSqrtPoch_succ _ a', fockSqrtPoch_succ _ b',
      pow_succ (lam₁⁻¹ * (ω / ω₂)) a', pow_succ (lam₂⁻¹ * (ω₁ / ω)) b']
    rw [pow_add (qh ^ 2) a'.succ b'.succ, show 2 * a'.succ = 2 * a' + 2 by omega,
      show 2 * b'.succ = 2 * b' + 2 by omega]
    set sa := (1 - q ^ (2 * a' + 2)) ^ (1 / 2 : ℂ)
    set sb := (1 - q ^ (2 * b' + 2)) ^ (1 / 2 : ℂ)
    have ha : sa ^ 2 = 1 - q ^ (2 * a' + 2) := sqrt_one_sub_mul_self hq a'
    have hb : sb ^ 2 = 1 - q ^ (2 * b' + 2) := sqrt_one_sub_mul_self hq b'
    have ha' : sa ≠ 0 := by
      have := fockSqrtPoch_ne_zero hq (a' + 1); rw [fockSqrtPoch_succ] at this
      exact right_ne_zero_of_mul this
    have hb' : sb ≠ 0 := by
      have := fockSqrtPoch_ne_zero hq (b' + 1); rw [fockSqrtPoch_succ] at this
      exact right_ne_zero_of_mul this
    change lam₁⁻¹ * lam₂⁻¹ * sa * sb *
        ((lam₁⁻¹ * (ω / ω₂)) ^ a' * (lam₂⁻¹ * (ω₁ / ω)) ^ b' * (-q * (ω₂ / ω₁)) ^ c *
          fockBrace qh a' b' c / (fockSqrtPoch q a' * fockSqrtPoch q b' * fockSqrtPoch q c)) -
      ω₁⁻¹ * qh * q ^ a'.succ * (ω₂ * qh * q ^ b'.succ) *
        ((lam₁⁻¹ * (ω / ω₂)) ^ a' * (lam₁⁻¹ * (ω / ω₂)) *
          ((lam₂⁻¹ * (ω₁ / ω)) ^ b' * (lam₂⁻¹ * (ω₁ / ω))) * (-q * (ω₂ / ω₁)) ^ c *
          fockBrace qh a'.succ b'.succ c /
          (fockSqrtPoch q a' * sa * (fockSqrtPoch q b' * sb) * fockSqrtPoch q c)) =
      (1 - q ^ (2 * c + 2)) ^ (1 / 2 : ℂ) *
        ((lam₁⁻¹ * (ω / ω₂)) ^ a' * (lam₁⁻¹ * (ω / ω₂)) *
          ((lam₂⁻¹ * (ω₁ / ω)) ^ b' * (lam₂⁻¹ * (ω₁ / ω))) *
          ((-q * (ω₂ / ω₁)) ^ c * (-q * (ω₂ / ω₁))) *
          (q ^ a'.succ * q ^ b'.succ * fockBrace qh a'.succ b'.succ c -
            q⁻¹ * (1 - q ^ (2 * a' + 2)) * (1 - q ^ (2 * b' + 2)) * fockBrace qh a' b' c) /
          (fockSqrtPoch q a' * sa * (fockSqrtPoch q b' * sb) *
            (fockSqrtPoch q c * (1 - q ^ (2 * c + 2)) ^ (1 / 2 : ℂ))))
    rw [← ha, ← hb]
    field_simp [fockSqrtPoch_ne_zero hq a', fockSqrtPoch_ne_zero hq b', fockSqrtPoch_ne_zero hq c,
      ha', hb', hc, hl1, hl2, hω, hω1, hω2, hq0]
    rw [show q = qh ^ 2 from rfl]; ring

/-- Dual vacuum annihilation $\langle \omega, 0 |\!| \Delta(\mathcal{E}^+) = 0$ (`fem`). -/
theorem fockCGBra_vac_ep {qh lam₁ lam₂ ω₁ ω₂ ω : ℂ} (hqh : ‖qh‖ < 1)
    (hl1 : lam₁ ≠ 0) (hl2 : lam₂ ≠ 0) (hω : ω ≠ 0) (hω1 : ω₁ ≠ 0) (a b : ℕ) :
    fockCoprodEpRight qh lam₁ lam₂ ω₁ ω₂ (fun i j => fockCGBra qh lam₁ lam₂ ω₁ ω₂ ω 0 i j) a b =
      0 := by
  set q := qh ^ 2; have hq : ‖q‖ < 1 := norm_sq_lt_one hqh
  dsimp only [fockCoprodEpRight]
  rw [fockCGBra_def, fockCGBra_def, fockBrace_zero_right hqh, fockBrace_zero_right hqh]
  change lam₁⁻¹ * lam₂⁻¹ * (1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ) *
      (1 - q ^ (2 * b + 2)) ^ (1 / 2 : ℂ) *
      ((lam₁⁻¹ * (ω / ω₂))⁻¹ ^ (a + 1) * (lam₂⁻¹ * (ω₁ / ω))⁻¹ ^ (b + 1) * (-q * (ω₁ / ω₂)) ^ 0 *
        q ^ ((a + 1) * (b + 1)) / (fockSqrtPoch q (a + 1) * fockSqrtPoch q (b + 1) *
          fockSqrtPoch q 0)) -
    (ω₁⁻¹ * qh * q ^ a) * (ω₂ * qh * q ^ b) *
      ((lam₁⁻¹ * (ω / ω₂))⁻¹ ^ a * (lam₂⁻¹ * (ω₁ / ω))⁻¹ ^ b * (-q * (ω₁ / ω₂)) ^ 0 *
        q ^ (a * b) / (fockSqrtPoch q a * fockSqrtPoch q b * fockSqrtPoch q 0)) = 0
  rw [fockSqrtPoch_zero, fockSqrtPoch_succ q a, fockSqrtPoch_succ q b, pow_succ _ a, pow_succ _ b]
  simp only [pow_zero, mul_one]
  have h1 : (1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ) ≠ 0 := by
    have := fockSqrtPoch_ne_zero hq (a + 1); rw [fockSqrtPoch_succ] at this
    exact right_ne_zero_of_mul this
  have h2 : (1 - q ^ (2 * b + 2)) ^ (1 / 2 : ℂ) ≠ 0 := by
    have := fockSqrtPoch_ne_zero hq (b + 1); rw [fockSqrtPoch_succ] at this
    exact right_ne_zero_of_mul this
  have hp : q ^ ((a + 1) * (b + 1)) = q ^ (a * b) * q ^ a * q ^ b * q := by
    rw [← pow_add, ← pow_add, ← pow_succ]; congr 1; ring
  rw [hp]; field_simp [fockSqrtPoch_ne_zero hq a, fockSqrtPoch_ne_zero hq b, h1, h2, hl1, hl2, hω,
    hω1]; rw [show q = qh ^ 2 from rfl]; ring

/-- Dual vacuum eigenvalue equation $\langle \omega, 0 |\!| \Delta(\mathcal{K}) =
\omega q^{1/2} \langle \omega, 0 |\!|$ (`fem`). -/
theorem fockCGBra_vac_k {qh lam₁ lam₂ ω₁ ω₂ ω : ℂ} (hqh : ‖qh‖ < 1)
    (hl1 : lam₁ ≠ 0) (hl2 : lam₂ ≠ 0) (hω : ω ≠ 0) (hω1 : ω₁ ≠ 0) (hω2 : ω₂ ≠ 0) (a b : ℕ) :
    fockCoprodKRight qh lam₁ lam₂ ω₁ ω₂ (fun i j => fockCGBra qh lam₁ lam₂ ω₁ ω₂ ω 0 i j) a b =
      ω * qh * fockCGBra qh lam₁ lam₂ ω₁ ω₂ ω 0 a b := by
  set q := qh ^ 2; have hq : ‖q‖ < 1 := norm_sq_lt_one hqh
  dsimp only [fockCoprodKRight]
  have h2 : (1 - q ^ (2 * b + 2)) ^ (1 / 2 : ℂ) ≠ 0 := by
    have := fockSqrtPoch_ne_zero hq (b + 1); rw [fockSqrtPoch_succ] at this
    exact right_ne_zero_of_mul this
  rcases a with _ | a'
  · change ω₁ * qh * q ^ 0 * lam₂⁻¹ * (1 - q ^ (2 * b + 2)) ^ (1 / 2 : ℂ) *
        fockCGBra qh lam₁ lam₂ ω₁ ω₂ ω 0 0 (b + 1) + 0 =
      ω * qh * fockCGBra qh lam₁ lam₂ ω₁ ω₂ ω 0 0 b
    rw [fockCGBra_def, fockCGBra_def, fockBrace_zero_right hqh, fockBrace_zero_right hqh]
    change ω₁ * qh * q ^ 0 * lam₂⁻¹ * (1 - q ^ (2 * b + 2)) ^ (1 / 2 : ℂ) *
        ((lam₁⁻¹ * (ω / ω₂))⁻¹ ^ 0 * (lam₂⁻¹ * (ω₁ / ω))⁻¹ ^ (b + 1) * (-(q) * (ω₁ / ω₂)) ^ 0 *
          q ^ (0 * (b + 1)) / (fockSqrtPoch q 0 * fockSqrtPoch q (b + 1) * fockSqrtPoch q 0)) + 0 =
      ω * qh * ((lam₁⁻¹ * (ω / ω₂))⁻¹ ^ 0 * (lam₂⁻¹ * (ω₁ / ω))⁻¹ ^ b * (-(q) * (ω₁ / ω₂)) ^ 0 *
        q ^ (0 * b) / (fockSqrtPoch q 0 * fockSqrtPoch q b * fockSqrtPoch q 0))
    rw [fockSqrtPoch_zero, fockSqrtPoch_succ q b, pow_succ _ b]
    simp only [zero_mul, pow_zero, one_mul, mul_one, add_zero]
    field_simp [fockSqrtPoch_ne_zero hq b, h2, hl2, hω1]
  · change ω₁ * qh * q ^ (a' + 1) * lam₂⁻¹ * (1 - q ^ (2 * b + 2)) ^ (1 / 2 : ℂ) *
        fockCGBra qh lam₁ lam₂ ω₁ ω₂ ω 0 (a' + 1) (b + 1) +
      lam₁ * (1 - q ^ (2 * a' + 2)) ^ (1 / 2 : ℂ) * (ω₂ * qh * q ^ b) *
        fockCGBra qh lam₁ lam₂ ω₁ ω₂ ω 0 a' b =
      ω * qh * fockCGBra qh lam₁ lam₂ ω₁ ω₂ ω 0 (a' + 1) b
    rw [fockCGBra_def, fockCGBra_def, fockCGBra_def,
      fockBrace_zero_right hqh, fockBrace_zero_right hqh, fockBrace_zero_right hqh]
    change ω₁ * qh * q ^ (a' + 1) * lam₂⁻¹ * (1 - q ^ (2 * b + 2)) ^ (1 / 2 : ℂ) *
        ((lam₁⁻¹ * (ω / ω₂))⁻¹ ^ (a' + 1) * (lam₂⁻¹ * (ω₁ / ω))⁻¹ ^ (b + 1) *
          (-q * (ω₁ / ω₂)) ^ 0 * q ^ ((a' + 1) * (b + 1)) /
          (fockSqrtPoch q (a' + 1) * fockSqrtPoch q (b + 1) * fockSqrtPoch q 0)) +
      lam₁ * (1 - q ^ (2 * a' + 2)) ^ (1 / 2 : ℂ) * (ω₂ * qh * q ^ b) *
        ((lam₁⁻¹ * (ω / ω₂))⁻¹ ^ a' * (lam₂⁻¹ * (ω₁ / ω))⁻¹ ^ b * (-q * (ω₁ / ω₂)) ^ 0 *
          q ^ (a' * b) / (fockSqrtPoch q a' * fockSqrtPoch q b * fockSqrtPoch q 0)) =
      ω * qh * ((lam₁⁻¹ * (ω / ω₂))⁻¹ ^ (a' + 1) * (lam₂⁻¹ * (ω₁ / ω))⁻¹ ^ b *
        (-q * (ω₁ / ω₂)) ^ 0 * q ^ ((a' + 1) * b) /
        (fockSqrtPoch q (a' + 1) * fockSqrtPoch q b * fockSqrtPoch q 0))
    rw [fockSqrtPoch_zero, fockSqrtPoch_succ q a', fockSqrtPoch_succ q b,
      pow_succ (lam₁⁻¹ * (ω / ω₂))⁻¹ a', pow_succ (lam₂⁻¹ * (ω₁ / ω))⁻¹ b, pow_succ q a']
    simp only [pow_zero, mul_one]
    have hsq := sqrt_one_sub_mul_self hq a'
    have h1 : (1 - q ^ (2 * a' + 2)) ^ (1 / 2 : ℂ) ≠ 0 := by
      have := fockSqrtPoch_ne_zero hq (a' + 1); rw [fockSqrtPoch_succ] at this
      exact right_ne_zero_of_mul this
    have hp1 : q ^ ((a' + 1) * b) = q ^ (a' * b) * q ^ b := by
      rw [← pow_add]; congr 1; ring
    have hp2 : q ^ ((a' + 1) * (b + 1)) = q ^ (a' * b) * q ^ b * (q ^ a' * q) := by
      rw [← pow_succ q a', ← pow_add, ← pow_add, show (a' + 1) * (b + 1) = a' * b + b + (a' + 1) by
        ring]
    have hp3 : q ^ (2 * a' + 2) = (q ^ a' * q) ^ 2 := by
      rw [mul_pow, ← pow_mul q a' 2, ← pow_add]; congr 1; ring
    rw [hp1, hp2]
    set s1 := (1 - q ^ (2 * a' + 2)) ^ (1 / 2 : ℂ)
    set u := (lam₁⁻¹ * (ω / ω₂))⁻¹ ^ a' * (lam₂⁻¹ * (ω₁ / ω))⁻¹ ^ b * q ^ (a' * b)
    have hL1 : ω₁ * qh * (q ^ a' * q) * lam₂⁻¹ * (1 - q ^ (2 * b + 2)) ^ (1 / 2 : ℂ) *
          ((lam₁⁻¹ * (ω / ω₂))⁻¹ ^ a' * (lam₁⁻¹ * (ω / ω₂))⁻¹ *
            ((lam₂⁻¹ * (ω₁ / ω))⁻¹ ^ b * (lam₂⁻¹ * (ω₁ / ω))⁻¹) *
            (q ^ (a' * b) * q ^ b * (q ^ a' * q)) /
            (fockSqrtPoch q a' * s1 * (fockSqrtPoch q b * (1 - q ^ (2 * b + 2)) ^ (1 / 2 : ℂ)))) =
        ω * qh * (lam₁⁻¹ * (ω / ω₂))⁻¹ * ((q ^ a' * q) ^ 2 * q ^ b * u) /
          (fockSqrtPoch q a' * s1 * fockSqrtPoch q b) := by
      dsimp only [u]
      field_simp [fockSqrtPoch_ne_zero hq a', fockSqrtPoch_ne_zero hq b, h1, h2, hl1, hl2, hω, hω1]
    have hL2 : lam₁ * s1 * (ω₂ * qh * q ^ b) * (u / (fockSqrtPoch q a' * fockSqrtPoch q b)) =
        ω * qh * (lam₁⁻¹ * (ω / ω₂))⁻¹ * (s1 ^ 2 * q ^ b * u) /
          (fockSqrtPoch q a' * s1 * fockSqrtPoch q b) := by
      field_simp [fockSqrtPoch_ne_zero hq a', fockSqrtPoch_ne_zero hq b, h1, hl1, hω, hω2]
    have hR : ω * qh * ((lam₁⁻¹ * (ω / ω₂))⁻¹ ^ a' * (lam₁⁻¹ * (ω / ω₂))⁻¹ *
          (lam₂⁻¹ * (ω₁ / ω))⁻¹ ^ b * (q ^ (a' * b) * q ^ b) /
          (fockSqrtPoch q a' * s1 * fockSqrtPoch q b)) =
        ω * qh * (lam₁⁻¹ * (ω / ω₂))⁻¹ * (1 * q ^ b * u) /
          (fockSqrtPoch q a' * s1 * fockSqrtPoch q b) := by dsimp only [u]; ring
    rw [hL1, hL2, hR, ← add_div]
    congr 1; linear_combination ω * qh * (lam₁⁻¹ * (ω / ω₂))⁻¹ * q ^ b * u *
      (hsq - congrArg (1 - ·) hp3)

/-- Dual ladder action $\langle \omega, c |\!| \Delta(\mathcal{E}^-) =
\sqrt{1 - q^{2c+2}} \langle \omega, c+1 |\!|$ (`fem`). -/
theorem fockCGBra_fem {qh lam₁ lam₂ ω₁ ω₂ ω : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0)
    (hl1 : lam₁ ≠ 0) (hl2 : lam₂ ≠ 0) (hω : ω ≠ 0) (hω1 : ω₁ ≠ 0) (hω2 : ω₂ ≠ 0) (a b c : ℕ) :
    fockCoprodEmRight qh lam₁ lam₂ ω₁ ω₂ (fun i j => fockCGBra qh lam₁ lam₂ ω₁ ω₂ ω c i j) a b =
      (1 - (qh ^ 2) ^ (2 * c + 2)) ^ (1 / 2 : ℂ) * fockCGBra qh lam₁ lam₂ ω₁ ω₂ ω (c + 1) a b := by
  set q := qh ^ 2; have hq : ‖q‖ < 1 := norm_sq_lt_one hqh; have hq0 : q ≠ 0 := pow_ne_zero 2 hqh0
  dsimp only [fockCoprodEmRight]
  rw [fockCGBra_def, fockCGBra_def, fockCGBra_def, fockBrace_rec hqh hqh0,
    fockSqrtPoch_succ _ c, pow_succ _ c]
  have hc : (1 - q ^ (2 * c + 2)) ^ (1 / 2 : ℂ) ≠ 0 := by
    have := fockSqrtPoch_ne_zero hq (c + 1); rw [fockSqrtPoch_succ] at this
    exact right_ne_zero_of_mul this
  split_ifs with hab
  · simp only [zero_sub, sub_zero]; rw [pow_add (qh ^ 2) a b]
    change -(ω₁ * qh * q ^ a * (ω₂⁻¹ * qh * q ^ b) *
        ((lam₁⁻¹ * (ω / ω₂))⁻¹ ^ a * (lam₂⁻¹ * (ω₁ / ω))⁻¹ ^ b * (-q * (ω₁ / ω₂)) ^ c *
          fockBrace qh a b c / (fockSqrtPoch q a * fockSqrtPoch q b * fockSqrtPoch q c))) =
      (1 - q ^ (2 * c + 2)) ^ (1 / 2 : ℂ) *
        ((lam₁⁻¹ * (ω / ω₂))⁻¹ ^ a * (lam₂⁻¹ * (ω₁ / ω))⁻¹ ^ b *
          ((-q * (ω₁ / ω₂)) ^ c * (-q * (ω₁ / ω₂))) *
          (q ^ a * q ^ b * fockBrace qh a b c) /
          (fockSqrtPoch q a * fockSqrtPoch q b *
            (fockSqrtPoch q c * (1 - q ^ (2 * c + 2)) ^ (1 / 2 : ℂ))))
    field_simp [fockSqrtPoch_ne_zero hq a, fockSqrtPoch_ne_zero hq b, fockSqrtPoch_ne_zero hq c,
      hc, hω2]; rfl
  · push Not at hab; obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hab.1
    obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hab.2
    simp only [Nat.succ_sub_one, fockSqrtPoch_succ _ a', fockSqrtPoch_succ _ b',
      pow_succ (lam₁⁻¹ * (ω / ω₂))⁻¹ a', pow_succ (lam₂⁻¹ * (ω₁ / ω))⁻¹ b']
    rw [pow_add (qh ^ 2) a'.succ b'.succ, show 2 * a'.succ = 2 * a' + 2 by omega,
      show 2 * b'.succ = 2 * b' + 2 by omega]
    set sa := (1 - q ^ (2 * a' + 2)) ^ (1 / 2 : ℂ)
    set sb := (1 - q ^ (2 * b' + 2)) ^ (1 / 2 : ℂ)
    have ha : sa ^ 2 = 1 - q ^ (2 * a' + 2) := sqrt_one_sub_mul_self hq a'
    have hb : sb ^ 2 = 1 - q ^ (2 * b' + 2) := sqrt_one_sub_mul_self hq b'
    have ha' : sa ≠ 0 := by
      have := fockSqrtPoch_ne_zero hq (a' + 1); rw [fockSqrtPoch_succ] at this
      exact right_ne_zero_of_mul this
    have hb' : sb ≠ 0 := by
      have := fockSqrtPoch_ne_zero hq (b' + 1); rw [fockSqrtPoch_succ] at this
      exact right_ne_zero_of_mul this
    change lam₁ * lam₂ * sa * sb *
        ((lam₁⁻¹ * (ω / ω₂))⁻¹ ^ a' * (lam₂⁻¹ * (ω₁ / ω))⁻¹ ^ b' * (-q * (ω₁ / ω₂)) ^ c *
          fockBrace qh a' b' c / (fockSqrtPoch q a' * fockSqrtPoch q b' * fockSqrtPoch q c)) -
      ω₁ * qh * q ^ a'.succ * (ω₂⁻¹ * qh * q ^ b'.succ) *
        ((lam₁⁻¹ * (ω / ω₂))⁻¹ ^ a' * (lam₁⁻¹ * (ω / ω₂))⁻¹ *
          ((lam₂⁻¹ * (ω₁ / ω))⁻¹ ^ b' * (lam₂⁻¹ * (ω₁ / ω))⁻¹) * (-q * (ω₁ / ω₂)) ^ c *
          fockBrace qh a'.succ b'.succ c /
          (fockSqrtPoch q a' * sa * (fockSqrtPoch q b' * sb) * fockSqrtPoch q c)) =
      (1 - q ^ (2 * c + 2)) ^ (1 / 2 : ℂ) *
        ((lam₁⁻¹ * (ω / ω₂))⁻¹ ^ a' * (lam₁⁻¹ * (ω / ω₂))⁻¹ *
          ((lam₂⁻¹ * (ω₁ / ω))⁻¹ ^ b' * (lam₂⁻¹ * (ω₁ / ω))⁻¹) *
          ((-q * (ω₁ / ω₂)) ^ c * (-q * (ω₁ / ω₂))) *
          (q ^ a'.succ * q ^ b'.succ * fockBrace qh a'.succ b'.succ c -
            q⁻¹ * (1 - q ^ (2 * a' + 2)) * (1 - q ^ (2 * b' + 2)) * fockBrace qh a' b' c) /
          (fockSqrtPoch q a' * sa * (fockSqrtPoch q b' * sb) *
            (fockSqrtPoch q c * (1 - q ^ (2 * c + 2)) ^ (1 / 2 : ℂ))))
    rw [← ha, ← hb]
    field_simp [fockSqrtPoch_ne_zero hq a', fockSqrtPoch_ne_zero hq b', fockSqrtPoch_ne_zero hq c,
      ha', hb', hc, hl1, hl2, hω, hω1, hω2, hq0]
    rw [show q = qh ^ 2 from rfl]; ring

/-- Radial vacuum double sum (`AFnorm`, eq. 1). -/
theorem fockCG_radial_inner_vac {qh z₁ z₂ : ℂ} (hqh : ‖qh‖ < 1) (hz₁ : ‖z₁‖ < 1)
    (hz₂ : ‖z₂‖ < 1) :
    (∑' a : ℕ, ∑' b : ℕ, (qh ^ 2) ^ (2 * a * b) /
        (qPochhammer ((qh ^ 2) ^ 2) ((qh ^ 2) ^ 2) a *
          qPochhammer ((qh ^ 2) ^ 2) ((qh ^ 2) ^ 2) b) * z₁ ^ a * z₂ ^ b) =
      qPochhammerInf (z₁ * z₂) ((qh ^ 2) ^ 2) /
        (qPochhammerInf z₁ ((qh ^ 2) ^ 2) * qPochhammerInf z₂ ((qh ^ 2) ^ 2)) :=
  tsum_double_qPochhammer (norm_sq_lt_one hqh) hz₁ hz₂

private lemma summable_fockBrace_diag {qh : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (c c' : ℕ)
    (s : ℕ) :
    Summable (fun a : ℕ => fockBrace qh a a c * fockBrace qh (a + s) (a + s) c' /
      qPochhammer ((qh ^ 2) ^ 2) ((qh ^ 2) ^ 2) a ^ 2) := by
  set q := qh ^ 2; have hq : ‖q‖ < 1 := norm_sq_lt_one hqh
  have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr (pow_ne_zero 2 hqh0)
  have hq4 : ‖q ^ 2‖ < 1 := norm_sq_lt_one hq
  obtain ⟨δ, hδpos, hδ⟩ := qPochhammer_lb hq4
  set E := Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖))
  have hB : ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖fockBrace qh n n d‖ ≤ C * ‖q‖ ^ ((n : ℤ) * n - 2 * (d : ℤ) * n) := fun d => by
    refine ⟨E ^ 3 * (∑ k ∈ Finset.range (d + 1), ‖q‖ ^ (3 * (k : ℤ) ^ 2 - (k : ℤ) - 2 * k * d) /
      δ ^ 4), by positivity, fun n => ?_⟩
    rw [fockBrace_def]; dsimp only; rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow]
    have hE3 : ‖qPochhammer (q ^ 2) (q ^ 2) n‖ * ‖qPochhammer (q ^ 2) (q ^ 2) n‖ *
        ‖qPochhammer (q ^ 2) (q ^ 2) d‖ ≤ E ^ 3 := by
      have h1 := QCalculus.norm_qPochhammer_le_exp (q ^ 2) hq4 n
      have h2 := QCalculus.norm_qPochhammer_le_exp (q ^ 2) hq4 d
      have hEnn : 0 ≤ E := Real.exp_nonneg _
      nlinarith [norm_nonneg (qPochhammer (q ^ 2) (q ^ 2) n),
        norm_nonneg (qPochhammer (q ^ 2) (q ^ 2) d), mul_le_mul h1 h1 (norm_nonneg _) hEnn]
    have hsum : ‖∑ k ∈ Finset.range (min n (min n d) + 1), (-1 : ℂ) ^ k *
        q ^ (3 * (k : ℤ) ^ 2 - (k : ℤ) - 2 * (k : ℤ) * ((n : ℤ) + n + d)) /
          (qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer (q ^ 2) (q ^ 2) (n - k) *
            qPochhammer (q ^ 2) (q ^ 2) (n - k) * qPochhammer (q ^ 2) (q ^ 2) (d - k))‖ ≤
        (∑ k ∈ Finset.range (d + 1), ‖q‖ ^ (3 * (k : ℤ) ^ 2 - (k : ℤ) - 2 * k * d) / δ ^ 4) *
          ‖q‖ ^ (-(4 * (d : ℤ) * n)) := by
      rw [Finset.sum_mul]
      refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum fun k hk => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          fun _ _ _ => by positivity))
      have hkd : k ≤ d := by have := Finset.mem_range.mp hk; omega
      rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
        one_mul, norm_zpow, div_mul_eq_mul_div, ← zpow_add₀ hq0.ne']
      exact div_le_div₀ (by positivity) (zpow_le_zpow_right_of_le_one₀ hq0 hq.le (by nlinarith))
        (by positivity) (by have h1 := mul_le_mul (hδ k) (hδ (n - k)) hδpos.le (norm_nonneg _)
                            have h2 := mul_le_mul h1 (hδ (n - k)) (by positivity) (by positivity)
                            exact (mul_le_mul h2 (hδ (d - k)) hδpos.le (by positivity)).trans_eq'
                              (by ring))
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hE3 (pow_nonneg (norm_nonneg _) _)) hsum
      (norm_nonneg _) (by positivity)).trans_eq ?_
    have hp : ‖q‖ ^ (n * n + n * d + n * d) * ‖q‖ ^ (-(4 * (d : ℤ) * n)) =
        ‖q‖ ^ ((n : ℤ) * n - 2 * (d : ℤ) * n) := by
      rw [← zpow_natCast, ← zpow_add₀ hq0.ne']; congr 1; push_cast; ring
    linear_combination E ^ 3 * (∑ k ∈ Finset.range (d + 1),
      ‖q‖ ^ (3 * (k : ℤ) ^ 2 - (k : ℤ) - 2 * k * d) / δ ^ 4) * hp
  obtain ⟨C1, hC1, h1⟩ := hB c; obtain ⟨C2, hC2, h2⟩ := hB c'
  set K : ℤ := 2 * (s : ℤ) - 2 * ((c : ℤ) + c')
  set M : ℝ := C1 * C2 / δ ^ 2 * ‖q‖ ^ ((s : ℤ) * s - 2 * (c' : ℤ) * s)
  have hdom : Summable (fun a : ℕ => M * (‖q‖ ^ ((a : ℤ) * a) * ‖q‖ ^ (K * a))) :=
    ((summable_int_q_quad (norm_nonneg q) hq K).comp_injective Nat.cast_injective).mul_left M
  refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => ?_) hdom).of_norm
  rw [norm_div, norm_mul, norm_pow]
  refine (div_le_div₀ (by positivity) (mul_le_mul (h1 a) (h2 (a + s)) (norm_nonneg _)
    (by positivity)) (by positivity) (pow_le_pow_left₀ hδpos.le (hδ a) 2)).trans ?_
  have hexp : ‖q‖ ^ ((a : ℤ) * a - 2 * (c : ℤ) * a) *
      ‖q‖ ^ (((a + s : ℕ) : ℤ) * (a + s : ℕ) - 2 * (c' : ℤ) * (a + s : ℕ)) ≤
      ‖q‖ ^ ((s : ℤ) * s - 2 * (c' : ℤ) * s) * (‖q‖ ^ ((a : ℤ) * a) * ‖q‖ ^ (K * a)) := by
    rw [← zpow_add₀ hq0.ne', ← zpow_add₀ hq0.ne', ← zpow_add₀ hq0.ne']
    exact zpow_le_zpow_right_of_le_one₀ hq0 hq.le
      (by dsimp only [K]; push_cast; nlinarith [sq_nonneg (a : ℤ)])
  calc _ = C1 * C2 / δ ^ 2 * (‖q‖ ^ ((a : ℤ) * a - 2 * (c : ℤ) * a) *
          ‖q‖ ^ (((a + s : ℕ) : ℤ) * (a + s : ℕ) - 2 * (c' : ℤ) * (a + s : ℕ))) := by ring
    _ ≤ C1 * C2 / δ ^ 2 * (‖q‖ ^ ((s : ℤ) * s - 2 * (c' : ℤ) * s) *
          (‖q‖ ^ ((a : ℤ) * a) * ‖q‖ ^ (K * a))) := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = _ := by dsimp only [M]; ring

/-- Diagonal Clebsch–Gordan orthogonality for all $c, c' \in \mathbb{N}$ (`AFnorm` / `FKGn`). -/
theorem fockCG_diag_inner {qh lam₁ lam₂ ω₁ ω₂ ω ω' : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0)
    (hl1 : lam₁ ≠ 0) (hl2 : lam₂ ≠ 0) (hω : ω ≠ 0) (hω' : ω' ≠ 0) (hω1 : ω₁ ≠ 0) (hω2 : ω₂ ≠ 0)
    (c c' : ℕ) :
    (∑' a : ℕ, fockCGBra qh lam₁ lam₂ ω₁ ω₂ ω c a a *
        fockCGKet qh lam₁ lam₂ ω₁ ω₂ ω' a a c') =
      if c = c' then (qPochhammerInf ((qh ^ 2) ^ 2) ((qh ^ 2) ^ 2))⁻¹ else 0 := by
  set q := qh ^ 2; have hq : ‖q‖ < 1 := norm_sq_lt_one hqh
  have hq0 : q ≠ 0 := pow_ne_zero 2 hqh0
  set I : ℕ → ℕ → ℂ := fun d d' => ∑' a : ℕ,
    fockBrace qh a a d * fockBrace qh a a d' / qPochhammer (q ^ 2) (q ^ 2) a ^ 2
  have hstep : ∀ d d' : ℕ, I (d + 1) d' =
      if d' = 0 then 0 else (q ^ 2)⁻¹ * (1 - q ^ (2 * d')) * I d (d' - 1) := by
    intro d d'
    let f1 : ℕ → ℂ := fun a => q ^ (2 * a) * fockBrace qh a a d * fockBrace qh a a d' /
      qPochhammer (q ^ 2) (q ^ 2) a ^ 2
    let f2 : ℕ → ℂ := fun a => if a = 0 then 0 else q⁻¹ * (1 - q ^ (2 * a)) ^ 2 *
      fockBrace qh (a - 1) (a - 1) d * fockBrace qh a a d' / qPochhammer (q ^ 2) (q ^ 2) a ^ 2
    have hsum1 : Summable f1 := by
      refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => ?_)
        (summable_fockBrace_diag hqh hqh0 d d' 0).norm).of_norm
      dsimp only [f1]
      rw [show q ^ (2 * a) * fockBrace qh a a d * fockBrace qh a a d' /
          qPochhammer (q ^ 2) (q ^ 2) a ^ 2 = q ^ (2 * a) * (fockBrace qh a a d *
            fockBrace qh (a + 0) (a + 0) d' / qPochhammer (q ^ 2) (q ^ 2) a ^ 2) by simp; ring,
        norm_mul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)
    have hf2_shift : ∀ a : ℕ, f2 (a + 1) = q⁻¹ * (fockBrace qh a a d *
        fockBrace qh (a + 1) (a + 1) d' / qPochhammer (q ^ 2) (q ^ 2) a ^ 2) := fun a => by
      have hP1 : qPochhammer (q ^ 2) (q ^ 2) (a + 1) =
          qPochhammer (q ^ 2) (q ^ 2) a * (1 - q ^ (2 * (a + 1))) := by
        rw [qPochhammer_succ, ← pow_succ', ← pow_mul q 2 (a + 1)]
      have h1 : 1 - q ^ (2 * (a + 1)) ≠ 0 := by
        have := qPochhammer_q4_ne_zero hqh (a + 1); rw [hP1] at this
        exact right_ne_zero_of_mul this
      dsimp only [f2]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        hP1, mul_pow]
      field_simp [h1, qPochhammer_q4_ne_zero hqh a]
    have hsum2 : Summable f2 := by
      rw [← summable_nat_add_iff 1]
      exact ((summable_fockBrace_diag hqh hqh0 d d' 1).mul_left q⁻¹).congr
        fun a => (hf2_shift a).symm
    have hsum2' : Summable (fun a => f2 (a + 1)) := hsum2.comp_injective Nat.succ_injective
    have hsplit : I (d + 1) d' = (∑' a, f1 a) - ∑' a, f2 a := by
      rw [← hsum1.tsum_sub hsum2]
      refine tsum_congr fun a => ?_
      rw [fockBrace_rec hqh hqh0 a a d]; dsimp only [f1, f2]
      by_cases ha : a = 0
      · simp [ha]
      · simp only [ha, or_self, ↓reduceIte, show a + a = 2 * a by omega]; ring
    rw [hsplit, hsum2.tsum_eq_zero_add, show f2 0 = 0 from rfl, zero_add, ← hsum1.tsum_sub hsum2']
    have hcomb : ∀ a : ℕ, f1 a - f2 (a + 1) =
        (if d' = 0 then 0 else (q ^ 2)⁻¹ * (1 - q ^ (2 * d'))) *
          (fockBrace qh a a d * fockBrace qh a a (d' - 1) /
            qPochhammer (q ^ 2) (q ^ 2) a ^ 2) := fun a => by
      rw [hf2_shift a]; dsimp only [f1]
      have hd := fockBrace_down hqh hqh0 a a d'
      rw [show a + a = 2 * a by omega] at hd
      split_ifs with hd'
      · subst hd'; simp only [↓reduceIte] at hd
        linear_combination fockBrace qh a a d / qPochhammer (q ^ 2) (q ^ 2) a ^ 2 * hd
      · simp only [hd', ↓reduceIte] at hd
        linear_combination fockBrace qh a a d / qPochhammer (q ^ 2) (q ^ 2) a ^ 2 * hd
    simp_rw [hcomb, tsum_mul_left]
    split_ifs <;> simp [I]
  have hI : ∀ d d' : ℕ, I d d' = if d = d' then
      (q ^ 2)⁻¹ ^ d * qPochhammer (q ^ 2)
        (q ^ 2) d * (qPochhammerInf (q ^ 2) (q ^ 2))⁻¹ else 0 := by
    intro d; induction d with
    | zero =>
      intro d'; cases d' with
      | zero =>
        simp only [I, ↓reduceIte, pow_zero, qPochhammer_zero, one_mul, fockBrace_zero_right hqh]
        rw [← tsum_durfee_sq hq]; exact tsum_congr fun a => by
          rw [← pow_add, show a * a + a * a = 2 * a ^ 2 by ring]
      | succ d' =>
        have hsym : I 0 (d' + 1) = I (d' + 1) 0 := tsum_congr fun _ => by ring
        rw [hsym, hstep d' 0]; simp
    | succ d ih =>
      intro d'; rw [hstep d d']; cases d' with
      | zero => simp
      | succ d' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          Nat.add_right_cancel_iff, ih d']
        split_ifs with hdd
        · subst hdd
          rw [qPochhammer_succ, pow_succ' (q ^ 2)⁻¹ d, ← pow_succ' (q ^ 2) d,
            ← pow_mul q 2 (d + 1)]
          ring
        · ring
  have hterm : ∀ a : ℕ, fockCGBra qh lam₁ lam₂ ω₁ ω₂ ω c a a *
      fockCGKet qh lam₁ lam₂ ω₁ ω₂ ω' a a c' =
      ((-q * (ω₁ / ω₂)) ^ c * (-q * (ω₂ / ω₁)) ^ c' /
        (fockSqrtPoch q c * fockSqrtPoch q c')) *
        (fockBrace qh a a c * fockBrace qh a a c' / qPochhammer (q ^ 2) (q ^ 2) a ^ 2) :=
          fun a => by
    simp only [fockCGBra_def, fockCGKet_def]
    have hsp : fockSqrtPoch q a ^ 2 = qPochhammer (q ^ 2) (q ^ 2) a := fockSqrtPoch_sq q a
    have hcan : (lam₁⁻¹ * (ω / ω₂))⁻¹ ^ a * (lam₂⁻¹ * (ω₁ / ω))⁻¹ ^ a *
        (lam₁⁻¹ * (ω' / ω₂)) ^ a * (lam₂⁻¹ * (ω₁ / ω')) ^ a = 1 := by
      rw [← mul_pow, ← mul_pow, ← mul_pow]
      have : (lam₁⁻¹ * (ω / ω₂))⁻¹ * (lam₂⁻¹ * (ω₁ / ω))⁻¹ *
          (lam₁⁻¹ * (ω' / ω₂)) * (lam₂⁻¹ * (ω₁ / ω')) = 1 := by
        field_simp [hl1, hl2, hω, hω', hω1, hω2]
      rw [this, one_pow]
    have hP0 : qPochhammer (q ^ 2) (q ^ 2) a ≠ 0 := qPochhammer_q4_ne_zero hqh a
    have hsp0 : fockSqrtPoch q a ≠ 0 := fockSqrtPoch_ne_zero hq a
    have hsc0 : fockSqrtPoch q c ≠ 0 := fockSqrtPoch_ne_zero hq c
    have hsc'0 : fockSqrtPoch q c' ≠ 0 := fockSqrtPoch_ne_zero hq c'
    change ((lam₁⁻¹ * (ω / ω₂))⁻¹ ^ a * (lam₂⁻¹ * (ω₁ / ω))⁻¹ ^ a * (-q * (ω₁ / ω₂)) ^ c *
        fockBrace qh a a c / (fockSqrtPoch q a * fockSqrtPoch q a * fockSqrtPoch q c)) *
      ((lam₁⁻¹ * (ω' / ω₂)) ^ a * (lam₂⁻¹ * (ω₁ / ω')) ^ a * (-q * (ω₂ / ω₁)) ^ c' *
        fockBrace qh a a c' / (fockSqrtPoch q a * fockSqrtPoch q a * fockSqrtPoch q c')) = _
    rw [show fockSqrtPoch q a * fockSqrtPoch q a = qPochhammer (q ^ 2) (q ^ 2) a by
      rw [← sq, hsp]]
    calc _ = ((lam₁⁻¹ * (ω / ω₂))⁻¹ ^ a * (lam₂⁻¹ * (ω₁ / ω))⁻¹ ^ a *
          (lam₁⁻¹ * (ω' / ω₂)) ^ a * (lam₂⁻¹ * (ω₁ / ω')) ^ a) *
          (((-q * (ω₁ / ω₂)) ^ c * (-q * (ω₂ / ω₁)) ^ c' /
            (fockSqrtPoch q c * fockSqrtPoch q c')) *
            (fockBrace qh a a c * fockBrace qh a a c' / qPochhammer (q ^ 2) (q ^ 2) a ^ 2)) := by
          field_simp [hP0, hsc0, hsc'0]
      _ = _ := by rw [hcan, one_mul]
  simp_rw [hterm, tsum_mul_left]; change _ * I c c' = _; rw [hI c c']
  split_ifs with hcc
  · subst hcc
    have hqq : (-q * (ω₁ / ω₂)) ^ c * (-q * (ω₂ / ω₁)) ^ c * (q ^ 2)⁻¹ ^ c = 1 := by
      rw [← mul_pow, ← mul_pow]
      have : (-q * (ω₁ / ω₂)) * (-q * (ω₂ / ω₁)) * (q ^ 2)⁻¹ = 1 := by
        field_simp [hq0, hω1, hω2]
      rw [this, one_pow]
    have hsc0 : fockSqrtPoch q c ≠ 0 := fockSqrtPoch_ne_zero hq c
    have hsp := fockSqrtPoch_sq q c
    field_simp [hsc0]
    linear_combination (qPochhammerInf (q ^ 2) (q ^ 2))⁻¹ *
      (qPochhammer (q ^ 2) (q ^ 2) c * hqq - hsp)
  · simp

/-- Circle-integral orthogonality (`FKGn`) of Clebsch–Gordan coefficients for all
$c, c' \in \mathbb{N}$. -/
theorem fockCG_circle_norm {qh lam₁ lam₂ ω₁ ω₂ : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0)
    (hl1 : lam₁ ≠ 0) (hl2 : lam₂ ≠ 0) (hω1 : ω₁ ≠ 0) (hω2 : ω₂ ≠ 0) (φ' : ℝ) (c c' : ℕ) :
    (∑' a : ℕ, ∑' b : ℕ,
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        fockCGBra qh lam₁ lam₂ ω₁ ω₂ (Complex.exp (Complex.I * φ)) c a b *
          fockCGKet qh lam₁ lam₂ ω₁ ω₂ (Complex.exp (Complex.I * φ')) a b c') =
      if c = c' then (2 * Real.pi : ℂ) / qPochhammerInf ((qh ^ 2) ^ 2) ((qh ^ 2) ^ 2) else 0 := by
  have hint : ∀ a b : ℕ, (∫ φ in (0 : ℝ)..(2 * Real.pi),
      fockCGBra qh lam₁ lam₂ ω₁ ω₂ (Complex.exp (Complex.I * φ)) c a b *
        fockCGKet qh lam₁ lam₂ ω₁ ω₂ (Complex.exp (Complex.I * φ')) a b c') =
      if b = a then (2 * Real.pi : ℂ) *
        (fockCGBra qh lam₁ lam₂ ω₁ ω₂ 1 c a a * fockCGKet qh lam₁ lam₂ ω₁ ω₂ 1 a a c') else 0 := by
    intro a b
    have hfac : ∀ φ : ℝ, fockCGBra qh lam₁ lam₂ ω₁ ω₂ (Complex.exp (Complex.I * φ)) c a b *
        fockCGKet qh lam₁ lam₂ ω₁ ω₂ (Complex.exp (Complex.I * φ')) a b c' =
        Complex.exp ((((b : ℤ) - a : ℤ) : ℂ) * Complex.I * φ) *
          (Complex.exp ((((a : ℤ) - b : ℤ) : ℂ) * Complex.I * φ') *
            (fockCGBra qh lam₁ lam₂ ω₁ ω₂ 1 c a b *
              fockCGKet qh lam₁ lam₂ ω₁ ω₂ 1 a b c')) := fun φ => by
      have hbra : ∀ z : ℂ, z ≠ 0 → fockCGBra qh lam₁ lam₂ ω₁ ω₂ z c a b =
          z⁻¹ ^ a * z ^ b * fockCGBra qh lam₁ lam₂ ω₁ ω₂ 1 c a b := fun z hz => by
        rw [fockCGBra_def, fockCGBra_def]
        have h1 : (lam₁⁻¹ * (z / ω₂))⁻¹ ^ a = z⁻¹ ^ a * (lam₁⁻¹ * (1 / ω₂))⁻¹ ^ a := by
          rw [← mul_pow]; congr 1; field_simp [hl1, hω2, hz]
        have h2 : (lam₂⁻¹ * (ω₁ / z))⁻¹ ^ b = z ^ b * (lam₂⁻¹ * (ω₁ / 1))⁻¹ ^ b := by
          rw [← mul_pow]; congr 1; field_simp [hl2, hω1, hz]
        rw [h1, h2]; ring
      have hket : ∀ z : ℂ, z ≠ 0 → fockCGKet qh lam₁ lam₂ ω₁ ω₂ z a b c' =
          z ^ a * z⁻¹ ^ b * fockCGKet qh lam₁ lam₂ ω₁ ω₂ 1 a b c' := fun z hz => by
        rw [fockCGKet_def, fockCGKet_def]
        have h1 : (lam₁⁻¹ * (z / ω₂)) ^ a = z ^ a * (lam₁⁻¹ * (1 / ω₂)) ^ a := by
          rw [← mul_pow]; congr 1; field_simp [hl1, hω2, hz]
        have h2 : (lam₂⁻¹ * (ω₁ / z)) ^ b = z⁻¹ ^ b * (lam₂⁻¹ * (ω₁ / 1)) ^ b := by
          rw [← mul_pow]; congr 1; field_simp [hl2, hω1, hz]
        rw [h1, h2]; ring
      rw [hbra _ (Complex.exp_ne_zero _), hket _ (Complex.exp_ne_zero _)]
      have hprod : (Complex.exp (Complex.I * φ))⁻¹ ^ a * Complex.exp (Complex.I * φ) ^ b =
          Complex.exp ((((b : ℤ) - a : ℤ) : ℂ) * Complex.I * φ) := by
        rw [← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1; push_cast; ring
      have hprod' : Complex.exp (Complex.I * φ') ^ a * (Complex.exp (Complex.I * φ'))⁻¹ ^ b =
          Complex.exp ((((a : ℤ) - b : ℤ) : ℂ) * Complex.I * φ') := by
        rw [← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1; push_cast; ring
      calc _ = ((Complex.exp (Complex.I * φ))⁻¹ ^ a * Complex.exp (Complex.I * φ) ^ b) *
            ((Complex.exp (Complex.I * φ') ^ a * (Complex.exp (Complex.I * φ'))⁻¹ ^ b) *
              (fockCGBra qh lam₁ lam₂ ω₁ ω₂ 1 c a b *
                fockCGKet qh lam₁ lam₂ ω₁ ω₂ 1 a b c')) := by ring
        _ = _ := by rw [hprod, hprod']
    simp_rw [hfac, intervalIntegral.integral_mul_const]
    split_ifs with hab
    · subst hab; simp [intervalIntegral.integral_const]
    · have hne : (((b : ℤ) - a : ℤ) : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) Complex.I_ne_zero
      rw [integral_exp_mul_complex hne, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      have h2pi : Complex.exp ((((b : ℤ) - a : ℤ) : ℂ) * Complex.I * (2 * Real.pi : ℝ)) = 1 := by
        rw [show ((((b : ℤ) - a : ℤ) : ℂ) * Complex.I * (2 * Real.pi : ℝ)) =
          (((b : ℤ) - a : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
        exact Complex.exp_int_mul_two_pi_mul_I ((b : ℤ) - a)
      rw [h2pi, sub_self, zero_div, zero_mul]
  simp_rw [hint, tsum_ite_eq, tsum_mul_left,
    fockCG_diag_inner hqh hqh0 hl1 hl2 one_ne_zero one_ne_zero hω1 hω2 c c']
  split_ifs; · rw [div_eq_mul_inv]
  · simp

end Papers.arxiv_2508_12537
