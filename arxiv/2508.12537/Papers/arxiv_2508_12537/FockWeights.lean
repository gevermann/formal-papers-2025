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
import PaperLib.Analysis.QCalculus.VeryWellPoised
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fock Space Similarity Weights and Transitivity (Section 4.4)

Formalization of Section 4.4 of Sergey Sergeev, *On algebraic structures underlying the rational
Kashiwara-Miwa-type models* (`arXiv:2508.12537v1`), under standard Lean axioms:

- Primitive Fock similarity operator $\hat{V}_{\lambda,\lambda'}$ (eq. 4.35).
- $\mathbb{V}$-basis similarity weight $V_x(m, m')$ (`F-V-1`, eqs. 4.36–4.37), symmetries (4.38),
  normalisation (4.39), transitivity (`F-sum`, 4.40), inversion (`myinv`, 4.41), and diagonal
  weight $\overline{V}_z$ (`F-V-2`, 4.42) satisfying `SatisfiesVReq`/`SatisfiesVBarReq` with
  $\varepsilon = -1$.
-/

public section

namespace Papers.arxiv_2508_12537

open Complex TauCeti QCalculus Filter Topology
open scoped TensorProduct

/-! ### Auxiliary Lemmas -/

private lemma norm_sq_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; nlinarith [norm_nonneg q]

theorem normFock_ne_zero {qh : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) : normFock qh ≠ 0 := by
  have hq := norm_sq_lt_one hqh; have hq2 := norm_sq_lt_one hq
  rw [normFock_def, bigTheta4Const_def, bigTheta4_def, mul_one, inv_one, mul_one]
  exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hqh0))
    (mul_ne_zero (mul_ne_zero (qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq)
      (qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq))
      (qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2))

theorem qBracket_qh_ne_zero {qh : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (m : ℤ) :
    qBracket (qh ^ (2 * m + 1)) ≠ 0 := by
  apply qBracket_ne_zero (zpow_ne_zero _ hqh0); intro h
  have h1 : ‖qh‖ ^ (2 * (2 * m + 1)) = 1 := by
    rw [← norm_zpow, show qh ^ (2 * (2 * m + 1)) = (qh ^ (2 * m + 1)) ^ 2 by
      rw [← zpow_natCast _ 2, ← zpow_mul]; congr 1; ring, h, norm_one]
  rcases lt_or_gt_of_ne (show (2 * (2 * m + 1) : ℤ) ≠ 0 by omega) with hlt | hgt
  · lift -(2 * (2 * m + 1)) to ℕ using (by omega) with k hk
    have : 1 < ‖qh‖ ^ (2 * (2 * m + 1)) := by
      rw [show (2 * (2 * m + 1) : ℤ) = -(k : ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow]
      exact one_lt_pow₀ ((one_lt_inv₀ (norm_pos_iff.mpr hqh0)).mpr hqh) (by omega)
    linarith
  · lift (2 * (2 * m + 1)) to ℕ using hgt.le with k hk
    rw [zpow_natCast] at h1; linarith [pow_lt_one₀ (norm_nonneg _) hqh (by omega : k ≠ 0)]

private lemma qPochhammer_even_odd (a q : ℂ) (N : ℕ) :
    qPochhammer a q (2 * N) = qPochhammer a (q ^ 2) N * qPochhammer (a * q) (q ^ 2) N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, qPochhammer_succ, qPochhammer_succ, ih,
      qPochhammer_succ, qPochhammer_succ]
    have h1 : (q ^ 2) ^ N = q ^ (2 * N) := by rw [← pow_mul]
    rw [h1, show a * q * q ^ (2 * N) = a * q ^ (2 * N + 1) by rw [pow_succ]; ring]; ring

private lemma qPochhammerInf_eq_mul_sq {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ) :
    qPochhammerInf a q = qPochhammerInf a (q ^ 2) * qPochhammerInf (a * q) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one hq
  have hL := (TauCeti.tendsto_qPochhammer hq a).comp
    (tendsto_atTop_atTop_of_monotone (fun _ _ h => by omega) fun b => ⟨b, by omega⟩ :
      Tendsto (fun N : ℕ => 2 * N) atTop atTop)
  have hR := (TauCeti.tendsto_qPochhammer hq2 a).mul (TauCeti.tendsto_qPochhammer hq2 (a * q))
  exact tendsto_nhds_unique hL (hR.congr fun N => (qPochhammer_even_odd a q N).symm)

private lemma qPochhammerInf_theta_shift {Q : ℂ} (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) {w : ℂ}
    (hw : w ≠ 0) (k : ℤ) :
    qPochhammerInf (Q ^ k * w) Q * qPochhammerInf (Q / (Q ^ k * w)) Q =
      (-1 : ℂ) ^ k * w ^ (-k) * Q ^ (-(k * (k - 1) / 2)) *
        (qPochhammerInf w Q * qPochhammerInf (Q / w) Q) := by
  have hstep : ∀ u : ℂ, u ≠ 0 →
      qPochhammerInf (Q * u) Q * qPochhammerInf (Q / (Q * u)) Q =
        -u⁻¹ * (qPochhammerInf u Q * qPochhammerInf (Q / u) Q) := fun u hu => by
    rw [show Q / (Q * u) = u⁻¹ by field_simp [hQ0, hu],
      qPochhammerInf_eq_mul_shift hQ u⁻¹, qPochhammerInf_eq_mul_shift hQ u,
      show u⁻¹ * Q = Q / u by rw [div_eq_mul_inv, mul_comm], mul_comm u Q]
    have h1 : 1 - u⁻¹ = -u⁻¹ * (1 - u) := by field_simp [hu]; ring
    linear_combination qPochhammerInf (Q * u) Q * qPochhammerInf (Q / u) Q * h1
  have hstep_neg : ∀ u : ℂ, u ≠ 0 →
      qPochhammerInf (Q⁻¹ * u) Q * qPochhammerInf (Q / (Q⁻¹ * u)) Q =
        -(Q⁻¹ * u) * (qPochhammerInf u Q * qPochhammerInf (Q / u) Q) := fun u hu => by
    have h := hstep (Q⁻¹ * u) (mul_ne_zero (inv_ne_zero hQ0) hu)
    rw [show Q * (Q⁻¹ * u) = u by field_simp [hQ0]] at h
    have hne : -(Q⁻¹ * u)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero (inv_ne_zero hQ0) hu))
    apply mul_left_cancel₀ hne
    rw [← h, ← mul_assoc, show -(Q⁻¹ * u)⁻¹ * -(Q⁻¹ * u) = 1 by
      field_simp [hQ0, hu], one_mul]
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hu : Q ^ (n : ℤ) * w ≠ 0 := mul_ne_zero (zpow_ne_zero _ hQ0) hw
    rw [show Q ^ ((n : ℤ) + 1) * w = Q * (Q ^ (n : ℤ) * w) by
      rw [zpow_add_one₀ hQ0]; ring, hstep _ hu, ih]
    have h1 : -((Q ^ (n : ℤ) * w)⁻¹) *
        ((-1 : ℂ) ^ (n : ℤ) * w ^ (-(n : ℤ)) * Q ^ (-((n : ℤ) * ((n : ℤ) - 1) / 2))) =
        (-1 : ℂ) ^ ((n : ℤ) + 1) * w ^ (-((n : ℤ) + 1)) *
          Q ^ (-(((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) / 2)) := by
      have hdiv : ((n : ℤ) + 1) * ((n : ℤ) + 1 - 1) / 2 = (n : ℤ) * ((n : ℤ) - 1) / 2 + n := by
        rw [show ((n : ℤ) + 1) * ((n : ℤ) + 1 - 1) = (n : ℤ) * ((n : ℤ) - 1) + 2 * n by ring,
          Int.add_mul_ediv_left _ _ two_ne_zero]
      rw [hdiv, mul_inv, zpow_add_one₀ (neg_ne_zero.mpr one_ne_zero),
        show -((n : ℤ) + 1) = -(n : ℤ) + -1 by ring, zpow_add₀ hw, zpow_neg_one,
        show -((n : ℤ) * ((n : ℤ) - 1) / 2 + n) = -((n : ℤ) * ((n : ℤ) - 1) / 2) + -(n : ℤ) by ring,
        zpow_add₀ hQ0, zpow_neg Q (n : ℤ)]; ring
    linear_combination (qPochhammerInf w Q * qPochhammerInf (Q / w) Q) * h1
  | pred n ih =>
    have hu : Q ^ (-(n : ℤ)) * w ≠ 0 := mul_ne_zero (zpow_ne_zero _ hQ0) hw
    rw [show Q ^ (-(n : ℤ) - 1) * w = Q⁻¹ * (Q ^ (-(n : ℤ)) * w) by
      rw [sub_eq_add_neg, zpow_add₀ hQ0, zpow_neg_one]; ring, hstep_neg _ hu, ih]
    have h1 : -(Q⁻¹ * (Q ^ (-(n : ℤ)) * w)) *
        ((-1 : ℂ) ^ (-(n : ℤ)) * w ^ (-(-(n : ℤ))) *
          Q ^ (-((-(n : ℤ)) * (-(n : ℤ) - 1) / 2))) =
        (-1 : ℂ) ^ (-(n : ℤ) - 1) * w ^ (-(-(n : ℤ) - 1)) *
          Q ^ (-((-(n : ℤ) - 1) * (-(n : ℤ) - 1 - 1) / 2)) := by
      have hdiv : (-(n : ℤ) - 1) * (-(n : ℤ) - 1 - 1) / 2 =
          (-(n : ℤ)) * (-(n : ℤ) - 1) / 2 + (n + 1) := by
        rw [show (-(n : ℤ) - 1) * (-(n : ℤ) - 1 - 1) =
            (-(n : ℤ)) * (-(n : ℤ) - 1) + 2 * (n + 1) by ring,
          Int.add_mul_ediv_left _ _ two_ne_zero]
      have hQexp : Q ^ (-((-(n : ℤ)) * (-(n : ℤ) - 1) / 2 + ((n : ℤ) + 1))) =
          Q ^ (-((-(n : ℤ)) * (-(n : ℤ) - 1) / 2)) * Q ^ (-(n : ℤ)) * Q⁻¹ := by
        rw [show -((-(n : ℤ)) * (-(n : ℤ) - 1) / 2 + ((n : ℤ) + 1)) =
          -((-(n : ℤ)) * (-(n : ℤ) - 1) / 2) + -(n : ℤ) + -1 by ring,
          zpow_add₀ hQ0, zpow_add₀ hQ0, zpow_neg_one]
      have hm1 : (-1 : ℂ) ^ (-(n : ℤ) - 1) = -((-1 : ℂ) ^ (-(n : ℤ))) := by
        rw [sub_eq_add_neg, zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_neg_one]; ring
      have hw1 : w ^ (-(-(n : ℤ) - 1)) = w ^ (-(-(n : ℤ))) * w := by
        rw [show -(-(n : ℤ) - 1) = -(-(n : ℤ)) + 1 by ring, zpow_add_one₀ hw]
      rw [hdiv, hQexp, hm1, hw1]; ring
    linear_combination (qPochhammerInf w Q * qPochhammerInf (Q / w) Q) * h1

theorem summable_int_of_nat_neg {G : Type*} [AddCommGroup G] [UniformSpace G]
    [IsUniformAddGroup G] [CompleteSpace G] {f : ℤ → G}
    (h1 : Summable fun n : ℕ => f n) (h2 : Summable fun n : ℕ => f (-((n : ℤ) + 1))) :
    Summable f := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨h1, (summable_nat_add_iff 1).mp ?_⟩
  simpa [Nat.cast_add, Nat.cast_one] using h2

theorem tsum_int_eq_two_mul_nat {f : ℤ → ℂ} (hf : Summable f)
    (href : ∀ m : ℤ, f (-1 - m) = f m) : (∑' m : ℤ, f m) = 2 * ∑' m : ℕ, f m := by
  have h1 := tsum_of_nat_of_neg_add_one (f := f)
    (hf.comp_injective Nat.cast_injective) (hf.comp_injective fun a b h => by omega)
  have h2 : (∑' n : ℕ, f (-((n : ℤ) + 1))) = ∑' n : ℕ, f (n : ℤ) :=
    tsum_congr fun n => by rw [show -((n : ℤ) + 1) = -1 - (n : ℤ) by ring, href]
  rw [h1, h2, two_mul]

theorem tsum_shift_sbp {F G : ℤ → ℂ} {r : ℂ} (hr : r ≠ 0) :
    (∑' k : ℤ, r ^ k * F (k + 1) * G k) = r⁻¹ * ∑' k : ℤ, r ^ k * F k * G (k - 1) ∧
    (∑' k : ℤ, r ^ k * F (k - 1) * G k) = r * ∑' k : ℤ, r ^ k * F k * G (k + 1) := by
  constructor
  · rw [← tsum_mul_left, ← (Equiv.subRight (1 : ℤ)).tsum_eq]
    refine tsum_congr fun k => ?_
    change r ^ (k - 1) * F (k - 1 + 1) * G (k - 1) = r⁻¹ * (r ^ k * F k * G (k - 1))
    rw [sub_add_cancel, sub_eq_add_neg, zpow_add₀ hr, zpow_neg_one]; ring
  · rw [← tsum_mul_left, ← (Equiv.addRight (1 : ℤ)).tsum_eq]
    refine tsum_congr fun k => ?_
    change r ^ (k + 1) * F (k + 1 - 1) * G (k + 1) = r * (r ^ k * F k * G (k + 1))
    rw [add_sub_cancel_right, zpow_add_one₀ hr]; ring

private lemma qPochhammerInf_norm_bound {Q : ℂ} (hQ : ‖Q‖ < 1) (a : ℂ) :
    ‖qPochhammerInf a Q‖ ≤ Real.exp (‖a‖ / (1 - ‖Q‖)) := by
  have h1 := (TauCeti.tendsto_qPochhammer hQ a).norm
  exact le_of_tendsto h1 (Filter.Eventually.of_forall fun n =>
    QCalculus.norm_qPochhammer_le_exp a hQ n)

/-! ### Section 4.4.1: Primitive Fock Similarity Operator $\hat{V}_{\lambda,\lambda'}$ -/

/-- Primitive similarity operator $\hat{V}_{\lambda,\lambda'}$ on the occupation-number Fock space
$\mathbb{N} \to \mathbb{C}$,
  with matrix elements $(\lambda'/\lambda)^a \delta_{a,a'}$ (eq. 4.35). -/
noncomputable def fockSimOp (lam lam' : ℂ) : Module.End ℂ (ℕ → ℂ) where
  toFun f a := (lam' / lam) ^ a * f a
  map_add' _ _ := by ext a; dsimp only [Pi.add_apply]; ring
  map_smul' _ _ := by ext a; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem fockSimOp_def (lam lam' : ℂ) (f : ℕ → ℂ) :
    fockSimOp lam lam' f = fun a => (lam' / lam) ^ a * f a := by rfl

@[simp]
theorem fockSimOp_apply (lam lam' : ℂ) (f : ℕ → ℂ) (a : ℕ) :
    fockSimOp lam lam' f a = (lam' / lam) ^ a * f a := by rfl

/-- Matrix element $\langle \lambda, a | \hat{V}_{\lambda,\lambda'} | \lambda', a' \rangle =
(\lambda'/\lambda)^a \delta_{a,a'}$ (eq. 4.35). -/
theorem fockSimOp_basisVec (lam lam' : ℂ) (a a' : ℕ) :
    fockSimOp lam lam' (fockBasisVec a') a = if a = a' then (lam' / lam) ^ a else 0 := by
  rw [fockSimOp_apply, fockBasisVec_apply]; split_ifs <;> ring

/-- Intertwining property $\hat{V}_{\lambda,\lambda'} \phi_{\omega,\lambda'} =
\phi_{\omega,\lambda} \hat{V}_{\lambda,\lambda'}$ on all four generators (eq. 4.35). -/
theorem fockSimOp_intertwines {qh ω lam lam' : ℂ} (hlam : lam ≠ 0) (hlam' : lam' ≠ 0) :
    fockSimOp lam lam' ∘ₗ fockEPlus (qh ^ 2) lam' =
      fockEPlus (qh ^ 2) lam ∘ₗ fockSimOp lam lam' ∧
    fockSimOp lam lam' ∘ₗ fockEMinus (qh ^ 2) lam' =
      fockEMinus (qh ^ 2) lam ∘ₗ fockSimOp lam lam' ∧
    fockSimOp lam lam' ∘ₗ fockK qh ω = fockK qh ω ∘ₗ fockSimOp lam lam' ∧
    fockSimOp lam lam' ∘ₗ fockKPrime qh ω = fockKPrime qh ω ∘ₗ fockSimOp lam lam' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext f a; cases a with
    | zero => simp [fockSimOp_apply, fockEPlus_apply_zero]
    | succ n =>
      simp only [LinearMap.comp_apply, fockSimOp_apply, fockEPlus_apply_succ, pow_succ]
      field_simp [hlam, hlam']
  · ext f a
    simp only [LinearMap.comp_apply, fockSimOp_apply, fockEMinus_apply, pow_succ]
    field_simp [hlam, hlam']
  · ext f a; simp only [LinearMap.comp_apply, fockSimOp_apply, fockK_apply]; ring
  · ext f a; simp only [LinearMap.comp_apply, fockSimOp_apply, fockKPrime_apply]; ring

/-! ### Section 4.4.2: $\mathbb{V}$-Basis Similarity Weight $V_x(m, m')$ and Properties -/

/-- $\mathbb{V}$-basis similarity weight $V_x(m, m')$ (eq. `F-V-1`, L1328–1339). -/
noncomputable def fockV (qh x : ℂ) (m m' : ℤ) : ℂ :=
  let q := qh ^ 2
  (normFock qh)⁻¹ * qh ^ (m * (m + 1) + m' * (m' + 1)) *
    (qPochhammerInf (x⁻¹ * q ^ (2 + m - m')) (q ^ 2) *
      qPochhammerInf (x⁻¹ * q ^ (2 - m + m')) (q ^ 2) *
      qPochhammerInf (x⁻¹ * q ^ (3 + m + m')) (q ^ 2) *
      qPochhammerInf (x⁻¹ * q ^ (1 - m - m')) (q ^ 2)) /
    qPochhammerInf (q ^ 2 * x⁻¹ ^ 2) (q ^ 2)

theorem fockV_def (qh x : ℂ) (m m' : ℤ) :
    fockV qh x m m' =
      (normFock qh)⁻¹ * qh ^ (m * (m + 1) + m' * (m' + 1)) *
        (qPochhammerInf (x⁻¹ * (qh ^ 2) ^ (2 + m - m')) ((qh ^ 2) ^ 2) *
          qPochhammerInf (x⁻¹ * (qh ^ 2) ^ (2 - m + m')) ((qh ^ 2) ^ 2) *
          qPochhammerInf (x⁻¹ * (qh ^ 2) ^ (3 + m + m')) ((qh ^ 2) ^ 2) *
          qPochhammerInf (x⁻¹ * (qh ^ 2) ^ (1 - m - m')) ((qh ^ 2) ^ 2)) /
        qPochhammerInf ((qh ^ 2) ^ 2 * x⁻¹ ^ 2) ((qh ^ 2) ^ 2) := by rfl

/-- Exchange symmetry $V_x(m, m') = V_x(m', m)$ (eq. 4.38). -/
theorem fockV_symm (qh x : ℂ) (m m' : ℤ) : fockV qh x m m' = fockV qh x m' m := by
  rw [fockV_def, fockV_def,
    show m * (m + 1) + m' * (m' + 1) = m' * (m' + 1) + m * (m + 1) by ring,
    show 2 + m - m' = 2 - m' + m by ring, show 2 - m + m' = 2 + m' - m by ring,
    show 3 + m + m' = 3 + m' + m by ring, show 1 - m - m' = 1 - m' - m by ring]; ring

/-- Left reflection symmetry $V_x(-1 - m, m') = V_x(m, m')$ (eq. 4.38). -/
theorem fockV_reflect_left (qh x : ℂ) (m m' : ℤ) : fockV qh x (-1 - m) m' = fockV qh x m m' := by
  rw [fockV_def, fockV_def,
    show (-1 - m) * (-1 - m + 1) + m' * (m' + 1) = m * (m + 1) + m' * (m' + 1) by ring,
    show 2 + (-1 - m) - m' = 1 - m - m' by ring, show 2 - (-1 - m) + m' = 3 + m + m' by ring,
    show 3 + (-1 - m) + m' = 2 - m + m' by ring, show 1 - (-1 - m) - m' = 2 + m - m' by ring]
  ring

/-- Right reflection symmetry $V_x(m, -1 - m') = V_x(m, m')$ (eq. 4.38). -/
theorem fockV_reflect_right (qh x : ℂ) (m m' : ℤ) : fockV qh x m (-1 - m') = fockV qh x m m' := by
  rw [fockV_symm, fockV_reflect_left, fockV_symm]

/-- Bilinear Fock expansion $\sum_{a=0}^\infty \langle \mu, m | \lambda, a \rangle
\langle \lambda, a | \mu', m' \rangle = V_{\mu/\mu'}(m, m')$ (eq. 4.36). -/
theorem fockV_eq_tsum {qh lam mu mu' : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0)
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hmu' : mu' ≠ 0) (hconv : ‖qh ^ 2‖ < ‖mu / mu'‖)
    (m m' : ℤ) :
    (∑' a : ℕ, fockBra qh mu lam m a * fockKet qh lam mu' a m') = fockV qh (mu / mu') m m' := by
  set q := qh ^ 2; have hq : ‖q‖ < 1 := norm_sq_lt_one hqh
  have hq0 : q ≠ 0 := pow_ne_zero 2 hqh0
  set u := qh ^ (2 * m + 1); set v := qh ^ (2 * m' + 1); set z := q ^ 2 * (mu / mu')⁻¹
  have hu : u ≠ 0 := zpow_ne_zero _ hqh0; have hv : v ≠ 0 := zpow_ne_zero _ hqh0
  have hz : ‖z‖ < ‖q‖ := by
    dsimp only [z]; rw [norm_mul, norm_pow, norm_inv]
    have hmu_pos : 0 < ‖mu / mu'‖ := norm_pos_iff.mpr (div_ne_zero hmu hmu')
    have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    rw [mul_inv_lt_iff₀ hmu_pos]; nlinarith [hconv]
  have hterm : ∀ a : ℕ, fockBra qh mu lam m a * fockKet qh lam mu' a m' =
      ((normFock qh)⁻¹ * qh ^ (m * (m + 1) + m' * (m' + 1))) *
        ((-1 : ℂ) ^ a * q ^ (a * (a - 1)) * (z ^ a / qPochhammer (q ^ 2) (q ^ 2) a) *
          polyP q a u * polyP q a v) := fun a => by
    rw [fockBra_def, fockKet_def, fockChiBar_def, fockChi_def, ← fockSqrtPoch_sq,
      sq (fockSqrtPoch q a)]
    have hlm : (mu / lam)⁻¹ ^ a * (mu' / lam) ^ a = ((mu / mu')⁻¹) ^ a := by
      rw [← mul_pow]; congr 1; field_simp [hlam, hmu, hmu']
    have hqp : qh ^ (a ^ 2 + 2 * a) * qh ^ (a ^ 2) = q ^ (a * (a - 1)) * (q ^ 2) ^ a := by
      change qh ^ (a ^ 2 + 2 * a) * qh ^ (a ^ 2) = (qh ^ 2) ^ (a * (a - 1)) * ((qh ^ 2) ^ 2) ^ a
      rw [← pow_add, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]; congr 1
      cases a with | zero => simp | succ k => simp only [Nat.add_sub_cancel]; ring
    have hza : z ^ a = (q ^ 2) ^ a * ((mu / mu')⁻¹) ^ a := mul_pow _ _ _
    have hsp : fockSqrtPoch q a ≠ 0 := fockSqrtPoch_ne_zero hq a
    have hqh_sum : qh ^ (m * (m + 1)) * qh ^ (m' * (m' + 1)) =
        qh ^ (m * (m + 1) + m' * (m' + 1)) := (zpow_add₀ hqh0 _ _).symm
    rw [hza]
    calc _ = (normFock qh)⁻¹ * (qh ^ (m * (m + 1)) * qh ^ (m' * (m' + 1))) *
          ((mu / lam)⁻¹ ^ a * (mu' / lam) ^ a) *
          (qh ^ (a ^ 2 + 2 * a) * qh ^ (a ^ 2)) * (-1 : ℂ) ^ a *
          polyP q a u * polyP q a v / (fockSqrtPoch q a * fockSqrtPoch q a) := by
            dsimp only [q, u, v]; ring
      _ = _ := by rw [hqh_sum, hlm, hqp]; field_simp [hsp]
  simp_rw [hterm, tsum_mul_left, polyP_bilinear_gen_fun hq hq0 hu hv hz]
  rw [fockV_def]; dsimp only [z, u, v]
  have hpow : ∀ (a b c : ℤ), 4 + a + b = 2 * c →
      q ^ 2 * (mu / mu')⁻¹ * (qh ^ a * qh ^ b) = (mu / mu')⁻¹ * q ^ c := fun a b c h => by
    have h1 : q ^ 2 = qh ^ (4 : ℤ) := by
      change (qh ^ 2) ^ 2 = qh ^ (4 : ℤ); rw [← pow_mul, show (4 : ℤ) =
        (4 : ℕ) by rfl, zpow_natCast]
    have h2 : q ^ c = qh ^ (2 * c) := by
      change (qh ^ 2) ^ c = _; rw [← zpow_natCast qh 2, ← zpow_mul]; rfl
    rw [h1, h2, ← zpow_add₀ hqh0, show qh ^ (4 : ℤ) * (mu / mu')⁻¹ * qh ^ (a + b) =
      (mu / mu')⁻¹ * (qh ^ (4 : ℤ) * qh ^ (a + b)) by ring, ← zpow_add₀ hqh0,
      show (4 : ℤ) + (a + b) = 2 * c by omega]
  have hp1 : q ^ 2 * (mu / mu')⁻¹ * qh ^ (2 * m + 1) * qh ^ (2 * m' + 1) =
      (mu / mu')⁻¹ * q ^ (3 + m + m') := by
    rw [mul_assoc (q ^ 2 * (mu / mu')⁻¹)]; exact hpow _ _ _ (by ring)
  have hp2 : q ^ 2 * (mu / mu')⁻¹ / (qh ^ (2 * m + 1) * qh ^ (2 * m' + 1)) =
      (mu / mu')⁻¹ * q ^ (1 - m - m') := by
    rw [div_eq_mul_inv, mul_inv, ← zpow_neg, ← zpow_neg]; exact hpow _ _ _ (by ring)
  have hp3 : q ^ 2 * (mu / mu')⁻¹ * qh ^ (2 * m + 1) / qh ^ (2 * m' + 1) =
      (mu / mu')⁻¹ * q ^ (2 + m - m') := by
    rw [div_eq_mul_inv, mul_assoc (q ^ 2 * (mu / mu')⁻¹), ← zpow_neg]; exact hpow _ _ _ (by ring)
  have hp4 : q ^ 2 * (mu / mu')⁻¹ * qh ^ (2 * m' + 1) / qh ^ (2 * m + 1) =
      (mu / mu')⁻¹ * q ^ (2 - m + m') := by
    rw [div_eq_mul_inv, mul_assoc (q ^ 2 * (mu / mu')⁻¹), ← zpow_neg]; exact hpow _ _ _ (by ring)
  have hp5 : (q ^ 2 * (mu / mu')⁻¹) ^ 2 / q ^ 2 = q ^ 2 * (mu / mu')⁻¹ ^ 2 := by
    field_simp [hq0]
  rw [hp1, hp2, hp3, hp4, hp5]; ring

/-- Normalisation at $x = 1$: $V_1(m, m') = \delta_{m,m'} / S_m$ for $m, m' \ge 0$ (eq. 4.39). -/
theorem fockV_one {qh : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (m m' : ℕ) :
    fockV qh 1 m m' = if m = m' then (fockS qh m)⁻¹ else 0 := by
  have h1 := fockV_eq_tsum (lam := 1) (mu := 1) (mu' := 1) hqh hqh0 one_ne_zero one_ne_zero
    one_ne_zero (by rw [div_one, norm_one]; exact norm_sq_lt_one hqh) (m : ℤ) (m' : ℤ)
  rw [div_one] at h1; rw [← h1, fock_completeness hqh hqh0 one_ne_zero one_ne_zero m m']
  split_ifs with h
  · subst h; rw [fockS_def, zpow_natCast, mul_inv, div_eq_mul_inv]
    congr 1; rw [← inv_pow, inv_neg, inv_one]
  · rfl

private lemma fockV_step_ratio {qh x : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (hx : x ≠ 0)
    (m n : ℤ) :
    ((qh ^ (2 * m + 1) - qh ^ (2 * n + 1) * (qh ^ 2 / x)) * fockV qh x (m - 1) n =
      (qh ^ (2 * n + 1) - qh ^ (2 * m + 1) * (qh ^ 2 / x)) * fockV qh x m (n - 1)) ∧
    ((1 - qh ^ (2 * m + 1) * qh ^ (2 * n + 1) * (qh ^ 2 / x)) * fockV qh x m (n + 1) =
      (qh ^ (2 * m + 1) * qh ^ (2 * n + 1) - qh ^ 2 / x) * fockV qh x (m - 1) n) := by
  set q := qh ^ 2; have hq : ‖q‖ < 1 := norm_sq_lt_one hqh; have hq2 : ‖q ^ 2‖ < 1 :=
    norm_sq_lt_one hq
  have hq0 : q ≠ 0 := pow_ne_zero 2 hqh0
  constructor
  · rw [fockV_def, fockV_def]
    have ha : x⁻¹ * q ^ (1 + m - n) * q ^ 2 = x⁻¹ * q ^ (3 + m - n) := by
      rw [← zpow_natCast q 2, mul_assoc, ← zpow_add₀ hq0]; congr 2; ring
    have hb : x⁻¹ * q ^ (1 - m + n) * q ^ 2 = x⁻¹ * q ^ (3 - m + n) := by
      rw [← zpow_natCast q 2, mul_assoc, ← zpow_add₀ hq0]; congr 2; ring
    rw [show 2 + (m - 1) - n = 1 + m - n by ring, show 2 - (m - 1) + n = 3 - m + n by ring,
      show 3 + (m - 1) + n = 2 + m + n by ring, show 1 - (m - 1) - n = 2 - m - n by ring,
      show 2 + m - (n - 1) = 3 + m - n by ring, show 2 - m + (n - 1) = 1 - m + n by ring,
      show 3 + m + (n - 1) = 2 + m + n by ring, show 1 - m - (n - 1) = 2 - m - n by ring]
    rw [qPochhammerInf_eq_mul_shift hq2 (x⁻¹ * q ^ (1 + m - n)), ha,
      qPochhammerInf_eq_mul_shift hq2 (x⁻¹ * q ^ (1 - m + n)), hb]
    have hcoeff : (qh ^ (2 * m + 1) - qh ^ (2 * n + 1) * (q / x)) *
        qh ^ ((m - 1) * (m - 1 + 1) + n * (n + 1)) * (1 - x⁻¹ * q ^ (1 + m - n)) =
        (qh ^ (2 * n + 1) - qh ^ (2 * m + 1) * (q / x)) *
        qh ^ (m * (m + 1) + (n - 1) * (n - 1 + 1)) * (1 - x⁻¹ * q ^ (1 - m + n)) := by
      have hp1 : q ^ (1 + m - n) = qh ^ (2 * m + 1) * (qh ^ (2 * n + 1))⁻¹ * q := by
        change (qh ^ 2) ^ (1 + m - n) = qh ^ (2 * m + 1) * (qh ^ (2 * n + 1))⁻¹ * qh ^ 2
        rw [← zpow_natCast qh 2, ← zpow_mul, ← zpow_neg, ← zpow_add₀ hqh0, ← zpow_add₀ hqh0]
        congr 1; ring
      have hp2 : q ^ (1 - m + n) = qh ^ (2 * n + 1) * (qh ^ (2 * m + 1))⁻¹ * q := by
        change (qh ^ 2) ^ (1 - m + n) = qh ^ (2 * n + 1) * (qh ^ (2 * m + 1))⁻¹ * qh ^ 2
        rw [← zpow_natCast qh 2, ← zpow_mul, ← zpow_neg, ← zpow_add₀ hqh0, ← zpow_add₀ hqh0]
        congr 1; ring
      have hp3 : qh ^ ((m - 1) * (m - 1 + 1) + n * (n + 1)) =
          qh ^ (m * (m + 1) + (n - 1) * (n - 1 + 1)) * qh ^ (2 * n + 1) *
            (qh ^ (2 * m + 1))⁻¹ := by
        rw [← zpow_neg, ← zpow_add₀ hqh0, ← zpow_add₀ hqh0]; congr 1; ring
      rw [hp1, hp2, hp3]; field_simp [zpow_ne_zero _ hqh0, hx]
    linear_combination (normFock qh)⁻¹ *
      (qPochhammerInf (x⁻¹ * q ^ (3 + m - n)) (q ^ 2) *
        qPochhammerInf (x⁻¹ * q ^ (3 - m + n)) (q ^ 2) *
        qPochhammerInf (x⁻¹ * q ^ (2 + m + n)) (q ^ 2) *
        qPochhammerInf (x⁻¹ * q ^ (2 - m - n)) (q ^ 2)) /
      qPochhammerInf (q ^ 2 * x⁻¹ ^ 2) (q ^ 2) * hcoeff
  · rw [fockV_def, fockV_def]
    have ha : x⁻¹ * q ^ (2 + m + n) * q ^ 2 = x⁻¹ * q ^ (4 + m + n) := by
      rw [← zpow_natCast q 2, mul_assoc, ← zpow_add₀ hq0]; congr 2; ring
    have hb : x⁻¹ * q ^ (-m - n) * q ^ 2 = x⁻¹ * q ^ (2 - m - n) := by
      rw [← zpow_natCast q 2, mul_assoc, ← zpow_add₀ hq0]; congr 2; ring
    rw [show 2 + m - (n + 1) = 1 + m - n by ring, show 2 - m + (n + 1) = 3 - m + n by ring,
      show 3 + m + (n + 1) = 4 + m + n by ring, show 1 - m - (n + 1) = -m - n by ring,
      show 2 + (m - 1) - n = 1 + m - n by ring, show 2 - (m - 1) + n = 3 - m + n by ring,
      show 3 + (m - 1) + n = 2 + m + n by ring, show 1 - (m - 1) - n = 2 - m - n by ring]
    rw [qPochhammerInf_eq_mul_shift hq2 (x⁻¹ * q ^ (-m - n)), hb,
      qPochhammerInf_eq_mul_shift hq2 (x⁻¹ * q ^ (2 + m + n)), ha]
    have hcoeff : (1 - qh ^ (2 * m + 1) * qh ^ (2 * n + 1) * (q / x)) *
        qh ^ (m * (m + 1) + (n + 1) * (n + 1 + 1)) * (1 - x⁻¹ * q ^ (-m - n)) =
        (qh ^ (2 * m + 1) * qh ^ (2 * n + 1) - q / x) *
        qh ^ ((m - 1) * (m - 1 + 1) + n * (n + 1)) * (1 - x⁻¹ * q ^ (2 + m + n)) := by
      have hp1 : q ^ (2 + m + n) = qh ^ (2 * m + 1) * qh ^ (2 * n + 1) * q := by
        change (qh ^ 2) ^ (2 + m + n) = qh ^ (2 * m + 1) * qh ^ (2 * n + 1) * qh ^ 2
        rw [← zpow_natCast qh 2, ← zpow_mul, ← zpow_add₀ hqh0, ← zpow_add₀ hqh0]; congr 1; ring
      have hp2 : q ^ (-m - n) = (qh ^ (2 * m + 1) * qh ^ (2 * n + 1))⁻¹ * q := by
        change (qh ^ 2) ^ (-m - n) = (qh ^ (2 * m + 1) * qh ^ (2 * n + 1))⁻¹ * qh ^ 2
        rw [← zpow_natCast qh 2, ← zpow_mul, ← zpow_add₀ hqh0, ← zpow_neg, ← zpow_add₀ hqh0]
        congr 1; ring
      have hp3 : qh ^ (m * (m + 1) + (n + 1) * (n + 1 + 1)) =
          qh ^ ((m - 1) * (m - 1 + 1) + n * (n + 1)) * (qh ^ (2 * m + 1) * qh ^ (2 * n + 1)) := by
        rw [← zpow_add₀ hqh0, ← zpow_add₀ hqh0]; congr 1; ring
      rw [hp1, hp2, hp3]; field_simp [zpow_ne_zero _ hqh0, hx]
    linear_combination (normFock qh)⁻¹ *
      (qPochhammerInf (x⁻¹ * q ^ (1 + m - n)) (q ^ 2) *
        qPochhammerInf (x⁻¹ * q ^ (3 - m + n)) (q ^ 2) *
        qPochhammerInf (x⁻¹ * q ^ (4 + m + n)) (q ^ 2) *
        qPochhammerInf (x⁻¹ * q ^ (2 - m - n)) (q ^ 2)) /
      qPochhammerInf (q ^ 2 * x⁻¹ ^ 2) (q ^ 2) * hcoeff

/-- `fockV` satisfies the difference recursion `SatisfiesVReq` (`req`) with $A_n = 1$, $B_m = -1$
($\varepsilon = -1$) along $\xi_m = q^{m+1/2}$. -/
theorem fockV_satisfiesVReq {qh : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (μ μ' : ℂˣ) :
    SatisfiesVReq (Units.mk0 (qh ^ 2) (pow_ne_zero 2 hqh0)) μ μ'
      (fun m => Units.mk0 (qh ^ (2 * m + 1)) (zpow_ne_zero _ hqh0))
      (fun _ => 1) (fun _ => -1) (fockV qh ((μ : ℂ) / (μ' : ℂ))) := by
  have hx : (μ : ℂ) / (μ' : ℂ) ≠ 0 := div_ne_zero μ.ne_zero μ'.ne_zero
  have hlam : qh ^ 2 * (μ' : ℂ) / (μ : ℂ) = qh ^ 2 / ((μ : ℂ) / (μ' : ℂ)) := by
    field_simp [μ.ne_zero, μ'.ne_zero]
  refine ⟨fun m n => ?_, fun m n => ?_⟩
  · have h := (fockV_step_ratio hqh hqh0 hx m n).1
    simp only [Units.val_mk0, hlam]; linear_combination h
  · have h := (fockV_step_ratio hqh hqh0 hx m n).2
    simp only [Units.val_mk0, hlam]; linear_combination -h

/-- Diagonal Fock weight $\overline{V}_z(m, m') = V_{-q/z}(m, m')$ (eq. `F-V-2`, L1366). -/
noncomputable def fockVBar (qh z : ℂ) (m m' : ℤ) : ℂ :=
  fockV qh (-(qh ^ 2) / z) m m'

theorem fockVBar_def (qh z : ℂ) (m m' : ℤ) :
    fockVBar qh z m m' = fockV qh (-(qh ^ 2) / z) m m' := by rfl

/-- `fockVBar` satisfies the diagonal difference relations `SatisfiesVBarReq` (`oV4`) with
$\varepsilon = -1$ (eq. `F-V-2`). -/
theorem fockVBar_satisfiesVBarReq {qh : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (z : ℂˣ) :
    SatisfiesVBarReq (-1 : ℂˣ) z
      (fun m => Units.mk0 (qh ^ (2 * m + 1)) (zpow_ne_zero _ hqh0)) (fockVBar qh z) := by
  set qU : ℂˣ := Units.mk0 (qh ^ 2) (pow_ne_zero 2 hqh0)
  have hreq := fockV_satisfiesVReq hqh hqh0 (-qU) z
  have hdiv : (((-qU : ℂˣ) : ℂ) / (z : ℂ)) = -(qh ^ 2) / (z : ℂ) := by
    simp [qU]
  rw [hdiv] at hreq
  exact vBarReq_of_vReq (ε := (-1 : ℂˣ)) (z := z) (by ext; simp)
    (by
      simp only [qU, Units.val_mk0, Units.val_neg, Units.val_one]
      field_simp [pow_ne_zero 2 hqh0])
    hreq

/-- Inversion relation $V_z(m, m') V_{q^2/z}(m, m') = N_F^{-2}
\frac{(z, q^2/z; q)_\infty}{(-z/q, -q/z; q)_\infty}$ for all $m, m' \in \mathbb{Z}$ (`myinv`,
  4.41). -/
theorem fockV_inversion {qh z : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (hz : z ≠ 0)
    (h1 : qPochhammerInf (qh ^ 2 / z) (qh ^ 2) ≠ 0)
    (h2 : qPochhammerInf (z / qh ^ 2) (qh ^ 2) ≠ 0) (m m' : ℤ) :
    fockV qh z m m' * fockV qh ((qh ^ 2) ^ 2 / z) m m' =
      (normFock qh)⁻¹ ^ 2 *
        (qPochhammerInf z (qh ^ 2) * qPochhammerInf ((qh ^ 2) ^ 2 / z) (qh ^ 2) /
          (qPochhammerInf (-z / qh ^ 2) (qh ^ 2) * qPochhammerInf (-(qh ^ 2) / z) (qh ^ 2))) := by
  set q := qh ^ 2; have hq : ‖q‖ < 1 := norm_sq_lt_one hqh
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one hq
  have hq0 : q ≠ 0 := pow_ne_zero 2 hqh0; have hq2_0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  set F : ℂ → ℂ := fun w => qPochhammerInf w (q ^ 2) * qPochhammerInf (q ^ 2 / w) (q ^ 2)
  have hshift : ∀ (w : ℂ) (k : ℤ), w ≠ 0 →
      F ((q ^ 2) ^ k * w) * F ((q ^ 2) ^ (-k) * w) = q ^ (-(2 * k ^ 2)) * F w ^ 2 :=
    fun w k hw => by
      dsimp only [F]
      rw [qPochhammerInf_theta_shift hq2 hq2_0 hw k, qPochhammerInf_theta_shift hq2 hq2_0 hw (-k)]
      have hdvd : (2 : ℤ) ∣ k * (k - 1) := by
        rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact ⟨j * (j + j - 1), by ring⟩
        · exact ⟨(2 * j + 1) * j, by ring⟩
      have hdvd' : (2 : ℤ) ∣ (-k) * (-k - 1) := by
        rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact ⟨-j * (-(j + j) - 1), by ring⟩
        · exact ⟨-(2 * j + 1) * (-j - 1), by ring⟩
      have h1' : (-1 : ℂ) ^ k * (-1 : ℂ) ^ (-k) = 1 := by
        rw [← zpow_add₀ (neg_ne_zero.mpr one_ne_zero), add_neg_cancel, zpow_zero]
      have h2' : w ^ (-k) * w ^ (- -k) = 1 := by
        rw [← zpow_add₀ hw, neg_neg, neg_add_cancel, zpow_zero]
      have h3' : (q ^ 2) ^ (-(k * (k - 1) / 2)) * (q ^ 2) ^ (-((-k) * (-k - 1) / 2)) =
          q ^ (-(2 * k ^ 2)) := by
        rw [← zpow_add₀ hq2_0, ← zpow_natCast q 2, ← zpow_mul]; congr 1
        have ea := Int.mul_ediv_cancel' hdvd; have eb := Int.mul_ediv_cancel' hdvd'
        push_cast; linarith [show k * (k - 1) + (-k) * (-k - 1) = 2 * k ^ 2 by ring]
      calc _ = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ (-k)) * (w ^ (-k) * w ^ (- -k)) *
            ((q ^ 2) ^ (-(k * (k - 1) / 2)) * (q ^ 2) ^ (-((-k) * (-k - 1) / 2))) *
            (qPochhammerInf w (q ^ 2) * qPochhammerInf (q ^ 2 / w) (q ^ 2)) ^ 2 := by ring
        _ = _ := by rw [h1', h2', h3', one_mul, one_mul]
  have hshift1 : ∀ (w : ℂ) (k : ℤ), w ≠ 0 →
      F ((q ^ 2) ^ (k + 1) * w) * F ((q ^ 2) ^ (-k) * w) =
        q ^ (-(2 * k ^ 2 + 2 * k)) * (F (q ^ 2 * w) * F w) := fun w k hw => by
    have hF1 : F (q ^ 2 * w) = -w⁻¹ * F w := by
      have := qPochhammerInf_theta_shift hq2 hq2_0 hw 1
      simpa [F] using this
    dsimp only [F] at hF1 ⊢
    rw [qPochhammerInf_theta_shift hq2 hq2_0 hw (k + 1),
      qPochhammerInf_theta_shift hq2 hq2_0 hw (-k), hF1]
    have hdvd1 : (2 : ℤ) ∣ (k + 1) * k := by
      rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨(j + j + 1) * j, by ring⟩
      · exact ⟨(j + 1) * (2 * j + 1), by ring⟩
    have hdvd2 : (2 : ℤ) ∣ (-k) * (-k - 1) := by
      rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨-j * (-(j + j) - 1), by ring⟩
      · exact ⟨-(2 * j + 1) * (-j - 1), by ring⟩
    have h1' : (-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ (-k) = -1 := by
      rw [← zpow_add₀ (neg_ne_zero.mpr one_ne_zero), show k + 1 + -k = 1 by ring, zpow_one]
    have h2' : w ^ (-(k + 1)) * w ^ (- -k) = w⁻¹ := by
      rw [← zpow_add₀ hw, show -(k + 1) + - -k = -1 by ring, zpow_neg_one]
    have h3' : (q ^ 2) ^ (-((k + 1) * (k + 1 - 1) / 2)) * (q ^ 2) ^ (-((-k) * (-k - 1) / 2)) =
        q ^ (-(2 * k ^ 2 + 2 * k)) := by
      rw [← zpow_add₀ hq2_0, ← zpow_natCast q 2, ← zpow_mul]; congr 1
      have ea := Int.mul_ediv_cancel' hdvd1; have eb := Int.mul_ediv_cancel' hdvd2
      rw [show (k + 1) * (k + 1 - 1) = (k + 1) * k by ring]
      push_cast; linarith [show (k + 1) * k + (-k) * (-k - 1) = 2 * k ^ 2 + 2 * k by ring]
    calc _ = ((-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ (-k)) * (w ^ (-(k + 1)) * w ^ (- -k)) *
          ((q ^ 2) ^ (-((k + 1) * (k + 1 - 1) / 2)) * (q ^ 2) ^ (-((-k) * (-k - 1) / 2))) *
          (qPochhammerInf w (q ^ 2) * qPochhammerInf (q ^ 2 / w) (q ^ 2)) ^ 2 := by ring
      _ = _ := by rw [h1', h2', h3']; ring
  have hnum_eq : qh ^ (m * (m + 1) + m' * (m' + 1)) * qh ^ (m * (m + 1) + m' * (m' + 1)) *
      (F (z⁻¹ * q ^ (2 + m - m')) * F (z⁻¹ * q ^ (2 - m + m')) *
        F (z⁻¹ * q ^ (3 + m + m')) * F (z⁻¹ * q ^ (1 - m - m'))) =
      F (q ^ 2 / z) ^ 2 * (F (q ^ 3 / z) * F (q / z)) := by
    have hq_exp : qh ^ (m * (m + 1) + m' * (m' + 1)) * qh ^ (m * (m + 1) + m' * (m' + 1)) =
        q ^ (m * (m + 1) + m' * (m' + 1)) := by
      change _ = (qh ^ 2) ^ (m * (m + 1) + m' * (m' + 1))
      rw [← zpow_add₀ hqh0, ← zpow_natCast qh 2, ← zpow_mul]; congr 1; push_cast; ring
    rw [hq_exp]
    have hq2z : q ^ 2 / z ≠ 0 := div_ne_zero hq2_0 hz
    have hqz : q / z ≠ 0 := div_ne_zero hq0 hz
    have hq3z : q ^ 2 * (q / z) = q ^ 3 / z := by ring
    have hq2p : ∀ (e s : ℤ), e = 2 * s + 2 → z⁻¹ * q ^ e = (q ^ 2) ^ s * (q ^ 2 / z) := by
      intro e s he
      rw [he, zpow_add₀ hq0, zpow_mul, show q ^ (2 : ℤ) = q ^ 2 from zpow_ofNat q 2]; ring
    have hq1p : ∀ (e s : ℤ), e = 2 * s + 1 → z⁻¹ * q ^ e = (q ^ 2) ^ s * (q / z) := by
      intro e s he
      rw [he, zpow_add_one₀ hq0, zpow_mul, show q ^ (2 : ℤ) = q ^ 2 from zpow_ofNat q 2]; ring
    rcases Int.even_or_odd (m - m') with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hsum_ev : ∃ l : ℤ, m + m' = 2 * l := ⟨m' + j, by omega⟩
      obtain ⟨l, hl⟩ := hsum_ev
      rw [hq2p _ j (by omega), hq2p _ (-j) (by omega), hq1p _ (l + 1) (by omega),
        hq1p _ (-l) (by omega), mul_assoc (F _ * F _), hshift _ j hq2z, hshift1 _ l hqz, hq3z]
      have hexp : q ^ (m * (m + 1) + m' * (m' + 1)) * q ^ (-(2 * j ^ 2)) *
          q ^ (-(2 * l ^ 2 + 2 * l)) = 1 := by
        rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]
        have hm : m = l + j := by omega
        have hm' : m' = l - j := by omega
        rw [hm, hm', show (l + j) * (l + j + 1) + (l - j) * (l - j + 1) + -(2 * j ^ 2) +
          -(2 * l ^ 2 + 2 * l) = 0 by ring, zpow_zero]
      linear_combination F (q ^ 2 / z) ^ 2 * (F (q ^ 3 / z) * F (q / z)) * hexp
    · have hsum_od : ∃ l : ℤ, m + m' = 2 * l + 1 := ⟨m' + j, by omega⟩
      obtain ⟨l, hl⟩ := hsum_od
      rw [hq1p _ (j + 1) (by omega), hq1p _ (-j) (by omega), hq2p _ (l + 1) (by omega),
        hq2p _ (-(l + 1)) (by omega), mul_assoc (F _ * F _), hshift1 _ j hqz,
        hshift _ (l + 1) hq2z, hq3z]
      have hexp : q ^ (m * (m + 1) + m' * (m' + 1)) * q ^ (-(2 * j ^ 2 + 2 * j)) *
          q ^ (-(2 * (l + 1) ^ 2)) = 1 := by
        rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]
        have hm : m = l + j + 1 := by omega
        have hm' : m' = l - j := by omega
        rw [hm, hm', show (l + j + 1) * (l + j + 1 + 1) + (l - j) * (l - j + 1) +
          -(2 * j ^ 2 + 2 * j) + -(2 * (l + 1) ^ 2) = 0 by ring, zpow_zero]
      linear_combination F (q ^ 2 / z) ^ 2 * (F (q ^ 3 / z) * F (q / z)) * hexp
  have hFprod : F (q ^ 2 / z) ^ 2 * (F (q ^ 3 / z) * F (q / z)) =
      qPochhammerInf (q / z) q * qPochhammerInf (q ^ 2 / z) q *
        qPochhammerInf (z / q) q * qPochhammerInf z q := by
    dsimp only [F]
    rw [show q ^ 2 / (q ^ 2 / z) = z by field_simp [hq0, hz],
      show q ^ 2 / (q ^ 3 / z) = z / q by field_simp [hq0, hz],
      show q ^ 2 / (q / z) = q * z by field_simp [hq0, hz],
      qPochhammerInf_eq_mul_sq hq (q / z), qPochhammerInf_eq_mul_sq hq (q ^ 2 / z),
      qPochhammerInf_eq_mul_sq hq (z / q), qPochhammerInf_eq_mul_sq hq z,
      show q / z * q = q ^ 2 / z by ring, show q ^ 2 / z * q = q ^ 3 / z by ring,
      show z / q * q = z by field_simp [hq0], show z * q = q * z by ring]
    ring
  have hden1 : qPochhammerInf (q ^ 2 * z⁻¹ ^ 2) (q ^ 2) =
      qPochhammerInf (q / z) q * qPochhammerInf (-q / z) q := by
    rw [show q ^ 2 * z⁻¹ ^ 2 = (q / z) ^ 2 by rw [div_eq_mul_inv, mul_pow],
      QCalculus.qPochhammerInf_sq_eq_mul_neg (q / z) hq, neg_div]
  have hden2 : qPochhammerInf (q ^ 2 * (q ^ 2 / z)⁻¹ ^ 2) (q ^ 2) =
      qPochhammerInf (z / q) q * qPochhammerInf (-z / q) q := by
    rw [show q ^ 2 * (q ^ 2 / z)⁻¹ ^ 2 = (z / q) ^ 2 by field_simp [hq0, hz],
      QCalculus.qPochhammerInf_sq_eq_mul_neg (z / q) hq, neg_div]
  rw [fockV_def, fockV_def]
  have hr : ∀ a b : ℤ, a + b = 4 → (q ^ 2 / z)⁻¹ * q ^ a = q ^ 2 / (z⁻¹ * q ^ b) :=
    fun a b hab => by
    have hq2z' : q ^ (2 : ℤ) = q ^ 2 := zpow_ofNat q 2
    have h1 : (q ^ 2 / z)⁻¹ * q ^ a = z * (q ^ (-(2 : ℤ)) * q ^ a) := by
      rw [inv_div, div_eq_mul_inv, zpow_neg, hq2z']; ring
    have h2 : q ^ 2 / (z⁻¹ * q ^ b) = z * (q ^ (2 : ℤ) * q ^ (-b)) := by
      rw [div_eq_mul_inv, mul_inv, inv_inv, zpow_neg, hq2z']; ring
    rw [h1, h2, ← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 2; omega
  have hr1 := hr (2 + m - m') (2 - m + m') (by ring)
  have hr2 := hr (2 - m + m') (2 + m - m') (by ring)
  have hr3 := hr (3 + m + m') (1 - m - m') (by ring)
  have hr4 := hr (1 - m - m') (3 + m + m') (by ring)
  change ((normFock qh)⁻¹ * qh ^ (m * (m + 1) + m' * (m' + 1)) *
      (qPochhammerInf (z⁻¹ * q ^ (2 + m - m')) (q ^ 2) *
        qPochhammerInf (z⁻¹ * q ^ (2 - m + m')) (q ^ 2) *
        qPochhammerInf (z⁻¹ * q ^ (3 + m + m')) (q ^ 2) *
        qPochhammerInf (z⁻¹ * q ^ (1 - m - m')) (q ^ 2)) /
      qPochhammerInf (q ^ 2 * z⁻¹ ^ 2) (q ^ 2)) *
    ((normFock qh)⁻¹ * qh ^ (m * (m + 1) + m' * (m' + 1)) *
      (qPochhammerInf ((q ^ 2 / z)⁻¹ * q ^ (2 + m - m')) (q ^ 2) *
        qPochhammerInf ((q ^ 2 / z)⁻¹ * q ^ (2 - m + m')) (q ^ 2) *
        qPochhammerInf ((q ^ 2 / z)⁻¹ * q ^ (3 + m + m')) (q ^ 2) *
        qPochhammerInf ((q ^ 2 / z)⁻¹ * q ^ (1 - m - m')) (q ^ 2)) /
      qPochhammerInf (q ^ 2 * (q ^ 2 / z)⁻¹ ^ 2) (q ^ 2)) = _
  rw [hr1, hr2, hr3, hr4, hden1, hden2]
  have hlhs : ((normFock qh)⁻¹ * qh ^ (m * (m + 1) + m' * (m' + 1)) *
        (qPochhammerInf (z⁻¹ * q ^ (2 + m - m')) (q ^ 2) *
          qPochhammerInf (z⁻¹ * q ^ (2 - m + m')) (q ^ 2) *
          qPochhammerInf (z⁻¹ * q ^ (3 + m + m')) (q ^ 2) *
          qPochhammerInf (z⁻¹ * q ^ (1 - m - m')) (q ^ 2)) /
        (qPochhammerInf (q / z) q * qPochhammerInf (-q / z) q)) *
      ((normFock qh)⁻¹ * qh ^ (m * (m + 1) + m' * (m' + 1)) *
        (qPochhammerInf (q ^ 2 / (z⁻¹ * q ^ (2 - m + m'))) (q ^ 2) *
          qPochhammerInf (q ^ 2 / (z⁻¹ * q ^ (2 + m - m'))) (q ^ 2) *
          qPochhammerInf (q ^ 2 / (z⁻¹ * q ^ (1 - m - m'))) (q ^ 2) *
          qPochhammerInf (q ^ 2 / (z⁻¹ * q ^ (3 + m + m'))) (q ^ 2)) /
        (qPochhammerInf (z / q) q * qPochhammerInf (-z / q) q)) =
      (normFock qh)⁻¹ ^ 2 *
        (qh ^ (m * (m + 1) + m' * (m' + 1)) * qh ^ (m * (m + 1) + m' * (m' + 1)) *
          (F (z⁻¹ * q ^ (2 + m - m')) * F (z⁻¹ * q ^ (2 - m + m')) *
            F (z⁻¹ * q ^ (3 + m + m')) * F (z⁻¹ * q ^ (1 - m - m')))) /
        (qPochhammerInf (q / z) q * qPochhammerInf (-q / z) q *
          (qPochhammerInf (z / q) q * qPochhammerInf (-z / q) q)) := by dsimp only [F]; ring
  rw [hlhs, hnum_eq, hFprod]; field_simp [h1, h2]

/-! ### Section 4.4.3: Exponential Decay of `fockV` and Summation Formula (`F-sum`, eq. 4.40) -/

private lemma qPochhammerInf_neg_shift_bound {Q : ℂ} (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) {a : ℂ}
    (ha : a ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      ‖qPochhammerInf (a * Q ^ (-(k : ℤ))) Q‖ ≤
        C * ‖a‖ ^ k * ‖Q‖ ^ (-((k : ℤ) * ((k : ℤ) + 1) / 2)) := by
  have hpos : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
  refine ⟨‖qPochhammerInf a Q‖ * Real.exp (‖a⁻¹ * Q‖ / (1 - ‖Q‖)), by positivity, fun k => ?_⟩
  have hprod : ∀ m : ℕ, qPochhammerInf (a * Q ^ (-(m : ℤ))) Q =
      qPochhammer (a * Q ^ (-(m : ℤ))) Q m * qPochhammerInf a Q := fun m => by
    induction m with
    | zero => simp
    | succ n ih =>
      rw [show -((n + 1 : ℕ) : ℤ) = -(n : ℤ) + -1 by push_cast; ring, zpow_add₀ hQ0, zpow_neg_one,
        ← mul_assoc, qPochhammerInf_eq_mul_shift hQ, qPochhammer_succ_left]
      have hc : a * Q ^ (-(n : ℤ)) * Q⁻¹ * Q = a * Q ^ (-(n : ℤ)) := by
        rw [mul_assoc, inv_mul_cancel₀ hQ0, mul_one]
      rw [hc, ih]; ring
  have hrev : ∀ m : ℕ, qPochhammer (a * Q ^ (-(m : ℤ))) Q m =
      (-a) ^ m * Q ^ (-((m : ℤ) * ((m : ℤ) + 1) / 2)) * qPochhammer (a⁻¹ * Q) Q m := fun m => by
    induction m with
    | zero => simp
    | succ n ih =>
      rw [show -((n + 1 : ℕ) : ℤ) = -(n : ℤ) + -1 by push_cast; ring, zpow_add₀ hQ0, zpow_neg_one,
        ← mul_assoc, qPochhammer_succ_left,
        show a * Q ^ (-(n : ℤ)) * Q⁻¹ * Q = a * Q ^ (-(n : ℤ)) by
          rw [mul_assoc, inv_mul_cancel₀ hQ0, mul_one], ih, qPochhammer_succ, pow_succ]
      have hfac : 1 - a * Q ^ (-(n : ℤ)) * Q⁻¹ =
          (-a) * Q ^ (-((n : ℤ) + 1)) * (1 - a⁻¹ * Q * Q ^ n) := by
        rw [show -((n : ℤ) + 1) = -(n : ℤ) + -1 by ring, zpow_add₀ hQ0, zpow_neg_one, mul_sub,
          mul_one, ← zpow_natCast Q n]
        have hc : (-a) * (Q ^ (-(n : ℤ)) * Q⁻¹) * (a⁻¹ * Q * Q ^ (n : ℤ)) = -1 := by
          calc _ = -(a * a⁻¹) * (Q⁻¹ * Q) * (Q ^ (-(n : ℤ)) * Q ^ (n : ℤ)) := by ring
            _ = -1 := by
              rw [mul_inv_cancel₀ ha, inv_mul_cancel₀ hQ0, ← zpow_add₀ hQ0, neg_add_cancel,
                zpow_zero]; ring
        linear_combination hc
      have hdiv : ((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) + 1) / 2 =
          (n : ℤ) * ((n : ℤ) + 1) / 2 + ((n : ℤ) + 1) := by
        rw [show ((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) + 1) =
            (n : ℤ) * ((n : ℤ) + 1) + 2 * ((n : ℤ) + 1) by push_cast; ring,
          Int.add_mul_ediv_left _ _ two_ne_zero]
      rw [hfac, hdiv, show -((n : ℤ) * ((n : ℤ) + 1) / 2 + ((n : ℤ) + 1)) =
        -((n : ℤ) * ((n : ℤ) + 1) / 2) + -((n : ℤ) + 1) by ring, zpow_add₀ hQ0]; ring
  rw [hprod k, hrev k, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_zpow]
  have hb := QCalculus.norm_qPochhammer_le_exp (a⁻¹ * Q) hQ k
  calc _ = (‖qPochhammerInf a Q‖ * ‖qPochhammer (a⁻¹ * Q) Q k‖) * ‖a‖ ^ k *
          ‖Q‖ ^ (-((k : ℤ) * ((k : ℤ) + 1) / 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb (norm_nonneg _)) (pow_nonneg (norm_nonneg _) _))
        (zpow_nonneg (norm_nonneg _) _)

theorem fockV_decay {qh y : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (hy : y ≠ 0) (m'' : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ‖fockV qh y m m''‖ ≤ C * (‖qh ^ 2‖ / ‖y‖) ^ m := by
  set q := qh ^ 2; have hq : ‖q‖ < 1 := norm_sq_lt_one hqh; have hq2 : ‖q ^ 2‖ < 1 :=
    norm_sq_lt_one hq
  have hq0 : q ≠ 0 := pow_ne_zero 2 hqh0; have hq2_0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0; have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  obtain ⟨C1e, hC1e, h1e⟩ := qPochhammerInf_neg_shift_bound hq2 hq2_0
    (mul_ne_zero (inv_ne_zero hy) (zpow_ne_zero (2 + m'') hq0))
  obtain ⟨C2e, hC2e, h2e⟩ := qPochhammerInf_neg_shift_bound hq2 hq2_0
    (mul_ne_zero (inv_ne_zero hy) (zpow_ne_zero (1 - m'') hq0))
  obtain ⟨C1o, hC1o, h1o⟩ := qPochhammerInf_neg_shift_bound hq2 hq2_0
    (mul_ne_zero (inv_ne_zero hy) (zpow_ne_zero (1 + m'') hq0))
  obtain ⟨C2o, hC2o, h2o⟩ := qPochhammerInf_neg_shift_bound hq2 hq2_0
    (mul_ne_zero (inv_ne_zero hy) (zpow_ne_zero (-m'') hq0))
  set E1 : ℝ := Real.exp (‖y⁻¹ * q ^ (2 - m'')‖ / (1 - ‖q ^ 2‖))
  set E2 : ℝ := Real.exp (‖y⁻¹ * q ^ (3 + m'')‖ / (1 - ‖q ^ 2‖))
  set K : ℝ := ‖(normFock qh)⁻¹‖ * ‖qh ^ (m'' * (m'' + 1))‖ * E1 * E2 /
    ‖qPochhammerInf (q ^ 2 * y⁻¹ ^ 2) (q ^ 2)‖
  refine ⟨K * max (C1e * C2e) (C1o * C2o * ‖y‖), by positivity, fun m => ?_⟩
  rw [fockV_def, zpow_add₀ hqh0]
  have hnorm_eq : ‖(normFock qh)⁻¹ * (qh ^ ((m : ℤ) * ((m : ℤ) + 1)) * qh ^ (m'' * (m'' + 1))) *
      (qPochhammerInf (y⁻¹ * q ^ (2 + (m : ℤ) - m'')) (q ^ 2) *
        qPochhammerInf (y⁻¹ * q ^ (2 - (m : ℤ) + m'')) (q ^ 2) *
        qPochhammerInf (y⁻¹ * q ^ (3 + (m : ℤ) + m'')) (q ^ 2) *
        qPochhammerInf (y⁻¹ * q ^ (1 - (m : ℤ) - m'')) (q ^ 2)) /
      qPochhammerInf (q ^ 2 * y⁻¹ ^ 2) (q ^ 2)‖ =
      ‖(normFock qh)⁻¹‖ * ‖qh ^ (m'' * (m'' + 1))‖ *
        ‖qPochhammerInf (y⁻¹ * q ^ (2 + (m : ℤ) - m'')) (q ^ 2)‖ *
        ‖qPochhammerInf (y⁻¹ * q ^ (3 + (m : ℤ) + m'')) (q ^ 2)‖ /
        ‖qPochhammerInf (q ^ 2 * y⁻¹ ^ 2) (q ^ 2)‖ *
        (‖qh ^ ((m : ℤ) * ((m : ℤ) + 1))‖ *
          (‖qPochhammerInf (y⁻¹ * q ^ (2 - (m : ℤ) + m'')) (q ^ 2)‖ *
            ‖qPochhammerInf (y⁻¹ * q ^ (1 - (m : ℤ) - m'')) (q ^ 2)‖)) := by
    simp only [norm_div, norm_mul]; ring
  rw [hnorm_eq]
  have hE1 : ‖qPochhammerInf (y⁻¹ * q ^ (2 + (m : ℤ) - m'')) (q ^ 2)‖ ≤ E1 := by
    refine le_trans (qPochhammerInf_norm_bound hq2 _) (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr hq2.le)))
    rw [show y⁻¹ * q ^ (2 + (m : ℤ) - m'') = (y⁻¹ * q ^ (2 - m'')) * q ^ m by
      rw [← zpow_natCast q m, mul_assoc, ← zpow_add₀ hq0]; congr 2; ring, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)
  have hE2 : ‖qPochhammerInf (y⁻¹ * q ^ (3 + (m : ℤ) + m'')) (q ^ 2)‖ ≤ E2 := by
    refine le_trans (qPochhammerInf_norm_bound hq2 _) (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr hq2.le)))
    rw [show y⁻¹ * q ^ (3 + (m : ℤ) + m'') = (y⁻¹ * q ^ (3 + m'')) * q ^ m by
      rw [← zpow_natCast q m, mul_assoc, ← zpow_add₀ hq0]; congr 2; ring, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)
  have hK : ‖(normFock qh)⁻¹‖ * ‖qh ^ (m'' * (m'' + 1))‖ *
      ‖qPochhammerInf (y⁻¹ * q ^ (2 + (m : ℤ) - m'')) (q ^ 2)‖ *
      ‖qPochhammerInf (y⁻¹ * q ^ (3 + (m : ℤ) + m'')) (q ^ 2)‖ /
      ‖qPochhammerInf (q ^ 2 * y⁻¹ ^ 2) (q ^ 2)‖ ≤ K := by
    dsimp only [K]
    exact div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hE1 (by positivity))
      hE2 (norm_nonneg _) (by positivity)) (norm_nonneg _)
  have hgrow : ‖qh ^ ((m : ℤ) * ((m : ℤ) + 1))‖ *
      (‖qPochhammerInf (y⁻¹ * q ^ (2 - (m : ℤ) + m'')) (q ^ 2)‖ *
        ‖qPochhammerInf (y⁻¹ * q ^ (1 - (m : ℤ) - m'')) (q ^ 2)‖) ≤
      max (C1e * C2e) (C1o * C2o * ‖y‖) * (‖q‖ / ‖y‖) ^ m := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have ha1 : y⁻¹ * q ^ (2 - ((k + k : ℕ) : ℤ) + m'') =
          (y⁻¹ * q ^ (2 + m'')) * (q ^ 2) ^ (-(k : ℤ)) := by
        rw [← zpow_natCast q 2, ← zpow_mul, mul_assoc, ← zpow_add₀ hq0]; congr 2; push_cast; ring
      have ha2 : y⁻¹ * q ^ (1 - ((k + k : ℕ) : ℤ) - m'') =
          (y⁻¹ * q ^ (1 - m'')) * (q ^ 2) ^ (-(k : ℤ)) := by
        rw [← zpow_natCast q 2, ← zpow_mul, mul_assoc, ← zpow_add₀ hq0]; congr 2; push_cast; ring
      rw [ha1, ha2]
      have hmul := mul_le_mul (h1e k) (h2e k) (norm_nonneg _) (by positivity)
      have hcalc : ‖qh ^ (((k + k : ℕ) : ℤ) * (((k + k : ℕ) : ℤ) + 1))‖ *
          ((C1e * ‖y⁻¹ * q ^ (2 + m'')‖ ^ k * ‖q ^ 2‖ ^ (-((k : ℤ) * ((k : ℤ) + 1) / 2))) *
          (C2e * ‖y⁻¹ * q ^ (1 - m'')‖ ^ k * ‖q ^ 2‖ ^ (-((k : ℤ) * ((k : ℤ) + 1) / 2)))) =
          C1e * C2e * (‖q‖ / ‖y‖) ^ (k + k) := by
        have hqh_n : ‖qh ^ (((k + k : ℕ) : ℤ) * (((k + k : ℕ) : ℤ) + 1))‖ =
            ‖q‖ ^ ((2 * (k : ℤ) ^ 2 + (k : ℤ))) := by
          rw [norm_zpow, show ‖q‖ = ‖qh‖ ^ 2 by rw [← norm_pow], ← zpow_natCast ‖qh‖ 2,
            ← zpow_mul]; congr 1; push_cast; ring
        have hqp : ‖q‖ ^ (2 * (k : ℤ) ^ 2 + k) *
            ((‖q‖ ^ (2 + m'')) ^ k * (‖q‖ ^ (1 - m'')) ^ k) *
            (‖q ^ 2‖ ^ (-((k : ℤ) * ((k : ℤ) + 1) / 2)) *
              ‖q ^ 2‖ ^ (-((k : ℤ) * ((k : ℤ) + 1) / 2))) = ‖q‖ ^ (k + k) := by
          have hdvd : (2 : ℤ) ∣ (k : ℤ) * ((k : ℤ) + 1) := by
            rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
            · exact ⟨(j : ℤ) * (2 * j + 1), by push_cast; ring⟩
            · exact ⟨(2 * (j : ℤ) + 1) * (j + 1), by push_cast; ring⟩
          have hnq2 : ‖q ^ 2‖ = ‖q‖ ^ 2 := norm_pow q 2
          rw [← zpow_natCast _ k, ← zpow_natCast _ k, ← zpow_mul, ← zpow_mul, hnq2,
            ← zpow_natCast ‖q‖ 2, ← zpow_mul, ← zpow_add₀ hqpos.ne',
            ← zpow_add₀ hqpos.ne', ← zpow_add₀ hqpos.ne', ← zpow_add₀ hqpos.ne',
            ← zpow_natCast ‖q‖ (k + k)]
          congr 1; have := Int.mul_ediv_cancel' hdvd; push_cast; linarith
        have hyp : ‖y‖⁻¹ ^ k * ‖y‖⁻¹ ^ k = ‖y‖⁻¹ ^ (k + k) := (pow_add _ k k).symm
        rw [hqh_n, norm_mul, norm_mul, norm_inv, norm_zpow, norm_zpow, mul_pow, mul_pow,
          div_eq_mul_inv, mul_pow]
        calc _ = C1e * C2e * (‖y‖⁻¹ ^ k * ‖y‖⁻¹ ^ k) *
              (‖q‖ ^ (2 * (k : ℤ) ^ 2 + k) * ((‖q‖ ^ (2 + m'')) ^ k * (‖q‖ ^ (1 - m'')) ^ k) *
                (‖q ^ 2‖ ^ (-((k : ℤ) * ((k : ℤ) + 1) / 2)) *
                  ‖q ^ 2‖ ^ (-((k : ℤ) * ((k : ℤ) + 1) / 2)))) := by ring
          _ = _ := by rw [hyp, hqp]; ring
      exact le_trans ((mul_le_mul_of_nonneg_left hmul (norm_nonneg _)).trans_eq hcalc)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · have ha1 : y⁻¹ * q ^ (2 - ((2 * k + 1 : ℕ) : ℤ) + m'') =
          (y⁻¹ * q ^ (1 + m'')) * (q ^ 2) ^ (-(k : ℤ)) := by
        rw [← zpow_natCast q 2, ← zpow_mul, mul_assoc, ← zpow_add₀ hq0]; congr 2; push_cast; ring
      have ha2 : y⁻¹ * q ^ (1 - ((2 * k + 1 : ℕ) : ℤ) - m'') =
          (y⁻¹ * q ^ (-m'')) * (q ^ 2) ^ (-(k : ℤ)) := by
        rw [← zpow_natCast q 2, ← zpow_mul, mul_assoc, ← zpow_add₀ hq0]; congr 2; push_cast; ring
      rw [ha1, ha2]
      have hmul := mul_le_mul (h1o k) (h2o k) (norm_nonneg _) (by positivity)
      have hcalc : ‖qh ^ (((2 * k + 1 : ℕ) : ℤ) * (((2 * k + 1 : ℕ) : ℤ) + 1))‖ *
          ((C1o * ‖y⁻¹ * q ^ (1 + m'')‖ ^ k * ‖q ^ 2‖ ^ (-((k : ℤ) * ((k : ℤ) + 1) / 2))) *
          (C2o * ‖y⁻¹ * q ^ (-m'')‖ ^ k * ‖q ^ 2‖ ^ (-((k : ℤ) * ((k : ℤ) + 1) / 2)))) =
          C1o * C2o * ‖y‖ * (‖q‖ / ‖y‖) ^ (2 * k + 1) := by
        have hqh_n : ‖qh ^ (((2 * k + 1 : ℕ) : ℤ) * (((2 * k + 1 : ℕ) : ℤ) + 1))‖ =
            ‖q‖ ^ ((2 * (k : ℤ) ^ 2 + 3 * (k : ℤ) + 1)) := by
          rw [norm_zpow, show ‖q‖ = ‖qh‖ ^ 2 by rw [← norm_pow], ← zpow_natCast ‖qh‖ 2,
            ← zpow_mul]; congr 1; push_cast; ring
        have hqp : ‖q‖ ^ (2 * (k : ℤ) ^ 2 + 3 * k + 1) *
            ((‖q‖ ^ (1 + m'')) ^ k * (‖q‖ ^ (-m'')) ^ k) *
            (‖q ^ 2‖ ^ (-((k : ℤ) * ((k : ℤ) + 1) / 2)) *
              ‖q ^ 2‖ ^ (-((k : ℤ) * ((k : ℤ) + 1) / 2))) = ‖q‖ ^ (2 * k + 1) := by
          have hdvd : (2 : ℤ) ∣ (k : ℤ) * ((k : ℤ) + 1) := by
            rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
            · exact ⟨(j : ℤ) * (2 * j + 1), by push_cast; ring⟩
            · exact ⟨(2 * (j : ℤ) + 1) * (j + 1), by push_cast; ring⟩
          have hnq2 : ‖q ^ 2‖ = ‖q‖ ^ 2 := norm_pow q 2
          rw [← zpow_natCast _ k, ← zpow_natCast _ k, ← zpow_mul, ← zpow_mul, hnq2,
            ← zpow_natCast ‖q‖ 2, ← zpow_mul, ← zpow_add₀ hqpos.ne',
            ← zpow_add₀ hqpos.ne', ← zpow_add₀ hqpos.ne', ← zpow_add₀ hqpos.ne',
            ← zpow_natCast ‖q‖ (2 * k + 1)]
          congr 1; have := Int.mul_ediv_cancel' hdvd; push_cast; linarith
        have hyp : ‖y‖⁻¹ ^ k * ‖y‖⁻¹ ^ k = ‖y‖ * ‖y‖⁻¹ ^ (2 * k + 1) := by
          rw [pow_succ, ← pow_add, show k + k = 2 * k by omega, mul_comm (‖y‖⁻¹ ^ (2 * k)),
            ← mul_assoc, mul_inv_cancel₀ hypos.ne', one_mul]
        rw [hqh_n, norm_mul, norm_mul, norm_inv, norm_zpow, norm_zpow, mul_pow, mul_pow,
          div_eq_mul_inv, mul_pow]
        calc _ = C1o * C2o * (‖y‖⁻¹ ^ k * ‖y‖⁻¹ ^ k) *
              (‖q‖ ^ (2 * (k : ℤ) ^ 2 + 3 * k + 1) *
                ((‖q‖ ^ (1 + m'')) ^ k * (‖q‖ ^ (-m'')) ^ k) *
                (‖q ^ 2‖ ^ (-((k : ℤ) * ((k : ℤ) + 1) / 2)) *
                  ‖q ^ 2‖ ^ (-((k : ℤ) * ((k : ℤ) + 1) / 2)))) := by ring
          _ = _ := by rw [hyp, hqp]; ring
      exact le_trans ((mul_le_mul_of_nonneg_left hmul (norm_nonneg _)).trans_eq hcalc)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  exact (mul_le_mul hK hgrow (by positivity) (by positivity)).trans_eq (by ring)

theorem annulus_hd {qh w : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0)
    (hlo : ‖qh ^ 2‖ < ‖w‖) (hhi : ‖w‖ < 1) :
    (∀ m n : ℤ, qh ^ (2 * n + 1) - qh ^ (2 * m + 1) * (qh ^ 2 / w) ≠ 0) ∧
    (∀ m n : ℤ, 1 - qh ^ (2 * m + 1) * qh ^ (2 * n + 1) * (qh ^ 2 / w) ≠ 0) := by
  set q := qh ^ 2; have hq : ‖q‖ < 1 := norm_sq_lt_one hqh
  have hq0 : q ≠ 0 := pow_ne_zero 2 hqh0; have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hw0 : w ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) hlo)
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hr_lo : ‖q‖ < ‖q / w‖ := by rw [norm_div, lt_div_iff₀ hwpos]; nlinarith
  have hr_hi : ‖q / w‖ < 1 := by rw [norm_div, div_lt_one hwpos]; exact hlo
  have hgap : ∀ k : ℤ, q ^ k ≠ q / w := fun k h => by
    have hn : ‖q‖ ^ k = ‖q / w‖ := by rw [← norm_zpow, h]
    rcases le_or_gt k 0 with hk | hk
    · have : 1 ≤ ‖q‖ ^ k := one_le_zpow_of_nonpos₀ hqpos hq.le hk
      linarith
    · have : ‖q‖ ^ k ≤ ‖q‖ := by
        simpa using zpow_le_zpow_right_of_le_one₀ hqpos hq.le (show (1 : ℤ) ≤ k by omega)
      linarith
  refine ⟨fun m n h => ?_, fun m n h => ?_⟩
  · apply hgap (n - m)
    have h1 : qh ^ (2 * n + 1) = qh ^ (2 * m + 1) * q ^ (n - m) := by
      change _ = qh ^ (2 * m + 1) * (qh ^ 2) ^ (n - m)
      rw [← zpow_natCast qh 2, ← zpow_mul, ← zpow_add₀ hqh0]; congr 1; ring
    rw [h1, ← mul_sub] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (zpow_ne_zero _ hqh0))
  · apply hgap (-(m + n + 1))
    have h1 : qh ^ (2 * m + 1) * qh ^ (2 * n + 1) = q ^ (m + n + 1) := by
      change _ = (qh ^ 2) ^ (m + n + 1)
      rw [← zpow_add₀ hqh0, ← zpow_natCast qh 2, ← zpow_mul]; congr 1; ring
    rw [h1] at h
    have h2 : q ^ (m + n + 1) * (q / w) = 1 := (sub_eq_zero.mp h).symm
    have h3 : q ^ (-(m + n + 1)) * (q ^ (m + n + 1) * (q / w)) = q ^ (-(m + n + 1)) * 1 :=
      congrArg _ h2
    rw [← mul_assoc, ← zpow_add₀ hq0, neg_add_cancel, zpow_zero, one_mul, mul_one] at h3
    exact h3.symm

theorem fockV_vIntertwines {qh w : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0)
    (hlo : ‖qh ^ 2‖ < ‖w‖) (hhi : ‖w‖ < 1) :
    let qU := Units.mk0 (qh ^ 2) (pow_ne_zero 2 hqh0)
    let wU := Units.mk0 w (norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) hlo))
    let ξ : ℤ → ℂˣ := fun m => Units.mk0 (qh ^ (2 * m + 1)) (zpow_ne_zero _ hqh0)
    VIntertwines qU wU 1 ξ (fun _ => 1) (fun _ => -1) (fockV qh w) := by
  intro qU wU ξ
  have hreq := fockV_satisfiesVReq hqh hqh0 wU 1
  simp only [Units.val_one, div_one] at hreq
  have ⟨hd1, hd2⟩ := annulus_hd hqh hqh0 hlo hhi
  refine vIntertwines_of_req (fun m => by
      ext; simp only [ξ, qU, Units.val_mul, Units.val_mk0, ← zpow_natCast qh 2, ← zpow_add₀ hqh0]
      congr 1; ring)
    (fun m => qBracket_qh_ne_zero hqh hqh0 m) (fun _ => one_ne_zero)
    (fun _ => neg_ne_zero.mpr one_ne_zero) (fun m n => by simpa [qU, wU, ξ] using hd1 m n)
    (fun m n => by simpa [qU, wU, ξ] using hd2 m n) (by simpa [wU] using hreq)

theorem fockV_zero_zero {qh x : ℂ} (hqh : ‖qh‖ < 1) (hx : x ≠ 0)
    (h1 : qPochhammerInf (qh ^ 2 / x) (qh ^ 2) ≠ 0) :
    fockV qh x 0 0 = (normFock qh)⁻¹ *
      (qPochhammerInf ((qh ^ 2) ^ 2 / x) (qh ^ 2) / qPochhammerInf (-(qh ^ 2) / x) (qh ^ 2)) := by
  set q := qh ^ 2; have hq : ‖q‖ < 1 := norm_sq_lt_one hqh
  rw [fockV_def]; simp only [zero_mul, add_zero, zpow_zero, mul_one, sub_zero]
  have hp1 : qPochhammerInf (x⁻¹ * q ^ (2 : ℤ)) (q ^ 2) *
      qPochhammerInf (x⁻¹ * q ^ (3 : ℤ)) (q ^ 2) = qPochhammerInf (q ^ 2 / x) q := by
    rw [qPochhammerInf_eq_mul_sq hq (q ^ 2 / x)]
    congr 1 <;> congr 1 <;> (norm_cast; field_simp [hx])
  have hp2 : qPochhammerInf (x⁻¹ * q ^ (1 : ℤ)) (q ^ 2) *
      qPochhammerInf (x⁻¹ * q ^ (2 : ℤ)) (q ^ 2) = qPochhammerInf (q / x) q := by
    rw [qPochhammerInf_eq_mul_sq hq (q / x)]
    congr 1 <;> congr 1 <;> (norm_cast; field_simp [hx])
  have hden : qPochhammerInf (q ^ 2 * x⁻¹ ^ 2) (q ^ 2) =
      qPochhammerInf (q / x) q * qPochhammerInf (-q / x) q := by
    rw [show q ^ 2 * x⁻¹ ^ 2 = (q / x) ^ 2 by rw [div_eq_mul_inv, mul_pow],
      QCalculus.qPochhammerInf_sq_eq_mul_neg (q / x) hq, neg_div]
  rw [hden, show qPochhammerInf (x⁻¹ * q ^ (2 : ℤ)) (q ^ 2) *
      qPochhammerInf (x⁻¹ * q ^ (2 : ℤ)) (q ^ 2) *
      qPochhammerInf (x⁻¹ * q ^ (3 : ℤ)) (q ^ 2) *
      qPochhammerInf (x⁻¹ * q ^ (1 : ℤ)) (q ^ 2) =
    (qPochhammerInf (x⁻¹ * q ^ (2 : ℤ)) (q ^ 2) * qPochhammerInf (x⁻¹ * q ^ (3 : ℤ)) (q ^ 2)) *
    (qPochhammerInf (x⁻¹ * q ^ (1 : ℤ)) (q ^ 2) * qPochhammerInf (x⁻¹ * q ^ (2 : ℤ)) (q ^ 2)) by
      ring, hp1, hp2]
  field_simp [h1]

theorem fockV_zero_nat_ratio {qh x : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (hx : x ≠ 0)
    (h2 : qPochhammerInf ((qh ^ 2) ^ 2 / x) (qh ^ 2) ≠ 0) (m : ℕ) :
    fockV qh x 0 m = fockV qh x 0 0 * ((-(qh ^ 2) / x) ^ m *
      (qPochhammer x (qh ^ 2) m / qPochhammer ((qh ^ 2) ^ 2 / x) (qh ^ 2) m)) := by
  set q := qh ^ 2; have hq : ‖q‖ < 1 := norm_sq_lt_one hqh
  have h1m : ∀ n : ℕ, 1 - q ^ 2 / x * q ^ n ≠ 0 := fun n h => by
    have hinf := qPochhammerInf_eq_qPochhammer_mul hq (q ^ 2 / x) (n + 1)
    rw [qPochhammer_succ, h, mul_zero, zero_mul] at hinf; exact h2 hinf
  have hstep : ∀ n : ℕ, fockV qh x 0 ((n : ℤ) + 1) =
      fockV qh x 0 n * (-(q / x) * ((1 - x * q ^ n) / (1 - q ^ 2 / x * q ^ n))) := fun n => by
    have hr := (fockV_step_ratio hqh hqh0 hx 0 n).2
    rw [show (0 : ℤ) - 1 = -1 - 0 by ring, fockV_reflect_left] at hr
    have hp : qh ^ (2 * (0 : ℤ) + 1) * qh ^ (2 * (n : ℤ) + 1) = q * q ^ n := by
      change _ = qh ^ 2 * (qh ^ 2) ^ n
      rw [← zpow_add₀ hqh0, ← zpow_natCast qh 2, ← zpow_natCast _ n, ← zpow_mul,
        ← zpow_add₀ hqh0]; congr 1; push_cast; ring
    have hnum : qh ^ (2 * (0 : ℤ) + 1) * qh ^ (2 * (n : ℤ) + 1) - q / x =
        -(q / x) * (1 - x * q ^ n) := by rw [hp]; field_simp [hx]; ring
    have hden_eq : 1 - qh ^ (2 * (0 : ℤ) + 1) * qh ^ (2 * (n : ℤ) + 1) * (q / x) =
        1 - q ^ 2 / x * q ^ n := by rw [hp]; ring
    rw [hnum, hden_eq] at hr
    have h1x : x - q ^ 2 * q ^ n ≠ 0 := fun h => h1m n (by field_simp [hx]; linear_combination h)
    apply mul_left_cancel₀ (h1m n)
    calc _ = (1 - q ^ 2 / x * q ^ n) * fockV qh x 0 ((n : ℤ) + 1) := rfl
      _ = -(q / x) * (1 - x * q ^ n) * fockV qh x 0 n := hr
      _ = _ := by field_simp [h1m n, h1x, hx]
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, hstep n, ih, qPochhammer_succ, qPochhammer_succ, pow_succ _ n,
      neg_div, ← div_mul_div_comm]; ring

theorem fockS_nat_ratio {qh : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (m : ℕ) :
    fockS qh m = fockS qh 0 *
      (((-1 : ℂ) * (qh ^ 2)⁻¹) ^ m * ((1 - qh ^ 2 * (qh ^ 2) ^ (2 * m)) / (1 - qh ^ 2))) := by
  have h1q : 1 - qh ^ 2 ≠ 0 := fun h => by
    have : ‖qh ^ 2‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
    linarith [norm_sq_lt_one hqh]
  rw [fockS_def, fockS_def, qBracket_def, qBracket_def]
  simp only [mul_zero, zero_add, zpow_zero, one_mul, zpow_one, zpow_natCast]
  have hp1 : qh ^ (2 * (m : ℤ) + 1) = qh * (qh ^ 2) ^ m := by
    rw [show (2 * (m : ℤ) + 1) = ((2 * m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      pow_succ, ← pow_mul]; ring
  have hp2 : (qh ^ 2) ^ (2 * m) = (qh ^ 2) ^ m * (qh ^ 2) ^ m := by
    rw [← pow_add, two_mul]
  rw [hp1, hp2, mul_pow, inv_pow]
  field_simp [hqh0, pow_ne_zero m (pow_ne_zero 2 hqh0), h1q]; ring

theorem fockV_decay_int {qh w : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (hw : ‖qh ^ 2‖ < ‖w‖)
    (a s : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℤ, ‖fockV qh w a (k + s)‖ ≤ C * (‖qh ^ 2‖ / ‖w‖) ^ k.natAbs := by
  have hq0 : qh ^ 2 ≠ 0 := pow_ne_zero 2 hqh0
  have hw0 : w ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) hw)
  have hr_pos : 0 < ‖qh ^ 2‖ / ‖w‖ := div_pos (norm_pos_iff.mpr hq0) (norm_pos_iff.mpr hw0)
  have hr_lt : ‖qh ^ 2‖ / ‖w‖ < 1 := (div_lt_one (norm_pos_iff.mpr hw0)).mpr hw
  obtain ⟨C, hC, hV⟩ := fockV_decay hqh hqh0 hw0 a
  refine ⟨C * (‖qh ^ 2‖ / ‖w‖)⁻¹ ^ (s.natAbs + 1), by positivity, fun k => ?_⟩
  rw [fockV_symm qh w a (k + s)]
  have hstep : ∀ n : ℕ, k.natAbs ≤ n + (s.natAbs + 1) →
      C * (‖qh ^ 2‖ / ‖w‖) ^ n ≤
        C * (‖qh ^ 2‖ / ‖w‖)⁻¹ ^ (s.natAbs + 1) * (‖qh ^ 2‖ / ‖w‖) ^ k.natAbs := fun n hle => by
    have h1 : (‖qh ^ 2‖ / ‖w‖) ^ n ≤
        (‖qh ^ 2‖ / ‖w‖)⁻¹ ^ (s.natAbs + 1) * (‖qh ^ 2‖ / ‖w‖) ^ k.natAbs := by
      rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (pow_pos hr_pos _), ← pow_add]
      exact pow_le_pow_of_le_one hr_pos.le hr_lt.le hle
    exact (mul_le_mul_of_nonneg_left h1 hC).trans_eq (by ring)
  rcases le_or_gt 0 (k + s) with hks | hks
  · lift k + s to ℕ using hks with n hn
    exact le_trans (hV n) (hstep n (by omega))
  · rw [← fockV_reflect_left]
    lift -1 - (k + s) to ℕ using (by omega) with n hn
    exact le_trans (hV n) (hstep n (by omega))

private lemma fock_sum_summable_int {qh x y : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0)
    (hx_lo : ‖qh ^ 2‖ < ‖x‖) (hy_lo : ‖qh ^ 2‖ < ‖y‖) (hxy_lo : ‖qh ^ 2‖ < ‖x * y‖) (a b : ℤ) :
    Summable (fun k : ℤ => fockV qh x a k * fockS qh k * fockV qh y k b) := by
  have hq0 : qh ^ 2 ≠ 0 := pow_ne_zero 2 hqh0
  have hx0 : x ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) hx_lo)
  have hy0 : y ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) hy_lo)
  obtain ⟨Cx, hCx, hVx⟩ := fockV_decay hqh hqh0 hx0 a
  obtain ⟨Cy, hCy, hVy⟩ := fockV_decay hqh hqh0 hy0 b
  have hrat : ‖qh ^ 2‖ / (‖x‖ * ‖y‖) < 1 := (div_lt_one (mul_pos (norm_pos_iff.mpr hx0)
    (norm_pos_iff.mpr hy0))).mpr (by simpa [norm_mul] using hxy_lo)
  have hnat : Summable (fun k : ℕ => fockV qh x a k * fockS qh k * fockV qh y k b) := by
    refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      ((summable_geometric_of_lt_one (by positivity) hrat).mul_left
        (Cx * Cy * (2 * ‖qh‖⁻¹)))).of_norm
    have hbr : ‖fockS qh k‖ ≤ 2 * ‖qh‖⁻¹ * ‖qh ^ 2‖⁻¹ ^ k := by
      rw [fockS_def, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, qBracket_def]
      refine le_trans (norm_sub_le _ _) ?_
      have h1 : ‖qh ^ (2 * (k : ℤ) + 1)‖ ≤ ‖(qh ^ (2 * (k : ℤ) + 1))⁻¹‖ := by
        rw [norm_inv, norm_zpow, ← zpow_neg]
        exact zpow_le_zpow_right_of_le_one₀ (norm_pos_iff.mpr hqh0) hqh.le (by omega)
      have h2 : ‖(qh ^ (2 * (k : ℤ) + 1))⁻¹‖ = ‖qh‖⁻¹ * ‖qh ^ 2‖⁻¹ ^ k := by
        rw [norm_inv, norm_zpow, norm_pow, inv_pow, ← pow_mul,
          show 2 * (k : ℤ) + 1 = ((2 * k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          pow_succ, mul_inv]; ring
      linarith
    rw [norm_mul, norm_mul, fockV_symm qh x a k]
    have h1 := mul_le_mul (mul_le_mul (hVx k) hbr (norm_nonneg _) (by positivity))
      (hVy k) (norm_nonneg _) (by positivity)
    refine h1.trans_eq ?_
    rw [div_pow, div_pow, div_pow, mul_pow, inv_pow]
    field_simp [pow_ne_zero k (norm_pos_iff.mpr hq0).ne',
      pow_ne_zero k (norm_pos_iff.mpr hx0).ne', pow_ne_zero k (norm_pos_iff.mpr hy0).ne']
  refine summable_int_of_nat_neg hnat (hnat.congr fun k => ?_)
  rw [show -((k : ℤ) + 1) = -1 - k by ring, fockV_reflect_right, fockS_reflect, fockV_reflect_left]

private lemma fock_sum_summable_shift {qh x y : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0)
    (hx_lo : ‖qh ^ 2‖ < ‖x‖) (hy_lo : ‖qh ^ 2‖ < ‖y‖) (hxy_lo : ‖qh ^ 2‖ < ‖x * y‖)
    (a b sx sy : ℤ) (r : ℂ) (hrlo : ‖qh ^ 2‖ ≤ ‖r‖) (hrhi : ‖r‖ ≤ ‖qh ^ 2‖⁻¹) :
    Summable (fun k : ℤ => r ^ k * fockV qh x a (k + sx) * fockV qh y (k + sy) b) := by
  have hq0 : qh ^ 2 ≠ 0 := pow_ne_zero 2 hqh0
  have hx0 : x ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) hx_lo)
  have hy0 : y ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) hy_lo)
  obtain ⟨Cx, hCx, hVx⟩ := fockV_decay_int hqh hqh0 hx_lo a sx
  obtain ⟨Cy, hCy, hVy⟩ := fockV_decay_int hqh hqh0 hy_lo b sy
  have hrat : ‖qh ^ 2‖ / (‖x‖ * ‖y‖) < 1 := (div_lt_one (mul_pos (norm_pos_iff.mpr hx0)
    (norm_pos_iff.mpr hy0))).mpr (by simpa [norm_mul] using hxy_lo)
  have hdom : Summable (fun k : ℤ => Cx * Cy * (‖qh ^ 2‖ / (‖x‖ * ‖y‖)) ^ k.natAbs) := by
    have hnat := (summable_geometric_of_lt_one (by positivity) hrat).mul_left (Cx * Cy)
    refine summable_int_of_nat_neg (hnat.congr fun n => by simp)
      ((hnat.comp_injective Nat.succ_injective).congr fun n => by
        simp only [Function.comp_apply, Int.natAbs_neg]; norm_cast)
  refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hdom).of_norm
  rw [norm_mul, norm_mul, norm_zpow, fockV_symm qh y (k + sy) b]
  have hrk : ‖r‖ ^ k ≤ ‖qh ^ 2‖⁻¹ ^ k.natAbs := by
    rcases le_or_gt 0 k with hk | hk
    · lift k to ℕ using hk with n; simp only [Int.natAbs_natCast, zpow_natCast]
      exact pow_le_pow_left₀ (norm_nonneg _) hrhi n
    · lift -k to ℕ using (by omega) with n hn
      have hk' : k = -(n : ℤ) := by omega
      rw [hk', Int.natAbs_neg, Int.natAbs_natCast, zpow_neg, zpow_natCast, ← inv_pow]
      have hr0 : 0 < ‖r‖ := lt_of_lt_of_le (norm_pos_iff.mpr hq0) hrlo
      exact pow_le_pow_left₀ (inv_nonneg.mpr hr0.le)
        ((inv_le_inv₀ hr0 (norm_pos_iff.mpr hq0)).mpr hrlo) n
  have h1 := mul_le_mul (mul_le_mul hrk (hVx k) (norm_nonneg _) (by positivity)) (hVy k)
    (norm_nonneg _) (by positivity)
  refine h1.trans_eq ?_
  rw [div_pow, div_pow, div_pow, mul_pow, inv_pow]
  field_simp [pow_ne_zero k.natAbs (norm_pos_iff.mpr hq0).ne',
    pow_ne_zero k.natAbs (norm_pos_iff.mpr hx0).ne',
    pow_ne_zero k.natAbs (norm_pos_iff.mpr hy0).ne']

private lemma fock_sum_zero_zero {qh x y : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0)
    (hx_lo : ‖qh ^ 2‖ < ‖x‖) (hy_lo : ‖qh ^ 2‖ < ‖y‖) (hxy_lo : ‖qh ^ 2‖ < ‖x * y‖) :
    (∑' k : ℕ, fockV qh x 0 k * fockS qh k * fockV qh y k 0) = fockV qh (x * y) 0 0 := by
  set q := qh ^ 2; have hq : ‖q‖ < 1 := norm_sq_lt_one hqh; have hq0 : q ≠ 0 := pow_ne_zero 2 hqh0
  have hx0 : x ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) hx_lo)
  have hy0 : y ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) hy_lo)
  have hxy0 : x * y ≠ 0 := mul_ne_zero hx0 hy0
  have hqx : ‖q / x‖ < 1 := by rw [norm_div, div_lt_one (norm_pos_iff.mpr hx0)]; exact hx_lo
  have hqy : ‖q / y‖ < 1 := by rw [norm_div, div_lt_one (norm_pos_iff.mpr hy0)]; exact hy_lo
  have hqxy : ‖q / (x * y)‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hxy0)]; exact hxy_lo
  have hq2x : ‖q ^ 2 / x‖ < 1 := by
    rw [show q ^ 2 / x = q * (q / x) by ring, norm_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hq.le (norm_nonneg _)) (by simpa using hqx)
  have hq2y : ‖q ^ 2 / y‖ < 1 := by
    rw [show q ^ 2 / y = q * (q / y) by ring, norm_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hq.le (norm_nonneg _)) (by simpa using hqy)
  have h1x : qPochhammerInf (q / x) q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hqx
  have h2x : qPochhammerInf (q ^ 2 / x) q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hq2x
  have h1y : qPochhammerInf (q / y) q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hqy
  have h2y : qPochhammerInf (q ^ 2 / y) q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hq2y
  have h1xy : qPochhammerInf (q / (x * y)) q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hqxy
  have hnqx : qPochhammerInf (-q / x) q ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq (by simpa [neg_div] using hqx)
  have hnqy : qPochhammerInf (-q / y) q ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq (by simpa [neg_div] using hqy)
  have hnq : qPochhammerInf (-q) q ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq (by simpa using hq)
  have hnqxy : qPochhammerInf (-q / (x * y)) q ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq (by simpa [neg_div] using hqxy)
  have hterm : ∀ k : ℕ, fockV qh x 0 k * fockS qh k * fockV qh y k 0 =
      (fockV qh x 0 0 * fockS qh 0 * fockV qh y 0 0) *
        (((1 - q * q ^ (2 * k)) / (1 - q)) * qPochhammer q q k * qPochhammer x q k *
          qPochhammer y q k * qPochhammer (-q) q k /
          (qPochhammer q q k * qPochhammer (q * q / x) q k * qPochhammer (q * q / y) q k *
            qPochhammer (q * q / (-q)) q k) * (q * q / (x * y * (-q))) ^ k) := fun k => by
    rw [fockV_symm qh y k 0, fockV_zero_nat_ratio hqh hqh0 hx0 h2x k,
      fockV_zero_nat_ratio hqh hqh0 hy0 h2y k, fockS_nat_ratio hqh hqh0 k]
    have hqk_ne : qPochhammer q q k ≠ 0 := fun h =>
      qPochhammerInf_ne_zero_of_norm_lt_one hq hq (by
        rw [qPochhammerInf_eq_qPochhammer_mul hq q k, h, zero_mul])
    have hnqk_ne : qPochhammer (-q) q k ≠ 0 := fun h => hnq (by
      rw [qPochhammerInf_eq_qPochhammer_mul hq (-q) k, h, zero_mul])
    have hpow : (-q / x) ^ k * ((-1 * q⁻¹) ^ k * (-q / y) ^ k) =
        (q * q / (x * y * -q)) ^ k := by
      rw [← mul_pow, ← mul_pow]; congr 1; field_simp [hq0, hx0, hy0]
    rw [show q * q / -q = -q by field_simp [hq0], show q * q = q ^ 2 by ring]
    calc _ = (fockV qh x 0 0 * fockS qh 0 * fockV qh y 0 0) *
          ((-q / x) ^ k * ((-1 * q⁻¹) ^ k * (-q / y) ^ k)) *
          (((1 - q * q ^ (2 * k)) / (1 - q)) * qPochhammer x q k * qPochhammer y q k /
            (qPochhammer (q ^ 2 / x) q k * qPochhammer (q ^ 2 / y) q k)) := by ring
      _ = _ := by rw [hpow]; field_simp [hqk_ne, hnqk_ne]
  simp_rw [hterm, tsum_mul_left]
  have h65 := QCalculus.tsum_sixPhiFive (a := q) (b := x) (c := y) (d := -q) (q := q)
    (fun h => lt_irrefl (1 : ℝ) (by rwa [h, norm_one] at hq)) hq hx0 hy0 (neg_ne_zero.mpr hq0)
    (by rw [show q * q / (x * y * -q) = -(q / (x * y)) by field_simp [hq0, hx0, hy0], norm_neg]
        exact hqxy)
    (by simpa [sq] using h2x) (by simpa [sq] using h2y)
    (by rw [show q * q / -q = -q by field_simp [hq0]]; exact hnq)
  rw [h65, fockV_zero_zero hqh hx0 h1x, fockV_zero_zero hqh hy0 h1y,
    fockV_zero_zero hqh hxy0 h1xy, fockS_def, qBracket_def]
  simp only [mul_zero, zero_add, zpow_zero, one_mul, zpow_one]
  change ((normFock qh)⁻¹ * (qPochhammerInf (q ^ 2 / x) q / qPochhammerInf (-q / x) q) *
      (qh - qh⁻¹) *
      ((normFock qh)⁻¹ * (qPochhammerInf (q ^ 2 / y) q / qPochhammerInf (-q / y) q))) *
    (qPochhammerInf (q * q) q * qPochhammerInf (q * q / (x * y)) q *
      qPochhammerInf (q * q / (x * -q)) q * qPochhammerInf (q * q / (y * -q)) q /
      (qPochhammerInf (q * q / x) q * qPochhammerInf (q * q / y) q *
        qPochhammerInf (q * q / -q) q * qPochhammerInf (q * q / (x * y * -q)) q)) =
    (normFock qh)⁻¹ * (qPochhammerInf (q ^ 2 / (x * y)) q / qPochhammerInf (-q / (x * y)) q)
  rw [show q * q / (x * y) = q ^ 2 / (x * y) by ring,
    show q * q / (x * -q) = -q / x by field_simp [hq0, hx0],
    show q * q / (y * -q) = -q / y by field_simp [hq0, hy0],
    show q * q / x = q ^ 2 / x by ring, show q * q / y = q ^ 2 / y by ring,
    show q * q / -q = -q by field_simp [hq0],
    show q * q / (x * y * -q) = -q / (x * y) by field_simp [hq0, hx0, hy0],
    show q * q = q ^ 2 by ring]
  have hS0 : (qh - qh⁻¹) * qPochhammerInf (q ^ 2) q = qPochhammerInf (-q) q * normFock qh := by
    have h1 : (qh - qh⁻¹) * qPochhammerInf (q ^ 2) q = -qh⁻¹ * qPochhammerInf q q := by
      rw [qPochhammerInf_eq_mul_shift hq q, show q * q = q ^ 2 by ring]
      have : qh - qh⁻¹ = -qh⁻¹ * (1 - q) := by
        change qh - qh⁻¹ = -qh⁻¹ * (1 - qh ^ 2); field_simp [hqh0]; ring
      linear_combination qPochhammerInf (q ^ 2) q * this
    have hNF : normFock qh = -qh⁻¹ * (qPochhammerInf q q / qPochhammerInf (-q) q) := by
      rw [normFock_def, bigTheta4Const_eq_div hq]
    rw [h1, hNF]; field_simp [hnq]
  have hNF0 := normFock_ne_zero hqh hqh0
  calc _ = ((qh - qh⁻¹) * qPochhammerInf (q ^ 2) q) * (normFock qh)⁻¹ ^ 2 *
        (qPochhammerInf (q ^ 2 / (x * y)) q / (qPochhammerInf (-q) q *
          qPochhammerInf (-q / (x * y)) q)) := by
        simp only [neg_div] at hnqx hnqy hnqxy ⊢
        field_simp [h2x, h2y, hnqx, hnqy, hnq, hnqxy, hNF0]
    _ = _ := by rw [hS0]; field_simp [hnq, hNF0]

private lemma fock_sum_vIntertwines {qh x y : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0)
    (hx_lo : ‖qh ^ 2‖ < ‖x‖) (hx_hi : ‖x‖ < 1) (hy_lo : ‖qh ^ 2‖ < ‖y‖) (hy_hi : ‖y‖ < 1)
    (hxy_lo : ‖qh ^ 2‖ < ‖x * y‖) :
    let q := qh ^ 2
    let hq0 : q ≠ 0 := pow_ne_zero 2 hqh0
    let hxy0 : x * y ≠ 0 := mul_ne_zero
      (norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) hx_lo))
      (norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) hy_lo))
    VIntertwines (Units.mk0 q hq0) (Units.mk0 (x * y) hxy0) 1
      (fun m => Units.mk0 (qh ^ (2 * m + 1)) (zpow_ne_zero _ hqh0))
      (fun _ => 1) (fun _ => -1)
      (fun a b => ∑' k : ℕ, fockV qh x a k * fockS qh k * fockV qh y k b) := by
  intro q hq0 hxy0
  set F : ℤ → ℤ → ℂ := fun a b => ∑' k : ℕ, fockV qh x a k * fockS qh k * fockV qh y k b
  have hq : ‖q‖ < 1 := norm_sq_lt_one hqh
  have hsumm_int : ∀ a b : ℤ,
    Summable (fun k : ℤ => fockV qh x a k * fockS qh k * fockV qh y k b) :=
    fock_sum_summable_int hqh hqh0 hx_lo hy_lo hxy_lo
  have hF_two : ∀ a b : ℤ, 2 * F a b = ∑' k : ℤ, fockV qh x a k * fockS qh k * fockV qh y k b :=
    fun a b => (tsum_int_eq_two_mul_nat (hsumm_int a b) fun k => by
      rw [fockV_reflect_right, fockS_reflect, fockV_reflect_left]).symm
  have hsumm_shift := fock_sum_summable_shift hqh hqh0 hx_lo hy_lo hxy_lo
  have hIx := fockV_vIntertwines hqh hqh0 hx_lo hx_hi
  have hIy := fockV_vIntertwines hqh hqh0 hy_lo hy_hi
  have hq_le_inv : ‖q‖ ≤ ‖q‖⁻¹ := le_trans hq.le
    (one_le_inv₀ (norm_pos_iff.mpr hq0) |>.mpr hq.le)
  have h1_lo : ‖q‖ ≤ ‖(-1 : ℂ)‖ := by simpa using hq.le
  have h1_hi : ‖(-1 : ℂ)‖ ≤ ‖q‖⁻¹ := by simpa using (one_le_inv₀ (norm_pos_iff.mpr hq0)).mpr hq.le
  have hq_lo : ‖q‖ ≤ ‖-q‖ := by simp
  have hq_hi : ‖-q‖ ≤ ‖q‖⁻¹ := by simpa using hq_le_inv
  have hqi_lo : ‖q‖ ≤ ‖-q⁻¹‖ := by simpa using hq_le_inv
  have hqi_hi : ‖-q⁻¹‖ ≤ ‖q‖⁻¹ := by simp
  have hneg1 : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hnegq : -q ≠ 0 := neg_ne_zero.mpr hq0
  have hnegqi : -q⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hq0)
  have hxi_q : ∀ k : ℤ, (-1 : ℂ) ^ k * qh ^ (2 * k + 1) = qh * (-q) ^ k := fun k => by
    change _ = qh * (-(qh ^ 2)) ^ k
    rw [show -(qh ^ 2) = (-1 : ℂ) * qh ^ 2 by ring, mul_zpow, ← zpow_natCast qh 2, ← zpow_mul,
      show qh * ((-1 : ℂ) ^ k * qh ^ ((2 : ℕ) * k)) = (-1 : ℂ) ^ k * (qh * qh ^ (2 * k)) by
        norm_cast; ring,
      ← zpow_one_add₀ hqh0]; congr 2; ring
  have hxi_qi : ∀ k : ℤ, (-1 : ℂ) ^ k * (qh ^ (2 * k + 1))⁻¹ = qh⁻¹ * (-q⁻¹) ^ k := fun k => by
    change _ = qh⁻¹ * (-(qh ^ 2)⁻¹) ^ k
    rw [show -(qh ^ 2)⁻¹ = (-1 : ℂ) * (qh ^ 2)⁻¹ by ring, mul_zpow, inv_zpow, ← zpow_natCast qh 2,
      ← zpow_mul, ← zpow_neg, ← zpow_neg,
      show qh⁻¹ * ((-1 : ℂ) ^ k * qh ^ (-((2 : ℕ) * k))) =
        (-1 : ℂ) ^ k * (qh⁻¹ * qh ^ (-(2 * k))) by norm_cast; ring,
      ← zpow_neg_one, ← zpow_add₀ hqh0]; congr 2; ring
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
  · apply mul_left_cancel₀ two_ne_zero
    simp only [Units.val_mk0, inv_neg, inv_one, neg_mul, one_mul, sub_neg_eq_add]
    have hL : 2 * ((qBracket (qh ^ (2 * a + 1)))⁻¹ * (-F (a - 1) b + F (a + 1) b)) =
        ∑' k : ℤ, (-1 : ℂ) ^ k * (fockV qh x a (k + 1) - fockV qh x a (k - 1)) *
          fockV qh y k b := by
      rw [show 2 * ((qBracket (qh ^ (2 * a + 1)))⁻¹ * (-F (a - 1) b + F (a + 1) b)) =
          (qBracket (qh ^ (2 * a + 1)))⁻¹ * (2 * F (a + 1) b - 2 * F (a - 1) b) by ring,
        hF_two, hF_two, ← (hsumm_int (a + 1) b).tsum_sub (hsumm_int (a - 1) b), ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      have hk0 := hIx.k0 a k; simp only [Units.val_mk0, inv_neg, inv_one, neg_mul, one_mul] at hk0
      have hbr := qBracket_qh_ne_zero hqh hqh0 k
      rw [fockS_def]
      calc _ = ((qBracket (qh ^ (2 * a + 1)))⁻¹ * (-fockV qh x (a - 1) k - -fockV qh x (a + 1) k)) *
            ((-1 : ℂ) ^ k * qBracket (qh ^ (2 * k + 1)) * fockV qh y k b) := by ring
        _ = ((qBracket (qh ^ (2 * k + 1)))⁻¹ * (fockV qh x a (k + 1) - fockV qh x a (k - 1))) *
            ((-1 : ℂ) ^ k * qBracket (qh ^ (2 * k + 1)) * fockV qh y k b) := by rw [hk0]
        _ = _ := by field_simp [hbr]
    have hR : 2 * ((qBracket (qh ^ (2 * b + 1)))⁻¹ * (F a (b + 1) - F a (b - 1))) =
        ∑' k : ℤ, (-1 : ℂ) ^ k * fockV qh x a k *
          (fockV qh y (k + 1) b - fockV qh y (k - 1) b) := by
      rw [show 2 * ((qBracket (qh ^ (2 * b + 1)))⁻¹ * (F a (b + 1) - F a (b - 1))) =
          (qBracket (qh ^ (2 * b + 1)))⁻¹ * (2 * F a (b + 1) - 2 * F a (b - 1)) by ring,
        hF_two, hF_two, ← (hsumm_int a (b + 1)).tsum_sub (hsumm_int a (b - 1)), ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      have hk0 := hIy.k0 k b; simp only [Units.val_mk0, inv_neg, inv_one, neg_mul, one_mul] at hk0
      have hbr := qBracket_qh_ne_zero hqh hqh0 k
      rw [fockS_def]
      calc _ = fockV qh x a k * (-1 : ℂ) ^ k * qBracket (qh ^ (2 * k + 1)) *
            ((qBracket (qh ^ (2 * b + 1)))⁻¹ * (fockV qh y k (b + 1) - fockV qh y k (b - 1))) := by
              ring
        _ = fockV qh x a k * (-1 : ℂ) ^ k * qBracket (qh ^ (2 * k + 1)) *
            ((qBracket (qh ^ (2 * k + 1)))⁻¹ *
              (-fockV qh y (k - 1) b - -fockV qh y (k + 1) b)) := by rw [← hk0]
        _ = _ := by field_simp [hbr]; ring
    rw [hL, hR]
    have hs1 := hsumm_shift a b 1 0 (-1) h1_lo h1_hi
    have hs2 := hsumm_shift a b (-1) 0 (-1) h1_lo h1_hi
    have hs3 := hsumm_shift a b 0 1 (-1) h1_lo h1_hi
    have hs4 := hsumm_shift a b 0 (-1) (-1) h1_lo h1_hi
    simp only [add_zero, ← sub_eq_add_neg] at hs1 hs2 hs3 hs4
    have ⟨hp1, hp2⟩ := tsum_shift_sbp (F := fockV qh x a) (G := fun k => fockV qh y k b) hneg1
    have hL' : (∑' k : ℤ, (-1 : ℂ) ^ k * (fockV qh x a (k + 1) - fockV qh x a (k - 1)) *
        fockV qh y k b) = (∑' k : ℤ, (-1 : ℂ) ^ k * fockV qh x a (k + 1) * fockV qh y k b) -
          ∑' k : ℤ, (-1 : ℂ) ^ k * fockV qh x a (k - 1) * fockV qh y k b := by
      rw [← hs1.tsum_sub hs2]; exact tsum_congr fun k => by ring
    have hR' : (∑' k : ℤ, (-1 : ℂ) ^ k * fockV qh x a k *
        (fockV qh y (k + 1) b - fockV qh y (k - 1) b)) =
        (∑' k : ℤ, (-1 : ℂ) ^ k * fockV qh x a k * fockV qh y (k + 1) b) -
          ∑' k : ℤ, (-1 : ℂ) ^ k * fockV qh x a k * fockV qh y (k - 1) b := by
      rw [← hs3.tsum_sub hs4]; exact tsum_congr fun k => by ring
    rw [hL', hR', hp1, hp2]; norm_num; ring
  · apply mul_left_cancel₀ two_ne_zero
    simp only [Units.val_mk0, Units.val_one, inv_neg, inv_one, neg_mul, one_mul, mul_one,
      sub_neg_eq_add]
    have hL : 2 * (q * (x * y)⁻¹ * (qBracket (qh ^ (2 * a + 1)))⁻¹ *
        (-(qh ^ (2 * a + 1) * F (a + 1) b) + (qh ^ (2 * a + 1))⁻¹ * F (a - 1) b)) =
        y⁻¹ * ((∑' k : ℤ, qh * (-q) ^ k * fockV qh x a (k - 1) * fockV qh y k b) -
          ∑' k : ℤ, qh⁻¹ * (-q⁻¹) ^ k * fockV qh x a (k + 1) * fockV qh y k b) := by
      have h1 : 2 * (q * (x * y)⁻¹ * (qBracket (qh ^ (2 * a + 1)))⁻¹ *
          (-(qh ^ (2 * a + 1) * F (a + 1) b) + (qh ^ (2 * a + 1))⁻¹ * F (a - 1) b)) =
          y⁻¹ * (q * x⁻¹ * (qBracket (qh ^ (2 * a + 1)))⁻¹ *
            (-qh ^ (2 * a + 1) * (2 * F (a + 1) b) - -(qh ^ (2 * a +
              1))⁻¹ * (2 * F (a - 1) b))) := by
        rw [mul_inv]; ring
      have hsr1 := (hsumm_shift a b (-1) 0 (-q) hq_lo hq_hi).mul_left qh
      have hsr2 := (hsumm_shift a b 1 0 (-q⁻¹) hqi_lo hqi_hi).mul_left qh⁻¹
      simp only [add_zero, ← sub_eq_add_neg, ← mul_assoc] at hsr1 hsr2
      rw [h1, hF_two, hF_two, ← tsum_mul_left, ← tsum_mul_left,
        ← ((hsumm_int (a + 1) b).mul_left _).tsum_sub ((hsumm_int (a - 1) b).mul_left _),
        ← tsum_mul_left, ← hsr1.tsum_sub hsr2]
      congr 1; refine tsum_congr fun k => ?_
      have hep := hIx.ep a k; simp only [Units.val_mk0, Units.val_one, inv_neg, inv_one,
        neg_mul, one_mul, mul_one] at hep
      have hbr := qBracket_qh_ne_zero hqh hqh0 k
      rw [fockS_def]
      calc _ = (qh ^ 2 * x⁻¹ * (qBracket (qh ^ (2 * a + 1)))⁻¹ *
            (-(qh ^ (2 * a + 1) * fockV qh x (a + 1) k) -
              -((qh ^ (2 * a + 1))⁻¹ * fockV qh x (a - 1) k))) *
            ((-1 : ℂ) ^ k * qBracket (qh ^ (2 * k + 1)) * fockV qh y k b) := by
              dsimp only [q]; ring
        _ = ((qBracket (qh ^ (2 * k + 1)))⁻¹ *
            (qh ^ (2 * k + 1) * fockV qh x a (k - 1) -
              (qh ^ (2 * k + 1))⁻¹ * fockV qh x a (k + 1))) *
            ((-1 : ℂ) ^ k * qBracket (qh ^ (2 * k + 1)) * fockV qh y k b) := by rw [hep]
        _ = ((-1 : ℂ) ^ k * qh ^ (2 * k + 1)) * fockV qh x a (k - 1) * fockV qh y k b -
            ((-1 : ℂ) ^ k * (qh ^ (2 * k + 1))⁻¹) * fockV qh x a (k + 1) * fockV qh y k b := by
              field_simp [hbr]
        _ = _ := by rw [hxi_q, hxi_qi]
    have hR : 2 * ((qBracket (qh ^ (2 * b + 1)))⁻¹ *
        (qh ^ (2 * b + 1) * F a (b - 1) - (qh ^ (2 * b + 1))⁻¹ * F a (b + 1))) =
        q * y⁻¹ * ((∑' k : ℤ, qh⁻¹ * (-q⁻¹) ^ k * fockV qh x a k * fockV qh y (k - 1) b) -
          ∑' k : ℤ, qh * (-q) ^ k * fockV qh x a k * fockV qh y (k + 1) b) := by
      have hsr1 := (hsumm_shift a b 0 (-1) (-q⁻¹) hqi_lo hqi_hi).mul_left qh⁻¹
      have hsr2 := (hsumm_shift a b 0 1 (-q) hq_lo hq_hi).mul_left qh
      simp only [add_zero, ← sub_eq_add_neg, ← mul_assoc] at hsr1 hsr2
      rw [show 2 * ((qBracket (qh ^ (2 * b + 1)))⁻¹ *
            (qh ^ (2 * b + 1) * F a (b - 1) - (qh ^ (2 * b + 1))⁻¹ * F a (b + 1))) =
          (qBracket (qh ^ (2 * b + 1)))⁻¹ *
            (qh ^ (2 * b + 1) * (2 * F a (b - 1)) - (qh ^ (2 * b + 1))⁻¹ * (2 * F a (b + 1))) by
              ring,
        hF_two, hF_two, ← tsum_mul_left, ← tsum_mul_left,
        ← ((hsumm_int a (b - 1)).mul_left _).tsum_sub ((hsumm_int a (b + 1)).mul_left _),
        ← tsum_mul_left, ← hsr1.tsum_sub hsr2, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      have hep := hIy.ep k b; simp only [Units.val_mk0, Units.val_one, inv_neg, inv_one,
        neg_mul, one_mul, mul_one] at hep
      have hbr := qBracket_qh_ne_zero hqh hqh0 k; rw [fockS_def]
      calc _ = fockV qh x a k * (-1 : ℂ) ^ k * qBracket (qh ^ (2 * k + 1)) *
            ((qBracket (qh ^ (2 * b + 1)))⁻¹ *
              (qh ^ (2 * b + 1) * fockV qh y k (b - 1) -
                (qh ^ (2 * b + 1))⁻¹ * fockV qh y k (b + 1))) := by ring
        _ = fockV qh x a k * (-1 : ℂ) ^ k * qBracket (qh ^ (2 * k + 1)) *
            (qh ^ 2 * y⁻¹ * (qBracket (qh ^ (2 * k + 1)))⁻¹ *
              (-(qh ^ (2 * k + 1) * fockV qh y (k + 1) b) -
                -((qh ^ (2 * k + 1))⁻¹ * fockV qh y (k - 1) b))) := by rw [← hep]
        _ = q * y⁻¹ * (((-1 : ℂ) ^ k * (qh ^ (2 * k + 1))⁻¹) * fockV qh x a k *
              fockV qh y (k - 1) b -
            ((-1 : ℂ) ^ k * qh ^ (2 * k + 1)) * fockV qh x a k * fockV qh y (k + 1) b) := by
              dsimp only [q]; field_simp [hbr]; ring
        _ = _ := by rw [hxi_q, hxi_qi]
    rw [hL, hR]
    have hpq := (tsum_shift_sbp (F := fockV qh x a) (G := fun k => fockV qh y k b) hnegq).2
    have hpqi := (tsum_shift_sbp (F := fockV qh x a) (G := fun k => fockV qh y k b) hnegqi).1
    simp_rw [mul_assoc qh, mul_assoc qh⁻¹, tsum_mul_left]
    rw [hpq, hpqi, inv_neg, inv_inv]; ring
  · apply mul_left_cancel₀ two_ne_zero
    simp only [Units.val_mk0, Units.val_one, inv_neg, inv_one, neg_mul, one_mul, mul_one,
      sub_neg_eq_add]
    have hL : 2 * (x * y * q⁻¹ * (qBracket (qh ^ (2 * a + 1)))⁻¹ *
        (-(qh ^ (2 * a + 1) * F (a - 1) b) + (qh ^ (2 * a + 1))⁻¹ * F (a + 1) b)) =
        y * ((∑' k : ℤ, qh * (-q) ^ k * fockV qh x a (k + 1) * fockV qh y k b) -
          ∑' k : ℤ, qh⁻¹ * (-q⁻¹) ^ k * fockV qh x a (k - 1) * fockV qh y k b) := by
      have hsr1 := (hsumm_shift a b 1 0 (-q) hq_lo hq_hi).mul_left qh
      have hsr2 := (hsumm_shift a b (-1) 0 (-q⁻¹) hqi_lo hqi_hi).mul_left qh⁻¹
      simp only [add_zero, ← sub_eq_add_neg, ← mul_assoc] at hsr1 hsr2
      rw [show 2 * (x * y * q⁻¹ * (qBracket (qh ^ (2 * a + 1)))⁻¹ *
            (-(qh ^ (2 * a + 1) * F (a - 1) b) + (qh ^ (2 * a + 1))⁻¹ * F (a + 1) b)) =
          y * (x * q⁻¹ * (qBracket (qh ^ (2 * a + 1)))⁻¹ *
            (-qh ^ (2 * a + 1) * (2 * F (a - 1) b) -
              -(qh ^ (2 * a + 1))⁻¹ * (2 * F (a + 1) b))) by ring,
        hF_two, hF_two, ← tsum_mul_left, ← tsum_mul_left,
        ← ((hsumm_int (a - 1) b).mul_left _).tsum_sub ((hsumm_int (a + 1) b).mul_left _),
        ← tsum_mul_left, ← hsr1.tsum_sub hsr2]
      congr 1; refine tsum_congr fun k => ?_
      have hem := hIx.em a k; simp only [Units.val_mk0, Units.val_one, inv_neg, inv_one,
        neg_mul, one_mul, mul_one] at hem
      have hbr := qBracket_qh_ne_zero hqh hqh0 k; rw [fockS_def]
      calc _ = (x * (qh ^ 2)⁻¹ * (qBracket (qh ^ (2 * a + 1)))⁻¹ *
            (-(qh ^ (2 * a + 1) * fockV qh x (a - 1) k) -
              -((qh ^ (2 * a + 1))⁻¹ * fockV qh x (a + 1) k))) *
            ((-1 : ℂ) ^ k * qBracket (qh ^ (2 * k + 1)) * fockV qh y k b) := by
              dsimp only [q]; ring
        _ = ((qBracket (qh ^ (2 * k + 1)))⁻¹ *
            (qh ^ (2 * k + 1) * fockV qh x a (k + 1) -
              (qh ^ (2 * k + 1))⁻¹ * fockV qh x a (k - 1))) *
            ((-1 : ℂ) ^ k * qBracket (qh ^ (2 * k + 1)) * fockV qh y k b) := by rw [hem]
        _ = ((-1 : ℂ) ^ k * qh ^ (2 * k + 1)) * fockV qh x a (k + 1) * fockV qh y k b -
            ((-1 : ℂ) ^ k * (qh ^ (2 * k + 1))⁻¹) * fockV qh x a (k - 1) * fockV qh y k b := by
              field_simp [hbr]
        _ = _ := by rw [hxi_q, hxi_qi]
    have hR : 2 * ((qBracket (qh ^ (2 * b + 1)))⁻¹ *
        (qh ^ (2 * b + 1) * F a (b + 1) - (qh ^ (2 * b + 1))⁻¹ * F a (b - 1))) =
        y * q⁻¹ * ((∑' k : ℤ, qh⁻¹ * (-q⁻¹) ^ k * fockV qh x a k * fockV qh y (k + 1) b) -
          ∑' k : ℤ, qh * (-q) ^ k * fockV qh x a k * fockV qh y (k - 1) b) := by
      have hsr1 := (hsumm_shift a b 0 1 (-q⁻¹) hqi_lo hqi_hi).mul_left qh⁻¹
      have hsr2 := (hsumm_shift a b 0 (-1) (-q) hq_lo hq_hi).mul_left qh
      simp only [add_zero, ← sub_eq_add_neg, ← mul_assoc] at hsr1 hsr2
      rw [show 2 * ((qBracket (qh ^ (2 * b + 1)))⁻¹ *
            (qh ^ (2 * b + 1) * F a (b + 1) - (qh ^ (2 * b + 1))⁻¹ * F a (b - 1))) =
          (qBracket (qh ^ (2 * b + 1)))⁻¹ *
            (qh ^ (2 * b + 1) * (2 * F a (b + 1)) - (qh ^ (2 * b + 1))⁻¹ * (2 * F a (b - 1))) by
              ring,
        hF_two, hF_two, ← tsum_mul_left, ← tsum_mul_left,
        ← ((hsumm_int a (b + 1)).mul_left _).tsum_sub ((hsumm_int a (b - 1)).mul_left _),
        ← tsum_mul_left, ← hsr1.tsum_sub hsr2, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      have hem := hIy.em k b; simp only [Units.val_mk0, Units.val_one, inv_neg, inv_one,
        neg_mul, one_mul, mul_one] at hem
      have hbr := qBracket_qh_ne_zero hqh hqh0 k; rw [fockS_def]
      calc _ = fockV qh x a k * (-1 : ℂ) ^ k * qBracket (qh ^ (2 * k + 1)) *
            ((qBracket (qh ^ (2 * b + 1)))⁻¹ *
              (qh ^ (2 * b + 1) * fockV qh y k (b + 1) -
                (qh ^ (2 * b + 1))⁻¹ * fockV qh y k (b - 1))) := by ring
        _ = fockV qh x a k * (-1 : ℂ) ^ k * qBracket (qh ^ (2 * k + 1)) *
            (y * (qh ^ 2)⁻¹ * (qBracket (qh ^ (2 * k + 1)))⁻¹ *
              (-(qh ^ (2 * k + 1) * fockV qh y (k - 1) b) -
                -((qh ^ (2 * k + 1))⁻¹ * fockV qh y (k + 1) b))) := by rw [← hem]
        _ = y * q⁻¹ * (((-1 : ℂ) ^ k * (qh ^ (2 * k + 1))⁻¹) * fockV qh x a k *
              fockV qh y (k + 1) b -
            ((-1 : ℂ) ^ k * qh ^ (2 * k + 1)) * fockV qh x a k * fockV qh y (k - 1) b) := by
              dsimp only [q]; field_simp [hbr]; ring
        _ = _ := by rw [hxi_q, hxi_qi]
    rw [hL, hR]
    have hpq := (tsum_shift_sbp (F := fockV qh x a) (G := fun k => fockV qh y k b) hnegq).1
    have hpqi := (tsum_shift_sbp (F := fockV qh x a) (G := fun k => fockV qh y k b) hnegqi).2
    simp_rw [mul_assoc qh, mul_assoc qh⁻¹, tsum_mul_left]
    rw [hpq, hpqi, inv_neg]; field_simp [hq0]; ring

/-- Summation (transitivity) formula $\sum_{m'=0}^\infty V_x(m, m') S_{m'} V_y(m', m'') =
V_{xy}(m, m'')$ (`F-sum`, eq. 4.40). -/
theorem fock_sum {qh x y : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0)
    (hx_lo : ‖qh ^ 2‖ < ‖x‖) (hx_hi : ‖x‖ < 1)
    (hy_lo : ‖qh ^ 2‖ < ‖y‖) (hy_hi : ‖y‖ < 1)
    (hxy_lo : ‖qh ^ 2‖ < ‖x * y‖) (m m'' : ℤ) :
    (∑' m' : ℕ, fockV qh x m m' * fockS qh m' * fockV qh y m' m'') = fockV qh (x * y) m m'' := by
  set q := qh ^ 2
  have hx0 : x ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) hx_lo)
  have hy0 : y ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) hy_lo)
  have hxy0 : x * y ≠ 0 := mul_ne_zero hx0 hy0
  have hxy_hi : ‖x * y‖ < 1 := by
    rw [norm_mul]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hx_hi.le (norm_nonneg _))
      (by simpa using hy_hi)
  set F : ℤ → ℤ → ℂ := fun a b => ∑' k : ℕ, fockV qh x a k * fockS qh k * fockV qh y k b
  have hF00 : F 0 0 = fockV qh (x * y) 0 0 := fock_sum_zero_zero hqh hqh0 hx_lo hy_lo hxy_lo
  have hF_int := fock_sum_vIntertwines hqh hqh0 hx_lo hx_hi hy_lo hy_hi hxy_lo
  have ⟨hd1, hd2⟩ := annulus_hd hqh hqh0 hxy_lo hxy_hi
  have hFreq := req_of_vIntertwines (fun k => qBracket_qh_ne_zero hqh hqh0 k)
    (fun _ => one_ne_zero) (fun _ => neg_ne_zero.mpr one_ne_zero)
    (fun a b => by simpa using hd1 a b) (fun a b => by simpa using hd2 a b) hF_int
  have hVreq := fockV_satisfiesVReq hqh hqh0 (Units.mk0 (x * y) hxy0) 1
  set D : ℤ → ℤ → ℂ := fun a b => F a b - fockV qh (x * y) a b
  have hD_reflL : ∀ a b : ℤ, D (-1 - a) b = D a b := fun a b => by
    dsimp only [D, F]; simp_rw [fockV_reflect_left]
  have hD_reflR : ∀ a b : ℤ, D a (-1 - b) = D a b := fun a b => by
    dsimp only [D, F]; simp_rw [fockV_reflect_right]
  have hD_req1 : ∀ a b : ℤ, (qh ^ (2 * a + 1) - qh ^ (2 * b + 1) * (q / (x * y))) * D (a - 1) b =
      (qh ^ (2 * b + 1) - qh ^ (2 * a + 1) * (q / (x * y))) * D a (b - 1) := fun a b => by
    have h1 := hFreq.req1 a b; have h2 := hVreq.req1 a b
    simp only [Units.val_mk0, Units.val_one, div_one, mul_one, neg_neg, one_mul] at h1 h2
    dsimp only [D]; linear_combination h1 - h2
  have hD_req2 : ∀ a b : ℤ, (1 - qh ^ (2 * a + 1) * qh ^ (2 * b + 1) * (q / (x * y))) *
      D a (b + 1) = (qh ^ (2 * a + 1) * qh ^ (2 * b + 1) - q / (x * y)) * D (a - 1) b :=
        fun a b => by
    have h1 := hFreq.req2 a b; have h2 := hVreq.req2 a b
    simp only [Units.val_mk0, Units.val_one, div_one, mul_one, neg_mul, one_mul] at h1 h2
    dsimp only [D]; linear_combination -(h1 - h2)
  have hD0n : ∀ n : ℕ, D 0 n = 0 := fun n => by
    induction n with
    | zero => exact sub_eq_zero.mpr hF00
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one]
      have h := hD_req2 0 n
      rw [show (0 : ℤ) - 1 = -1 - 0 by ring, hD_reflL, ih, mul_zero] at h
      simp only [mul_zero, zero_add, zpow_one] at h
      exact (mul_eq_zero.mp h).resolve_left (by simpa [q] using hd2 0 n)
  have hDn0 : ∀ n : ℕ, D n 0 = 0 := fun n => by
    induction n with
    | zero => exact hD0n 0
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one]
      have h := hD_req1 ((n : ℤ) + 1) 0
      rw [add_sub_cancel_right, ih, mul_zero,
        show (0 : ℤ) - 1 = -1 - 0 by ring, hD_reflR] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (by simpa [q] using hd1 ((n : ℤ) + 1) 0)
  have hDnn : ∀ a b : ℕ, D a b = 0 := fun a => by
    induction a with
    | zero => exact hD0n
    | succ a ih =>
      intro b; cases b with
      | zero => exact hDn0 (a + 1)
      | succ b =>
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one]
        have h := hD_req2 ((a : ℤ) + 1) b
        rw [add_sub_cancel_right, ih b, mul_zero] at h
        exact (mul_eq_zero.mp h).resolve_left (by simpa [q] using hd2 ((a : ℤ) + 1) b)
  have hDall : ∀ a b : ℤ, D a b = 0 := fun a b => by
    rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
    · lift a to ℕ using ha with a; lift b to ℕ using hb with b; exact hDnn a b
    · rw [← hD_reflR]; lift a to ℕ using ha with a; lift -1 - b to ℕ using (by omega) with b
      exact hDnn a b
    · rw [← hD_reflL]; lift -1 - a to ℕ using (by omega) with a; lift b to ℕ using hb with b
      exact hDnn a b
    · rw [← hD_reflL, ← hD_reflR]
      lift -1 - a to ℕ using (by omega) with a; lift -1 - b to ℕ using (by omega) with b
      exact hDnn a b
  exact sub_eq_zero.mp (hDall m m'')

end Papers.arxiv_2508_12537
