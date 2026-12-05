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

public import Papers.arxiv_2508_12537.VGammaRep
public import PaperLib.Analysis.QCalculus.BaileyPsi
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Summation Law, Projections, Co-product, and Parity Subspaces on $\mathbb{V}_\gamma$
(Sections 5.3–5.5)

Formalization of Sections 5.3 (eqs. `V-sum`, 5.12), 5.4 (eqs. 5.13–5.14), and 5.5 (invariant
subspaces $\mathbb{V}_s, \mathbb{V}_a$ and parity cancellation, eqs. `vyd`–5.19) of Sergey Sergeev,
*On algebraic structures underlying the rational Kashiwara-Miwa-type models* (`arXiv:2508.12537v1`),
under standard Lean axioms:

- **Section 5.3 (`V-sum`, eq. 5.12)**: Even- and odd-sublattice summation laws for
  $V_x^{(\epsilon)}(m, m')$ via Bailey's ${}_6\psi_6$ sum and continuity, the full orthogonal
  summation law, and projection idempotence/orthogonality $\mathcal{P}^{(\epsilon)}
  \mathcal{P}^{(\epsilon')} = \delta_{\epsilon, \epsilon'} \mathcal{P}^{(\epsilon)}$.
- **Section 5.4 (eqs. 5.13–5.14)**: Co-product normalisation constant $M_\gamma$ and the bilateral
  $\mathbb{V}_\gamma$ expansion of the 3-$j$ symbols $\{a, b, c\}$.
- **Section 5.5 (eqs. `vyd`–5.19)**: Even and odd invariant subspaces $\mathbb{V}_s, \mathbb{V}_a$
  for $\mathcal{O}_q$ at $\gamma^2 q^k = -1$ (covering $\gamma = i q^\nu$, $\nu \in \mathbb{Z}/2$),
  parity exchange under $\mathcal{K}_0$, and odd-parity cancellation $V_x^{(+)}(m, m') +
  V_x^{(-)}(m, m') = 0$ for odd $m + m'$.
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
private lemma thetaH_ne_zero_qBracket {q u : ℂ} (hu0 : u ≠ 0) (hH : thetaH q u ≠ 0) :
    qBracket u ≠ 0 := by
  intro hbr; apply hH
  have hu2 : u ^ 2 = 1 := by
    rw [qBracket_def, sub_eq_zero] at hbr
    calc u ^ 2 = u * u := sq u
      _ = u * u⁻¹ := by rw [← hbr]
      _ = 1 := mul_inv_cancel₀ hu0
  rw [thetaH_def, hu2, qPochhammerInf_one_left]; simp
private lemma thetaH_ne_zero_qBracket_all {q γ : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hγ0 : γ ≠ 0)
    (hH : thetaH q γ ≠ 0) (m : ℤ) : qBracket (γ * q ^ m) ≠ 0 := by
  apply thetaH_ne_zero_qBracket (mul_ne_zero hγ0 (zpow_ne_zero m hq0))
  rw [thetaH_mul_zpow hq hq0 hγ0 m]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (zpow_ne_zero _ hq0)) (zpow_ne_zero _ hγ0)) hH
private lemma tsum_int_even_add_odd {f : ℤ → ℂ} (h0 : Summable fun k : ℤ => f (2 * k))
    (h1 : Summable fun k : ℤ => f (2 * k + 1)) :
    (∑' n : ℤ, f n) = (∑' k : ℤ, f (2 * k)) + (∑' k : ℤ, f (2 * k + 1)) := by
  have he : HasSum (fun n : ℤ => if n % 2 = 0 then f n else 0) (∑' k : ℤ, f (2 * k)) := by
    have hinj : Function.Injective (fun k : ℤ => 2 * k) := fun a b h => by dsimp only at h; omega
    refine (hinj.hasSum_iff (f := fun n => if n % 2 = 0 then f n else 0) ?_).mp ?_
    · intro n hn; split_ifs with h
      · exact absurd ⟨n / 2, by dsimp only; omega⟩ hn
      · rfl
    · simpa [Function.comp_def] using h0.hasSum
  have ho : HasSum (fun n : ℤ => if n % 2 = 0 then 0 else f n) (∑' k : ℤ, f (2 * k + 1)) := by
    have hinj : Function.Injective (fun k : ℤ => 2 * k + 1) :=
      fun a b h => by dsimp only at h; omega
    refine (hinj.hasSum_iff (f := fun n => if n % 2 = 0 then 0 else f n) ?_).mp ?_
    · intro n hn; split_ifs with h; · rfl
      · exact absurd ⟨n / 2, by dsimp only; omega⟩ hn
    · simpa [Function.comp_def, Int.add_emod] using h1.hasSum
  exact ((he.add ho).congr_fun fun n => by split_ifs <;> simp).tsum_eq

/-! ### Section 5.3b: Summation Law (`V-sum`) and Projection Matrices -/

section Section53Sum
private lemma vGammaV_sum_even_aux {qh γ ε ε' x y : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0)
    (hγ0 : γ ≠ 0) (hε : ε ^ 2 = 1) (hε' : ε' ^ 2 = 1) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hH : thetaH (qh ^ 2) γ ≠ 0) (hxy : ‖qh ^ 2‖ < ‖x * y‖) (m m'' : ℤ)
    (hx1 : qPochhammerInf (x⁻¹ * γ ^ 2 * (qh ^ 2) ^ (2 + m)) ((qh ^ 2) ^ 2) ≠ 0)
    (hx2 : qPochhammerInf (x⁻¹ * γ⁻¹ ^ 2 * (qh ^ 2) ^ (2 - m)) ((qh ^ 2) ^ 2) ≠ 0)
    (hx3 : qPochhammerInf (x⁻¹ * (qh ^ 2) ^ (2 + m)) ((qh ^ 2) ^ 2) ≠ 0)
    (hx4 : qPochhammerInf (x⁻¹ * (qh ^ 2) ^ (2 - m)) ((qh ^ 2) ^ 2) ≠ 0)
    (hy1 : qPochhammerInf (y⁻¹ * γ ^ 2 * (qh ^ 2) ^ (2 + m'')) ((qh ^ 2) ^ 2) ≠ 0)
    (hy2 : qPochhammerInf (y⁻¹ * γ⁻¹ ^ 2 * (qh ^ 2) ^ (2 - m'')) ((qh ^ 2) ^ 2) ≠ 0)
    (hy3 : qPochhammerInf (y⁻¹ * (qh ^ 2) ^ (2 + m'')) ((qh ^ 2) ^ 2) ≠ 0)
    (hy4 : qPochhammerInf (y⁻¹ * (qh ^ 2) ^ (2 - m'')) ((qh ^ 2) ^ 2) ≠ 0)
    (hdx : qPochhammerInf ((qh ^ 2) ^ 2 / x ^ 2) ((qh ^ 2) ^ 2) ≠ 0)
    (hdy : qPochhammerInf ((qh ^ 2) ^ 2 / y ^ 2) ((qh ^ 2) ^ 2) ≠ 0) :
    (∑' k : ℤ, vGammaV qh γ ε x m (2 * k) * qBracket (γ * (qh ^ 2) ^ (2 * k)) *
      vGammaV qh γ ε' y (2 * k) m'') =
      (1 / 2 : ℂ) * (ε' / ε) ^ m'' * vGammaV qh γ ε (x * y) m m'' := by
  have hq := norm_sq_lt_one hqh; have hq2 := norm_sq_lt_one hq
  have hq0 := pow_ne_zero 2 hqh0; have hQ0 := pow_ne_zero 2 hq0
  have hε0 : ε ≠ 0 := fun h => by rw [h] at hε; norm_num at hε
  have hγbr : qBracket γ ≠ 0 := thetaH_ne_zero_qBracket hγ0 hH
  set q := qh ^ 2; set Q := q ^ 2
  set P := γ ^ 2; set B := x * γ ^ 2 * q ^ m; set C := x * q ^ (-m)
  set D := y * γ ^ 2 * q ^ m''; set E := y * q ^ (-m'')
  have hP0 : P ≠ 0 := pow_ne_zero 2 hγ0; have hP1 : P ≠ 1 := qBracket_sq_ne_one hγbr
  have hB0 : B ≠ 0 := mul_ne_zero (mul_ne_zero hx0 hP0) (zpow_ne_zero _ hq0)
  have hC0 : C ≠ 0 := mul_ne_zero hx0 (zpow_ne_zero _ hq0)
  have hD0 : D ≠ 0 := mul_ne_zero (mul_ne_zero hy0 hP0) (zpow_ne_zero _ hq0)
  have hE0 : E ≠ 0 := mul_ne_zero hy0 (zpow_ne_zero _ hq0)
  have hPB : P * Q / B = x⁻¹ * q ^ (2 - m) := by
    dsimp [P, Q, B]; rw [zpow_sub₀ hq0, zpow_two]; field_simp [hγ0, hx0, hq0, zpow_ne_zero m hq0]
  have hPC : P * Q / C = x⁻¹ * γ ^ 2 * q ^ (2 + m) := by
    dsimp [P, Q, C]; rw [zpow_add₀ hq0, zpow_two, zpow_neg]
    field_simp [hγ0, hx0, hq0, zpow_ne_zero m hq0]
  have hPD : P * Q / D = y⁻¹ * q ^ (2 - m'') := by
    dsimp [P, Q, D]; rw [zpow_sub₀ hq0, zpow_two]; field_simp [hγ0, hy0, hq0, zpow_ne_zero m'' hq0]
  have hPE : P * Q / E = y⁻¹ * γ ^ 2 * q ^ (2 + m'') := by
    dsimp [P, Q, E]; rw [zpow_add₀ hq0, zpow_two, zpow_neg]
    field_simp [hγ0, hy0, hq0, zpow_ne_zero m'' hq0]
  have hQB : Q / B = x⁻¹ * γ⁻¹ ^ 2 * q ^ (2 - m) := by
    dsimp [Q, B]; rw [zpow_sub₀ hq0, zpow_two]; field_simp [hγ0, hx0, hq0, zpow_ne_zero m hq0]
  have hQC : Q / C = x⁻¹ * q ^ (2 + m) := by
    dsimp [Q, C]; rw [zpow_add₀ hq0, zpow_two, zpow_neg]; field_simp [hx0, hq0, zpow_ne_zero m hq0]
  have hQD : Q / D = y⁻¹ * γ⁻¹ ^ 2 * q ^ (2 - m'') := by
    dsimp [Q, D]; rw [zpow_sub₀ hq0, zpow_two]; field_simp [hγ0, hy0, hq0, zpow_ne_zero m'' hq0]
  have hQE : Q / E = y⁻¹ * q ^ (2 + m'') := by
    dsimp [Q, E]; rw [zpow_add₀ hq0, zpow_two, zpow_neg]
    field_simp [hy0, hq0, zpow_ne_zero m'' hq0]
  have hconv_eq : Q * P ^ 2 / (B * C * D * E) = Q / (x * y) ^ 2 := by
    have h1 : q ^ m * q ^ (-m) = 1 := by rw [← zpow_add₀ hq0, add_neg_cancel, zpow_zero]
    have h2 : q ^ m'' * q ^ (-m'') = 1 := by rw [← zpow_add₀ hq0, add_neg_cancel, zpow_zero]
    calc Q * P ^ 2 / (B * C * D * E)
        = Q * γ ^ 4 / (x ^ 2 * y ^ 2 * γ ^ 4 * (q ^ m * q ^ (-m)) * (q ^ m'' * q ^ (-m''))) := by
          dsimp [P, B, C, D, E]; ring
      _ = Q / (x * y) ^ 2 := by rw [h1, h2]; field_simp [hγ0, hx0, hy0]
  have hconv : ‖Q * P ^ 2 / (B * C * D * E)‖ < 1 := by
    have hxy_pos : 0 < ‖x * y‖ := norm_pos_iff.mpr (mul_ne_zero hx0 hy0)
    rw [hconv_eq, norm_div, show ‖Q‖ = ‖q‖ ^ 2 from norm_pow q 2, norm_pow (x * y) 2,
      div_lt_one (pow_pos hxy_pos 2)]
    nlinarith [norm_nonneg q]
  have hpsi := tsum_bailey_psi66 hQ0 hq2 hP0 hP1 hB0 hC0 hD0 hE0 hconv
    (hPB ▸ hx4) (hPC ▸ hx1) (hPD ▸ hy4) (hPE ▸ hy1) (hQB ▸ hx2) (hQC ▸ hx3) (hQD ▸ hy2) (hQE ▸ hy3)
  have hq_def : qh ^ 2 = q := rfl; have hQ_def : q ^ 2 = Q := rfl
  let p : ℂ → ℂ := fun z => qPochhammerInf z Q
  have hterm : ∀ k : ℤ, vGammaV qh γ ε x m (2 * k) * qBracket (γ * q ^ (2 * k)) *
      vGammaV qh γ ε' y (2 * k) m'' =
      (vGammaV qh γ ε x m 0 * qBracket γ * vGammaV qh γ ε' y 0 m'') *
      baileyPsi66Term P B C D E Q k := fun k => by
    have hQp : ∀ j : ℤ, q ^ (j + 2 * k) = q ^ j * Q ^ k := fun j => by
      dsimp [Q]; rw [← zpow_natCast q 2, ← zpow_mul, ← zpow_add₀ hq0]; push_cast; rfl
    have hQm : ∀ j : ℤ, q ^ (j - 2 * k) = q ^ j * Q ^ (-k) := fun j => by
      dsimp [Q]; rw [← zpow_natCast q 2, ← zpow_mul, ← zpow_add₀ hq0]; congr 1; push_cast; ring
    have hdiv : ∀ {a : ℂ}, p a ≠ 0 → p (a * Q ^ k) = p a / qPochhammerZ a Q k :=
      fun ha => qPochhammerInf_mul_zpow_eq_div hq2 hQ0 ha k
    have hneg : ∀ {Z : ℂ} (_ : Z ≠ 0), p (Q / Z) ≠ 0 →
        p (Q / Z * Q ^ (-k)) =
          p (Q / Z) * qPochhammerZ Z Q k * (-Z⁻¹) ^ k * Q ^ (-(k * (k - 1) / 2)) :=
      fun {Z} hZ0 hqZ => by
        have h := qPochhammerInf_mul_zpow_neg_eq hq2 hQ0 (div_ne_zero hQ0 hZ0) hqZ k
        rwa [show Q / (Q / Z) = Z by field_simp [hQ0, hZ0],
          show -(Q / Z) / Q = -Z⁻¹ by field_simp [hQ0, hZ0]] at h
    have hf1 : p (x⁻¹ * γ ^ 2 * q ^ (2 + m + 2 * k)) =
        p (P * Q / C) / qPochhammerZ (P * Q / C) Q k := by
      rw [hQp (2 + m), ← mul_assoc, ← hPC]; exact hdiv (hPC ▸ hx1)
    have hf2 : p (x⁻¹ * γ⁻¹ ^ 2 * q ^ (2 - m - 2 * k)) =
        p (Q / B) * qPochhammerZ B Q k * (-B⁻¹) ^ k * Q ^ (-(k * (k - 1) / 2)) := by
      rw [hQm (2 - m), ← mul_assoc, ← hQB]; exact hneg hB0 (hQB ▸ hx2)
    have hf3 : p (x⁻¹ * q ^ (2 + m - 2 * k)) =
        p (Q / C) * qPochhammerZ C Q k * (-C⁻¹) ^ k * Q ^ (-(k * (k - 1) / 2)) := by
      rw [hQm (2 + m), ← mul_assoc, ← hQC]; exact hneg hC0 (hQC ▸ hx3)
    have hf4 : p (x⁻¹ * q ^ (2 - m + 2 * k)) =
        p (P * Q / B) / qPochhammerZ (P * Q / B) Q k := by
      rw [hQp (2 - m), ← mul_assoc, ← hPB]; exact hdiv (hPB ▸ hx4)
    have hf5 : p (y⁻¹ * γ ^ 2 * q ^ (2 + 2 * k + m'')) =
        p (P * Q / E) / qPochhammerZ (P * Q / E) Q k := by
      rw [show 2 + 2 * k + m'' = (2 + m'') + 2 * k by ring, hQp (2 + m''), ← mul_assoc, ← hPE]
      exact hdiv (hPE ▸ hy1)
    have hf6 : p (y⁻¹ * γ⁻¹ ^ 2 * q ^ (2 - 2 * k - m'')) =
        p (Q / D) * qPochhammerZ D Q k * (-D⁻¹) ^ k * Q ^ (-(k * (k - 1) / 2)) := by
      rw [show 2 - 2 * k - m'' = (2 - m'') - 2 * k by ring, hQm (2 - m''), ← mul_assoc, ← hQD]
      exact hneg hD0 (hQD ▸ hy2)
    have hf7 : p (y⁻¹ * q ^ (2 + 2 * k - m'')) =
        p (P * Q / D) / qPochhammerZ (P * Q / D) Q k := by
      rw [show 2 + 2 * k - m'' = (2 - m'') + 2 * k by ring, hQp (2 - m''), ← mul_assoc, ← hPD]
      exact hdiv (hPD ▸ hy4)
    have hf8 : p (y⁻¹ * q ^ (2 - 2 * k + m'')) =
        p (Q / E) * qPochhammerZ E Q k * (-E⁻¹) ^ k * Q ^ (-(k * (k - 1) / 2)) := by
      rw [show 2 - 2 * k + m'' = (2 + m'') - 2 * k by ring, hQm (2 + m''), ← mul_assoc, ← hQE]
      exact hneg hE0 (hQE ▸ hy3)
    have hbr_ratio : qBracket (γ * q ^ (2 * k)) =
        qBracket γ * ((1 - P * Q ^ (2 * k)) / (1 - P) * Q ^ (-k)) := by
      have h1 : 1 - γ ^ 2 ≠ 0 := sub_ne_zero.mpr hP1.symm
      have hq2k : q ^ (2 * k) = Q ^ k := by
        dsimp [Q]; rw [← zpow_natCast q 2, ← zpow_mul]; push_cast; rfl
      have hQ2k : Q ^ (2 * k) = Q ^ k * Q ^ k := by rw [← zpow_add₀ hQ0]; congr 1; ring
      rw [qBracket_def, qBracket_def, hq2k, zpow_neg, hQ2k]; dsimp [P]
      field_simp [hγ0, h1, zpow_ne_zero k hQ0]; ring
    have heps : ε ^ (2 * k) * (-ε') ^ (2 * k) = 1 := by
      rw [zpow_mul, zpow_two, ← sq, hε, one_zpow, zpow_mul, zpow_two, ← sq, neg_sq, hε', one_zpow,
        mul_one]
    have hqh_k : qh ^ (m ^ 2 + (2 * k) ^ 2) * qh ^ ((2 * k) ^ 2 + m'' ^ 2) *
        (Q ^ (-(k * (k - 1) / 2))) ^ 4 * Q ^ (-k) = qh ^ (m ^ 2) * qh ^ (m'' ^ 2) * Q ^ k := by
      have hdvd : (2 : ℤ) ∣ k * (k - 1) := by
        rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact ⟨j * (j + j - 1), by ring⟩
        · exact ⟨(2 * j + 1) * j, by ring⟩
      have hdiv2 : 2 * (k * (k - 1) / 2) = k * (k - 1) := Int.mul_ediv_cancel' hdvd
      have hQ4 : Q = qh ^ (4 : ℕ) := by dsimp [Q, q]; ring
      rw [hQ4, ← zpow_natCast qh 4, ← zpow_mul qh, ← zpow_natCast (qh ^ _) 4, ← zpow_mul qh,
        ← zpow_mul qh, ← zpow_mul qh, ← zpow_add₀ hqh0, ← zpow_add₀ hqh0, ← zpow_add₀ hqh0,
        ← zpow_add₀ hqh0, ← zpow_add₀ hqh0]; congr 1; push_cast; linarith
    have hgam_k : γ ^ (m + 2 * k) * γ ^ (2 * k + m'') = γ ^ m * γ ^ m'' * (P ^ 2) ^ k := by
      dsimp [P]; rw [← pow_mul, ← zpow_natCast γ 4, ← zpow_mul, ← zpow_add₀ hγ0, ← zpow_add₀ hγ0,
        ← zpow_add₀ hγ0]; congr 1; push_cast; ring
    have hBCDE : (-B⁻¹) ^ k * (-C⁻¹) ^ k * (-D⁻¹) ^ k * (-E⁻¹) ^ k * (P ^ 2) ^ k * Q ^ k =
        (Q * P ^ 2 / (B * C * D * E)) ^ k := by
      simp only [← mul_zpow]; congr 1; field_simp [hB0, hC0, hD0, hE0]
    simp only [vGammaV_def, baileyPsi66Term_def, add_zero, zero_add, sub_zero, zpow_zero, mul_one,
      zero_pow (by decide : 2 ≠ 0)]
    rw [hq_def, hQ_def]; dsimp only [p] at hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8
    rw [hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hbr_ratio, ← hPC, ← hQB, ← hQC, ← hPB, ← hPE,
      ← hQD, ← hPD, ← hQE]
    set X := (p (P * Q / C) * p (Q / B) * p (Q / C) * p (P * Q / B) / p (Q / x ^ 2)) *
      (p (P * Q / E) * p (Q / D) * p (P * Q / D) * p (Q / E) / p (Q / y ^ 2))
    set Z := qPochhammerZ B Q k * qPochhammerZ C Q k * qPochhammerZ D Q k * qPochhammerZ E Q k /
      (qPochhammerZ (P * Q / B) Q k * qPochhammerZ (P * Q / C) Q k *
        qPochhammerZ (P * Q / D) Q k * qPochhammerZ (P * Q / E) Q k)
    calc _ = (normVGamma qh γ)⁻¹ * (-ε) ^ m * (normVGamma qh γ)⁻¹ * ε' ^ m'' *
          (ε ^ (2 * k) * (-ε') ^ (2 * k)) *
          (qh ^ (m ^ 2 + (2 * k) ^ 2) * qh ^ ((2 * k) ^ 2 + m'' ^ 2) *
            (Q ^ (-(k * (k - 1) / 2))) ^ 4 * Q ^ (-k)) *
          (γ ^ (m + 2 * k) * γ ^ (2 * k + m'')) *
          ((-B⁻¹) ^ k * (-C⁻¹) ^ k * (-D⁻¹) ^ k * (-E⁻¹) ^ k) * qBracket γ *
          ((1 - P * Q ^ (2 * k)) / (1 - P)) * X * Z := by dsimp [X, Z, p]; ring
      _ = (normVGamma qh γ)⁻¹ * (-ε) ^ m * (normVGamma qh γ)⁻¹ * ε' ^ m'' *
          (qh ^ (m ^ 2) * qh ^ (m'' ^ 2)) * (γ ^ m * γ ^ m'') *
          ((-B⁻¹) ^ k * (-C⁻¹) ^ k * (-D⁻¹) ^ k * (-E⁻¹) ^ k * (P ^ 2) ^ k * Q ^ k) * qBracket γ *
          ((1 - P * Q ^ (2 * k)) / (1 - P)) * X * Z := by rw [heps, hqh_k, hgam_k]; ring
      _ = _ := by rw [hBCDE]; dsimp [X, Z, p]; ring
  simp_rw [hterm, tsum_mul_left, hpsi]
  have hBC : P * Q / (B * C) = Q / x ^ 2 := by
    have h1 : q ^ m * q ^ (-m) = 1 := by rw [← zpow_add₀ hq0, add_neg_cancel, zpow_zero]
    calc P * Q / (B * C) = γ ^ 2 * Q / (x ^ 2 * γ ^ 2 * (q ^ m * q ^ (-m))) := by
          dsimp [P, B, C]; ring
      _ = Q / x ^ 2 := by rw [h1]; field_simp [hγ0, hx0]
  have hDE : P * Q / (D * E) = Q / y ^ 2 := by
    have h1 : q ^ m'' * q ^ (-m'') = 1 := by rw [← zpow_add₀ hq0, add_neg_cancel, zpow_zero]
    calc P * Q / (D * E) = γ ^ 2 * Q / (y ^ 2 * γ ^ 2 * (q ^ m'' * q ^ (-m''))) := by
          dsimp [P, D, E]; ring
      _ = Q / y ^ 2 := by rw [h1]; field_simp [hγ0, hy0]
  have hBD : P * Q / (B * D) = (x * y)⁻¹ * γ⁻¹ ^ 2 * q ^ (2 - m - m'') := by
    dsimp [P, Q, B, D]; rw [zpow_sub₀ hq0, zpow_sub₀ hq0, zpow_two]
    field_simp [hγ0, hx0, hy0, hq0, zpow_ne_zero m hq0, zpow_ne_zero m'' hq0]
  have hCE : P * Q / (C * E) = (x * y)⁻¹ * γ ^ 2 * q ^ (2 + m + m'') := by
    dsimp [P, Q, C, E]; rw [zpow_add₀ hq0, zpow_add₀ hq0, zpow_two, zpow_neg, zpow_neg]
    field_simp [hγ0, hx0, hy0, hq0, zpow_ne_zero m hq0, zpow_ne_zero m'' hq0]
  have hBE : P * Q / (B * E) = (x * y)⁻¹ * q ^ (2 - m + m'') := by
    dsimp [P, Q, B, E]; rw [zpow_add₀ hq0, zpow_sub₀ hq0, zpow_two, zpow_neg]
    field_simp [hγ0, hx0, hy0, hq0, zpow_ne_zero m hq0, zpow_ne_zero m'' hq0]
  have hCD : P * Q / (C * D) = (x * y)⁻¹ * q ^ (2 + m - m'') := by
    dsimp [P, Q, C, D]; rw [zpow_sub₀ hq0, zpow_add₀ hq0, zpow_two, zpow_neg]
    field_simp [hγ0, hx0, hy0, hq0, zpow_ne_zero m hq0, zpow_ne_zero m'' hq0]
  have hNgamma : qBracket γ * (p (P * Q) * p Q * p (Q / P)) = (1 / 2 : ℂ) * normVGamma qh γ := by
    dsimp [p]; rw [normVGamma_def, thetaH_def, hq_def, hQ_def,
      qPochhammerInf_eq_mul_shift hq2 (γ ^ 2),
      show Q / P = Q * γ⁻¹ ^ 2 by dsimp [P]; rw [div_eq_mul_inv, inv_pow]]
    have hbr : γ⁻¹ * (1 - γ ^ 2) = -qBracket γ := by rw [qBracket_def]; field_simp [hγ0]; ring
    dsimp [P]; rw [← mul_assoc γ⁻¹, hbr]; ring
  have hN0 : normVGamma qh γ ≠ 0 := by rw [normVGamma_def]; exact mul_ne_zero (by norm_num) hH
  have hεratio : (ε' / ε) ^ m'' * ε ^ m'' = ε' ^ m'' := by
    rw [div_zpow, div_mul_cancel₀ _ (zpow_ne_zero m'' hε0)]
  have hqh00 : qh ^ (m ^ 2) * qh ^ (m'' ^ 2) = qh ^ (m ^ 2 + m'' ^ 2) := (zpow_add₀ hqh0 _ _).symm
  have hgam00 : γ ^ m * γ ^ m'' = γ ^ (m + m'') := (zpow_add₀ hγ0 _ _).symm
  rw [hBC, hDE, hBD, hCE, hBE, hCD, hconv_eq]
  simp only [vGammaV_def, add_zero, zero_add, sub_zero, zpow_zero, mul_one,
    zero_pow (by decide : 2 ≠ 0)]
  rw [hq_def, hQ_def, ← hPC, ← hQB, ← hQC, ← hPB, ← hPE, ← hQD, ← hPD, ← hQE]
  set R := p ((x * y)⁻¹ * γ ^ 2 * q ^ (2 + m + m'')) * p ((x * y)⁻¹ * γ⁻¹ ^ 2 * q ^ (2 - m - m'')) *
    p ((x * y)⁻¹ * q ^ (2 + m - m'')) * p ((x * y)⁻¹ * q ^ (2 - m + m'')) / p (Q / (x * y) ^ 2)
  calc _ = ((normVGamma qh γ)⁻¹ * (qBracket γ * (p (P * Q) * p Q * p (Q / P)))) *
        (normVGamma qh γ)⁻¹ * (-ε) ^ m * ε' ^ m'' * (qh ^ (m ^ 2) * qh ^ (m'' ^ 2)) *
        (γ ^ m * γ ^ m'') * ((p (P * Q / B) / p (P * Q / B)) * (p (P * Q / C) / p (P * Q / C)) *
        (p (P * Q / D) / p (P * Q / D)) * (p (P * Q / E) / p (P * Q / E)) *
        (p (Q / B) / p (Q / B)) * (p (Q / C) / p (Q / C)) * (p (Q / D) / p (Q / D)) *
        (p (Q / E) / p (Q / E)) * (p (Q / x ^ 2) / p (Q / x ^ 2)) *
        (p (Q / y ^ 2) / p (Q / y ^ 2))) * R := by dsimp [R, p]; ring
    _ = _ := by
      rw [hNgamma, div_self (hPB ▸ hx4), div_self (hPC ▸ hx1), div_self (hPD ▸ hy4),
        div_self (hPE ▸ hy1), div_self (hQB ▸ hx2), div_self (hQC ▸ hx3), div_self (hQD ▸ hy2),
        div_self (hQE ▸ hy3), div_self hdx, div_self hdy, hqh00, hgam00, ← hεratio]
      field_simp [hN0]
private lemma qPochhammer_eq_prod (a q : ℂ) (n : ℕ) :
    qPochhammer a q n = ∏ k ∈ Finset.range n, (1 - a * q ^ k) := by
  induction n with | zero => simp | succ n ih => rw [qPochhammer_succ, Finset.prod_range_succ, ih]
private lemma norm_qPochhammerInf_mul_zpow_le {Q : ℂ} (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℂ), ‖a‖ ≤ A → ∀ n : ℕ,
      ‖qPochhammerInf (a * Q ^ (n : ℤ)) Q‖ ≤ C ∧
      ‖qPochhammerInf (a * Q ^ (-(n : ℤ))) Q‖ ≤
        C * A ^ n * ‖Q‖ ^ (-((n * (n + 1) / 2 : ℕ) : ℤ)) := by
  have hQpos : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
  set C₀ : ℝ := (1 + A) * Real.exp (‖Q‖ * A / (1 - ‖Q‖))
  set C : ℝ := C₀ * Real.exp (A⁻¹ / (1 - ‖Q‖))
  have hle_C0 : ∀ z : ℂ, ‖z‖ ≤ A → ‖qPochhammerInf z Q‖ ≤ C₀ := fun z hz =>
    (norm_qPochhammerInf_le hQ z).trans (mul_le_mul
      ((norm_sub_le _ _).trans (by rw [norm_one]; linarith))
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hz (norm_nonneg Q)) (by linarith)))
      (by positivity) (by positivity))
  refine ⟨C, by positivity, fun a ha n => ⟨?_, ?_⟩⟩
  · have haQ : ‖a * Q ^ (n : ℤ)‖ ≤ A := by
      rw [norm_mul, norm_zpow, zpow_natCast]
      exact (mul_le_mul_of_nonneg_right ha (pow_nonneg (norm_nonneg Q) n)).trans
        (mul_le_of_le_one_right hA.le (pow_le_one₀ (norm_nonneg Q) hQ.le))
    exact (hle_C0 _ haQ).trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (by positivity)))
  · have hsplit := qPochhammerInf_eq_qPochhammer_mul hQ (a * Q ^ (-(n : ℤ))) n
    rw [mul_assoc, ← zpow_natCast Q n, ← zpow_add₀ hQ0, neg_add_cancel, zpow_zero,
      mul_one] at hsplit
    rw [hsplit, norm_mul, qPochhammer_eq_prod, norm_prod]
    have hfac : ∀ j ∈ Finset.range n,
        ‖1 - a * Q ^ (-(n : ℤ)) * Q ^ j‖ ≤
          A * ‖Q‖ ^ (-((n - j : ℕ) : ℤ)) * Real.exp (A⁻¹ * ‖Q‖ ^ (n - j)) := fun j hj => by
      have hjn : j < n := Finset.mem_range.mp hj
      rw [show a * Q ^ (-(n : ℤ)) * Q ^ j = a * Q ^ (-((n - j : ℕ) : ℤ)) by
        rw [mul_assoc, ← zpow_natCast Q j, ← zpow_add₀ hQ0]; congr 2; omega]
      have hle : ‖1 - a * Q ^ (-((n - j : ℕ) : ℤ))‖ ≤
          A * ‖Q‖ ^ (-((n - j : ℕ) : ℤ)) * (1 + A⁻¹ * ‖Q‖ ^ (n - j)) := by
        calc ‖1 - a * Q ^ (-((n - j : ℕ) : ℤ))‖
            ≤ 1 + ‖a‖ * ‖Q‖ ^ (-((n - j : ℕ) : ℤ)) :=
              (norm_sub_le _ _).trans_eq (by rw [norm_one, norm_mul, norm_zpow])
          _ ≤ 1 + A * ‖Q‖ ^ (-((n - j : ℕ) : ℤ)) := by gcongr
          _ = _ := by rw [zpow_neg, zpow_natCast]; field_simp [hA.ne',
            pow_ne_zero _ hQpos.ne']; ring
      exact hle.trans (mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (A⁻¹ * ‖Q‖ ^ (n - j))]) (by positivity))
    have hprod_le : (∏ j ∈ Finset.range n, ‖1 - a * Q ^ (-(n : ℤ)) * Q ^ j‖) ≤
        A ^ n * ‖Q‖ ^ (-((n * (n + 1) / 2 : ℕ) : ℤ)) * Real.exp (A⁻¹ / (1 - ‖Q‖)) := by
      have hsum_idx : (∑ j ∈ Finset.range n, (-((n - j : ℕ) : ℤ))) =
          -((n * (n + 1) / 2 : ℕ) : ℤ) := by
        rw [Finset.sum_neg_distrib, neg_inj]
        have hnat : (∑ j ∈ Finset.range n, (n - j)) = n * (n + 1) / 2 := by
          rw [show (∑ j ∈ Finset.range n, (n - j)) = ∑ k ∈ Finset.range n, (k + 1) by
            rw [← Finset.sum_range_reflect (fun k => k + 1) n]
            exact Finset.sum_congr rfl fun j hj => by have := Finset.mem_range.mp hj; omega,
            Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
            Finset.sum_range_id]
          have h1 := Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
          have h2 := Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
          have h3 : n * (n + 1) = n * (n - 1) + 2 * n := by
            cases n with | zero => simp | succ m => simp; ring
          omega
        exact_mod_cast hnat
      have hprod_Q : (∏ j ∈ Finset.range n, ‖Q‖ ^ (-((n - j : ℕ) : ℤ))) =
          ‖Q‖ ^ (-((n * (n + 1) / 2 : ℕ) : ℤ)) := by
        rw [← hsum_idx]
        induction (Finset.range n) using Finset.induction_on with
        | empty => simp
        | insert x s hxs ih => rw [Finset.prod_insert hxs, Finset.sum_insert hxs, ih,
          zpow_add₀ hQpos.ne']
      have hgeom : (∑ j ∈ Finset.range n, ‖Q‖ ^ (n - j)) ≤ (1 - ‖Q‖)⁻¹ := by
        rw [show (∑ j ∈ Finset.range n, ‖Q‖ ^ (n - j)) = ∑ k ∈ Finset.range n, ‖Q‖ ^ (k + 1) by
          rw [← Finset.sum_range_reflect (fun k => ‖Q‖ ^ (k + 1)) n]
          exact Finset.sum_congr rfl fun j hj => by
            have := Finset.mem_range.mp hj; congr 1; omega]
        calc _ ≤ ∑ k ∈ Finset.range n, ‖Q‖ ^ k := Finset.sum_le_sum fun k _ => by
              rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hQpos.le k) hQ.le
          _ = (1 - ‖Q‖ ^ n) / (1 - ‖Q‖) := by
              rw [geom_sum_eq hQ.ne]; field_simp [sub_ne_zero.mpr hQ.ne,
                sub_ne_zero.mpr hQ.ne']; ring
          _ ≤ (1 - ‖Q‖)⁻¹ := by rw [← one_div]; gcongr; linarith [pow_nonneg hQpos.le n]
      calc _ ≤ ∏ j ∈ Finset.range n,
              (A * ‖Q‖ ^ (-((n - j : ℕ) : ℤ)) * Real.exp (A⁻¹ * ‖Q‖ ^ (n - j))) :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hfac
        _ = A ^ n * ‖Q‖ ^ (-((n * (n + 1) / 2 : ℕ) : ℤ)) *
            Real.exp (A⁻¹ * ∑ j ∈ Finset.range n, ‖Q‖ ^ (n - j)) := by
          simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← Real.exp_sum,
            ← Finset.mul_sum, hprod_Q]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hgeom (by positivity)))
            (by positivity)
    exact (mul_le_mul hprod_le (hle_C0 a ha) (norm_nonneg _) (by positivity)).trans_eq
      (by dsimp [C]; ring)
private lemma norm_vGammaV_even_num_le {qh γ ε x : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0)
    (hγ0 : γ ≠ 0) (hε : ε ^ 2 = 1) (hx0 : x ≠ 0) (m : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℂ), 1 ≤ ‖s‖ → ∀ k : ℤ,
      ‖vGammaV qh γ ε (x * s) m (2 * k) *
          qPochhammerInf ((qh ^ 2) ^ 2 / (x * s) ^ 2) ((qh ^ 2) ^ 2)‖ ≤
        C * (‖qh ^ 2‖ / ‖x‖) ^ (2 * k.natAbs) ∧
      ‖vGammaV qh γ ε (x * s) (2 * k) m *
          qPochhammerInf ((qh ^ 2) ^ 2 / (x * s) ^ 2) ((qh ^ 2) ^ 2)‖ ≤
        C * (‖qh ^ 2‖ / ‖x‖) ^ (2 * k.natAbs) := by
  have hq := norm_sq_lt_one hqh; have hq2 := norm_sq_lt_one hq
  have hq0 := pow_ne_zero 2 hqh0; have hQ0 := pow_ne_zero 2 hq0
  have hqpos : 0 < ‖qh ^ 2‖ := norm_pos_iff.mpr hq0
  have hγpos : 0 < ‖γ‖ := norm_pos_iff.mpr hγ0; have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hεn : ‖ε‖ = 1 := by
    have h1 : ‖ε‖ ^ 2 = 1 := by rw [← norm_pow, hε, norm_one]
    nlinarith [norm_nonneg ε]
  set q := qh ^ 2; set Q := q ^ 2
  set A1 : ℝ := ‖x⁻¹ * γ ^ 2 * q ^ (2 + m)‖; set A2 : ℝ := ‖x⁻¹ * γ⁻¹ ^ 2 * q ^ (2 - m)‖
  set A3 : ℝ := ‖x⁻¹ * q ^ (2 + m)‖; set A4 : ℝ := ‖x⁻¹ * q ^ (2 - m)‖
  obtain ⟨C1, hC1, hb1⟩ := norm_qPochhammerInf_mul_zpow_le hq2 hQ0 (A := A1) (by
    exact norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero (inv_ne_zero hx0) (pow_ne_zero 2 hγ0))
      (zpow_ne_zero _ hq0)))
  obtain ⟨C2, hC2, hb2⟩ := norm_qPochhammerInf_mul_zpow_le hq2 hQ0 (A := A2) (by
    exact norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero (inv_ne_zero hx0)
      (pow_ne_zero 2 (inv_ne_zero hγ0))) (zpow_ne_zero _ hq0)))
  obtain ⟨C3, hC3, hb3⟩ := norm_qPochhammerInf_mul_zpow_le hq2 hQ0 (A := A3)
    (norm_pos_iff.mpr (mul_ne_zero (inv_ne_zero hx0) (zpow_ne_zero _ hq0)))
  obtain ⟨C4, hC4, hb4⟩ := norm_qPochhammerInf_mul_zpow_le hq2 hQ0 (A := A4)
    (norm_pos_iff.mpr (mul_ne_zero (inv_ne_zero hx0) (zpow_ne_zero _ hq0)))
  set C : ℝ := (‖(normVGamma qh γ)⁻¹‖ + 1) * ‖qh‖ ^ (m ^ 2) * ‖γ‖ ^ m * (C1 * C2 * C3 * C4)
  have hq2_cancel : ∀ n : ℕ, ‖q‖ ^ (2 * (n : ℤ) ^ 2) *
      (‖Q‖ ^ (-((n * (n + 1) / 2 : ℕ) : ℤ))) ^ 2 * (‖q‖ ^ 4) ^ n = ‖q‖ ^ (2 * n) := fun n => by
    have hcast : (2 : ℤ) * ((n * (n + 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
    rw [show ‖Q‖ = ‖q‖ ^ 2 from norm_pow q 2, ← pow_mul ‖q‖ 4 n, ← zpow_natCast ‖q‖ 2,
      ← zpow_natCast _ 2, ← zpow_mul, ← zpow_mul, ← zpow_natCast ‖q‖ (4 * n),
      ← zpow_natCast ‖q‖ (2 * n), ← zpow_add₀ hqpos.ne', ← zpow_add₀ hqpos.ne']
    congr 1; simp only [Nat.cast_mul, Nat.cast_ofNat]; linear_combination -2 * hcast
  have hq4 : ‖q‖ ^ (2 + m) * ‖q‖ ^ (2 - m) = ‖q‖ ^ 4 := by
    rw [← zpow_add₀ hqpos.ne', show (2 + m) + (2 - m) = (4 : ℕ) by ring, zpow_natCast]
  have hA23 : A2 * A3 = ‖q‖ ^ 4 / (‖x‖ ^ 2 * ‖γ‖ ^ 2) := by
    dsimp [A2, A3]; simp only [norm_mul, norm_inv, norm_pow, norm_zpow]
    calc _ = (‖x‖⁻¹ ^ 2 * ‖γ‖⁻¹ ^ 2) * (‖q‖ ^ (2 + m) * ‖q‖ ^ (2 - m)) := by ring
      _ = _ := by rw [hq4]; field_simp [hxpos.ne', hγpos.ne']
  have hA14 : A1 * A4 = ‖q‖ ^ 4 * ‖γ‖ ^ 2 / ‖x‖ ^ 2 := by
    dsimp [A1, A4]; simp only [norm_mul, norm_inv, norm_pow, norm_zpow]
    calc _ = (‖x‖⁻¹ ^ 2 * ‖γ‖ ^ 2) * (‖q‖ ^ (2 + m) * ‖q‖ ^ (2 - m)) := by ring
      _ = _ := by rw [hq4]; field_simp [hxpos.ne', hγpos.ne']
  have hmain : ∀ (s : ℂ), 1 ≤ ‖s‖ → ∀ k : ℤ,
      ‖(normVGamma qh γ)⁻¹ * qh ^ (m ^ 2 + (2 * k) ^ 2) * γ ^ (m + 2 * k) *
        (qPochhammerInf ((x * s)⁻¹ * γ ^ 2 * q ^ (2 + m + 2 * k)) Q *
          qPochhammerInf ((x * s)⁻¹ * γ⁻¹ ^ 2 * q ^ (2 - m - 2 * k)) Q *
          qPochhammerInf ((x * s)⁻¹ * q ^ (2 + m - 2 * k)) Q *
          qPochhammerInf ((x * s)⁻¹ * q ^ (2 - m + 2 * k)) Q)‖ ≤
      C * (‖q‖ / ‖x‖) ^ (2 * k.natAbs) := fun s hs k => by
    have hle_div : ∀ c : ℂ, ‖c / s‖ ≤ ‖c‖ := fun c => by
      rw [norm_div]; exact div_le_self (norm_nonneg c) hs
    have hQp : ∀ j : ℤ, q ^ (j + 2 * k) = q ^ j * Q ^ k := fun j => by
      dsimp [Q]; rw [← zpow_natCast q 2, ← zpow_mul, ← zpow_add₀ hq0]; push_cast; rfl
    have hQm : ∀ j : ℤ, q ^ (j - 2 * k) = q ^ j * Q ^ (-k) := fun j => by
      dsimp [Q]; rw [← zpow_natCast q 2, ← zpow_mul, ← zpow_add₀ hq0]; congr 1; push_cast; ring
    simp only [norm_mul, norm_zpow]
    have hqh_eq : ‖qh‖ ^ (m ^ 2 + (2 * k) ^ 2) = ‖qh‖ ^ (m ^ 2) * ‖q‖ ^ (2 * k ^ 2) := by
      dsimp [q]; rw [norm_pow, ← zpow_natCast ‖qh‖ 2, ← zpow_mul,
        ← zpow_add₀ (norm_pos_iff.mpr hqh0).ne']; congr 1; push_cast; ring
    rw [hqh_eq, zpow_add₀ hγpos.ne' m (2 * k),
      show (x * s)⁻¹ * γ ^ 2 * q ^ (2 + m + 2 * k) = (x⁻¹ * γ ^ 2 * q ^ (2 + m)) / s * Q ^ k by
        rw [hQp (2 + m), mul_inv, div_eq_mul_inv]; ring,
      show (x * s)⁻¹ * γ⁻¹ ^ 2 * q ^ (2 - m - 2 * k) =
          (x⁻¹ * γ⁻¹ ^ 2 * q ^ (2 - m)) / s * Q ^ (-k) by
        rw [hQm (2 - m), mul_inv, div_eq_mul_inv]; ring,
      show (x * s)⁻¹ * q ^ (2 + m - 2 * k) = (x⁻¹ * q ^ (2 + m)) / s * Q ^ (-k) by
        rw [hQm (2 + m), mul_inv, div_eq_mul_inv]; ring,
      show (x * s)⁻¹ * q ^ (2 - m + 2 * k) = (x⁻¹ * q ^ (2 - m)) / s * Q ^ k by
        rw [hQp (2 - m), mul_inv, div_eq_mul_inv]; ring]
    have h4 : ‖q‖ ^ (2 * k ^ 2) * ‖γ‖ ^ (2 * k) *
        (‖qPochhammerInf ((x⁻¹ * γ ^ 2 * q ^ (2 + m)) / s * Q ^ k) Q‖ *
          ‖qPochhammerInf ((x⁻¹ * γ⁻¹ ^ 2 * q ^ (2 - m)) / s * Q ^ (-k)) Q‖ *
          ‖qPochhammerInf ((x⁻¹ * q ^ (2 + m)) / s * Q ^ (-k)) Q‖ *
          ‖qPochhammerInf ((x⁻¹ * q ^ (2 - m)) / s * Q ^ k) Q‖) ≤
        (C1 * C2 * C3 * C4) * (‖q‖ / ‖x‖) ^ (2 * k.natAbs) := by
      rcases Int.natAbs_eq k with hk | hk
      · set n := k.natAbs; rw [hk]
        have hp : ‖qPochhammerInf ((x⁻¹ * γ ^ 2 * q ^ (2 + m)) / s * Q ^ (n : ℤ)) Q‖ *
            ‖qPochhammerInf ((x⁻¹ * γ⁻¹ ^ 2 * q ^ (2 - m)) / s * Q ^ (-(n : ℤ))) Q‖ *
            ‖qPochhammerInf ((x⁻¹ * q ^ (2 + m)) / s * Q ^ (-(n : ℤ))) Q‖ *
            ‖qPochhammerInf ((x⁻¹ * q ^ (2 - m)) / s * Q ^ (n : ℤ)) Q‖ ≤
            (C1 * C2 * C3 * C4) * (A2 * A3) ^ n * (‖Q‖ ^ (-((n * (n + 1) / 2 : ℕ) : ℤ))) ^ 2 :=
          (mul_le_mul (mul_le_mul (mul_le_mul (hb1 _ (hle_div _) n).1 (hb2 _ (hle_div _) n).2
            (norm_nonneg _) (by positivity)) (hb3 _ (hle_div _) n).2 (norm_nonneg _)
            (by positivity)) (hb4 _ (hle_div _) n).1 (norm_nonneg _) (by positivity)).trans_eq
            (by ring)
        refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq ?_
        rw [hA23, div_pow, mul_pow, show ‖γ‖ ^ (2 * (n : ℤ)) = (‖γ‖ ^ 2) ^ n by
          rw [← zpow_natCast ‖γ‖ 2, ← zpow_natCast _ n, ← zpow_mul]; push_cast; rfl]
        calc _ = (C1 * C2 * C3 * C4) * (‖q‖ ^ (2 * (n : ℤ) ^ 2) *
              (‖Q‖ ^ (-((n * (n + 1) / 2 : ℕ) : ℤ))) ^ 2 * (‖q‖ ^ 4) ^ n) *
              ((‖γ‖ ^ 2) ^ n / (‖γ‖ ^ 2) ^ n) / (‖x‖ ^ 2) ^ n := by ring
          _ = _ := by
            rw [hq2_cancel n, div_self (pow_ne_zero n (pow_ne_zero 2 hγpos.ne')), mul_one,
              ← pow_mul ‖x‖ 2 n, mul_div_assoc, ← div_pow]
      · set n := k.natAbs; rw [hk]; simp only [neg_neg, neg_sq]
        have hp : ‖qPochhammerInf ((x⁻¹ * γ ^ 2 * q ^ (2 + m)) / s * Q ^ (-(n : ℤ))) Q‖ *
            ‖qPochhammerInf ((x⁻¹ * γ⁻¹ ^ 2 * q ^ (2 - m)) / s * Q ^ (n : ℤ)) Q‖ *
            ‖qPochhammerInf ((x⁻¹ * q ^ (2 + m)) / s * Q ^ (n : ℤ)) Q‖ *
            ‖qPochhammerInf ((x⁻¹ * q ^ (2 - m)) / s * Q ^ (-(n : ℤ))) Q‖ ≤
            (C1 * C2 * C3 * C4) * (A1 * A4) ^ n * (‖Q‖ ^ (-((n * (n + 1) / 2 : ℕ) : ℤ))) ^ 2 :=
          (mul_le_mul (mul_le_mul (mul_le_mul (hb1 _ (hle_div _) n).2 (hb2 _ (hle_div _) n).1
            (norm_nonneg _) (by positivity)) (hb3 _ (hle_div _) n).1 (norm_nonneg _)
            (by positivity)) (hb4 _ (hle_div _) n).2 (norm_nonneg _) (by positivity)).trans_eq
            (by ring)
        refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq ?_
        rw [hA14, div_pow, mul_pow, show ‖γ‖ ^ (2 * -(n : ℤ)) = ((‖γ‖ ^ 2) ^ n)⁻¹ by
          rw [← zpow_natCast ‖γ‖ 2, ← zpow_natCast _ n, ← zpow_neg, ← zpow_mul]; push_cast; rfl]
        calc _ = (C1 * C2 * C3 * C4) * (‖q‖ ^ (2 * (n : ℤ) ^ 2) *
              (‖Q‖ ^ (-((n * (n + 1) / 2 : ℕ) : ℤ))) ^ 2 * (‖q‖ ^ 4) ^ n) *
              (((‖γ‖ ^ 2) ^ n)⁻¹ * (‖γ‖ ^ 2) ^ n) / (‖x‖ ^ 2) ^ n := by ring
          _ = _ := by
            rw [hq2_cancel n, inv_mul_cancel₀ (pow_ne_zero n (pow_ne_zero 2 hγpos.ne')), mul_one,
              ← pow_mul ‖x‖ 2 n, mul_div_assoc, ← div_pow]
    calc _ = ‖(normVGamma qh γ)⁻¹‖ * ‖qh‖ ^ (m ^ 2) * ‖γ‖ ^ m *
          (‖q‖ ^ (2 * k ^ 2) * ‖γ‖ ^ (2 * k) *
            (‖qPochhammerInf ((x⁻¹ * γ ^ 2 * q ^ (2 + m)) / s * Q ^ k) Q‖ *
              ‖qPochhammerInf ((x⁻¹ * γ⁻¹ ^ 2 * q ^ (2 - m)) / s * Q ^ (-k)) Q‖ *
              ‖qPochhammerInf ((x⁻¹ * q ^ (2 + m)) / s * Q ^ (-k)) Q‖ *
              ‖qPochhammerInf ((x⁻¹ * q ^ (2 - m)) / s * Q ^ k) Q‖)) := by ring
      _ ≤ (‖(normVGamma qh γ)⁻¹‖ + 1) * ‖qh‖ ^ (m ^ 2) * ‖γ‖ ^ m *
            ((C1 * C2 * C3 * C4) * (‖q‖ / ‖x‖) ^ (2 * k.natAbs)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
            (by positivity)) (by positivity)) h4 (by positivity) (by positivity)
      _ = C * (‖q‖ / ‖x‖) ^ (2 * k.natAbs) := by dsimp [C]; ring
  have hsym : ∀ (s : ℂ) (k : ℤ),
      ‖vGammaV qh γ ε (x * s) (2 * k) m‖ = ‖vGammaV qh γ ε (x * s) m (2 * k)‖ := fun s k => by
    simp only [vGammaV_def, norm_mul, norm_div, norm_zpow, norm_neg, hεn, one_zpow, mul_one,
      show (2 * k) ^ 2 + m ^ 2 = m ^ 2 + (2 * k) ^ 2 by ring,
      show 2 * k + m = m + 2 * k by ring, show 2 + 2 * k + m = 2 + m + 2 * k by ring,
      show 2 - 2 * k - m = 2 - m - 2 * k by ring, show 2 + 2 * k - m = 2 - m + 2 * k by ring,
      show 2 - 2 * k + m = 2 + m - 2 * k by ring]; ring
  refine ⟨C, by positivity, fun s hs k => ?_⟩
  have h1 : ‖vGammaV qh γ ε (x * s) m (2 * k) * qPochhammerInf (Q / (x * s) ^ 2) Q‖ ≤
      C * (‖q‖ / ‖x‖) ^ (2 * k.natAbs) := by
    by_cases hd : qPochhammerInf (Q / (x * s) ^ 2) Q = 0
    · simp only [hd, mul_zero, norm_zero]; positivity
    · rw [vGammaV_def, mul_assoc, div_mul_cancel₀ _ hd]
      refine (le_of_eq ?_).trans (hmain s hs k)
      simp only [norm_mul, norm_zpow, norm_neg, hεn, one_zpow, mul_one]; rfl
  exact ⟨h1, by rw [norm_mul, hsym, ← norm_mul]; exact h1⟩
private lemma norm_vGammaV_even_pair_le {qh γ ε ε' x y : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0)
    (hγ0 : γ ≠ 0) (hε : ε ^ 2 = 1) (hε' : ε' ^ 2 = 1) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (m m'' : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℂ), 1 ≤ ‖s‖ → ∀ k : ℤ,
      ‖vGammaV qh γ ε (x * s) m (2 * k) * qBracket (γ * (qh ^ 2) ^ (2 * k)) *
          vGammaV qh γ ε' (y * s) (2 * k) m''‖ *
        (‖qPochhammerInf ((qh ^ 2) ^ 2 / (x * s) ^ 2) ((qh ^ 2) ^ 2)‖ *
          ‖qPochhammerInf ((qh ^ 2) ^ 2 / (y * s) ^ 2) ((qh ^ 2) ^ 2)‖) ≤
      C * ((‖qh ^ 2‖ / ‖x * y‖) ^ 2) ^ k.natAbs := by
  have hq := norm_sq_lt_one hqh; have hq0 := pow_ne_zero 2 hqh0
  have hqpos : 0 < ‖qh ^ 2‖ := norm_pos_iff.mpr hq0
  obtain ⟨Cx, hCx, hbx⟩ := norm_vGammaV_even_num_le hqh hqh0 hγ0 hε hx0 m
  obtain ⟨Cy, hCy, hby⟩ := norm_vGammaV_even_num_le hqh hqh0 hγ0 hε' hy0 m''
  refine ⟨Cx * Cy * (‖γ‖ + ‖γ‖⁻¹), by positivity, fun s hs k => ?_⟩
  have hbr_le : ‖qBracket (γ * (qh ^ 2) ^ (2 * k))‖ ≤
      (‖γ‖ + ‖γ‖⁻¹) * ‖qh ^ 2‖ ^ (-(2 * (k.natAbs : ℤ))) := by
    rw [qBracket_def]
    calc ‖γ * (qh ^ 2) ^ (2 * k) - (γ * (qh ^ 2) ^ (2 * k))⁻¹‖
        ≤ ‖γ * (qh ^ 2) ^ (2 * k)‖ + ‖(γ * (qh ^ 2) ^ (2 * k))⁻¹‖ := norm_sub_le _ _
      _ = ‖γ‖ * ‖qh ^ 2‖ ^ (2 * k) + ‖γ‖⁻¹ * ‖qh ^ 2‖ ^ (-(2 * k)) := by
          rw [norm_inv, norm_mul, norm_zpow, mul_inv, ← zpow_neg]
      _ ≤ ‖γ‖ * ‖qh ^ 2‖ ^ (-(2 * (k.natAbs : ℤ))) +
            ‖γ‖⁻¹ * ‖qh ^ 2‖ ^ (-(2 * (k.natAbs : ℤ))) := by
          have h1 := zpow_le_zpow_right_of_le_one₀ hqpos hq.le
            (show -(2 * (k.natAbs : ℤ)) ≤ 2 * k by rcases Int.natAbs_eq k with hk | hk <;> omega)
          have h2 := zpow_le_zpow_right_of_le_one₀ hqpos hq.le
            (show -(2 * (k.natAbs : ℤ)) ≤ -(2 * k) by rcases Int.natAbs_eq k with hk | hk <;> omega)
          gcongr
      _ = (‖γ‖ + ‖γ‖⁻¹) * ‖qh ^ 2‖ ^ (-(2 * (k.natAbs : ℤ))) := by ring
  refine (le_of_eq (by simp only [norm_mul]; ring)).trans
    ((mul_le_mul (mul_le_mul (hbx s hs k).1 hbr_le (norm_nonneg _) (by positivity))
      (hby s hs k).2 (norm_nonneg _) (by positivity)).trans_eq ?_)
  have hq_exp : (‖qh ^ 2‖ / ‖x‖) ^ (2 * k.natAbs) * ‖qh ^ 2‖ ^ (-(2 * (k.natAbs : ℤ))) *
      (‖qh ^ 2‖ / ‖y‖) ^ (2 * k.natAbs) = ((‖qh ^ 2‖ / ‖x * y‖) ^ 2) ^ k.natAbs := by
    rw [div_pow, div_pow, zpow_neg, show ‖qh ^ 2‖ ^ (2 * (k.natAbs : ℤ)) = ‖qh ^ 2‖ ^ (2 * k.natAbs)
        by rw [show (2 : ℤ) * (k.natAbs : ℤ) = ((2 * k.natAbs : ℕ) : ℤ) by push_cast; ring,
          zpow_natCast],
      ← pow_mul (‖qh ^ 2‖ / ‖x * y‖) 2 k.natAbs, div_pow, norm_mul, mul_pow]
    field_simp [pow_ne_zero _ hqpos.ne', pow_ne_zero _ (norm_pos_iff.mpr hx0).ne',
      pow_ne_zero _ (norm_pos_iff.mpr hy0).ne']
  calc _ = Cx * Cy * (‖γ‖ + ‖γ‖⁻¹) * ((‖qh ^ 2‖ / ‖x‖) ^ (2 * k.natAbs) *
        ‖qh ^ 2‖ ^ (-(2 * (k.natAbs : ℤ))) * (‖qh ^ 2‖ / ‖y‖) ^ (2 * k.natAbs)) := by ring
    _ = _ := by rw [hq_exp]
private lemma summable_geom_natAbs {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℝ) :
    Summable (fun k : ℤ => K * r ^ k.natAbs) := by
  have hnat : Summable (fun n : ℕ => K * r ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left K
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨by simpa using hnat, by simpa using hnat⟩
private lemma eventually_qPochhammerInf_div_ne_zero {Q : ℂ} (hQ : ‖Q‖ < 1) (a : ℂ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, qPochhammerInf (a / (1 + (t : ℂ))) Q ≠ 0 := by
  have htend : Tendsto (fun n : ℕ => ‖a‖ * ‖Q‖ ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg Q) hQ).const_mul ‖a‖
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds zero_lt_one)).exists
  have hfin : ∀ j ∈ Finset.range N, ∀ᶠ t : ℝ in 𝓝[>] 0, 1 + (t : ℂ) ≠ a * Q ^ j := fun j _ => by
    have hcont : Continuous (fun t : ℝ => (1 : ℂ) + (t : ℂ)) :=
      continuous_const.add Complex.continuous_ofReal
    by_cases h0 : (1 : ℂ) = a * Q ^ j
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) heq
      have := congrArg Complex.re heq; rw [← h0] at this; simp at this; linarith
    · exact (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (isOpen_ne.mem_nhds (by simpa using h0))
  filter_upwards [(Filter.eventually_all_finset (Finset.range N)).mpr hfin, self_mem_nhdsWithin]
    with t hne (ht : 0 < t)
  have hg1 : 1 < ‖(1 : ℂ) + (t : ℂ)‖ := by
    rw [show (1 : ℂ) + (t : ℂ) = ((1 + t : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]; linarith
  have hg0 : (1 : ℂ) + (t : ℂ) ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [qPochhammerInf_eq_qPochhammer_mul hQ _ N]
  refine mul_ne_zero ?_ (qPochhammerInf_ne_zero_of_norm_lt_one hQ ?_)
  · rw [qPochhammer_eq_prod]; refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    intro h0; apply hne j hj
    have h1 := sub_eq_zero.mp h0; field_simp [hg0] at h1; exact h1
  · rw [norm_mul, norm_div, norm_pow, div_mul_eq_mul_div, div_lt_one (by linarith)]
    exact lt_trans hN hg1

/-- Even-sublattice summation law for $V_x^{(\epsilon)}$ (Section 5.3, eq. `V-sum`). -/
theorem vGammaV_sum_even {qh γ ε ε' x y : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (hγ0 : γ ≠ 0)
    (hε : ε ^ 2 = 1) (hε' : ε' ^ 2 = 1) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hH : thetaH (qh ^ 2) γ ≠ 0) (hxy : ‖qh ^ 2‖ < ‖x * y‖)
    (hdx : qPochhammerInf ((qh ^ 2) ^ 2 / x ^ 2) ((qh ^ 2) ^ 2) ≠ 0)
    (hdy : qPochhammerInf ((qh ^ 2) ^ 2 / y ^ 2) ((qh ^ 2) ^ 2) ≠ 0) (m m'' : ℤ) :
    (∑' k : ℤ, vGammaV qh γ ε x m (2 * k) * qBracket (γ * (qh ^ 2) ^ (2 * k)) *
      vGammaV qh γ ε' y (2 * k) m'') =
      (1 / 2 : ℂ) * (ε' / ε) ^ m'' * vGammaV qh γ ε (x * y) m m'' := by
  have hq := norm_sq_lt_one hqh; have hq2 := norm_sq_lt_one hq
  set q := qh ^ 2; set Q := q ^ 2
  let g : ℝ → ℂ := fun t => 1 + (t : ℂ)
  have hg_cont : Continuous g := continuous_const.add Complex.continuous_ofReal
  have hg_norm : ∀ {t : ℝ}, 0 ≤ t → ‖g t‖ = 1 + t := fun {t} ht => by
    rw [show g t = ((1 + t : ℝ) : ℂ) by dsimp [g]; push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have hg_ne0 : ∀ {t : ℝ}, 0 ≤ t → g t ≠ 0 := fun {t} ht =>
    norm_pos_iff.mp (by rw [hg_norm ht]; linarith)
  have hV_cont : ∀ {f : ℝ → ℂ} (_ : ContinuousAt f 0) (hf0 : f 0 ≠ 0)
      (_ : qPochhammerInf (Q / f 0 ^ 2) Q ≠ 0) (e : ℂ) (a b : ℤ),
      ContinuousAt (fun t : ℝ => vGammaV qh γ e (f t) a b) 0 := fun {f} hf hf0 hfd e a b => by
    have hp : ∀ c : ℂ, ContinuousAt (fun t : ℝ => qPochhammerInf ((f t)⁻¹ * c) Q) 0 := fun c =>
      (differentiable_qPochhammerInf_left hq2).continuous.continuousAt.comp
        ((hf.inv₀ hf0).mul continuousAt_const)
    have hp2 : ∀ c d : ℂ, ContinuousAt (fun t : ℝ => qPochhammerInf ((f t)⁻¹ * c * d) Q) 0 :=
      fun c d => (differentiable_qPochhammerInf_left hq2).continuous.continuousAt.comp
        (((hf.inv₀ hf0).mul continuousAt_const).mul continuousAt_const)
    have hden : ContinuousAt (fun t : ℝ => qPochhammerInf (Q / f t ^ 2) Q) 0 :=
      (differentiable_qPochhammerInf_left hq2).continuous.continuousAt.comp
        (continuousAt_const.div (hf.pow 2) (pow_ne_zero 2 hf0))
    simp only [vGammaV_def]
    exact continuousAt_const.mul
      (((((hp2 _ _).mul (hp2 _ _)).mul (hp _)).mul (hp _)).div hden hfd)
  have hden_ev : ∀ {z : ℂ}, z ≠ 0 → qPochhammerInf (Q / z ^ 2) Q ≠ 0 →
      ∀ᶠ t : ℝ in 𝓝[>] 0, ‖qPochhammerInf (Q / (z * g t) ^ 2) Q‖ ≥
        ‖qPochhammerInf (Q / z ^ 2) Q‖ / 2 := fun {z} hz0 hdz => by
    have hden : ContinuousAt (fun t : ℝ => qPochhammerInf (Q / (z * g t) ^ 2) Q) 0 :=
      (differentiable_qPochhammerInf_left hq2).continuous.continuousAt.comp
        (continuousAt_const.div ((continuousAt_const.mul hg_cont.continuousAt).pow 2)
          (by simp [g, hz0]))
    exact (hden.norm.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (le_mem_nhds (by simpa [g] using half_lt_self (norm_pos_iff.mpr hdz)))
  have hdx_ev := hden_ev hx0 hdx; have hdy_ev := hden_ev hy0 hdy
  let F : ℝ → ℤ → ℂ := fun t k =>
    vGammaV qh γ ε (x * g t) m (2 * k) * qBracket (γ * q ^ (2 * k)) *
      vGammaV qh γ ε' (y * g t) (2 * k) m''
  have hterm_lim : ∀ k : ℤ, Tendsto (fun t => F t k) (𝓝[>] 0) (𝓝 (F 0 k)) := fun k =>
    (((hV_cont (continuousAt_const.mul hg_cont.continuousAt) (by simp [g, hx0])
        (by simpa [g] using hdx) ε m (2 * k)).mul continuousAt_const).mul
      (hV_cont (continuousAt_const.mul hg_cont.continuousAt) (by simp [g, hy0])
        (by simpa [g] using hdy) ε' (2 * k) m'')).tendsto.mono_left nhdsWithin_le_nhds
  have hrhs_lim : Tendsto (fun t : ℝ => (1 / 2 : ℂ) * (ε' / ε) ^ m'' *
      vGammaV qh γ ε ((x * g t) * (y * g t)) m m'') (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℂ) * (ε' / ε) ^ m'' * vGammaV qh γ ε (x * y) m m'')) := by
    have hxy_pos : 0 < ‖x * y‖ := norm_pos_iff.mpr (mul_ne_zero hx0 hy0)
    have hdxy : qPochhammerInf (Q / (x * y) ^ 2) Q ≠ 0 :=
      qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by
        rw [norm_div, show ‖Q‖ = ‖q‖ ^ 2 from norm_pow q 2, norm_pow (x * y) 2,
          div_lt_one (pow_pos hxy_pos 2)]; nlinarith [norm_nonneg q])
    have hc := (continuousAt_const (y := (1 / 2 : ℂ) * (ε' / ε) ^ m'')).mul (hV_cont
      ((continuousAt_const.mul hg_cont.continuousAt).mul
        (continuousAt_const.mul hg_cont.continuousAt))
      (by simpa [g] using mul_ne_zero hx0 hy0) (by simpa [g] using hdxy) ε m m'')
    simpa [g, Pi.mul_def] using hc.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨C, hC, hpair⟩ := norm_vGammaV_even_pair_le hqh hqh0 hγ0 hε hε' hx0 hy0 m m''
  set r : ℝ := (‖q‖ / ‖x * y‖) ^ 2
  have hr1 : r < 1 := by
    have h1 : ‖q‖ / ‖x * y‖ < 1 := (div_lt_one (norm_pos_iff.mpr (mul_ne_zero hx0 hy0))).mpr hxy
    have h2 : 0 ≤ ‖q‖ / ‖x * y‖ := by positivity
    dsimp [r]; nlinarith
  set K : ℝ := C / ((‖qPochhammerInf (Q / x ^ 2) Q‖ / 2) * (‖qPochhammerInf (Q / y ^ 2) Q‖ / 2))
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ k : ℤ, ‖F t k‖ ≤ K * r ^ k.natAbs := by
    filter_upwards [self_mem_nhdsWithin, hdx_ev, hdy_ev] with t (ht : 0 < t) hdx_t hdy_t k
    have hgs : 1 ≤ ‖g t‖ := by rw [hg_norm ht.le]; linarith
    have hdx0 : 0 < ‖qPochhammerInf (Q / (x * g t) ^ 2) Q‖ := lt_of_lt_of_le (by positivity) hdx_t
    have hdy0 : 0 < ‖qPochhammerInf (Q / (y * g t) ^ 2) Q‖ := lt_of_lt_of_le (by positivity) hdy_t
    calc ‖F t k‖ ≤ C * r ^ k.natAbs /
          (‖qPochhammerInf (Q / (x * g t) ^ 2) Q‖ * ‖qPochhammerInf (Q / (y * g t) ^ 2) Q‖) :=
          (le_div_iff₀ (mul_pos hdx0 hdy0)).mpr (hpair (g t) hgs k)
      _ ≤ C * r ^ k.natAbs /
          ((‖qPochhammerInf (Q / x ^ 2) Q‖ / 2) * (‖qPochhammerInf (Q / y ^ 2) Q‖ / 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul hdx_t hdy_t (by positivity) hdx0.le)
      _ = K * r ^ k.natAbs := by dsimp [K]; ring
  have htsum_lim := tendsto_tsum_of_dominated_convergence (summable_geom_natAbs (sq_nonneg _) hr1 K)
    hterm_lim hbound
  have hev_eq : (fun t => ∑' k : ℤ, F t k) =ᶠ[𝓝[>] 0]
      (fun t => (1 / 2 : ℂ) * (ε' / ε) ^ m'' * vGammaV qh γ ε ((x * g t) * (y * g t)) m m'') := by
    filter_upwards [self_mem_nhdsWithin, hdx_ev, hdy_ev,
      eventually_qPochhammerInf_div_ne_zero hq2 (x⁻¹ * γ ^ 2 * q ^ (2 + m)),
      eventually_qPochhammerInf_div_ne_zero hq2 (x⁻¹ * γ⁻¹ ^ 2 * q ^ (2 - m)),
      eventually_qPochhammerInf_div_ne_zero hq2 (x⁻¹ * q ^ (2 + m)),
      eventually_qPochhammerInf_div_ne_zero hq2 (x⁻¹ * q ^ (2 - m)),
      eventually_qPochhammerInf_div_ne_zero hq2 (y⁻¹ * γ ^ 2 * q ^ (2 + m'')),
      eventually_qPochhammerInf_div_ne_zero hq2 (y⁻¹ * γ⁻¹ ^ 2 * q ^ (2 - m'')),
      eventually_qPochhammerInf_div_ne_zero hq2 (y⁻¹ * q ^ (2 + m'')),
      eventually_qPochhammerInf_div_ne_zero hq2 (y⁻¹ * q ^ (2 - m''))]
      with t (ht : 0 < t) hdx_t hdy_t h1 h2 h3 h4 h5 h6 h7 h8
    have hgt0 : g t ≠ 0 := hg_ne0 ht.le
    have hxy_t : ‖q‖ < ‖(x * g t) * (y * g t)‖ := by
      have hge : 1 ≤ ‖g t‖ := by rw [hg_norm ht.le]; linarith
      rw [show (x * g t) * (y * g t) = (x * y) * g t ^ 2 by ring, norm_mul, norm_pow (g t) 2]
      exact lt_of_lt_of_le hxy (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hge))
    have hrew : ∀ (z c : ℂ), (z * g t)⁻¹ * c = (z⁻¹ * c) / g t := fun z c => by
      rw [mul_inv, div_eq_mul_inv]; ring
    have hrew2 : ∀ (z c d : ℂ), (z * g t)⁻¹ * c * d = (z⁻¹ * c * d) / g t := fun z c d => by
      rw [mul_inv, div_eq_mul_inv]; ring
    exact vGammaV_sum_even_aux hqh hqh0 hγ0 hε hε' (mul_ne_zero hx0 hgt0) (mul_ne_zero hy0 hgt0)
      hH hxy_t m m'' (by rwa [hrew2]) (by rwa [hrew2]) (by rwa [hrew]) (by rwa [hrew])
      (by rwa [hrew2]) (by rwa [hrew2]) (by rwa [hrew]) (by rwa [hrew])
      (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hdx_t))
      (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hdy_t))
  simpa [F, g] using tendsto_nhds_unique (htsum_lim.congr' hev_eq) hrhs_lim

/-- Odd-sublattice summation law for $V_x^{(\epsilon)}$ obtained by shifting $\gamma \mapsto
\gamma q$ (Section 5.3, eq. `V-sum`). -/
theorem vGammaV_sum_odd {qh γ ε ε' x y : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (hγ0 : γ ≠ 0)
    (hε : ε ^ 2 = 1) (hε' : ε' ^ 2 = 1) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hH : thetaH (qh ^ 2) γ ≠ 0) (hxy : ‖qh ^ 2‖ < ‖x * y‖)
    (hdx : qPochhammerInf ((qh ^ 2) ^ 2 / x ^ 2) ((qh ^ 2) ^ 2) ≠ 0)
    (hdy : qPochhammerInf ((qh ^ 2) ^ 2 / y ^ 2) ((qh ^ 2) ^ 2) ≠ 0) (m m'' : ℤ) :
    (∑' k : ℤ, vGammaV qh γ ε x m (2 * k + 1) * qBracket (γ * (qh ^ 2) ^ (2 * k + 1)) *
      vGammaV qh γ ε' y (2 * k + 1) m'') =
      (1 / 2 : ℂ) * (ε * ε') * (ε' / ε) ^ m'' * vGammaV qh γ ε (x * y) m m'' := by
  have hq := norm_sq_lt_one hqh; have hq0 := pow_ne_zero 2 hqh0
  have hε0 : ε ≠ 0 := fun h => by rw [h] at hε; norm_num at hε
  have hε'0 : ε' ≠ 0 := fun h => by rw [h] at hε'; norm_num at hε'
  have hH' : thetaH (qh ^ 2) (γ * qh ^ 2) ≠ 0 := by
    rw [mul_comm, thetaH_mul_q hq hq0 hγ0]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hq0))
      (pow_ne_zero 2 (inv_ne_zero hγ0))) hH
  have hterm : ∀ k : ℤ, vGammaV qh γ ε x m (2 * k + 1) * qBracket (γ * (qh ^ 2) ^ (2 * k + 1)) *
      vGammaV qh γ ε' y (2 * k + 1) m'' =
      vGammaV qh (γ * qh ^ 2) ε x (m - 1) (2 * k) * qBracket ((γ * qh ^ 2) * (qh ^ 2) ^ (2 * k)) *
        vGammaV qh (γ * qh ^ 2) ε' y (2 * k) (m'' - 1) := fun k => by
    rw [(vGammaV_shift_gamma hqh hqh0 hγ0 hε m (2 * k)).1,
      (vGammaV_shift_gamma hqh hqh0 hγ0 hε' (2 * k) m'').2.1,
      show γ * (qh ^ 2) ^ (2 * k + 1) = (γ * qh ^ 2) * (qh ^ 2) ^ (2 * k) by
        rw [zpow_add_one₀ hq0]; ring]
  simp_rw [hterm]
  rw [vGammaV_sum_even hqh hqh0 (mul_ne_zero hγ0 hq0) hε hε' hx0 hy0 hH' hxy hdx hdy (m - 1)
    (m'' - 1), (vGammaV_shift_gamma hqh hqh0 hγ0 hε m m'').2.2]
  have hpow : (ε' / ε) ^ (m'' - 1) = (ε * ε') * (ε' / ε) ^ m'' := by
    rw [zpow_sub_one₀ (div_ne_zero hε'0 hε0), inv_div,
      show ε / ε' = ε * ε' by
        rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_right (by simpa [sq] using hε')]]; ring
  rw [hpow]; ring
private lemma summable_vGammaV_even {qh γ ε ε' x y : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0)
    (hγ0 : γ ≠ 0) (hε : ε ^ 2 = 1) (hε' : ε' ^ 2 = 1) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hxy : ‖qh ^ 2‖ < ‖x * y‖) (a b : ℤ) :
    Summable (fun k : ℤ => vGammaV qh γ ε x a (2 * k) * qBracket (γ * (qh ^ 2) ^ (2 * k)) *
      vGammaV qh γ ε' y (2 * k) b) := by
  set q := qh ^ 2; set Q := q ^ 2
  by_cases hdx0 : qPochhammerInf (Q / x ^ 2) Q = 0
  · refine (summable_zero (α := ℂ)).congr fun k => ?_
    symm; simp [vGammaV_def, show (qh ^ 2) ^ 2 = Q from rfl, hdx0]
  by_cases hdy0 : qPochhammerInf (Q / y ^ 2) Q = 0
  · refine (summable_zero (α := ℂ)).congr fun k => ?_
    symm; simp [vGammaV_def, show (qh ^ 2) ^ 2 = Q from rfl, hdy0]
  obtain ⟨C, hC, hpair⟩ := norm_vGammaV_even_pair_le hqh hqh0 hγ0 hε hε' hx0 hy0 a b
  set r : ℝ := (‖q‖ / ‖x * y‖) ^ 2
  have hr1 : r < 1 := by
    have h1 : ‖q‖ / ‖x * y‖ < 1 := (div_lt_one (norm_pos_iff.mpr (mul_ne_zero hx0 hy0))).mpr hxy
    have h2 : 0 ≤ ‖q‖ / ‖x * y‖ := by positivity
    dsimp [r]; nlinarith
  set K : ℝ := C / (‖qPochhammerInf (Q / x ^ 2) Q‖ * ‖qPochhammerInf (Q / y ^ 2) Q‖)
  refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    (summable_geom_natAbs (sq_nonneg _) hr1 K)).of_norm
  have h1 := hpair 1 (by simp) k; simp only [mul_one] at h1
  exact ((le_div_iff₀ (mul_pos (norm_pos_iff.mpr hdx0) (norm_pos_iff.mpr hdy0))).mpr h1).trans_eq
    (by dsimp [K]; ring)

/-- Full orthogonal summation law (`V-sum`, Section 5.3, eq. 5.11):
$$\sum_{m' \in \mathbb{Z}} V_x^{(\epsilon)}(m, m') [\gamma q^{m'}] V_y^{(\epsilon')}(m', m'') =
\delta_{\epsilon, \epsilon'} V_{xy}^{(\epsilon)}(m, m'').$$ -/
theorem vGammaV_sum {qh γ ε ε' x y : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (hγ0 : γ ≠ 0)
    (hε : ε ^ 2 = 1) (hε' : ε' ^ 2 = 1) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hH : thetaH (qh ^ 2) γ ≠ 0) (hxy : ‖qh ^ 2‖ < ‖x * y‖)
    (hdx : qPochhammerInf ((qh ^ 2) ^ 2 / x ^ 2) ((qh ^ 2) ^ 2) ≠ 0)
    (hdy : qPochhammerInf ((qh ^ 2) ^ 2 / y ^ 2) ((qh ^ 2) ^ 2) ≠ 0) (m m'' : ℤ) :
    (∑' m' : ℤ, vGammaV qh γ ε x m m' * qBracket (γ * (qh ^ 2) ^ m') *
      vGammaV qh γ ε' y m' m'') =
      if ε = ε' then vGammaV qh γ ε (x * y) m m'' else 0 := by
  have hq0 := pow_ne_zero 2 hqh0
  have hsum_even := summable_vGammaV_even hqh hqh0 hγ0 hε hε' hx0 hy0 hxy m m''
  have hsum_odd : Summable (fun k : ℤ => vGammaV qh γ ε x m (2 * k + 1) *
      qBracket (γ * (qh ^ 2) ^ (2 * k + 1)) * vGammaV qh γ ε' y (2 * k + 1) m'') := by
    refine (summable_vGammaV_even hqh hqh0 (mul_ne_zero hγ0 hq0) hε hε' hx0 hy0 hxy (m - 1)
      (m'' - 1)).congr fun k => ?_
    rw [(vGammaV_shift_gamma hqh hqh0 hγ0 hε m (2 * k)).1,
      (vGammaV_shift_gamma hqh hqh0 hγ0 hε' (2 * k) m'').2.1,
      show γ * (qh ^ 2) ^ (2 * k + 1) = (γ * qh ^ 2) * (qh ^ 2) ^ (2 * k) by
        rw [zpow_add_one₀ hq0]; ring]
  rw [tsum_int_even_add_odd hsum_even hsum_odd,
    vGammaV_sum_even hqh hqh0 hγ0 hε hε' hx0 hy0 hH hxy hdx hdy m m'',
    vGammaV_sum_odd hqh hqh0 hγ0 hε hε' hx0 hy0 hH hxy hdx hdy m m'']
  have hε0 : ε ≠ 0 := fun h => by rw [h] at hε; norm_num at hε
  split_ifs with heq
  · subst heq; rw [div_self hε0, one_zpow, ← sq, hε]; ring
  · have hneg : ε * ε' = -1 := by
      rcases sq_eq_one_iff.mp hε with rfl | rfl <;> rcases sq_eq_one_iff.mp hε' with rfl | rfl
      · exact absurd rfl heq
      · norm_num
      · norm_num
      · exact absurd rfl heq
    rw [hneg]; ring

/-- Projection idempotence and orthogonality
$\mathcal{P}^{(\epsilon)} \mathcal{P}^{(\epsilon')} = \delta_{\epsilon, \epsilon'}
\mathcal{P}^{(\epsilon)}$ (Section 5.3, eq. 5.12). -/
theorem vGammaProj_mul {qh γ ε ε' : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (hγ0 : γ ≠ 0)
    (hε : ε ^ 2 = 1) (hε' : ε' ^ 2 = 1) (hH : thetaH (qh ^ 2) γ ≠ 0) (m m'' : ℤ) :
    (∑' m' : ℤ, vGammaProj qh γ ε m m' * vGammaProj qh γ ε' m' m'') =
      if ε = ε' then vGammaProj qh γ ε m m'' else 0 := by
  have hq := norm_sq_lt_one hqh; have hq2 := norm_sq_lt_one hq
  have h1 : ‖qh ^ 2‖ < ‖(1 : ℂ) * 1‖ := by simpa using hq
  have hd1 : qPochhammerInf ((qh ^ 2) ^ 2 / (1 : ℂ) ^ 2) ((qh ^ 2) ^ 2) ≠ 0 := by
    simpa using qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  simp only [vGammaProj_def, mul_assoc]
  rw [tsum_mul_left, show (∑' m' : ℤ, vGammaV qh γ ε 1 m m' *
      (qBracket (γ * (qh ^ 2) ^ m') * vGammaV qh γ ε' 1 m' m'')) =
      ∑' m' : ℤ, vGammaV qh γ ε 1 m m' * qBracket (γ * (qh ^ 2) ^ m') *
        vGammaV qh γ ε' 1 m' m'' from tsum_congr fun _ => by ring,
    vGammaV_sum hqh hqh0 hγ0 hε hε' one_ne_zero one_ne_zero hH h1 hd1 hd1 m m'', mul_one]
  split_ifs <;> simp

end Section53Sum

/-! ### Section 5.4: Co-product $\mathbb{V}_\gamma \otimes \mathbb{V}_\gamma$ -/

section Section54

/-- Co-product normalisation constant $M_\gamma = -\mathsf{H}(\gamma) \theta_3(\gamma) /
(q^2; q^2)_\infty$ (Section 5.4, eq. 5.14). -/
noncomputable def normMGamma (qh γ : ℂ) : ℂ :=
  -thetaH (qh ^ 2) γ * theta3 qh γ / qPochhammerInf ((qh ^ 2) ^ 2) ((qh ^ 2) ^ 2)
theorem normMGamma_def (qh γ : ℂ) :
    normMGamma qh γ =
      -thetaH (qh ^ 2) γ * theta3 qh γ / qPochhammerInf ((qh ^ 2) ^ 2) ((qh ^ 2) ^ 2) := by rfl
private lemma summable_int_quad {r g : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (hg : 0 < g)
    (c : ℤ) (hc : 1 ≤ c) : Summable (fun m : ℤ => r ^ (c * m ^ 2) * g ^ m) := by
  by_cases hr' : r = 0
  · subst hr'
    refine summable_of_ne_finset_zero (s := {0}) fun m hm => ?_
    have hm0 : m ≠ 0 := by simpa using hm
    rw [zero_zpow _ (mul_ne_zero (by omega) (pow_ne_zero 2 hm0)), zero_mul]
  · have hpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr')
    have hrc : r ^ c < 1 := by
      lift c to ℕ using (by omega); rw [zpow_natCast]; exact pow_lt_one₀ hr0 hr (by omega)
    have hrc_pos : 0 < r ^ c := zpow_pos hpos c
    have hq : ‖(r ^ c) ^ 2‖ < 1 := by rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith
    refine (QCalculus.summable_norm_jacobi_triple_product (q := (r ^ c) ^ 2)
      (z := r ^ c * g) hq (mul_ne_zero hrc_pos.ne' hg.ne')).congr fun m => ?_
    rw [norm_mul, norm_mul, norm_zpow, norm_zpow, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
      Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (mul_nonneg hrc_pos.le hg.le),
      mul_zpow, ← zpow_natCast (r ^ c) 2, ← zpow_mul (r ^ c), ← zpow_mul r c, ← zpow_mul r c,
      ← mul_assoc, ← zpow_add₀ hpos.ne']
    congr 2
    have hdvd : (2 : ℤ) ∣ m * (m - 1) := by
      rcases Int.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨j * (j + j - 1), by ring⟩
      · exact ⟨(2 * j + 1) * j, by ring⟩
    have := Int.mul_ediv_cancel' hdvd; push_cast; linear_combination c * this

/-- Bilateral series expansion of $M_\gamma$ (Section 5.4, eq. 5.14):
$$M_\gamma = \sum_{m \in \mathbb{Z}} (-1)^m q^{3 m^2 / 2} \gamma^{3m} [\gamma q^m].$$ -/
theorem normMGamma_eq_tsum {qh γ : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (hγ0 : γ ≠ 0) :
    (∑' m : ℤ, (-1 : ℂ) ^ m * qh ^ (3 * m ^ 2) * γ ^ (3 * m) * qBracket (γ * (qh ^ 2) ^ m)) =
      normMGamma qh γ := by
  have hq := norm_sq_lt_one hqh; have hq2 := norm_sq_lt_one hq
  have hq0 := pow_ne_zero 2 hqh0
  have hp0 := qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have hpos := norm_pos_iff.mpr hqh0; have hgpos := norm_pos_iff.mpr hγ0
  rw [normMGamma_def, eq_div_iff hp0]
  have hS1 : Summable (fun n : ℤ =>
      ‖(qh ^ 2) ^ (n * (n - 1)) * (-1 : ℂ) ^ n * γ ^ (2 * n - 1)‖) := by
    refine ((summable_int_quad (norm_nonneg qh) hqh (mul_pos (zpow_pos hpos (-2))
      (zpow_pos hgpos 2)) 2 (by norm_num)).mul_left ‖γ‖⁻¹).congr fun n => ?_
    calc ‖γ‖⁻¹ * (‖qh‖ ^ (2 * n ^ 2) * (‖qh‖ ^ (-2 : ℤ) * ‖γ‖ ^ (2 : ℤ)) ^ n)
        = (‖qh‖ ^ (2 * n ^ 2) * ‖qh‖ ^ (-2 * n)) * (‖γ‖ ^ (-1 : ℤ) * ‖γ‖ ^ (2 * n)) := by
            rw [mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_neg_one]; ring
      _ = ‖qh‖ ^ (2 * (n * (n - 1))) * ‖γ‖ ^ (2 * n - 1) := by
            rw [← zpow_add₀ hpos.ne', ← zpow_add₀ hgpos.ne']; congr 1 <;> (congr 1; ring)
      _ = _ := by
            simp only [norm_mul, norm_zpow, norm_pow, norm_neg, norm_one, one_zpow, mul_one,
              ← zpow_natCast ‖qh‖ 2, ← zpow_mul]; rfl
  have hS2 : Summable (fun k : ℤ => ‖qh ^ (k ^ 2) * γ ^ k‖) := by
    refine (summable_int_quad (norm_nonneg qh) hqh hgpos 1 (by norm_num)).congr fun k => ?_
    simp only [norm_mul, norm_zpow, one_mul]
  let G : ℤ × ℤ → ℂ := fun p =>
    (-1 : ℂ) ^ (p.1 + 1) * qh ^ (2 * p.1 * (p.1 - 1) + p.2 ^ 2) * γ ^ (2 * p.1 - 1 + p.2)
  have hprod : -thetaH (qh ^ 2) γ * theta3 qh γ = ∑' p : ℤ × ℤ, G p := by
    rw [thetaH_eq_tsum hq hγ0, theta3_eq_tsum hqh hγ0, neg_mul,
      tsum_mul_tsum_of_summable_norm hS1 hS2, ← tsum_neg]
    refine tsum_congr fun p => ?_; dsimp [G]
    rw [zpow_add_one₀ (neg_ne_zero.mpr one_ne_zero), zpow_add₀ hqh0, zpow_add₀ hγ0,
      ← zpow_natCast qh 2, ← zpow_mul, show ((2 : ℕ) : ℤ) * (p.1 * (p.1 - 1)) =
        2 * p.1 * (p.1 - 1) by push_cast; ring]; ring
  let e : Fin 3 × ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun ⟨j, m, l⟩ => (m + l, m - 2 * l + (j : ℤ))
      invFun := fun ⟨n, k⟩ =>
        (⟨((2 * n + k) % 3).toNat, by
          have := Int.emod_nonneg (2 * n + k) (by norm_num : (3 : ℤ) ≠ 0)
          have := Int.emod_lt_of_pos (2 * n + k) (by norm_num : (0 : ℤ) < 3); omega⟩,
         (2 * n + k) / 3, n - (2 * n + k) / 3)
      left_inv := fun ⟨j, m, l⟩ => by
        have hj : (j : ℤ) = 0 ∨ (j : ℤ) = 1 ∨ (j : ℤ) = 2 := by omega
        have hlin : 2 * (m + l) + (m - 2 * l + (j : ℤ)) = (j : ℤ) + 3 * m := by ring
        refine Prod.ext (Fin.ext ?_) (Prod.ext ?_ ?_)
        · dsimp only; rw [hlin, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
          omega
        · dsimp only; rw [hlin, Int.add_mul_ediv_left _ _ (by norm_num : (3 : ℤ) ≠ 0),
            Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
        · dsimp only; rw [hlin, Int.add_mul_ediv_left _ _ (by norm_num : (3 : ℤ) ≠ 0),
            Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]; ring
      right_inv := fun ⟨n, k⟩ => by
        have hto : (((2 * n + k) % 3).toNat : ℤ) = (2 * n + k) % 3 :=
          Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
        exact Prod.ext (by dsimp only; omega) (by dsimp only; rw [hto]; omega) }
  have hSprod : Summable G := by
    refine ((hS1.mul_of_nonneg hS2 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr
      fun p => ?_).of_norm
    dsimp [G]; simp only [norm_mul, norm_zpow, norm_pow, norm_neg, norm_one, one_zpow, one_mul,
      mul_one, ← zpow_natCast ‖qh‖ 2, ← zpow_mul]
    rw [mul_mul_mul_comm, ← zpow_add₀ hpos.ne', ← zpow_add₀ hgpos.ne',
      show ((2 : ℕ) : ℤ) * (p.1 * (p.1 - 1)) = 2 * p.1 * (p.1 - 1) by push_cast; ring]
  have hS_e : Summable (fun c : Fin 3 × ℤ × ℤ => G (e c)) := e.summable_iff.mpr hSprod
  have hsum_j : ∀ j : Fin 3, Summable (fun q : ℤ × ℤ => G (e (j, q))) := fun j =>
    hS_e.comp_injective (fun _ _ h => by simpa using h)
  rw [hprod]; conv_rhs => rw [← e.tsum_eq]
  rw [Summable.tsum_prod' hS_e hsum_j]; conv_rhs => rw [tsum_fintype, Fin.sum_univ_three]
  have hpent : (∑' l : ℤ, (-1 : ℂ) ^ l * qh ^ (6 * l ^ 2 + 2 * l)) =
      qPochhammerInf ((qh ^ 2) ^ 2) ((qh ^ 2) ^ 2) := by
    have h1 := normMF_eq_tsum hq; rw [normMF_def] at h1
    rw [mul_left_cancel₀ (neg_ne_zero.mpr (inv_ne_zero hq0)) h1]
    refine tsum_congr fun l => ?_; rw [← zpow_natCast qh 2, ← zpow_mul]; congr 2; push_cast; ring
  have hpent_neg : (∑' l : ℤ, (-1 : ℂ) ^ l * qh ^ (6 * l ^ 2 - 2 * l)) =
      qPochhammerInf ((qh ^ 2) ^ 2) ((qh ^ 2) ^ 2) := by
    rw [← hpent, ← (Equiv.neg ℤ).tsum_eq]; refine tsum_congr fun l => ?_
    simp only [Equiv.neg_apply, zpow_neg, ← inv_zpow, inv_neg, inv_one]; congr 2; ring
  have hS_m : ∀ s : ℤ,
      Summable (fun m : ℤ => ‖(-1 : ℂ) ^ m * qh ^ (3 * m ^ 2 + s * m) * γ ^ (3 * m)‖) :=
    fun s => (summable_int_quad (norm_nonneg qh) hqh (mul_pos (zpow_pos hpos s) (zpow_pos hgpos 3))
      3 (by norm_num)).congr fun m => by
        simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, mul_zpow, ← zpow_mul,
          ← mul_assoc, ← zpow_add₀ hpos.ne', mul_comm s m, mul_comm (3 : ℤ) m]
  have hS_l : ∀ s : ℤ, Summable (fun l : ℤ => ‖(-1 : ℂ) ^ l * qh ^ (6 * l ^ 2 + s * l)‖) :=
    fun s => (summable_int_quad (norm_nonneg qh) hqh (zpow_pos hpos s) 6 (by norm_num)).congr
      fun l => by
        simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, ← zpow_mul,
          ← zpow_add₀ hpos.ne', mul_comm s l]
  have hsign_ml : ∀ m l : ℤ, (-1 : ℂ) ^ (m + l + 1) = -((-1 : ℂ) ^ m * (-1 : ℂ) ^ l) :=
    fun m l => by
      rw [zpow_add_one₀ (neg_ne_zero.mpr one_ne_zero), zpow_add₀ (neg_ne_zero.mpr one_ne_zero)]
      ring
  have h0 : (∑' q : ℤ × ℤ, G (e (0, q))) =
      (-γ⁻¹ * ∑' m : ℤ, (-1 : ℂ) ^ m * qh ^ (3 * m ^ 2 + (-2) * m) * γ ^ (3 * m)) *
        qPochhammerInf ((qh ^ 2) ^ 2) ((qh ^ 2) ^ 2) := by
    rw [← hpent_neg, show (-γ⁻¹ * ∑' m : ℤ, (-1 : ℂ) ^ m * qh ^ (3 * m ^ 2 + (-2) * m) *
        γ ^ (3 * m)) = ∑' m : ℤ, -γ⁻¹ * ((-1 : ℂ) ^ m * qh ^ (3 * m ^ 2 + (-2) * m) *
        γ ^ (3 * m)) from tsum_mul_left.symm, tsum_mul_tsum_of_summable_norm
      (((hS_m (-2)).mul_left ‖-γ⁻¹‖).congr fun m => by rw [← norm_mul])
      ((hS_l (-2)).congr fun l => by congr 2; ring)]
    refine tsum_congr fun ⟨m, l⟩ => ?_; dsimp [G, e]
    rw [add_zero, hsign_ml,
      show qh ^ (2 * (m + l) * (m + l - 1) + (m - 2 * l) ^ 2) =
        qh ^ (3 * m ^ 2 + (-2) * m) * qh ^ (6 * l ^ 2 - 2 * l) by
          rw [← zpow_add₀ hqh0]; congr 1; ring,
      show γ ^ (2 * (m + l) - 1 + (m - 2 * l)) = γ⁻¹ * γ ^ (3 * m) by
        rw [← zpow_neg_one, ← zpow_add₀ hγ0]; congr 1; ring]; ring
  have h1 : (∑' q : ℤ × ℤ, G (e (1, q))) = 0 := by
    have hl0 : (∑' l : ℤ, (-1 : ℂ) ^ l * qh ^ (6 * l ^ 2 + (-6) * l)) = 0 := by
      set S := ∑' l : ℤ, (-1 : ℂ) ^ l * qh ^ (6 * l ^ 2 + (-6) * l)
      have hneg : S = -S := by
        dsimp [S]; rw [← tsum_neg]
        let f : ℤ ≃ ℤ := ⟨fun l => 1 - l, fun l => 1 - l, fun _ => by dsimp; omega,
          fun _ => by dsimp; omega⟩
        rw [← f.tsum_eq]; refine tsum_congr fun l => ?_; dsimp [f]
        rw [show (-1 : ℂ) ^ (1 - l) = -((-1 : ℂ) ^ l) by
          rw [sub_eq_add_neg, zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_one, zpow_neg,
            ← inv_zpow]; norm_num,
          show 6 * (1 - l) ^ 2 + (-6) * (1 - l) = 6 * l ^ 2 + (-6) * l by ring]; ring
      linear_combination hneg / 2
    have hfact : (∑' q : ℤ × ℤ, G (e (1, q))) =
        (-qh * ∑' m : ℤ, (-1 : ℂ) ^ m * qh ^ (3 * m ^ 2 + 0 * m) * γ ^ (3 * m)) *
          (∑' l : ℤ, (-1 : ℂ) ^ l * qh ^ (6 * l ^ 2 + (-6) * l)) := by
      rw [show (-qh * ∑' m : ℤ, (-1 : ℂ) ^ m * qh ^ (3 * m ^ 2 + 0 * m) * γ ^ (3 * m)) =
          ∑' m : ℤ, -qh * ((-1 : ℂ) ^ m * qh ^ (3 * m ^ 2 + 0 * m) * γ ^ (3 * m)) from
            tsum_mul_left.symm, tsum_mul_tsum_of_summable_norm
        (((hS_m 0).mul_left ‖-qh‖).congr fun m => by rw [← norm_mul]) (hS_l (-6))]
      refine tsum_congr fun ⟨m, l⟩ => ?_; dsimp [G, e]
      rw [hsign_ml,
        show qh ^ (2 * (m + l) * (m + l - 1) + (m - 2 * l + 1) ^ 2) =
          qh * qh ^ (3 * m ^ 2 + 0 * m) * qh ^ (6 * l ^ 2 + (-6) * l) by
            rw [← zpow_one_add₀ hqh0, ← zpow_add₀ hqh0]; congr 1; ring,
        show 2 * (m + l) - 1 + (m - 2 * l + 1) = 3 * m by ring]; ring
    rw [hfact, hl0, mul_zero]
  have h2 : (∑' q : ℤ × ℤ, G (e (2, q))) =
      (γ * ∑' m : ℤ, (-1 : ℂ) ^ m * qh ^ (3 * m ^ 2 + 2 * m) * γ ^ (3 * m)) *
        qPochhammerInf ((qh ^ 2) ^ 2) ((qh ^ 2) ^ 2) := by
    have hl2 : (∑' l : ℤ, (-1 : ℂ) ^ l * qh ^ (6 * l ^ 2 + (-10) * l + 4)) =
        -qPochhammerInf ((qh ^ 2) ^ 2) ((qh ^ 2) ^ 2) := by
      rw [← hpent, ← tsum_neg, ← tsum_int_shift _ 1]; refine tsum_congr fun l => ?_
      rw [zpow_add_one₀ (neg_ne_zero.mpr one_ne_zero),
        show 6 * (l + 1) ^ 2 + (-10) * (l + 1) + 4 = 6 * l ^ 2 + 2 * l by ring]; ring
    have hS_l2 : Summable (fun l : ℤ => ‖(-1 : ℂ) ^ l * qh ^ (6 * l ^ 2 + (-10) * l + 4)‖) :=
      ((hS_l (-10)).mul_left ‖qh ^ (4 : ℤ)‖).congr fun l => by
        rw [← norm_mul]; congr 1
        calc qh ^ (4 : ℤ) * ((-1 : ℂ) ^ l * qh ^ (6 * l ^ 2 + (-10) * l))
            = (-1 : ℂ) ^ l * (qh ^ (6 * l ^ 2 + (-10) * l) * qh ^ (4 : ℤ)) := by ring
          _ = _ := by rw [← zpow_add₀ hqh0]
    have hfact : (∑' q : ℤ × ℤ, G (e (2, q))) =
        (-γ * ∑' m : ℤ, (-1 : ℂ) ^ m * qh ^ (3 * m ^ 2 + 2 * m) * γ ^ (3 * m)) *
          (∑' l : ℤ, (-1 : ℂ) ^ l * qh ^ (6 * l ^ 2 + (-10) * l + 4)) := by
      rw [show (-γ * ∑' m : ℤ, (-1 : ℂ) ^ m * qh ^ (3 * m ^ 2 + 2 * m) * γ ^ (3 * m)) =
          ∑' m : ℤ, -γ * ((-1 : ℂ) ^ m * qh ^ (3 * m ^ 2 + 2 * m) * γ ^ (3 * m)) from
            tsum_mul_left.symm, tsum_mul_tsum_of_summable_norm
        (((hS_m 2).mul_left ‖-γ‖).congr fun m => by rw [← norm_mul]) hS_l2]
      refine tsum_congr fun ⟨m, l⟩ => ?_; dsimp [G, e]
      rw [hsign_ml,
        show qh ^ (2 * (m + l) * (m + l - 1) + (m - 2 * l + 2) ^ 2) =
          qh ^ (3 * m ^ 2 + 2 * m) * qh ^ (6 * l ^ 2 + (-10) * l + 4) by
            rw [← zpow_add₀ hqh0]; congr 1; ring,
        show γ ^ (2 * (m + l) - 1 + (m - 2 * l + 2)) = γ * γ ^ (3 * m) by
          rw [← zpow_one_add₀ hγ0]; congr 1; ring]; ring
    rw [hfact, hl2]; ring
  rw [h0, h1, h2, add_zero, ← add_mul]; congr 1
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← ((hS_m (-2)).of_norm.mul_left (-γ⁻¹)).tsum_add ((hS_m 2).of_norm.mul_left γ)]
  refine tsum_congr fun m => ?_
  rw [qBracket_def, mul_sub, mul_inv, ← zpow_natCast qh 2, ← zpow_mul, ← zpow_neg,
    zpow_add₀ hqh0 (3 * m ^ 2) (2 * m), zpow_add₀ hqh0 (3 * m ^ 2) (-2 * m),
    show qh ^ (-(((2 : ℕ) : ℤ) * m)) = qh ^ (-2 * m) by congr 1; push_cast; ring]; ring

/-- Bilateral $\mathbb{V}_\gamma$-lattice series for the 3-$j$ symbol $\{a, b, c\}$
(Section 5.4, eq. 5.13). -/
noncomputable def vGammaBraceSeries (qh γ : ℂ) (a b c : ℕ) : ℂ :=
  (normMGamma qh γ)⁻¹ * qh ^ (a ^ 2 + b ^ 2 + c ^ 2) *
    ∑' m : ℤ, (-1 : ℂ) ^ m * qh ^ (3 * m ^ 2) * γ ^ (3 * m) * qBracket (γ * (qh ^ 2) ^ m) *
      polyP (qh ^ 2) a (γ * (qh ^ 2) ^ m) * polyP (qh ^ 2) b (γ * (qh ^ 2) ^ m) *
      polyP (qh ^ 2) c (γ * (qh ^ 2) ^ m)
theorem vGammaBraceSeries_def (qh γ : ℂ) (a b c : ℕ) :
    vGammaBraceSeries qh γ a b c =
      (normMGamma qh γ)⁻¹ * qh ^ (a ^ 2 + b ^ 2 + c ^ 2) *
        ∑' m : ℤ, (-1 : ℂ) ^ m * qh ^ (3 * m ^ 2) * γ ^ (3 * m) * qBracket (γ * (qh ^ 2) ^ m) *
          polyP (qh ^ 2) a (γ * (qh ^ 2) ^ m) * polyP (qh ^ 2) b (γ * (qh ^ 2) ^ m) *
          polyP (qh ^ 2) c (γ * (qh ^ 2) ^ m) := by rfl

private noncomputable def vTerm (qh γ : ℂ) (a b d : ℕ) (s sa sb sd m : ℤ) : ℂ :=
  (-1 : ℂ) ^ m * qh ^ (3 * m ^ 2 + s * m) * γ ^ (3 * m) *
    polyP (qh ^ 2) a (γ * (qh ^ 2) ^ (m + sa)) * polyP (qh ^ 2) b (γ * (qh ^ 2) ^ (m + sb)) *
    polyP (qh ^ 2) d (γ * (qh ^ 2) ^ (m + sd))

private noncomputable def vSum (qh γ : ℂ) (a b d : ℕ) (s sa sb sd : ℤ) : ℂ :=
  ∑' m : ℤ, vTerm qh γ a b d s sa sb sd m
private lemma summable_vTerm {qh γ : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (hγ0 : γ ≠ 0)
    (a b d : ℕ) (s sa sb sd : ℤ) : Summable (vTerm qh γ a b d s sa sb sd) := by
  have hpos := norm_pos_iff.mpr hqh0; have hgpos := norm_pos_iff.mpr hγ0
  change Summable (fun m : ℤ => vTerm qh γ a b d s sa sb sd m)
  simp only [vTerm, polyP_def, Finset.mul_sum, Finset.sum_mul]
  refine summable_sum fun kd _ => summable_sum fun kb _ => summable_sum fun ka _ => ?_
  set ea : ℤ := (2 * ka : ℤ) - (a : ℤ); set eb : ℤ := (2 * kb : ℤ) - (b : ℤ)
  set ed : ℤ := (2 * kd : ℤ) - (d : ℤ); set s' : ℤ := s + 2 * (ea + eb + ed)
  set C : ℂ := γ ^ (ea + eb + ed) * qh ^ (2 * (sa * ea + sb * eb + sd * ed)) *
    ((qh ^ 2) ^ (-(2 * (ka * (a - ka)) : ℤ)) * QAnalogue.qBinom ((qh ^ 2) ^ 2) a ka) *
    ((qh ^ 2) ^ (-(2 * (kb * (b - kb)) : ℤ)) * QAnalogue.qBinom ((qh ^ 2) ^ 2) b kb) *
    ((qh ^ 2) ^ (-(2 * (kd * (d - kd)) : ℤ)) * QAnalogue.qBinom ((qh ^ 2) ^ 2) d kd)
  have hbase : Summable (fun m : ℤ => (-1 : ℂ) ^ m * qh ^ (3 * m ^ 2 + s' * m) * γ ^ (3 * m)) := by
    refine ((summable_int_quad (norm_nonneg qh) hqh
      (mul_pos (zpow_pos hpos s') (zpow_pos hgpos 3)) 3 (by norm_num)).congr fun m => ?_).of_norm
    simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, mul_zpow, ← zpow_mul,
      ← mul_assoc, ← zpow_add₀ hpos.ne', mul_comm s' m, mul_comm (3 : ℤ) m]
  refine (hbase.mul_left C).congr fun m => ?_
  have hq1 : qh ^ (3 * m ^ 2 + s * m) * ((qh ^ 2) ^ (m + sa)) ^ ea *
      ((qh ^ 2) ^ (m + sb)) ^ eb * ((qh ^ 2) ^ (m + sd)) ^ ed =
      qh ^ (2 * (sa * ea + sb * eb + sd * ed)) * qh ^ (3 * m ^ 2 + s' * m) := by
    simp only [← zpow_natCast qh 2, ← zpow_mul, ← zpow_add₀ hqh0, s']; congr 1; push_cast; ring
  have hg1 : γ ^ ea * γ ^ eb * γ ^ ed = γ ^ (ea + eb + ed) := by simp only [← zpow_add₀ hγ0]
  simp only [C, mul_zpow]
  calc _ = (qh ^ (2 * (sa * ea + sb * eb + sd * ed)) * qh ^ (3 * m ^ 2 + s' * m)) *
        (γ ^ (ea + eb + ed)) * ((-1 : ℂ) ^ m * γ ^ (3 * m)) *
        ((qh ^ 2) ^ (-(2 * (ka * (a - ka)) : ℤ)) * QAnalogue.qBinom ((qh ^ 2) ^ 2) a ka) *
        ((qh ^ 2) ^ (-(2 * (kb * (b - kb)) : ℤ)) * QAnalogue.qBinom ((qh ^ 2) ^ 2) b kb) *
        ((qh ^ 2) ^ (-(2 * (kd * (d - kd)) : ℤ)) * QAnalogue.qBinom ((qh ^ 2) ^ 2) d kd) := by ring
    _ = _ := by rw [← hq1, ← hg1]; ring
private lemma vSum_sub {qh γ : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (hγ0 : γ ≠ 0)
    {a₁ b₁ d₁ a₂ b₂ d₂ : ℕ} {s₁ sa₁ sb₁ sd₁ s₂ sa₂ sb₂ sd₂ : ℤ} (k₁ k₂ : ℂ) :
    k₁ * vSum qh γ a₁ b₁ d₁ s₁ sa₁ sb₁ sd₁ - k₂ * vSum qh γ a₂ b₂ d₂ s₂ sa₂ sb₂ sd₂ =
      ∑' m : ℤ, (k₁ * vTerm qh γ a₁ b₁ d₁ s₁ sa₁ sb₁ sd₁ m -
        k₂ * vTerm qh γ a₂ b₂ d₂ s₂ sa₂ sb₂ sd₂ m) := by
  dsimp only [vSum]; rw [← tsum_mul_left, ← tsum_mul_left,
    ← ((summable_vTerm hqh hqh0 hγ0 a₁ b₁ d₁ s₁ sa₁ sb₁ sd₁).mul_left k₁).tsum_sub
      ((summable_vTerm hqh hqh0 hγ0 a₂ b₂ d₂ s₂ sa₂ sb₂ sd₂).mul_left k₂)]
private lemma vSum_shift {qh γ : ℂ} (hqh0 : qh ≠ 0) (hγ0 : γ ≠ 0) (a b d : ℕ) (s k : ℤ) :
    vSum qh γ a b d s k 0 0 = (-1 : ℂ) ^ (-k) * qh ^ (3 * k ^ 2 - s * k) * γ ^ (-(3 * k)) *
      vSum qh γ a b d (s - 6 * k) 0 (-k) (-k) := by
  dsimp only [vSum, vTerm]; rw [← tsum_mul_left, ← tsum_int_shift _ (-k)]
  refine tsum_congr fun m => ?_
  rw [show (-1 : ℂ) ^ (m + -k) = (-1 : ℂ) ^ (-k) * (-1 : ℂ) ^ m by
      rw [zpow_add₀ (neg_ne_zero.mpr one_ne_zero), mul_comm],
    show qh ^ (3 * (m + -k) ^ 2 + s * (m + -k)) =
      qh ^ (3 * k ^ 2 - s * k) * qh ^ (3 * m ^ 2 + (s - 6 * k) * m) by
        rw [← zpow_add₀ hqh0]; congr 1; ring,
    show γ ^ (3 * (m + -k)) = γ ^ (-(3 * k)) * γ ^ (3 * m) by
      rw [← zpow_add₀ hγ0]; congr 1; ring,
    show m + -k + k = m by ring, add_zero, add_zero]; ring
private lemma vGammaBraceSeries_rec {qh γ : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (hγ0 : γ ≠ 0)
    (hM0 : normMGamma qh γ ≠ 0) (a b c : ℕ) :
    vGammaBraceSeries qh γ a b (c + 1) = (qh ^ 2) ^ (a + b) * vGammaBraceSeries qh γ a b c -
      if a = 0 ∨ b = 0 then 0 else (qh ^ 2)⁻¹ * (1 - (qh ^ 2) ^ (2 * a)) *
        (1 - (qh ^ 2) ^ (2 * b)) * vGammaBraceSeries qh γ (a - 1) (b - 1) c := by
  have hq := norm_sq_lt_one hqh; have hq0 := pow_ne_zero 2 hqh0
  have hH : thetaH (qh ^ 2) γ ≠ 0 := fun h => hM0 (by simp [normMGamma_def, h])
  have hbr := thetaH_ne_zero_qBracket_all hq hq0 hγ0 hH
  let ξ : ℤ → ℂ := fun j => γ * (qh ^ 2) ^ j
  let P : ℕ → ℤ → ℂ := fun n j => polyP (qh ^ 2) n (ξ j)
  set T : ℕ → ℕ → ℕ → ℂ := fun a' b' c' => ∑' m : ℤ, (-1 : ℂ) ^ m * qh ^ (3 * m ^ 2) * γ ^ (3 * m) *
    qBracket (ξ m) * P a' m * P b' m * P c' m
  have hbr_eq : ∀ m : ℤ, γ * qh ^ (3 * m ^ 2 + 2 * m) - γ⁻¹ * qh ^ (3 * m ^ 2 + -2 * m) =
      qBracket (ξ m) * qh ^ (3 * m ^ 2) := fun m => by
    dsimp [ξ]; rw [qBracket_def, sub_mul, mul_inv, ← zpow_natCast qh 2, ← zpow_mul, ← zpow_neg,
      zpow_add₀ hqh0 (3 * m ^ 2) (2 * m), zpow_add₀ hqh0 (3 * m ^ 2) (-2 * m),
      show qh ^ (-(((2 : ℕ) : ℤ) * m)) = qh ^ (-2 * m) by congr 1; push_cast; ring]; ring
  have hT_vSum : ∀ x y z,
      T x y z = γ * vSum qh γ z x y 2 0 0 0 - γ⁻¹ * vSum qh γ z x y (-2) 0 0 0 := fun x y z => by
    rw [vSum_sub hqh hqh0 hγ0]; refine tsum_congr fun m => ?_
    dsimp only [vTerm, P, ξ]; simp only [add_zero]
    linear_combination -((-1 : ℂ) ^ m * γ ^ (3 * m) * P x m * P y m * P z m) * hbr_eq m
  have hpoly : ∀ (n : ℕ) (m : ℤ),
      (P (n + 1) m * qBracket (ξ m) =
        (qh ^ 2) ^ (-(n : ℤ)) * ((ξ m) ^ 2 * P n (m + 1) - ((ξ m)⁻¹) ^ 2 * P n (m - 1))) ∧
      ((1 - (qh ^ 2) ^ (-(2 * ((n + 1 : ℕ) : ℤ)))) * P n m * qBracket (ξ m) =
        (qh ^ 2) ^ (-((n + 1 : ℕ) : ℤ)) * (P (n + 1) (m + 1) - P (n + 1) (m - 1))) ∧
      (P n m * qBracket (ξ m) =
        (qh ^ 2) ^ (-(n : ℤ)) * (ξ m * P n (m + 1) - (ξ m)⁻¹ * P n (m - 1))) := fun n m => by
    have hξ0 : ξ m ≠ 0 := mul_ne_zero hγ0 (zpow_ne_zero m hq0)
    have hξ1 : (ξ m) ^ 2 ≠ 1 := qBracket_sq_ne_one (hbr m)
    have hup : qh ^ 2 * ξ m = ξ (m + 1) := by dsimp [ξ]; rw [zpow_add_one₀ hq0]; ring
    have hdn : ξ m / qh ^ 2 = ξ (m - 1) := by
      dsimp [ξ]; rw [zpow_sub_one₀ hq0, div_eq_mul_inv]; ring
    refine ⟨by have h :=
      (eq_div_iff (hbr m)).mp (polyP_rec_first hq0 hξ0 hξ1 n); rwa [hup, hdn] at h,
      by have h := (eq_div_iff (hbr m)).mp (polyP_rec_backward hq0 hξ0 hξ1 n)
         rw [hup, hdn] at h; simpa only [Nat.cast_add, Nat.cast_one] using h,
      by have h := (eq_div_iff (hbr m)).mp (polyP_diff_hom hq0 hξ0 hξ1 n); rwa [hup, hdn] at h⟩
  have hLHS : T a b (c + 1) = (qh ^ 2) ^ (-(c : ℤ)) *
      (γ ^ 2 * vSum qh γ c a b 4 1 0 0 - γ⁻¹ ^ 2 * vSum qh γ c a b (-4) (-1) 0 0) := by
    rw [hT_vSum a b (c + 1), vSum_sub hqh hqh0 hγ0, vSum_sub hqh hqh0 hγ0, ← tsum_mul_left]
    refine tsum_congr fun m => ?_; dsimp only [vTerm, P, ξ]; simp only [add_zero, ← sub_eq_add_neg]
    have hp1 : γ ^ 2 * qh ^ (3 * m ^ 2 + 4 * m) = qh ^ (3 * m ^ 2) * (ξ m) ^ 2 := by
      dsimp [ξ]; rw [mul_pow, ← zpow_natCast qh 2, ← zpow_mul, ← zpow_natCast (qh ^ _) 2,
        ← zpow_mul, mul_left_comm, ← zpow_add₀ hqh0]; congr 2; push_cast; ring
    have hp2 : γ⁻¹ ^ 2 * qh ^ (3 * m ^ 2 + -4 * m) = qh ^ (3 * m ^ 2) * ((ξ m)⁻¹) ^ 2 := by
      dsimp [ξ]; rw [mul_inv, mul_pow, ← zpow_natCast qh 2, ← zpow_mul, ← zpow_neg,
        ← zpow_natCast (qh ^ _) 2, ← zpow_mul, mul_left_comm, ← zpow_add₀ hqh0]
      congr 2; push_cast; ring
    linear_combination (-1 : ℂ) ^ m * γ ^ (3 * m) * P (c + 1) m * P a m * P b m * hbr_eq m +
      (-1 : ℂ) ^ m * qh ^ (3 * m ^ 2) * γ ^ (3 * m) * P a m * P b m * (hpoly c m).1 -
      (qh ^ 2) ^ (-(c : ℤ)) * (-1 : ℂ) ^ m * γ ^ (3 * m) * P c (m + 1) * P a m * P b m * hp1 +
      (qh ^ 2) ^ (-(c : ℤ)) * (-1 : ℂ) ^ m * γ ^ (3 * m) * P c (m - 1) * P a m * P b m * hp2
  have hsh1 := vSum_shift hqh0 hγ0 c a b 4 1
  have hsh2 := vSum_shift hqh0 hγ0 c a b (-4) (-1)
  norm_num at hsh1 hsh2; rw [hsh1, hsh2] at hLHS
  have hS : γ ^ 2 * -(qh⁻¹ * (γ ^ 3)⁻¹ * vSum qh γ c a b (-2) 0 (-1) (-1)) -
      γ⁻¹ ^ 2 * -(qh⁻¹ * γ ^ 3 * vSum qh γ c a b 2 0 1 1) =
      qh⁻¹ * (γ * vSum qh γ c a b 2 0 1 1 - γ⁻¹ * vSum qh γ c a b (-2) 0 (-1) (-1)) := by
    have hc1 : γ ^ 2 * (γ ^ 3)⁻¹ = γ⁻¹ := by field_simp [hγ0]
    have hc2 : γ⁻¹ ^ 2 * γ ^ 3 = γ := by field_simp [hγ0]
    linear_combination qh⁻¹ * vSum qh γ c a b 2 0 1 1 * hc2 -
      qh⁻¹ * vSum qh γ c a b (-2) 0 (-1) (-1) * hc1
  have hcomb : ∀ m : ℤ,
      γ * vTerm qh γ c a b 2 0 1 1 m - γ⁻¹ * vTerm qh γ c a b (-2) 0 (-1) (-1) m =
      (qh ^ 2) ^ ((a : ℤ) + b) * (γ * vTerm qh γ c a b 2 0 0 0 m -
        γ⁻¹ * vTerm qh γ c a b (-2) 0 0 0 m) -
      if a = 0 ∨ b = 0 then 0 else
        (qh ^ 2) ^ ((a : ℤ) + b) * (1 - (qh ^ 2) ^ (-(2 * (a : ℤ)))) *
          (1 - (qh ^ 2) ^ (-(2 * (b : ℤ)))) * (γ * vTerm qh γ c (a - 1) (b - 1) 2 0 0 0 m -
            γ⁻¹ * vTerm qh γ c (a - 1) (b - 1) (-2) 0 0 0 m) := fun m => by
    have hqeq1 : γ * qh ^ (3 * m ^ 2 + 2 * m) = qh ^ (3 * m ^ 2) * ξ m := by
      dsimp [ξ]; rw [← zpow_natCast qh 2, ← zpow_mul, mul_left_comm, ← zpow_add₀ hqh0]
      congr 2
    have hqeq2 : γ⁻¹ * qh ^ (3 * m ^ 2 + -2 * m) = qh ^ (3 * m ^ 2) * (ξ m)⁻¹ := by
      dsimp [ξ]; rw [mul_inv, ← zpow_natCast qh 2, ← zpow_mul, ← zpow_neg, mul_left_comm,
        ← zpow_add₀ hqh0]; congr 2; push_cast; ring
    have hd : ∀ n : ℕ, ξ m * P n (m + 1) - (ξ m)⁻¹ * P n (m - 1) =
        (qh ^ 2) ^ (n : ℤ) * P n m * qBracket (ξ m) := fun n => by
      have h := congrArg ((qh ^ 2) ^ (n : ℤ) * ·) (hpoly n m).2.2
      rw [← mul_assoc ((qh ^ 2) ^ (n : ℤ)) ((qh ^ 2) ^ (-(n : ℤ))), ← zpow_add₀ hq0,
        add_neg_cancel, zpow_zero, one_mul] at h; linear_combination -h
    have hb : ∀ n : ℕ, P (n + 1) (m + 1) - P (n + 1) (m - 1) =
        (qh ^ 2) ^ ((n + 1 : ℕ) : ℤ) * (1 - (qh ^ 2) ^ (-(2 * ((n + 1 : ℕ) : ℤ)))) *
          P n m * qBracket (ξ m) := fun n => by
      have h := congrArg ((qh ^ 2) ^ ((n + 1 : ℕ) : ℤ) * ·) (hpoly n m).2.1
      rw [← mul_assoc ((qh ^ 2) ^ ((n + 1 : ℕ) : ℤ)) ((qh ^ 2) ^ (-((n + 1 : ℕ) : ℤ))),
        ← zpow_add₀ hq0, add_neg_cancel, zpow_zero, one_mul] at h; linear_combination -h
    have halg : ∀ ua da ub db : ℂ, qBracket (ξ m) * (ξ m * ua * ub - (ξ m)⁻¹ * da * db) =
        (ξ m * ua - (ξ m)⁻¹ * da) * (ξ m * ub - (ξ m)⁻¹ * db) - (ua - da) * (ub - db) :=
      fun ua da ub db => by
        have hxi : ξ m * (ξ m)⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero hγ0 (zpow_ne_zero m hq0))
        rw [qBracket_def]; linear_combination (ua * db + da * ub - ua * ub - da * db) * hxi
    set R : ℂ := if a = 0 ∨ b = 0 then 0 else (1 - (qh ^ 2) ^ (-(2 * (a : ℤ)))) *
      (1 - (qh ^ 2) ^ (-(2 * (b : ℤ)))) * P (a - 1) m * P (b - 1) m
    have hprod : ξ m * P a (m + 1) * P b (m + 1) - (ξ m)⁻¹ * P a (m - 1) * P b (m - 1) =
        (qh ^ 2) ^ ((a : ℤ) + b) * qBracket (ξ m) * (P a m * P b m - R) := by
      apply mul_left_cancel₀ (show qBracket (ξ m) ≠ 0 from hbr m)
      rw [halg, hd a, hd b, zpow_add₀ hq0 (a : ℤ) (b : ℤ)]; dsimp [R]; split_ifs with hab
      · rcases hab with rfl | rfl <;> (simp only [P, polyP_zero, Nat.cast_zero, zpow_zero, one_mul,
          mul_one, sub_self, zero_mul, mul_zero, sub_zero]; ring)
      · push Not at hab; obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hab.1
        obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hab.2
        rw [hb a', hb b']; simp only [Nat.succ_sub_one]; ring
    have hR_eq : (if a = 0 ∨ b = 0 then (0 : ℂ) else (qh ^ 2) ^ ((a : ℤ) + b) *
        (1 - (qh ^ 2) ^ (-(2 * (a : ℤ)))) * (1 - (qh ^ 2) ^ (-(2 * (b : ℤ)))) *
        (γ * vTerm qh γ c (a - 1) (b - 1) 2 0 0 0 m -
          γ⁻¹ * vTerm qh γ c (a - 1) (b - 1) (-2) 0 0 0 m)) =
        (qh ^ 2) ^ ((a : ℤ) + b) * (-1 : ℂ) ^ m * γ ^ (3 * m) * P c m * R *
          (γ * qh ^ (3 * m ^ 2 + 2 * m) - γ⁻¹ * qh ^ (3 * m ^ 2 + -2 * m)) := by
      dsimp only [R, vTerm, P, ξ]; split_ifs
      · ring
      · simp only [add_zero]; ring
    rw [hR_eq]; dsimp only [vTerm, P, ξ]; simp only [add_zero, ← sub_eq_add_neg]
    linear_combination (-1 : ℂ) ^ m * γ ^ (3 * m) * P c m * (P a (m + 1) * P b (m + 1) * hqeq1 -
      P a (m - 1) * P b (m - 1) * hqeq2 + qh ^ (3 * m ^ 2) * hprod) -
      (qh ^ 2) ^ ((a : ℤ) + b) * (-1 : ℂ) ^ m * γ ^ (3 * m) * P c m * (P a m * P b m - R) *
        hbr_eq m
  have hsum_rel : γ * vSum qh γ c a b 2 0 1 1 - γ⁻¹ * vSum qh γ c a b (-2) 0 (-1) (-1) =
      (qh ^ 2) ^ ((a : ℤ) + b) * T a b c - if a = 0 ∨ b = 0 then 0 else
        (qh ^ 2) ^ ((a : ℤ) + b) * (1 - (qh ^ 2) ^ (-(2 * (a : ℤ)))) *
          (1 - (qh ^ 2) ^ (-(2 * (b : ℤ)))) * T (a - 1) (b - 1) c := by
    rw [vSum_sub hqh hqh0 hγ0, hT_vSum a b c, hT_vSum (a - 1) (b - 1) c]
    split_ifs with hab
    · rw [sub_zero, vSum_sub hqh hqh0 hγ0, ← tsum_mul_left]
      exact tsum_congr fun m => by simpa [hab] using hcomb m
    · rw [vSum_sub hqh hqh0 hγ0, vSum_sub hqh hqh0 hγ0, ← tsum_mul_left, ← tsum_mul_left,
        ← ((((summable_vTerm hqh hqh0 hγ0 c a b 2 0 0 0).mul_left γ).sub
          ((summable_vTerm hqh hqh0 hγ0 c a b (-2) 0 0 0).mul_left γ⁻¹)).mul_left _).tsum_sub
          ((((summable_vTerm hqh hqh0 hγ0 c (a - 1) (b - 1) 2 0 0 0).mul_left γ).sub
            ((summable_vTerm hqh hqh0 hγ0 c (a - 1) (b - 1) (-2) 0 0 0).mul_left
              γ⁻¹)).mul_left _)]
      exact tsum_congr fun m => by simpa [hab] using hcomb m
  rw [hS, hsum_rel] at hLHS; simp only [vGammaBraceSeries_def]
  change (normMGamma qh γ)⁻¹ * qh ^ (a ^ 2 + b ^ 2 + (c + 1) ^ 2) * T a b (c + 1) = _
  rw [hLHS]
  have hp1 : qh ^ (a ^ 2 + b ^ 2 + (c + 1) ^ 2) * ((qh ^ 2) ^ (-(c : ℤ)) * qh⁻¹ *
      (qh ^ 2) ^ ((a : ℤ) + b)) = (qh ^ 2) ^ (a + b) * qh ^ (a ^ 2 + b ^ 2 + c ^ 2) := by
    rw [← pow_mul qh 2 (a + b), ← zpow_natCast qh, ← zpow_natCast qh 2, ← zpow_mul, ← zpow_neg_one,
      ← zpow_mul, ← zpow_natCast qh (a ^ 2 + b ^ 2 + c ^ 2), ← zpow_natCast qh (2 * (a + b))]
    simp only [← zpow_add₀ hqh0]; congr 1; push_cast; ring
  split_ifs with hab
  · linear_combination (normMGamma qh γ)⁻¹ * T a b c * hp1
  · push Not at hab; obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hab.1
    obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hab.2; simp only [Nat.succ_sub_one]
    have hflip : ∀ n : ℕ, (qh ^ 2) ^ (2 * n) * (1 - (qh ^ 2) ^ (-(2 * (n : ℤ)))) =
        -(1 - (qh ^ 2) ^ (2 * n)) := fun n => by
      rw [mul_sub, mul_one, ← zpow_natCast (qh ^ 2), ← zpow_add₀ hq0,
        show ((2 * n : ℕ) : ℤ) + -(2 * (n : ℤ)) = 0 by push_cast; ring, zpow_zero]; ring
    have hp2 : (qh ^ 2) ^ (a'.succ + b'.succ) * qh ^ (a'.succ ^ 2 + b'.succ ^ 2 + c ^ 2) *
        (1 - (qh ^ 2) ^ (-(2 * (a'.succ : ℤ)))) * (1 - (qh ^ 2) ^ (-(2 * (b'.succ : ℤ)))) =
        (qh ^ 2)⁻¹ * (1 - (qh ^ 2) ^ (2 * a'.succ)) * (1 - (qh ^ 2) ^ (2 * b'.succ)) *
          qh ^ (a' ^ 2 + b' ^ 2 + c ^ 2) := by
      have hqrem : (qh ^ 2) ^ (a'.succ + b'.succ) * qh ^ (a'.succ ^ 2 + b'.succ ^ 2 + c ^ 2) =
          (qh ^ 2)⁻¹ * qh ^ (a' ^ 2 + b' ^ 2 + c ^ 2) * (qh ^ 2) ^ (2 * a'.succ) *
            (qh ^ 2) ^ (2 * b'.succ) := by
        rw [← pow_mul qh 2 (a'.succ + b'.succ), ← pow_mul qh 2 (2 * a'.succ),
          ← pow_mul qh 2 (2 * b'.succ), ← zpow_neg_one, ← zpow_natCast qh 2, ← zpow_mul,
          ← zpow_natCast qh, ← zpow_natCast qh, ← zpow_natCast qh, ← zpow_natCast qh,
          ← zpow_natCast qh]; simp only [← zpow_add₀ hqh0]; congr 1; push_cast; ring
      rw [hqrem]
      calc _ = (qh ^ 2)⁻¹ * qh ^ (a' ^ 2 + b' ^ 2 + c ^ 2) *
            ((qh ^ 2) ^ (2 * a'.succ) * (1 - (qh ^ 2) ^ (-(2 * (a'.succ : ℤ))))) *
            ((qh ^ 2) ^ (2 * b'.succ) * (1 - (qh ^ 2) ^ (-(2 * (b'.succ : ℤ))))) := by ring
        _ = _ := by rw [hflip a'.succ, hflip b'.succ]; ring
    linear_combination (normMGamma qh γ)⁻¹ * T a'.succ b'.succ c * hp1 -
      (normMGamma qh γ)⁻¹ * T a' b' c * ((1 - (qh ^ 2) ^ (-(2 * (a'.succ : ℤ)))) *
        (1 - (qh ^ 2) ^ (-(2 * (b'.succ : ℤ)))) * hp1 + hp2)

/-- Equality of the $\mathbb{V}_\gamma$ bilateral series and the $\gamma$-independent 3-$j$
symbol $\{a, b, c\}$ (Section 5.4, eq. 5.13). -/
theorem vGammaBraceSeries_eq_fockBrace {qh γ : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (hγ0 : γ ≠ 0)
    (hM0 : normMGamma qh γ ≠ 0) (a b c : ℕ) :
    vGammaBraceSeries qh γ a b c = fockBrace qh a b c := by
  have h000 : vGammaBraceSeries qh γ 0 0 0 = 1 := by
    rw [vGammaBraceSeries_def]; simp only [polyP_zero, mul_one, Nat.zero_pow (by decide : 0 < 2),
      add_zero, pow_zero, normMGamma_eq_tsum hqh hqh0 hγ0, inv_mul_cancel₀ hM0]
  have hsym_bc : ∀ x y z, vGammaBraceSeries qh γ x y z = vGammaBraceSeries qh γ x z y := by
    intro x y z; simp only [vGammaBraceSeries_def,
      show x ^ 2 + y ^ 2 + z ^ 2 = x ^ 2 + z ^ 2 + y ^ 2 by ring]
    congr 1; exact tsum_congr fun _ => by ring
  have hsym_ab : ∀ x y z, vGammaBraceSeries qh γ x y z = vGammaBraceSeries qh γ y x z := by
    intro x y z; simp only [vGammaBraceSeries_def,
      show x ^ 2 + y ^ 2 + z ^ 2 = y ^ 2 + x ^ 2 + z ^ 2 by ring]
    congr 1; exact tsum_congr fun _ => by ring
  have h00 : ∀ n, vGammaBraceSeries qh γ 0 0 n = 1 := fun n => by
    induction n with | zero => exact h000 | succ n ih =>
      simp [vGammaBraceSeries_rec hqh hqh0 hγ0 hM0 0 0 n, ih]
  have ha0 : ∀ x y, vGammaBraceSeries qh γ x y 0 = (qh ^ 2) ^ (x * y) := fun x y => by
    rw [hsym_bc x y 0]; induction y with
    | zero => rw [hsym_ab x 0 0, hsym_bc 0 x 0, h00 x]; simp
    | succ y ih =>
      rw [vGammaBraceSeries_rec hqh hqh0 hγ0 hM0 x 0 y]; simp [ih, ← pow_add, mul_add, add_comm]
  induction c generalizing a b with
  | zero => rw [ha0, fockBrace_zero_right hqh]
  | succ c ih =>
    rw [vGammaBraceSeries_rec hqh hqh0 hγ0 hM0, fockBrace_rec hqh hqh0, ih a b]
    split_ifs; · rfl
    · rw [ih (a - 1) (b - 1)]

end Section54

/-! ### Section 5.5: Invariant Subspaces $\mathbb{V}_s, \mathbb{V}_a$ and Parity Cancellation -/

section Section55

/-- Even (symmetric) subspace $\mathbb{V}_s = \{\psi : \psi_m = \psi_{k - m}\}$
(Section 5.5, eq. 5.18; for $\gamma = i q^\nu$ with $\gamma^2 q^k = -1$, $k = -2\nu$). -/
def vGammaEven (k : ℤ) : Submodule ℂ (ℤ → ℂ) where
  carrier := {ψ | ∀ m : ℤ, ψ m = ψ (k - m)}
  add_mem' {f g} hf hg m := by simp [hf m, hg m]
  zero_mem' _ := rfl
  smul_mem' c {f} hf m := by simp [hf m]
theorem vGammaEven_def (k : ℤ) :
    (vGammaEven k : Set (ℤ → ℂ)) = {ψ | ∀ m : ℤ, ψ m = ψ (k - m)} := by rfl

@[simp]
theorem mem_vGammaEven_iff (k : ℤ) (ψ : ℤ → ℂ) :
    ψ ∈ vGammaEven k ↔ ∀ m : ℤ, ψ m = ψ (k - m) := Iff.rfl

/-- Odd (antisymmetric) subspace $\mathbb{V}_a = \{\psi : \psi_m = -\psi_{k - m}\}$
(Section 5.5, eq. 5.18; for $\gamma = i q^\nu$ with $\gamma^2 q^k = -1$, $k = -2\nu$). -/
def vGammaOdd (k : ℤ) : Submodule ℂ (ℤ → ℂ) where
  carrier := {ψ | ∀ m : ℤ, ψ m = -ψ (k - m)}
  add_mem' {f g} hf hg m := by simp [hf m, hg m]; ring
  zero_mem' _ := by simp
  smul_mem' c {f} hf m := by simp [hf m]
theorem vGammaOdd_def (k : ℤ) :
    (vGammaOdd k : Set (ℤ → ℂ)) = {ψ | ∀ m : ℤ, ψ m = -ψ (k - m)} := by rfl

@[simp]
theorem mem_vGammaOdd_iff (k : ℤ) (ψ : ℤ → ℂ) :
    ψ ∈ vGammaOdd k ↔ ∀ m : ℤ, ψ m = -ψ (k - m) := Iff.rfl
private lemma reflect_site {q γ : ℂ} (hq0 : q ≠ 0) (hγ0 : γ ≠ 0) {k : ℤ}
    (hγ : γ ^ 2 * q ^ k = -1) (j : ℤ) :
    (γ * q ^ (k - j) = -(γ * q ^ j)⁻¹) ∧ ((γ * q ^ (k - j))⁻¹ = -(γ * q ^ j)) ∧
    (qBracket (γ * q ^ (k - j)) = qBracket (γ * q ^ j)) := by
  have h1 : γ * q ^ (k - j) = -(γ * q ^ j)⁻¹ := by
    apply mul_right_cancel₀ (mul_ne_zero hγ0 (zpow_ne_zero j hq0))
    rw [neg_mul, inv_mul_cancel₀ (mul_ne_zero hγ0 (zpow_ne_zero j hq0))]
    calc γ * q ^ (k - j) * (γ * q ^ j) = γ ^ 2 * (q ^ (k - j) * q ^ j) := by ring
      _ = γ ^ 2 * q ^ k := by rw [← zpow_add₀ hq0, sub_add_cancel]
      _ = -1 := hγ
  exact ⟨h1, by rw [h1, inv_neg, inv_inv], by rw [h1, qBracket_neg, qBracket_inv, neg_neg]⟩
private lemma reflect_ops {q γ : ℂ} (hq0 : q ≠ 0) (hγ0 : γ ≠ 0) (μ s : ℂ) (hs : s ^ 2 = 1)
    {k : ℤ} (hγ : γ ^ 2 * q ^ k = -1) {ψ : ℤ → ℂ} (hψ : ∀ j : ℤ, ψ j = s * ψ (k - j)) (m : ℤ) :
    (vGammaEPlus q γ μ ψ m = s * vGammaEPlus q γ μ ψ (k - m)) ∧
    (vGammaEMinus q γ μ ψ m = s * vGammaEMinus q γ μ ψ (k - m)) ∧
    (vGammaK0 q γ ψ m = -s * vGammaK0 q γ ψ (k - m)) := by
  have hrp := reflect_site hq0 hγ0 hγ (m + 1); have hrm := reflect_site hq0 hγ0 hγ (m - 1)
  have h1 : ∀ j : ℤ, ψ (k - j) = s * ψ j := fun j => by
    have := hψ (k - j); rwa [sub_sub_cancel] at this
  refine ⟨?_, ?_, ?_⟩
  · simp only [vGammaEPlus_apply, show k - m + 1 = k - (m - 1) by ring,
      show k - m - 1 = k - (m + 1) by ring, hrm.1, hrp.2.1, hrp.2.2,
      qBracket_neg, qBracket_inv, neg_neg, h1 (m - 1), h1 (m + 1)]
    linear_combination (-(μ⁻¹ * (γ * q ^ (m + 1) / qBracket (γ * q ^ (m + 1)) * ψ (m + 1) -
      (γ * q ^ (m - 1))⁻¹ / qBracket (γ * q ^ (m - 1)) * ψ (m - 1)))) * hs
  · simp only [vGammaEMinus_apply, show k - m - 1 = k - (m + 1) by ring,
      show k - m + 1 = k - (m - 1) by ring, hrp.1, hrm.2.1, hrm.2.2,
      qBracket_neg, qBracket_inv, neg_neg, h1 (m + 1), h1 (m - 1)]
    linear_combination (-(μ * (γ * q ^ (m - 1) / qBracket (γ * q ^ (m - 1)) * ψ (m - 1) -
      (γ * q ^ (m + 1))⁻¹ / qBracket (γ * q ^ (m + 1)) * ψ (m + 1)))) * hs
  · simp only [vGammaK0_apply, show k - m - 1 = k - (m + 1) by ring,
      show k - m + 1 = k - (m - 1) by ring, hrp.2.2, hrm.2.2, h1 (m + 1), h1 (m - 1)]
    linear_combination (-(ψ (m - 1) / qBracket (γ * q ^ (m - 1)) -
      ψ (m + 1) / qBracket (γ * q ^ (m + 1)))) * hs

/-- Invariance of $\mathbb{V}_s$ under $\mathcal{E}^+$ (Section 5.5). -/
theorem vGammaEPlus_mem_even {q γ : ℂ} (hq0 : q ≠ 0) (hγ0 : γ ≠ 0) (μ : ℂ) {k : ℤ}
    (hγ : γ ^ 2 * q ^ k = -1) {ψ : ℤ → ℂ} (hψ : ψ ∈ vGammaEven k) :
    vGammaEPlus q γ μ ψ ∈ vGammaEven k := fun m => by
  simpa using (reflect_ops hq0 hγ0 μ 1 (by norm_num) hγ (fun j => by simpa using hψ j) m).1

/-- Invariance of $\mathbb{V}_s$ under $\mathcal{E}^-$ (Section 5.5). -/
theorem vGammaEMinus_mem_even {q γ : ℂ} (hq0 : q ≠ 0) (hγ0 : γ ≠ 0) (μ : ℂ) {k : ℤ}
    (hγ : γ ^ 2 * q ^ k = -1) {ψ : ℤ → ℂ} (hψ : ψ ∈ vGammaEven k) :
    vGammaEMinus q γ μ ψ ∈ vGammaEven k := fun m => by
  simpa using (reflect_ops hq0 hγ0 μ 1 (by norm_num) hγ (fun j => by simpa using hψ j) m).2.1

/-- Invariance of $\mathbb{V}_a$ under $\mathcal{E}^+$ (Section 5.5). -/
theorem vGammaEPlus_mem_odd {q γ : ℂ} (hq0 : q ≠ 0) (hγ0 : γ ≠ 0) (μ : ℂ) {k : ℤ}
    (hγ : γ ^ 2 * q ^ k = -1) {ψ : ℤ → ℂ} (hψ : ψ ∈ vGammaOdd k) :
    vGammaEPlus q γ μ ψ ∈ vGammaOdd k := fun m => by
  simpa using (reflect_ops hq0 hγ0 μ (-1) (by norm_num) hγ (fun j => by simpa using hψ j) m).1

/-- Invariance of $\mathbb{V}_a$ under $\mathcal{E}^-$ (Section 5.5). -/
theorem vGammaEMinus_mem_odd {q γ : ℂ} (hq0 : q ≠ 0) (hγ0 : γ ≠ 0) (μ : ℂ) {k : ℤ}
    (hγ : γ ^ 2 * q ^ k = -1) {ψ : ℤ → ℂ} (hψ : ψ ∈ vGammaOdd k) :
    vGammaEMinus q γ μ ψ ∈ vGammaOdd k := fun m => by
  simpa using (reflect_ops hq0 hγ0 μ (-1) (by norm_num) hγ (fun j => by simpa using hψ j) m).2.1

/-- Parity exchange: $\mathcal{K}_0$ maps $\mathbb{V}_s$ into $\mathbb{V}_a$ (Section 5.5). -/
theorem vGammaK0_even_to_odd {q γ : ℂ} (hq0 : q ≠ 0) (hγ0 : γ ≠ 0) {k : ℤ}
    (hγ : γ ^ 2 * q ^ k = -1) {ψ : ℤ → ℂ} (hψ : ψ ∈ vGammaEven k) :
    vGammaK0 q γ ψ ∈ vGammaOdd k := fun m => by
  simpa using (reflect_ops hq0 hγ0 0 1 (by norm_num) hγ (fun j => by simpa using hψ j) m).2.2

/-- Parity exchange: $\mathcal{K}_0$ maps $\mathbb{V}_a$ into $\mathbb{V}_s$ (Section 5.5). -/
theorem vGammaK0_odd_to_even {q γ : ℂ} (hq0 : q ≠ 0) (hγ0 : γ ≠ 0) {k : ℤ}
    (hγ : γ ^ 2 * q ^ k = -1) {ψ : ℤ → ℂ} (hψ : ψ ∈ vGammaOdd k) :
    vGammaK0 q γ ψ ∈ vGammaEven k := fun m => by
  simpa using (reflect_ops hq0 hγ0 0 (-1) (by norm_num) hγ (fun j => by simpa using hψ j) m).2.2

/-- Odd-parity cancellation $V_x^{(+)}(m, m') + V_x^{(-)}(m, m') = 0$ whenever $m + m'$ is odd
(Section 5.5, eq. 5.19). -/
theorem vGammaV_parity_cancel (qh γ x : ℂ) {m m' : ℤ} (hodd : Odd (m + m')) :
    vGammaV qh γ 1 x m m' + vGammaV qh γ (-1) x m m' = 0 := by
  rcases hodd with ⟨k, hk⟩; simp only [vGammaV_def, neg_neg, one_zpow, mul_one]
  have hsign : (-1 : ℂ) ^ m + (-1 : ℂ) ^ m' = 0 := by
    have hne : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    rw [show m = 2 * k + 1 - m' by omega, sub_eq_add_neg, zpow_add₀ hne, zpow_add_one₀ hne,
      zpow_mul, zpow_two, ← sq, neg_one_sq, one_zpow, one_mul, zpow_neg, ← inv_zpow]; norm_num
  linear_combination (normVGamma qh γ)⁻¹ * qh ^ (m ^ 2 + m' ^ 2) * γ ^ (m + m') *
    (qPochhammerInf (x⁻¹ * γ ^ 2 * (qh ^ 2) ^ (2 + m + m')) ((qh ^ 2) ^ 2) *
      qPochhammerInf (x⁻¹ * γ⁻¹ ^ 2 * (qh ^ 2) ^ (2 - m - m')) ((qh ^ 2) ^ 2) *
      qPochhammerInf (x⁻¹ * (qh ^ 2) ^ (2 + m - m')) ((qh ^ 2) ^ 2) *
      qPochhammerInf (x⁻¹ * (qh ^ 2) ^ (2 - m + m')) ((qh ^ 2) ^ 2) /
      qPochhammerInf ((qh ^ 2) ^ 2 / x ^ 2) ((qh ^ 2) ^ 2)) * hsign

end Section55

/-! ### Non-vacuity witness -/

/-- Unconditional non-degenerate witness inhabiting `vGammaV_sum`, `vGammaProj_mul`, and
`vGammaBraceSeries_eq_fockBrace` at $q^{1/2} = 1/2$, $\gamma = 2/3$. -/
theorem vGammaSum_nonvacuous :
    let qh : ℂ := 1 / 2
    let γ : ℂ := 2 / 3
    ((∑' m' : ℤ, vGammaV qh γ 1 1 0 m' * qBracket (γ * (qh ^ 2) ^ m') *
        vGammaV qh γ 1 1 m' 0) = vGammaV qh γ 1 1 0 0) ∧
    ((∑' m' : ℤ, vGammaProj qh γ 1 0 m' * vGammaProj qh γ 1 m' 0) = vGammaProj qh γ 1 0 0) ∧
    (vGammaProj qh γ 1 0 0 ≠ 0) ∧
    (vGammaBraceSeries qh γ 1 1 0 = (1 / 4 : ℂ)) := by
  intro qh γ
  have hqh : ‖qh‖ < 1 := by simp [qh]; norm_num
  have hqh0 : qh ≠ 0 := by simp [qh]
  have hγ0 : γ ≠ 0 := by simp [γ]
  have hq : ‖qh ^ 2‖ < 1 := norm_sq_lt_one hqh; have hq2 : ‖(qh ^ 2) ^ 2‖ < 1 := norm_sq_lt_one hq
  have hH : thetaH (qh ^ 2) γ ≠ 0 := by
    rw [thetaH_def]; refine mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero hγ0)
      (qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by simp [γ]; norm_num)))
      (qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by simp [qh, γ]; norm_num)))
      (qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2)
  have hM0 : normMGamma qh γ ≠ 0 := by
    rw [normMGamma_def, theta3_def, theta4_def]
    refine div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hH) (mul_ne_zero (mul_ne_zero
      (qPochhammerInf_ne_zero_of_norm_lt_one hq (by simp [qh, γ]; norm_num))
      (qPochhammerInf_ne_zero_of_norm_lt_one hq (by simp [qh, γ]; norm_num)))
      (qPochhammerInf_ne_zero_of_norm_lt_one hq hq)))
      (qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2)
  have hd1 : qPochhammerInf ((qh ^ 2) ^ 2 / (1 : ℂ) ^ 2) ((qh ^ 2) ^ 2) ≠ 0 := by
    simpa using qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have hp00 : vGammaProj qh γ 1 0 0 ≠ 0 := by
    have hadd := vGammaProj_add hqh hqh0 hγ0 hH 0 0
    rw [show vGammaProj qh γ (-1) 0 0 = vGammaProj qh γ 1 0 0 by simp [vGammaProj_def, vGammaV_def]]
      at hadd
    simp only [↓reduceIte] at hadd; intro h0; rw [h0, add_zero] at hadd; norm_num at hadd
  refine ⟨?_, ?_, hp00, ?_⟩
  · simpa using vGammaV_sum (ε := 1) (ε' := 1) hqh hqh0 hγ0 (by norm_num) (by norm_num)
      one_ne_zero one_ne_zero hH (by simpa using hq) hd1 hd1 0 0
  · simpa using vGammaProj_mul (ε := 1) (ε' := 1) hqh hqh0 hγ0 (by norm_num) (by norm_num) hH 0 0
  · rw [vGammaBraceSeries_eq_fockBrace hqh hqh0 hγ0 hM0, fockBrace_zero_right hqh]; simp [qh]
    norm_num

end Papers.arxiv_2508_12537
