module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kobos, "Spaces with the maximal
   projection constant revisited", arXiv:2505.24526 (v2), https://arxiv.org/abs/2505.24526v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_24526.FrameDefectStability

/-!
# Equality Characterization for the Maximal Projection Constant

This module proves the absolute König–Tomczak-Jaegermann equality characterization: for `2 ≤ n`,
$\lambda_{\mathbb{K}}(n) = \delta_{\mathbb{K}}(n)$ if and only if a maximal equiangular tight
frame exists in $\mathbb{K}^n$, by combining the quantitative Bukh–Cox defect stability of
`FrameDefectStability.lean` with a finite sphere-net quotient compactness argument, for Tomasz
Kobos, *Spaces with the maximal projection constant revisited* (`arXiv:2505.24526v2`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_24526.maxProjectionConstant_eq_konigTomczakBound_iff`: for `2 ≤ n`,
  `maxProjectionConstant 𝕜 n = konigTomczakBound 𝕜 n ↔ ExistsMaximalETF 𝕜 n`.
- `Papers.arxiv_2505_24526.quasimaxRelProjectionConstant_eq_maxProjectionConstant_iff`: assuming
  `ExistsMaximalETF 𝕜 n` (`2 ≤ n`, `1 ≤ N`),
  `quasimaxRelProjectionConstant 𝕜 n N = maxProjectionConstant 𝕜 n ↔ Matrix.gerzonBound 𝕜 n ∣ N`.

## Source correspondence

Corresponds to Remark 2.1 (`\label{remprojconst}`, lines 295–309) and the `N = ∞` / absolute
maximal-projection-constant equality half of Theorem 1.1 (`\label{twrbound}`, lines 93–124) in
`MaxProjConstRevised.tex` (`arXiv:2505.24526v2`).

## Formalization notes

None in this module (see `Papers/arxiv_2505_24526/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2505_24526

open scoped InnerProductSpace ComplexConjugate

section AbsoluteEquality

private lemma card_quotient_le_gerzonBound {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {Q : Type} [Fintype Q] (w₀ : Q → EuclideanSpace 𝕜 (Fin n)) {γ : ℝ} (_hγ : 0 ≤ γ)
    (hw₀_unit : ∀ r : Q, ‖w₀ r‖ = 1)
    (hw₀_ne : ∀ r₁ r₂ : Q, r₁ ≠ r₂ → |‖⟪w₀ r₁, w₀ r₂⟫_𝕜‖ - Matrix.welchMaxCoherence 𝕜 n| ≤ γ)
    (h2γ_d : 2 * γ * ((Matrix.gerzonBound 𝕜 n : ℝ) + 1) < 1 - Matrix.welchMaxCoherence 𝕜 n ^ 2) :
    Fintype.card Q ≤ Matrix.gerzonBound 𝕜 n := by
  classical
  let φ : ℝ := Matrix.welchMaxCoherence 𝕜 n
  let d : ℕ := Matrix.gerzonBound 𝕜 n
  have hφ_pos : 0 < φ := Matrix.welchMaxCoherence_pos 𝕜 n
  have hφ_lt : φ < 1 := Matrix.welchMaxCoherence_lt_one 𝕜 (by omega)
  by_contra hlt
  let f : Fin (d + 1) ↪ Q :=
    (Fin.castLEEmb (by omega : d + 1 ≤ Fintype.card Q)).trans (Fintype.equivFin Q).symm.toEmbedding
  have hli : ¬ LinearIndependent ℝ (fun m : Fin (d + 1) ↦ rankOneHermitian (w₀ (f m))) := by
    intro hlin; have hcard := hlin.fintype_card_le_finrank
    rw [Fintype.card_fin, finrank_hermitianSubmodule 𝕜 n] at hcard; omega
  rw [Fintype.linearIndependent_iff] at hli; push Not at hli
  obtain ⟨α_d, hα_sum, m₀, hm₀⟩ := hli
  have hmat0 : ∑ m : Fin (d + 1), α_d m • rankOneMatrix (w₀ (f m)) = 0 := by
    simpa [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hα_sum
  have hsq0 : ∑ m₁ : Fin (d + 1), ∑ m₂ : Fin (d + 1),
      α_d m₁ * α_d m₂ * ‖⟪w₀ (f m₂), w₀ (f m₁)⟫_𝕜‖ ^ 2 = 0 := by
    rw [← sum_norm_sq_rankOne α_d (fun m ↦ w₀ (f m)), hmat0]; simp
  let S2 : ℝ := ∑ m : Fin (d + 1), (α_d m) ^ 2
  have hS2_pos : 0 < S2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨m₀, Finset.mem_univ _, sq_pos_of_ne_zero hm₀⟩
  let E_err : Fin (d + 1) → Fin (d + 1) → ℝ := fun m₁ m₂ ↦
    if m₁ = m₂ then 0 else ‖⟪w₀ (f m₂), w₀ (f m₁)⟫_𝕜‖ ^ 2 - φ ^ 2
  have hE_bound (m₁ m₂ : Fin (d + 1)) : |E_err m₁ m₂| ≤ 2 * γ := by
    by_cases hm : m₁ = m₂
    · simp only [E_err, hm, ↓reduceIte, abs_zero]; positivity
    · dsimp [E_err]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
      have hcs : ‖⟪w₀ (f m₂), w₀ (f m₁)⟫_𝕜‖ ≤ 1 :=
        (norm_inner_le_norm _ _).trans_eq (by rw [hw₀_unit, hw₀_unit, one_mul])
      exact abs_sq_sub_sq_le_two_mul (norm_nonneg _) hcs hφ_pos.le hφ_lt.le
        (hw₀_ne (f m₂) (f m₁) (f.injective.ne (Ne.symm hm)))
  have hsplit : ∑ m₁ : Fin (d + 1), ∑ m₂ : Fin (d + 1),
      α_d m₁ * α_d m₂ * ‖⟪w₀ (f m₂), w₀ (f m₁)⟫_𝕜‖ ^ 2 =
      (1 - φ ^ 2) * S2 + φ ^ 2 * (∑ m : Fin (d + 1), α_d m) ^ 2 +
        ∑ m₁ : Fin (d + 1), ∑ m₂ : Fin (d + 1), α_d m₁ * α_d m₂ * E_err m₁ m₂ := by
    have hterm (m₁ m₂ : Fin (d + 1)) : α_d m₁ * α_d m₂ * ‖⟪w₀ (f m₂), w₀ (f m₁)⟫_𝕜‖ ^ 2 =
        (if m₁ = m₂ then (1 - φ ^ 2) * (α_d m₁) ^ 2 else 0) + α_d m₁ * α_d m₂ * φ ^ 2 +
          α_d m₁ * α_d m₂ * E_err m₁ m₂ := by
      by_cases hm : m₁ = m₂
      · subst hm
        have h1 : ‖⟪w₀ (f m₁), w₀ (f m₁)⟫_𝕜‖ ^ 2 = 1 := by
          rw [inner_self_eq_norm_sq_to_K, hw₀_unit, RCLike.ofReal_one, one_pow, norm_one, one_pow]
        simp only [E_err, ↓reduceIte]; rw [h1]; ring
      · simp only [E_err, ite_eq_right_iff.mpr fun h ↦ absurd h hm]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have hd1 : ∑ m₁ : Fin (d + 1), ∑ m₂ : Fin (d + 1),
        (if m₁ = m₂ then (1 - φ ^ 2) * (α_d m₁) ^ 2 else 0) = (1 - φ ^ 2) * S2 := by
      dsimp [S2]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
      rw [Finset.sum_eq_single m₁ (fun m₂ _ h ↦ by simp [h.symm]) (by simp)]; simp
    have hd2 : ∑ m₁ : Fin (d + 1), ∑ m₂ : Fin (d + 1), α_d m₁ * α_d m₂ * φ ^ 2 =
        φ ^ 2 * (∑ m : Fin (d + 1), α_d m) ^ 2 := by
      calc ∑ m₁ : Fin (d + 1), ∑ m₂ : Fin (d + 1), α_d m₁ * α_d m₂ * φ ^ 2
          = (∑ m₁ : Fin (d + 1), ∑ m₂ : Fin (d + 1), α_d m₁ * α_d m₂) * φ ^ 2 := by
            simp_rw [← Finset.sum_mul]
        _ = φ ^ 2 * (∑ m : Fin (d + 1), α_d m) ^ 2 := by
            rw [← Finset.sum_mul_sum, mul_comm]; congr 1; exact (sq _).symm
    rw [hd1, hd2]
  have herr_abs : |∑ m₁ : Fin (d + 1), ∑ m₂ : Fin (d + 1), α_d m₁ * α_d m₂ * E_err m₁ m₂| ≤
      2 * γ * ((d : ℝ) + 1) * S2 := by
    have h1 : |∑ m₁ : Fin (d + 1), ∑ m₂ : Fin (d + 1), α_d m₁ * α_d m₂ * E_err m₁ m₂| ≤
        2 * γ * (∑ m : Fin (d + 1), |α_d m|) ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ m₁ : Fin (d + 1), |∑ m₂ : Fin (d + 1), α_d m₁ * α_d m₂ * E_err m₁ m₂|
          ≤ ∑ m₁ : Fin (d + 1), ∑ m₂ : Fin (d + 1), |α_d m₁| * |α_d m₂| * (2 * γ) :=
            Finset.sum_le_sum fun m₁ _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun m₂ _ ↦ by
                rw [abs_mul, abs_mul]
                exact mul_le_mul_of_nonneg_left (hE_bound m₁ m₂) (by positivity))
        _ = (∑ m₁ : Fin (d + 1), ∑ m₂ : Fin (d + 1), |α_d m₁| * |α_d m₂|) * (2 * γ) := by
            simp_rw [← Finset.sum_mul]
        _ = 2 * γ * (∑ m : Fin (d + 1), |α_d m|) ^ 2 := by
            rw [← Finset.sum_mul_sum, mul_comm]; congr 1; exact (sq _).symm
    have hcs : (∑ m : Fin (d + 1), |α_d m|) ^ 2 ≤ ((d : ℝ) + 1) * S2 := by
      simpa [S2] using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun m : Fin (d + 1) ↦ |α_d m|)
    nlinarith
  have hlow : (1 - φ ^ 2) * S2 ≤ 2 * γ * ((d : ℝ) + 1) * S2 := by
    have := (abs_le.mp herr_abs).1; nlinarith [sq_nonneg (∑ m : Fin (d + 1), α_d m)]
  linarith [mul_lt_mul_of_pos_right h2γ_d hS2_pos]

private lemma gerzonBound_le_card_of_near_frame {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {Q : Type} [Fintype Q] (w₀ : Q → EuclideanSpace 𝕜 (Fin n)) (Q_wt : Q → ℝ) {γ u_thr : ℝ}
    (_hγ : 0 ≤ γ) (_hu_pos : 0 < u_thr) (h2γ_u : 2 * γ ≤ u_thr)
    (hw₀_unit : ∀ r : Q, ‖w₀ r‖ = 1)
    (hw₀_ne : ∀ r₁ r₂ : Q, r₁ ≠ r₂ → |‖⟪w₀ r₁, w₀ r₂⟫_𝕜‖ - Matrix.welchMaxCoherence 𝕜 n| ≤ γ)
    (hQ_wt_sum : ∑ r : Q, Q_wt r = 1) (hQ_wt_nonneg : ∀ r : Q, 0 ≤ Q_wt r)
    (hframe_Q : ∀ s : Q, |1 / (n : ℝ) - ∑ r : Q, Q_wt r * ‖⟪w₀ r, w₀ s⟫_𝕜‖ ^ 2| ≤ 3 * u_thr)
    (h4d_u : 4 * (Matrix.gerzonBound 𝕜 n : ℝ) ^ 2 * u_thr <
      1 - Matrix.welchMaxCoherence 𝕜 n ^ 2) :
    Matrix.gerzonBound 𝕜 n ≤ Fintype.card Q := by
  classical
  let φ : ℝ := Matrix.welchMaxCoherence 𝕜 n
  let d : ℕ := Matrix.gerzonBound 𝕜 n
  have hφ_pos : 0 < φ := Matrix.welchMaxCoherence_pos 𝕜 n
  have hφ_lt : φ < 1 := Matrix.welchMaxCoherence_lt_one 𝕜 (by omega)
  have hd_gt : 1 < d := Matrix.one_lt_gerzonBound 𝕜 (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1φ_sq : 0 < 1 - φ ^ 2 := sub_pos.mpr (by nlinarith)
  have hid_nφ : 1 / (n : ℝ) - φ ^ 2 = (1 - φ ^ 2) / (d : ℝ) := by
    have hφ_sq := Matrix.welchMaxCoherence_sq 𝕜 (d := n) (by omega)
    change φ ^ 2 = ((d : ℝ) - (n : ℝ)) / ((n : ℝ) * ((d : ℝ) - 1)) at hφ_sq
    have hd1 : (d : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hd_gt.ne')
    rw [hφ_sq]; field_simp [hn_pos.ne', hd_pos.ne', hd1]; ring
  have hwt_ub (s : Q) : Q_wt s ≤ 1 / (d : ℝ) + 4 * u_thr / (1 - φ ^ 2) := by
    have hterm : ∑ r : Q, Q_wt r * ‖⟪w₀ r, w₀ s⟫_𝕜‖ ^ 2 =
        (1 - φ ^ 2) * Q_wt s + φ ^ 2 +
          ∑ r ∈ Finset.univ.erase s, Q_wt r * (‖⟪w₀ r, w₀ s⟫_𝕜‖ ^ 2 - φ ^ 2) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
      have hs1 : ‖⟪w₀ s, w₀ s⟫_𝕜‖ ^ 2 = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hw₀_unit s, RCLike.ofReal_one, one_pow, norm_one, one_pow]
      have hsum_er : ∑ r ∈ Finset.univ.erase s, Q_wt r = 1 - Q_wt s := by
        linarith [Finset.add_sum_erase Finset.univ Q_wt (Finset.mem_univ s), hQ_wt_sum]
      have hsplit_er : ∑ r ∈ Finset.univ.erase s, Q_wt r * ‖⟪w₀ r, w₀ s⟫_𝕜‖ ^ 2 =
          (1 - Q_wt s) * φ ^ 2 +
            ∑ r ∈ Finset.univ.erase s, Q_wt r * (‖⟪w₀ r, w₀ s⟫_𝕜‖ ^ 2 - φ ^ 2) := by
        rw [← hsum_er, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hs1, mul_one, hsplit_er]; ring
    have herr_sum : |∑ r ∈ Finset.univ.erase s, Q_wt r * (‖⟪w₀ r, w₀ s⟫_𝕜‖ ^ 2 - φ ^ 2)| ≤
        u_thr := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ r ∈ Finset.univ.erase s, |Q_wt r * (‖⟪w₀ r, w₀ s⟫_𝕜‖ ^ 2 - φ ^ 2)|
          ≤ ∑ r ∈ Finset.univ.erase s, Q_wt r * (2 * γ) := Finset.sum_le_sum fun r hr ↦ by
            rw [abs_mul, abs_of_nonneg (hQ_wt_nonneg r)]
            have hcs : ‖⟪w₀ r, w₀ s⟫_𝕜‖ ≤ 1 :=
              (norm_inner_le_norm _ _).trans_eq (by rw [hw₀_unit, hw₀_unit, one_mul])
            exact mul_le_mul_of_nonneg_left (abs_sq_sub_sq_le_two_mul (norm_nonneg _) hcs
              hφ_pos.le hφ_lt.le (hw₀_ne r s (Finset.ne_of_mem_erase hr))) (hQ_wt_nonneg r)
        _ ≤ (∑ r : Q, Q_wt r) * (2 * γ) := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.erase_subset _ _) fun _ _ _ ↦ hQ_wt_nonneg _) (by positivity)
        _ ≤ u_thr := by rw [hQ_wt_sum, one_mul]; exact h2γ_u
    have hQ_err := hframe_Q s; rw [hterm] at hQ_err
    have h1 : (1 - φ ^ 2) * Q_wt s ≤ (1 - φ ^ 2) / (d : ℝ) + 4 * u_thr := by
      rw [← hid_nφ]; linarith [(abs_sub_le_iff.mp hQ_err).2, (abs_le.mp herr_sum).1]
    rw [← mul_le_mul_iff_right₀ h1φ_sq]
    calc (1 - φ ^ 2) * Q_wt s ≤ (1 - φ ^ 2) / (d : ℝ) + 4 * u_thr := h1
      _ = (1 - φ ^ 2) * (1 / (d : ℝ) + 4 * u_thr / (1 - φ ^ 2)) := by field_simp [h1φ_sq.ne']
  by_contra hlt
  have hcard_le : (Fintype.card Q : ℝ) ≤ (d : ℝ) - 1 := by
    have : (Fintype.card Q : ℝ) + 1 ≤ (d : ℝ) := by
      exact_mod_cast (by omega : Fintype.card Q + 1 ≤ d)
    linarith
  have h1_le : (1 : ℝ) ≤ (Fintype.card Q : ℝ) * (1 / (d : ℝ) + 4 * u_thr / (1 - φ ^ 2)) := by
    calc (1 : ℝ) = ∑ s : Q, Q_wt s := hQ_wt_sum.symm
      _ ≤ ∑ _s : Q, (1 / (d : ℝ) + 4 * u_thr / (1 - φ ^ 2)) :=
          Finset.sum_le_sum fun s _ ↦ hwt_ub s
      _ = (Fintype.card Q : ℝ) * (1 / (d : ℝ) + 4 * u_thr / (1 - φ ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : (Fintype.card Q : ℝ) * (1 / (d : ℝ) + 4 * u_thr / (1 - φ ^ 2)) ≤
      ((d : ℝ) - 1) / (d : ℝ) + (d : ℝ) * (4 * u_thr / (1 - φ ^ 2)) := by
    have hcard_d : (Fintype.card Q : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast (by omega : Fintype.card Q ≤ d)
    have hA := mul_le_mul_of_nonneg_right hcard_le (by positivity : 0 ≤ 1 / (d : ℝ))
    have hB := mul_le_mul_of_nonneg_right hcard_d (by positivity : 0 ≤ 4 * u_thr / (1 - φ ^ 2))
    rw [mul_one_div, mul_one_div] at hA; rw [mul_add, mul_one_div]; linarith
  have h3 : 1 / (d : ℝ) ≤ (d : ℝ) * (4 * u_thr / (1 - φ ^ 2)) := by
    have hdd : ((d : ℝ) - 1) / (d : ℝ) = 1 - 1 / (d : ℝ) := by field_simp [hd_pos.ne']
    linarith
  rw [mul_div_assoc', div_le_div_iff₀ hd_pos h1φ_sq] at h3; linarith

private lemma exists_quotient_near_etf {𝕜 : Type*} [RCLike 𝕜] {n M : ℕ} (hn : 2 ≤ n)
    (c : Fin M → EuclideanSpace 𝕜 (Fin n)) (q_val : Fin M → ℝ) {γ u_thr : ℝ}
    (hγ : 0 ≤ γ) (hu_pos : 0 < u_thr) (h2γ_eq : 2 * γ = u_thr ^ 2)
    (hγ_lt_u : Matrix.welchMaxCoherence 𝕜 n + γ < 1 - 2 * u_thr)
    (h2γ_d : 2 * γ * ((Matrix.gerzonBound 𝕜 n : ℝ) + 1) <
      1 - Matrix.welchMaxCoherence 𝕜 n ^ 2)
    (h4d_u : 4 * (Matrix.gerzonBound 𝕜 n : ℝ) ^ 2 * u_thr <
      1 - Matrix.welchMaxCoherence 𝕜 n ^ 2)
    (hc_unit : ∀ a, ‖c a‖ = 1) (hq_nonneg : ∀ a, 0 ≤ q_val a)
    (hq_sum1 : ∑ a : Fin M, q_val a = 1) (G : Finset (Fin M)) (hG_ne : G.Nonempty)
    (hG_supp : ∀ a ∉ G, q_val a = 0)
    (hdichot : ∀ a ∈ G, ∀ b ∈ G,
      |‖⟪c b, c a⟫_𝕜‖ - Matrix.welchMaxCoherence 𝕜 n| ≤ γ ∨ 1 - ‖⟪c b, c a⟫_𝕜‖ ≤ γ)
    (hframe_q : ∀ z : EuclideanSpace 𝕜 (Fin n), ‖z‖ = 1 →
      |1 / (n : ℝ) - ∑ a ∈ G, q_val a * ‖⟪c a, z⟫_𝕜‖ ^ 2| ≤ γ) :
    ∃ w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n),
      (∀ j, ‖w j‖ = 1) ∧
      ∀ j₁ j₂, j₁ ≠ j₂ → |‖⟪w j₁, w j₂⟫_𝕜‖ - Matrix.welchMaxCoherence 𝕜 n| ≤ γ := by
  classical
  let φ : ℝ := Matrix.welchMaxCoherence 𝕜 n
  let d : ℕ := Matrix.gerzonBound 𝕜 n
  have hφ_pos : 0 < φ := Matrix.welchMaxCoherence_pos 𝕜 n
  have hu_φ : Matrix.welchMaxCoherence 𝕜 n + γ < 1 - 2 * u_thr := hγ_lt_u
  have hu1 : u_thr ≤ 1 := by linarith [hu_φ, hφ_pos]
  have h2γ_u : 2 * γ ≤ u_thr := by
    calc 2 * γ = u_thr * u_thr := by rw [h2γ_eq, sq]
      _ ≤ 1 * u_thr := mul_le_mul_of_nonneg_right hu1 hu_pos.le
      _ = u_thr := one_mul _
  let GSub := {a : Fin M // a ∈ G}
  let _ : Nonempty GSub := ⟨⟨hG_ne.choose, hG_ne.choose_spec⟩⟩
  let rel : GSub → GSub → Prop := fun a b ↦ 1 - ‖⟪c a.1, c b.1⟫_𝕜‖ ≤ γ
  have hS_G : Equivalence rel :=
    { refl := fun a ↦ by
        dsimp [rel]; rw [inner_self_eq_norm_sq_to_K, hc_unit a.1, RCLike.ofReal_one, one_pow,
          norm_one]; linarith
      symm := fun {a b} hab ↦ by dsimp [rel] at hab ⊢; rwa [norm_inner_symm]
      trans := fun {a b e} hab hbe ↦ by
        have hab' : 1 - ‖⟪c a.1, c b.1⟫_𝕜‖ ≤ γ := hab
        have hbe' : 1 - ‖⟪c b.1, c e.1⟫_𝕜‖ ≤ γ := hbe
        obtain ⟨η₁, hη₁, h1⟩ := exists_unit_smul_sub_norm_sq (𝕜 := 𝕜) (hc_unit a.1) (hc_unit b.1)
        obtain ⟨η₂, hη₂, h2⟩ := exists_unit_smul_sub_norm_sq (𝕜 := 𝕜) (hc_unit b.1) (hc_unit e.1)
        have h1_u : ‖c a.1 - η₁ • c b.1‖ ≤ u_thr :=
          (sq_le_sq₀ (norm_nonneg _) hu_pos.le).mp (by rw [h1]; nlinarith [hab', h2γ_eq])
        have h2_u : ‖c b.1 - η₂ • c e.1‖ ≤ u_thr :=
          (sq_le_sq₀ (norm_nonneg _) hu_pos.le).mp (by rw [h2]; nlinarith [hbe', h2γ_eq])
        have htri : ‖c a.1 - (η₁ * η₂) • c e.1‖ ≤ 2 * u_thr := by
          rw [show c a.1 - (η₁ * η₂) • c e.1 =
            (c a.1 - η₁ • c b.1) + η₁ • (c b.1 - η₂ • c e.1) by rw [smul_sub, smul_smul]; abel]
          calc ‖(c a.1 - η₁ • c b.1) + η₁ • (c b.1 - η₂ • c e.1)‖
              ≤ ‖c a.1 - η₁ • c b.1‖ + ‖η₁ • (c b.1 - η₂ • c e.1)‖ := norm_add_le _ _
            _ = ‖c a.1 - η₁ • c b.1‖ + ‖c b.1 - η₂ • c e.1‖ := by rw [norm_smul, hη₁, one_mul]
            _ ≤ 2 * u_thr := by linarith
        have hinner_diff := norm_inner_sub_le_of_unit (𝕜 := 𝕜) (hx₂ := hc_unit a.1)
          (hy₁ := hc_unit a.1) (x₁ := c a.1) (y₂ := (η₁ * η₂) • c e.1)
        rw [sub_self, norm_zero, zero_add, inner_self_eq_norm_sq_to_K, hc_unit a.1,
          RCLike.ofReal_one, one_pow, norm_one, inner_smul_right, norm_mul, norm_mul, hη₁, hη₂,
          one_mul, one_mul] at hinner_diff
        have hge : 1 - 2 * u_thr ≤ ‖⟪c a.1, c e.1⟫_𝕜‖ := by linarith [(abs_le.mp hinner_diff).2]
        rcases hdichot e.1 e.2 a.1 a.2 with hφ_case | h1_case
        · linarith [(abs_le.mp hφ_case).2]
        · exact h1_case }
  let S_G : Setoid GSub := ⟨rel, hS_G⟩
  let Q := Quotient S_G
  let w₀ : Q → EuclideanSpace 𝕜 (Fin n) := fun r ↦ c (Quotient.out r).1
  have hw₀_unit : ∀ r : Q, ‖w₀ r‖ = 1 := fun r ↦ hc_unit (Quotient.out r).1
  have hw₀_ne : ∀ r₁ r₂ : Q, r₁ ≠ r₂ → |‖⟪w₀ r₁, w₀ r₂⟫_𝕜‖ - φ| ≤ γ := by
    intro r₁ r₂ hne
    have hnot : ¬ S_G.r (Quotient.out r₁) (Quotient.out r₂) := fun hrel ↦
      hne (by rw [← Quotient.out_eq r₁, ← Quotient.out_eq r₂]; exact Quotient.sound hrel)
    exact (hdichot (Quotient.out r₂).1 (Quotient.out r₂).2
      (Quotient.out r₁).1 (Quotient.out r₁).2).resolve_right hnot
  have hQ_le_d : Fintype.card Q ≤ d :=
    card_quotient_le_gerzonBound hn w₀ hγ hw₀_unit hw₀_ne h2γ_d
  let Q_wt : Q → ℝ := fun r ↦
    ∑ a ∈ Finset.univ.filter (fun a : GSub ↦ Quotient.mk S_G a = r), q_val a.1
  have hG_sum1 : ∑ a : GSub, q_val a.1 = 1 := by
    rw [Finset.sum_coe_sort G q_val]
    exact (Finset.sum_subset (Finset.subset_univ G) fun a _ ha ↦ hG_supp a ha).trans hq_sum1
  have hQ_wt_sum : ∑ r : Q, Q_wt r = 1 :=
    (Finset.sum_fiberwise Finset.univ (Quotient.mk S_G) fun a : GSub ↦ q_val a.1).trans hG_sum1
  have hQ_wt_nonneg : ∀ r : Q, 0 ≤ Q_wt r := fun r ↦ Finset.sum_nonneg fun a _ ↦ hq_nonneg a.1
  have hframe_Q (s : Q) : |1 / (n : ℝ) - ∑ r : Q, Q_wt r * ‖⟪w₀ r, w₀ s⟫_𝕜‖ ^ 2| ≤ 3 * u_thr := by
    have hG_err := hframe_q (w₀ s) (hw₀_unit s)
    rw [← Finset.sum_coe_sort G fun a ↦ q_val a * ‖⟪c a, w₀ s⟫_𝕜‖ ^ 2] at hG_err
    have hQ_sub : ∑ r : Q, Q_wt r * ‖⟪w₀ r, w₀ s⟫_𝕜‖ ^ 2 =
        ∑ a : GSub, q_val a.1 * ‖⟪w₀ (Quotient.mk S_G a), w₀ s⟫_𝕜‖ ^ 2 := by
      have hcongr (r : Q) : Q_wt r * ‖⟪w₀ r, w₀ s⟫_𝕜‖ ^ 2 =
          ∑ a ∈ Finset.univ.filter (fun a : GSub ↦ Quotient.mk S_G a = r),
            q_val a.1 * ‖⟪w₀ (Quotient.mk S_G a), w₀ s⟫_𝕜‖ ^ 2 := by
        dsimp [Q_wt]; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
      simp_rw [hcongr]
      exact Finset.sum_fiberwise Finset.univ (Quotient.mk S_G) _
    have herr_Q : |∑ a : GSub, q_val a.1 * ‖⟪c a.1, w₀ s⟫_𝕜‖ ^ 2 -
        ∑ a : GSub, q_val a.1 * ‖⟪w₀ (Quotient.mk S_G a), w₀ s⟫_𝕜‖ ^ 2| ≤ 2 * u_thr := by
      rw [← Finset.sum_sub_distrib]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ a : GSub, |q_val a.1 * ‖⟪c a.1, w₀ s⟫_𝕜‖ ^ 2 -
              q_val a.1 * ‖⟪w₀ (Quotient.mk S_G a), w₀ s⟫_𝕜‖ ^ 2|
          ≤ ∑ a : GSub, q_val a.1 * (2 * u_thr) := Finset.sum_le_sum fun a _ ↦ by
            rw [← mul_sub, abs_mul, abs_of_nonneg (hq_nonneg a.1)]
            refine mul_le_mul_of_nonneg_left ?_ (hq_nonneg a.1)
            have hrel : 1 - ‖⟪c a.1, w₀ (Quotient.mk S_G a)⟫_𝕜‖ ≤ γ :=
              Quotient.exact (Quotient.out_eq (Quotient.mk S_G a)).symm
            obtain ⟨η₀, hη₀, hsq_η⟩ := exists_unit_smul_sub_norm_sq (𝕜 := 𝕜)
              (hc_unit a.1) (hw₀_unit (Quotient.mk S_G a))
            have hu_d' : ‖c a.1 - η₀ • w₀ (Quotient.mk S_G a)‖ ≤ u_thr :=
              (sq_le_sq₀ (norm_nonneg _) hu_pos.le).mp (by rw [hsq_η]; nlinarith [hrel, h2γ_eq])
            have h_sq := abs_inner_sq_sub_sq_le (𝕜 := 𝕜) (c := η₀ • w₀ (Quotient.mk S_G a))
              (hc_unit a.1) (by rw [norm_smul, hη₀, hw₀_unit, one_mul]) (hw₀_unit s)
            rw [inner_smul_left, norm_mul, RCLike.norm_conj, hη₀, one_mul] at h_sq
            exact h_sq.trans (mul_le_mul_of_nonneg_left hu_d' two_pos.le)
        _ = 2 * u_thr := by rw [← Finset.sum_mul, hG_sum1, one_mul]
    rw [hQ_sub]
    rcases abs_sub_le_iff.mp hG_err with ⟨hG1, hG2⟩
    rcases abs_sub_le_iff.mp herr_Q with ⟨hQ1, hQ2⟩
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hd_le_Q : d ≤ Fintype.card Q :=
    gerzonBound_le_card_of_near_frame hn w₀ Q_wt hγ hu_pos h2γ_u hw₀_unit hw₀_ne
      hQ_wt_sum hQ_wt_nonneg hframe_Q h4d_u
  let eQ : Fin d ≃ Q :=
    (finCongr (le_antisymm hQ_le_d hd_le_Q).symm).trans (Fintype.equivFin Q).symm
  exact ⟨fun j ↦ w₀ (eQ j), fun j ↦ hw₀_unit (eQ j),
    fun j₁ j₂ hj ↦ hw₀_ne (eQ j₁) (eQ j₂) (eQ.injective.ne hj)⟩

private lemma exists_approx_max_etf {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    (hmax : maxProjectionConstant 𝕜 n = konigTomczakBound 𝕜 n) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n),
      (∀ j, ‖w j‖ = 1) ∧
      ∀ j₁ j₂, j₁ ≠ j₂ → |‖⟪w j₁, w j₂⟫_𝕜‖ - Matrix.welchMaxCoherence 𝕜 n| ≤ ε := by
  classical
  let E := EuclideanSpace 𝕜 (Fin n)
  let φ : ℝ := Matrix.welchMaxCoherence 𝕜 n
  let d : ℕ := Matrix.gerzonBound 𝕜 n
  have hφ_pos : 0 < φ := Matrix.welchMaxCoherence_pos 𝕜 n
  have hφ_lt : φ < 1 := Matrix.welchMaxCoherence_lt_one 𝕜 (by omega)
  have h1φ_sq : 0 < 1 - φ ^ 2 := sub_pos.mpr (by nlinarith)
  obtain ⟨I, hF, hNe, v, α, D_seq, hv_unit, hα0, hα1, hframe, hdef_le, hD_tend⟩ :=
    exists_seq_frame_small_defect hn hmax
  let u_thr : ℝ := min (min (1 / 2) (min ε ((1 - φ) / 3)))
    ((1 - φ ^ 2) / (5 * ((d : ℝ) ^ 2 + d + 1)))
  have hu_pos : 0 < u_thr := lt_min (lt_min (by norm_num) (lt_min hε (by linarith)))
    (by positivity)
  have hu_half : u_thr ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hu_eps : u_thr ≤ ε := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hu_φ : u_thr ≤ (1 - φ) / 3 :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hu_d : u_thr ≤ (1 - φ ^ 2) / (5 * ((d : ℝ) ^ 2 + d + 1)) := min_le_right _ _
  let γ : ℝ := u_thr ^ 2 / 2
  let τ : ℝ := u_thr ^ 2 / 6
  have hτ_pos : 0 < τ := by positivity
  have h3τ : 3 * τ = γ := by dsimp [τ, γ]; ring
  have hγ_le_ε : γ ≤ ε := by
    have hsq : u_thr ^ 2 ≤ u_thr := by rw [sq]; nlinarith only [hu_pos, hu_half]
    dsimp [γ]; linarith only [hsq, hu_eps, hu_pos]
  have hγ_lt_u : φ + γ < 1 - 2 * u_thr := by
    have hsq : u_thr ^ 2 ≤ u_thr := by rw [sq]; nlinarith only [hu_pos, hu_half]
    dsimp [γ]; linarith only [hsq, hu_φ, hu_pos]
  have h2γ_d : 2 * γ * ((d : ℝ) + 1) < 1 - φ ^ 2 := by
    have h1 : 2 * γ * ((d : ℝ) + 1) ≤ u_thr * ((d : ℝ) + 1) / 2 := by
      calc 2 * γ * ((d : ℝ) + 1) = u_thr * u_thr * ((d : ℝ) + 1) := by dsimp [γ]; ring
        _ ≤ (1 / 2) * u_thr * ((d : ℝ) + 1) := by gcongr
        _ = u_thr * ((d : ℝ) + 1) / 2 := by ring
    have h2 : u_thr * ((d : ℝ) + 1) / 2 ≤
        ((1 - φ ^ 2) * ((d : ℝ) + 1)) / (10 * ((d : ℝ) ^ 2 + d + 1)) := by
      calc u_thr * ((d : ℝ) + 1) / 2
          ≤ ((1 - φ ^ 2) / (5 * ((d : ℝ) ^ 2 + d + 1))) * ((d : ℝ) + 1) / 2 := by gcongr
        _ = ((1 - φ ^ 2) * ((d : ℝ) + 1)) / (10 * ((d : ℝ) ^ 2 + d + 1)) := by field_simp; ring
    have h3 : ((1 - φ ^ 2) * ((d : ℝ) + 1)) / (10 * ((d : ℝ) ^ 2 + d + 1)) < 1 - φ ^ 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      nlinarith only [h1φ_sq, hd0]
    linarith only [h1, h2, h3]
  have h4d_u : 4 * (d : ℝ) ^ 2 * u_thr < 1 - φ ^ 2 := by
    have h1 : 4 * (d : ℝ) ^ 2 * u_thr ≤
        4 * (d : ℝ) ^ 2 * ((1 - φ ^ 2) / (5 * ((d : ℝ) ^ 2 + d + 1))) := by gcongr
    have h2 : 4 * (d : ℝ) ^ 2 * ((1 - φ ^ 2) / (5 * ((d : ℝ) ^ 2 + d + 1))) < 1 - φ ^ 2 := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      nlinarith only [h1φ_sq, hd0]
    linarith only [h1, h2]
  have _ : Nontrivial E := (Module.finrank_pos_iff (R := 𝕜) (M := E)).mp (by
    rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨M, _, c, hc_unit, hc_net⟩ := exists_finite_sphere_net (𝕜 := 𝕜) E hτ_pos
  choose cell hcell using fun k (i : I k) ↦ hc_net (v k i) (hv_unit k i)
  let q_seq : ℕ → (Fin M → Set.Icc (0 : ℝ) 1) := fun k a ↦
    ⟨∑ i : I k, if cell k i = a then α k i else 0,
      Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact hα0 k i; exact le_rfl],
      (Finset.sum_le_sum fun i _ ↦ by
        split_ifs <;> [exact le_rfl; exact hα0 k i]).trans_eq (hα1 k)⟩
  have hq_sum_seq (k : ℕ) : ∑ a : Fin M, (q_seq k a).1 = 1 := by
    dsimp [q_seq]; rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (hα1 k)
    rw [Finset.sum_eq_single (cell k i) (fun a _ ha ↦ by simp [ha.symm]) (by simp)]; simp
  obtain ⟨q, -, hq_cl⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (Fin M → Set.Icc (0 : ℝ) 1))).exists_clusterPt
      (f := Filter.map q_seq Filter.atTop) (by simp)
  have hq_nh (δ : ℝ) (hδ : 0 < δ) : ∀ a ∈ (Finset.univ : Finset (Fin M)),
      {y : Set.Icc (0 : ℝ) 1 | |y.1 - (q a).1| < δ} ∈ nhds (q a) := fun a _ ↦
    (isOpen_lt ((continuous_subtype_val.sub continuous_const).abs) continuous_const).mem_nhds
      (by simpa using hδ)
  have hq_sum1 : ∑ a : Fin M, (q a).1 = 1 := by
    by_contra hne
    let δ₀ : ℝ := |∑ a : Fin M, (q a).1 - 1| / (2 * ((M : ℝ) + 1))
    have hδ₀ : 0 < δ₀ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by positivity)
    obtain ⟨k, _, hk⟩ := exists_mem_nhds_and_eventually_of_clusterPt_pi hq_cl (hq_nh δ₀ hδ₀)
      (Filter.Eventually.of_forall fun _ ↦ trivial)
    have hdiff : |∑ a : Fin M, (q_seq k a).1 - ∑ a : Fin M, (q a).1| ≤ (M : ℝ) * δ₀ := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun a _ ↦ ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      exact le_of_lt (hk a (Finset.mem_univ a) : |(q_seq k a).1 - (q a).1| < δ₀)
    rw [hq_sum_seq k, abs_sub_comm] at hdiff
    have hlt : (M : ℝ) * δ₀ < |∑ a : Fin M, (q a).1 - 1| := by
      dsimp [δ₀]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [abs_pos.mpr (sub_ne_zero.mpr hne)]
    linarith
  let G : Finset (Fin M) := Finset.univ.filter fun a ↦ 0 < (q a).1
  have hG_ne : G.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem] at hemp
    have hs0 : ∑ a : Fin M, (q a).1 = 0 := Finset.sum_eq_zero fun a _ ↦
      le_antisymm (not_lt.mp fun h ↦ hemp a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩))
        (q a).2.1
    linarith
  let m_pos : ℝ := G.inf' hG_ne fun a ↦ (q a).1
  have hm_pos : 0 < m_pos := (Finset.lt_inf'_iff hG_ne).mpr fun a ha ↦ (Finset.mem_filter.mp ha).2
  have hm_le : ∀ a ∈ G, m_pos ≤ (q a).1 := fun a ha ↦ Finset.inf'_le _ ha
  let δ_q : ℝ := min (m_pos / 2) (τ / ((M : ℝ) + 1))
  have hδ_q : 0 < δ_q := lt_min (by positivity) (by positivity)
  obtain ⟨k, hDk, hqk⟩ := exists_mem_nhds_and_eventually_of_clusterPt_pi hq_cl (hq_nh δ_q hδ_q)
    (hD_tend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (m_pos / 2) ^ 2 * (τ ^ 3 / 4))))
  have hk_sum_def := (hdef_le k).trans_lt hDk
  have hdichot : ∀ a ∈ G, ∀ b ∈ G,
      |‖⟪c b, c a⟫_𝕜‖ - φ| ≤ γ ∨ 1 - ‖⟪c b, c a⟫_𝕜‖ ≤ γ := by
    intro a ha b hb
    have hqa : m_pos / 2 < (q_seq k a).1 := by
      have h1 := (abs_lt.mp (by simpa using hqk a (Finset.mem_univ a))).1
      have h2 := hm_le a ha
      linarith [min_le_left (m_pos / 2) (τ / ((M : ℝ) + 1))]
    have hqb : m_pos / 2 < (q_seq k b).1 := by
      have h1 := (abs_lt.mp (by simpa using hqk b (Finset.mem_univ b))).1
      have h2 := hm_le b hb
      linarith [min_le_left (m_pos / 2) (τ / ((M : ℝ) + 1))]
    let Ca : Finset (I k) := Finset.univ.filter fun i ↦ cell k i = a
    let Cb : Finset (I k) := Finset.univ.filter fun j ↦ cell k j = b
    have hCa : (q_seq k a).1 = ∑ i ∈ Ca, α k i := by dsimp [q_seq, Ca]; rw [Finset.sum_filter]
    have hCb : (q_seq k b).1 = ∑ j ∈ Cb, α k j := by dsimp [q_seq, Cb]; rw [Finset.sum_filter]
    let df (i j : I k) : ℝ :=
      (‖⟪v k j, v k i⟫_𝕜‖ - φ) ^ 2 - ((‖⟪v k j, v k i⟫_𝕜‖ ^ 2 - φ ^ 2) / (1 + φ)) ^ 2
    have hex_pair : ∃ i ∈ Ca, ∃ j ∈ Cb, df i j ≤ τ ^ 3 / 4 := by
      by_contra hnot; push Not at hnot
      have hdf0 (i j : I k) : 0 ≤ α k i * α k j * df i j :=
        mul_nonneg (mul_nonneg (hα0 k i) (hα0 k j)) (bukhCox_defect_nonneg (norm_nonneg _)
          ((norm_inner_le_norm _ _).trans_eq (by rw [hv_unit k j, hv_unit k i, one_mul])) hφ_pos)
      have hsub : ∑ i ∈ Ca, ∑ j ∈ Cb, α k i * α k j * df i j ≤
          ∑ i : I k, ∑ j : I k, α k i * α k j * df i j :=
        (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun j _ _ ↦ hdf0 i j).trans (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ _) fun i _ _ ↦ Finset.sum_nonneg fun j _ ↦ hdf0 i j)
      have hlow : (∑ i ∈ Ca, α k i) * (∑ j ∈ Cb, α k j) * (τ ^ 3 / 4) ≤
          ∑ i ∈ Ca, ∑ j ∈ Cb, α k i * α k j * df i j := by
        rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_le_sum fun j hj ↦ ?_
        exact mul_le_mul_of_nonneg_left (hnot i hi j hj).le (mul_nonneg (hα0 k i) (hα0 k j))
      have hmul : (m_pos / 2) ^ 2 < (q_seq k a).1 * (q_seq k b).1 := by
        rw [sq]; exact mul_lt_mul' hqa.le hqb (half_pos hm_pos).le ((half_pos hm_pos).trans hqa)
      have hprod : (m_pos / 2) ^ 2 * (τ ^ 3 / 4) <
          (∑ i ∈ Ca, α k i) * (∑ j ∈ Cb, α k j) * (τ ^ 3 / 4) := by
        rw [← hCa, ← hCb]; exact mul_lt_mul_of_pos_right hmul (by positivity)
      linarith
    obtain ⟨i, hi, j, hj, hdef⟩ := hex_pair
    have hcs : ‖⟪v k j, v k i⟫_𝕜‖ ≤ 1 :=
      (norm_inner_le_norm _ _).trans_eq (by rw [hv_unit k j, hv_unit k i, one_mul])
    have hcell_i : ‖c a - v k i‖ < τ := by
      rw [norm_sub_rev, ← (Finset.mem_filter.mp hi).2]; exact hcell k i
    have hcell_j : ‖c b - v k j‖ < τ := by
      rw [norm_sub_rev, ← (Finset.mem_filter.mp hj).2]; exact hcell k j
    have hdiff_in : |‖⟪c b, c a⟫_𝕜‖ - ‖⟪v k j, v k i⟫_𝕜‖| ≤ 2 * τ := by
      have h := norm_inner_sub_le_of_unit (𝕜 := 𝕜) (hx₂ := hv_unit k j) (hy₁ := hc_unit a)
        (x₁ := c b) (y₂ := v k i)
      linarith
    rcases abs_sub_le_or_one_sub_le_of_defect_le (norm_nonneg _) hcs hφ_pos hφ_lt hτ_pos hdef with
      hφ_c | h1_c
    · left; rw [← h3τ]; have := abs_sub_le_iff.mp hdiff_in; have := abs_sub_le_iff.mp hφ_c
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    · right; rw [← h3τ]; have := abs_sub_le_iff.mp hdiff_in; linarith
  have hframe_q (z : E) (hz : ‖z‖ = 1) :
      |1 / (n : ℝ) - ∑ a ∈ G, (q a).1 * ‖⟪c a, z⟫_𝕜‖ ^ 2| ≤ γ := by
    have h1 := hframe k z; rw [hz, one_pow, mul_one] at h1
    have herr1 : |∑ i : I k, α k i * ‖⟪v k i, z⟫_𝕜‖ ^ 2 -
        ∑ i : I k, α k i * ‖⟪c (cell k i), z⟫_𝕜‖ ^ 2| ≤ 2 * τ := by
      rw [← Finset.sum_sub_distrib]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i : I k, |α k i * ‖⟪v k i, z⟫_𝕜‖ ^ 2 - α k i * ‖⟪c (cell k i), z⟫_𝕜‖ ^ 2|
          ≤ ∑ i : I k, α k i * (2 * τ) := Finset.sum_le_sum fun i _ ↦ by
            rw [← mul_sub, abs_mul, abs_of_nonneg (hα0 k i)]
            exact mul_le_mul_of_nonneg_left ((abs_inner_sq_sub_sq_le (hv_unit k i)
              (hc_unit (cell k i)) hz).trans (mul_le_mul_of_nonneg_left (hcell k i).le
              two_pos.le)) (hα0 k i)
        _ = 2 * τ := by rw [← Finset.sum_mul, hα1 k, one_mul]
    have hcell_sum : ∑ i : I k, α k i * ‖⟪c (cell k i), z⟫_𝕜‖ ^ 2 =
        ∑ a : Fin M, (q_seq k a).1 * ‖⟪c a, z⟫_𝕜‖ ^ 2 := by
      dsimp [q_seq]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single (cell k i) (fun a _ ha ↦ by simp [ha.symm]) (by simp)]; simp
    have herr2 : |∑ a : Fin M, (q_seq k a).1 * ‖⟪c a, z⟫_𝕜‖ ^ 2 -
        ∑ a : Fin M, (q a).1 * ‖⟪c a, z⟫_𝕜‖ ^ 2| ≤ τ := by
      rw [← Finset.sum_sub_distrib]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ a : Fin M, |(q_seq k a).1 * ‖⟪c a, z⟫_𝕜‖ ^ 2 - (q a).1 * ‖⟪c a, z⟫_𝕜‖ ^ 2|
          ≤ ∑ _a : Fin M, δ_q := Finset.sum_le_sum fun a _ ↦ by
            rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖⟪c a, z⟫_𝕜‖)]
            have hle : ‖⟪c a, z⟫_𝕜‖ ≤ 1 :=
              (norm_inner_le_norm _ _).trans_eq (by rw [hc_unit a, hz, one_mul])
            have hsq1 : ‖⟪c a, z⟫_𝕜‖ ^ 2 ≤ 1 := by
              nlinarith only [hle, norm_nonneg ⟪c a, z⟫_𝕜]
            exact (mul_le_mul (le_of_lt
              (hqk a (Finset.mem_univ a) : |(q_seq k a).1 - (q a).1| < δ_q)) hsq1
              (sq_nonneg _) hδ_q.le).trans_eq (mul_one _)
        _ = (M : ℝ) * δ_q := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ τ := by
            have h1 : δ_q ≤ τ / ((M : ℝ) + 1) := min_le_right _ _
            have h2 : (M : ℝ) * (τ / ((M : ℝ) + 1)) ≤ τ := by
              rw [mul_div_assoc', div_le_iff₀ (by positivity)]
              nlinarith only [hτ_pos]
            exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg M)).trans h2
    have hG_sum : ∑ a : Fin M, (q a).1 * ‖⟪c a, z⟫_𝕜‖ ^ 2 =
        ∑ a ∈ G, (q a).1 * ‖⟪c a, z⟫_𝕜‖ ^ 2 :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha ↦ by
        simp [le_antisymm (not_lt.mp (by simpa [G] using ha)) (q a).2.1]).symm
    rw [h1, hcell_sum] at herr1; rw [← hG_sum, ← h3τ]
    have := abs_sub_le_iff.mp herr1; have := abs_sub_le_iff.mp herr2
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  obtain ⟨w, hw_unit, hw_ne⟩ := exists_quotient_near_etf hn c (fun a ↦ (q a).1) (by positivity)
    hu_pos (by dsimp [γ]; ring) hγ_lt_u h2γ_d h4d_u hc_unit (fun a ↦ (q a).2.1) hq_sum1 G hG_ne
    (fun a ha ↦ le_antisymm (not_lt.mp (by simpa [G] using ha)) (q a).2.1) hdichot hframe_q
  exact ⟨w, hw_unit, fun j₁ j₂ hj ↦ (hw_ne j₁ j₂ hj).trans hγ_le_ε⟩

/-- Exact equality characterization for the absolute König–Tomczak-Jaegermann bound (`2 ≤ n`):
$\lambda_{\mathbb{K}}(n) = \delta_{\mathbb{K}}(n)$ if and only if a maximal ETF exists in
$\mathbb{K}^n$. -/
theorem maxProjectionConstant_eq_konigTomczakBound_iff (𝕜 : Type*) [RCLike 𝕜] {n : ℕ}
    (hn : 2 ≤ n) :
    maxProjectionConstant 𝕜 n = konigTomczakBound 𝕜 n ↔ ExistsMaximalETF 𝕜 n := by
  constructor
  · intro hmax
    let E := EuclideanSpace 𝕜 (Fin n)
    let d : ℕ := Matrix.gerzonBound 𝕜 n
    let φ : ℝ := Matrix.welchMaxCoherence 𝕜 n
    choose w_seq hw_unit hw_coh using fun m : ℕ ↦
      exists_approx_max_etf hn hmax (ε := 1 / ((m : ℝ) + 1)) (by positivity)
    let K : Set (Fin d → E) := Set.pi Set.univ fun _ ↦ Metric.closedBall (0 : E) 1
    have _ : ProperSpace E := FiniteDimensional.proper_rclike 𝕜 E
    have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦ ProperSpace.isCompact_closedBall 0 1
    obtain ⟨w, -, hw_cl⟩ := hK_comp.exists_clusterPt (f := Filter.map w_seq Filter.atTop)
      (Filter.le_principal_iff.mpr (Filter.eventually_map.mpr
        (Filter.Eventually.of_forall fun m j _ ↦ by
          rw [Metric.mem_closedBall, dist_zero_right, hw_unit m j])))
    have hunit_w (j : Fin d) : ‖w j‖ = 1 := by
      by_contra hne
      let δ₀ : ℝ := |‖w j‖ - 1| / 2
      have hδ₀ : 0 < δ₀ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) two_pos
      have hnh : {z : Fin d → E | |‖z j‖ - ‖w j‖| < δ₀} ∈ nhds w :=
        (isOpen_lt (((continuous_apply j).norm.sub continuous_const).abs)
          continuous_const).mem_nhds (by simp [hδ₀])
      obtain ⟨m, hm⟩ := (Filter.frequently_map.mp
        ((clusterPt_iff_frequently.mp hw_cl) _ hnh)).exists
      change |‖w_seq m j‖ - ‖w j‖| < δ₀ at hm
      rw [hw_unit m j, abs_sub_comm 1 ‖w j‖] at hm
      dsimp [δ₀] at hm; linarith [abs_nonneg (‖w j‖ - 1)]
    have hequi_w : ∀ j₁ j₂ : Fin d, j₁ ≠ j₂ → ‖⟪w j₁, w j₂⟫_𝕜‖ = φ := by
      intro j₁ j₂ hne; by_contra hc_ne
      let r : ℝ := |‖⟪w j₁, w j₂⟫_𝕜‖ - φ|
      have hr : 0 < r := abs_pos.mpr (sub_ne_zero.mpr hc_ne)
      obtain ⟨m₀, hm₀⟩ := exists_nat_gt (3 / r)
      have hnh : {z : Fin d → E | |‖⟪z j₁, z j₂⟫_𝕜‖ - ‖⟪w j₁, w j₂⟫_𝕜‖| < r / 3} ∈ nhds w :=
        (isOpen_lt ((((continuous_apply j₁).inner (continuous_apply j₂)).norm.sub
          continuous_const).abs) continuous_const).mem_nhds (by
            change |‖⟪w j₁, w j₂⟫_𝕜‖ - ‖⟪w j₁, w j₂⟫_𝕜‖| < r / 3
            rw [sub_self, abs_zero]; positivity)
      have hfreq : ∃ᶠ m in Filter.atTop,
          |‖⟪w_seq m j₁, w_seq m j₂⟫_𝕜‖ - ‖⟪w j₁, w j₂⟫_𝕜‖| < r / 3 :=
        Filter.frequently_map.mp ((clusterPt_iff_frequently.mp hw_cl) _ hnh)
      obtain ⟨m, hm_cl, hm_ge⟩ := (hfreq.and_eventually (Filter.eventually_ge_atTop m₀)).exists
      have hm_eps : 1 / ((m : ℝ) + 1) < r / 3 := by
        have hm0_real : 3 / r < (m : ℝ) + 1 := hm₀.trans (by exact_mod_cast Nat.lt_succ_of_le hm_ge)
        rw [div_lt_iff₀ hr] at hm0_real; rw [div_lt_div_iff₀ (by positivity) three_pos]; linarith
      have hc1 := hw_coh m j₁ j₂ hne
      have := abs_sub_lt_iff.mp hm_cl; have := abs_sub_le_iff.mp hc1
      have : r ≤ 2 * (r / 3) := by dsimp [r]; rw [abs_le]; constructor <;> linarith
      linarith
    exact existsMaximalETF_iff.mpr ⟨w, isMaximalETF_of_unit_equiangular hn
      (Matrix.welchMaxCoherence_pos 𝕜 n).le (Matrix.welchMaxCoherence_lt_one 𝕜 (by omega))
      hunit_w hequi_w⟩
  · intro hex
    let d : ℕ := Matrix.gerzonBound 𝕜 n
    have hnd : n ≤ d := Matrix.self_le_gerzonBound 𝕜 n
    have hrel := (maxRelProjectionConstant_eq_konigTomczakBound_iff_ge_gerzonBound 𝕜 hex hn
      hnd).mpr le_rfl
    exact le_antisymm (maxProjectionConstant_le_konigTomczakBound 𝕜 n)
      (hrel ▸ maxRelProjectionConstant_le_maxProjectionConstant 𝕜 hnd)

/-- **Remark 2.1 (`\label{remprojconst}`, uniform-weight divisibility characterization)**:
assuming `ExistsMaximalETF 𝕜 n` (`2 ≤ n`, `1 ≤ N`), the quasimaximal relative projection constant
$\mu_{\mathbb{K}}(n, N)$ equals the maximal absolute projection constant $\lambda_{\mathbb{K}}(n)$
if and only if $d_{\mathbb{K}}(n) \mid N$. -/
theorem quasimaxRelProjectionConstant_eq_maxProjectionConstant_iff {𝕜 : Type*} [RCLike 𝕜]
    {n N : ℕ} (hex : ExistsMaximalETF 𝕜 n) (hn : 2 ≤ n) (hN : 1 ≤ N) :
    quasimaxRelProjectionConstant 𝕜 n N = maxProjectionConstant 𝕜 n ↔
      Matrix.gerzonBound 𝕜 n ∣ N := by
  rw [(maxProjectionConstant_eq_konigTomczakBound_iff 𝕜 hn).mpr hex]
  exact quasimaxRelProjectionConstant_eq_konigTomczakBound_iff hex hn hN

end AbsoluteEquality

end Papers.arxiv_2505_24526
