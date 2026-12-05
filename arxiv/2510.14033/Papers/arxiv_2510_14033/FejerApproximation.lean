module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iryna Dubovets'ka, Mykhailo Moklyachuk,
   "Minimax Estimation Problem for Periodically Correlated Stochastic Processes",
   arXiv:2510.14033, https://arxiv.org/abs/2510.14033. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14033.CaratheodoryNehari

/-!
# Fejér Cesàro Averaging and Uniform Circle Approximation

This module completes the vector-valued finite-degree Carathéodory–Fejér / Nehari approximation
used in the proof of Theorem 3.1 (lines 218–226 and 258–263 of Dubovets'ka and Moklyachuk,
`arXiv:2510.14033`): combining the contractive Hankel extension `exists_iterated_hankel_extension`
with Fejér Cesàro averaging on the unit circle yields causal negative-frequency trigonometric
polynomials $C(e^{i\lambda}) = \sum_{m=1}^{M} \vec{c}_m e^{-i m \lambda}$ achieving
$$\sup_{\lambda \in \mathbb{R}} \|A_N(e^{i\lambda}) - C(e^{i\lambda})\|_{\ell_2}^2
  \le \|Q_N\| + \varepsilon = \nu_N^2 + \varepsilon.$$

## Main declarations

- `Papers.arxiv_2510_14033.exists_negTrigPoly_sup_norm_sq_le`: uniform circle approximation
  $\|A_N(e^{i\theta}) - C(e^{i\theta})\|^2 \le \|Q_N\| + \varepsilon$.

## Source correspondence

Corresponds to `New-ArXiv-MinimaxEstimation.tex`
(`arXiv:2510.14033`), Section 3, Theorem 3.1 upper bound (lines 209 and 218–226, equation `(8)`).
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate ENNReal NNReal
open ContinuousLinearMap Filter Topology

namespace Papers.arxiv_2510_14033

section CircleApproximation

/-- Fejér Cesàro averaging bound: if `b : Fin (N + K + 1) → SeqL2` extends
`a_0, ..., a_N` (`b (K + j) = a j`) and `‖hankelOp (N + K) b‖ ≤ R`, then for every `θ : ℝ`
the Fejér-tapered combination of `a` and causal negative harmonics is bounded by `R`. -/
private lemma fejer_hankel_circle_bound_neg (N K : ℕ) (a : ℕ → SeqL2)
    (b : Fin (N + K + 1) → SeqL2)
    (hb_ext : ∀ j : Fin (N + 1), b ⟨K + j.1, by omega⟩ = a j.1)
    {R : ℝ} (hR0 : 0 ≤ R) (hb_norm : ‖hankelOp (N + K) b‖ ≤ R) (θ : ℝ) :
    ‖(∑ j : Fin (N + 1),
        (((K + 1 + j.1 : ℝ) / (N + K + 1 : ℝ)) : ℂ) •
          (circlePhase (-(j.1 : ℝ) * θ) • a j.1)) +
      (∑ m : Fin K,
        (((K - m.1 : ℝ) / (N + K + 1 : ℝ)) : ℂ) •
          (circlePhase (((m.1 + 1 : ℕ) : ℝ) * θ) • b ⟨K - (m.1 + 1), by omega⟩))‖ ≤ R := by
  let L : ℕ := N + K
  let c_norm : ℝ := (Real.sqrt ((L : ℝ) + 1))⁻¹
  have hL_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  let x : FinScalar L := WithLp.toLp 2 fun q : Fin (L + 1) ↦
    (c_norm : ℂ) * circlePhase (-(q.1 : ℝ) * θ)
  have hx_norm : ‖x‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, PiLp.norm_sq_eq_of_L2]
    simp only [x, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), norm_circlePhase, mul_one,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, c_norm, inv_pow,
      Real.sq_sqrt hL_pos.le]
    push_cast
    field_simp [hL_pos.ne']
  have hHx : ‖hankelOp L b x‖ ≤ R := by
    calc
      ‖hankelOp L b x‖ ≤ ‖hankelOp L b‖ * ‖x‖ := le_opNorm _ _
      _ ≤ R * 1 := by rw [hx_norm]; gcongr
      _ = R := mul_one R
  let v : Fin (L + 1) → SeqL2 := fun r ↦
    circlePhase ((r.1 : ℝ) * θ) • ((hankelOp L b x).ofLp (Fin.rev r))
  have hv_sq : ∑ r : Fin (L + 1), ‖v r‖ ^ 2 ≤ R ^ 2 := by
    have heq : ∑ r : Fin (L + 1), ‖v r‖ ^ 2 = ‖hankelOp L b x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [v, norm_smul, norm_circlePhase, one_mul]
      exact Equiv.sum_comp (finRevEquiv L) (fun p ↦ ‖(hankelOp L b x).ofLp p‖ ^ 2)
    rw [heq]
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hR0]
      exact hHx)
  have hcs_sum : ‖∑ r : Fin (L + 1), v r‖ ^ 2 ≤ ((L : ℝ) + 1) * R ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin (L + 1) ↦ (1 : ℝ))
      (fun r ↦ ‖v r‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at hcs
    push_cast at hcs
    calc
      ‖∑ r : Fin (L + 1), v r‖ ^ 2 ≤ (∑ r : Fin (L + 1), ‖v r‖) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _),
            abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
          exact norm_sum_le _ _)
      _ ≤ ((L : ℝ) + 1) * (∑ r : Fin (L + 1), ‖v r‖ ^ 2) := hcs
      _ ≤ ((L : ℝ) + 1) * R ^ 2 := by gcongr
  have hsum_v :
      ∑ r : Fin (L + 1), v r =
        (c_norm : ℂ) •
          ∑ d : Fin (L + 1),
            (((L + 1 - d.1 : ℕ) : ℝ) : ℂ) •
              (circlePhase ((d.1 : ℝ) * θ) • b ⟨L - d.1, by omega⟩) := by
    have hterm (r : Fin (L + 1)) :
        v r = (c_norm : ℂ) •
          ∑ q : Fin (L + 1), if h : q.1 ≤ r.1 then
            circlePhase (((r.1 - q.1 : ℕ) : ℝ) * θ) • b ⟨L - (r.1 - q.1), by omega⟩ else 0 := by
      simp only [v, hankelOp_apply, x, Finset.smul_sum, smul_dite, smul_zero]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hqr : q.1 ≤ r.1
      · have h1 : (Fin.rev r).1 + q.1 ≤ L := by simp only [Fin.val_rev]; omega
        rw [dite_eq_left h1, dite_eq_left hqr, circlePhase_nat_sub hqr θ]
        have hidx : (⟨(Fin.rev r).1 + q.1, Nat.lt_succ_of_le h1⟩ : Fin (L + 1)) =
            ⟨L - (r.1 - q.1), by omega⟩ := by
          ext; simp only [Fin.val_rev]; omega
        rw [hidx, smul_smul, smul_smul]
        congr 1
        ring
      · have h1 : ¬ (Fin.rev r).1 + q.1 ≤ L := by simp only [Fin.val_rev]; omega
        rw [dite_eq_right h1, dite_eq_right hqr]
    simp_rw [hterm, ← Finset.smul_sum]
    congr 1
    let S_pair : Finset (Fin (L + 1) × Fin (L + 1)) :=
      Finset.univ.filter (fun rq : Fin (L + 1) × Fin (L + 1) ↦ rq.2.1 ≤ rq.1.1)
    have hpair_sum :
        (∑ r : Fin (L + 1), ∑ q : Fin (L + 1), if h : q.1 ≤ r.1 then
          circlePhase (((r.1 - q.1 : ℕ) : ℝ) * θ) • b ⟨L - (r.1 - q.1), by omega⟩ else 0) =
        ∑ rq ∈ S_pair,
          circlePhase (((rq.1.1 - rq.2.1 : ℕ) : ℝ) * θ) • b ⟨L - (rq.1.1 - rq.2.1), by omega⟩ := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij_ne_zero (fun rq _ _ ↦ rq)
        (fun rq _ hne ↦ by
          simp only [S_pair, Finset.mem_filter, Finset.mem_univ, true_and]
          by_contra hnot
          exact hne (dite_eq_right hnot))
        (fun _ _ _ _ _ _ h ↦ h)
        (fun rq hrq hne_g ↦ by
          simp only [S_pair, Finset.mem_filter, Finset.mem_univ, true_and] at hrq
          refine ⟨rq, Finset.mem_univ _, ?_, rfl⟩
          rw [dite_eq_left hrq]
          exact hne_g)
        (fun rq _ hne ↦ by
          have hqr : rq.2.1 ≤ rq.1.1 := by
            by_contra hnot
            exact hne (dite_eq_right hnot)
          exact dite_eq_left hqr)
    rw [hpair_sum]
    let f_diff : Fin (L + 1) × Fin (L + 1) → Fin (L + 1) :=
      fun rq ↦ ⟨rq.1.1 - rq.2.1, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := f_diff) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hconst :
        (∑ rq ∈ S_pair.filter (fun rq ↦ f_diff rq = d),
          circlePhase (((rq.1.1 - rq.2.1 : ℕ) : ℝ) * θ) • b ⟨L - (rq.1.1 - rq.2.1), by omega⟩) =
        ∑ _ ∈ S_pair.filter (fun rq ↦ f_diff rq = d),
          circlePhase ((d.1 : ℝ) * θ) • b ⟨L - d.1, by omega⟩ := by
      refine Finset.sum_congr rfl fun rq hrq ↦ ?_
      have hd_eq : rq.1.1 - rq.2.1 = d.1 :=
        congrArg Fin.val (Finset.mem_filter.mp hrq).2
      have hidx : (⟨L - (rq.1.1 - rq.2.1), by omega⟩ : Fin (L + 1)) = ⟨L - d.1, by omega⟩ := by
        ext; dsimp; omega
      have h1 : circlePhase (((rq.1.1 - rq.2.1 : ℕ) : ℝ) * θ) = circlePhase ((d.1 : ℝ) * θ) := by
        rw [hd_eq]
      have h2 : b ⟨L - (rq.1.1 - rq.2.1), by omega⟩ = b ⟨L - d.1, by omega⟩ :=
        congrArg b hidx
      rw [h1, h2]
    rw [hconst, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
    congr 1
    have hcard : (S_pair.filter (fun rq ↦ f_diff rq = d)).card = L + 1 - d.1 := by
      rw [← Finset.card_range (L + 1 - d.1)]
      refine Finset.card_bij
        (s := S_pair.filter (fun rq ↦ f_diff rq = d))
        (t := Finset.range (L + 1 - d.1))
        (fun rq _ ↦ rq.2.1)
        (fun rq hrq ↦ by
          have h1 := Finset.mem_filter.mp hrq
          have h2 := (Finset.mem_filter.mp h1.1).2
          have h3 : rq.1.1 - rq.2.1 = d.1 := congrArg Fin.val h1.2
          exact Finset.mem_range.mpr (by omega))
        (fun rq₁ hrq₁ rq₂ hrq₂ h ↦ by
          have h1 := Finset.mem_filter.mp hrq₁
          have h2 := Finset.mem_filter.mp hrq₂
          have h1_le := (Finset.mem_filter.mp h1.1).2
          have h2_le := (Finset.mem_filter.mp h2.1).2
          have h1_eq : rq₁.1.1 - rq₁.2.1 = d.1 := congrArg Fin.val h1.2
          have h2_eq : rq₂.1.1 - rq₂.2.1 = d.1 := congrArg Fin.val h2.2
          ext <;> omega)
        (fun q hq ↦ by
          rw [Finset.mem_range] at hq
          refine ⟨(⟨q + d.1, by omega⟩, ⟨q, by omega⟩), ?_, rfl⟩
          simp only [S_pair, f_diff, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by omega, ?_⟩
          ext; dsimp; omega)
    rw [hcard, Complex.ofReal_natCast]
  have hscaled_sq :
      ‖((c_norm : ℂ) ^ 2) •
        ∑ d : Fin (L + 1),
          (((L + 1 - d.1 : ℕ) : ℝ) : ℂ) •
            (circlePhase ((d.1 : ℝ) * θ) • b ⟨L - d.1, by omega⟩)‖ ≤ R := by
    rw [← sq_le_sq₀ (norm_nonneg _) hR0]
    have hsmul :
        ((c_norm : ℂ) ^ 2) •
          ∑ d : Fin (L + 1),
            (((L + 1 - d.1 : ℕ) : ℝ) : ℂ) •
              (circlePhase ((d.1 : ℝ) * θ) • b ⟨L - d.1, by omega⟩) =
          (c_norm : ℂ) • ∑ r : Fin (L + 1), v r := by
      rw [hsum_v, smul_smul, sq]
    rw [hsmul, norm_smul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    simp only [inv_pow, Real.sq_sqrt hL_pos.le]
    calc
      ((L : ℝ) + 1)⁻¹ * ‖∑ r : Fin (L + 1), v r‖ ^ 2
        ≤ ((L : ℝ) + 1)⁻¹ * (((L : ℝ) + 1) * R ^ 2) := by gcongr
      _ = R ^ 2 := by field_simp [hL_pos.ne']
  have hsplit :
      (∑ d : Fin (L + 1),
        (((L + 1 - d.1 : ℕ) : ℝ) : ℂ) •
          (circlePhase ((d.1 : ℝ) * θ) • b ⟨L - d.1, by omega⟩)) =
      circlePhase ((N : ℝ) * θ) •
        ((∑ j : Fin (N + 1),
            (((K + 1 + j.1 : ℕ) : ℝ) : ℂ) • (circlePhase (-(j.1 : ℝ) * θ) • a j.1)) +
          (∑ m : Fin K,
            (((K - m.1 : ℕ) : ℝ) : ℂ) •
              (circlePhase (((m.1 + 1 : ℕ) : ℝ) * θ) • b ⟨K - (m.1 + 1), by omega⟩))) := by
    have hsum_add := Fin.sum_univ_add (fun d : Fin (N + 1 + K) ↦
      (((L + 1 - d.1 : ℕ) : ℝ) : ℂ) •
        (circlePhase ((d.1 : ℝ) * θ) • b ⟨L - d.1, by omega⟩))
    have hL_eq : L + 1 = N + 1 + K := by dsimp [L]; omega
    have hreidx :
        (∑ d : Fin (L + 1),
          (((L + 1 - d.1 : ℕ) : ℝ) : ℂ) •
            (circlePhase ((d.1 : ℝ) * θ) • b ⟨L - d.1, by omega⟩)) =
        ∑ d : Fin (N + 1 + K),
          (((L + 1 - d.1 : ℕ) : ℝ) : ℂ) •
            (circlePhase ((d.1 : ℝ) * θ) • b ⟨L - d.1, by omega⟩) := by
      refine Finset.sum_bij (fun d _ ↦ ⟨d.1, by omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (fun x : Fin (N + 1 + K) ↦ x.1) h))
        (fun d _ ↦ ⟨⟨d.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hreidx, hsum_add, smul_add]
    congr 1
    · rw [← Equiv.sum_comp (finRevEquiv N), Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hd : (Fin.castAdd K (finRevEquiv N j)).1 = N - j.1 := by simp [finRevEquiv_def]
      have hidx : (⟨L - (N - j.1), by omega⟩ : Fin (N + K + 1)) = ⟨K + j.1, by omega⟩ := by
        ext; dsimp [L]; omega
      have hlen : L + 1 - (N - j.1) = K + 1 + j.1 := by dsimp [L]; omega
      simp only [hd, hidx, hb_ext j, hlen]
      rw [circlePhase_nat_sub (Nat.le_of_lt_succ j.2) θ, smul_smul, smul_smul, smul_smul]
      congr 1
      ring
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hd : (Fin.natAdd (N + 1) m).1 = N + (m.1 + 1) := by
        simp only [Fin.natAdd]; omega
      have hidx : (⟨L - (N + (m.1 + 1)), by omega⟩ : Fin (N + K + 1)) =
          ⟨K - (m.1 + 1), by omega⟩ := by
        ext; dsimp [L]; omega
      have hlen : L + 1 - (N + (m.1 + 1)) = K - m.1 := by dsimp [L]; omega
      simp only [hd, hidx, hlen]
      have hphase : circlePhase (((N + (m.1 + 1) : ℕ) : ℝ) * θ) =
          circlePhase ((N : ℝ) * θ) * circlePhase (((m.1 + 1 : ℕ) : ℝ) * θ) := by
        rw [← circlePhase_add]
        congr 1
        push_cast
        ring
      rw [hphase, smul_smul, smul_smul, smul_smul]
      congr 1
      ring
  rw [hsplit, smul_comm, norm_smul, norm_circlePhase, one_mul] at hscaled_sq
  have hcoeff :
      ((c_norm : ℂ) ^ 2) •
        ((∑ j : Fin (N + 1),
            (((K + 1 + j.1 : ℕ) : ℝ) : ℂ) • (circlePhase (-(j.1 : ℝ) * θ) • a j.1)) +
          (∑ m : Fin K,
            (((K - m.1 : ℕ) : ℝ) : ℂ) •
              (circlePhase (((m.1 + 1 : ℕ) : ℝ) * θ) • b ⟨K - (m.1 + 1), by omega⟩))) =
      (∑ j : Fin (N + 1),
          (((K + 1 + j.1 : ℝ) / (N + K + 1 : ℝ)) : ℂ) •
            (circlePhase (-(j.1 : ℝ) * θ) • a j.1)) +
        (∑ m : Fin K,
          (((K - m.1 : ℝ) / (N + K + 1 : ℝ)) : ℂ) •
            (circlePhase (((m.1 + 1 : ℕ) : ℝ) * θ) • b ⟨K - (m.1 + 1), by omega⟩)) := by
    have hc2 : ((c_norm : ℂ) ^ 2) = (((N + K + 1 : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow]
      dsimp only [c_norm]
      rw [inv_pow, Real.sq_sqrt hL_pos.le]
      dsimp only [L]
      push_cast
      ring_nf
    rw [hc2, smul_add, Finset.smul_sum, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, ← Complex.ofReal_mul]
      congr 2
      push_cast
      ring
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [smul_smul, ← Complex.ofReal_mul]
      congr 2
      push_cast
      have hm : m.1 ≤ K := Nat.le_of_lt m.2
      rw [Nat.cast_sub hm]
      ring
  rwa [hcoeff] at hscaled_sq

private lemma fejer_hankel_circle_bound (N K : ℕ) (a : ℕ → SeqL2)
    (b : Fin (N + K + 1) → SeqL2)
    (hb_ext : ∀ j : Fin (N + 1), b ⟨K + j.1, by omega⟩ = a j.1)
    {R : ℝ} (hR0 : 0 ≤ R) (hb_norm : ‖hankelOp (N + K) b‖ ≤ R) (θ : ℝ) :
    ‖(∑ j : Fin (N + 1),
        (((K + 1 + j.1 : ℝ) / (N + K + 1 : ℝ)) : ℂ) •
          (circlePhase ((j.1 : ℝ) * θ) • a j.1)) +
      (∑ m : Fin K,
        (((K - m.1 : ℝ) / (N + K + 1 : ℝ)) : ℂ) •
          (circlePhase (-((m.1 + 1 : ℕ) : ℝ) * θ) • b ⟨K - (m.1 + 1), by omega⟩))‖ ≤ R := by
  have h := fejer_hankel_circle_bound_neg N K a b hb_ext hR0 hb_norm (-θ)
  have heq1 :
      (∑ j : Fin (N + 1),
        (((K + 1 + j.1 : ℝ) / (N + K + 1 : ℝ)) : ℂ) •
          (circlePhase (-(j.1 : ℝ) * -θ) • a j.1)) =
      ∑ j : Fin (N + 1),
        (((K + 1 + j.1 : ℝ) / (N + K + 1 : ℝ)) : ℂ) •
          (circlePhase ((j.1 : ℝ) * θ) • a j.1) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 3
    ring
  have heq2 :
      (∑ m : Fin K,
        (((K - m.1 : ℝ) / (N + K + 1 : ℝ)) : ℂ) •
          (circlePhase (((m.1 + 1 : ℕ) : ℝ) * -θ) • b ⟨K - (m.1 + 1), by omega⟩)) =
      ∑ m : Fin K,
        (((K - m.1 : ℝ) / (N + K + 1 : ℝ)) : ℂ) •
          (circlePhase (-((m.1 + 1 : ℕ) : ℝ) * θ) • b ⟨K - (m.1 + 1), by omega⟩) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 3
    ring
  rwa [heq1, heq2] at h

private lemma hankelOp_smul (M : ℕ) (c : ℂ) (b : Fin (M + 1) → SeqL2) :
    hankelOp M (fun i ↦ c • b i) = c • hankelOp M b := by
  refine ContinuousLinearMap.ext fun x ↦ PiLp.ext fun p ↦ ?_
  simp only [hankelOp_apply, smul_apply, WithLp.ofLp_smul, Pi.smul_apply,
    Finset.smul_sum, smul_dite, smul_zero]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  split_ifs with h
  · rw [smul_comm]
  · rfl

/-- Vector-valued finite-degree Carathéodory–Fejér / Nehari approximation (lines 218–226,
equation `(8)`): for any $\vec{a}_0, \dots, \vec{a}_N \in \ell_2(\mathbb{N})$ and $\varepsilon > 0$,
there exists a finite causal negative-frequency trigonometric polynomial
$C(e^{i\lambda}) = \sum_{m=1}^M \vec{c}_m e^{-i m \lambda}$ such that
$$\sup_{\lambda \in \mathbb{R}} \|A_N(e^{i\lambda}) - C(e^{i\lambda})\|_{\ell_2}^2
  \le \|Q_N\| + \varepsilon.$$ -/
theorem exists_negTrigPoly_sup_norm_sq_le (N : ℕ) (a : ℕ → SeqL2) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (c : Fin M → SeqL2), ∀ θ : ℝ,
      ‖finTrigPoly N a θ - negTrigPoly M c θ‖ ^ 2 ≤ ‖finKernelOp N a‖ + ε := by
  let ν : ℝ := ‖finShiftOp N a‖
  have hν0 : 0 ≤ ν := norm_nonneg _
  have hQ_norm : ‖finKernelOp N a‖ = ν ^ 2 := (norm_finShiftOp_sq N a).symm
  let S_a : ℝ := ∑ j : Fin (N + 1), ‖a j.1‖
  have hSa0 : 0 ≤ S_a := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  obtain ⟨δ, hδ0, hδ_sq⟩ : ∃ δ : ℝ, 0 < δ ∧ (ν + δ) ^ 2 ≤ ν ^ 2 + ε := by
    let δ : ℝ := min 1 (ε / (2 * ν + 2))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
    have hδ_le2 : δ ≤ ε / (2 * ν + 2) := min_le_right _ _
    refine ⟨δ, hδ_pos, ?_⟩
    have h1 : δ * (2 * ν + 2) ≤ ε := (le_div_iff₀ (by linarith)).mp hδ_le2
    dsimp only [δ] at hδ_pos ⊢
    nlinarith [min_le_left (1 : ℝ) (ε / (2 * ν + 2))]
  let R : ℝ := ν + δ / 2
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  obtain ⟨K, hK⟩ := exists_nat_gt ((N : ℝ) * S_a / (δ / 2))
  let r₀ : ℝ := ν / R
  have hr₀_nonneg : 0 ≤ r₀ := div_nonneg hν0 hR_pos.le
  have hr₀_lt1 : r₀ < 1 := (div_lt_one hR_pos).mpr (by dsimp only [R]; linarith)
  let ρ : ℝ := max (1 / 2) (1 - (1 - r₀) / ((K : ℝ) + 2))
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hρ1 : ρ < 1 := by
    refine max_lt (by norm_num) ?_
    have hnum : 0 < (1 - r₀) / ((K : ℝ) + 2) := div_pos (by linarith) (by positivity)
    linarith
  have hr₀_le_pow : r₀ ≤ ρ ^ (K + 1) := by
    have hge : 1 - (1 - r₀) / ((K : ℝ) + 2) ≤ ρ := le_max_right _ _
    have hfrac_le : (1 - r₀) / ((K : ℝ) + 2) ≤ 1 :=
      div_le_one_of_le₀ (by linarith) (by positivity)
    have hbern := one_add_mul_le_pow (a := -((1 - r₀) / ((K : ℝ) + 2))) (by linarith) (K + 1)
    have hpow_mono : (1 + -((1 - r₀) / ((K : ℝ) + 2))) ^ (K + 1) ≤ ρ ^ (K + 1) :=
      pow_le_pow_left₀ (by linarith) hge (K + 1)
    have hlin : r₀ ≤ 1 + ((K + 1 : ℕ) : ℝ) * -((1 - r₀) / ((K : ℝ) + 2)) := by
      have hK2 : (0 : ℝ) < (K : ℝ) + 2 := by positivity
      rw [le_iff_exists_nonneg_add]
      refine ⟨(1 - r₀) / ((K : ℝ) + 2), div_nonneg (by linarith) hK2.le, ?_⟩
      push_cast
      field_simp [hK2.ne']
      ring
    linarith
  let b₀ : Fin (N + 1) → SeqL2 := fun j ↦ ((R⁻¹ : ℝ) : ℂ) • a j.1
  have hb₀_norm : ‖hankelOp N b₀‖ ≤ ρ ^ (K + 1) := by
    have hsmul : hankelOp N b₀ = ((R⁻¹ : ℝ) : ℂ) • finShiftOp N a := by
      rw [← hankelOp_eq_finShiftOp, ← hankelOp_smul]
    rw [hsmul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
    calc
      R⁻¹ * ‖finShiftOp N a‖ = r₀ := by
        dsimp only [r₀, ν]
        ring
      _ ≤ ρ ^ (K + 1) := hr₀_le_pow
  obtain ⟨b, hb_ext, hb_norm⟩ := exists_iterated_hankel_extension N K b₀ hρ0 hρ1 hb₀_norm
  let b_scaled : Fin (N + K + 1) → SeqL2 := fun i ↦ (R : ℂ) • b i
  have hb_scaled_ext : ∀ j : Fin (N + 1), b_scaled ⟨K + j.1, by omega⟩ = a j.1 := by
    intro j
    simp only [b_scaled, hb_ext j, b₀, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hR_pos.ne', Complex.ofReal_one, one_smul]
  have hb_scaled_norm : ‖hankelOp (N + K) b_scaled‖ ≤ R := by
    have hsmul : hankelOp (N + K) b_scaled = (R : ℂ) • hankelOp (N + K) b :=
      hankelOp_smul (N + K) (R : ℂ) b
    rw [hsmul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
    nlinarith [norm_nonneg (hankelOp (N + K) b)]
  refine ⟨K, fun m ↦ -(((K - m.1 : ℝ) / (N + K + 1 : ℝ)) : ℂ) •
    b_scaled ⟨K - (m.1 + 1), by omega⟩, fun θ ↦ ?_⟩
  rw [hQ_norm]
  refine le_trans ?_ hδ_sq
  rw [sq_le_sq₀ (norm_nonneg _) (by positivity)]
  have hfejer := fejer_hankel_circle_bound N K a b_scaled hb_scaled_ext hR_pos.le hb_scaled_norm θ
  have hdiff :
      finTrigPoly N a θ -
        negTrigPoly K (fun m ↦ -(((K - m.1 : ℝ) / (N + K + 1 : ℝ)) : ℂ) •
          b_scaled ⟨K - (m.1 + 1), by omega⟩) θ =
      ((∑ j : Fin (N + 1),
          (((K + 1 + j.1 : ℝ) / (N + K + 1 : ℝ)) : ℂ) •
            (circlePhase ((j.1 : ℝ) * θ) • a j.1)) +
        (∑ m : Fin K,
          (((K - m.1 : ℝ) / (N + K + 1 : ℝ)) : ℂ) •
            (circlePhase (-((m.1 + 1 : ℕ) : ℝ) * θ) •
              b_scaled ⟨K - (m.1 + 1), by omega⟩))) +
      (∑ j : Fin (N + 1),
        (((N - j.1 : ℝ) / (N + K + 1 : ℝ)) : ℂ) •
          (circlePhase ((j.1 : ℝ) * θ) • a j.1)) := by
    simp only [finTrigPoly_def, negTrigPoly_def, neg_smul, smul_neg, Finset.sum_neg_distrib]
    rw [sub_neg_eq_add]
    have hsum_j :
        (∑ j : Fin (N + 1), circlePhase ((j.1 : ℝ) * θ) • a j.1) =
        (∑ j : Fin (N + 1),
          (((K + 1 + j.1 : ℝ) / (N + K + 1 : ℝ)) : ℂ) •
            (circlePhase ((j.1 : ℝ) * θ) • a j.1)) +
        (∑ j : Fin (N + 1),
          (((N - j.1 : ℝ) / (N + K + 1 : ℝ)) : ℂ) •
            (circlePhase ((j.1 : ℝ) * θ) • a j.1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← add_smul]
      have hden : (N : ℝ) + (K : ℝ) + 1 ≠ 0 := by positivity
      have hone :
          (((K + 1 + j.1 : ℝ) / (N + K + 1 : ℝ) : ℂ) +
            ((N - j.1 : ℝ) / (N + K + 1 : ℝ) : ℂ)) = 1 := by
        have hr : ((K + 1 + j.1 : ℝ) / (N + K + 1 : ℝ) +
            (N - j.1 : ℝ) / (N + K + 1 : ℝ)) = 1 := by
          field_simp [hden]
          ring
        exact_mod_cast hr
      rw [hone, one_smul]
    rw [hsum_j, add_right_comm]
    congr 2
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [smul_comm]
  have htail_bound :
      ‖∑ j : Fin (N + 1),
        (((N - j.1 : ℝ) / (N + K + 1 : ℝ)) : ℂ) •
          (circlePhase ((j.1 : ℝ) * θ) • a j.1)‖ ≤ δ / 2 := by
    have hden : (0 : ℝ) < (N : ℝ) + (K : ℝ) + 1 := by positivity
    calc
      ‖∑ j : Fin (N + 1),
          (((N - j.1 : ℝ) / (N + K + 1 : ℝ)) : ℂ) •
            (circlePhase ((j.1 : ℝ) * θ) • a j.1)‖
        ≤ ∑ j : Fin (N + 1),
            ‖(((N - j.1 : ℝ) / (N + K + 1 : ℝ)) : ℂ) •
              (circlePhase ((j.1 : ℝ) * θ) • a j.1)‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin (N + 1), ((N : ℝ) / ((N : ℝ) + (K : ℝ) + 1)) * ‖a j.1‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hj : (j.1 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ j.2)
            rw [norm_smul, norm_smul, norm_circlePhase, one_mul, ← Complex.ofReal_div,
              Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) hden.le)]
            gcongr
            linarith [Nat.cast_nonneg (α := ℝ) j.1]
      _ = ((N : ℝ) * S_a) / ((N : ℝ) + (K : ℝ) + 1) := by
            rw [← Finset.mul_sum]
            dsimp only [S_a]
            ring
      _ ≤ δ / 2 := by
            rw [div_le_iff₀ hden]
            have hK' : (N : ℝ) * S_a ≤ (K : ℝ) * (δ / 2) :=
              ((div_lt_iff₀ (by positivity)).mp hK).le
            nlinarith [Nat.cast_nonneg (α := ℝ) N]
  rw [hdiff]
  calc
    ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ R + δ / 2 := add_le_add hfejer htail_bound
    _ = ν + δ := by dsimp [R]; ring

end CircleApproximation

end Papers.arxiv_2510_14033
