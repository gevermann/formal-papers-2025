module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Godrèche, Jean-Marc Luck, "The first
   positive position of a lattice random walk", arXiv:2510.17329 (v1),
   https://arxiv.org/abs/2510.17329, DOI: https://doi.org/10.1088/1742-5468/ae2ed2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17329.Defs
public import Papers.arxiv_2510_17329.Factorization
public import Papers.arxiv_2510_17329.Enhancement
public import Papers.arxiv_2510_17329.WienerHopf
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Existence and Uniqueness of the Homogeneous Wiener--Hopf Solution

Formalizes the existence and uniqueness of solutions to the homogeneous Wiener--Hopf equation
`G_k = ∑_{j ≥ 0} ρ_{k - j} G_j` normalized by `G_0 = 1` (Section 2.3 and Appendix `\ref{app1}` of
`paper.tex`, `arXiv:2510.17329v1`).

## Main declarations

* `Papers.«arxiv-2510.17329».homWienerHopfSeq_isHomWienerHopfSol`: the explicit sequence
  `homWienerHopfSeq rf` solves the homogeneous Wiener--Hopf equation (`\ref{homo}`).
* `Papers.«arxiv-2510.17329».existsUnique_isHomWienerHopfSol`: uniqueness of solutions to the
  homogeneous Wiener--Hopf equation (`\ref{homo}`, Appendix `\ref{app1}`).

## Source correspondence

* `paper.tex` (`arXiv:2510.17329v1`), Section `\ref{key}`,
  Subsection 2.3 (`\ref{homo}`), and Appendix `\ref{app1}`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2510_17329

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter

public section

private lemma eval_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (z : ℂ) :
    (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private noncomputable def weightPoly (K : ℕ) (w : ℤ → ℝ) : Polynomial ℂ :=
  Polynomial.X ^ K -
    ∑ m ∈ Finset.range (2 * K + 1), Polynomial.C (w ((m : ℤ) - K) : ℂ) * Polynomial.X ^ m

private lemma weightPoly_eval_eq {K : ℕ} {w : ℤ → ℝ} (z : ℂ) :
    (weightPoly K w).eval z =
      z ^ K - ∑ m ∈ Finset.range (2 * K + 1), (w ((m : ℤ) - K) : ℂ) * z ^ m := by
  rw [weightPoly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    eval_finset_sum_poly]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp

private lemma weightPoly_charPoly_eq (K : ℕ) (ρ : ℤ → ℝ) :
    weightPoly K ρ = (charPoly K ρ).map (algebraMap ℝ ℂ) := by
  ext m
  rw [weightPoly, charPoly_def, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_sum]
  simp

private lemma halfLineConv_finite {K : ℕ} {w : ℤ → ℝ}
    (hsupp : ∀ m : ℤ, (K : ℤ) < |m| → w m = 0) (G : ℕ → ℝ) (k : ℕ) :
    (∑' j : ℕ, w ((k : ℤ) - (j : ℤ)) * G j) =
      ∑ m ∈ Finset.Icc (-(K : ℤ)) K,
        if m ≤ (k : ℤ) then w m * G ((k : ℤ) - m).toNat else 0 := by
  let sj : Finset ℕ :=
    (Finset.range (k + K + 1)).filter fun j : ℕ ↦ (k : ℤ) - (j : ℤ) ≤ (K : ℤ)
  have hfin : (∑' j : ℕ, w ((k : ℤ) - (j : ℤ)) * G j) =
      ∑ j ∈ sj, w ((k : ℤ) - (j : ℤ)) * G j := by
    refine tsum_eq_sum fun j hj ↦ ?_
    simp only [sj, Finset.mem_filter, Finset.mem_range, not_and_or, not_lt, not_le] at hj
    have habs : (K : ℤ) < |(k : ℤ) - (j : ℤ)| := by
      rcases hj with h1 | h2
      · rw [abs_of_neg (by omega)]; omega
      · exact lt_abs.mpr (Or.inl h2)
    simp [hsupp _ habs]
  rw [hfin, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun j : ℕ ↦ (k : ℤ) - (j : ℤ))
    (fun m : ℤ ↦ ((k : ℤ) - m).toNat) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [sj, Finset.mem_filter, Finset.mem_range] at hj
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, hj.2⟩, ?_⟩ <;> omega
  · intro m hm
    simp only [sj, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hm ⊢
    have htoNat : (((k : ℤ) - m).toNat : ℤ) = (k : ℤ) - m :=
      Int.toNat_of_nonneg (sub_nonneg.mpr hm.2)
    constructor <;> omega
  · intro j _; omega
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    have htoNat : (((k : ℤ) - m).toNat : ℤ) = (k : ℤ) - m :=
      Int.toNat_of_nonneg (sub_nonneg.mpr hm.2)
    omega
  · intro j _
    have hsub : (k : ℤ) - ((k : ℤ) - (j : ℤ)) = (j : ℤ) := by omega
    rw [hsub, Int.toNat_natCast]

private lemma halfLineConv_genFun {K : ℕ} {w : ℤ → ℝ}
    (hsupp : ∀ m : ℤ, (K : ℤ) < |m| → w m = 0) (hsymm : ∀ m : ℤ, w (-m) = w m)
    {G : ℕ → ℝ} {z : ℂ} (hG : Summable (fun k : ℕ ↦ (G k : ℂ) * z ^ k)) :
    (∑' k : ℕ, ((G k - ∑' j : ℕ, w ((k : ℤ) - (j : ℤ)) * G j : ℝ) : ℂ) * z ^ (k + K)) =
      (weightPoly K w).eval z * homWienerHopfGenFun G z +
        ∑ r ∈ Finset.Icc 1 K, (w r : ℂ) * z ^ (K - r) *
          ∑ j ∈ Finset.range r, (G j : ℂ) * z ^ j := by
  have hGzK : Summable (fun k : ℕ ↦ (G k : ℂ) * z ^ (k + K)) := by
    refine (hG.mul_right (z ^ K)).congr fun k ↦ ?_
    rw [pow_add]; ring
  have hterm_sum : ∀ m ∈ Finset.Icc (-(K : ℤ)) K,
      HasSum (fun k : ℕ ↦
        ((if m ≤ (k : ℤ) then w m * G ((k : ℤ) - m).toNat else 0 : ℝ) : ℂ) * z ^ (k + K))
        ((w m : ℂ) * z ^ ((m + K).toNat) * homWienerHopfGenFun G z -
          if m < 0 then (w (-m) : ℂ) * z ^ (K - (-m).toNat) *
            ∑ j ∈ Finset.range (-m).toNat, (G j : ℂ) * z ^ j else 0) := fun m hm ↦ by
    rw [Finset.mem_Icc] at hm
    by_cases hm0 : m < 0
    · set r : ℕ := (-m).toNat
      have hr_eq : m = -(r : ℤ) := by omega
      have hrK : r ≤ K := by omega
      have hmk : (m + K).toNat = K - r := by omega
      rw [ite_eq_left_of_eq_true (c := m < 0) (h := eq_true hm0), hmk]
      have hsub : ∀ k : ℕ, ((if m ≤ (k : ℤ) then w m * G ((k : ℤ) - m).toNat else 0 : ℝ) : ℂ) *
          z ^ (k + K) =
          ((w r : ℂ) * z ^ (K - r)) * ((G (k + r) : ℂ) * z ^ (k + r)) := fun k ↦ by
        have hle : m ≤ (k : ℤ) := by omega
        have htoNat : ((k : ℤ) - m).toNat = k + r := by omega
        rw [ite_eq_left_of_eq_true (c := m ≤ (k : ℤ)) (h := eq_true hle), htoNat, hr_eq,
          hsymm (r : ℤ), Complex.ofReal_mul]
        have hpow : z ^ (k + K) = z ^ (K - r) * z ^ (k + r) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]; ring
      simp_rw [hsub]
      have htail : HasSum (fun k : ℕ ↦ (G (k + r) : ℂ) * z ^ (k + r))
          (homWienerHopfGenFun G z - ∑ j ∈ Finset.range r, (G j : ℂ) * z ^ j) := by
        refine (hasSum_nat_add_iff r (f := fun j : ℕ ↦ (G j : ℂ) * z ^ j)).mpr ?_
        rw [sub_add_cancel, homWienerHopfGenFun_def]
        exact hG.hasSum
      convert htail.mul_left ((w r : ℂ) * z ^ (K - r)) using 1
      have hwr : (w m : ℂ) = (w r : ℂ) := by rw [hr_eq, hsymm (r : ℤ)]
      have hnegm : (-m : ℤ) = (r : ℤ) := by omega
      rw [hwr, hnegm]; ring
    · set r : ℕ := m.toNat
      have hr_eq : m = (r : ℤ) := by omega
      have hrK : r ≤ K := by omega
      have hmk : (m + K).toNat = K + r := by omega
      rw [ite_eq_right_of_eq_false (c := m < 0) (h := eq_false hm0), sub_zero, hmk]
      have hshift : HasSum (fun k : ℕ ↦
          ((if m ≤ (k : ℤ) then w m * G ((k : ℤ) - m).toNat else 0 : ℝ) : ℂ) * z ^ (k + K))
          ((w m : ℂ) * z ^ (K + r) * homWienerHopfGenFun G z) := by
        have htot := (hasSum_nat_add_iff r
          (g := (w m : ℂ) * z ^ (K + r) * homWienerHopfGenFun G z)
          (f := fun k : ℕ ↦
            ((if m ≤ (k : ℤ) then w m * G ((k : ℤ) - m).toNat else 0 : ℝ) : ℂ) *
              z ^ (k + K))).mp ?_
        · have hinit : ∑ i ∈ Finset.range r,
              ((if m ≤ (i : ℤ) then w m * G ((i : ℤ) - m).toNat else 0 : ℝ) : ℂ) *
                z ^ (i + K) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              have hilt : ¬ m ≤ (i : ℤ) := by have := Finset.mem_range.mp hi; omega
              simp [hilt]
          rwa [hinit, add_zero] at htot
        · convert (hG.hasSum.mul_left ((w m : ℂ) * z ^ (K + r))) using 1
          · ext k
            have hle : m ≤ ((k + r : ℕ) : ℤ) := by omega
            have htoNat : (((k + r : ℕ) : ℤ) - m).toNat = k := by omega
            rw [ite_eq_left_of_eq_true (c := m ≤ ((k + r : ℕ) : ℤ)) (h := eq_true hle), htoNat,
              Complex.ofReal_mul]
            have hpow : z ^ (k + r + K) = z ^ (K + r) * z ^ k := by rw [← pow_add]; congr 1; omega
            rw [hpow]; ring
          · rw [homWienerHopfGenFun_def]
      exact hshift
  have hconv_sum := hasSum_sum hterm_sum
  have hconv_eq : (fun k : ℕ ↦ (∑' j : ℕ, w ((k : ℤ) - (j : ℤ)) * G j : ℝ) * z ^ (k + K)) =
      fun k : ℕ ↦ ∑ m ∈ Finset.Icc (-(K : ℤ)) K,
        ((if m ≤ (k : ℤ) then w m * G ((k : ℤ) - m).toNat else 0 : ℝ) : ℂ) * z ^ (k + K) := by
    ext k
    rw [halfLineConv_finite hsupp G k, Complex.ofReal_sum, Finset.sum_mul]
  rw [← hconv_eq] at hconv_sum
  have hdiff := hGzK.hasSum.sub hconv_sum
  have hdiff_fn : (fun k : ℕ ↦ (G k : ℂ) * z ^ (k + K) -
      ((∑' j : ℕ, w ((k : ℤ) - (j : ℤ)) * G j : ℝ) : ℂ) * z ^ (k + K)) =
      fun k : ℕ ↦ ((G k - ∑' j : ℕ, w ((k : ℤ) - (j : ℤ)) * G j : ℝ) : ℂ) * z ^ (k + K) := by
    ext k; push_cast; ring
  rw [hdiff_fn] at hdiff
  rw [hdiff.tsum_eq]
  have hGzK_val : ∑' k : ℕ, (G k : ℂ) * z ^ (k + K) = z ^ K * homWienerHopfGenFun G z := by
    have h := (hG.hasSum.mul_right (z ^ K)).tsum_eq
    rw [← homWienerHopfGenFun_def, mul_comm] at h
    convert h using 1
    refine tsum_congr fun k ↦ ?_
    rw [pow_add]; ring
  rw [hGzK_val, weightPoly_eval_eq, sub_mul]
  have hsum_split : (∑ m ∈ Finset.Icc (-(K : ℤ)) K,
      ((w m : ℂ) * z ^ ((m + K).toNat) * homWienerHopfGenFun G z -
        if m < 0 then (w (-m) : ℂ) * z ^ (K - (-m).toNat) *
          ∑ j ∈ Finset.range (-m).toNat, (G j : ℂ) * z ^ j else 0)) =
      (∑ m ∈ Finset.range (2 * K + 1), (w ((m : ℤ) - K) : ℂ) * z ^ m) *
        homWienerHopfGenFun G z -
        ∑ r ∈ Finset.Icc 1 K, (w r : ℂ) * z ^ (K - r) *
          ∑ j ∈ Finset.range r, (G j : ℂ) * z ^ j := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    congr 1
    · congr 1
      refine Finset.sum_nbij' (fun m : ℤ ↦ (m + K).toNat) (fun n : ℕ ↦ (n : ℤ) - K)
        ?_ ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
      · intro n hn; rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega
      · intro m hm; rw [Finset.mem_Icc] at hm; omega
      · intro n hn; rw [Finset.mem_range] at hn; omega
      · intro m hm; rw [Finset.mem_Icc] at hm
        have hmk : (((m + K).toNat : ℤ) - K) = m := by omega
        rw [hmk]
    · have hpart := Finset.sum_filter_add_sum_filter_not
        (Finset.Icc (-(K : ℤ)) K) (fun m : ℤ ↦ m < 0)
        (fun m : ℤ ↦ if m < 0 then (w (-m) : ℂ) * z ^ (K - (-m).toNat) *
          ∑ j ∈ Finset.range (-m).toNat, (G j : ℂ) * z ^ j else 0)
      have hnot : (∑ m ∈ (Finset.Icc (-(K : ℤ)) K).filter (fun m : ℤ ↦ ¬ m < 0),
          if m < 0 then (w (-m) : ℂ) * z ^ (K - (-m).toNat) *
            ∑ j ∈ Finset.range (-m).toNat, (G j : ℂ) * z ^ j else 0) = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by
          rw [Finset.mem_filter] at hm
          rw [ite_eq_right_of_eq_false (c := m < 0) (h := eq_false hm.2)]
      rw [← hpart, hnot, add_zero]
      refine Finset.sum_nbij' (fun m : ℤ ↦ (-m).toNat) (fun r : ℕ ↦ -(r : ℤ))
        ?_ ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_filter, Finset.mem_Icc] at hm
        rw [Finset.mem_Icc]; omega
      · intro r hr
        rw [Finset.mem_Icc] at hr
        rw [Finset.mem_filter, Finset.mem_Icc]; omega
      · intro m hm; rw [Finset.mem_filter] at hm; omega
      · intro r hr; rw [Finset.mem_Icc] at hr; omega
      · intro m hm
        rw [Finset.mem_filter] at hm
        rw [ite_eq_left_of_eq_true (c := m < 0) (h := eq_true hm.2)]
        have hnegm : (-m : ℤ) = (((-m).toNat : ℤ)) := by omega
        rw [hnegm, Int.toNat_natCast]
  rw [hsum_split]; ring

private lemma continuousOn_tsum_disk {G : ℕ → ℝ}
    (hG : ∀ z : ℂ, ‖z‖ < 1 → Summable (fun k : ℕ ↦ (G k : ℂ) * z ^ k))
    {w : ℂ} (hw : ‖w‖ < 1) :
    ContinuousAt (fun z : ℂ ↦ ∑' k : ℕ, (G k : ℂ) * z ^ k) w := by
  let r : ℝ := (1 + ‖w‖) / 2
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hwr : ‖w‖ < r := by dsimp [r]; linarith
  have hsum_r : Summable (fun k : ℕ ↦ ‖(G k : ℂ) * (r : ℂ) ^ k‖) :=
    (hG (r : ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]; exact hr1)).norm
  have hcont : ContinuousOn (fun z : ℂ ↦ ∑' k : ℕ, (G k : ℂ) * z ^ k)
      (Metric.closedBall (0 : ℂ) r) := by
    refine continuousOn_tsum (fun k ↦ by fun_prop) hsum_r fun k z hz ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [norm_mul, norm_pow, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz k) (abs_nonneg _)
  exact hcont.continuousAt (Metric.closedBall_mem_nhds_of_mem (by simpa using hwr))

private lemma poly_dvd_pow_of_nhds_eq (P : Polynomial ℂ) (w : ℂ) (m : ℕ) (f : ℂ → ℂ)
    (hf : ContinuousAt f w) (heq : ∀ᶠ z in nhds w, P.eval z = (z - w) ^ m * f z) :
    (Polynomial.X - Polynomial.C w) ^ m ∣ P := by
  induction m generalizing P with
  | zero => simp
  | succ m ih =>
    have hw0 : P.eval w = 0 := by
      have h := heq.self_of_nhds
      rw [h]; simp
    obtain ⟨Q, hPQ⟩ := Polynomial.dvd_iff_isRoot.mpr hw0
    have hQ_nhds : ∀ᶠ z in nhds w, Q.eval z = (z - w) ^ m * f z := by
      have hne : ∀ᶠ z in nhdsWithin w {w}ᶜ, Q.eval z = (z - w) ^ m * f z := by
        filter_upwards [nhdsWithin_le_nhds heq, self_mem_nhdsWithin] with z hz hzw
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hzw
        have hzw' : z - w ≠ 0 := sub_ne_zero.mpr hzw
        have h1 : (z - w) * Q.eval z = (z - w) * ((z - w) ^ m * f z) := by
          calc
            (z - w) * Q.eval z = P.eval z := by rw [hPQ]; simp
            _ = (z - w) ^ (m + 1) * f z := hz
            _ = (z - w) * ((z - w) ^ m * f z) := by rw [pow_succ']; ring
        exact mul_left_cancel₀ hzw' h1
      have hcontL : ContinuousAt (fun z : ℂ ↦ Q.eval z) w := Q.continuous.continuousAt
      have hcontR : ContinuousAt (fun z : ℂ ↦ (z - w) ^ m * f z) w :=
        ((continuous_id.sub continuous_const).pow m).continuousAt.mul hf
      have hatw : Q.eval w = (w - w) ^ m * f w :=
        tendsto_nhds_unique (hcontL.continuousWithinAt.tendsto.congr' hne)
          hcontR.continuousWithinAt.tendsto
      rw [eventually_nhdsWithin_iff] at hne
      filter_upwards [hne] with z hz
      by_cases hzw : z = w
      · subst hzw; exact hatw
      · exact hz hzw
    obtain ⟨R, hQR⟩ := ih Q hQ_nhds
    refine ⟨R, ?_⟩
    rw [hPQ, hQR, pow_succ']; ring

private lemma finset_prod_X_add_C_dvd_of_nhds_eq {ι : Type*} (s : Finset ι) (r : ι → ℂ)
    (P : Polynomial ℂ) (f : ι → ℂ → ℂ) (hf : ∀ a ∈ s, ContinuousAt (f a) (-r a))
    (heq : ∀ a ∈ s, ∀ᶠ z in nhds (-r a),
      P.eval z = (z + r a) ^ (s.filter fun b ↦ r b = r a).card * f a z) :
    (∏ a ∈ s, (Polynomial.X + Polynomial.C (r a))) ∣ P := by
  classical
  let t : Finset ℂ := s.image fun a ↦ -r a
  have hprod_eq : (∏ a ∈ s, (Polynomial.X + Polynomial.C (r a))) =
      ∏ w ∈ t, (Polynomial.X - Polynomial.C w) ^ (s.filter fun b ↦ r b = -w).card := by
    have hfib := Finset.prod_fiberwise_of_maps_to (s := s) (t := t)
      (g := fun a ↦ -r a) (f := fun a ↦ Polynomial.X + Polynomial.C (r a))
      (fun a ha ↦ Finset.mem_image_of_mem _ ha)
    rw [← hfib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    have hsub : (s.filter fun a ↦ -r a = w).card = (s.filter fun b ↦ r b = -w).card := by
      congr 1; ext b; simp [neg_eq_iff_eq_neg]
    rw [← hsub, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_filter] at ha
    rw [← ha.2]; simp [sub_neg_eq_add]
  rw [hprod_eq]
  refine Finset.prod_dvd_of_coprime ?_ fun w hw ↦ ?_
  · intro u hu v hv huv
    refine IsCoprime.pow ?_
    have hunit : IsUnit (u - v) := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr huv)
    simpa using Polynomial.isCoprime_X_sub_C_of_isUnit_sub hunit
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
    have hcard : (s.filter fun b ↦ r b = -(-r a)).card = (s.filter fun b ↦ r b = r a).card := by
      simp
    rw [hcard]
    refine poly_dvd_pow_of_nhds_eq P (-r a) (s.filter fun b ↦ r b = r a).card (f a) (hf a ha) ?_
    filter_upwards [heq a ha] with z hz
    simpa [sub_neg_eq_add] using hz

private lemma eq_of_tsum_pow_eq_on_disk {A B : ℕ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1)
    (hA : ∀ z : ℂ, ‖z‖ < 1 → Summable (fun k : ℕ ↦ (A k : ℂ) * z ^ k))
    (hB : ∀ z : ℂ, ‖z‖ < 1 → Summable (fun k : ℕ ↦ (B k : ℂ) * z ^ k))
    (heq : ∀ z : ℂ, z ≠ 0 → ‖z‖ < r₀ →
      (∑' k : ℕ, (A k : ℂ) * z ^ k) = ∑' k : ℕ, (B k : ℂ) * z ^ k) :
    A = B := by
  let D : ℕ → ℝ := fun k ↦ A k - B k
  have hD_sum : ∀ z : ℂ, ‖z‖ < 1 → Summable (fun k : ℕ ↦ (D k : ℂ) * z ^ k) := fun z hz ↦
    ((hA z hz).sub (hB z hz)).congr fun k ↦ by dsimp [D]; push_cast; ring
  have hD_zero_pt : ∀ z : ℂ, z ≠ 0 → ‖z‖ < r₀ → ∑' k : ℕ, (D k : ℂ) * z ^ k = 0 :=
    fun z hz0 hzr ↦ by
      have hz1 : ‖z‖ < 1 := lt_of_lt_of_le hzr hr₀1
      have hsub : (∑' k : ℕ, (D k : ℂ) * z ^ k) =
          (∑' k : ℕ, (A k : ℂ) * z ^ k) - ∑' k : ℕ, (B k : ℂ) * z ^ k := by
        rw [← (hA z hz1).tsum_sub (hB z hz1)]
        refine tsum_congr fun k ↦ ?_; dsimp [D]; push_cast; ring
      rw [hsub, heq z hz0 hzr, sub_self]
  ext k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hcont_tail : ContinuousAt (fun z : ℂ ↦ ∑' m : ℕ, (D (m + k + 1) : ℂ) * z ^ m) 0 :=
      continuousOn_tsum_disk (fun z hz ↦ by
        have h1 := (summable_nat_add_iff (k + 1)).mpr (hD_sum z hz)
        by_cases hz0 : z = 0
        · subst hz0
          refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
          have hm0 : m ≠ 0 := by simpa using hm
          simp [hm0]
        · have hne : z ^ (k + 1) ≠ 0 := pow_ne_zero _ hz0
          refine (h1.mul_left (z ^ (k + 1))⁻¹).congr fun m ↦ ?_
          have hpow : z ^ (m + (k + 1)) = z ^ (k + 1) * z ^ m := by rw [← pow_add]; congr 1; omega
          simp only [Nat.add_assoc]
          rw [hpow]; field_simp [hne]) (by simp)
    have hlim : Filter.Tendsto (fun t : ℝ ↦
        (D k : ℂ) + (t : ℂ) * ∑' m : ℕ, (D (m + k + 1) : ℂ) * (t : ℂ) ^ m)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (D k : ℂ)) := by
      have h1 : Filter.Tendsto (fun t : ℝ ↦
          (t : ℂ) * ∑' m : ℕ, (D (m + k + 1) : ℂ) * (t : ℂ) ^ m)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have ha := Complex.continuous_ofReal.continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))
        have hb := hcont_tail.tendsto.comp
          (Complex.continuous_ofReal.continuousAt.tendsto.mono_left
            (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0)))
        simpa using ha.mul hb
      simpa using tendsto_const_nhds.add h1
    have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (D k : ℂ) + (t : ℂ) * ∑' m : ℕ, (D (m + k + 1) : ℂ) * (t : ℂ) ^ m = 0 := by
      filter_upwards [Ioo_mem_nhdsGT hr₀] with t ht
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht.1)
      have htr : ‖(t : ℂ)‖ < r₀ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2
      have ht1 : ‖(t : ℂ)‖ < 1 := lt_of_lt_of_le htr hr₀1
      have hzt := hD_zero_pt (t : ℂ) ht0 htr
      have hst := hD_sum (t : ℂ) ht1
      rw [← hst.sum_add_tsum_nat_add (k + 1)] at hzt
      have hprev : ∑ i ∈ Finset.range (k + 1), (D i : ℂ) * (t : ℂ) ^ i =
          (D k : ℂ) * (t : ℂ) ^ k := by
        rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
        intro i hi
        dsimp [D]
        rw [ih i (Finset.mem_range.mp hi), sub_self, Complex.ofReal_zero, zero_mul]
      rw [hprev] at hzt
      have htail : ∑' m : ℕ, (D (m + (k + 1)) : ℂ) * (t : ℂ) ^ (m + (k + 1)) =
          (t : ℂ) ^ k * ((t : ℂ) * ∑' m : ℕ, (D (m + k + 1) : ℂ) * (t : ℂ) ^ m) := by
        rw [← tsum_mul_left, ← tsum_mul_left]
        refine tsum_congr fun m ↦ ?_
        have hpow : (t : ℂ) ^ (m + (k + 1)) = (t : ℂ) ^ k * ((t : ℂ) * (t : ℂ) ^ m) := by
          rw [← pow_succ', ← pow_add]; congr 1; omega
        simp only [Nat.add_assoc]
        rw [hpow]; ring
      rw [htail, mul_comm (D k : ℂ), ← mul_add] at hzt
      exact (mul_eq_zero.mp hzt).resolve_left (pow_ne_zero k ht0)
    have hDk0 : (D k : ℂ) = 0 := tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds
    exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hDk0)

/-- Verification that the explicit sequence `homWienerHopfSeq rf` solves the homogeneous
Wiener--Hopf equation with boundary condition `G_0 = 1`. -/
theorem homWienerHopfSeq_isHomWienerHopfSol {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) :
    IsHomWienerHopfSol ρ (homWienerHopfSeq rf) where
  zero_eq_one := homWienerHopfSeq_zero rf
  summable_disk _ hz := summable_homWienerHopfSeq_mul_pow hρ rf hz
  wienerHopf_eq := by
    let G : ℕ → ℝ := homWienerHopfSeq rf
    let D : ℕ → ℝ := fun k ↦ G k - ∑' j : ℕ, ρ ((k : ℤ) - (j : ℤ)) * G j
    let P₁ : Polynomial ℂ :=
      ∑ r ∈ Finset.Icc 1 K, ∑ j ∈ Finset.range r,
        Polynomial.C ((ρ r * G j : ℝ) : ℂ) * Polynomial.X ^ (K - r + j)
    let Q : Polynomial ℂ :=
      Polynomial.C (-(ρ K : ℂ) / ∏ a : Fin (K - 1), rf.roots a) *
        (∏ a : Fin (K - 1), (Polynomial.X + Polynomial.C (rf.roots a))) + P₁
    have hQ_deg : Q.natDegree ≤ K - 1 := by
      have hdeg1 : (Polynomial.C (-(ρ K : ℂ) / ∏ a : Fin (K - 1), rf.roots a) *
          ∏ a : Fin (K - 1), (Polynomial.X + Polynomial.C (rf.roots a))).natDegree ≤ K - 1 := by
        refine le_trans Polynomial.natDegree_mul_le ?_
        rw [Polynomial.natDegree_C, zero_add]
        refine le_trans (Polynomial.natDegree_prod_le Finset.univ
          (fun a : Fin (K - 1) ↦ Polynomial.X + Polynomial.C (rf.roots a))) ?_
        have ht : ∀ a : Fin (K - 1), (Polynomial.X + Polynomial.C (rf.roots a)).natDegree ≤ 1 :=
          fun a ↦ le_trans (Polynomial.natDegree_add_le _ _)
            (by rw [Polynomial.natDegree_X, Polynomial.natDegree_C]; simp)
        have hsum := Finset.sum_le_sum (s := Finset.univ) fun a _ ↦ ht a
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          at hsum
        exact hsum
      have hdeg2 : P₁.natDegree ≤ K - 1 := by
        refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_le]
        refine ⟨by omega, fun r hr ↦ ?_⟩
        refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_le]
        refine ⟨by omega, fun j hj ↦ ?_⟩
        refine le_trans Polynomial.natDegree_mul_le ?_
        rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
        rw [Finset.mem_Icc] at hr; rw [Finset.mem_range] at hj; omega
      exact le_trans (Polynomial.natDegree_add_le _ _) (max_le hdeg1 hdeg2)
    have hD_sum : ∀ z : ℂ, ‖z‖ < 1 → Summable (fun k : ℕ ↦ (D k : ℂ) * z ^ k) := fun z hz ↦ by
      have hG := summable_homWienerHopfSeq_mul_pow hρ rf hz
      have hconv : Summable (fun k : ℕ ↦
          ((∑' j : ℕ, ρ ((k : ℤ) - (j : ℤ)) * G j : ℝ) : ℂ) * z ^ k) := by
        have h1 : Summable (fun k : ℕ ↦ ∑ m ∈ Finset.Icc (-(K : ℤ)) K,
            ((if m ≤ (k : ℤ) then ρ m * G ((k : ℤ) - m).toNat else 0 : ℝ) : ℂ) * z ^ k) := by
          refine summable_sum fun m hm ↦ ?_
          rw [Finset.mem_Icc] at hm
          by_cases hm0 : m < 0
          · set r : ℕ := (-m).toNat
            by_cases hz0 : z = 0
            · subst hz0
              refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
              have hk0 : k ≠ 0 := by simpa using hk
              simp [zero_pow hk0]
            · have hshift : Summable (fun k : ℕ ↦ (G (k + r) : ℂ) * z ^ (k + r)) :=
                (summable_nat_add_iff r).mpr hG
              refine (hshift.mul_left ((ρ m : ℂ) * (z ^ r)⁻¹)).congr fun k ↦ ?_
              have hle : m ≤ (k : ℤ) := by omega
              have htoNat : ((k : ℤ) - m).toNat = k + r := by omega
              rw [ite_eq_left_of_eq_true (c := m ≤ (k : ℤ)) (h := eq_true hle), htoNat,
                Complex.ofReal_mul, pow_add]
              field_simp [hz0]
          · set r : ℕ := m.toNat
            have hshift : Summable (fun k : ℕ ↦
                ((if m ≤ (k : ℤ) then ρ m * G ((k : ℤ) - m).toNat else 0 : ℝ) : ℂ) * z ^ k) := by
              rw [← summable_nat_add_iff r]
              refine (hG.mul_left ((ρ m : ℂ) * z ^ r)).congr fun k ↦ ?_
              have hle : m ≤ ((k + r : ℕ) : ℤ) := by omega
              have htoNat : (((k + r : ℕ) : ℤ) - m).toNat = k := by omega
              simp only [hle, ↓reduceIte, htoNat, Complex.ofReal_mul]
              rw [pow_add]; ring
            exact hshift
        refine h1.congr fun k ↦ ?_
        rw [halfLineConv_finite hρ.support_subset G k, Complex.ofReal_sum, Finset.sum_mul]
      exact (hG.sub hconv).congr fun k ↦ by dsimp [D]; push_cast; ring
    have hQ_eq : ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 →
        Q.eval z = z ^ K * ∑' k : ℕ, (D k : ℂ) * z ^ k := fun z hz0 hz1 ↦ by
      have hconv := halfLineConv_genFun hρ.support_subset hρ.symm
        (summable_homWienerHopfSeq_mul_pow hρ rf hz1)
      have hlhs : (∑' k : ℕ,
          ((G k - ∑' j : ℕ, ρ ((k : ℤ) - (j : ℤ)) * G j : ℝ) : ℂ) * z ^ (k + K)) =
          z ^ K * ∑' k : ℕ, (D k : ℂ) * z ^ k := by
        have h := ((hD_sum z hz1).hasSum.mul_left (z ^ K)).tsum_eq
        convert h using 1
        refine tsum_congr fun k ↦ ?_
        dsimp [D]; rw [pow_add]; ring
      rw [hlhs] at hconv
      have hprod_id : (weightPoly K ρ).eval z * homWienerHopfGenFun G z =
          (-(ρ K : ℂ) / ∏ a : Fin (K - 1), rf.roots a) *
            ∏ a : Fin (K - 1), (z + rf.roots a) := by
        rw [weightPoly_charPoly_eq, Polynomial.eval_map, ← Polynomial.aeval_def,
          charPoly_aeval K ρ hz0, charLaurent_eq_prod₁ K ρ rf hz0,
          homWienerHopfGenFun_eq hρ rf hz1]
        have h1z0 : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [← h] at hz1; simp at hz1
        have h1z : (1 - z) ^ 2 ≠ 0 := pow_ne_zero 2 h1z0
        have hp1 : (∏ a : Fin (K - 1), rf.roots a) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun a _ ↦ rf.ne_zero a
        have hp2 : (∏ a : Fin (K - 1), (1 + z * rf.roots a)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun a _ h0 ↦ by
            have h1 : z * rf.roots a = -1 := eq_neg_of_add_eq_zero_right h0
            have hn := congrArg norm h1
            rw [norm_mul, norm_neg, norm_one] at hn
            have hlt : ‖z‖ * ‖rf.roots a‖ < 1 * 1 :=
              mul_lt_mul'' hz1 (rf.norm_lt_one a) (norm_nonneg _) (norm_nonneg _)
            linarith
        have hfactor : (∏ a : Fin (K - 1), ((z + rf.roots a) * (z + (rf.roots a)⁻¹))) =
            (∏ a : Fin (K - 1), (z + rf.roots a)) *
              (∏ a : Fin (K - 1), (1 + z * rf.roots a)) /
                (∏ a : Fin (K - 1), rf.roots a) := by
          rw [eq_div_iff hp1, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun a _ ↦ ?_
          have hza := rf.ne_zero a
          field_simp [hza]; ring
        rw [hfactor]
        have hsq : (z - 1) ^ 2 = (1 - z) ^ 2 := by ring
        rw [hsq]
        field_simp [hz0, h1z0, h1z, hp1, hp2]
      have hP1_eval : P₁.eval z = ∑ r ∈ Finset.Icc 1 K, (ρ r : ℂ) * z ^ (K - r) *
          ∑ j ∈ Finset.range r, (G j : ℂ) * z ^ j := by
        dsimp [P₁]
        rw [eval_finset_sum_poly]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [eval_finset_sum_poly, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          Complex.ofReal_mul]
        rw [pow_add]; ring
      dsimp [Q]
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      rw [← hprod_id, hP1_eval, ← hconv]
    have hQ_zero : Q = 0 := by
      by_contra hne
      set m : ℕ := Q.natTrailingDegree
      have hm_le : m ≤ K - 1 := le_trans Q.natTrailingDegree_le_natDegree hQ_deg
      have hm_lt : m < K := by have := hρ.one_le_range; omega
      have hcoeff_ne : Q.coeff m ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hne
      obtain ⟨R, hQR⟩ := (Polynomial.X_pow_dvd_iff (f := Q) (n := m)).mpr fun d hd ↦
        Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
      have hR0 : R.eval 0 = Q.coeff m := by
        have h := congrArg (fun p : Polynomial ℂ ↦ p.coeff (0 + m)) hQR
        rw [Polynomial.coeff_X_pow_mul, zero_add] at h
        simpa [Polynomial.coeff_zero_eq_eval_zero] using h.symm
      have hlimL : Filter.Tendsto (fun t : ℝ ↦ R.eval (t : ℂ)) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (Q.coeff m)) := by
        rw [← hR0]
        exact R.continuous.continuousAt.tendsto.comp
          (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      have hlimR : Filter.Tendsto (fun t : ℝ ↦
          (t : ℂ) ^ (K - m) * ∑' k : ℕ, (D k : ℂ) * (t : ℂ) ^ k)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hcont_sum : ContinuousAt (fun z : ℂ ↦ ∑' k : ℕ, (D k : ℂ) * z ^ k) 0 :=
          continuousOn_tsum_disk hD_sum (by simp)
        have h1 : Filter.Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (K - m))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          have hk : K - m ≠ 0 := by omega
          have h1' : Filter.Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (K - m))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℂ) ^ (K - m))) :=
            (Complex.continuous_ofReal.pow (K - m)).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds
          rwa [zero_pow hk] at h1'
        have h2 : Filter.Tendsto (fun t : ℝ ↦ ∑' k : ℕ, (D k : ℂ) * (t : ℂ) ^ k)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑' k : ℕ, (D k : ℂ) * (0 : ℂ) ^ k)) :=
          hcont_sum.tendsto.comp
            (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        simpa using h1.mul h2
      have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
          R.eval (t : ℂ) = (t : ℂ) ^ (K - m) * ∑' k : ℕ, (D k : ℂ) * (t : ℂ) ^ k := by
        filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
        have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht.1)
        have ht1 : ‖(t : ℂ)‖ < 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2
        have h1 := hQ_eq (t : ℂ) ht0 ht1
        rw [hQR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h1
        have hpow : (t : ℂ) ^ K = (t : ℂ) ^ m * ((t : ℂ) ^ (K - m)) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow, mul_assoc] at h1
        exact mul_left_cancel₀ (pow_ne_zero m ht0) h1
      exact hcoeff_ne (tendsto_nhds_unique (hlimL.congr' hev) hlimR)
    have hsum_zero : ∀ z : ℂ, ‖z‖ < 1 → ∑' k : ℕ, (D k : ℂ) * z ^ k = 0 := fun z hz ↦ by
      by_cases hz0 : z = 0
      · subst hz0
        have hcont_sum := continuousOn_tsum_disk hD_sum (by simp : ‖(0 : ℂ)‖ < 1)
        have hlim : Filter.Tendsto (fun t : ℝ ↦ ∑' k : ℕ, (D k : ℂ) * (t : ℂ) ^ k)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑' k : ℕ, (D k : ℂ) * (0 : ℂ) ^ k)) :=
          hcont_sum.tendsto.comp
            (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
            ∑' k : ℕ, (D k : ℂ) * (t : ℂ) ^ k = 0 := by
          filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
          have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht.1)
          have ht1 : ‖(t : ℂ)‖ < 1 := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2
          have h := hQ_eq (t : ℂ) ht0 ht1
          rw [hQ_zero, Polynomial.eval_zero, zero_eq_mul] at h
          exact h.resolve_left (pow_ne_zero K ht0)
        exact tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds
      · have h := hQ_eq z hz0 hz
        rw [hQ_zero, Polynomial.eval_zero, zero_eq_mul] at h
        exact h.resolve_left (pow_ne_zero K hz0)
    have hD_zero : ∀ k : ℕ, D k = 0 := by
      have h0 : D = fun _ ↦ 0 := eq_of_tsum_pow_eq_on_disk zero_lt_one le_rfl hD_sum
        (fun _ _ ↦ by simp [summable_zero])
        (fun z _ hz1 ↦ by simp [hsum_zero z hz1])
      intro k
      exact congrFun h0 k
    intro k
    exact sub_eq_zero.mp (hD_zero k)

/-- Existence and uniqueness of solutions to the homogeneous Wiener--Hopf equation
`G_k = ∑_{j ≥ 0} ρ_{k - j} G_j` normalized by `G_0 = 1`. -/
theorem existsUnique_isHomWienerHopfSol {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) :
    ∃! G : ℕ → ℝ, IsHomWienerHopfSol ρ G := by
  classical
  refine ⟨homWienerHopfSeq rf, homWienerHopfSeq_isHomWienerHopfSol hρ rf, ?_⟩
  intro G hG
  have hK := hρ.one_le_range
  let P₁ : Polynomial ℂ :=
    ∑ r ∈ Finset.Icc 1 K, ∑ j ∈ Finset.range r,
      Polynomial.C ((ρ r * G j : ℝ) : ℂ) * Polynomial.X ^ (K - r + j)
  have hP₁_deg : P₁.natDegree ≤ K - 1 := by
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨by omega, fun r hr ↦ ?_⟩
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨by omega, fun j hj ↦ ?_⟩
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
    rw [Finset.mem_Icc] at hr; rw [Finset.mem_range] at hj; omega
  have hP₁_eq : ∀ z : ℂ, ‖z‖ < 1 →
      P₁.eval z = -(((charPoly K ρ).map (algebraMap ℝ ℂ)).eval z * homWienerHopfGenFun G z) :=
    fun z hz ↦ by
      have hconv := halfLineConv_genFun hρ.support_subset hρ.symm (hG.summable_disk z hz)
      have hlhs : (∑' k : ℕ, ((G k - ∑' j : ℕ, ρ ((k : ℤ) - (j : ℤ)) * G j : ℝ) : ℂ) *
          z ^ (k + K)) = 0 := by
        simp [← hG.wienerHopf_eq]
      have hP1_eval : P₁.eval z = ∑ r ∈ Finset.Icc 1 K, (ρ r : ℂ) * z ^ (K - r) *
          ∑ j ∈ Finset.range r, (G j : ℂ) * z ^ j := by
        dsimp [P₁]
        rw [eval_finset_sum_poly]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [eval_finset_sum_poly, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          Complex.ofReal_mul]
        rw [pow_add]; ring
      rw [hlhs, weightPoly_charPoly_eq, ← hP1_eval] at hconv
      exact eq_neg_of_add_eq_zero_right hconv.symm
  have hP₁_zero : P₁.eval 0 = (ρ K : ℂ) := by
    dsimp [P₁]
    rw [eval_finset_sum_poly, Finset.sum_eq_single K]
    · rw [eval_finset_sum_poly, Finset.sum_eq_single 0]
      · simp [hG.zero_eq_one]
      · intro j hj hj0
        have hne0 : K - K + j ≠ 0 := by omega
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          zero_pow hne0, mul_zero]
      · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (by omega)))
    · intro r hr hrK
      rw [Finset.mem_Icc] at hr
      rw [eval_finset_sum_poly]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne0 : K - r + j ≠ 0 := by omega
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        zero_pow hne0, mul_zero]
    · intro hKmem; exact False.elim (hKmem (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
  let R : Polynomial ℂ := ∏ a : Fin (K - 1), (Polynomial.X + Polynomial.C (rf.roots a))
  have hR_monic : R.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_add_C _
  have hR_deg : R.natDegree = K - 1 := by
    rw [Polynomial.natDegree_prod _ _ fun a _ ↦
      (Polynomial.monic_X_add_C (rf.roots a)).ne_zero]
    simp
  have hdvd : R ∣ P₁ := by
    let P_outer : Polynomial ℂ :=
      Polynomial.C (-(ρ K : ℂ)) * (Polynomial.X - 1) ^ 2 *
        ∏ a : Fin (K - 1), (Polynomial.X + Polynomial.C (rf.roots a)⁻¹)
    have hR_cofac : ∀ a : Fin (K - 1), ∃ R_w : Polynomial ℂ,
        R = (Polynomial.X + Polynomial.C (rf.roots a)) ^
          (Finset.univ.filter fun b : Fin (K - 1) ↦ rf.roots b = rf.roots a).card * R_w := by
      intro a
      rw [← Finset.prod_const]
      have hcongr : (∏ _b ∈ Finset.univ.filter (fun b : Fin (K - 1) ↦ rf.roots b = rf.roots a),
          (Polynomial.X + Polynomial.C (rf.roots a))) =
          ∏ b ∈ Finset.univ.filter (fun b : Fin (K - 1) ↦ rf.roots b = rf.roots a),
            (Polynomial.X + Polynomial.C (rf.roots b)) := by
        refine Finset.prod_congr rfl fun b hb ↦ ?_
        rw [(Finset.mem_filter.mp hb).2]
      rw [hcongr]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
    choose R_w hR_w using hR_cofac
    refine finset_prod_X_add_C_dvd_of_nhds_eq Finset.univ rf.roots P₁
      (fun a z ↦ -(P_outer.eval z * (R_w a).eval z * homWienerHopfGenFun G z))
      (fun a _ ↦ ?_) (fun a _ ↦ ?_)
    · have ha_lt : ‖-rf.roots a‖ < 1 := by rw [norm_neg]; exact rf.norm_lt_one a
      have hcont_g : ContinuousAt (homWienerHopfGenFun G) (-rf.roots a) := by
        have hfun : homWienerHopfGenFun G = fun z : ℂ ↦ ∑' k : ℕ, (G k : ℂ) * z ^ k := by
          ext z; rw [homWienerHopfGenFun_def]
        rw [hfun]
        exact continuousOn_tsum_disk hG.summable_disk ha_lt
      exact ((P_outer.continuous.continuousAt.mul (R_w a).continuous.continuousAt).mul
        hcont_g).neg
    · have ha_lt : ‖-rf.roots a‖ < 1 := by rw [norm_neg]; exact rf.norm_lt_one a
      filter_upwards [Metric.ball_mem_nhds (-rf.roots a) (sub_pos.mpr ha_lt)] with z hz
      simp only [Metric.mem_ball, dist_eq_norm] at hz
      have hz1 : ‖z‖ < 1 := by
        have := norm_sub_norm_le z (-rf.roots a); linarith
      rw [hP₁_eq z hz1, rf.poly_eq]
      have hprod_split : (∏ b : Fin (K - 1),
          ((Polynomial.X + Polynomial.C (rf.roots b)) *
            (Polynomial.X + Polynomial.C (rf.roots b)⁻¹))) =
          (Polynomial.X + Polynomial.C (rf.roots a)) ^
            (Finset.univ.filter fun b : Fin (K - 1) ↦ rf.roots b = rf.roots a).card *
            R_w a * (∏ b : Fin (K - 1), (Polynomial.X + Polynomial.C (rf.roots b)⁻¹)) := by
        rw [Finset.prod_mul_distrib, ← hR_w a]
      dsimp [P_outer]
      rw [hprod_split]
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
        Polynomial.eval_prod]
      ring
  rcases hdvd with ⟨C_poly, hP₁_mul⟩
  have hP₁_ne : P₁ ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.eval_zero] at hP₁_zero
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hρ.pos_range) hP₁_zero.symm
  have hC_ne : C_poly ≠ 0 := right_ne_zero_of_mul (hP₁_mul ▸ hP₁_ne)
  have hC_deg : C_poly.natDegree = 0 := by
    have h1 := congrArg Polynomial.natDegree hP₁_mul
    rw [Polynomial.natDegree_mul hR_monic.ne_zero hC_ne, hR_deg] at h1
    omega
  set c : ℂ := C_poly.leadingCoeff
  have hP₁_form : P₁ = R * Polynomial.C c := by
    rw [hP₁_mul, Polynomial.eq_C_of_natDegree_eq_zero hC_deg]
    have hc0 : C_poly.coeff 0 = c := by
      dsimp [c]; rw [← Polynomial.coeff_natDegree, hC_deg]
    rw [hc0]
  have hc_val : c = (ρ K : ℂ) / ∏ a : Fin (K - 1), rf.roots a := by
    have h0 := congrArg (Polynomial.eval 0) hP₁_form
    rw [hP₁_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at h0
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add] at h0
    have hp1 : (∏ a : Fin (K - 1), rf.roots a) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun a _ ↦ rf.ne_zero a
    exact eq_div_of_mul_eq hp1 (by rw [mul_comm]; exact h0.symm)
  have hr₀_ex : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧ ∀ a : Fin (K - 1), r₀ ≤ ‖rf.roots a‖ := by
    by_cases hK1 : K = 1
    · subst hK1
      exact ⟨1, zero_lt_one, le_rfl, fun a ↦ Fin.elim0 a⟩
    · have hne : (Finset.univ : Finset (Fin (K - 1))).Nonempty :=
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      refine ⟨Finset.univ.inf' hne (fun a ↦ ‖rf.roots a‖),
        (Finset.lt_inf'_iff hne).mpr fun a _ ↦ rf.norm_pos a, ?_,
        fun a ↦ Finset.inf'_le (fun b ↦ ‖rf.roots b‖) (Finset.mem_univ a)⟩
      exact le_trans (Finset.inf'_le (fun b ↦ ‖rf.roots b‖) (Finset.mem_univ ⟨0, by omega⟩))
        (le_of_lt (rf.norm_lt_one _))
  obtain ⟨r₀, hr₀, hr₀1, hr₀_le⟩ := hr₀_ex
  refine eq_of_tsum_pow_eq_on_disk hr₀ hr₀1 hG.summable_disk
    (fun z hz ↦ summable_homWienerHopfSeq_mul_pow hρ rf hz) fun z _ hzr ↦ ?_
  have hz1 : ‖z‖ < 1 := lt_of_lt_of_le hzr hr₀1
  rw [← homWienerHopfGenFun_def, ← homWienerHopfGenFun_def, homWienerHopfGenFun_eq hρ rf hz1]
  have h1 := hP₁_eq z hz1
  rw [hP₁_form, hc_val, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    rf.poly_eq, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_prod] at h1
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at h1
  have h1z : (1 - z) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (sub_ne_zero.mpr fun h ↦ by rw [← h] at hz1; simp at hz1)
  have hp1 : (∏ a : Fin (K - 1), rf.roots a) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ ↦ rf.ne_zero a
  have hp2 : (∏ a : Fin (K - 1), (1 + z * rf.roots a)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ h0 ↦ by
      have h2 : z * rf.roots a = -1 := eq_neg_of_add_eq_zero_right h0
      have hn := congrArg norm h2
      rw [norm_mul, norm_neg, norm_one] at hn
      have hlt : ‖z‖ * ‖rf.roots a‖ < 1 * 1 :=
        mul_lt_mul'' hz1 (rf.norm_lt_one a) (norm_nonneg _) (norm_nonneg _)
      linarith
  have hpz : (∏ a : Fin (K - 1), (z + rf.roots a)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ h0 ↦ by
      have h2 : z = -rf.roots a := eq_neg_of_add_eq_zero_left h0
      have hn := congrArg norm h2
      rw [norm_neg] at hn
      linarith [hr₀_le a]
  have hfactor : (∏ a : Fin (K - 1), ((z + rf.roots a) * (z + (rf.roots a)⁻¹))) =
      (∏ a : Fin (K - 1), (z + rf.roots a)) *
        (∏ a : Fin (K - 1), (1 + z * rf.roots a)) /
          (∏ a : Fin (K - 1), rf.roots a) := by
    rw [eq_div_iff hp1, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    have hza := rf.ne_zero a
    field_simp [hza]; ring
  rw [hfactor] at h1
  have hsq : (z - 1) ^ 2 = (1 - z) ^ 2 := by ring
  rw [hsq] at h1
  have hρK : (ρ K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hρ.pos_range)
  have hcancel : (∏ a : Fin (K - 1), (z + rf.roots a)) *
      ((ρ K : ℂ) / ∏ a : Fin (K - 1), rf.roots a) =
      (∏ a : Fin (K - 1), (z + rf.roots a)) *
        ((ρ K : ℂ) * (1 - z) ^ 2 * (∏ a : Fin (K - 1), (1 + z * rf.roots a)) /
          (∏ a : Fin (K - 1), rf.roots a) * homWienerHopfGenFun G z) := by
    linear_combination h1
  have h2 := mul_left_cancel₀ hpz hcancel
  have h2' := h2
  field_simp [hρK, h1z, hp2, hp1] at h2'
  rw [eq_div_iff (mul_ne_zero h1z hp2), mul_comm]
  exact h2'.symm

end

end Papers.arxiv_2510_17329
