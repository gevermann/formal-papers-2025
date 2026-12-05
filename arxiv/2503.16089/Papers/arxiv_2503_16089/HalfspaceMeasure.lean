module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Haslebacher, Jonas Lill, Patrick
   Schnider, Simon Weber, "Query-Efficient Fixpoints of $\ell_p$-Contractions",
   arXiv:2503.16089, https://arxiv.org/abs/2503.16089, DOI:
   https://doi.org/10.46298/theoretics.26.17. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_16089.Defs

import Mathlib.Basic.Real.Sign
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Orthant Monotonicity, Boundary Measure Zero, and Mass Continuity for $\ell_p$-Halfspaces

This module develops measure-theoretic and geometric continuity properties of limit
$\ell_p$-halfspaces (`Papers.arxiv_2503_16089.limitHalfspace`) on `EuclideanSpace ℝ (Fin d)` for
`1 ≤ p ≤ ⊤`:

1. **Orthant monotonicity and the `p = ⊤` boundary case**:
   - Disproofs (`not_orthant_monotone_top_unconstrained`,
     `not_orthant_antitone_compl_top_unconstrained`) of the unconstrained `p = ⊤` claim when some
     coordinate satisfies `v.ofLp i = 0`.
   - Unconstrained orthant monotonicity and its complement for finite exponents `1 ≤ p` with
     `p ≠ ⊤` (`mem_limitHalfspace_of_orthant_shift_of_ne_top`,
     `notMem_limitHalfspace_of_orthant_shift_of_ne_top`).
   - Exact characterization of `limitHalfspace ⊤ x v` (`mem_limitHalfspace_top_iff_exists`) and
     the repaired orthant monotonicity for all `1 ≤ p` assuming
     `v.ofLp i = 0 → z'.ofLp i = z.ofLp i`
     (`mem_limitHalfspace_of_orthant_shift`, `notMem_limitHalfspace_of_orthant_shift`).
2. **Null boundary (`volume_frontier_limitHalfspace`)**: for all `1 ≤ p` and all
   `x v : EuclideanSpace ℝ (Fin d)`, `MeasureTheory.volume (frontier (limitHalfspace p x v)) = 0`.
3. **Continuity of halfspace mass under translation**: for any mass distribution `μ`,
   `1 ≤ p`, and `v`, both `x ↦ μ.real (limitHalfspace p x v)` and
   `x ↦ μ (limitHalfspace p x v)` are continuous (`continuous_measureReal_limitHalfspace`,
   `continuous_measure_limitHalfspace`, `tendsto_measure_limitHalfspace`).
4. **Openness of low-mass direction sets on the unit sphere**: for any mass distribution `μ`,
   `1 ≤ p`, `x`, and `t : ℝ`, `{v : Metric.sphere 0 1 | μ.real (limitHalfspace p x v.1) < t}`
   and `{v : Metric.sphere 0 1 | μ.real (limitHalfspace p x (-v.1)) < t}` are open in
   `Metric.sphere 0 1` (`isOpen_setOf_measureReal_limitHalfspace_lt`,
   `isOpen_setOf_measureReal_limitHalfspace_neg_lt`).

## Main declarations

* `Papers.arxiv_2503_16089.not_orthant_monotone_top_unconstrained`,
  `Papers.arxiv_2503_16089.not_orthant_antitone_compl_top_unconstrained`.
* `Papers.arxiv_2503_16089.mem_limitHalfspace_of_orthant_shift_of_ne_top`,
  `Papers.arxiv_2503_16089.notMem_limitHalfspace_of_orthant_shift_of_ne_top`.
* `Papers.arxiv_2503_16089.mem_limitHalfspace_top_iff_exists`,
  `Papers.arxiv_2503_16089.mem_limitHalfspace_of_orthant_shift`,
  `Papers.arxiv_2503_16089.notMem_limitHalfspace_of_orthant_shift`.
* `Papers.arxiv_2503_16089.volume_frontier_limitHalfspace`.
* `Papers.arxiv_2503_16089.continuous_measureReal_limitHalfspace`,
  `Papers.arxiv_2503_16089.continuous_measure_limitHalfspace`,
  `Papers.arxiv_2503_16089.tendsto_measure_limitHalfspace`.
* `Papers.arxiv_2503_16089.isOpen_setOf_measureReal_limitHalfspace_lt`,
  `Papers.arxiv_2503_16089.isOpen_setOf_measureReal_limitHalfspace_neg_lt`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2503.16089`), Section 3.2 and
Appendix A.2:
Lemma A.4 (`\label{lemma:inside_outside_orthant}`: `mem_limitHalfspace_of_orthant_shift_of_ne_top`,
`notMem_limitHalfspace_of_orthant_shift_of_ne_top`, `mem_limitHalfspace_of_orthant_shift`,
`notMem_limitHalfspace_of_orthant_shift`);
Corollary A.5 (`\label{corollary:boundary_measure_zero}`: `volume_frontier_limitHalfspace`);
Lemma 3.10 (`\label{lemma:continuity_halfspace_mass}`: `continuous_measureReal_limitHalfspace`,
`continuous_measure_limitHalfspace`, `tendsto_measure_limitHalfspace`);
Lemma 3.11 (`\label{lemma:pulling_directions_positive_measure}`:
`isOpen_setOf_measureReal_limitHalfspace_lt`, `isOpen_setOf_measureReal_limitHalfspace_neg_lt`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2503_16089

/-! ### 1. Orthant Monotonicity and the $p = \infty$ Boundary Case -/

section OrthantMonotonicity

private lemma abs_rpow_diff_mono {q : ℝ} (hq : 1 ≤ q) {x₁ x₂ h : ℝ} (hx : x₁ ≤ x₂)
    (hh : 0 ≤ h) : |x₁ + h| ^ q - |x₁| ^ q ≤ |x₂ + h| ^ q - |x₂| ^ q := by
  let g : ℝ → ℝ := fun t ↦ |t| ^ q
  have habs : ConvexOn ℝ Set.univ (fun t : ℝ ↦ |t|) :=
    ⟨convex_univ, fun a _ b _ s t hs ht _ ↦ by
      simpa only [smul_eq_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht] using
        abs_add_le (s * a) (t * b)⟩
  have himg : (fun t : ℝ ↦ |t|) '' Set.univ = Set.Ici (0 : ℝ) := by
    ext u
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ici]
    exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ abs_nonneg t, fun hu ↦ ⟨u, abs_of_nonneg hu⟩⟩
  have hpow : ConvexOn ℝ ((fun t : ℝ ↦ |t|) '' Set.univ) (fun u : ℝ ↦ u ^ q) :=
    himg ▸ convexOn_rpow hq
  have hmono : MonotoneOn (fun u : ℝ ↦ u ^ q) ((fun t : ℝ ↦ |t|) '' Set.univ) :=
    himg ▸ Real.monotoneOn_rpow_Ici_of_exponent_nonneg (zero_le_one.trans hq)
  have hg : ConvexOn ℝ Set.univ g := hpow.comp habs hmono
  rcases hh.eq_or_lt with rfl | hh_pos
  · simp
  · have h1 := hg.secant_mono (a := x₁) (x := x₁ + h) (y := x₂ + h)
      (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
      (by linarith) (by linarith) (by linarith)
    have h2 := hg.secant_mono (a := x₂ + h) (x := x₁) (y := x₂)
      (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
      (by linarith) (by linarith) hx
    have h1' : (g (x₁ + h) - g x₁) / h ≤ (g (x₂ + h) - g x₁) / (x₂ + h - x₁) := by
      simpa [add_sub_cancel_left] using h1
    have h2' : (g (x₂ + h) - g x₁) / (x₂ + h - x₁) ≤ (g (x₂ + h) - g x₂) / h := by
      have hlhs : (g x₁ - g (x₂ + h)) / (x₁ - (x₂ + h)) =
          (g (x₂ + h) - g x₁) / (x₂ + h - x₁) := by
        rw [← neg_div_neg_eq]; ring_nf
      have hrhs : (g x₂ - g (x₂ + h)) / (x₂ - (x₂ + h)) = (g (x₂ + h) - g x₂) / h := by
        rw [← neg_div_neg_eq]; ring_nf
      rwa [hlhs, hrhs] at h2
    exact (div_le_div_iff_of_pos_right hh_pos).mp (h1'.trans h2')

/-- Orthant monotonicity for limit $\ell_p$-halfspaces when $1 \le p < \infty$: shifting `z`
nonnegatively on coordinates with `v i > 0` and nonpositively on coordinates with `v i < 0`
preserves membership in `limitHalfspace p x v` (with no constraint on `v i = 0`). -/
theorem mem_limitHalfspace_of_orthant_shift_of_ne_top {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {d : ℕ} {x v z z' : EuclideanSpace ℝ (Fin d)}
    (hpos : ∀ i : Fin d, 0 < v.ofLp i → 0 ≤ z'.ofLp i - z.ofLp i)
    (hneg : ∀ i : Fin d, v.ofLp i < 0 → z'.ofLp i - z.ofLp i ≤ 0)
    (hz : z ∈ limitHalfspace p x v) : z' ∈ limitHalfspace p x v := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
  have hp_ge : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hp_top hp
  rw [mem_limitHalfspace_iff] at hz ⊢
  intro eps heps
  have hcoord : ∀ i : Fin d,
      |x.ofLp i - eps * v.ofLp i - z.ofLp i| ^ p.toReal - |x.ofLp i - z.ofLp i| ^ p.toReal ≤
        |x.ofLp i - eps * v.ofLp i - z'.ofLp i| ^ p.toReal -
          |x.ofLp i - z'.ofLp i| ^ p.toReal := by
    intro i
    rcases lt_trichotomy (v.ofLp i) 0 with hv_neg | hv_zero | hv_pos
    · have hzi := hneg i hv_neg
      have hdiff := abs_rpow_diff_mono hp_ge (x₁ := x.ofLp i - z.ofLp i)
        (x₂ := x.ofLp i - z'.ofLp i) (h := -(eps * v.ofLp i)) (by linarith)
        (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos heps.le hv_neg.le))
      simpa only [show x.ofLp i - z.ofLp i + -(eps * v.ofLp i) =
          x.ofLp i - eps * v.ofLp i - z.ofLp i by ring,
        show x.ofLp i - z'.ofLp i + -(eps * v.ofLp i) =
          x.ofLp i - eps * v.ofLp i - z'.ofLp i by ring] using hdiff
    · simp [hv_zero]
    · have hzi := hpos i hv_pos
      have hdiff := abs_rpow_diff_mono hp_ge (x₁ := x.ofLp i - eps * v.ofLp i - z'.ofLp i)
        (x₂ := x.ofLp i - eps * v.ofLp i - z.ofLp i) (h := eps * v.ofLp i) (by linarith)
        (mul_nonneg heps.le hv_pos.le)
      have hdiff' :
          |x.ofLp i - z'.ofLp i| ^ p.toReal -
              |x.ofLp i - eps * v.ofLp i - z'.ofLp i| ^ p.toReal ≤
            |x.ofLp i - z.ofLp i| ^ p.toReal -
              |x.ofLp i - eps * v.ofLp i - z.ofLp i| ^ p.toReal := by
        simpa only [show x.ofLp i - eps * v.ofLp i - z'.ofLp i + eps * v.ofLp i =
            x.ofLp i - z'.ofLp i by ring,
          show x.ofLp i - eps * v.ofLp i - z.ofLp i + eps * v.ofLp i =
            x.ofLp i - z.ofLp i by ring] using hdiff
      linarith
  have hsum : ∑ i : Fin d,
      (|x.ofLp i - eps * v.ofLp i - z.ofLp i| ^ p.toReal - |x.ofLp i - z.ofLp i| ^ p.toReal) ≤
      ∑ i : Fin d, (|x.ofLp i - eps * v.ofLp i - z'.ofLp i| ^ p.toReal -
        |x.ofLp i - z'.ofLp i| ^ p.toReal) :=
    Finset.sum_le_sum fun i _ ↦ hcoord i
  simp only [Finset.sum_sub_distrib] at hsum
  have hsub_z : lpNorm p (x - eps • v - z) ^ p.toReal - lpNorm p (x - z) ^ p.toReal =
      ∑ i : Fin d, |(x - eps • v - z).ofLp i| ^ p.toReal -
        ∑ i : Fin d, |(x - z).ofLp i| ^ p.toReal := by
    rw [lpNorm_rpow_eq_sum hp hp_top, lpNorm_rpow_eq_sum hp hp_top]
  have hsub_z' : lpNorm p (x - eps • v - z') ^ p.toReal - lpNorm p (x - z') ^ p.toReal =
      ∑ i : Fin d, |(x - eps • v - z').ofLp i| ^ p.toReal -
        ∑ i : Fin d, |(x - z').ofLp i| ^ p.toReal := by
    rw [lpNorm_rpow_eq_sum hp hp_top, lpNorm_rpow_eq_sum hp hp_top]
  have hcoord_eq : ∀ y : EuclideanSpace ℝ (Fin d),
      (∑ i : Fin d, |(x - eps • v - y).ofLp i| ^ p.toReal) -
        (∑ i : Fin d, |(x - y).ofLp i| ^ p.toReal) =
      (∑ i : Fin d, |x.ofLp i - eps * v.ofLp i - y.ofLp i| ^ p.toReal) -
        (∑ i : Fin d, |x.ofLp i - y.ofLp i| ^ p.toReal) := fun _ ↦ rfl
  have hz_rpow : 0 ≤ lpNorm p (x - eps • v - z) ^ p.toReal - lpNorm p (x - z) ^ p.toReal :=
    sub_nonneg.mpr (Real.rpow_le_rpow (lpNorm_nonneg p (x - z)) (hz eps heps) hp_pos.le)
  have hz'_rpow : lpNorm p (x - z') ^ p.toReal ≤ lpNorm p (x - eps • v - z') ^ p.toReal := by
    rw [hsub_z, hcoord_eq z] at hz_rpow
    have hz'_sub : 0 ≤ lpNorm p (x - eps • v - z') ^ p.toReal - lpNorm p (x - z') ^ p.toReal := by
      rw [hsub_z', hcoord_eq z']
      exact hz_rpow.trans hsum
    exact sub_nonneg.mp hz'_sub
  exact (Real.rpow_le_rpow_iff (lpNorm_nonneg p (x - z'))
    (lpNorm_nonneg p (x - eps • v - z')) hp_pos).mp hz'_rpow

/-- Complement orthant monotonicity for limit $\ell_p$-halfspaces when $1 \le p < \infty$:
shifting `z ∉ limitHalfspace p x v` nonpositively on `v i > 0` and nonnegatively on `v i < 0`
stays outside `limitHalfspace p x v`. -/
theorem notMem_limitHalfspace_of_orthant_shift_of_ne_top {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {d : ℕ} {x v z z' : EuclideanSpace ℝ (Fin d)}
    (hpos : ∀ i : Fin d, 0 < v.ofLp i → z'.ofLp i - z.ofLp i ≤ 0)
    (hneg : ∀ i : Fin d, v.ofLp i < 0 → 0 ≤ z'.ofLp i - z.ofLp i)
    (hz : z ∉ limitHalfspace p x v) : z' ∉ limitHalfspace p x v := by
  intro hz'
  exact hz (mem_limitHalfspace_of_orthant_shift_of_ne_top hp hp_top
    (fun i hi ↦ by linarith [hpos i hi]) (fun i hi ↦ by linarith [hneg i hi]) hz')

/-- In positive dimension `0 < d`, `z ∈ limitHalfspace ⊤ x v` iff some coordinate `i₀` attains
the $\ell_\infty$-norm `lpNorm ⊤ (x - z)` and satisfies `0 ≤ (z.ofLp i₀ - x.ofLp i₀) * v.ofLp i₀`.
-/
theorem mem_limitHalfspace_top_iff_exists {d : ℕ} (hd : 0 < d)
    {x v z : EuclideanSpace ℝ (Fin d)} :
    z ∈ limitHalfspace ⊤ x v ↔
      ∃ i₀ : Fin d, |x.ofLp i₀ - z.ofLp i₀| = lpNorm ⊤ (x - z) ∧
        0 ≤ (z.ofLp i₀ - x.ofLp i₀) * v.ofLp i₀ := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  constructor
  · intro hz
    by_contra hno
    push Not at hno
    let R : ℝ := lpNorm ⊤ (x - z)
    have hR_pos : 0 < R := by
      rcases (lpNorm_nonneg ⊤ (x - z)).eq_or_lt with hR0 | hR_pos
      · exfalso
        let i₀ : Fin d := ⟨0, hd⟩
        have hle : |x.ofLp i₀ - z.ofLp i₀| ≤ 0 := by
          simpa only [← hR0, R, PiLp.sub_apply] using abs_ofLp_le_lpNorm_top (x - z) i₀
        have heq : x.ofLp i₀ - z.ofLp i₀ = 0 := abs_nonpos_iff.mp hle
        have hlt := hno i₀ (by rw [heq, abs_zero, hR0])
        rw [show z.ofLp i₀ - x.ofLp i₀ = -(x.ofLp i₀ - z.ofLp i₀) by ring, heq, neg_zero,
          zero_mul] at hlt
        exact lt_irrefl 0 hlt
      · exact hR_pos
    have hδ : ∀ i : Fin d, ∃ δ : ℝ, 0 < δ ∧
        ∀ eps : ℝ, 0 < eps → eps < δ → |x.ofLp i - eps * v.ofLp i - z.ofLp i| < R := by
      intro i
      have hle : |x.ofLp i - z.ofLp i| ≤ R := by
        simpa only [PiLp.sub_apply] using abs_ofLp_le_lpNorm_top (x - z) i
      rcases hle.eq_or_lt with heq | hlt
      · have hmul_neg : (z.ofLp i - x.ofLp i) * v.ofLp i < 0 := hno i heq
        have hv_ne : v.ofLp i ≠ 0 := by
          intro hv0
          rw [hv0, mul_zero] at hmul_neg
          exact lt_irrefl 0 hmul_neg
        refine ⟨R / |v.ofLp i|, div_pos hR_pos (abs_pos.mpr hv_ne), fun eps heps hlt_eps ↦ ?_⟩
        have heps_mul : eps * |v.ofLp i| < R := (lt_div_iff₀ (abs_pos.mpr hv_ne)).mp hlt_eps
        have hcoord : x.ofLp i - eps * v.ofLp i - z.ofLp i =
            -((z.ofLp i - x.ofLp i) + eps * v.ofLp i) := by ring
        rw [hcoord, abs_neg]
        have heq_neg : |z.ofLp i - x.ofLp i| = R := by
          rwa [← abs_neg (x.ofLp i - z.ofLp i), neg_sub] at heq
        rcases lt_trichotomy (v.ofLp i) 0 with hv_neg | hv_zero | hv_pos
        · have hz_pos : 0 < z.ofLp i - x.ofLp i :=
            pos_of_mul_neg_left hmul_neg hv_neg.le
          have habs_a : z.ofLp i - x.ofLp i = R := by
            rwa [abs_of_pos hz_pos] at heq_neg
          have hmul_neg' : eps * v.ofLp i < 0 := mul_neg_of_pos_of_neg heps hv_neg
          rw [abs_of_neg hv_neg] at heps_mul
          rw [abs_lt]
          constructor <;> linarith
        · exact absurd hv_zero hv_ne
        · have hz_neg : z.ofLp i - x.ofLp i < 0 :=
            neg_of_mul_neg_left hmul_neg hv_pos.le
          have habs_a : -(z.ofLp i - x.ofLp i) = R := by
            rwa [abs_of_neg hz_neg] at heq_neg
          have hmul_pos' : 0 < eps * v.ofLp i := mul_pos heps hv_pos
          rw [abs_of_pos hv_pos] at heps_mul
          rw [abs_lt]
          constructor <;> linarith
      · refine ⟨(R - |x.ofLp i - z.ofLp i|) / (|v.ofLp i| + 1),
          div_pos (sub_pos.mpr hlt) (by positivity), fun eps heps hlt_eps ↦ ?_⟩
        have hden : 0 < |v.ofLp i| + 1 := by positivity
        have heps_mul : eps * (|v.ofLp i| + 1) < R - |x.ofLp i - z.ofLp i| :=
          (lt_div_iff₀ hden).mp hlt_eps
        have htri : |x.ofLp i - eps * v.ofLp i - z.ofLp i| ≤
            |x.ofLp i - z.ofLp i| + eps * |v.ofLp i| := by
          calc |x.ofLp i - eps * v.ofLp i - z.ofLp i|
              = |(x.ofLp i - z.ofLp i) + -(eps * v.ofLp i)| := by ring_nf
            _ ≤ |x.ofLp i - z.ofLp i| + |-(eps * v.ofLp i)| := abs_add_le _ _
            _ = |x.ofLp i - z.ofLp i| + eps * |v.ofLp i| := by
                rw [abs_neg, abs_mul, abs_of_pos heps]
        linarith
    choose δ hδ_pos hδ using hδ
    let eps : ℝ := (Finset.univ.inf' hne δ) / 2
    have hinf_pos : 0 < Finset.univ.inf' hne δ :=
      (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hδ_pos i
    have heps_pos : 0 < eps := half_pos hinf_pos
    have hsup_lt : lpNorm ⊤ (x - eps • v - z) < R := by
      rw [lpNorm_top_eq_sup' hd]
      refine (Finset.sup'_lt_iff hne).mpr fun i _ ↦ ?_
      have heps_lt : eps < δ i :=
        lt_of_lt_of_le (half_lt_self hinf_pos) (Finset.inf'_le δ (Finset.mem_univ i))
      simpa only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using hδ i eps heps_pos heps_lt
    have hge := mem_limitHalfspace_iff.mp hz eps heps_pos
    exact (not_le_of_gt hsup_lt) hge
  · rintro ⟨i₀, hi₀_eq, hi₀_mul⟩
    rw [mem_limitHalfspace_iff]
    intro eps heps
    have hsq : |z.ofLp i₀ - x.ofLp i₀| ≤ |(z.ofLp i₀ - x.ofLp i₀) + eps * v.ofLp i₀| := by
      refine (sq_le_sq).mp ?_
      nlinarith [mul_nonneg heps.le hi₀_mul]
    have hnorm_eq : lpNorm ⊤ (x - z) = |z.ofLp i₀ - x.ofLp i₀| := by
      rw [← hi₀_eq, ← abs_neg, neg_sub]
    have hle_top : |(z.ofLp i₀ - x.ofLp i₀) + eps * v.ofLp i₀| ≤
        lpNorm ⊤ (x - eps • v - z) := by
      have hcoord : |(x - eps • v - z).ofLp i₀| =
          |(z.ofLp i₀ - x.ofLp i₀) + eps * v.ofLp i₀| := by
        rw [PiLp.sub_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ← abs_neg]
        congr 1; ring
      rw [← hcoord]
      exact abs_ofLp_le_lpNorm_top (x - eps • v - z) i₀
    linarith

/-- Counterexample refuting the unconstrained `p = ⊤` orthant-monotonicity claim: even with
`d = 2`, `x = 0`, and `v = EuclideanSpace.single 0 1 ∈ Metric.sphere 0 1`, the points
`z = (-1, 2) ∈ limitHalfspace ⊤ 0 v` and `z' = (-1, 0) ∉ limitHalfspace ⊤ 0 v` satisfy
`0 < v.ofLp i → 0 ≤ z'.ofLp i - z.ofLp i` and `v.ofLp i < 0 → z'.ofLp i - z.ofLp i ≤ 0` for all
coordinates `i`. -/
theorem not_orthant_monotone_top_unconstrained :
    ¬ ∀ (d : ℕ) (x v z z' : EuclideanSpace ℝ (Fin d)),
      v ∈ Metric.sphere 0 1 →
      (∀ i : Fin d, 0 < v.ofLp i → 0 ≤ z'.ofLp i - z.ofLp i) →
      (∀ i : Fin d, v.ofLp i < 0 → z'.ofLp i - z.ofLp i ≤ 0) →
      z ∈ limitHalfspace ⊤ x v → z' ∈ limitHalfspace ⊤ x v := by
  intro h
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), 2]
  let z' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), 0]
  have hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    simp [v, PiLp.norm_single]
  have hpos : ∀ i : Fin 2, 0 < v.ofLp i → 0 ≤ z'.ofLp i - z.ofLp i := fun i hi ↦ by
    fin_cases i
    · simp [z, z']
    · simp [v] at hi
  have hneg : ∀ i : Fin 2, v.ofLp i < 0 → z'.ofLp i - z.ofLp i ≤ 0 := fun i hi ↦ by
    fin_cases i
    · have hi0 : (1 : ℝ) < 0 := by simpa [v] using hi
      exact absurd hi0 (by norm_num)
    · simp [v] at hi
  have hz : z ∈ limitHalfspace ⊤ (0 : EuclideanSpace ℝ (Fin 2)) v := by
    refine (mem_limitHalfspace_top_iff_exists (d := 2) (by norm_num)).mpr ⟨1, ?_, ?_⟩
    · have hnorm : lpNorm ⊤ ((0 : EuclideanSpace ℝ (Fin 2)) - z) = 2 := by
        refine le_antisymm ((lpNorm_top_le_iff (by norm_num) _).mpr fun i ↦ ?_) ?_
        · fin_cases i <;> simp [z]
        · simpa [z] using abs_ofLp_le_lpNorm_top ((0 : EuclideanSpace ℝ (Fin 2)) - z) 1
      rw [hnorm]
      simp [z]
    · simp [v]
  have hz' : z' ∈ limitHalfspace ⊤ (0 : EuclideanSpace ℝ (Fin 2)) v := h 2 0 v z z' hv hpos hneg hz
  have h1 : lpNorm ⊤ ((0 : EuclideanSpace ℝ (Fin 2)) - z') ≤
      lpNorm ⊤ ((0 : EuclideanSpace ℝ (Fin 2)) - (1 : ℝ) • v - z') :=
    mem_limitHalfspace_iff.mp hz' 1 one_pos
  have hlhs : (1 : ℝ) ≤ lpNorm ⊤ ((0 : EuclideanSpace ℝ (Fin 2)) - z') := by
    simpa [z'] using abs_ofLp_le_lpNorm_top ((0 : EuclideanSpace ℝ (Fin 2)) - z') 0
  have hrhs_zero : (0 : EuclideanSpace ℝ (Fin 2)) - (1 : ℝ) • v - z' = 0 := by
    ext i
    fin_cases i <;> simp [v, z']
  rw [hrhs_zero, lpNorm_zero] at h1
  linarith

/-- Complement counterexample refuting the unconstrained `p = ⊤` antitone claim: swapping `z`
and `z'` in `not_orthant_monotone_top_unconstrained` gives `z ∉ limitHalfspace ⊤ 0 v` and
`z' ∈ limitHalfspace ⊤ 0 v` while all signed coordinate inequalities hold. -/
theorem not_orthant_antitone_compl_top_unconstrained :
    ¬ ∀ (d : ℕ) (x v z z' : EuclideanSpace ℝ (Fin d)),
      v ∈ Metric.sphere 0 1 →
      (∀ i : Fin d, 0 < v.ofLp i → z'.ofLp i - z.ofLp i ≤ 0) →
      (∀ i : Fin d, v.ofLp i < 0 → 0 ≤ z'.ofLp i - z.ofLp i) →
      z ∉ limitHalfspace ⊤ x v → z' ∉ limitHalfspace ⊤ x v := by
  intro h
  refine not_orthant_monotone_top_unconstrained fun d x v z z' hv hpos hneg hz ↦ ?_
  by_contra hz'
  exact h d x v z' z hv (fun i hi ↦ by linarith [hpos i hi])
    (fun i hi ↦ by linarith [hneg i hi]) hz' hz

/-- Repaired orthant monotonicity for all `1 ≤ p` (including `p = ⊤`): assuming additionally that
`v.ofLp i = 0 → z'.ofLp i = z.ofLp i`, any `z ∈ limitHalfspace p x v` shifts to
`z' ∈ limitHalfspace p x v`. -/
theorem mem_limitHalfspace_of_orthant_shift {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    {x v z z' : EuclideanSpace ℝ (Fin d)}
    (hpos : ∀ i : Fin d, 0 < v.ofLp i → 0 ≤ z'.ofLp i - z.ofLp i)
    (hneg : ∀ i : Fin d, v.ofLp i < 0 → z'.ofLp i - z.ofLp i ≤ 0)
    (hzero : ∀ i : Fin d, v.ofLp i = 0 → z'.ofLp i = z.ofLp i)
    (hz : z ∈ limitHalfspace p x v) : z' ∈ limitHalfspace p x v := by
  rcases ne_or_eq p ⊤ with hp_top | rfl
  · exact mem_limitHalfspace_of_orthant_shift_of_ne_top hp hp_top hpos hneg hz
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [mem_limitHalfspace_iff]; intro eps _
      have hx : x = 0 := Subsingleton.elim _ _
      have hv0 : v = 0 := Subsingleton.elim _ _
      have hz' : z' = 0 := Subsingleton.elim _ _
      simp [hx, hv0, hz']
    · obtain ⟨i₀, hi₀_eq, hi₀_mul⟩ :=
        (mem_limitHalfspace_top_iff_exists hd).mp hz
      let R : ℝ := lpNorm ⊤ (x - z)
      let R' : ℝ := lpNorm ⊤ (x - z')
      have hi₀_lower : R ≤ |x.ofLp i₀ - z'.ofLp i₀| := by
        change lpNorm ⊤ (x - z) ≤ |x.ofLp i₀ - z'.ofLp i₀|
        rw [← hi₀_eq]
        rcases lt_trichotomy (v.ofLp i₀) 0 with hv_neg | hv_zero | hv_pos
        · have hz_le : z.ofLp i₀ - x.ofLp i₀ ≤ 0 :=
            nonpos_of_mul_nonneg_left hi₀_mul hv_neg
          have hshift : z'.ofLp i₀ - x.ofLp i₀ ≤ z.ofLp i₀ - x.ofLp i₀ := by
            linarith [hneg i₀ hv_neg]
          rw [← abs_neg (x.ofLp i₀ - z.ofLp i₀), ← abs_neg (x.ofLp i₀ - z'.ofLp i₀),
            neg_sub, neg_sub, abs_of_nonpos hz_le, abs_of_nonpos (hshift.trans hz_le)]
          linarith
        · rw [hzero i₀ hv_zero]
        · have hz_ge : 0 ≤ z.ofLp i₀ - x.ofLp i₀ :=
            nonneg_of_mul_nonneg_left hi₀_mul hv_pos
          have hshift : z.ofLp i₀ - x.ofLp i₀ ≤ z'.ofLp i₀ - x.ofLp i₀ := by
            linarith [hpos i₀ hv_pos]
          rw [← abs_neg (x.ofLp i₀ - z.ofLp i₀), ← abs_neg (x.ofLp i₀ - z'.ofLp i₀),
            neg_sub, neg_sub, abs_of_nonneg hz_ge, abs_of_nonneg (hz_ge.trans hshift)]
          exact hshift
      have hi₀_mul' : 0 ≤ (z'.ofLp i₀ - x.ofLp i₀) * v.ofLp i₀ := by
        rcases lt_trichotomy (v.ofLp i₀) 0 with hv_neg | hv_zero | hv_pos
        · have hz_le : z.ofLp i₀ - x.ofLp i₀ ≤ 0 :=
            nonpos_of_mul_nonneg_left hi₀_mul hv_neg
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hneg i₀ hv_neg]) hv_neg.le
        · rw [hv_zero, mul_zero]
        · have hz_ge : 0 ≤ z.ofLp i₀ - x.ofLp i₀ :=
            nonneg_of_mul_nonneg_left hi₀_mul hv_pos
          exact mul_nonneg (by linarith [hpos i₀ hv_pos]) hv_pos.le
      refine (mem_limitHalfspace_top_iff_exists hd).mpr ?_
      rcases le_or_gt R' R with hR'R | hRR'
      · refine ⟨i₀, le_antisymm ?_ (hi₀_lower.trans' hR'R), hi₀_mul'⟩
        simpa only [PiLp.sub_apply] using abs_ofLp_le_lpNorm_top (x - z') i₀
      · have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
        have hsup' : R' = Finset.univ.sup' hne (fun i : Fin d ↦ |x.ofLp i - z'.ofLp i|) := by
          simpa only [R', PiLp.sub_apply] using lpNorm_top_eq_sup' hd (x - z')
        obtain ⟨j, _, hj_eq⟩ := Finset.exists_mem_eq_sup' hne
          (fun i : Fin d ↦ |x.ofLp i - z'.ofLp i|)
        have hj_gt : R < |x.ofLp j - z'.ofLp j| := by rwa [← hj_eq, ← hsup']
        have hz_le_R : |x.ofLp j - z.ofLp j| ≤ R := by
          simpa only [PiLp.sub_apply] using abs_ofLp_le_lpNorm_top (x - z) j
        have hvj_ne : v.ofLp j ≠ 0 := fun hv0 ↦ by
          rw [hzero j hv0] at hj_gt
          exact (not_lt_of_ge hz_le_R) hj_gt
        have hj_mul : 0 ≤ (z'.ofLp j - x.ofLp j) * v.ofLp j := by
          rcases lt_trichotomy (v.ofLp j) 0 with hv_neg | hv_zero | hv_pos
          · refine mul_nonneg_of_nonpos_of_nonpos ?_ hv_neg.le
            by_contra hgt
            push Not at hgt
            have h1 : 0 < z'.ofLp j - x.ofLp j := hgt
            have h2 : z'.ofLp j - x.ofLp j ≤ z.ofLp j - x.ofLp j := by linarith [hneg j hv_neg]
            have h3 : |x.ofLp j - z'.ofLp j| ≤ |x.ofLp j - z.ofLp j| := by
              rw [← abs_neg (x.ofLp j - z'.ofLp j), ← abs_neg (x.ofLp j - z.ofLp j),
                neg_sub, neg_sub, abs_of_pos h1, abs_of_pos (h1.trans_le h2)]
              exact h2
            linarith
          · exact absurd hv_zero hvj_ne
          · refine mul_nonneg ?_ hv_pos.le
            by_contra hlt
            push Not at hlt
            have h1 : 0 < x.ofLp j - z'.ofLp j := by linarith
            have h2 : x.ofLp j - z'.ofLp j ≤ x.ofLp j - z.ofLp j := by linarith [hpos j hv_pos]
            have h3 : |x.ofLp j - z'.ofLp j| ≤ |x.ofLp j - z.ofLp j| := by
              rw [abs_of_pos h1, abs_of_pos (h1.trans_le h2)]
              exact h2
            linarith
        exact ⟨j, hj_eq.symm.trans hsup'.symm, hj_mul⟩

/-- Repaired complement orthant monotonicity for all `1 ≤ p` (including `p = ⊤`): assuming
additionally that `v.ofLp i = 0 → z'.ofLp i = z.ofLp i`, any `z ∉ limitHalfspace p x v`
shifts to `z' ∉ limitHalfspace p x v`. -/
theorem notMem_limitHalfspace_of_orthant_shift {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    {x v z z' : EuclideanSpace ℝ (Fin d)}
    (hpos : ∀ i : Fin d, 0 < v.ofLp i → z'.ofLp i - z.ofLp i ≤ 0)
    (hneg : ∀ i : Fin d, v.ofLp i < 0 → 0 ≤ z'.ofLp i - z.ofLp i)
    (hzero : ∀ i : Fin d, v.ofLp i = 0 → z'.ofLp i = z.ofLp i)
    (hz : z ∉ limitHalfspace p x v) : z' ∉ limitHalfspace p x v := by
  intro hz'
  exact hz (mem_limitHalfspace_of_orthant_shift hp
    (fun i hi ↦ by linarith [hpos i hi]) (fun i hi ↦ by linarith [hneg i hi])
    (fun i hi ↦ (hzero i hi).symm) hz')

end OrthantMonotonicity

/-! ### 2. Boundary of a Limit $\ell_p$-Halfspace Has Measure Zero -/

section BoundaryMeasureZero

private lemma limitHalfspace_zero_dir {p : ℝ≥0∞} {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    limitHalfspace p x 0 = Set.univ := by
  ext z
  simp [mem_limitHalfspace_iff]

private lemma volume_frontier_limitHalfspace_of_ne_top {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) (hv : v ≠ 0) :
    MeasureTheory.volume (frontier (limitHalfspace p x v)) = 0 := by
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ Real.sign (v.ofLp i))
  have hinter : ∀ y ∈ limitHalfspace p x v, ∀ t : ℝ, 0 < t →
      y + t • w ∈ interior (limitHalfspace p x v) := by
    intro y hy t ht
    let B : Set (EuclideanSpace ℝ (Fin d)) :=
      {u | ∀ i : Fin d, |u.ofLp i - (y + t • w).ofLp i| < t}
    have hB_open : IsOpen B := by
      have hB_eq : B = ⋂ i : Fin d,
          (fun u : EuclideanSpace ℝ (Fin d) ↦ |u.ofLp i - (y + t • w).ofLp i|) ⁻¹'
            Set.Iio t := by
        ext u; simp [B]
      rw [hB_eq]
      refine isOpen_iInter_of_finite fun i ↦ isOpen_Iio.preimage ?_
      exact ((PiLp.continuous_apply 2 _ i).sub continuous_const).abs
    have hB_mem : y + t • w ∈ B := fun i ↦ by simpa [sub_self, abs_zero] using ht
    have hB_sub : B ⊆ limitHalfspace p x v := fun u hu ↦ by
      refine mem_limitHalfspace_of_orthant_shift_of_ne_top hp hp_top ?_ ?_ hy
      · intro i hvi
        have hw_i : w.ofLp i = 1 := Real.sign_of_pos hvi
        have hui := abs_lt.mp (hu i)
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hw_i, mul_one] at hui
        linarith [hui.1]
      · intro i hvi
        have hw_i : w.ofLp i = -1 := Real.sign_of_neg hvi
        have hui := abs_lt.mp (hu i)
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hw_i, mul_neg_one] at hui
        linarith [hui.2]
    exact mem_interior.mpr ⟨B, hB_sub, hB_open, hB_mem⟩
  let F : Set (EuclideanSpace ℝ (Fin d)) := frontier (limitHalfspace p x v)
  have hF_closed : IsClosed F := isClosed_frontier
  have hslice_subsingleton : ∀ y₀ : EuclideanSpace ℝ (Fin d),
      Set.Subsingleton {s : ℝ | y₀ + s • w ∈ F} := by
    intro y₀ s₁ hs₁ s₂ hs₂
    have hordered : ∀ {a b : ℝ}, y₀ + a • w ∈ F → y₀ + b • w ∈ F → a < b → False := by
      intro a b ha hb hab
      have ha' : y₀ + a • w ∈ frontier (limitHalfspace p x v) := ha
      have hb' : y₀ + b • w ∈ frontier (limitHalfspace p x v) := hb
      rw [(isClosed_limitHalfspace hp x v).frontier_eq] at ha' hb'
      have heq : y₀ + b • w = (y₀ + a • w) + (b - a) • w := by module
      have hint : y₀ + b • w ∈ interior (limitHalfspace p x v) := by
        rw [heq]
        exact hinter _ ha'.1 (b - a) (sub_pos.mpr hab)
      exact hb'.2 hint
    rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
    · exact False.elim (hordered hs₁ hs₂ hlt)
    · rfl
    · exact False.elim (hordered hs₂ hs₁ hgt)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, v.ofLp i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (by ext i; exact hall i)
  have hw₀ : w.ofLp i₀ ≠ 0 := Real.sign_eq_zero_iff.not.mpr hi₀
  let e : (Fin d → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm
  let Tmap : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun y ↦ Function.update y i₀ 0 + (y i₀) • w.ofLp
      map_add' := fun y₁ y₂ ↦ by
        ext i
        by_cases hi : i = i₀
        · subst hi
          simp only [Pi.add_apply, Pi.smul_apply, Function.update_self, smul_eq_mul]
          ring
        · simp only [Pi.add_apply, Pi.smul_apply, Function.update_of_ne hi, smul_eq_mul]
          ring
      map_smul' := fun c y ↦ by
        ext i
        by_cases hi : i = i₀
        · subst hi
          simp only [Pi.add_apply, Pi.smul_apply, Function.update_self, smul_eq_mul,
            RingHom.id_apply]
          ring
        · simp only [Pi.add_apply, Pi.smul_apply, Function.update_of_ne hi, smul_eq_mul,
            RingHom.id_apply]
          ring }
  let Smap : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun u j ↦ if j = i₀ then u i₀ / w.ofLp i₀ else u j - (u i₀ / w.ofLp i₀) * w.ofLp j
      map_add' := fun u₁ u₂ ↦ by
        ext j
        by_cases hj : j = i₀
        · simp only [Pi.add_apply, ite_eq_left hj]
          ring
        · simp only [Pi.add_apply, ite_eq_right hj]
          ring
      map_smul' := fun c u ↦ by
        ext j
        by_cases hj : j = i₀
        · simp only [Pi.smul_apply, ite_eq_left hj, smul_eq_mul, RingHom.id_apply]
          ring
        · simp only [Pi.smul_apply, ite_eq_right hj, smul_eq_mul, RingHom.id_apply]
          ring }
  let T : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    { toLinearMap := Tmap
      invFun := Smap
      left_inv := fun y ↦ by
        ext j
        by_cases hj : j = i₀
        · subst hj; simp [Tmap, Smap, hw₀]
        · simp [Tmap, Smap, hj, hw₀]
      right_inv := fun u ↦ by
        ext j
        by_cases hj : j = i₀
        · subst hj; simp [Tmap, Smap, div_mul_cancel₀ _ hw₀]
        · simp [Tmap, Smap, hj] }
  let G : Set (Fin d → ℝ) := T ⁻¹' (e ⁻¹' F)
  have hG_meas : MeasurableSet G :=
    (hF_closed.preimage (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.continuous_of_finiteDimensional
      |>.preimage (T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)).continuous_of_finiteDimensional).measurableSet
  have hvol_F : MeasureTheory.volume F = MeasureTheory.volume (e ⁻¹' F) := by
    have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
    have he_eq : e ⁻¹' F = MeasurableEquiv.toLp 2 (Fin d → ℝ) ⁻¹' F := rfl
    rw [he_eq]
    exact (hmp.measure_preimage hF_closed.measurableSet.nullMeasurableSet).symm
  have hvol_eF : MeasureTheory.volume (e ⁻¹' F) =
      ENNReal.ofReal |LinearMap.det (T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))| *
        MeasureTheory.volume G := by
    have hpre : T.symm ⁻¹' G = e ⁻¹' F := by
      ext u; simp [G]
    rw [← hpre]
    simpa only [LinearEquiv.symm_symm] using
      (MeasureTheory.Measure.addHaar_preimage_linearEquiv
        (volume : Measure (Fin d → ℝ)) T.symm G)
  have hvol_G : MeasureTheory.volume G = 0 := by
    rw [← MeasureTheory.lintegral_indicator_one hG_meas, MeasureTheory.volume_pi]
    have hlmarg : ∫⁻ y : Fin d → ℝ, G.indicator 1 y
          ∂(Measure.pi fun _ ↦ (volume : Measure ℝ)) =
        ∫⁻ _ : Fin d → ℝ, (0 : ℝ≥0∞) ∂(Measure.pi fun _ ↦ (volume : Measure ℝ)) := by
      refine MeasureTheory.lintegral_eq_of_lmarginal_eq {i₀}
        (measurable_const.indicator hG_meas) measurable_const ?_
      simp_rw [MeasureTheory.lmarginal_singleton]
      ext y
      have hslice_eq : {s : ℝ | Function.update y i₀ s ∈ G} =
          {s : ℝ | e (Function.update y i₀ 0) + s • w ∈ F} := by
        ext s
        simp only [Set.mem_ofPred_eq, G, Set.mem_preimage]
        have he_upd : e (T (Function.update y i₀ s)) = e (Function.update y i₀ 0) + s • w := by
          ext j
          by_cases hj : j = i₀
          · subst hj; simp [e, T, Tmap, w, Function.update_self]
          · simp [e, T, Tmap, w, hj, Function.update_of_ne]
        rw [he_upd]
      have hslice_null : MeasureTheory.volume {s : ℝ | Function.update y i₀ s ∈ G} = 0 := by
        rw [hslice_eq]
        exact (hslice_subsingleton _).measure_zero volume
      have hupd_meas : Measurable (fun s : ℝ ↦ Function.update y i₀ s) :=
        ((continuous_update i₀).comp (continuous_const.prodMk continuous_id)).measurable
      have hmeas_slice : MeasurableSet {s : ℝ | Function.update y i₀ s ∈ G} :=
        hG_meas.preimage hupd_meas
      have h_ind : (fun s : ℝ ↦ G.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) (Function.update y i₀ s)) =
          ({s : ℝ | Function.update y i₀ s ∈ G}).indicator 1 := by
        ext s; simp [Set.indicator]
      change ∫⁻ s : ℝ, G.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) (Function.update y i₀ s) ∂volume =
        ∫⁻ _ : ℝ, (0 : ℝ≥0∞) ∂volume
      rw [h_ind, MeasureTheory.lintegral_indicator_one hmeas_slice, hslice_null]
      simp
    rw [hlmarg, lintegral_zero]
  rw [hvol_F, hvol_eF, hvol_G, mul_zero]

private lemma volume_frontier_limitHalfspace_top {d : ℕ} (x v : EuclideanSpace ℝ (Fin d))
    (hv : v ≠ 0) : MeasureTheory.volume (frontier (limitHalfspace ⊤ x v)) = 0 := by
  have hd : 0 < d := by
    by_contra h
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos h
    subst hd0
    exact hv (Subsingleton.elim v 0)
  have htrans : limitHalfspace ⊤ x v = (Homeomorph.addRight (-x)) ⁻¹' limitHalfspace ⊤ 0 v := by
    ext z
    simp only [Set.mem_preimage, Homeomorph.coe_addRight, ← sub_eq_add_neg]
    exact mem_limitHalfspace_iff_sub_zero ⊤
  have hfront : frontier (limitHalfspace ⊤ x v) =
      (fun z : EuclideanSpace ℝ (Fin d) ↦ z + (-x)) ⁻¹' frontier (limitHalfspace ⊤ 0 v) := by
    rw [htrans, ← Homeomorph.preimage_frontier]
    rfl
  rw [hfront, measure_preimage_add_right]
  let L : Fin d → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := fun i ↦
    (LinearMap.proj i).comp (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap
  have hL_apply : ∀ i (y : EuclideanSpace ℝ (Fin d)), L i y = y.ofLp i := fun _ _ ↦ rfl
  let badZero : Fin d → Submodule ℝ (EuclideanSpace ℝ (Fin d)) := fun i ↦ LinearMap.ker (L i)
  let badEq : Fin d → Fin d → Submodule ℝ (EuclideanSpace ℝ (Fin d)) := fun i j ↦
    LinearMap.ker (L i - L j)
  let badNeg : Fin d → Fin d → Submodule ℝ (EuclideanSpace ℝ (Fin d)) := fun i j ↦
    LinearMap.ker (L i + L j)
  have hker_ne : ∀ {f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ} {i : Fin d},
      f (EuclideanSpace.single i 1) = 1 → LinearMap.ker f ≠ ⊤ := fun {f i} hf htop ↦
    one_ne_zero (hf.symm.trans (LinearMap.mem_ker.mp (htop.symm ▸ Submodule.mem_top)))
  have hbadZero_ne : ∀ i : Fin d, badZero i ≠ ⊤ := fun i ↦
    hker_ne (i := i) (by simp [hL_apply])
  have hbadEq_ne : ∀ i j : Fin d, i ≠ j → badEq i j ≠ ⊤ := fun i j hij ↦
    hker_ne (i := i) (by simp [hL_apply, hij.symm])
  have hbadNeg_ne : ∀ i j : Fin d, i ≠ j → badNeg i j ≠ ⊤ := fun i j hij ↦
    hker_ne (i := i) (by simp [hL_apply, hij.symm])
  let bad : Set (EuclideanSpace ℝ (Fin d)) :=
    (⋃ i : Fin d, (badZero i : Set (EuclideanSpace ℝ (Fin d)))) ∪
      (⋃ (i : Fin d) (j : Fin d) (_ : i ≠ j),
        (badEq i j : Set (EuclideanSpace ℝ (Fin d))) ∪
          (badNeg i j : Set (EuclideanSpace ℝ (Fin d))))
  have hbad_null : MeasureTheory.volume bad = 0 := by
    refine measure_union_null (measure_iUnion_null fun i ↦ ?_) (measure_iUnion_null fun i ↦
      measure_iUnion_null fun j ↦ measure_iUnion_null fun hij ↦ measure_union_null ?_ ?_)
    · exact MeasureTheory.Measure.addHaar_submodule volume (badZero i) (hbadZero_ne i)
    · exact MeasureTheory.Measure.addHaar_submodule volume (badEq i j) (hbadEq_ne i j hij)
    · exact MeasureTheory.Measure.addHaar_submodule volume (badNeg i j) (hbadNeg_ne i j hij)
  have hsub_bad : frontier (limitHalfspace ⊤ 0 v) ⊆ bad := by
    intro y hy
    by_contra hy_not
    have hy_not_zero : ∀ i : Fin d, y.ofLp i ≠ 0 := fun i hi ↦
      hy_not (Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨i, by
        simpa [badZero, hL_apply] using hi⟩))
    have hy_not_abs_eq : ∀ i j : Fin d, i ≠ j → |y.ofLp i| ≠ |y.ofLp j| := fun i j hij habs ↦ by
      rcases abs_eq_abs.mp habs with h_eq | h_neg
      · exact hy_not (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j,
          Set.mem_iUnion.mpr ⟨hij, Set.mem_union_left _ (by
            simpa [badEq, hL_apply, sub_eq_zero] using h_eq)⟩⟩⟩))
      · exact hy_not (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j,
          Set.mem_iUnion.mpr ⟨hij, Set.mem_union_right _ (by
            simpa [badNeg, hL_apply, add_eq_zero_iff_eq_neg] using h_neg)⟩⟩⟩))
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hne (fun i : Fin d ↦ |y.ofLp i|)
    have hi₀_gt : ∀ j : Fin d, j ≠ i₀ → |y.ofLp j| < |y.ofLp i₀| := fun j hj ↦
      lt_of_le_of_ne (hi₀_eq ▸ Finset.le_sup' (fun i : Fin d ↦ |y.ofLp i|) (Finset.mem_univ j))
        (hy_not_abs_eq j i₀ hj)
    let U : Set (EuclideanSpace ℝ (Fin d)) :=
      {u | (∀ j : Fin d, j ≠ i₀ → |u.ofLp j| < |u.ofLp i₀|) ∧
        (0 < y.ofLp i₀ → 0 < u.ofLp i₀) ∧ (y.ofLp i₀ < 0 → u.ofLp i₀ < 0)}
    have hU_open : IsOpen U := by
      have hU_eq : U = (⋂ (j : Fin d), ⋂ (_ : j ≠ i₀),
          {u : EuclideanSpace ℝ (Fin d) | |u.ofLp j| < |u.ofLp i₀|}) ∩
          ({u : EuclideanSpace ℝ (Fin d) | 0 < y.ofLp i₀ → 0 < u.ofLp i₀} ∩
            {u : EuclideanSpace ℝ (Fin d) | y.ofLp i₀ < 0 → u.ofLp i₀ < 0}) := by
        ext u; simp [U]
      rw [hU_eq]
      refine IsOpen.inter (isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun _ ↦
        isOpen_lt (PiLp.continuous_apply 2 _ j).abs (PiLp.continuous_apply 2 _ i₀).abs) ?_
      refine IsOpen.inter ?_ ?_
      · by_cases hy_pos : 0 < y.ofLp i₀
        · simpa [hy_pos] using isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i₀)
        · simp [hy_pos]
      · by_cases hy_neg : y.ofLp i₀ < 0
        · simpa [hy_neg] using isOpen_lt (PiLp.continuous_apply 2 _ i₀) continuous_const
        · simp [hy_neg]
    have hyU : y ∈ U := ⟨hi₀_gt, fun h ↦ h, fun h ↦ h⟩
    have hu_iff : ∀ u ∈ U, u ∈ limitHalfspace ⊤ 0 v ↔ 0 ≤ u.ofLp i₀ * v.ofLp i₀ := fun u hu ↦ by
      rw [mem_limitHalfspace_top_iff_exists hd]
      constructor
      · rintro ⟨j, hj_eq, hj_mul⟩
        have hji : j = i₀ := by
          by_contra hj_ne
          have hlt := hu.1 j hj_ne
          have hle : |(0 - u).ofLp i₀| ≤ lpNorm ⊤ (0 - u) := abs_ofLp_le_lpNorm_top (0 - u) i₀
          have hle' : |u.ofLp i₀| ≤ lpNorm ⊤ (-u) := by
            simpa only [zero_sub, PiLp.neg_apply, abs_neg] using hle
          have hj_eq' : |u.ofLp j| = lpNorm ⊤ (-u) := by
            simpa only [PiLp.zero_apply, zero_sub, abs_neg] using hj_eq
          linarith
        subst hji
        simpa using hj_mul
      · intro hu_mul
        refine ⟨i₀, ?_, by simpa using hu_mul⟩
        have hsup : lpNorm ⊤ ((0 : EuclideanSpace ℝ (Fin d)) - u) = |u.ofLp i₀| := by
          rw [lpNorm_top_eq_sup' hd]
          refine le_antisymm (Finset.sup'_le hne _ fun j _ ↦ ?_) ?_
          · by_cases hj : j = i₀
            · subst hj; simp
            · simp only [zero_sub, PiLp.neg_apply, abs_neg]
              exact (hu.1 j hj).le
          · have hle := Finset.le_sup' (fun j : Fin d ↦ |(0 - u).ofLp j|) (Finset.mem_univ i₀)
            simpa only [zero_sub, PiLp.neg_apply, abs_neg] using hle
        rw [hsup]
        simp
    rcases le_or_gt 0 (y.ofLp i₀ * v.ofLp i₀) with hy_mul | hy_mul
    · have hU_sub : U ⊆ limitHalfspace ⊤ 0 v := fun u hu ↦ (hu_iff u hu).mpr (by
        rcases lt_trichotomy (y.ofLp i₀) 0 with hy_neg | hy_zero | hy_pos
        · have hv_le : v.ofLp i₀ ≤ 0 := nonpos_of_mul_nonneg_right hy_mul hy_neg
          exact mul_nonneg_of_nonpos_of_nonpos (hu.2.2 hy_neg).le hv_le
        · exact absurd hy_zero (hy_not_zero i₀)
        · have hv_ge : 0 ≤ v.ofLp i₀ := nonneg_of_mul_nonneg_right hy_mul hy_pos
          exact mul_nonneg (hu.2.1 hy_pos).le hv_ge)
      have hy_int : y ∈ interior (limitHalfspace ⊤ 0 v) :=
        mem_interior.mpr ⟨U, hU_sub, hU_open, hyU⟩
      exact ((isClosed_limitHalfspace le_top 0 v).frontier_eq ▸ hy).2 hy_int
    · have hU_disj : Disjoint U (limitHalfspace ⊤ 0 v) := Set.disjoint_left.mpr fun u hu hum ↦ by
        have hu_mul := (hu_iff u hu).mp hum
        rcases lt_trichotomy (y.ofLp i₀) 0 with hy_neg | hy_zero | hy_pos
        · have hv_pos : 0 < v.ofLp i₀ := pos_of_mul_neg_right hy_mul hy_neg.le
          have hu_neg : u.ofLp i₀ < 0 := hu.2.2 hy_neg
          linarith [mul_neg_of_neg_of_pos hu_neg hv_pos]
        · exact absurd hy_zero (hy_not_zero i₀)
        · have hv_neg : v.ofLp i₀ < 0 := neg_of_mul_neg_right hy_mul hy_pos.le
          have hu_pos : 0 < u.ofLp i₀ := hu.2.1 hy_pos
          linarith [mul_neg_of_pos_of_neg hu_pos hv_neg]
      have hy_not_clos : y ∉ closure (limitHalfspace ⊤ 0 v) := fun hy_c ↦ by
        obtain ⟨u, hu_U, hu_mem⟩ := mem_closure_iff.mp hy_c U hU_open hyU
        exact (Set.disjoint_left.mp hU_disj) hu_U hu_mem
      exact hy_not_clos (frontier_subset_closure hy)
  exact measure_mono_null hsub_bad hbad_null

/-- For every `1 ≤ p` and all `x v : EuclideanSpace ℝ (Fin d)`, the topological frontier of
`limitHalfspace p x v` has Lebesgue measure zero. -/
theorem volume_frontier_limitHalfspace {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    (x v : EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.volume (frontier (limitHalfspace p x v)) = 0 := by
  by_cases hv : v = 0
  · subst hv
    rw [limitHalfspace_zero_dir, frontier_univ, measure_empty]
  · rcases ne_or_eq p ⊤ with hp_top | rfl
    · exact volume_frontier_limitHalfspace_of_ne_top hp hp_top x v hv
    · exact volume_frontier_limitHalfspace_top x v hv

end BoundaryMeasureZero

/-! ### 3. Continuity of Halfspace Mass Under Translation -/

section ContinuityOfMass

/-- For any mass distribution `μ`, `1 ≤ p`, and direction `v`, the real-valued mass
`x ↦ μ.real (limitHalfspace p x v)` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_measureReal_limitHalfspace {d : ℕ}
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsMassDistribution μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (v : EuclideanSpace ℝ (Fin d)) :
    Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ μ.real (limitHalfspace p x v) := by
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  refine continuous_iff_seqContinuous.mpr fun x_seq x hx ↦ ?_
  let F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun n ↦ (limitHalfspace p (x_seq n) v).indicator (fun _ ↦ (1 : ℝ))
  let f : EuclideanSpace ℝ (Fin d) → ℝ :=
    (limitHalfspace p x v).indicator (fun _ ↦ (1 : ℝ))
  have hF_meas : ∀ n : ℕ, MeasureTheory.AEStronglyMeasurable (F n) μ := fun n ↦
    (measurable_const.indicator (measurableSet_limitHalfspace hp (x_seq n) v)).aestronglyMeasurable
  have hbound_int : MeasureTheory.Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) μ :=
    integrable_const 1
  have hbound : ∀ n : ℕ, ∀ᵐ z ∂μ, ‖F n z‖ ≤ (1 : ℝ) := fun n ↦
    Eventually.of_forall fun z ↦ by
      by_cases hz : z ∈ limitHalfspace p (x_seq n) v <;> simp [F, hz]
  have hfrontier_null : μ (frontier (limitHalfspace p x v)) = 0 :=
    hμ.absolutelyContinuous (volume_frontier_limitHalfspace hp x v)
  have hlim : ∀ᵐ z ∂μ, Filter.Tendsto (fun n ↦ F n z) Filter.atTop (𝓝 (f z)) := by
    have hae : ∀ᵐ z ∂μ, z ∉ frontier (limitHalfspace p x v) := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hfrontier_null
    filter_upwards [hae] with z hz
    have hfront_eq : frontier (limitHalfspace p x v) =
        limitHalfspace p x v \ interior (limitHalfspace p x v) :=
      (isClosed_limitHalfspace hp x v).frontier_eq
    rw [hfront_eq] at hz
    by_cases hmem : z ∈ limitHalfspace p x v
    · have hz_int : z ∈ interior (limitHalfspace p x v) := by
        by_contra hnot
        exact hz ⟨hmem, hnot⟩
      have hnhds : limitHalfspace p x v ∈ 𝓝 z := mem_interior_iff_mem_nhds.mp hz_int
      have hshift_tendsto : Filter.Tendsto (fun n ↦ x - x_seq n + z) Filter.atTop (𝓝 z) := by
        simpa only [sub_self, zero_add] using
          (tendsto_const_nhds (x := x).sub hx).add (tendsto_const_nhds (x := z))
      have hevent : ∀ᶠ n in Filter.atTop, z ∈ limitHalfspace p (x_seq n) v := by
        filter_upwards [hshift_tendsto.eventually hnhds] with n hn
        have hn_sub : (x - x_seq n + z) - x ∈ limitHalfspace p 0 v :=
          (mem_limitHalfspace_iff_sub_zero p).mp hn
        refine (mem_limitHalfspace_iff_sub_zero p).mpr ?_
        simpa only [show x - x_seq n + z - x = z - x_seq n by abel] using hn_sub
      have hevent_eq : ∀ᶠ n in Filter.atTop, F n z = f z := by
        filter_upwards [hevent] with n hn
        simp [F, f, hn, hmem]
      exact tendsto_const_nhds.congr' (hevent_eq.mono fun _ h ↦ h.symm)
    · obtain ⟨eps, heps, hlt⟩ : ∃ eps : ℝ, 0 < eps ∧
          lpNorm p (x - eps • v - z) < lpNorm p (x - z) := by
        by_contra hno
        push Not at hno
        exact hmem (mem_limitHalfspace_iff.mpr hno)
      have ht1 : Filter.Tendsto (fun n ↦ lpNorm p (x_seq n - eps • v - z))
          Filter.atTop (𝓝 (lpNorm p (x - eps • v - z))) :=
        ((continuous_lpNorm hp).comp
          ((continuous_id.sub continuous_const).sub continuous_const)).continuousAt.tendsto.comp
          hx
      have ht2 : Filter.Tendsto (fun n ↦ lpNorm p (x_seq n - z))
          Filter.atTop (𝓝 (lpNorm p (x - z))) :=
        ((continuous_lpNorm hp).comp (continuous_id.sub continuous_const)).continuousAt.tendsto.comp
          hx
      have hsub_tendsto : Filter.Tendsto
          (fun n ↦ lpNorm p (x_seq n - z) - lpNorm p (x_seq n - eps • v - z))
          Filter.atTop (𝓝 (lpNorm p (x - z) - lpNorm p (x - eps • v - z))) := ht2.sub ht1
      have hevent_lt : ∀ᶠ n in Filter.atTop,
          lpNorm p (x_seq n - eps • v - z) < lpNorm p (x_seq n - z) := by
        filter_upwards [hsub_tendsto.eventually (isOpen_Ioi.mem_nhds (sub_pos.mpr hlt))] with n hn
        linarith
      have hevent_eq : ∀ᶠ n in Filter.atTop, F n z = f z := by
        filter_upwards [hevent_lt] with n hn
        have hnot_n : z ∉ limitHalfspace p (x_seq n) v :=
          fun hmem_n ↦ (not_le_of_gt hn) (mem_limitHalfspace_iff.mp hmem_n eps heps)
        simp [F, f, hnot_n, hmem]
      exact tendsto_const_nhds.congr' (hevent_eq.mono fun _ h ↦ h.symm)
  have htendsto_int := MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun _ ↦ (1 : ℝ)) hF_meas hbound_int hbound hlim
  have h_eq_seq : ∀ n : ℕ, ∫ z, F n z ∂μ = μ.real (limitHalfspace p (x_seq n) v) := fun n ↦
    MeasureTheory.integral_indicator_one (measurableSet_limitHalfspace hp (x_seq n) v)
  have h_eq_lim : ∫ z, f z ∂μ = μ.real (limitHalfspace p x v) :=
    MeasureTheory.integral_indicator_one (measurableSet_limitHalfspace hp x v)
  change Filter.Tendsto (fun n ↦ μ.real (limitHalfspace p (x_seq n) v))
    Filter.atTop (𝓝 (μ.real (limitHalfspace p x v)))
  simpa only [h_eq_seq, h_eq_lim] using htendsto_int

/-- For any mass distribution `μ`, `1 ≤ p`, and direction `v`, the `ℝ≥0∞`-valued mass
`x ↦ μ (limitHalfspace p x v)` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_measure_limitHalfspace {d : ℕ}
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsMassDistribution μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (v : EuclideanSpace ℝ (Fin d)) :
    Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ μ (limitHalfspace p x v) := by
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ μ (limitHalfspace p x v)) =
      fun x ↦ ENNReal.ofReal (μ.real (limitHalfspace p x v)) := by
    ext x
    rw [MeasureTheory.measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  rw [heq]
  exact ENNReal.continuous_ofReal.comp (continuous_measureReal_limitHalfspace hμ hp v)

/-- For any mass distribution `μ`, `1 ≤ p`, and `x v : EuclideanSpace ℝ (Fin d)`, the measure
`μ (limitHalfspace p y v)` tends to `μ (limitHalfspace p x v)` as `y → x`. -/
theorem tendsto_measure_limitHalfspace {d : ℕ}
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsMassDistribution μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (v x : EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto (fun y : EuclideanSpace ℝ (Fin d) ↦ μ (limitHalfspace p y v))
      (𝓝 x) (𝓝 (μ (limitHalfspace p x v))) :=
  (continuous_measure_limitHalfspace hμ hp v).tendsto x

end ContinuityOfMass

/-! ### 4. Openness of Low-Mass Direction Sets -/

section PullingDirectionsOpen

private lemma limsup_measure_le {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    [MeasureTheory.IsFiniteMeasure μ] {A : ℕ → Set α} (hA : ∀ n : ℕ, MeasurableSet (A n)) :
    Filter.limsup (fun n ↦ μ (A n)) Filter.atTop ≤ μ (Filter.limsup A Filter.atTop) := by
  let B : ℕ → Set α := fun n ↦ ⋃ i ≥ n, A i
  have hB_meas : ∀ n : ℕ, MeasurableSet (B n) := fun n ↦
    MeasurableSet.biUnion (Set.to_countable _) fun i _ ↦ hA i
  have hB_anti : Antitone B := fun m n hmn ↦
    Set.iUnion₂_mono' fun i hi ↦ ⟨i, hmn.trans hi, Subset.rfl⟩
  have htendsto : Filter.Tendsto (fun n ↦ μ (B n)) Filter.atTop (𝓝 (μ (⋂ n : ℕ, B n))) :=
    MeasureTheory.tendsto_measure_iInter_atTop (fun n ↦ (hB_meas n).nullMeasurableSet)
      hB_anti ⟨0, measure_ne_top μ _⟩
  have hle_iInf : ⨅ n : ℕ, μ (B n) ≤ μ (⋂ n : ℕ, B n) :=
    ge_of_tendsto htendsto (Eventually.of_forall fun n ↦ iInf_le (fun m ↦ μ (B m)) n)
  have hlim_eq : (⋂ n : ℕ, B n) = Filter.limsup A Filter.atTop := by
    simpa [B] using (Filter.limsup_eq_iInf_iSup_of_nat (u := A)).symm
  calc Filter.limsup (fun n ↦ μ (A n)) Filter.atTop
      = ⨅ n : ℕ, ⨆ i ≥ n, μ (A i) := Filter.limsup_eq_iInf_iSup_of_nat
    _ ≤ ⨅ n : ℕ, μ (B n) :=
        iInf_mono fun n ↦ iSup₂_le fun i hi ↦
          measure_mono (Set.subset_iUnion₂_of_subset i hi Subset.rfl)
    _ ≤ μ (⋂ n : ℕ, B n) := hle_iInf
    _ = μ (Filter.limsup A Filter.atTop) := by rw [hlim_eq]

private lemma isOpen_ambient_setOf_measureReal_limitHalfspace_lt {d : ℕ}
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsMassDistribution μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    IsOpen {v : EuclideanSpace ℝ (Fin d) | μ.real (limitHalfspace p x v) < t} := by
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  rw [← isClosed_compl_iff, ← isSeqClosed_iff_isClosed]
  intro v_seq v₀ hv_mem hv_lim
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hv_mem ⊢
  let A : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ limitHalfspace p x (v_seq n)
  have hsub : Filter.limsup A Filter.atTop ⊆ limitHalfspace p x v₀ := by
    intro z hz
    rw [mem_limitHalfspace_iff]
    intro eps heps
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hz
    have hfreq : ∃ᶠ n in Filter.atTop, z ∈ A n :=
      Filter.frequently_atTop.mpr fun N ↦ by
        have hzN := Set.mem_iInter.mp hz N
        rw [Set.iSup_eq_iUnion, Set.mem_iUnion] at hzN
        obtain ⟨i, hi⟩ := hzN
        rw [Set.iSup_eq_iUnion, Set.mem_iUnion] at hi
        exact ⟨i, hi.1, hi.2⟩
    have hfreq_le : ∃ᶠ n in Filter.atTop,
        lpNorm p (x - z) ≤ lpNorm p (x - eps • v_seq n - z) :=
      hfreq.mono fun n hn ↦ mem_limitHalfspace_iff.mp hn eps heps
    have htendsto : Filter.Tendsto (fun n ↦ lpNorm p (x - eps • v_seq n - z))
        Filter.atTop (𝓝 (lpNorm p (x - eps • v₀ - z))) := by
      have hcont : Continuous fun w : EuclideanSpace ℝ (Fin d) ↦ lpNorm p (x - eps • w - z) := by
        fun_prop
      exact hcont.continuousAt.tendsto.comp hv_lim
    by_contra hlt
    push Not at hlt
    have hevent : ∀ᶠ n in Filter.atTop, lpNorm p (x - eps • v_seq n - z) < lpNorm p (x - z) :=
      htendsto.eventually (isOpen_Iio.mem_nhds hlt)
    obtain ⟨n, hn_lt, hn_le⟩ := (hevent.and_frequently hfreq_le).exists
    exact (not_le_of_gt hn_lt) hn_le
  have hle_limsup : ENNReal.ofReal t ≤ Filter.limsup (fun n ↦ μ (A n)) Filter.atTop := by
    have hconst : ∀ n : ℕ, ENNReal.ofReal t ≤ μ (A n) := fun n ↦
      (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mpr (hv_mem n)
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact le_iInf fun n ↦ le_iSup₂_of_le n le_rfl (hconst n)
  have hle_mu : ENNReal.ofReal t ≤ μ (limitHalfspace p x v₀) :=
    hle_limsup.trans ((limsup_measure_le fun n ↦ measurableSet_limitHalfspace hp x (v_seq n)).trans
      (measure_mono hsub))
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mp hle_mu

/-- For any mass distribution `μ`, `1 ≤ p`, `x : EuclideanSpace ℝ (Fin d)`, and `t : ℝ`, the
set of unit directions `{v : Metric.sphere 0 1 | μ.real (limitHalfspace p x v.1) < t}` is open
in `Metric.sphere 0 1`. -/
theorem isOpen_setOf_measureReal_limitHalfspace_lt {d : ℕ}
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsMassDistribution μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    IsOpen {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
      μ.real (limitHalfspace p x v.1) < t} :=
  (isOpen_ambient_setOf_measureReal_limitHalfspace_lt hμ hp x t).preimage continuous_subtype_val

/-- For any mass distribution `μ`, `1 ≤ p`, `x : EuclideanSpace ℝ (Fin d)`, and `t : ℝ`, the
set of unit directions `{v : Metric.sphere 0 1 | μ.real (limitHalfspace p x (-v.1)) < t}` is
open in `Metric.sphere 0 1`. -/
theorem isOpen_setOf_measureReal_limitHalfspace_neg_lt {d : ℕ}
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsMassDistribution μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    IsOpen {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
      μ.real (limitHalfspace p x (-v.1)) < t} :=
  (isOpen_ambient_setOf_measureReal_limitHalfspace_lt hμ hp x t).preimage
    (continuous_neg.comp continuous_subtype_val)

end PullingDirectionsOpen

end Papers.arxiv_2503_16089
