module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomohiro Hayashi, Shigeru Yamagami,
   "Möbius transformation and the integral representation of endofunctions", arXiv:2504.07617v2,
   https://arxiv.org/abs/2504.07617v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Separable
public import Papers.arxiv_2504_07617.BoundaryPositivity
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Rational Endofunctions and Representing Measures

This module formalizes under standard Lean axioms the classification and integral
representation of real and non-real rational endofunctions on $\mathbb{C}_+$ from Section 3 of
the paper.

## Main declarations

* `Papers.«arxiv-2504.07617».ratEval`: evaluation $z \mapsto P(z) / Q(z)$ of a complex rational
  function.
* `Papers.«arxiv-2504.07617».real_rational_endofunction_structure`: necessity theorem showing
  that a rational endofunction $P / Q$ (with $Q$ monic and $P, Q$ coprime) whose boundary support
  is proper has real coefficients, simple real poles, $\deg P \le \deg Q + 1$, and partial
  fraction decomposition $a z + b + \sum_{s \in S} c_s / (s - z)$ with $a \ge 0$, $c_s > 0$,
  and $a > 0 \lor S \neq \emptyset$.
* `Papers.«arxiv-2504.07617».isEndofunction_and_representingMeasure_real_rational`: sufficiency
  and exact representing measure $a\,\delta_\infty + \sum_{s \in S} \frac{c_s}{1 + s^2} \delta_s$
  with real constant $\mathrm{Re}\,\varphi(i) = b + \sum_{s \in S} \frac{c_s s}{1 + s^2}$.
* `Papers.«arxiv-2504.07617».real_rational_unscaled_measure_counterexample`: explicit
  counterexample $f(z) = 1 / (1 - z)$ witnessing the rescaled atomic weight $1 / (1 + s^2)$ and
  shifted constant term.
* `Papers.«arxiv-2504.07617».continuous_and_tendsto_im_ratEval_lowerHalfPlane`,
  `Papers.«arxiv-2504.07617».isEndofunction_nonreal_rational_iff`,
  `Papers.«arxiv-2504.07617».representingMeasure_nonreal_rational`: boundary behavior,
  endofunction criterion $-\inf_{x \in \mathbb{R}} \mathrm{Im}\,\psi(x) \le c$, and explicit
  representing measure for non-real rational endofunctions.

## Source correspondence

* Section 3 (lines 1137–1183): real and non-real rational endofunctions.
-/

public section

noncomputable section

open Bornology Complex Filter Function MeasureTheory Metric Polynomial Real Set Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate NNReal OnePoint UpperHalfPlane

namespace Papers.arxiv_2504_07617

/-- Evaluation $z \mapsto P(z) / Q(z)$ of a complex rational function presented by polynomials
$P, Q \in \mathbb{C}[X]$. -/
def ratEval (P Q : Polynomial ℂ) (z : ℂ) : ℂ := P.eval z / Q.eval z

/-- Unfolding lemma for `ratEval`. -/
theorem ratEval_def (P Q : Polynomial ℂ) (z : ℂ) : ratEval P Q z = P.eval z / Q.eval z := by
  rw [ratEval]

/-- Pointwise evaluation of `ratEval`. -/
@[simp, grind =] theorem ratEval_apply (P Q : Polynomial ℂ) (z : ℂ) :
    ratEval P Q z = P.eval z / Q.eval z := by rw [ratEval_def]

private lemma tendsto_add_ray_nhdsWithin' (x : ℝ) (s : ℂ) :
    Tendsto (fun y : ℝ ↦ (x : ℂ) + s * (y : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (x : ℂ)) := by
  have h0 : Tendsto (fun y : ℝ ↦ (x : ℂ) + s * (y : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (x : ℂ)) := by
    simpa using (tendsto_const_nhds (x := (x : ℂ))).add
      (tendsto_const_nhds.mul (Complex.continuous_ofReal.tendsto 0))
  exact h0.mono_left nhdsWithin_le_nhds

private lemma tendsto_eval_div_pow_natDegree_cobounded (R : Polynomial ℂ) :
    Tendsto (fun z : ℂ ↦ R.eval z / z ^ R.natDegree) (cobounded ℂ) (𝓝 R.leadingCoeff) := by
  have hsum : Tendsto (fun z : ℂ ↦
      (∑ i ∈ Finset.range R.natDegree, R.coeff i * (z⁻¹) ^ (R.natDegree - i)) + R.leadingCoeff)
      (cobounded ℂ) (𝓝 (0 + R.leadingCoeff)) := by
    have hsum0 : Tendsto (fun z : ℂ ↦
        ∑ i ∈ Finset.range R.natDegree, R.coeff i * (z⁻¹) ^ (R.natDegree - i))
        (cobounded ℂ) (𝓝 (∑ _i ∈ Finset.range R.natDegree, (0 : ℂ))) := by
      refine tendsto_finsetSum (Finset.range R.natDegree) fun i hi ↦ ?_
      have hne : R.natDegree - i ≠ 0 := Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi)
      have hpow := (tendsto_inv₀_cobounded (α := ℂ)).pow (R.natDegree - i)
      rw [zero_pow hne] at hpow
      have hpow' : Tendsto (fun z : ℂ ↦ (z⁻¹) ^ (R.natDegree - i)) (cobounded ℂ) (𝓝 0) :=
        hpow.congr fun z ↦ by rw [inv_pow]
      simpa using hpow'.const_mul (R.coeff i)
    simpa using hsum0.add tendsto_const_nhds
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_cobounded_le_norm (1 : ℝ)] with z hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp (one_pos.trans_le hz)
  rw [R.eval_eq_sum_range, Finset.sum_range_succ, add_div, coeff_natDegree,
    mul_div_cancel_right₀ _ (pow_ne_zero _ hz0), Finset.sum_div]
  congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [mul_div_assoc, inv_pow, div_eq_mul_inv]; congr 1
  rw [show z ^ R.natDegree = z ^ i * z ^ (R.natDegree - i) by
    rw [← pow_add, Nat.add_sub_of_le (Finset.mem_range.mp hi).le],
    mul_inv, mul_inv_cancel_left₀ (pow_ne_zero _ hz0)]

private lemma eval_map_conj (R : Polynomial ℂ) (z : ℂ) :
    (R.map (starRingEnd ℂ)).eval z = conj (R.eval (conj z)) := by
  rw [R.eval_eq_sum_range, (R.map (starRingEnd ℂ)).eval_eq_sum_range,
    natDegree_map_eq_of_injective (starRingEnd ℂ).injective, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_map, map_mul, map_pow, conj_conj]

private lemma real_coeffs_of_ratEval {P Q : Polynomial ℂ} (hQ : Q.Monic) (hcop : IsCoprime P Q)
    (hsupp : boundarySupport (ratEval P Q) ≠ univ) :
    P.map (starRingEnd ℂ) = P ∧ Q.map (starRingEnd ℂ) = Q := by
  obtain ⟨t₀, ht₀⟩ := (Set.ne_univ_iff_exists_notMem _).mp hsupp
  have hex_real : ∃ x₀ : ℝ, (x₀ : OnePoint ℝ) ∉ boundarySupport (ratEval P Q) := by
    induction t₀ using OnePoint.rec with
    | coe x₀ => exact ⟨x₀, ht₀⟩
    | infty =>
      obtain ⟨R, _, hR⟩ := (((OnePoint.isOpen_iff_of_mem (mem_compl ht₀)).mp
        (isClosed_boundarySupport _).isOpen_compl).2).isBounded.exists_pos_norm_le
      refine ⟨R + 1, fun hmem ↦ ?_⟩
      have hle := hR (R + 1) (by simpa using hmem)
      rw [Real.norm_eq_abs] at hle; linarith [le_abs_self (R + 1)]
  obtain ⟨x₀, hx₀⟩ := hex_real
  obtain ⟨δ, hδ, hball_sub⟩ := Metric.isOpen_iff.mp
    ((isClosed_boundarySupport _).isOpen_compl.preimage OnePoint.continuous_coe) x₀ hx₀
  let H : Polynomial ℂ := P * Q.map (starRingEnd ℂ) - P.map (starRingEnd ℂ) * Q
  have hHQ : H * Q = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
    refine ((Set.Ioo_infinite (by linarith : x₀ - δ < x₀ + δ)).image
      Complex.ofReal_injective.injOn).mono ?_
    rintro _ ⟨x, hxIoo, rfl⟩
    rw [mem_ofPred_eq, IsRoot.def, eval_mul]
    by_cases hQx : Q.eval (x : ℂ) = 0
    · simp [hQx]
    · refine mul_eq_zero_of_left ?_ _
      have hnot : (x : OnePoint ℝ) ∉ boundarySupport (ratEval P Q) := hball_sub
        (by rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]; constructor <;>
            linarith [hxIoo.1, hxIoo.2])
      have hlim1 : Tendsto (fun y : ℝ ↦ ratEval P Q ((x : ℂ) + I * (y : ℂ)))
          (𝓝[>] (0 : ℝ)) (𝓝 (canonicalExtension (ratEval P Q) (x : ℂ))) := by
        have hx' : HasSphereHolomorphicExtensionAt (realExtension (ratEval P Q))
            (x : OnePoint ℝ) := by
          simpa [mem_boundarySupport_iff] using hnot
        rw [hasSphereHolomorphicExtensionAt_coe_iff] at hx'
        obtain ⟨V, hV, hxV, g, hg, hgf⟩ := hx'
        have hpos := tendsto_add_ray_nhdsWithin' x I
        have hg_tend : Tendsto (fun y : ℝ ↦ g ((x : ℂ) + I * (y : ℂ)))
            (𝓝[>] (0 : ℝ)) (𝓝 (g (x : ℂ))) :=
          (hg.differentiableAt (hV.mem_nhds hxV)).continuousAt.tendsto.comp hpos
        have hchart : g (x : ℂ) = canonicalExtension (ratEval P Q) (x : ℂ) := by
          rw [canonicalExtension_ofReal_of_notMem _ hnot]
          refine (hg_tend.congr' ?_).limUnder_eq.symm
          filter_upwards [self_mem_nhdsWithin, hpos.eventually (hV.mem_nhds hxV)]
            with y (hy : 0 < y) hyV
          rw [hgf _ hyV (by simp [hy.ne']), realExtension_of_im_pos _ (by simp [hy])]
        rw [← hchart]
        refine hg_tend.congr' ?_
        filter_upwards [self_mem_nhdsWithin, hpos.eventually (hV.mem_nhds hxV)]
          with y (hy : 0 < y) hyV
        rw [hgf _ hyV (by simp [hy.ne']), realExtension_of_im_pos _ (by simp [hy])]
      have hcont_rat : ContinuousAt (ratEval P Q) (x : ℂ) :=
        (P.continuous.continuousAt).div Q.continuous.continuousAt hQx
      have hlim2 := hcont_rat.tendsto.comp (tendsto_add_ray_nhdsWithin' x I)
      have heq := tendsto_nhds_unique hlim2 hlim1
      have him0 : (ratEval P Q (x : ℂ)).im = 0 := by
        rw [heq]; exact canonicalExtension_ofReal_im_eq_zero _ hnot
      have hconj := conj_eq_iff_im.mpr him0
      rw [ratEval_apply, map_div₀] at hconj
      have hcQ : conj (Q.eval (x : ℂ)) ≠ 0 := star_ne_zero.mpr hQx
      rw [div_eq_div_iff hcQ hQx] at hconj
      dsimp only [H]
      rw [eval_sub, eval_mul, eval_mul, eval_map_conj, eval_map_conj, conj_ofReal]
      linear_combination -hconj
  have hPQ : P * Q.map (starRingEnd ℂ) - P.map (starRingEnd ℂ) * Q = 0 :=
    (mul_eq_zero.mp hHQ).resolve_right hQ.ne_zero
  obtain ⟨A, B, hAB⟩ := hcop
  have hQdvd : Q ∣ Q.map (starRingEnd ℂ) := ⟨A * P.map (starRingEnd ℂ) + B * Q.map (starRingEnd ℂ),
    by linear_combination -Q.map (starRingEnd ℂ) * hAB + A * hPQ⟩
  obtain ⟨C₀, hC₀⟩ := hQdvd
  have hQm : (Q.map (starRingEnd ℂ)).Monic := hQ.map (starRingEnd ℂ)
  have hC₀_ne : C₀ ≠ 0 := right_ne_zero_of_mul (hC₀ ▸ hQm.ne_zero)
  have hdeg0 : C₀.natDegree = 0 := by
    have := congrArg Polynomial.natDegree hC₀
    rw [natDegree_map_eq_of_injective (starRingEnd ℂ).injective,
      natDegree_mul hQ.ne_zero hC₀_ne] at this
    omega
  have hC₀_eq : C₀ = C (C₀.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  have hc1 : C₀.coeff 0 = 1 := by
    have := congrArg Polynomial.leadingCoeff hC₀
    rw [hQm.leadingCoeff, hC₀_eq, leadingCoeff_mul, hQ.leadingCoeff, leadingCoeff_C,
      one_mul] at this
    exact this.symm
  have hQ_eq : Q.map (starRingEnd ℂ) = Q := by rw [hC₀, hC₀_eq, hc1, C_1, mul_one]
  refine ⟨?_, hQ_eq⟩
  apply mul_right_cancel₀ hQ.ne_zero
  linear_combination -hPQ + P * hQ_eq

/-- Necessity for real rational endofunctions: if $P / Q$ (with $Q$ monic and $P, Q$ coprime)
defines an endofunction of $\mathbb{C}_+$ whose boundary support is not all of
$\overline{\mathbb{R}}$, then $P$ and $Q$ have real coefficients, all complex roots of $Q$ are real
and simple, $\deg P \le \deg Q + 1$, and $P / Q$ admits the real partial fraction decomposition
$a z + b + \sum_{s \in S} c_s / (s - z)$ with $a \ge 0$, $c_s > 0$, and $a > 0 \lor S \neq
\emptyset$. -/
theorem real_rational_endofunction_structure {P Q : Polynomial ℂ} (hQ : Q.Monic)
    (hcop : IsCoprime P Q) (hendo : IsEndofunction (fun z ↦ P.eval z / Q.eval z))
    (hsupp : boundarySupport (fun z ↦ P.eval z / Q.eval z) ≠ Set.univ) :
    (∀ n, (P.coeff n).im = 0 ∧ (Q.coeff n).im = 0) ∧
      Q.Separable ∧ (∀ z : ℂ, Q.eval z = 0 → z.im = 0) ∧ P.natDegree ≤ Q.natDegree + 1 ∧
      ∃ (a b : ℝ) (S : Finset ℝ) (c : ℝ → ℝ),
        (∀ s : ℝ, s ∈ S ↔ Q.eval (s : ℂ) = 0) ∧ 0 ≤ a ∧ (∀ s ∈ S, 0 < c s) ∧
          (0 < a ∨ S.Nonempty) ∧
          ∀ z : ℂ, Q.eval z ≠ 0 →
            P.eval z / Q.eval z = (a : ℂ) * z + (b : ℂ) + ∑ s ∈ S, (c s : ℂ) / ((s : ℂ) - z) := by
  obtain ⟨hdiff, him_pos⟩ := isEndofunction_iff.mp hendo
  have him : ∀ z ∈ upperHalfPlaneSet, 0 ≤ (P.eval z / Q.eval z).im :=
    fun z hz ↦ (him_pos z hz).le
  obtain ⟨hP_real, hQ_real⟩ := real_coeffs_of_ratEval hQ hcop hsupp
  have hcoeffs : ∀ n, (P.coeff n).im = 0 ∧ (Q.coeff n).im = 0 := fun n ↦
    ⟨conj_eq_iff_im.mp (by simpa [coeff_map] using congrArg (fun R ↦ R.coeff n) hP_real),
     conj_eq_iff_im.mp (by simpa [coeff_map] using congrArg (fun R ↦ R.coeff n) hQ_real)⟩
  have hQ_no_upper : ∀ z ∈ upperHalfPlaneSet, Q.eval z ≠ 0 := fun z hz h0 ↦ by
    have := him_pos z hz; simp [h0] at this
  have hroots_real : ∀ z : ℂ, Q.eval z = 0 → z.im = 0 := fun z hz0 ↦ by
    rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
    · exfalso; refine hQ_no_upper (conj z) (by change 0 < (conj z).im; simp [hneg]) ?_
      rw [← hQ_real, eval_map_conj, conj_conj, hz0, map_zero]
    · exact hzero
    · exact absurd hz0 (hQ_no_upper z hpos)
  have hP_ne_at_root : ∀ z : ℂ, Q.eval z = 0 → P.eval z ≠ 0 := fun z hz0 hP0 ↦ by
    obtain ⟨A, B, hAB⟩ := hcop
    have := congrArg (Polynomial.eval z) hAB
    simp [hz0, hP0] at this
  have hmult_le : ∀ z : ℂ, Q.rootMultiplicity z ≤ 1 := fun z₀ ↦ by
    by_cases hz₀ : Q.eval z₀ = 0
    · have hz₀_im := hroots_real z₀ hz₀
      set s : ℝ := z₀.re
      have hsz : (s : ℂ) = z₀ := Complex.ext rfl (by simp [hz₀_im])
      rw [← hsz] at hz₀ ⊢
      obtain ⟨Q₁, hQ_fac, hndvd⟩ :=
        Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hQ.ne_zero (s : ℂ)
      have hQ₁s : Q₁.eval (s : ℂ) ≠ 0 := fun h0 ↦ hndvd (dvd_iff_isRoot.mpr h0)
      set m := Q.rootMultiplicity (s : ℂ)
      by_contra hgt; push Not at hgt
      set k := m - 1
      have hk_ne : k ≠ 0 := by omega
      have hmk : m = k + 1 := by omega
      have hpow0 : Tendsto (fun y : ℝ ↦ (y : ℂ) ^ k) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa [zero_pow hk_ne] using
          ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).pow k
      have hlim0 : Tendsto (fun y : ℝ ↦
          (y : ℂ) ^ k * ((y : ℂ) * (P.eval ((s : ℂ) + I * (y : ℂ)) /
            Q.eval ((s : ℂ) + I * (y : ℂ))))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using hpow0.mul (tendsto_mul_nhdsWithin_representingMeasure_coe hdiff him s)
      have hray := tendsto_add_ray_nhdsWithin' s I
      have hlim_nz : Tendsto (fun y : ℝ ↦
          P.eval ((s : ℂ) + I * (y : ℂ)) / (I ^ m * Q₁.eval ((s : ℂ) + I * (y : ℂ))))
          (𝓝[>] (0 : ℝ)) (𝓝 (P.eval (s : ℂ) / (I ^ m * Q₁.eval (s : ℂ)))) :=
        (P.continuous.tendsto _ |>.comp hray).div
          ((Q₁.continuous.tendsto _ |>.comp hray).const_mul (I ^ m))
          (mul_ne_zero (pow_ne_zero m I_ne_zero) hQ₁s)
      have heq_lim : (0 : ℂ) = P.eval (s : ℂ) / (I ^ m * Q₁.eval (s : ℂ)) :=
        tendsto_nhds_unique hlim0 (hlim_nz.congr' <| by
          filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
          have hyC : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
          conv_rhs => rw [hQ_fac]
          simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, add_sub_cancel_left, mul_pow]
          rw [hmk, pow_succ]; field_simp [hyC, pow_ne_zero k hyC]; ring)
      exact div_ne_zero (hP_ne_at_root (s : ℂ) hz₀)
        (mul_ne_zero (pow_ne_zero m I_ne_zero) hQ₁s) heq_lim.symm
    · rw [Polynomial.rootMultiplicity_eq_zero hz₀]; exact zero_le_one
  have hnodup : Q.roots.Nodup := Multiset.nodup_iff_count_le_one.mpr fun z ↦ by
    rw [Polynomial.count_roots]; exact hmult_le z
  have hQ_finprod : ∏ z ∈ Q.roots.toFinset, (X - C z) = Q := by
    change (Q.roots.toFinset.val.map (X - C ·)).prod = Q
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
    exact ((IsAlgClosed.splits Q).eq_prod_roots_of_monic hQ).symm
  have hsep : Q.Separable := by
    rw [← hQ_finprod, Polynomial.separable_prod_X_sub_C_iff']
    exact fun _ _ _ _ h ↦ h
  let S : Finset ℝ := Q.roots.toFinset.image Complex.re
  have hS_iff : ∀ s : ℝ, s ∈ S ↔ Q.eval (s : ℂ) = 0 := fun s ↦ by
    simp only [S, Finset.mem_image, Multiset.mem_toFinset, Polynomial.mem_roots hQ.ne_zero, IsRoot]
    refine ⟨fun ⟨z, hz0, hre⟩ ↦ ?_, fun hs0 ↦ ⟨(s : ℂ), hs0, ofReal_re s⟩⟩
    rw [← hre, show ((z.re : ℝ) : ℂ) = z from Complex.ext rfl (by simp [hroots_real z hz0])]
    exact hz0
  have hS_img : S.image ((↑) : ℝ → ℂ) = Q.roots.toFinset := by
    ext z; simp only [Finset.mem_image, hS_iff, Multiset.mem_toFinset,
      Polynomial.mem_roots hQ.ne_zero, IsRoot]
    exact ⟨fun ⟨s, hs0, hsz⟩ ↦ hsz ▸ hs0, fun hz0 ↦ ⟨z.re,
      by rwa [show ((z.re : ℝ) : ℂ) = z from Complex.ext rfl (by simp [hroots_real z hz0])],
      Complex.ext rfl (by simp [hroots_real z hz0])⟩⟩
  have hQ_S : ∏ s ∈ S, (X - C (s : ℂ)) = Q := by
    rw [← hQ_finprod, ← hS_img, Finset.prod_image fun _ _ _ _ h ↦ Complex.ofReal_injective h]
  have hdeg_le : P.natDegree ≤ Q.natDegree + 1 := by
    by_contra hgt; push Not at hgt
    have hP_ne : P ≠ 0 := fun h0 ↦ by simp [h0] at hgt
    set k := P.natDegree - (Q.natDegree + 1)
    have hk_ne : k ≠ 0 := by omega
    have hPk : P.natDegree = Q.natDegree + 1 + k := by omega
    have hcob_I : Tendsto (fun y : ℝ ↦ I * (y : ℂ)) atTop (cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]; refine tendsto_id.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy; simp [Real.norm_of_nonneg hy]
    have hP_lim := (tendsto_eval_div_pow_natDegree_cobounded P).comp hcob_I
    have hQ_lim := (tendsto_eval_div_pow_natDegree_cobounded Q).comp hcob_I
    have hf_lim := tendsto_div_atTop_representingMeasure_infty hdiff him
    have hk_lim : Tendsto (fun y : ℝ ↦ I⁻¹ * ((I * (y : ℂ))⁻¹) ^ k) atTop (𝓝 0) := by
      simpa [zero_pow hk_ne] using
        ((tendsto_inv₀_cobounded.comp hcob_I).pow k).const_mul I⁻¹
    have hprod0 := ((hQ_lim.mul hf_lim).mul hk_lim)
    simp only [mul_zero] at hprod0
    have hlead0 : P.leadingCoeff = 0 := tendsto_nhds_unique hP_lim (hprod0.congr' <| by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      have hyC : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
      have hzQ : Q.eval (I * (y : ℂ)) ≠ 0 :=
        hQ_no_upper (I * (y : ℂ)) (by change 0 < (I * (y : ℂ)).im; simp [hy])
      dsimp only [Function.comp_def]
      rw [hPk, pow_add, pow_add, pow_one, inv_pow]
      field_simp [hyC, I_ne_zero, hzQ, pow_ne_zero Q.natDegree (mul_ne_zero I_ne_zero hyC),
        pow_ne_zero k (mul_ne_zero I_ne_zero hyC)])
    exact leadingCoeff_ne_zero.mpr hP_ne hlead0
  let ν := representingMeasure (fun z ↦ P.eval z / Q.eval z)
  let c : ℝ → ℝ := fun s ↦ (1 + s ^ 2) * ν.real {(s : OnePoint ℝ)}
  let Q_rem : ℝ → Polynomial ℂ := fun s ↦ ∏ t ∈ S.erase s, (X - C (t : ℂ))
  have hQ_split : ∀ s ∈ S, Q = (X - C (s : ℂ)) * Q_rem s := fun s hs ↦ by
    rw [← hQ_S]; exact (Finset.mul_prod_erase S _ hs).symm
  have hQ_rem_ne : ∀ s ∈ S, (Q_rem s).eval (s : ℂ) ≠ 0 := fun s hs ↦ by
    dsimp only [Q_rem]; rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro t ht; simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
    exact Complex.ofReal_injective.ne (Finset.ne_of_mem_erase ht).symm
  have hc_res : ∀ s ∈ S, P.eval (s : ℂ) = -(c s : ℂ) * (Q_rem s).eval (s : ℂ) := fun s hs ↦ by
    have hray := tendsto_add_ray_nhdsWithin' s I
    have hlim1 : Tendsto (fun y : ℝ ↦
        P.eval ((s : ℂ) + I * (y : ℂ)) / (I * (Q_rem s).eval ((s : ℂ) + I * (y : ℂ))))
        (𝓝[>] (0 : ℝ)) (𝓝 (P.eval (s : ℂ) / (I * (Q_rem s).eval (s : ℂ)))) :=
      (P.continuous.tendsto _ |>.comp hray).div
        (((Q_rem s).continuous.tendsto _ |>.comp hray).const_mul I)
        (mul_ne_zero I_ne_zero (hQ_rem_ne s hs))
    have hlim2 := tendsto_mul_nhdsWithin_representingMeasure_coe hdiff him s
    have heq := tendsto_nhds_unique hlim1 (hlim2.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      have hyC : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
      conv_lhs => rw [hQ_split s hs]
      simp only [eval_mul, eval_sub, eval_X, eval_C, add_sub_cancel_left]
      field_simp [hyC, I_ne_zero])
    have hden : I * (Q_rem s).eval (s : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (hQ_rem_ne s hs)
    rw [div_eq_iff hden] at heq
    have hc_eq : (c s : ℂ) = (1 + (s : ℂ) ^ 2) * (ν.real {(s : OnePoint ℝ)} : ℂ) := by
      dsimp only [c]; push_cast; ring
    rw [heq, hc_eq]
    linear_combination (1 + (s : ℂ) ^ 2) * (ν.real {(s : OnePoint ℝ)} : ℂ) *
      (Q_rem s).eval (s : ℂ) * I_sq
  have hc_pos : ∀ s ∈ S, 0 < c s := fun s hs ↦ by
    have hnn : 0 ≤ c s := mul_nonneg (by positivity) measureReal_nonneg
    refine lt_of_le_of_ne hnn fun h0 ↦ hP_ne_at_root (s : ℂ) ((hS_iff s).mp hs) ?_
    rw [hc_res s hs, ← h0]; simp
  let P_res : Polynomial ℂ := ∑ s ∈ S, C (-(c s : ℂ)) * Q_rem s
  have hQdvd_diff : Q ∣ P - P_res := by
    rw [← hQ_S]
    refine Finset.prod_dvd_of_coprime (fun u _ v _ huv ↦
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (Ne.isUnit (sub_ne_zero.mpr (Complex.ofReal_injective.ne huv)))) fun s hs ↦ ?_
    rw [Polynomial.dvd_iff_isRoot, IsRoot.def, eval_sub, eval_finsetSum]
    have hsum_eq : (∑ u ∈ S, (C (-(c u : ℂ)) * Q_rem u).eval (s : ℂ)) =
        -(c s : ℂ) * (Q_rem s).eval (s : ℂ) := by
      rw [Finset.sum_eq_single s]
      · simp
      · intro u hu hus
        have hs_er : s ∈ S.erase u := Finset.mem_erase.mpr ⟨hus.symm, hs⟩
        dsimp only [Q_rem]
        rw [eval_mul, eval_C, Polynomial.eval_prod,
          ← Finset.mul_prod_erase (S.erase u) _ hs_er]; simp
      · intro hns; exact absurd hs hns
    rw [hsum_eq, hc_res s hs, sub_self]
  obtain ⟨E, hE⟩ := hQdvd_diff
  have hQ_deg : Q.natDegree = S.card := by
    rw [← hQ_S, natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]; simp
  have hPres_deg : P_res.natDegree ≤ Q.natDegree := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
    refine natDegree_mul_le.trans ?_
    have hrem_deg : (Q_rem s).natDegree = (S.erase s).card := by
      dsimp only [Q_rem]
      rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]; simp
    rw [natDegree_C, zero_add, hrem_deg, hQ_deg]
    exact Finset.card_erase_le
  have hE_deg : E.natDegree ≤ 1 := by
    by_cases hE0 : E = 0
    · simp [hE0]
    · have hmul_deg : Q.natDegree + E.natDegree ≤ Q.natDegree + 1 := by
        rw [← natDegree_mul hQ.ne_zero hE0, ← hE]
        exact (natDegree_sub_le P P_res).trans (max_le hdeg_le (hPres_deg.trans (Nat.le_succ _)))
      omega
  have hPres_real : P_res.map (starRingEnd ℂ) = P_res := by
    dsimp only [P_res, Q_rem]; rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Polynomial.map_mul, map_C, map_neg, conj_ofReal, Polynomial.map_prod]
    congr 1; refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [Polynomial.map_sub, map_X, map_C, conj_ofReal]
  have hE_real : E.map (starRingEnd ℂ) = E := by
    apply mul_left_cancel₀ hQ.ne_zero
    have := congrArg (Polynomial.map (starRingEnd ℂ)) hE
    rw [Polynomial.map_sub, hP_real, hPres_real, Polynomial.map_mul, hQ_real, hE] at this
    exact this.symm
  let a : ℝ := (E.coeff 1).re
  let b : ℝ := (E.coeff 0).re
  have ha_eq : (a : ℂ) = E.coeff 1 := by
    have him1 : (E.coeff 1).im = 0 := conj_eq_iff_im.mp
      (by simpa [coeff_map] using congrArg (fun R ↦ R.coeff 1) hE_real)
    exact Complex.ext rfl him1.symm
  have hb_eq : (b : ℂ) = E.coeff 0 := by
    have him0 : (E.coeff 0).im = 0 := conj_eq_iff_im.mp
      (by simpa [coeff_map] using congrArg (fun R ↦ R.coeff 0) hE_real)
    exact Complex.ext rfl him0.symm
  have hE_eval : ∀ z : ℂ, E.eval z = (a : ℂ) * z + (b : ℂ) := fun z ↦ by
    rw [E.eval_eq_sum_range' (Nat.lt_succ_of_le hE_deg), Finset.sum_range_succ,
      Finset.sum_range_one, pow_zero, pow_one, ← ha_eq, ← hb_eq]; ring
  have hpf : ∀ z : ℂ, Q.eval z ≠ 0 →
      P.eval z / Q.eval z = (a : ℂ) * z + (b : ℂ) + ∑ s ∈ S, (c s : ℂ) / ((s : ℂ) - z) := by
    intro z hzQ
    have hP_eq : P = Q * E + P_res := by linear_combination hE
    rw [hP_eq, eval_add, eval_mul, add_div, mul_div_cancel_left₀ _ hzQ, hE_eval,
      eval_finsetSum, Finset.sum_div]
    congr 1; refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hzQ_s := hzQ; rw [hQ_split s hs, eval_mul, eval_sub, eval_X, eval_C] at hzQ_s
    have hzs : z - (s : ℂ) ≠ 0 := left_ne_zero_of_mul hzQ_s
    have hQrem_z : (Q_rem s).eval z ≠ 0 := right_ne_zero_of_mul hzQ_s
    rw [eval_mul, eval_C, hQ_split s hs, eval_mul, eval_sub, eval_X, eval_C,
      mul_div_mul_right _ _ hQrem_z, show (s : ℂ) - z = -(z - (s : ℂ)) by ring]
    field_simp [hzs]
  have ha_nonneg : 0 ≤ a := by
    have hlim_a : Tendsto (fun y : ℝ ↦
        ((a : ℂ) * (I * (y : ℂ)) + (b : ℂ) + ∑ s ∈ S, (c s : ℂ) / ((s : ℂ) - I * (y : ℂ))) /
          (y : ℂ)) atTop (𝓝 ((a : ℂ) * I + 0 + ∑ _s ∈ S, (0 : ℂ))) := by
      have hb_0 : Tendsto (fun y : ℝ ↦ (b : ℂ) / (y : ℂ)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun y : ℝ ↦ ((y⁻¹ : ℝ) : ℂ) * (b : ℂ)) atTop (𝓝 (0 * (b : ℂ))) :=
          ((Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero).mul_const (b : ℂ)
        rw [zero_mul] at h1
        exact h1.congr fun y ↦ by rw [ofReal_inv, inv_mul_eq_div]
      have hsum_0 : Tendsto (fun y : ℝ ↦ ∑ s ∈ S, ((c s : ℂ) / ((s : ℂ) - I * (y : ℂ))) / (y : ℂ))
          atTop (𝓝 (∑ _s ∈ S, (0 : ℂ))) := by
        refine tendsto_finsetSum S fun s _ ↦ ?_
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hmaj : Tendsto (fun y : ℝ ↦ |c s| * (y⁻¹) ^ 2) atTop (𝓝 0) := by
          simpa using (tendsto_inv_atTop_zero.pow 2).const_mul |c s|
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        rw [div_div, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_real, Real.norm_of_nonneg hy.le, inv_pow, ← div_eq_mul_inv]
        have hy_le : y ≤ ‖(s : ℂ) - I * (y : ℂ)‖ := by
          have := abs_im_le_norm ((s : ℂ) - I * (y : ℂ))
          simpa [abs_of_pos hy] using this
        gcongr; rw [sq]; exact mul_le_mul_of_nonneg_right hy_le hy.le
      refine (((tendsto_const_nhds (x := (a : ℂ) * I)).add hb_0).add hsum_0).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      have hyC : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
      rw [add_div, add_div, Finset.sum_div]; congr 2; field_simp [hyC]
    simp only [add_zero, Finset.sum_const_zero] at hlim_a
    have heq_a : (a : ℂ) * I = I * (ν.real {∞} : ℂ) := tendsto_nhds_unique
      (hlim_a.congr' <| by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        have hzQ : Q.eval (I * (y : ℂ)) ≠ 0 :=
          hQ_no_upper (I * (y : ℂ)) (by change 0 < (I * (y : ℂ)).im; simp [hy])
        rw [hpf _ hzQ])
      (tendsto_div_atTop_representingMeasure_infty hdiff him)
    have ha_val : a = ν.real {∞} := Complex.ofReal_injective
      (mul_left_cancel₀ I_ne_zero (by rw [mul_comm I]; exact heq_a))
    rw [ha_val]; exact measureReal_nonneg
  have hnondeg : 0 < a ∨ S.Nonempty := by
    by_contra hnot; push Not at hnot
    obtain ⟨ha_le, hS_empty⟩ := hnot
    have ha0 : a = 0 := le_antisymm ha_le ha_nonneg
    have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
    have himI := him_pos I hI
    rw [hpf I (hQ_no_upper I hI), ha0, hS_empty] at himI
    simp at himI
  exact ⟨hcoeffs, hsep, hroots_real, hdeg_le, a, b, S, c, hS_iff, ha_nonneg, hc_pos, hnondeg, hpf⟩

private lemma isFiniteMeasure_finset_sum_dirac {S : Finset ℝ} (w : ℝ → ℝ) :
    IsFiniteMeasure (∑ s ∈ S, ENNReal.ofReal (w s) • Measure.dirac (s : OnePoint ℝ)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; infer_instance
  | @insert s T hs ih =>
    rw [Finset.sum_insert hs]
    have : IsFiniteMeasure (ENNReal.ofReal (w s) • Measure.dirac (s : OnePoint ℝ)) :=
      ⟨by rw [smul_apply, smul_eq_mul]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
    infer_instance

private lemma integral_finset_sum_dirac {S : Finset ℝ} {w : ℝ → ℝ} (hw : ∀ s ∈ S, 0 ≤ w s)
    {f : OnePoint ℝ → ℂ} (hf : Continuous f) :
    ∫ t : OnePoint ℝ, f t ∂(∑ s ∈ S, ENNReal.ofReal (w s) • Measure.dirac (s : OnePoint ℝ)) =
      ∑ s ∈ S, (w s : ℂ) * f (s : OnePoint ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert s T hs ih =>
    have hw_s : 0 ≤ w s := hw s (Finset.mem_insert_self s T)
    have hw_T : ∀ t ∈ T, 0 ≤ w t := fun t ht ↦ hw t (Finset.mem_insert_of_mem ht)
    let μ₁ := ENNReal.ofReal (w s) • Measure.dirac (s : OnePoint ℝ)
    let μ₂ := ∑ t ∈ T, ENNReal.ofReal (w t) • Measure.dirac (t : OnePoint ℝ)
    have : IsFiniteMeasure μ₁ := ⟨by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
    have : IsFiniteMeasure μ₂ := isFiniteMeasure_finset_sum_dirac w
    rw [Finset.sum_insert hs, Finset.sum_insert hs,
      integral_add_measure
        (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))
        (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)),
      ih hw_T, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hw_s,
      Complex.real_smul]

private lemma real_rational_eq_nevanlinnaIntegral {a b : ℝ} (ha : 0 ≤ a) {S : Finset ℝ}
    {c : ℝ → ℝ} (hc : ∀ s ∈ S, 0 ≤ c s) {z : ℂ} (hz : z.im ≠ 0) :
    (a : ℂ) * z + (b : ℂ) + ∑ s ∈ S, (c s : ℂ) / ((s : ℂ) - z) =
      nevanlinnaIntegral (b + ∑ s ∈ S, c s * s / (1 + s ^ 2))
        (ENNReal.ofReal a • Measure.dirac ∞ +
          ∑ s ∈ S, ENNReal.ofReal (c s / (1 + s ^ 2)) • Measure.dirac (s : OnePoint ℝ)) z := by
  let μ₁ : Measure (OnePoint ℝ) := ENNReal.ofReal a • Measure.dirac ∞
  let μ₂ : Measure (OnePoint ℝ) :=
    ∑ s ∈ S, ENNReal.ofReal (c s / (1 + s ^ 2)) • Measure.dirac (s : OnePoint ℝ)
  have : IsFiniteMeasure μ₁ := ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have : IsFiniteMeasure μ₂ := isFiniteMeasure_finset_sum_dirac _
  have hcont := continuous_atomicKernel_left hz
  rw [nevanlinnaIntegral_def,
    integral_add_measure
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal ha, Complex.real_smul,
    atomicKernel_infty, integral_finset_sum_dirac (fun s hs ↦ div_nonneg (hc s hs) (by positivity))
      hcont]
  push_cast
  have hsum : (∑ s ∈ S, (c s : ℂ) * (s : ℂ) / (1 + (s : ℂ) ^ 2)) +
      (∑ s ∈ S, (c s : ℂ) / (1 + (s : ℂ) ^ 2) * atomicKernel (s : OnePoint ℝ) z) =
      ∑ s ∈ S, (c s : ℂ) / ((s : ℂ) - z) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hsz : (s : ℂ) - z ≠ 0 := fun h0 ↦ hz <| by
      simpa only [sub_im, ofReal_im, zero_sub, zero_im, neg_eq_zero] using congrArg Complex.im h0
    have hs2 : (1 : ℂ) + (s : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (by positivity : (1 : ℝ) + s ^ 2 ≠ 0)
    rw [atomicKernel_coe]; field_simp [hsz, hs2]; ring
  linear_combination -hsum

/-- Sufficiency and repaired representing measure for real rational endofunctions: for $a, b \in
\mathbb{R}$, finite set of real poles $S$, and positive residues $c_s > 0$ ($s \in S$) with
$a \ge 0$ and $a > 0 \lor S \neq \emptyset$, $\varphi(z) = a z + b + \sum_{s \in S} c_s / (s - z)$
is an endofunction of $\mathbb{C}_+$ with representing measure
$a \delta_\infty + \sum_{s \in S} \frac{c_s}{1 + s^2} \delta_s$ and constant term
$\mathrm{Re}\,\varphi(i) = b + \sum_{s \in S} \frac{c_s s}{1 + s^2}$. -/
theorem isEndofunction_and_representingMeasure_real_rational {a b : ℝ} {S : Finset ℝ} {c : ℝ → ℝ}
    (ha : 0 ≤ a) (hc : ∀ s ∈ S, 0 < c s) (hnondeg : 0 < a ∨ S.Nonempty) :
    let φ : ℂ → ℂ := fun z ↦ (a : ℂ) * z + (b : ℂ) + ∑ s ∈ S, (c s : ℂ) / ((s : ℂ) - z)
    let ν : Measure (OnePoint ℝ) := ENNReal.ofReal a • Measure.dirac ∞ +
      ∑ s ∈ S, ENNReal.ofReal (c s / (1 + s ^ 2)) • Measure.dirac (s : OnePoint ℝ)
    IsEndofunction φ ∧ representingMeasure φ = ν ∧
      (φ I).re = b + ∑ s ∈ S, c s * s / (1 + s ^ 2) ∧
      ∀ z ∈ upperHalfPlaneSet,
        φ z = ((b + ∑ s ∈ S, c s * s / (1 + s ^ 2) : ℝ) : ℂ) +
          ∫ t : OnePoint ℝ, atomicKernel t z ∂(representingMeasure φ) := by
  intro φ ν
  let α : ℝ := b + ∑ s ∈ S, c s * s / (1 + s ^ 2)
  have : IsFiniteMeasure (ENNReal.ofReal a • Measure.dirac (∞ : OnePoint ℝ)) := ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have : IsFiniteMeasure
      (∑ s ∈ S, ENNReal.ofReal (c s / (1 + s ^ 2)) • Measure.dirac (s : OnePoint ℝ)) :=
    isFiniteMeasure_finset_sum_dirac _
  have : IsFiniteMeasure ν := inferInstance
  have hrep : ∀ z ∈ upperHalfPlaneSet, φ z = nevanlinnaIntegral α ν z := fun z hz ↦
    real_rational_eq_nevanlinnaIntegral ha (fun s hs ↦ (hc s hs).le) (ne_of_gt hz)
  have hν_eq : representingMeasure φ = ν := eq_representingMeasure_of_eq hrep
  have hν_ne : ν ≠ 0 := by
    rcases hnondeg with ha_pos | ⟨s₀, hs₀⟩
    · intro h0
      have := congrArg (fun μ : Measure (OnePoint ℝ) ↦ μ {∞}) h0
      simp only [ν, add_apply, smul_apply, Measure.dirac_apply' _ (measurableSet_singleton ∞),
        Set.indicator_of_mem (mem_singleton ∞), Pi.one_apply, smul_eq_mul, mul_one,
        FunLike.coe_zero, Pi.zero_apply, add_eq_zero, ENNReal.ofReal_eq_zero] at this
      linarith [this.1]
    · intro h0
      have := congrArg (fun μ : Measure (OnePoint ℝ) ↦ μ {(s₀ : OnePoint ℝ)}) h0
      simp only [ν, add_apply, FunLike.coe_zero, Pi.zero_apply, add_eq_zero] at this
      have hs0_val : (ENNReal.ofReal (c s₀ / (1 + s₀ ^ 2)) •
          Measure.dirac (s₀ : OnePoint ℝ)) {(s₀ : OnePoint ℝ)} = 0 := by
        rw [← le_zero_iff, ← this.2]
        have hsum_eq : (∑ s ∈ S, ENNReal.ofReal (c s / (1 + s ^ 2)) •
            Measure.dirac (s : OnePoint ℝ)) =
            ENNReal.ofReal (c s₀ / (1 + s₀ ^ 2)) • Measure.dirac (s₀ : OnePoint ℝ) +
            ∑ s ∈ S.erase s₀, ENNReal.ofReal (c s / (1 + s ^ 2)) •
              Measure.dirac (s : OnePoint ℝ) :=
          (Finset.add_sum_erase S
            (fun s ↦ ENNReal.ofReal (c s / (1 + s ^ 2)) • Measure.dirac (s : OnePoint ℝ))
            hs₀).symm
        rw [hsum_eq, add_apply]
        exact le_self_add
      rw [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_mem (mem_singleton _), Pi.one_apply, smul_eq_mul, mul_one,
        ENNReal.ofReal_eq_zero] at hs0_val
      linarith [div_pos (hc s₀ hs₀) (by positivity : (0 : ℝ) < 1 + s₀ ^ 2)]
  have hendo_nev : IsEndofunction (nevanlinnaIntegral α ν) :=
    (isEndofunction_nevanlinnaIntegral_iff (α := α)).mpr hν_ne
  have hendo : IsEndofunction φ := isEndofunction_iff.mpr
    ⟨(isEndofunction_iff.mp hendo_nev).1.congr fun z hz ↦ hrep z hz,
     fun z hz ↦ by rw [hrep z hz]; exact (isEndofunction_iff.mp hendo_nev).2 z hz⟩
  have hreI : (φ I).re = α := by
    rw [hrep I (by simp [upperHalfPlaneSet]), nevanlinnaIntegral_I_re]
  refine ⟨hendo, hν_eq, hreI, fun z hz ↦ ?_⟩
  rw [hν_eq, hrep z hz, nevanlinnaIntegral_def]

/-- Counterexample witnessing that for $f(z) = 1 / (1 - z)$ ($a = 0$, $b = 0$, $S = \{1\}$,
$c_1 = 1$), the representing measure is $\frac{1}{2}\,\delta_1$ rather than the unscaled measure
$\delta_1$, and $0 + \int_{\overline{\mathbb{R}}} \phi_s(i)\,\delta_1(ds) = i \neq (1 + i) / 2 =
f(i)$. -/
theorem real_rational_unscaled_measure_counterexample :
    let f : ℂ → ℂ := fun z ↦ 1 / (1 - z)
    IsEndofunction f ∧
      boundarySupport f = {((1 : ℝ) : OnePoint ℝ)} ∧
      boundarySupport f ≠ Set.univ ∧
      representingMeasure f = ENNReal.ofReal (1 / 2) • Measure.dirac ((1 : ℝ) : OnePoint ℝ) ∧
      ((0 : ℂ) + ∫ s : OnePoint ℝ, atomicKernel s I ∂(Measure.dirac ((1 : ℝ) : OnePoint ℝ))) = I ∧
      f I = (1 + I) / 2 ∧
      ((0 : ℂ) + ∫ s : OnePoint ℝ, atomicKernel s I ∂(Measure.dirac ((1 : ℝ) : OnePoint ℝ))) ≠
        f I := by
  intro f
  have hf_eq : f = fun z : ℂ ↦
      ((0 : ℝ) : ℂ) * z + ((0 : ℝ) : ℂ) + ∑ s ∈ ({(1 : ℝ)} : Finset ℝ), ((1 : ℝ) : ℂ) /
        ((s : ℂ) - z) := by
    ext z; simp [f]
  obtain ⟨hendo, hrep, -, -⟩ := isEndofunction_and_representingMeasure_real_rational
    (a := 0) (b := 0) (S := {1}) (c := fun _ ↦ 1) (le_refl 0) (fun _ _ ↦ one_pos)
    (Or.inr (Finset.singleton_nonempty 1))
  rw [← hf_eq] at hendo hrep
  have hrep' : representingMeasure f =
      ENNReal.ofReal (1 / 2) • Measure.dirac ((1 : ℝ) : OnePoint ℝ) := by
    rw [hrep]; norm_num
  have hsupp : boundarySupport f = {((1 : ℝ) : OnePoint ℝ)} := by
    obtain ⟨hdiff, him_pos⟩ := isEndofunction_iff.mp hendo
    rw [← support_representingMeasure_eq_boundarySupport hdiff (fun z hz ↦ (him_pos z hz).le),
      hrep', Measure.support_eq_forall_isOpen]
    ext t; simp only [mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ht ↦ ?_, fun ht U h1U hUo ↦ ?_⟩
    · by_contra hne
      have hpos := ht _ hne isClosed_singleton.isOpen_compl
      rw [smul_apply, Measure.dirac_apply' _ isClosed_singleton.isOpen_compl.measurableSet,
        Set.indicator_of_notMem (not_not.mpr rfl)] at hpos
      simp at hpos
    · subst ht
      rw [smul_apply, Measure.dirac_apply' _ hUo.measurableSet, Set.indicator_of_mem h1U]
      simp
  have hsupp_ne : boundarySupport f ≠ Set.univ := by
    rw [hsupp]; intro h
    have : (∞ : OnePoint ℝ) ∈ ({((1 : ℝ) : OnePoint ℝ)} : Set (OnePoint ℝ)) := h ▸ mem_univ ∞
    simp at this
  have hint_I : (0 : ℂ) + ∫ s : OnePoint ℝ, atomicKernel s I
      ∂(Measure.dirac ((1 : ℝ) : OnePoint ℝ)) = I := by
    rw [zero_add, integral_dirac, atomicKernel_I]
  have hfI : f I = (1 + I) / 2 := by
    dsimp only [f]
    have h1I : (1 : ℂ) - I ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp at this
    rw [div_eq_div_iff h1I two_ne_zero]
    ring_nf; simp only [I_sq]; ring
  have hne_I : ((0 : ℂ) + ∫ s : OnePoint ℝ, atomicKernel s I
      ∂(Measure.dirac ((1 : ℝ) : OnePoint ℝ))) ≠ f I := by
    rw [hint_I, hfI]; intro h
    have := congrArg Complex.re h; norm_num at this
  exact ⟨hendo, hsupp, hsupp_ne, hrep', hint_I, hfI, hne_I⟩

/-! ### Non-real rational endofunctions -/

private lemma tendsto_ratEval_cobounded {R D : Polynomial ℂ} (hD : D ≠ 0)
    (hdeg : R = 0 ∨ R.natDegree < D.natDegree) :
    Tendsto (ratEval R D) (cobounded ℂ) (𝓝 0) := by
  rcases hdeg with rfl | hlt
  · refine tendsto_const_nhds.congr fun z ↦ by simp
  · set k := D.natDegree - R.natDegree
    have hk_ne : k ≠ 0 := Nat.sub_ne_zero_of_lt hlt
    have hDk : D.natDegree = R.natDegree + k := (Nat.add_sub_of_le hlt.le).symm
    have hlim : Tendsto (fun z : ℂ ↦
        (R.eval z / z ^ R.natDegree) * (z⁻¹) ^ k / (D.eval z / z ^ D.natDegree))
        (cobounded ℂ) (𝓝 (R.leadingCoeff * 0 / D.leadingCoeff)) :=
      ((tendsto_eval_div_pow_natDegree_cobounded R).mul
        (by
          have hpow := (tendsto_inv₀_cobounded (α := ℂ)).pow k
          rw [zero_pow hk_ne] at hpow
          exact hpow.congr fun z ↦ by rw [inv_pow])).div
        (tendsto_eval_div_pow_natDegree_cobounded D) (leadingCoeff_ne_zero.mpr hD)
    rw [mul_zero, zero_div] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_cobounded_le_norm (1 : ℝ)] with z hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp (one_pos.trans_le hz)
    rw [ratEval_apply, hDk, pow_add, inv_pow]
    field_simp [pow_ne_zero R.natDegree hz0, pow_ne_zero k hz0]

private lemma differentiableAt_ratEval_of_im_nonneg {R D : Polynomial ℂ}
    (hD_roots : ∀ z : ℂ, D.eval z = 0 → z.im < 0) {z : ℂ} (hz : 0 ≤ z.im) :
    DifferentiableAt ℂ (ratEval R D) z :=
  R.differentiableAt.div D.differentiableAt fun h0 ↦ (hD_roots z h0).not_ge hz

/-- Boundary regularity and infimum properties for a proper rational function $\psi = R / D$ whose
denominator has all roots in $\mathbb{C}_-$: $x \mapsto \mathrm{Im}\,\psi(x)$ is continuous on
$\mathbb{R}$, tends to $0$ at $\pm\infty$, is bounded below with infimum $\le 0$, and its
continuous extension to $\overline{\mathbb{R}}$ (with value $0$ at $\infty$) attains this infimum
on $\overline{\mathbb{R}}$ (and at a finite point of $\mathbb{R}$ whenever the infimum is
negative). -/
theorem continuous_and_tendsto_im_ratEval_lowerHalfPlane {R D : Polynomial ℂ} (hD : D ≠ 0)
    (hdeg : R = 0 ∨ R.natDegree < D.natDegree)
    (hD_roots : ∀ z : ℂ, D.eval z = 0 → z.im < 0) :
    let ψ : ℂ → ℂ := ratEval R D
    let ψ_ext : OnePoint ℝ → ℝ := OnePoint.rec 0 fun x : ℝ ↦ (ψ (x : ℂ)).im
    Continuous (fun x : ℝ ↦ (ψ (x : ℂ)).im) ∧
      Tendsto (fun x : ℝ ↦ (ψ (x : ℂ)).im) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ (ψ (x : ℂ)).im) atBot (𝓝 0) ∧
      BddBelow (Set.range fun x : ℝ ↦ (ψ (x : ℂ)).im) ∧
      sInf (Set.range fun x : ℝ ↦ (ψ (x : ℂ)).im) ≤ 0 ∧
      Continuous ψ_ext ∧
      (∃ s₀ : OnePoint ℝ, ψ_ext s₀ = sInf (Set.range fun x : ℝ ↦ (ψ (x : ℂ)).im) ∧
        ∀ s : OnePoint ℝ, ψ_ext s₀ ≤ ψ_ext s) ∧
      (sInf (Set.range fun x : ℝ ↦ (ψ (x : ℂ)).im) < 0 →
        ∃ x₀ : ℝ, (ψ (x₀ : ℂ)).im = sInf (Set.range fun x : ℝ ↦ (ψ (x : ℂ)).im)) := by
  intro ψ ψ_ext
  have hcont_x : Continuous (fun x : ℝ ↦ (ψ (x : ℂ)).im) :=
    continuous_im.comp <| continuous_iff_continuousAt.mpr fun x ↦
      (differentiableAt_ratEval_of_im_nonneg hD_roots (by simp : 0 ≤ (x : ℂ).im)).continuousAt.comp
        Complex.continuous_ofReal.continuousAt
  have hcob_ψ : Tendsto (fun z : ℂ ↦ (ψ z).im) (cobounded ℂ) (𝓝 0) :=
    (continuous_im.tendsto (0 : ℂ)).comp (tendsto_ratEval_cobounded hD hdeg)
  have hcoe_cob : Tendsto ((↑) : ℝ → ℂ) (cobounded ℝ) (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    exact tendsto_norm_cobounded_atTop.congr (fun x : ℝ ↦ by simp)
  have htop : Tendsto (fun x : ℝ ↦ (ψ (x : ℂ)).im) atTop (𝓝 0) :=
    hcob_ψ.comp (hcoe_cob.comp (tendsto_norm_atTop_iff_cobounded.mp tendsto_abs_atTop_atTop))
  have hbot : Tendsto (fun x : ℝ ↦ (ψ (x : ℂ)).im) atBot (𝓝 0) :=
    hcob_ψ.comp (hcoe_cob.comp (tendsto_norm_atTop_iff_cobounded.mp tendsto_abs_atBot_atTop))
  have hcont_ext : Continuous ψ_ext := (OnePoint.continuous_iff ψ_ext).mpr
    ⟨by rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
        exact hcob_ψ.comp hcoe_cob,
     hcont_x⟩
  obtain ⟨s₀, -, hs₀_min⟩ := isCompact_univ.exists_isMinOn univ_nonempty hcont_ext.continuousOn
  have hs₀_le : ∀ s : OnePoint ℝ, ψ_ext s₀ ≤ ψ_ext s := fun s ↦ hs₀_min (mem_univ s)
  have hbdd : BddBelow (Set.range fun x : ℝ ↦ (ψ (x : ℂ)).im) :=
    ⟨ψ_ext s₀, by rintro _ ⟨x, rfl⟩; exact hs₀_le (x : OnePoint ℝ)⟩
  have hsInf_eq : ψ_ext s₀ = sInf (Set.range fun x : ℝ ↦ (ψ (x : ℂ)).im) := by
    refine le_antisymm (le_csInf (range_nonempty _)
      (by rintro _ ⟨x, rfl⟩; exact hs₀_le (x : OnePoint ℝ))) ?_
    induction s₀ using OnePoint.rec with
    | coe x₀ => exact csInf_le hbdd ⟨x₀, rfl⟩
    | infty =>
      change sInf (Set.range fun x : ℝ ↦ (ψ (x : ℂ)).im) ≤ 0
      exact ge_of_tendsto' htop fun x ↦ csInf_le hbdd ⟨x, rfl⟩
  have hsInf_nonpos : sInf (Set.range fun x : ℝ ↦ (ψ (x : ℂ)).im) ≤ 0 :=
    hsInf_eq ▸ hs₀_le ∞
  refine ⟨hcont_x, htop, hbot, hbdd, hsInf_nonpos, hcont_ext,
    ⟨s₀, hsInf_eq, hs₀_le⟩, fun hlt ↦ ?_⟩
  induction s₀ using OnePoint.rec with
  | infty =>
    exfalso; rw [← hsInf_eq] at hlt; exact lt_irrefl (0 : ℝ) hlt
  | coe x₀ => exact ⟨x₀, hsInf_eq⟩

/-- Criterion for a general rational function $\varphi(z) = a z + (b + i c) +
\sum_{s \in S} r_s / (s - z) + \psi(z)$ ($a \ge 0$, $r_s > 0$, $\psi = R / D$ proper with all roots
of $D$ in $\mathbb{C}_-$, and $\varphi$ not equal to a real constant) to be an endofunction of
$\mathbb{C}_+$: $\varphi \in \mathrm{End}(\mathbb{C}_+) \iff
-\inf_{x \in \mathbb{R}} \mathrm{Im}\,\psi(x) \le c$. -/
theorem isEndofunction_nonreal_rational_iff {a b c : ℝ} (ha : 0 ≤ a) {S : Finset ℝ}
    {res : ℝ → ℝ} (hres : ∀ s ∈ S, 0 < res s) {R D : Polynomial ℂ} (hD : D ≠ 0)
    (hdeg : R = 0 ∨ R.natDegree < D.natDegree)
    (hD_roots : ∀ z : ℂ, D.eval z = 0 → z.im < 0)
    (hconst : ¬ ∃ k : ℝ, ∀ z ∈ upperHalfPlaneSet,
      (a : ℂ) * z + ((b : ℂ) + I * (c : ℂ)) + (∑ s ∈ S, (res s : ℂ) / ((s : ℂ) - z)) +
        ratEval R D z = k) :
    IsEndofunction (fun z ↦ (a : ℂ) * z + ((b : ℂ) + I * (c : ℂ)) +
      (∑ s ∈ S, (res s : ℂ) / ((s : ℂ) - z)) + ratEval R D z) ↔
      -sInf (Set.range fun x : ℝ ↦ (ratEval R D (x : ℂ)).im) ≤ c := by
  let ψ := ratEval R D
  let φ : ℂ → ℂ := fun z ↦ (a : ℂ) * z + ((b : ℂ) + I * (c : ℂ)) +
    (∑ s ∈ S, (res s : ℂ) / ((s : ℂ) - z)) + ψ z
  obtain ⟨hcont_x, _, _, hbdd, hsInf_nonpos, -, -, -⟩ :=
    continuous_and_tendsto_im_ratEval_lowerHalfPlane hD hdeg hD_roots
  have hψ_diff : DifferentiableOn ℂ ψ upperHalfPlaneSet := fun z hz ↦
    (differentiableAt_ratEval_of_im_nonneg hD_roots (le_of_lt hz)).differentiableWithinAt
  have hsum_diff : DifferentiableOn ℂ (fun z ↦ ∑ s ∈ S, (res s : ℂ) / ((s : ℂ) - z))
      upperHalfPlaneSet := by
    refine DifferentiableOn.fun_sum fun s _ ↦ (differentiableOn_const _).div
      ((differentiableOn_const _).sub differentiableOn_id) fun z hz h0 ↦ ?_
    have hzim : 0 < z.im := hz
    have him0 : -z.im = 0 := by
      simpa only [sub_im, ofReal_im, zero_sub, zero_im] using congrArg Complex.im h0
    linarith
  have hφ_diff : DifferentiableOn ℂ φ upperHalfPlaneSet :=
    ((((differentiableOn_id.const_mul _).add (differentiableOn_const _)).add hsum_diff).add
      hψ_diff)
  refine ⟨fun hendo ↦ ?_, fun hle ↦ ?_⟩
  · by_contra hlt; push Not at hlt
    have hsInf_lt : sInf (Set.range fun x : ℝ ↦ (ψ (x : ℂ)).im) < -c := by linarith
    obtain ⟨_, ⟨x₁, rfl⟩, hx₁⟩ := (csInf_lt_iff hbdd (range_nonempty _)).mp hsInf_lt
    have hneg₁ : c + (ψ (x₁ : ℂ)).im < 0 := by linarith
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp <|
      (continuous_const.add hcont_x).continuousAt.preimage_mem_nhds
        ((isOpen_gt' (0 : ℝ)).mem_nhds hneg₁)
    obtain ⟨x₂, hx₂_mem, hx₂_notS⟩ :=
      ((Set.Ioo_infinite (by linarith : x₁ - δ < x₁ + δ)).sdiff S.finite_toSet).nonempty
    have hx₂_neg : c + (ψ (x₂ : ℂ)).im < 0 := hball
      (by rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
          constructor <;> linarith [hx₂_mem.1, hx₂_mem.2])
    have hsum_cont : ContinuousAt (fun z ↦ ∑ s ∈ S, (res s : ℂ) / ((s : ℂ) - z)) (x₂ : ℂ) := by
      have haux : ∀ T : Finset ℝ, x₂ ∉ T →
          ContinuousAt (fun z : ℂ ↦ ∑ s ∈ T, (res s : ℂ) / ((s : ℂ) - z)) (x₂ : ℂ) := by
        intro T hT
        induction T using Finset.induction_on with
        | empty => simpa using continuousAt_const
        | @insert s U hs ih =>
          have hsum_eq : (fun z : ℂ ↦ ∑ u ∈ insert s U, (res u : ℂ) / ((u : ℂ) - z)) =
              fun z : ℂ ↦ (res s : ℂ) / ((s : ℂ) - z) + ∑ u ∈ U, (res u : ℂ) / ((u : ℂ) - z) := by
            ext z; exact Finset.sum_insert hs
          rw [hsum_eq]
          refine (continuousAt_const.div (continuousAt_const.sub continuousAt_id) fun h0 ↦
            hT ?_).add (ih fun hU ↦ hT (Finset.mem_insert_of_mem hU))
          have := Complex.ofReal_injective (sub_eq_zero.mp h0); subst this
          exact Finset.mem_insert_self _ _
      exact haux S hx₂_notS
    have hcont_φ : ContinuousAt φ (x₂ : ℂ) :=
      (((continuousAt_const.mul continuousAt_id).add continuousAt_const).add hsum_cont).add
        (differentiableAt_ratEval_of_im_nonneg hD_roots (by simp)).continuousAt
    have hφ_x₂_im : (φ (x₂ : ℂ)).im = c + (ψ (x₂ : ℂ)).im := by
      dsimp only [φ]
      have hsum_im : (∑ s ∈ S, (res s : ℂ) / ((s : ℂ) - (x₂ : ℂ))).im = 0 := by
        rw [show (∑ s ∈ S, (res s : ℂ) / ((s : ℂ) - (x₂ : ℂ))) =
          ((∑ s ∈ S, res s / (s - x₂) : ℝ) : ℂ) by push_cast; rfl, ofReal_im]
      simp [hsum_im]
    have hlim_neg : Tendsto (fun y : ℝ ↦ (φ ((x₂ : ℂ) + I * (y : ℂ))).im)
        (𝓝[>] (0 : ℝ)) (𝓝 (φ (x₂ : ℂ)).im) :=
      (continuous_im.continuousAt.comp hcont_φ).tendsto.comp (tendsto_add_ray_nhdsWithin' x₂ I)
    have hev := (hlim_neg.eventually ((isOpen_gt' (0 : ℝ)).mem_nhds (hφ_x₂_im ▸ hx₂_neg))).and
      self_mem_nhdsWithin
    obtain ⟨y, hy_neg, hy_pos⟩ := hev.exists
    linarith [(isEndofunction_iff.mp hendo).2 ((x₂ : ℂ) + I * (y : ℂ))
      (by change 0 < ((x₂ : ℂ) + I * (y : ℂ)).im; simp [hy_pos])]
  · have hc_nonneg : 0 ≤ c := by linarith
    have hψc_im : ∀ z ∈ upperHalfPlaneSet, 0 ≤ c + (ψ z).im := fun z₀ hz₀ ↦ by
      by_contra hneg; push Not at hneg
      let ε : ℝ := -(c + (ψ z₀).im) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      let H : OnePoint ℂ → ℝ := OnePoint.rec (c + ε) fun z : ℂ ↦ c + ε + (ψ z).im
      have hH_nhds : ∀ t : OnePoint ℝ, {p : OnePoint ℂ | 0 < H p} ∈ 𝓝 (coeOnePointReal t) := by
        intro t; induction t using OnePoint.rec with
        | infty =>
          rw [coeOnePointReal_infty]
          have hH_inf : ContinuousAt H ∞ := by
            rw [OnePoint.continuousAt_infty', coclosedCompact_eq_cocompact,
              ← Metric.cobounded_eq_cocompact]
            have h0 : Tendsto (fun z : ℂ ↦ c + ε + (ψ z).im) (cobounded ℂ) (𝓝 (c + ε + 0)) :=
              tendsto_const_nhds.add
                ((continuous_im.tendsto (0 : ℂ)).comp (tendsto_ratEval_cobounded hD hdeg))
            rw [add_zero] at h0
            exact h0
          have hinf_pos : 0 < H ∞ := by change 0 < c + ε; linarith
          exact hH_inf.preimage_mem_nhds ((isOpen_lt' (0 : ℝ)).mem_nhds hinf_pos)
        | coe x =>
          rw [coeOnePointReal_coe]
          have hH_coe : ContinuousAt H ((x : ℂ) : OnePoint ℂ) := OnePoint.continuousAt_coe.mpr
            (continuousAt_const.add (continuous_im.continuousAt.comp
              (differentiableAt_ratEval_of_im_nonneg hD_roots (by simp)).continuousAt))
          have hgx : sInf (Set.range fun u : ℝ ↦ (ψ (u : ℂ)).im) ≤ (ψ (x : ℂ)).im :=
            csInf_le hbdd ⟨x, rfl⟩
          have hcoe_pos : 0 < H ((x : ℂ) : OnePoint ℂ) := by
            change 0 < c + ε + (ψ (x : ℂ)).im; linarith
          exact hH_coe.preimage_mem_nhds ((isOpen_lt' (0 : ℝ)).mem_nhds hcoe_pos)
      let U : Set (OnePoint ℂ) := interior {p : OnePoint ℂ | 0 < H p}
      have hnonneg_ε := im_nonneg_of_im_nonneg_nhds_onePointReal
        ((differentiableOn_const (I * ((c + ε : ℝ) : ℂ))).add hψ_diff) isOpen_interior
        (fun _ ⟨t, ht⟩ ↦ ht ▸ mem_interior_iff_mem_nhds.mpr (hH_nhds t))
        (fun z _ hzU ↦ by
          have hp : 0 < H (z : OnePoint ℂ) := interior_subset hzU
          change 0 < c + ε + (ψ z).im at hp
          change 0 ≤ (I * ((c + ε : ℝ) : ℂ) + ψ z).im
          rw [add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]; linarith) z₀ hz₀
      change 0 ≤ (I * ((c + ε : ℝ) : ℂ) + ψ z₀).im at hnonneg_ε
      rw [add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im] at hnonneg_ε
      dsimp only [ε] at hnonneg_ε; linarith
    have hφ_im : ∀ z ∈ upperHalfPlaneSet, 0 ≤ (φ z).im := fun z hz ↦ by
      have hzim : 0 < z.im := hz
      have h0_im : 0 ≤ ((a : ℂ) * z + (b : ℂ) + ∑ s ∈ S, (res s : ℂ) / ((s : ℂ) - z)).im := by
        rw [real_rational_eq_nevanlinnaIntegral ha (fun s hs ↦ (hres s hs).le) hzim.ne']
        have : IsFiniteMeasure (ENNReal.ofReal a • Measure.dirac (∞ : OnePoint ℝ)) := ⟨by
          rw [smul_apply, smul_eq_mul]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
        have : IsFiniteMeasure
            (∑ s ∈ S, ENNReal.ofReal (res s / (1 + s ^ 2)) • Measure.dirac (s : OnePoint ℝ)) :=
          isFiniteMeasure_finset_sum_dirac _
        exact nevanlinnaIntegral_im_nonneg _ _ hz
      have hsplit : (φ z).im =
          ((a : ℂ) * z + (b : ℂ) + ∑ s ∈ S, (res s : ℂ) / ((s : ℂ) - z)).im +
            (c + (ψ z).im) := by
        dsimp only [φ]; simp [add_im]; ring
      linarith [hψc_im z hz]
    exact ((im_nonneg_iff_isEndofunction_or_eq_const hφ_diff).mp hφ_im).resolve_right hconst

/-- Representing measure of a general rational endofunction $\varphi(z) = a z + (b + i c) +
\sum_{s \in S} r_s / (s - z) + \psi(z)$ ($a \ge 0$, $r_s > 0$, $\psi = R / D$ proper with all roots
of $D$ in $\mathbb{C}_-$, and $-\inf_{x \in \mathbb{R}} \mathrm{Im}\,\psi(x) \le c$). -/
theorem representingMeasure_nonreal_rational {a b c : ℝ} (ha : 0 ≤ a) {S : Finset ℝ}
    {res : ℝ → ℝ} (hres : ∀ s ∈ S, 0 < res s) {R D : Polynomial ℂ} (hD : D ≠ 0)
    (hdeg : R = 0 ∨ R.natDegree < D.natDegree)
    (hD_roots : ∀ z : ℂ, D.eval z = 0 → z.im < 0)
    (hc : -sInf (Set.range fun x : ℝ ↦ (ratEval R D (x : ℂ)).im) ≤ c) :
    let ψ := ratEval R D
    let φ : ℂ → ℂ := fun z ↦ (a : ℂ) * z + ((b : ℂ) + I * (c : ℂ)) +
      (∑ s ∈ S, (res s : ℂ) / ((s : ℂ) - z)) + ψ z
    representingMeasure φ =
      (ENNReal.ofReal a • Measure.dirac ∞ +
        ∑ s ∈ S, ENNReal.ofReal (res s / (1 + s ^ 2)) • Measure.dirac (s : OnePoint ℝ)) +
      Measure.map ((↑) : ℝ → OnePoint ℝ)
        (volume.withDensity fun x : ℝ ↦
          ENNReal.ofReal ((c + (ψ (x : ℂ)).im) / (Real.pi * (1 + x ^ 2)))) := by
  intro ψ φ
  obtain ⟨hcont_g, _, _, hbdd, hsInf_nonpos, hcont_ext, -, -⟩ :=
    continuous_and_tendsto_im_ratEval_lowerHalfPlane hD hdeg hD_roots
  let g : ℝ → ℝ := fun x ↦ (ψ (x : ℂ)).im
  have hfg_nn : ∀ x : ℝ, 0 ≤ c + g x := fun x ↦ by
    have := csInf_le hbdd ⟨x, rfl⟩; dsimp [g]; linarith
  obtain ⟨M, hM_pos, hM⟩ :=
    (isCompact_univ.image hcont_ext).isBounded.exists_pos_norm_le
  have hg_le : ∀ x : ℝ, |g x| ≤ M := fun x ↦ by
    have hm := hM (g x) ⟨(x : OnePoint ℝ), mem_univ _, rfl⟩
    simpa [Real.norm_eq_abs] using hm
  let w : ℝ → ℝ := fun x ↦ (c + g x) / (Real.pi * (1 + x ^ 2))
  have hw_nn : ∀ x : ℝ, 0 ≤ w x := fun x ↦ div_nonneg (hfg_nn x) (by positivity)
  have hw_int : Integrable w volume := by
    refine ((integrable_inv_one_add_sq.const_mul ((|c| + M) / Real.pi))).mono'
      (hcont_g.const_add c |>.div (by fun_prop) fun _ ↦ by positivity).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hw_nn x)]
    dsimp only [w]
    rw [div_eq_mul_inv, mul_inv_rev]
    have hcg_le : c + g x ≤ |c| + M := add_le_add (le_abs_self c) ((le_abs_self _).trans (hg_le x))
    calc
      (c + g x) * ((1 + x ^ 2)⁻¹ * Real.pi⁻¹)
        ≤ (|c| + M) * ((1 + x ^ 2)⁻¹ * Real.pi⁻¹) :=
          mul_le_mul_of_nonneg_right hcg_le (by positivity)
      _ = (|c| + M) / Real.pi * (1 + x ^ 2)⁻¹ := by rw [div_eq_mul_inv]; ring
  let ρ₁ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (w x)
  have : IsFiniteMeasure ρ₁ := isFiniteMeasure_withDensity_ofReal hw_int.hasFiniteIntegral
  let ν₁ : Measure (OnePoint ℝ) := ρ₁.map ((↑) : ℝ → OnePoint ℝ)
  have hν₁_mk : ν₁ = mkOnePointMeasure 0 ρ₁ := by simp [ν₁, mkOnePointMeasure_def]
  have : IsFiniteMeasure ν₁ := hν₁_mk ▸ inferInstance
  let P_ker : ℂ → ℝ → ℝ := fun z x ↦ z.im / (Real.pi * ((x - z.re) ^ 2 + z.im ^ 2))
  have hP_nn : ∀ {z : ℂ}, z ∈ upperHalfPlaneSet → ∀ x : ℝ, 0 ≤ P_ker z x :=
    fun {z} (hz : 0 < z.im) x ↦ div_nonneg hz.le (by positivity)
  have hP_int : ∀ {z : ℂ}, z ∈ upperHalfPlaneSet → Integrable (P_ker z) volume :=
    fun {z} (hz : 0 < z.im) ↦ by
      have heq : P_ker z = fun x ↦ (Real.pi * z.im)⁻¹ * (1 + (z.im⁻¹ * (x - z.re)) ^ 2)⁻¹ := by
        ext x; dsimp only [P_ker]
        field_simp [Real.pi_ne_zero, hz.ne', (by positivity : (x - z.re) ^ 2 + z.im ^ 2 ≠ 0)]
        ring
      rw [heq]
      have h1 : Integrable (fun y : ℝ ↦ (1 + (z.im⁻¹ * y) ^ 2)⁻¹) volume := by
        simpa [mul_pow] using integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hz.ne')
      exact (h1.comp_sub_right z.re).const_mul _
  have hP_int_one : ∀ {z : ℂ}, z ∈ upperHalfPlaneSet → ∫ x : ℝ, P_ker z x = 1 :=
    fun {z} (hz : 0 < z.im) ↦ by
      have heq : P_ker z = fun x ↦ (Real.pi * z.im)⁻¹ * (1 + (z.im⁻¹ * (x - z.re)) ^ 2)⁻¹ := by
        ext x; dsimp only [P_ker]
        field_simp [Real.pi_ne_zero, hz.ne', (by positivity : (x - z.re) ^ 2 + z.im ^ 2 ≠ 0)]
        ring
      rw [heq, integral_const_mul,
        integral_sub_right_eq_self (fun y : ℝ ↦ (1 + (z.im⁻¹ * y) ^ 2)⁻¹) z.re,
        integral_univ_inv_one_add_mul_sq z.im⁻¹, abs_inv, div_inv_eq_mul, abs_of_pos hz]
      field_simp [Real.pi_ne_zero, hz.ne']
  have hRHS_im : ∀ {z : ℂ}, z ∈ upperHalfPlaneSet →
      (nevanlinnaIntegral (ψ I).re ν₁ z).im = c + ∫ x : ℝ, P_ker z x * g x := fun {z} hz ↦ by
    have hzim : 0 < z.im := hz
    rw [hν₁_mk, nevanlinnaIntegral_eq_add_integral_realPartMeasure (ψ I).re _ hzim.ne',
      mkOnePointMeasure_real_infty, realPartMeasure_mkOnePointMeasure]
    simp only [NNReal.coe_zero, ofReal_zero, zero_mul, add_zero, add_im, ofReal_im, zero_add]
    have hw_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (w x)) :=
      (hcont_g.const_add c |>.div (by fun_prop) fun _ ↦ by positivity).measurable.ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul hw_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hint_c : Integrable (fun x : ℝ ↦
        (ENNReal.ofReal (w x)).toReal • ((1 + (x : ℂ) * z) / ((x : ℂ) - z))) volume := by
      refine (hw_int.norm.const_mul
        ((‖z + I‖ + ‖z - I‖) / (‖z + I‖ - ‖z - I‖))).mono' ?_ (ae_of_all _ fun x ↦ ?_)
      · refine (hw_meas.ennreal_toReal.smul ?_).aestronglyMeasurable
        simpa only [← TauCeti.nevanlinnaKernel_def] using
          (TauCeti.continuous_nevanlinnaKernel hzim.ne').measurable
      · rw [norm_smul, ENNReal.toReal_ofReal (hw_nn x), ← TauCeti.nevanlinnaKernel_def, mul_comm]
        exact mul_le_mul_of_nonneg_right (TauCeti.norm_nevanlinnaKernel_le hz x) (norm_nonneg _)
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_c]
    have hpt : (fun x : ℝ ↦
        Complex.imCLM ((ENNReal.ofReal (w x)).toReal • ((1 + (x : ℂ) * z) / ((x : ℂ) - z)))) =
        fun x : ℝ ↦ P_ker z x * c + P_ker z x * g x := by
      ext x; rw [Complex.imCLM_apply, ENNReal.toReal_ofReal (hw_nn x), Complex.smul_im,
        ← TauCeti.nevanlinnaKernel_def, TauCeti.nevanlinnaKernel_im, smul_eq_mul]
      have hnsq : normSq ((x : ℂ) - z) = (x - z.re) ^ 2 + z.im ^ 2 := by
        simp only [normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im]; ring
      dsimp only [w, P_ker]; rw [hnsq]
      field_simp [Real.pi_ne_zero, (by positivity : 1 + x ^ 2 ≠ 0),
        (by positivity : (x - z.re) ^ 2 + z.im ^ 2 ≠ 0)]
    have hint_Pg : Integrable (fun x : ℝ ↦ P_ker z x * g x) volume :=
      ((hP_int hz).mul_const M).mono'
        (((hP_int hz).aestronglyMeasurable).mul hcont_g.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP_nn hz x)]
          exact mul_le_mul_of_nonneg_left (hg_le x) (hP_nn hz x))
    rw [hpt, integral_add ((hP_int hz).mul_const c) hint_Pg, integral_mul_const,
      hP_int_one hz, one_mul]
  have hPg_coe : ∀ x₀ : ℝ,
      Tendsto (fun z : ℂ ↦ ∫ x : ℝ, P_ker z x * g x)
        (𝓝[upperHalfPlaneSet] (x₀ : ℂ)) (𝓝 (g x₀)) := fun x₀ ↦ by
    have hlim_dom : Tendsto (fun z : ℂ ↦ ∫ t : ℝ, (Real.pi * (1 + t ^ 2))⁻¹ * g (z.im * t + z.re))
        (𝓝[upperHalfPlaneSet] (x₀ : ℂ))
        (𝓝 (∫ t : ℝ, (Real.pi * (1 + t ^ 2))⁻¹ * g x₀)) := by
      have hcont_inv : Continuous fun t : ℝ ↦ (Real.pi * (1 + t ^ 2))⁻¹ :=
        Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity
      refine tendsto_integral_filter_of_dominated_convergence
        (fun t : ℝ ↦ (Real.pi * (1 + t ^ 2))⁻¹ * M)
        (Eventually.of_forall fun z ↦
          (hcont_inv.mul (hcont_g.comp (by fun_prop))).aestronglyMeasurable)
        (Eventually.of_forall fun z ↦ ae_of_all _ fun t ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hg_le _) (by positivity))
        ((by simpa [mul_inv_rev, mul_comm] using
          integrable_inv_one_add_sq.const_mul Real.pi⁻¹ :
            Integrable (fun t : ℝ ↦ (Real.pi * (1 + t ^ 2))⁻¹) volume).mul_const M)
        (ae_of_all _ fun t ↦ ?_)
      have hzt : Tendsto (fun z : ℂ ↦ z.im * t + z.re)
          (𝓝[upperHalfPlaneSet] (x₀ : ℂ)) (𝓝 x₀) := by
        have h0 : Tendsto (fun z : ℂ ↦ z.im * t + z.re) (𝓝 (x₀ : ℂ)) (𝓝 x₀) := by
          simpa using ((continuous_im.tendsto (x₀ : ℂ)).mul_const t).add
            (continuous_re.tendsto (x₀ : ℂ))
        exact h0.mono_left nhdsWithin_le_nhds
      exact (hcont_g.tendsto x₀ |>.comp hzt).const_mul _
    have hint_gx₀ : (∫ t : ℝ, (Real.pi * (1 + t ^ 2))⁻¹ * g x₀) = g x₀ := by
      rw [integral_mul_const, show (fun t : ℝ ↦ (Real.pi * (1 + t ^ 2))⁻¹) =
        fun t ↦ Real.pi⁻¹ * (1 + t ^ 2)⁻¹ by ext t; rw [mul_inv_rev, mul_comm],
        integral_const_mul, integral_univ_inv_one_add_sq, inv_mul_cancel₀ Real.pi_ne_zero, one_mul]
    rw [hint_gx₀] at hlim_dom
    refine hlim_dom.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z.im)
    have hcomp := Measure.integral_comp_inv_mul_left
      (fun t : ℝ ↦ (Real.pi * (1 + t ^ 2))⁻¹ * g (z.im * t + z.re)) z.im
    rw [abs_of_pos hz, smul_eq_mul] at hcomp
    have hcomp' : (∫ t : ℝ, (Real.pi * (1 + t ^ 2))⁻¹ * g (z.im * t + z.re)) =
        z.im⁻¹ * ∫ x : ℝ, (Real.pi * (1 + (z.im⁻¹ * x) ^ 2))⁻¹ *
          g (z.im * (z.im⁻¹ * x) + z.re) := by
      rw [hcomp, inv_mul_cancel_left₀ hz.ne']
    rw [hcomp', ← integral_const_mul,
      ← integral_sub_right_eq_self
        (fun x : ℝ ↦ z.im⁻¹ * ((Real.pi * (1 + (z.im⁻¹ * x) ^ 2))⁻¹ *
          g (z.im * (z.im⁻¹ * x) + z.re))) z.re]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [P_ker]
    rw [mul_inv_cancel_left₀ hz.ne', sub_add_cancel]
    field_simp [Real.pi_ne_zero, hz.ne', (by positivity : (x - z.re) ^ 2 + z.im ^ 2 ≠ 0)]; ring
  have hPg_inf : Tendsto (fun z : ℂ ↦ ∫ x : ℝ, P_ker z x * g x)
      (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hcob_g : Tendsto g (cobounded ℝ) (𝓝 0) := by
      have hcoe_cob : Tendsto ((↑) : ℝ → ℂ) (cobounded ℝ) (cobounded ℂ) := by
        rw [← tendsto_norm_atTop_iff_cobounded]
        exact tendsto_norm_cobounded_atTop.congr (fun x : ℝ ↦ by simp)
      exact ((continuous_im.tendsto (0 : ℂ)).comp
        (tendsto_ratEval_cobounded hD hdeg)).comp hcoe_cob
    have hev_g := (Metric.tendsto_nhds.mp hcob_g) (ε / 2) (half_pos hε)
    rw [Filter.Eventually, (Filter.hasBasis_cobounded_norm (E := ℝ)).mem_iff] at hev_g
    obtain ⟨T₀, _, hT₀⟩ := hev_g
    let T : ℝ := max T₀ 1
    have hT_pos : 0 < T := lt_of_lt_of_le one_pos (le_max_right _ _)
    let L : ℝ := max (2 * T + 1) (16 * T * M / (Real.pi * ε) + 1)
    filter_upwards [Filter.inter_mem (Filter.mem_inf_of_left (eventually_cobounded_le_norm L))
      (Filter.mem_inf_of_right (mem_principal_self upperHalfPlaneSet))] with z ⟨hzL, hzH⟩
    have hzim : 0 < z.im := hzH
    have hz_pos : 0 < ‖z‖ := (by positivity : 0 < 2 * T + 1).trans_le
      ((le_max_left _ _).trans hzL)
    rw [Real.dist_eq, sub_zero]
    have hint_Pg : Integrable (fun x : ℝ ↦ P_ker z x * g x) volume :=
      ((hP_int hzH).mul_const M).mono'
        (((hP_int hzH).aestronglyMeasurable).mul hcont_g.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP_nn hzH x)]
          exact mul_le_mul_of_nonneg_left (hg_le x) (hP_nn hzH x))
    have hnorm_le : |∫ x : ℝ, P_ker z x * g x| ≤ ∫ x : ℝ, P_ker z x * |g x| := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (hP_nn hzH _)] using
        norm_integral_le_integral_norm (fun x : ℝ ↦ P_ker z x * g x)
    have hint_abs : Integrable (fun x : ℝ ↦ P_ker z x * |g x|) volume := hint_Pg.norm.congr
      (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs, abs_of_nonneg (hP_nn hzH x)])
    have hsplit : (∫ x : ℝ, P_ker z x * |g x|) =
        (∫ x in Icc (-T) T, P_ker z x * |g x|) + (∫ x in (Icc (-T) T)ᶜ, P_ker z x * |g x|) :=
      (integral_add_compl measurableSet_Icc hint_abs).symm
    have h_in : (∫ x in Icc (-T) T, P_ker z x * |g x|) ≤
        2 * T * (4 * M / (Real.pi * ‖z‖)) := by
      have hpt_in : ∀ x ∈ Icc (-T) T, P_ker z x * |g x| ≤ 4 * M / (Real.pi * ‖z‖) := by
        intro x hx
        have hx_abs : |x| ≤ T := abs_le.mpr hx
        have hz2T : 2 * T < ‖z‖ :=
          (lt_add_one (2 * T)).trans_le ((le_max_left _ _).trans hzL)
        have hden_ge : ‖z‖ / 2 ≤ ‖(x : ℂ) - z‖ := by
          have htri : ‖z‖ - ‖(x : ℂ)‖ ≤ ‖(x : ℂ) - z‖ := by
            rw [norm_sub_rev]; exact norm_sub_norm_le z (x : ℂ)
          rw [Complex.norm_real, Real.norm_eq_abs] at htri; linarith
        have hsq_ge : (‖z‖ / 2) ^ 2 ≤ (x - z.re) ^ 2 + z.im ^ 2 := by
          have hnsq : ‖(x : ℂ) - z‖ ^ 2 = (x - z.re) ^ 2 + z.im ^ 2 := by
            rw [← normSq_eq_norm_sq, normSq_apply]; simp; ring
          rw [← hnsq]; exact pow_le_pow_left₀ (half_pos hz_pos).le hden_ge 2
        have hzim_le : z.im ≤ ‖z‖ := (le_abs_self _).trans (abs_im_le_norm z)
        have hP_le : P_ker z x ≤ 4 / (Real.pi * ‖z‖) := by
          dsimp only [P_ker]
          calc
            z.im / (Real.pi * ((x - z.re) ^ 2 + z.im ^ 2))
              ≤ ‖z‖ / (Real.pi * (‖z‖ / 2) ^ 2) := by gcongr
            _ = 4 / (Real.pi * ‖z‖) := by field_simp [Real.pi_ne_zero, hz_pos.ne']; ring
        calc
          P_ker z x * |g x| ≤ (4 / (Real.pi * ‖z‖)) * M :=
            mul_le_mul hP_le (hg_le x) (abs_nonneg _) (by positivity)
          _ = 4 * M / (Real.pi * ‖z‖) := by ring
      have hmeas_Icc : volume.real (Icc (-T) T) = 2 * T := by
        rw [Real.volume_real_Icc_of_le (by linarith)]; ring
      calc
        (∫ x in Icc (-T) T, P_ker z x * |g x|)
          ≤ ∫ _x in Icc (-T) T, (4 * M / (Real.pi * ‖z‖)) :=
            setIntegral_mono_on hint_abs.integrableOn (integrableOn_const (by simp))
              measurableSet_Icc hpt_in
        _ = 2 * T * (4 * M / (Real.pi * ‖z‖)) := by
            rw [setIntegral_const, hmeas_Icc, smul_eq_mul]
    have h_in_lt : 2 * T * (4 * M / (Real.pi * ‖z‖)) < ε / 2 := by
      have hz_gt : 16 * T * M / (Real.pi * ε) < ‖z‖ :=
        (lt_add_one _).trans_le ((le_max_right _ _).trans hzL)
      rw [show 2 * T * (4 * M / (Real.pi * ‖z‖)) = 8 * T * M / (Real.pi * ‖z‖) by ring,
        div_lt_iff₀ (mul_pos Real.pi_pos hz_pos)]
      have h2 := (div_lt_iff₀ (mul_pos Real.pi_pos hε)).mp hz_gt
      nlinarith [Real.pi_pos]
    have h_out : (∫ x in (Icc (-T) T)ᶜ, P_ker z x * |g x|) ≤ ε / 2 := by
      have hpt_out : ∀ x ∈ (Icc (-T) T)ᶜ, P_ker z x * |g x| ≤ P_ker z x * (ε / 2) := by
        intro x hx
        have hgt_T : T < |x| := by
          rw [mem_compl_iff, mem_Icc, not_and_or] at hx
          rcases hx with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have hle_ε : |g x| ≤ ε / 2 := by
          have hmem : dist (g x) 0 < ε / 2 := hT₀ (show x ∈ {y : ℝ | T₀ ≤ ‖y‖} from
            by simpa [Real.norm_eq_abs] using (le_max_left _ _).trans hgt_T.le)
          simpa [Real.dist_eq] using hmem.le
        exact mul_le_mul_of_nonneg_left hle_ε (hP_nn hzH x)
      calc
        (∫ x in (Icc (-T) T)ᶜ, P_ker z x * |g x|)
          ≤ ∫ x in (Icc (-T) T)ᶜ, P_ker z x * (ε / 2) :=
            setIntegral_mono_on hint_abs.integrableOn ((hP_int hzH).mul_const _).integrableOn
              measurableSet_Icc.compl hpt_out
        _ ≤ ∫ x : ℝ, P_ker z x * (ε / 2) :=
            setIntegral_le_integral ((hP_int hzH).mul_const _)
              (ae_of_all _ fun x ↦ mul_nonneg (hP_nn hzH x) (half_pos hε).le)
        _ = ε / 2 := by rw [integral_mul_const, hP_int_one hzH, one_mul]
    linarith
  let Δ : ℂ → ℂ := fun z ↦ (I * (c : ℂ) + ψ z) - nevanlinnaIntegral (ψ I).re ν₁ z
  have hψ_diff : DifferentiableOn ℂ ψ upperHalfPlaneSet := fun z hz ↦
    (differentiableAt_ratEval_of_im_nonneg hD_roots (le_of_lt hz)).differentiableWithinAt
  have hΔ_diff : DifferentiableOn ℂ Δ upperHalfPlaneSet :=
    ((differentiableOn_const _).add hψ_diff).sub (differentiableOn_nevanlinnaIntegral _ _)
  have hΔ_im_nhds : ∀ t : OnePoint ℝ,
      Tendsto (fun z : ℂ ↦ (Δ z).im)
        (comap ((↑) : ℂ → OnePoint ℂ) (𝓝 (coeOnePointReal t)) ⊓ 𝓟 upperHalfPlaneSet) (𝓝 0) := by
    intro t; induction t using OnePoint.rec with
    | infty =>
      rw [coeOnePointReal_infty, OnePoint.nhds_infty_eq, comap_sup, inf_sup_right]
      have hbot_p : comap ((↑) : ℂ → OnePoint ℂ) (pure ∞) = ⊥ := by
        rw [← principal_singleton, comap_principal, show ((↑) : ℂ → OnePoint ℂ) ⁻¹' {∞} = ∅ by
          ext z; simp, principal_empty]
      rw [hbot_p, bot_inf_eq, sup_bot_eq, comap_map OnePoint.coe_injective,
        coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      have hψ0 : Tendsto (fun z : ℂ ↦ (ψ z).im)
          (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 0) :=
        ((continuous_im.tendsto (0 : ℂ)).comp (tendsto_ratEval_cobounded hD hdeg)).mono_left
          inf_le_left
      have hsub := hψ0.sub hPg_inf
      rw [sub_self] at hsub
      exact hsub.congr' (by
        filter_upwards [Filter.mem_inf_of_right (mem_principal_self upperHalfPlaneSet)] with z hz
        dsimp only [Δ]; rw [sub_im, hRHS_im hz, add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]
        ring)
    | coe x₀ =>
      rw [coeOnePointReal_coe, OnePoint.nhds_coe_eq, comap_map OnePoint.coe_injective]
      have hψ_x₀ : Tendsto (fun z : ℂ ↦ (ψ z).im) (𝓝[upperHalfPlaneSet] (x₀ : ℂ)) (𝓝 (g x₀)) :=
        ((continuous_im.continuousAt.comp
          (differentiableAt_ratEval_of_im_nonneg hD_roots
            (by simp)).continuousAt).tendsto).mono_left nhdsWithin_le_nhds
      have hsub := hψ_x₀.sub (hPg_coe x₀)
      rw [sub_self] at hsub
      exact hsub.congr' (by
        filter_upwards [self_mem_nhdsWithin] with z hz
        dsimp only [Δ]; rw [sub_im, hRHS_im hz, add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]
        ring)
  have hΔ_im0 : ∀ z ∈ upperHalfPlaneSet, (Δ z).im = 0 := fun z₀ hz₀ ↦ by
    refine le_antisymm ?_ ?_
    · by_contra hpos; push Not at hpos
      let ε : ℝ := (Δ z₀).im / 2
      have hε : 0 < ε := half_pos hpos
      have hex_U : ∀ t : OnePoint ℝ, ∃ U_t : Set (OnePoint ℂ), IsOpen U_t ∧
          coeOnePointReal t ∈ U_t ∧
          ∀ z ∈ upperHalfPlaneSet, (z : OnePoint ℂ) ∈ U_t → (Δ z).im < ε := fun t ↦ by
        have hmem := eventually_inf_principal.mp
          ((hΔ_im_nhds t).eventually ((isOpen_gt' ε).mem_nhds hε))
        obtain ⟨W, hW_nhds, hW_sub⟩ := Filter.mem_comap.mp hmem
        obtain ⟨U_t, hU_sub, hU_open, htU⟩ := mem_nhds_iff.mp hW_nhds
        exact ⟨U_t, hU_open, htU, fun z hz hzU ↦ hW_sub (hU_sub hzU) hz⟩
      choose U_t hU_open htU hU_lt using hex_U
      have hnn := im_nonneg_of_im_nonneg_nhds_onePointReal
        ((hΔ_diff.neg).add_const (I * (ε : ℂ))) (isOpen_iUnion hU_open)
        (fun _ ⟨t, ht⟩ ↦ ht ▸ mem_iUnion.mpr ⟨t, htU t⟩)
        (fun z hz hzU ↦ by
          obtain ⟨t, hzt⟩ := mem_iUnion.mp hzU
          have := hU_lt t z hz hzt
          simp only [Pi.neg_apply, add_im, neg_im, mul_im, I_re, I_im,
            ofReal_re, ofReal_im]; linarith) z₀ hz₀
      simp only [Pi.neg_apply, add_im, neg_im, mul_im, I_re, I_im,
        ofReal_re, ofReal_im] at hnn
      dsimp only [ε] at hnn; linarith
    · by_contra hneg; push Not at hneg
      let ε : ℝ := -(Δ z₀).im / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      have hex_U : ∀ t : OnePoint ℝ, ∃ U_t : Set (OnePoint ℂ), IsOpen U_t ∧
          coeOnePointReal t ∈ U_t ∧
          ∀ z ∈ upperHalfPlaneSet, (z : OnePoint ℂ) ∈ U_t → -ε < (Δ z).im := fun t ↦ by
        have hmem := eventually_inf_principal.mp
          ((hΔ_im_nhds t).eventually ((isOpen_lt' (-ε)).mem_nhds (neg_neg_of_pos hε)))
        obtain ⟨W, hW_nhds, hW_sub⟩ := Filter.mem_comap.mp hmem
        obtain ⟨U_t, hU_sub, hU_open, htU⟩ := mem_nhds_iff.mp hW_nhds
        exact ⟨U_t, hU_open, htU, fun z hz hzU ↦ hW_sub (hU_sub hzU) hz⟩
      choose U_t hU_open htU hU_gt using hex_U
      have hnn := im_nonneg_of_im_nonneg_nhds_onePointReal
        (hΔ_diff.add_const (I * (ε : ℂ))) (isOpen_iUnion hU_open)
        (fun _ ⟨t, ht⟩ ↦ ht ▸ mem_iUnion.mpr ⟨t, htU t⟩)
        (fun z hz hzU ↦ by
          obtain ⟨t, hzt⟩ := mem_iUnion.mp hzU
          have := hU_gt t z hz hzt
          simp only [add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]; linarith)
        z₀ hz₀
      simp only [add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im] at hnn
      dsimp only [ε] at hnn; linarith
  obtain ⟨k₀, hk₀⟩ := (hΔ_diff.analyticOnNhd isOpen_upperHalfPlaneSet).eq_const_of_im_eq_const
    (c₀ := 0) (fun z hz ↦ hΔ_im0 z hz) isOpen_upperHalfPlaneSet
    ⟨⟨I, by simp [upperHalfPlaneSet]⟩, (convex_halfSpace_im_gt 0).isPreconnected⟩
  have hI_H : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have hk₀_zero : k₀ = 0 := by
    rw [← hk₀ I hI_H]
    refine Complex.ext ?_ (hΔ_im0 I hI_H)
    dsimp only [Δ]; simp
  have hψc_rep : ∀ z ∈ upperHalfPlaneSet,
      I * (c : ℂ) + ψ z = nevanlinnaIntegral (ψ I).re ν₁ z := fun z hz ↦
    sub_eq_zero.mp ((hk₀ z hz).trans hk₀_zero)
  let μ₀ : Measure (OnePoint ℝ) := ENNReal.ofReal a • Measure.dirac ∞ +
    ∑ s ∈ S, ENNReal.ofReal (res s / (1 + s ^ 2)) • Measure.dirac (s : OnePoint ℝ)
  have : IsFiniteMeasure (ENNReal.ofReal a • Measure.dirac (∞ : OnePoint ℝ)) := ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have : IsFiniteMeasure
      (∑ s ∈ S, ENNReal.ofReal (res s / (1 + s ^ 2)) • Measure.dirac (s : OnePoint ℝ)) :=
    isFiniteMeasure_finset_sum_dirac _
  have : IsFiniteMeasure μ₀ := inferInstance
  refine eq_representingMeasure_of_eq
    (α := (b + ∑ s ∈ S, res s * s / (1 + s ^ 2)) + (ψ I).re) fun z hz ↦ ?_
  have hcont := continuous_atomicKernel_left (ne_of_gt hz)
  rw [nevanlinnaIntegral_def,
    integral_add_measure
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hcast_eq : (((b + ∑ s ∈ S, res s * s / (1 + s ^ 2)) + (ψ I).re : ℝ) : ℂ) +
      ((∫ t, atomicKernel t z ∂μ₀) + ∫ t, atomicKernel t z ∂ν₁) =
      nevanlinnaIntegral (b + ∑ s ∈ S, res s * s / (1 + s ^ 2)) μ₀ z +
        nevanlinnaIntegral (ψ I).re ν₁ z := by
    rw [nevanlinnaIntegral_def, nevanlinnaIntegral_def]; push_cast; ring
  rw [hcast_eq, ← real_rational_eq_nevanlinnaIntegral ha (fun s hs ↦ (hres s hs).le) (ne_of_gt hz),
    ← hψc_rep z hz]
  dsimp only [φ]; ring

end Papers.arxiv_2504_07617

end

end
