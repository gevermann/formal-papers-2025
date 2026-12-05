module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syamantak Das, Tanmoy Paul, "A study on
   $\mr{F}$-simultaneous approximative $\tau$-compactness property in Banach spaces",
   arXiv:2501.03347, https://arxiv.org/abs/2501.03347, DOI:
   https://doi.org/10.1134/S1234567826010015. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_03347.Defs
public import Papers.arxiv_2501_03347.RotundityLEmbedded
public import Papers.arxiv_2501_03347.SmoothnessRotundity

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Counterexamples for Theorem 3.3 and Theorem 3.6 (`arXiv:2501.03347v1`)

This module formalizes concrete counterexamples on genuine carriers under standard Lean axioms
accompanying [`README.md#formalization-notes`](../../README.md#formalization-notes):

1. `exists_monotoneSmoothRnNorm_not_singleton_restrictedCent_dual`: even on the Fréchet smooth
   reflexive Banach space $X = \mathbb{R}$ and $V = X^*$, there exist a monotone smooth norm
   $\gamma : \mathbb{R}^2 \to \mathbb{R}$ (obtained as the dual norm $\gamma_0^\circ$ of the
   monotone strictly convex norm $\gamma_0(y_0, y_1) = \sqrt{y_0^2 + y_1^2} + 2\max(|y_0|, |y_1|)$),
   a two-point subset $F \subseteq X^*$, and a bijection $e : \mathrm{Fin}\,2 \simeq F$ such that
   $\mathrm{Cent}_{X^*}^\gamma(F)$ is not a singleton.
2. `exists_norm_closed_convex_not_chebyshev_of_not_surjective_inclusionInDoubleDual`: in any
   non-reflexive real Banach space $X$, any norm-one bidual functional
   $\Phi \in S_{X^{**}} \setminus \iota_X(X)$ failing to attain its norm on $B_{X^*}$ (by James's
   theorem) defines a nonempty, norm-closed (not weak-$*$ closed), convex hyperplane
   $V = \{f \in X^* \mid \Phi(f) = 1\}$ with $\mathrm{dist}(0, V) = 1$ yet $P_V(0) = \emptyset$.
3. `exists_proximinal_not_hasRestrictedFCenterProp_scmn_of_empty_restrictedCent`: when a normed
   space $X$ admits a nonempty finite set $F$ and strictly convex monotone norm $\gamma$ with
   $\mathrm{Cent}_X^\gamma(F) = \emptyset$ (as in any non-reflexive Banach space by Veselý 1997,
   Theorem 2.4), $V = X$ is proximinal closed convex yet fails $\mathscr{F}_{scmn}$-rcp.

## Source correspondence

- Section 3 (`arXiv:2501.03347v1`, Theorems 3.3 and 3.6): counterexamples motivating the dual-norm
  and reflexivity hypotheses in `isFrechetSmooth_tfae` and `isTauALUR_tfae_of_reflexive`.
-/

@[expose] public section

open Bornology Filter Metric Set Topology
open scoped BigOperators

namespace Papers.arxiv_2501_03347

section CounterexampleOne

private noncomputable def n2Fn (y : Fin 2 → ℝ) : ℝ :=
  Real.sqrt ((y 0) ^ 2 + (y 1) ^ 2)

private def nInfFn (y : Fin 2 → ℝ) : ℝ :=
  max |y 0| |y 1|

private noncomputable def gamma0 (y : Fin 2 → ℝ) : ℝ :=
  n2Fn y + 2 * nInfFn y

private lemma n2Fn_nonneg (y : Fin 2 → ℝ) : 0 ≤ n2Fn y :=
  Real.sqrt_nonneg _

private lemma n2Fn_sq (y : Fin 2 → ℝ) : (n2Fn y) ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma n2Fn_eq_zero_iff (y : Fin 2 → ℝ) : n2Fn y = 0 ↔ y = 0 := by
  rw [n2Fn, Real.sqrt_eq_zero (by positivity)]
  constructor
  · intro h; ext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  · rintro rfl; simp

private lemma n2Fn_smul (c : ℝ) (y : Fin 2 → ℝ) : n2Fn (c • y) = |c| * n2Fn y := by
  dsimp [n2Fn]
  rw [show (c * y 0) ^ 2 + (c * y 1) ^ 2 = c ^ 2 * ((y 0) ^ 2 + (y 1) ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma inner_le_n2Fn_mul (u v : Fin 2 → ℝ) :
    u 0 * v 0 + u 1 * v 1 ≤ n2Fn u * n2Fn v := by
  rcases le_or_gt (u 0 * v 0 + u 1 * v 1) 0 with hle | hgt
  · exact hle.trans (mul_nonneg (n2Fn_nonneg u) (n2Fn_nonneg v))
  · have hsq : (u 0 * v 0 + u 1 * v 1) ^ 2 ≤ (n2Fn u * n2Fn v) ^ 2 := by
      rw [mul_pow, n2Fn_sq, n2Fn_sq]; nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0)]
    nlinarith [n2Fn_nonneg u, n2Fn_nonneg v, mul_nonneg (n2Fn_nonneg u) (n2Fn_nonneg v)]

private lemma n2Fn_add_le (u v : Fin 2 → ℝ) : n2Fn (u + v) ≤ n2Fn u + n2Fn v := by
  have hsq : (n2Fn (u + v)) ^ 2 ≤ (n2Fn u + n2Fn v) ^ 2 := by
    rw [n2Fn_sq]; simp only [Pi.add_apply]
    have h1 := n2Fn_sq u; have h2 := n2Fn_sq v; have h3 := inner_le_n2Fn_mul u v
    nlinarith
  nlinarith [n2Fn_nonneg (u + v), n2Fn_nonneg u, n2Fn_nonneg v]

private lemma gamma0_isRnNorm : IsRnNorm gamma0 := by
  refine ⟨fun u ↦ ?_, fun c u ↦ ?_, fun u v ↦ ?_⟩
  · constructor
    · intro h0
      have hn : n2Fn u = 0 := by
        have h1 : 0 ≤ nInfFn u := le_max_of_le_left (abs_nonneg _)
        dsimp [gamma0] at h0; linarith [n2Fn_nonneg u]
      exact (n2Fn_eq_zero_iff u).mp hn
    · rintro rfl; simp [gamma0, n2Fn, nInfFn]
  · simp only [gamma0, n2Fn_smul, nInfFn, Pi.smul_apply, smul_eq_mul, abs_mul]
    rw [← mul_max_of_nonneg _ _ (abs_nonneg c)]; ring
  · dsimp [gamma0, nInfFn]
    have h2 := n2Fn_add_le u v
    have hinf : max |(u + v) 0| |(u + v) 1| ≤ max |u 0| |u 1| + max |v 0| |v 1| :=
      max_le ((abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
        ((abs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
    simp only [Pi.add_apply] at hinf; linarith

private lemma gamma0_isMonotoneNorm : IsMonotoneNorm gamma0 := by
  intro u v hle; dsimp [gamma0, n2Fn, nInfFn]
  have h0 : (u 0) ^ 2 ≤ (v 0) ^ 2 := by
    nlinarith [hle 0, abs_nonneg (u 0), sq_abs (u 0), sq_abs (v 0)]
  have h1 : (u 1) ^ 2 ≤ (v 1) ^ 2 := by
    nlinarith [hle 1, abs_nonneg (u 1), sq_abs (u 1), sq_abs (v 1)]
  exact add_le_add (Real.sqrt_le_sqrt (by linarith))
    (mul_le_mul_of_nonneg_left (max_le_max (hle 0) (hle 1)) (by norm_num))

private instance instIsMonotoneRnNormGamma0 : IsMonotoneRnNorm gamma0 where
  isRnNorm := gamma0_isRnNorm
  isMonotoneNorm := gamma0_isMonotoneNorm

private lemma gamma0_isStrictConvexRnNorm : IsStrictConvexRnNorm gamma0 := by
  intro u v hu hv huv
  have hu0 : u ≠ 0 := fun h ↦ by simp [h, gamma0_isRnNorm.zero] at hu
  have hv0 : v ≠ 0 := fun h ↦ by simp [h, gamma0_isRnNorm.zero] at hv
  have ha : 0 < n2Fn u := lt_of_le_of_ne (n2Fn_nonneg u) (Ne.symm (mt (n2Fn_eq_zero_iff u).mp hu0))
  have hb : 0 < n2Fn v := lt_of_le_of_ne (n2Fn_nonneg v) (Ne.symm (mt (n2Fn_eq_zero_iff v).mp hv0))
  have hn2_lt : n2Fn (u + v) < n2Fn u + n2Fn v := by
    by_contra! hge
    have hsq1 : (n2Fn u + n2Fn v) ^ 2 ≤ (n2Fn (u + v)) ^ 2 := by nlinarith
    rw [n2Fn_sq] at hsq1; simp only [Pi.add_apply] at hsq1
    have hinner_ge : n2Fn u * n2Fn v ≤ u 0 * v 0 + u 1 * v 1 := by
      have h1 := n2Fn_sq u; have h2 := n2Fn_sq v; linarith
    have hinner_eq : u 0 * v 0 + u 1 * v 1 = n2Fn u * n2Fn v :=
      le_antisymm (inner_le_n2Fn_mul u v) hinner_ge
    have hcol : (n2Fn v * u 0 - n2Fn u * v 0) ^ 2 + (n2Fn v * u 1 - n2Fn u * v 1) ^ 2 = 0 := by
      have h1 := n2Fn_sq u; have h2 := n2Fn_sq v; nlinarith
    have hsmul : n2Fn v • u = n2Fn u • v := by
      ext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (n2Fn v * u 0 - n2Fn u * v 0),
        sq_nonneg (n2Fn v * u 1 - n2Fn u * v 1)]
    have hnorm_eq : n2Fn v = n2Fn u := by
      have h := congrArg gamma0 hsmul
      rw [gamma0_isRnNorm.smul, gamma0_isRnNorm.smul, abs_of_pos hb, abs_of_pos ha, hu, hv] at h
      linarith
    rw [hnorm_eq] at hsmul
    exact huv (smul_right_injective (Fin 2 → ℝ) ha.ne' hsmul)
  have hmid_n2 : n2Fn ((2 : ℝ)⁻¹ • (u + v)) < (2 : ℝ)⁻¹ * (n2Fn u + n2Fn v) := by
    rw [n2Fn_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]; linarith
  have hmid_inf : nInfFn ((2 : ℝ)⁻¹ • (u + v)) ≤ (2 : ℝ)⁻¹ * (nInfFn u + nInfFn v) := by
    dsimp [nInfFn]
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹),
      ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact max_le ((abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((abs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  dsimp [gamma0] at hu hv ⊢; linarith

private lemma exists_dual_attain_gamma0 (v : Fin 2 → ℝ) (hv : v ≠ 0) :
    ∃ u : Fin 2 → ℝ, dualRnNorm gamma0 u ≤ 1 ∧ ∑ i : Fin 2, u i * v i = gamma0 v := by
  have hpos : 0 < n2Fn v := lt_of_le_of_ne (n2Fn_nonneg v) (Ne.symm (mt (n2Fn_eq_zero_iff v).mp hv))
  let u1 : Fin 2 → ℝ := fun i ↦ (n2Fn v)⁻¹ * v i
  have hu1_norm : n2Fn u1 = 1 := by
    have heq : u1 = (n2Fn v)⁻¹ • v := rfl
    rw [heq, n2Fn_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  have hu1_pair : ∑ i : Fin 2, u1 i * v i = n2Fn v := by
    rw [Fin.sum_univ_two]; dsimp [u1]
    have hsq := n2Fn_sq v
    calc (n2Fn v)⁻¹ * v 0 * v 0 + (n2Fn v)⁻¹ * v 1 * v 1
        = (n2Fn v)⁻¹ * ((v 0) ^ 2 + (v 1) ^ 2) := by ring
      _ = (n2Fn v)⁻¹ * (n2Fn v) ^ 2 := by rw [hsq]
      _ = n2Fn v := by field_simp [hpos.ne']
  let u2 : Fin 2 → ℝ :=
    if |v 1| ≤ |v 0| then ![if 0 ≤ v 0 then 1 else -1, 0]
    else ![0, if 0 ≤ v 1 then 1 else -1]
  have hu2_abs : |u2 0| + |u2 1| = 1 := by
    dsimp [u2]; split_ifs <;> simp
  have hu2_pair : ∑ i : Fin 2, u2 i * v i = nInfFn v := by
    rw [Fin.sum_univ_two]; dsimp [u2, nInfFn]; split_ifs with h01 h0 h1
    · rw [max_eq_left h01, abs_of_nonneg h0]; simp
    · push Not at h0; rw [max_eq_left h01, abs_of_neg h0]; simp
    · push Not at h01; rw [max_eq_right h01.le, abs_of_nonneg h1]; simp
    · push Not at h01 h1; rw [max_eq_right h01.le, abs_of_neg h1]; simp
  refine ⟨u1 + (2 : ℝ) • u2, ?_, ?_⟩
  · refine csSup_le ⟨0, ⟨0, by simp [gamma0_isRnNorm.zero], by simp⟩⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    have hp1 : ∑ i : Fin 2, u1 i * w i ≤ n2Fn w := by
      rw [Fin.sum_univ_two]; simpa [hu1_norm] using inner_le_n2Fn_mul u1 w
    have hp2 : ∑ i : Fin 2, u2 i * w i ≤ nInfFn w := by
      rw [Fin.sum_univ_two]; dsimp [nInfFn]
      have h0 : u2 0 * w 0 ≤ |u2 0| * max |w 0| |w 1| :=
        (le_abs_self _).trans ((abs_mul _ _).le.trans
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)))
      have h1 : u2 1 * w 1 ≤ |u2 1| * max |w 0| |w 1| :=
        (le_abs_self _).trans ((abs_mul _ _).le.trans
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)))
      calc u2 0 * w 0 + u2 1 * w 1
          ≤ |u2 0| * max |w 0| |w 1| + |u2 1| * max |w 0| |w 1| := add_le_add h0 h1
        _ = (|u2 0| + |u2 1|) * max |w 0| |w 1| := by ring
        _ = max |w 0| |w 1| := by rw [hu2_abs, one_mul]
    have hsplit : ∑ i : Fin 2, (u1 + (2 : ℝ) • u2) i * w i =
        (∑ i : Fin 2, u1 i * w i) + 2 * ∑ i : Fin 2, u2 i * w i := by
      simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsplit]; dsimp [gamma0] at hw; linarith
  · have hsplit : ∑ i : Fin 2, (u1 + (2 : ℝ) • u2) i * v i =
        (∑ i : Fin 2, u1 i * v i) + 2 * ∑ i : Fin 2, u2 i * v i := by
      simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsplit, hu1_pair, hu2_pair]; rfl

private lemma tendsto_of_subseq_conv' {α : Type*} [PseudoMetricSpace α] {u : ℕ → α} {b : α}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (u ∘ φ ∘ ψ) atTop (𝓝 b)) :
    Tendsto u atTop (𝓝 b) := by
  by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot; have hstep (m : ℕ) : ∃ n ≥ m, ε ≤ dist (u n) b := hfreq m
  let φ : ℕ → ℕ := Nat.rec (hstep 0).choose (fun _ prev ↦ (hstep (prev + 1)).choose)
  have hφ_mono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hstep _).choose_spec.1
  have hφ_ge (k : ℕ) : ε ≤ dist (u (φ k)) b := by cases k <;> exact (hstep _).choose_spec.2
  obtain ⟨ψ, hψ_mono, hψ_lim⟩ := h φ hφ_mono; obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_iff_dist_tendsto_zero.mp hψ_lim).eventually (Iio_mem_nhds hε))
  have h1 := hφ_ge (ψ M); have h2 : dist (u (φ (ψ M))) b < ε := hM M le_rfl; linarith

private lemma dualRnNorm_gamma0_isSmooth : IsSmoothRnNorm (dualRnNorm gamma0) := by
  let E := GammaLp 2 (dualRnNorm gamma0) ℝ
  have hE : IsFrechetSmooth E := by
    refine isFrechetSmooth_of_smulian fun x hx ↦ ?_
    have hx_dual : dualRnNorm gamma0 x.toFun = 1 := by
      rw [GammaLp.norm_def] at hx
      have habs : (fun i : Fin 2 ↦ ‖x.toFun i‖) = fun i ↦ |x.toFun i| := by
        ext i; exact Real.norm_eq_abs _
      rwa [habs, dualRnNorm_isMonotoneNorm.norm_abs] at hx
    obtain ⟨z, hz_le, hz_pair⟩ := exists_dualRnNorm_eq (γ := gamma0) x.toFun
    rw [hx_dual] at hz_pair
    have hz_eq : gamma0 z = 1 := by
      refine le_antisymm hz_le ?_
      have h1 := holder_sum_le (γ := gamma0) x.toFun z
      rw [hx_dual, one_mul, hz_pair] at h1
      linarith
    let f : StrongDual ℝ E := LinearMap.mkContinuous
      { toFun := fun w ↦ ∑ i : Fin 2, w.toFun i * z i
        map_add' := fun w₁ w₂ ↦ by
          simp only [Fin.sum_univ_two]
          change (w₁.toFun 0 + w₂.toFun 0) * z 0 + (w₁.toFun 1 + w₂.toFun 1) * z 1 = _
          ring
        map_smul' := fun c w ↦ by
          simp only [Fin.sum_univ_two, RingHom.id_apply]
          change (c * w.toFun 0) * z 0 + (c * w.toFun 1) * z 1 = _
          ring } 1 (fun w ↦ by
        rw [one_mul, Real.norm_eq_abs]
        have h1 : |∑ i : Fin 2, w.toFun i * z i| ≤ ∑ i : Fin 2, |w.toFun i * z i| :=
          Finset.abs_sum_le_sum_abs _ _
        have h2 : ∑ i : Fin 2, |w.toFun i * z i| ≤ dualRnNorm gamma0 w.toFun * gamma0 z :=
          holder_abs_sum_le w.toFun z
        have hw : ‖w‖ = dualRnNorm gamma0 w.toFun := by
          rw [GammaLp.norm_def]
          have habs : (fun i : Fin 2 ↦ ‖w.toFun i‖) = fun i ↦ |w.toFun i| := by
            ext i; exact Real.norm_eq_abs _
          rw [habs, dualRnNorm_isMonotoneNorm.norm_abs]
        rw [hz_eq, mul_one, ← hw] at h2; exact h1.trans h2)
    have hfx : f x = 1 := hz_pair
    have hf_norm : ‖f‖ = 1 := le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _)
      (by simpa [hfx, hx] using f.le_opNorm x)
    refine ⟨f, hf_norm, hfx, fun fn hfn_norm hfn_x ↦ ?_⟩
    refine tendsto_of_subseq_conv' fun φ hφ_mono ↦ ?_
    let zn : ℕ → Fin 2 → ℝ := fun n i ↦ fn n (GammaLp.singleCoord (dualRnNorm gamma0) i 1)
    have hfn_eval (n : ℕ) (w : E) : fn n w = ∑ i : Fin 2, w.toFun i * zn n i := by
      have hw : w = ∑ i : Fin 2, w.toFun i • GammaLp.singleCoord (dualRnNorm gamma0) i 1 := by
        calc w = ∑ i : Fin 2, GammaLp.singleCoord (dualRnNorm gamma0) i
                (GammaLp.coordProj (dualRnNorm gamma0) i w) :=
              (GammaLp.sum_singleCoord_coordProj (dualRnNorm gamma0) w).symm
          _ = ∑ i : Fin 2, w.toFun i • GammaLp.singleCoord (dualRnNorm gamma0) i 1 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← map_smul]; congr 1; exact (mul_one (w.toFun i)).symm
      conv_lhs => rw [hw, map_sum]
      simp [zn, map_smul, smul_eq_mul]
    have hzn_ball (n : ℕ) : zn n ∈ {y : Fin 2 → ℝ | gamma0 y ≤ 1} := by
      change gamma0 (zn n) ≤ 1
      by_cases hzn0 : zn n = 0
      · simp [hzn0, gamma0_isRnNorm.zero]
      · obtain ⟨u, hu_le, hu_pair⟩ := exists_dual_attain_gamma0 (zn n) hzn0
        rw [← hu_pair, ← hfn_eval n ⟨u⟩]
        have hu_norm : ‖(⟨u⟩ : E)‖ ≤ 1 := by
          rw [GammaLp.norm_def]
          have habs : (fun i : Fin 2 ↦ ‖u i‖) = fun i ↦ |u i| := by
            ext i; exact Real.norm_eq_abs _
          rwa [habs, dualRnNorm_isMonotoneNorm.norm_abs]
        exact ((le_abs_self _).trans ((fn n).le_opNorm _)).trans
          (by rw [hfn_norm n, one_mul]; exact hu_norm)
    obtain ⟨z', hz'_mem, ψ, hψ_mono, hψ_lim⟩ :=
      (IsMonotoneRnNorm.isCompact_unitBall (γ := gamma0)).tendsto_subseq fun k ↦ hzn_ball (φ k)
    have hz'_pair : ∑ i : Fin 2, x.toFun i * z' i = 1 := by
      have hlim1 : Tendsto (fun k ↦ ∑ i : Fin 2, x.toFun i * zn (φ (ψ k)) i) atTop
          (𝓝 (∑ i : Fin 2, x.toFun i * z' i)) := by
        simp only [Fin.sum_univ_two]
        exact (tendsto_const_nhds.mul (((continuous_apply 0).tendsto z').comp hψ_lim)).add
          (tendsto_const_nhds.mul (((continuous_apply 1).tendsto z').comp hψ_lim))
      have hlim2 : Tendsto (fun k ↦ ∑ i : Fin 2, x.toFun i * zn (φ (ψ k)) i) atTop (𝓝 1) := by
        have hsub := hfn_x.comp (hφ_mono.comp hψ_mono).tendsto_atTop
        exact hsub.congr fun k ↦ hfn_eval (φ (ψ k)) x
      exact tendsto_nhds_unique hlim1 hlim2
    have hz'_eq : z' = z := by
      by_contra hne
      have hz'_norm : gamma0 z' = 1 := by
        refine le_antisymm hz'_mem ?_
        have h1 := holder_sum_le (γ := gamma0) x.toFun z'
        rw [hx_dual, one_mul, hz'_pair] at h1
        linarith
      have hmid_lt := gamma0_isStrictConvexRnNorm z' z hz'_norm hz_eq hne
      have hmid_pair : ∑ i : Fin 2, x.toFun i * ((2 : ℝ)⁻¹ • (z' + z)) i = 1 := by
        simp only [Fin.sum_univ_two, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        rw [Fin.sum_univ_two] at hz'_pair hz_pair; linarith
      have h1 := holder_sum_le (γ := gamma0) x.toFun ((2 : ℝ)⁻¹ • (z' + z))
      rw [hx_dual, one_mul, hmid_pair] at h1
      linarith
    subst z'
    refine ⟨ψ, hψ_mono, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
    have hbound (k : ℕ) : ‖fn (φ (ψ k)) - f‖ ≤ gamma0 (zn (φ (ψ k)) - z) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (gamma0_isRnNorm.nonneg _) fun w ↦ ?_
      have hdiff : (fn (φ (ψ k)) - f) w = ∑ i : Fin 2, w.toFun i * (zn (φ (ψ k)) - z) i := by
        simp only [sub_apply, hfn_eval, f, LinearMap.mkContinuous_apply,
          LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [hdiff, Real.norm_eq_abs]
      have h1 := (Finset.abs_sum_le_sum_abs _ _).trans
        (holder_abs_sum_le (γ := gamma0) w.toFun (zn (φ (ψ k)) - z))
      have hw : ‖w‖ = dualRnNorm gamma0 w.toFun := by
        rw [GammaLp.norm_def]
        have habs : (fun i : Fin 2 ↦ ‖w.toFun i‖) = fun i ↦ |w.toFun i| := by
          ext i; exact Real.norm_eq_abs _
        rw [habs, dualRnNorm_isMonotoneNorm.norm_abs]
      rwa [← hw, mul_comm] at h1
    have hlim0 : Tendsto (fun k ↦ gamma0 (zn (φ (ψ k)) - z)) atTop (𝓝 0) := by
      have hsub : Tendsto (fun k ↦ zn (φ (ψ k)) - z) atTop (𝓝 0) := by
        simpa using hψ_lim.sub (tendsto_const_nhds (x := z))
      have hcont := (gamma0_isRnNorm.continuous.tendsto 0).comp hsub
      rwa [gamma0_isRnNorm.zero] at hcont
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim0
  intro u hu
  let emb : (Fin 2 → ℝ) →L[ℝ] E := LinearMap.mkContinuous
    { toFun := GammaLp.ofFun, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (dualRnNorm gamma0 (fun _ ↦ 1)) (fun v ↦ by
      rw [GammaLp.norm_def]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      calc dualRnNorm gamma0 (fun i ↦ |v i|)
          ≤ dualRnNorm gamma0 (‖v‖ • (fun _ : Fin 2 ↦ (1 : ℝ))) :=
            dualRnNorm_isMonotoneNorm _ _ fun i ↦ by
              rw [abs_abs, Pi.smul_apply, smul_eq_mul, mul_one,
                abs_of_nonneg (norm_nonneg v), ← Real.norm_eq_abs]
              exact norm_le_pi_norm v i
        _ = dualRnNorm gamma0 (fun _ ↦ 1) * ‖v‖ := by
            rw [dualRnNorm_isRnNorm.smul, abs_norm, mul_comm])
  have heq : dualRnNorm gamma0 = norm ∘ emb := by
    ext v; dsimp [emb]; rw [GammaLp.norm_def]
    have habs : (fun i : Fin 2 ↦ ‖v i‖) = fun i ↦ |v i| := by ext i; exact Real.norm_eq_abs _
    rw [habs, dualRnNorm_isMonotoneNorm.norm_abs]
  rw [heq]
  have humb : ‖emb u‖ = 1 := by
    dsimp [emb]; rw [GammaLp.norm_def]
    have habs : (fun i : Fin 2 ↦ ‖u i‖) = fun i ↦ |u i| := by ext i; exact Real.norm_eq_abs _
    rwa [habs, dualRnNorm_isMonotoneNorm.norm_abs]
  exact (hE (emb u) humb).comp u emb.differentiableAt

private noncomputable def cConst : ℝ := 2 + Real.sqrt 2

private lemma cConst_pos : 0 < cConst := by
  dsimp [cConst]; positivity

private lemma cConst_inv_eq : cConst⁻¹ = (2 - Real.sqrt 2) / 2 := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hprod : cConst * ((2 - Real.sqrt 2) / 2) = 1 := by
    dsimp [cConst]; linear_combination -1 / 2 * hsq
  exact inv_eq_of_mul_eq_one_right hprod

private lemma gamma0_yStar : gamma0 ![cConst⁻¹, cConst⁻¹] = 1 := by
  have hc : 0 < cConst⁻¹ := inv_pos.mpr cConst_pos
  have hsq2 : Real.sqrt (2 * (cConst⁻¹) ^ 2) = Real.sqrt 2 * cConst⁻¹ := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hc.le]
  dsimp [gamma0, n2Fn, nInfFn]
  simp only [abs_of_pos hc, max_self]
  rw [show (cConst⁻¹) ^ 2 + (cConst⁻¹) ^ 2 = 2 * (cConst⁻¹) ^ 2 by ring, hsq2]
  have hmul : (Real.sqrt 2 + 2) * cConst⁻¹ = 1 := by
    rw [show Real.sqrt 2 + 2 = cConst by dsimp [cConst]; ring, mul_inv_cancel₀ cConst_pos.ne']
  linarith

private lemma dualRnNorm_gamma0_ge (u : Fin 2 → ℝ) :
    cConst⁻¹ * (u 0 + u 1) ≤ dualRnNorm gamma0 u := by
  have hle := sum_le_dualRnNorm_of_le_one (γ := gamma0) u ![cConst⁻¹, cConst⁻¹] gamma0_yStar.le
  rw [Fin.sum_univ_two] at hle
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hle
  linarith

private lemma two_mul_add_le_three_cConst_inv {a0 a1 : ℝ} (ha1 : 0 ≤ a1) (ha10 : a1 ≤ a0)
    (hball : Real.sqrt (a0 ^ 2 + a1 ^ 2) + 2 * a0 ≤ 1) :
    2 * a0 + a1 ≤ 3 * cConst⁻¹ := by
  rcases le_or_gt a0 cConst⁻¹ with hle | hgt
  · linarith
  · have h2a0 : 2 * a0 ≤ 1 := by linarith [Real.sqrt_nonneg (a0 ^ 2 + a1 ^ 2)]
    have hsq_ball : a0 ^ 2 + a1 ^ 2 ≤ (1 - 2 * a0) ^ 2 := by
      have h1 : Real.sqrt (a0 ^ 2 + a1 ^ 2) ≤ 1 - 2 * a0 := by linarith
      have h2 := Real.sq_sqrt (by positivity : 0 ≤ a0 ^ 2 + a1 ^ 2)
      nlinarith [Real.sqrt_nonneg (a0 ^ 2 + a1 ^ 2)]
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hquad : 4 * cConst⁻¹ - 2 * cConst⁻¹ ^ 2 - 1 = 0 := by
      rw [cConst_inv_eq]; linear_combination -1 / 2 * hsq2
    have h11 : 11 * cConst⁻¹ < 4 := by
      rw [cConst_inv_eq]; nlinarith [Real.sqrt_nonneg 2]
    have hpos_prod : 0 < (a0 - cConst⁻¹) * (a0 + 4 - 11 * cConst⁻¹) :=
      mul_pos (by linarith) (by linarith)
    have hquad_id : a0 ^ 2 + (4 - 12 * cConst⁻¹) * a0 + (9 * cConst⁻¹ ^ 2 - 1) =
        (a0 - cConst⁻¹) * (a0 + 4 - 11 * cConst⁻¹) + (4 * cConst⁻¹ - 2 * cConst⁻¹ ^ 2 - 1) := by
      ring
    have hpoly_pos : 0 < a0 ^ 2 + (4 - 12 * cConst⁻¹) * a0 + (9 * cConst⁻¹ ^ 2 - 1) := by
      rw [hquad_id, hquad, add_zero]; exact hpos_prod
    have ha1_sq : a1 ^ 2 ≤ (3 * cConst⁻¹ - 2 * a0) ^ 2 := by
      have hdiff : (3 * cConst⁻¹ - 2 * a0) ^ 2 - (1 - 4 * a0 + 3 * a0 ^ 2) =
          a0 ^ 2 + (4 - 12 * cConst⁻¹) * a0 + (9 * cConst⁻¹ ^ 2 - 1) := by ring
      linarith
    have hrhs_nonneg : 0 ≤ 3 * cConst⁻¹ - 2 * a0 := by
      have h3a0 : 3 * a0 ≤ 1 := by
        have h_a0_le : a0 ≤ Real.sqrt (a0 ^ 2 + a1 ^ 2) := by
          conv_lhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ a0)]
          exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg a1))
        linarith
      have h23 : 2 / 3 ≤ 3 * cConst⁻¹ := by
        rw [cConst_inv_eq]; nlinarith [Real.sqrt_nonneg 2]
      linarith
    have hsq_diff : 0 ≤ (3 * cConst⁻¹ - 2 * a0 - a1) * (3 * cConst⁻¹ - 2 * a0 + a1) := by
      have hid : (3 * cConst⁻¹ - 2 * a0 - a1) * (3 * cConst⁻¹ - 2 * a0 + a1) =
          (3 * cConst⁻¹ - 2 * a0) ^ 2 - a1 ^ 2 := by ring
      linarith
    rcases eq_or_lt_of_le (add_nonneg hrhs_nonneg ha1) with hzero | hpos
    · linarith
    · have hsub_nonneg : 0 ≤ 3 * cConst⁻¹ - 2 * a0 - a1 :=
        nonneg_of_mul_nonneg_left hsq_diff hpos
      linarith

private lemma dualRnNorm_gamma0_eq_of_balanced {u : Fin 2 → ℝ} (hu0 : 0 ≤ u 0) (hu1 : 0 ≤ u 1)
    (h01 : u 0 ≤ 2 * u 1) (h10 : u 1 ≤ 2 * u 0) :
    dualRnNorm gamma0 u = cConst⁻¹ * (u 0 + u 1) := by
  refine le_antisymm ?_ (dualRnNorm_gamma0_ge u)
  refine csSup_le ⟨0, ⟨0, by simp [gamma0_isRnNorm.zero], by simp⟩⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [Fin.sum_univ_two]
  let a0 : ℝ := max |z 0| |z 1|
  let a1 : ℝ := min |z 0| |z 1|
  have ha1 : 0 ≤ a1 := le_min (abs_nonneg _) (abs_nonneg _)
  have ha10 : a1 ≤ a0 := min_le_max
  have hball : Real.sqrt (a0 ^ 2 + a1 ^ 2) + 2 * a0 ≤ 1 := by
    have hsum : a0 ^ 2 + a1 ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
      dsimp [a0, a1]; rcases le_total |z 0| |z 1| with h | h
      · rw [max_eq_right h, min_eq_left h, sq_abs, sq_abs]; ring
      · rw [max_eq_left h, min_eq_right h, sq_abs, sq_abs]
    dsimp [gamma0, n2Fn, nInfFn] at hz; rw [hsum]; dsimp [a0]; linarith
  have hbound := two_mul_add_le_three_cConst_inv ha1 ha10 hball
  let M : ℝ := max (u 0) (u 1)
  let m : ℝ := min (u 0) (u 1)
  have hMm : M ≤ 2 * m := by
    dsimp [M, m]; rcases le_total (u 0) (u 1) with h | h
    · rw [max_eq_right h, min_eq_left h]; exact h10
    · rw [max_eq_left h, min_eq_right h]; exact h01
  have hrearrange : u 0 * z 0 + u 1 * z 1 ≤ M * a0 + m * a1 := by
    have habs : u 0 * z 0 + u 1 * z 1 ≤ u 0 * |z 0| + u 1 * |z 1| :=
      add_le_add ((le_abs_self _).trans_eq (by rw [abs_mul, abs_of_nonneg hu0]))
        ((le_abs_self _).trans_eq (by rw [abs_mul, abs_of_nonneg hu1]))
    dsimp [M, m, a0, a1]
    rcases le_total (u 0) (u 1) with hu | hu <;> rcases le_total |z 0| |z 1| with hz' | hz'
    · rw [max_eq_right hu, min_eq_left hu, max_eq_right hz', min_eq_left hz']; linarith
    · rw [max_eq_right hu, min_eq_left hu, max_eq_left hz', min_eq_right hz']; nlinarith
    · rw [max_eq_left hu, min_eq_right hu, max_eq_right hz', min_eq_left hz']; nlinarith
    · rw [max_eq_left hu, min_eq_right hu, max_eq_left hz', min_eq_right hz']; linarith
  have hsum_Mm : M + m = u 0 + u 1 := by dsimp [M, m]; exact max_add_min (u 0) (u 1)
  have hcomb : 3 * (M * a0 + m * a1) =
      (2 * m - M) * (a0 + 2 * a1) + (2 * M - m) * (2 * a0 + a1) := by ring
  have hmM : m ≤ M := by dsimp [M, m]; exact min_le_max
  nlinarith

/-- Concrete counterexample showing that Theorem 3.3(b) fails if primal monotone smooth norms
$\gamma$ are used in place of dual norms $\gamma^\circ$: even for the Fréchet smooth reflexive
Banach space $X = \mathbb{R}$ and $V = X^*$, there exist a monotone smooth norm
$\gamma : \mathbb{R}^2 \to \mathbb{R}$, a two-point set $F \in \mathcal{F}(X^*)$, and a bijection
$e : \mathrm{Fin}\,2 \simeq F$ such that $\mathrm{Cent}_{X^*}^\gamma(F)$ contains two distinct
functionals. -/
theorem exists_monotoneSmoothRnNorm_not_singleton_restrictedCent_dual :
    IsFrechetSmooth ℝ ∧
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ ℝ) ∧
      IsClosed (StrongDual.toWeakDual '' (Set.univ : Set (StrongDual ℝ ℝ))) ∧
      Convex ℝ (Set.univ : Set (StrongDual ℝ ℝ)) ∧
      (Set.univ : Set (StrongDual ℝ ℝ)).Nonempty ∧
      ∃ (γ : (Fin 2 → ℝ) → ℝ) (F : Set (StrongDual ℝ ℝ)) (hF : IsBounded F)
        (e : Fin 2 ≃ F),
        IsMonotoneSmoothRnNorm γ ∧
        F ∈ NonemptyFiniteSets (StrongDual ℝ ℝ) ∧
        ¬ (restrictedCent (Set.univ : Set (StrongDual ℝ ℝ)) (gammaFn γ e) hF).Subsingleton := by
  classical
  refine ⟨?_, ?_, ?_, convex_univ, Set.univ_nonempty, ?_⟩
  · intro x hx
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    rcases lt_or_gt_of_ne hx0 with hneg | hpos
    · refine ⟨-ContinuousLinearMap.id ℝ ℝ,
        hasFDerivAt_iff_tendsto.mpr (tendsto_const_nhds.congr' ?_)⟩
      filter_upwards [Iio_mem_nhds hneg] with t ht
      simp [Real.norm_eq_abs, abs_of_neg ht, abs_of_neg hneg, sub_eq_add_neg, add_comm]
    · refine ⟨ContinuousLinearMap.id ℝ ℝ,
        hasFDerivAt_iff_tendsto.mpr (tendsto_const_nhds.congr' ?_)⟩
      filter_upwards [Ioi_mem_nhds hpos] with t ht
      simp [Real.norm_eq_abs, abs_of_pos ht, abs_of_pos hpos]
  · intro Φ
    refine ⟨Φ (ContinuousLinearMap.id ℝ ℝ), DFunLike.ext _ _ fun f ↦ ?_⟩
    change f (Φ (ContinuousLinearMap.id ℝ ℝ)) = Φ f
    have hf : f = f 1 • ContinuousLinearMap.id ℝ ℝ := DFunLike.ext _ _ fun t ↦ by
      change f t = f 1 * t
      have ht : t = t • (1 : ℝ) := by simp
      conv_lhs => rw [ht, map_smul, smul_eq_mul, mul_comm]
    conv_rhs => rw [hf, map_smul, smul_eq_mul]
    have harg : Φ (ContinuousLinearMap.id ℝ ℝ) = Φ (ContinuousLinearMap.id ℝ ℝ) • (1 : ℝ) := by simp
    conv_lhs => rw [harg, map_smul, smul_eq_mul, mul_comm]
  · have himg : StrongDual.toWeakDual '' (Set.univ : Set (StrongDual ℝ ℝ)) = Set.univ := by
      ext w; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨WeakDual.toStrongDual w, trivial, rfl⟩⟩
    rw [himg]; exact isClosed_univ
  let γ := dualRnNorm gamma0
  have hγ : IsMonotoneSmoothRnNorm γ :=
    ⟨dualRnNorm_isRnNorm, dualRnNorm_isMonotoneNorm, dualRnNorm_gamma0_isSmooth⟩
  let idR : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
  have hidR_norm : ‖idR‖ = 1 := ContinuousLinearMap.norm_id
  let f0 : StrongDual ℝ ℝ := 0
  let f1 : StrongDual ℝ ℝ := cConst • idR
  have hf01 : f0 ≠ f1 := by
    intro h; have h1 := DFunLike.congr_fun h 1
    simp [f0, f1, idR] at h1; linarith [cConst_pos]
  let F : Set (StrongDual ℝ ℝ) := {f0, f1}
  have hF_fin : F.Finite := (Set.finite_singleton f1).insert f0
  have hF_bdd : IsBounded F := hF_fin.isBounded
  let e : Fin 2 ≃ F :=
    { toFun := ![⟨f0, Or.inl rfl⟩, ⟨f1, Or.inr rfl⟩]
      invFun := fun f ↦ if f.1 = f0 then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> simp [hf01.symm]
      right_inv := fun ⟨f, hf⟩ ↦ by
        rcases hf with rfl | rfl
        · simp
        · simp [hf01.symm] }
  refine ⟨γ, F, hF_bdd, e, hγ, ⟨⟨f0, Or.inl rfl⟩, hF_fin⟩, ?_⟩
  have hgen (g : StrongDual ℝ ℝ) :
      genRadius (gammaFn γ e) g hF_bdd = γ ![‖g - f0‖, ‖g - f1‖] := by
    rw [genRadius_gammaFn_eq_norm, GammaLp.norm_def]
    congr 1; ext i; fin_cases i <;> simp [e]
  have hrad_ge : 1 ≤ restrictedRad (Set.univ : Set (StrongDual ℝ ℝ)) (gammaFn γ e) hF_bdd := by
    refine le_csInf (Set.univ_nonempty.image _) ?_
    rintro _ ⟨g, _, rfl⟩
    dsimp only; rw [hgen]
    have h1 := dualRnNorm_gamma0_ge ![‖g - f0‖, ‖g - f1‖]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    have htri : cConst ≤ ‖g - f0‖ + ‖g - f1‖ := by
      have hnorm : ‖f1 - f0‖ = cConst := by
        simp [f0, f1, norm_smul, hidR_norm, abs_of_pos cConst_pos]
      calc cConst = ‖f1 - f0‖ := hnorm.symm
        _ = ‖(g - f0) - (g - f1)‖ := by congr 1; abel
        _ ≤ ‖g - f0‖ + ‖g - f1‖ := norm_sub_le _ _
    have hmul := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr cConst_pos.le)
    rw [inv_mul_cancel₀ cConst_pos.ne'] at hmul
    exact hmul.trans h1
  let g0 : StrongDual ℝ ℝ := ((2 / 5 : ℝ) * cConst) • idR
  let g1 : StrongDual ℝ ℝ := ((3 / 5 : ℝ) * cConst) • idR
  have hg01 : g0 ≠ g1 := by
    intro h; have h1 := DFunLike.congr_fun h 1
    simp [g0, g1, idR] at h1; linarith [cConst_pos]
  have hg0_gen : genRadius (gammaFn γ e) g0 hF_bdd = 1 := by
    rw [hgen]
    have hn0 : ‖g0 - f0‖ = (2 / 5 : ℝ) * cConst := by
      simp [g0, f0, norm_smul, hidR_norm, abs_of_pos cConst_pos]
    have hn1 : ‖g0 - f1‖ = (3 / 5 : ℝ) * cConst := by
      have hsub : g0 - f1 = (-((3 / 5 : ℝ) * cConst)) • idR := by
        dsimp [g0, f1]; rw [← sub_smul]; congr 1; ring
      rw [hsub, norm_smul, hidR_norm, mul_one, Real.norm_eq_abs, abs_neg,
        abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 3 / 5) cConst_pos)]
    dsimp only [γ]; rw [hn0, hn1]
    have h0 : (0 : ℝ) ≤ ![(2 / 5 : ℝ) * cConst, (3 / 5 : ℝ) * cConst] 0 := by
      simp; linarith [cConst_pos]
    have h1 : (0 : ℝ) ≤ ![(2 / 5 : ℝ) * cConst, (3 / 5 : ℝ) * cConst] 1 := by
      simp; linarith [cConst_pos]
    have h01 : ![(2 / 5 : ℝ) * cConst, (3 / 5 : ℝ) * cConst] 0 ≤
        2 * ![(2 / 5 : ℝ) * cConst, (3 / 5 : ℝ) * cConst] 1 := by simp; linarith [cConst_pos]
    have h10 : ![(2 / 5 : ℝ) * cConst, (3 / 5 : ℝ) * cConst] 1 ≤
        2 * ![(2 / 5 : ℝ) * cConst, (3 / 5 : ℝ) * cConst] 0 := by simp; linarith [cConst_pos]
    rw [dualRnNorm_gamma0_eq_of_balanced h0 h1 h01 h10]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsum : (2 / 5 : ℝ) * cConst + (3 / 5 : ℝ) * cConst = cConst := by ring
    rw [hsum, inv_mul_cancel₀ cConst_pos.ne']
  have hg1_gen : genRadius (gammaFn γ e) g1 hF_bdd = 1 := by
    rw [hgen]
    have hn0 : ‖g1 - f0‖ = (3 / 5 : ℝ) * cConst := by
      simp [g1, f0, norm_smul, hidR_norm, abs_of_pos cConst_pos]
    have hn1 : ‖g1 - f1‖ = (2 / 5 : ℝ) * cConst := by
      have hsub : g1 - f1 = (-((2 / 5 : ℝ) * cConst)) • idR := by
        dsimp [g1, f1]; rw [← sub_smul]; congr 1; ring
      rw [hsub, norm_smul, hidR_norm, mul_one, Real.norm_eq_abs, abs_neg,
        abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2 / 5) cConst_pos)]
    dsimp only [γ]; rw [hn0, hn1]
    have h0 : (0 : ℝ) ≤ ![(3 / 5 : ℝ) * cConst, (2 / 5 : ℝ) * cConst] 0 := by
      simp; linarith [cConst_pos]
    have h1 : (0 : ℝ) ≤ ![(3 / 5 : ℝ) * cConst, (2 / 5 : ℝ) * cConst] 1 := by
      simp; linarith [cConst_pos]
    have h01 : ![(3 / 5 : ℝ) * cConst, (2 / 5 : ℝ) * cConst] 0 ≤
        2 * ![(3 / 5 : ℝ) * cConst, (2 / 5 : ℝ) * cConst] 1 := by simp; linarith [cConst_pos]
    have h10 : ![(3 / 5 : ℝ) * cConst, (2 / 5 : ℝ) * cConst] 1 ≤
        2 * ![(3 / 5 : ℝ) * cConst, (2 / 5 : ℝ) * cConst] 0 := by simp; linarith [cConst_pos]
    rw [dualRnNorm_gamma0_eq_of_balanced h0 h1 h01 h10]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsum : (3 / 5 : ℝ) * cConst + (2 / 5 : ℝ) * cConst = cConst := by ring
    rw [hsum, inv_mul_cancel₀ cConst_pos.ne']
  have hrad_eq : restrictedRad (Set.univ : Set (StrongDual ℝ ℝ)) (gammaFn γ e) hF_bdd = 1 :=
    le_antisymm ((restrictedRad_le_genRadius (gammaFn_mem_familyCm e).1 hF_bdd trivial).trans_eq
      hg0_gen) hrad_ge
  intro hsub
  exact hg01 (hsub ⟨trivial, hg0_gen.trans hrad_eq.symm⟩ ⟨trivial, hg1_gen.trans hrad_eq.symm⟩)

end CounterexampleOne

section CounterexampleTwo

/-- In any non-reflexive real Banach space `X`, if `Φ : StrongDual ℝ (StrongDual ℝ X)` has
`‖Φ‖ = 1` and does not attain its norm on the closed unit ball of `StrongDual ℝ X` (as provided by
James's theorem), then `V = {f : StrongDual ℝ X | Φ f = 1}` is nonempty, norm-closed, and convex
in `StrongDual ℝ X` with `infDist 0 V = 1`, yet `NormedSpace.metricProjSet V 0 = ∅` and
`¬ NormedSpace.IsChebyshev V`. -/
theorem exists_norm_closed_convex_not_chebyshev_of_not_surjective_inclusionInDoubleDual
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hrefl : ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (Φ : StrongDual ℝ (StrongDual ℝ X)) (hΦ_norm : ‖Φ‖ = 1)
    (hΦ_not_att : ∀ f ∈ Metric.closedBall (0 : StrongDual ℝ X) 1, |Φ f| < 1) :
    let V : Set (StrongDual ℝ X) := {f : StrongDual ℝ X | Φ f = 1}
    V.Nonempty ∧ IsClosed V ∧ Convex ℝ V ∧
      Metric.infDist (0 : StrongDual ℝ X) V = 1 ∧
      NormedSpace.metricProjSet V (0 : StrongDual ℝ X) = ∅ ∧
      ¬ NormedSpace.IsChebyshev V := by
  intro V
  have hΦ_not_range : Φ ∉ Set.range (NormedSpace.inclusionInDoubleDual ℝ X) := by
    rintro ⟨x, rfl⟩
    have hx_norm : ‖x‖ = 1 := by
      have h1 : ‖NormedSpace.inclusionInDoubleDual ℝ X x‖ = ‖x‖ :=
        (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)).norm_map x
      linarith
    obtain ⟨f, hf_norm, hfx⟩ := exists_dual_vector ℝ x (by rw [hx_norm]; exact one_ne_zero)
    have hlt : |f x| < 1 := hΦ_not_att f (by simp [hf_norm])
    simp [hfx, hx_norm] at hlt
  have hV_ne : V.Nonempty := by
    have hΦ_ne : Φ ≠ 0 := fun h0 ↦ hrefl fun _ ↦ by
      have : Subsingleton (StrongDual ℝ (StrongDual ℝ X)) := by
        refine ⟨fun a b ↦ ?_⟩
        by_contra _
        have hpos : 0 < ‖Φ‖ := by rw [hΦ_norm]; exact zero_lt_one
        simp [h0] at hpos
      exact ⟨0, Subsingleton.elim _ _⟩
    obtain ⟨f₀, hf₀⟩ := ContinuousLinearMap.exists_ne_zero hΦ_ne
    refine ⟨(Φ f₀)⁻¹ • f₀, ?_⟩
    change Φ ((Φ f₀)⁻¹ • f₀) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hf₀]
  have hV_closed : IsClosed V := isClosed_singleton.preimage Φ.continuous
  have hV_conv : Convex ℝ V := fun f hf g hg a b _ _ hab ↦ by
    change Φ (a • f + b • g) = 1
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      show Φ f = 1 from hf, show Φ g = 1 from hg]
    linarith
  have hdist_gt (f : StrongDual ℝ X) (hfV : f ∈ V) : 1 < ‖f‖ := by
    have hge : 1 ≤ ‖f‖ := by
      have h1 : (1 : ℝ) ≤ ‖Φ‖ * ‖f‖ :=
        (show (1 : ℝ) = Φ f from hfV.symm) ▸ (le_abs_self (Φ f)).trans (Φ.le_opNorm f)
      rwa [hΦ_norm, one_mul] at h1
    refine lt_of_le_of_ne hge fun h1 ↦ ?_
    have hlt := hΦ_not_att f (by simp [h1.symm])
    rw [show Φ f = 1 from hfV, abs_one] at hlt
    exact lt_irrefl 1 hlt
  have hinf : Metric.infDist (0 : StrongDual ℝ X) V = 1 := by
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hlt : 1 / (1 + ε) < ‖Φ‖ := by
        rw [hΦ_norm, div_lt_one (by linarith)]; linarith
      have hex : ∃ f : StrongDual ℝ X, ‖f‖ ≤ 1 ∧ 1 / (1 + ε) < ‖Φ f‖ := by
        by_contra! hall
        have hop : ‖Φ‖ ≤ 1 / (1 + ε) := by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
          rcases eq_or_ne f 0 with rfl | hf
          · simp
          · have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
            have hunit : ‖‖f‖⁻¹ • f‖ ≤ 1 := by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hf_pos.le),
                inv_mul_cancel₀ hf_pos.ne']
            have h1 := hall (‖f‖⁻¹ • f) hunit
            rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hf_pos.le),
              inv_mul_le_iff₀ hf_pos, mul_comm] at h1
            exact h1
        linarith
      obtain ⟨f, hf_norm, hΦf⟩ := hex
      have hΦ_ne : Φ f ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hΦf
        linarith [(show (0 : ℝ) < 1 / (1 + ε) by positivity)]
      let g : StrongDual ℝ X := (Φ f)⁻¹ • f
      have hgV : g ∈ V := by
        change Φ ((Φ f)⁻¹ • f) = 1; rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hΦ_ne]
      have hg_norm : ‖g‖ ≤ 1 + ε := by
        dsimp [g]; rw [norm_smul, Real.norm_eq_abs, abs_inv]
        have h_inv : (|Φ f|)⁻¹ ≤ 1 + ε := by
          rw [inv_le_comm₀ (abs_pos.mpr hΦ_ne) (by linarith)]
          simpa [Real.norm_eq_abs] using hΦf.le
        calc (|Φ f|)⁻¹ * ‖f‖ ≤ (1 + ε) * 1 :=
              mul_le_mul h_inv hf_norm (norm_nonneg f) (by linarith)
          _ = 1 + ε := mul_one _
      exact (Metric.infDist_le_dist_of_mem (x := (0 : StrongDual ℝ X)) hgV).trans
        (by rwa [dist_zero_left])
    · rw [Metric.le_infDist hV_ne]
      intro f hfV; rw [dist_zero_left]; exact (hdist_gt f hfV).le
  have hproj_empty : NormedSpace.metricProjSet V (0 : StrongDual ℝ X) = ∅ := by
    ext f; simp only [NormedSpace.mem_metricProjSet_iff, dist_zero_left, hinf, mem_empty_iff_false,
      iff_false, not_and]
    intro hfV hnorm1; exact (hdist_gt f hfV).ne' hnorm1
  refine ⟨hV_ne, hV_closed, hV_conv, hinf, hproj_empty, fun hcheb ↦ ?_⟩
  have hmem := NormedSpace.chebyshevProj_mem_metricProjSet hcheb (0 : StrongDual ℝ X)
  rw [hproj_empty] at hmem
  exact hmem

end CounterexampleTwo

section CounterexampleThree

/-- Counterexample for Theorem 3.6 without reflexivity: if a normed space `X` admits a nonempty
finite set `F`, a strictly convex monotone norm `γ` on `ℝ^N`, and a bijection `e : Fin N ≃ F` such
that `restrictedCent univ (gammaFn γ e) hF = ∅` (as provided in any non-reflexive Banach space by
Veselý 1997, Theorem 2.4), then `V = univ` is nonempty, closed, convex, and proximinal in `X`, yet
`(X, univ, NonemptyFiniteSets X)` does not have $\mathscr{F}_{scmn}$-rcp. -/
theorem exists_proximinal_not_hasRestrictedFCenterProp_scmn_of_empty_restrictedCent
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Set X} (hF_ne : F.Nonempty) (hF_fin : F.Finite) (hF : IsBounded F)
    {N : ℕ} (hN : 0 < N) {γ : (Fin N → ℝ) → ℝ} (hγ : IsMonotoneStrictConvexRnNorm γ)
    (e : Fin N ≃ F) (hempty : restrictedCent (Set.univ : Set X) (gammaFn γ e) hF = ∅) :
    (Set.univ : Set X) ∈ NonemptyClosedConvexSets X ∧
      NormedSpace.IsProximinal (Set.univ : Set X) ∧
      ¬ HasRestrictedFCenterProp (Set.univ : Set X) (NonemptyFiniteSets X) familyScmn := by
  refine ⟨⟨Set.univ_nonempty, isClosed_univ, convex_univ⟩, fun x ↦ ?_, fun hrcp ↦ ?_⟩
  · refine ⟨x, Set.mem_univ x, ?_⟩
    have hinf : Metric.infDist x (Set.univ : Set X) = 0 := by
      rw [Metric.infDist_zero_of_mem (Set.mem_univ x)]
    simp [hinf]
  · have hf_mem : gammaFn γ e ∈ familyScmn F := ⟨N, γ, e, hN, e.surjective, hγ, rfl⟩
    obtain ⟨v, hv⟩ := hrcp F ⟨hF_ne, hF_fin⟩ hF (gammaFn γ e) hf_mem
    rw [hempty] at hv
    exact hv

end CounterexampleThree

end Papers.arxiv_2501_03347
