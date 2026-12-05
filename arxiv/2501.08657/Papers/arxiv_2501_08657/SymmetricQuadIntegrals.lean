module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Galise, Hitoshi Ishii, "Liouville
   type results for the fractional truncated Laplacians in a half-space", arXiv:2501.08657,
   https://arxiv.org/abs/2501.08657, DOI: https://doi.org/10.1088/1361-6544/add835. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08657.RadialOperators

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Symmetric Quadratic Fractional Integrals and Radial Characteristic Exponent

Formalizes parametric differentiation and domination tools for paired radial-kernel fractional
integrals, the symmetric quadratic kernel (`symmQuadInt`), and the radial $\mathcal{I}^-_N$
characteristic exponent $c(\gamma)$ (`cRadial`) along with its unique positive root
$\tilde\gamma(N, s) > 0$ (`gammaTilde`) from Galise–Ishii (`arXiv:2501.08657`).

All results are proved under standard Lean axioms. Source discrepancies: none.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_08657

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

/-! ### Shared analytic and parametric differentiation helpers -/

section Helpers

lemma setIntegral_Ioi_pos {f : ℝ → ℝ} (hint : IntegrableOn f (Set.Ioi 0))
    (hpos : ∀ τ ∈ Set.Ioi (0 : ℝ), 0 < f τ) : 0 < ∫ τ in Set.Ioi (0 : ℝ), f τ :=
  (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦ (hpos τ hτ).le) hint).2
    (by rw [Set.inter_eq_right.2 fun τ hτ ↦ (hpos τ hτ).ne']; simp)

private lemma setIntegral_Ioc_pos {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hint : IntegrableOn f (Ioc a b)) (hpos : ∀ τ ∈ Ioc a b, 0 < f τ) :
    0 < ∫ τ in Ioc a b, f τ :=
  (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ (hpos τ hτ).le) hint).2
    (by rw [Set.inter_eq_right.2 fun τ hτ ↦ (hpos τ hτ).ne', Real.volume_Ioc]
        exact ENNReal.ofReal_pos.2 (sub_pos.2 hab))

lemma strictConvexOn_of_hasDerivAt2_pos {S U : Set ℝ} (hS : Convex ℝ S) (hSU : S ⊆ U)
    {f f' f'' : ℝ → ℝ} (hf : ∀ x ∈ U, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ U, HasDerivAt f' (f'' x) x) (hpos : ∀ x ∈ interior S, 0 < f'' x) :
    StrictConvexOn ℝ S f :=
  ((strictMonoOn_of_hasDerivWithinAt_pos hS.interior
    (fun x hx ↦ (hf' x (hSU (interior_subset hx))).continuousAt.continuousWithinAt)
    (by simpa [interior_interior] using fun x hx ↦
      (hf' x (hSU (interior_subset hx))).hasDerivWithinAt)
    (by simpa [interior_interior] using hpos)).congr fun x hx ↦
    (hf x (hSU (interior_subset hx))).deriv.symm).strictConvexOn_of_deriv
    hS fun x hx ↦ (hf x (hSU hx)).continuousAt.continuousWithinAt

private lemma symm_second_diff_comp_le {g g' g'' φ φ' φ'' : ℝ → ℝ} (M₁ M₂ : ℝ) {G₁ G₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hG₂ : 0 ≤ G₂) (hg₀ : g 0 = 1)
    (hg' : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), HasDerivAt g (g' t) t)
    (hg'' : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), HasDerivAt g' (g'' t) t)
    (hgd₁ : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), |g' t| ≤ G₁)
    (hgd₂ : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), |g'' t| ≤ G₂)
    (hgr : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), g t ∈ Icc (1 / 2 : ℝ) 3)
    (hφ' : ∀ u ∈ Icc (1 / 2 : ℝ) 3, HasDerivAt φ (φ' u) u)
    (hφ'' : ∀ u ∈ Icc (1 / 2 : ℝ) 3, HasDerivAt φ' (φ'' u) u)
    (hbd₁ : ∀ u ∈ Icc (1 / 2 : ℝ) 3, |φ' u| ≤ M₁) (hbd₂ : ∀ u ∈ Icc (1 / 2 : ℝ) 3, |φ'' u| ≤ M₂)
    {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτh : τ ≤ 1 / 2) :
    |φ (g τ) + φ (g (-τ)) - 2 * φ 1| ≤ 2 * (M₂ * G₁ ^ 2 + M₁ * G₂) * τ ^ 2 := by
  simpa [hg₀] using symm_second_diff_le (h := fun t ↦ φ (g t)) (h' := fun t ↦ φ' (g t) * g' t)
    (h'' := fun t ↦ φ'' (g t) * (g' t) ^ 2 + φ' (g t) * g'' t) (a := 1 / 2)
    (M := M₂ * G₁ ^ 2 + M₁ * G₂) (by norm_num) (by positivity)
    (fun t ht ↦ ((hφ' (g t) (hgr t ht)).comp t (hg' t ht)).congr_deriv (by ring))
    (fun t ht ↦ ((hφ'' (g t) (hgr t ht)).comp t (hg' t ht) |>.mul (hg'' t ht)).congr_deriv
      (by simp only [Function.comp_apply]; ring))
    (fun t ht ↦ ((abs_add_le _ _).trans_eq
      (by rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (g' t))])).trans (add_le_add
      (mul_le_mul (hbd₂ _ (hgr t ht)) (by rw [← sq_abs (g' t)]; gcongr; exact hgd₁ t ht)
        (sq_nonneg _) hM₂)
      (mul_le_mul (hbd₁ _ (hgr t ht)) (hgd₂ t ht) (abs_nonneg _) hM₁))) hτ₀ hτh

lemma integrableOn_pair_rpow_log_of_bound {p q bound : ℝ → ℝ} {e s : ℝ}
    (hp_m : Measurable p) (hq_m : Measurable q) (hbnd_int : IntegrableOn bound (Set.Ioi 0))
    (hbd : ∀ᵐ τ ∂volume.restrict (Set.Ioi (0 : ℝ)),
      |((p τ) ^ e + (q τ) ^ e - 2) / τ ^ (1 + 2 * s)| ≤ bound τ ∧
      |((p τ) ^ e * Real.log (p τ) + (q τ) ^ e * Real.log (q τ)) / τ ^ (1 + 2 * s)| ≤ bound τ ∧
      |((p τ) ^ e * (Real.log (p τ)) ^ 2 + (q τ) ^ e * (Real.log (q τ)) ^ 2) /
        τ ^ (1 + 2 * s)| ≤ bound τ) :
    IntegrableOn (fun τ : ℝ ↦ ((p τ) ^ e + (q τ) ^ e - 2) / τ ^ (1 + 2 * s)) (Set.Ioi 0) ∧
    IntegrableOn (fun τ : ℝ ↦
      ((p τ) ^ e * Real.log (p τ) + (q τ) ^ e * Real.log (q τ)) / τ ^ (1 + 2 * s)) (Set.Ioi 0) ∧
    IntegrableOn (fun τ : ℝ ↦ ((p τ) ^ e * (Real.log (p τ)) ^ 2 +
      (q τ) ^ e * (Real.log (q τ)) ^ 2) / τ ^ (1 + 2 * s)) (Set.Ioi 0) :=
  ⟨hbnd_int.mono' (by fun_prop : Measurable _).aestronglyMeasurable
      (hbd.mono fun _ h ↦ (Real.norm_eq_abs _).trans_le h.1),
    hbnd_int.mono' (by fun_prop : Measurable _).aestronglyMeasurable
      (hbd.mono fun _ h ↦ (Real.norm_eq_abs _).trans_le h.2.1),
    hbnd_int.mono' (by fun_prop : Measurable _).aestronglyMeasurable
      (hbd.mono fun _ h ↦ (Real.norm_eq_abs _).trans_le h.2.2)⟩

lemma hasDerivAt_pair_rpow_log_integral {p q bound : ℝ → ℝ} {a₀ b₀ γ₀ α β s : ℝ}
    (haγ : a₀ < γ₀) (hγb : γ₀ < b₀) (hp_m : Measurable p) (hq_m : Measurable q)
    (hpq_pos : ∀ᵐ τ ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 < p τ ∧ 0 < q τ)
    (hbnd_int : IntegrableOn bound (Set.Ioi 0))
    (h0_int : IntegrableOn (fun τ : ℝ ↦
      ((p τ) ^ (α * γ₀) + (q τ) ^ (α * γ₀) - 2) / τ ^ (1 + 2 * s)) (Set.Ioi 0))
    (h1_int : IntegrableOn (fun τ : ℝ ↦ ((p τ) ^ (α * γ₀) * Real.log (p τ) +
      (q τ) ^ (α * γ₀) * Real.log (q τ)) / τ ^ (1 + 2 * s)) (Set.Ioi 0))
    (hbnd1 : ∀ᵐ τ ∂volume.restrict (Set.Ioi (0 : ℝ)), ∀ γ ∈ Icc a₀ b₀,
      |α * ((p τ) ^ (α * γ) * Real.log (p τ) + (q τ) ^ (α * γ) * Real.log (q τ)) /
        τ ^ (1 + 2 * s)| ≤ bound τ)
    (hbnd2 : ∀ᵐ τ ∂volume.restrict (Set.Ioi (0 : ℝ)), ∀ γ ∈ Icc a₀ b₀,
      |α * ((p τ) ^ (α * γ) * (Real.log (p τ)) ^ 2 +
        (q τ) ^ (α * γ) * (Real.log (q τ)) ^ 2) / τ ^ (1 + 2 * s)| ≤ bound τ) :
    HasDerivAt (fun γ ↦ β * ∫ τ in Set.Ioi (0 : ℝ),
        ((p τ) ^ (α * γ) + (q τ) ^ (α * γ) - 2) / τ ^ (1 + 2 * s))
      ((β * α) * ∫ τ in Set.Ioi (0 : ℝ), ((p τ) ^ (α * γ₀) * Real.log (p τ) +
        (q τ) ^ (α * γ₀) * Real.log (q τ)) / τ ^ (1 + 2 * s)) γ₀ ∧
    HasDerivAt (fun γ ↦ (β * α) * ∫ τ in Set.Ioi (0 : ℝ), ((p τ) ^ (α * γ) * Real.log (p τ) +
        (q τ) ^ (α * γ) * Real.log (q τ)) / τ ^ (1 + 2 * s))
      ((β * α ^ 2) * ∫ τ in Set.Ioi (0 : ℝ), ((p τ) ^ (α * γ₀) * (Real.log (p τ)) ^ 2 +
        (q τ) ^ (α * γ₀) * (Real.log (q τ)) ^ 2) / τ ^ (1 + 2 * s)) γ₀ := by
  have hU : Ioo a₀ b₀ ∈ 𝓝 γ₀ := isOpen_Ioo.mem_nhds ⟨haγ, hγb⟩
  have h1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun γ τ ↦ ((p τ) ^ (α * γ) + (q τ) ^ (α * γ) - 2) / τ ^ (1 + 2 * s))
    (F' := fun γ τ ↦ α * ((p τ) ^ (α * γ) * Real.log (p τ) +
      (q τ) ^ (α * γ) * Real.log (q τ)) / τ ^ (1 + 2 * s)) hU
    (Filter.eventually_of_mem hU fun _ _ ↦ (by fun_prop : Measurable _).aestronglyMeasurable)
    h0_int (by fun_prop : Measurable _).aestronglyMeasurable
    (hbnd1.mono fun _ h γ hγ ↦ (Real.norm_eq_abs _).trans_le (h γ ⟨hγ.1.le, hγ.2.le⟩)) hbnd_int
    (hpq_pos.mono fun τ ⟨hp, hq⟩ γ _ ↦ (((((hasDerivAt_id' γ).const_mul α).const_rpow hp).add
      (((hasDerivAt_id' γ).const_mul α).const_rpow hq)).sub_const 2).div_const _ |>.congr_deriv
      (by ring))).2
  have h2 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun γ τ ↦ ((p τ) ^ (α * γ) * Real.log (p τ) +
      (q τ) ^ (α * γ) * Real.log (q τ)) / τ ^ (1 + 2 * s))
    (F' := fun γ τ ↦ α * ((p τ) ^ (α * γ) * (Real.log (p τ)) ^ 2 +
      (q τ) ^ (α * γ) * (Real.log (q τ)) ^ 2) / τ ^ (1 + 2 * s)) hU
    (Filter.eventually_of_mem hU fun _ _ ↦ (by fun_prop : Measurable _).aestronglyMeasurable)
    h1_int (by fun_prop : Measurable _).aestronglyMeasurable
    (hbnd2.mono fun _ h γ hγ ↦ (Real.norm_eq_abs _).trans_le (h γ ⟨hγ.1.le, hγ.2.le⟩)) hbnd_int
    (hpq_pos.mono fun τ ⟨hp, hq⟩ γ _ ↦
      (((((hasDerivAt_id' γ).const_mul α).const_rpow hp).mul_const (Real.log (p τ))).add
        ((((hasDerivAt_id' γ).const_mul α).const_rpow hq).mul_const
          (Real.log (q τ)))).div_const _ |>.congr_deriv (by ring))).2
  refine ⟨(h1.const_mul β).congr_deriv ?_, (h2.const_mul (β * α)).congr_deriv ?_⟩ <;>
    · rw [← integral_const_mul, ← integral_const_mul]; congr 1; ext τ; ring

lemma integrableOn_three_pieces {f₁ f₂ f₃ : ℝ → ℝ} (h1 : IntegrableOn f₁ (Ioo 0 (1 / 2)))
    (h2 : IntegrableOn f₂ (Icc (1 / 2) 2)) (h3 : IntegrableOn f₃ (Ioi 2)) :
    IntegrableOn (fun τ : ℝ ↦ if τ < 1 / 2 then f₁ τ else if τ ≤ 2 then f₂ τ else f₃ τ)
      (Set.Ioi 0) := by
  have hun : Ioi (0 : ℝ) = Ioo 0 (1 / 2) ∪ Icc (1 / 2) 2 ∪ Ioi 2 := by
    ext τ; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Icc]; constructor <;> intro h
    · by_cases h1 : τ < 1 / 2
      · exact Or.inl (Or.inl ⟨h, h1⟩)
      · by_cases h2 : τ ≤ 2
        · exact Or.inl (Or.inr ⟨not_lt.1 h1, h2⟩)
        · exact Or.inr (not_le.1 h2)
    · rcases h with (⟨h, _⟩ | ⟨h, _⟩) | h <;> linarith
  rw [hun]; refine ((h1.congr_fun ?_ measurableSet_Ioo).union
    (h2.congr_fun ?_ measurableSet_Icc)).union (h3.congr_fun ?_ measurableSet_Ioi) <;>
    exact fun τ hτ ↦ by
      split_ifs <;> first | rfl | linarith [hτ.1, hτ.2] | linarith [mem_Ioi.1 hτ]

lemma abs_le_max_abs_Icc {a₀ b₀ γ : ℝ} (hγ : γ ∈ Icc a₀ b₀) : |γ| ≤ max |a₀| |b₀| :=
  abs_le.2 ⟨by linarith [hγ.1, neg_abs_le a₀, le_max_left |a₀| |b₀|],
    by linarith [hγ.2, le_abs_self b₀, le_max_right |a₀| |b₀|]⟩

private lemma rpow_bounded_Icc {u β B R : ℝ} (hu₁ : 1 / 2 ≤ u) (hu₂ : u ≤ R) (hβ : |β| ≤ B) :
    u ^ β ≤ 2 ^ B + R ^ B := by
  have hu0 : 0 < u := by linarith
  have h1 := rpow_le_rpow_add_rpow hu0 (abs_le.1 hβ).1 (abs_le.1 hβ).2
  have hle1 : u ^ (-B) ≤ 2 ^ B := (Real.rpow_le_rpow_of_nonpos (by norm_num) hu₁
    (by linarith [(abs_nonneg β).trans hβ])).trans_eq
    (by rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg])
  linarith [Real.rpow_le_rpow hu0.le hu₂ ((abs_nonneg β).trans hβ)]

private lemma mul_rpow_div_rpow_eq {M τ e p : ℝ} (hτ : 0 < τ) :
    (M * τ ^ e) / τ ^ p = M * τ ^ (e - p) := by rw [mul_div_assoc, ← Real.rpow_sub hτ]

lemma symm_rpow_log_small_triplet_le {g g' g'' : ℝ → ℝ} {G₁ G₂ B L : ℝ}
    (hG₂ : 0 ≤ G₂) (hB : 0 ≤ B) (_hL : 0 ≤ L) (hg₀ : g 0 = 1)
    (hg' : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), HasDerivAt g (g' t) t)
    (hg'' : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), HasDerivAt g' (g'' t) t)
    (hgd₁ : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), |g' t| ≤ G₁)
    (hgd₂ : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), |g'' t| ≤ G₂)
    (hgr : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), g t ∈ Icc (1 / 2 : ℝ) 3)
    (hsub : ∀ τ ∈ Ioo (0 : ℝ) (1 / 2), |g τ - 1| ≤ L * τ ∧ |g (-τ) - 1| ≤ L * τ) :
    ∃ M ≥ 0, ∀ β s : ℝ, |β| ≤ B → ∀ τ ∈ Ioo (0 : ℝ) (1 / 2),
      |((g τ) ^ β + (g (-τ)) ^ β - 2) / τ ^ (1 + 2 * s)| ≤ M * τ ^ (1 - 2 * s) ∧
      |((g τ) ^ β * Real.log (g τ) + (g (-τ)) ^ β * Real.log (g (-τ))) / τ ^ (1 + 2 * s)| ≤
        M * τ ^ (1 - 2 * s) ∧
      |((g τ) ^ β * (Real.log (g τ)) ^ 2 + (g (-τ)) ^ β * (Real.log (g (-τ))) ^ 2) /
          τ ^ (1 + 2 * s)| ≤ M * τ ^ (1 - 2 * s) := by
  let R₀ : ℝ := (2 : ℝ) ^ (B + 2) + (3 : ℝ) ^ (B + 2)
  let C₀ := max (2 * (B * (B + 1) * R₀ * G₁ ^ 2 + B * R₀ * G₂))
    (2 * (((2 * B + 1) + B * (B + 1) * 8) * R₀ * G₁ ^ 2 + (B * 8 + 1) * R₀ * G₂))
  let K₂ := 32 * L ^ 2 * ((2 : ℝ) ^ B + (3 : ℝ) ^ B); let M := max C₀ K₂
  refine ⟨M, by positivity, fun β s hβ τ hτ ↦ ?_⟩
  have hB1 : |β - 1| ≤ B + 2 := (abs_sub _ _).trans (by rw [abs_one]; linarith)
  have hB2 : |β - 2| ≤ B + 2 := (abs_sub _ _).trans (by rw [abs_two]; linarith)
  have hβ12 : |β * (β - 1)| ≤ B * (B + 1) := by
    rw [abs_mul]; exact mul_le_mul hβ ((abs_sub _ _).trans (by rw [abs_one]; linarith))
      (abs_nonneg _) hB
  have hlog8 : ∀ {u : ℝ}, u ∈ Icc (1 / 2 : ℝ) 3 → |Real.log u| ≤ 8 := fun {u} hu ↦ by
    have := abs_log_le_four_mul_abs_sub_one (x := u) (by linarith [hu.1])
    have : |u - 1| ≤ 2 := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩; linarith
  have hmul_bd : ∀ {c P u e : ℝ}, u ∈ Icc (1 / 2 : ℝ) 3 → |c| ≤ P → |e| ≤ B + 2 → 0 ≤ P →
      |c * u ^ e| ≤ P * R₀ := fun {c P u e} hu hc he hP ↦ by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith [hu.1]) _)]
    exact mul_le_mul hc (rpow_bounded_Icc hu.1 hu.2 he) (Real.rpow_nonneg (by linarith [hu.1]) _) hP
  have h0 := symm_second_diff_comp_le (B * R₀) (B * (B + 1) * R₀) (by positivity) (by positivity)
    hG₂ hg₀ hg' hg'' hgd₁ hgd₂ hgr (φ := fun u ↦ u ^ β) (φ' := fun u ↦ β * u ^ (β - 1))
    (φ'' := fun u ↦ β * (β - 1) * u ^ (β - 2))
    (fun u hu ↦ Real.hasDerivAt_rpow_const (Or.inl (by linarith [hu.1])))
    (fun u hu ↦ ((Real.hasDerivAt_rpow_const (p := β - 1)
      (Or.inl (by linarith [hu.1]))).const_mul β).congr_deriv
      (by rw [show β - 1 - 1 = β - 2 by ring]; ring))
    (fun u hu ↦ hmul_bd hu hβ hB1 hB) (fun u hu ↦ hmul_bd hu hβ12 hB2 (by positivity))
    hτ.1.le hτ.2.le
  have h1 := symm_second_diff_comp_le ((B * 8 + 1) * R₀) (((2 * B + 1) + B * (B + 1) * 8) * R₀)
    (by positivity) (by positivity) hG₂ hg₀ hg' hg'' hgd₁ hgd₂ hgr
    (φ := fun u ↦ u ^ β * Real.log u) (φ' := fun u ↦ (β * Real.log u + 1) * u ^ (β - 1))
    (φ'' := fun u ↦ ((2 * β - 1) + β * (β - 1) * Real.log u) * u ^ (β - 2))
    (fun u hu ↦ ((Real.hasDerivAt_rpow_const (p := β) (Or.inl (by linarith [hu.1]))).mul
      (Real.hasDerivAt_log (by linarith [hu.1]))).congr_deriv (by
        have : u ^ β * u⁻¹ = u ^ (β - 1) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add (by linarith [hu.1]), sub_eq_add_neg]
        linear_combination this))
    (fun u hu ↦ ((((Real.hasDerivAt_log (by linarith [hu.1])).const_mul β).add_const 1).mul
      (Real.hasDerivAt_rpow_const (p := β - 1) (Or.inl (by linarith [hu.1])))).congr_deriv (by
        have : u⁻¹ * u ^ (β - 1) = u ^ (β - 2) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add (by linarith [hu.1])]; congr 1; ring
        rw [show β - 1 - 1 = β - 2 by ring]; linear_combination β * this))
    (fun u hu ↦ hmul_bd hu ((abs_add_le _ _).trans
      (by rw [abs_mul, abs_one]; have := hlog8 hu; gcongr)) hB1 (by positivity))
    (fun u hu ↦ hmul_bd hu ((abs_add_le _ _).trans (by
      have : |2 * β - 1| ≤ 2 * B + 1 :=
        (abs_sub _ _).trans (by rw [abs_mul, abs_two, abs_one]; linarith)
      rw [abs_mul]; have := hlog8 hu; gcongr)) hB2 (by positivity)) hτ.1.le hτ.2.le
  simp only [Real.one_rpow, Real.log_one, mul_zero, mul_one, sub_zero] at h0 h1
  have sq_bd : ∀ {w : ℝ}, w ∈ Icc (1 / 2 : ℝ) 3 → |w - 1| ≤ L * τ →
      w ^ β * (Real.log w) ^ 2 ≤ 16 * ((2 : ℝ) ^ B + (3 : ℝ) ^ B) * (L * τ) ^ 2 :=
    fun {w} hw hsw ↦ by
      have hl : |Real.log w| ≤ 4 * (L * τ) := by
        linarith [abs_log_le_four_mul_abs_sub_one (x := w) (by linarith [hw.1])]
      have hsq : (Real.log w) ^ 2 ≤ 16 * (L * τ) ^ 2 := by
        rw [← sq_abs (Real.log w)]; exact (pow_le_pow_left₀ (abs_nonneg _) hl 2).trans_eq (by ring)
      exact (mul_le_mul (rpow_bounded_Icc hw.1 hw.2 hβ) hsq (sq_nonneg _)
        (by positivity)).trans_eq (by ring)
  have hgp := hgr τ ⟨by linarith [hτ.1], hτ.2.le⟩
  have hgm := hgr (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hd : ∀ {X : ℝ}, |X| ≤ M * τ ^ 2 → |X / τ ^ (1 + 2 * s)| ≤ M * τ ^ (1 - 2 * s) :=
    fun hX ↦ by
      rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hτ.1 _)]
      exact (div_le_div_of_nonneg_right hX (Real.rpow_nonneg hτ.1.le _)).trans_eq (by
        rw [← Real.rpow_natCast τ 2, mul_rpow_div_rpow_eq hτ.1]; push_cast; congr 2; ring)
  have hCM : C₀ * τ ^ 2 ≤ M * τ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  refine ⟨hd (h0.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)).trans hCM)),
    hd (h1.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)).trans hCM)),
    hd ?_⟩
  have h2a := sq_bd hgp (hsub τ hτ).1; have h2b := sq_bd hgm (hsub τ hτ).2
  rw [abs_of_nonneg (add_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hgp.1]) _)
    (sq_nonneg _)) (mul_nonneg (Real.rpow_nonneg (by linarith [hgm.1]) _) (sq_nonneg _)))]
  exact (show _ ≤ K₂ * τ ^ 2 by dsimp [K₂]; linarith).trans
    (mul_le_mul_of_nonneg_right (le_max_right C₀ K₂) (sq_nonneg _))

private lemma one_add_rpow_neg_ge_one_sub {γ t : ℝ} (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    1 - γ * t ≤ (1 + t) ^ (-γ) := by
  have hge := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (f := fun u : ℝ ↦ (1 + u) ^ (-γ) - (1 - γ * u)) (f' := fun u ↦ (-γ) * (1 + u) ^ (-γ - 1) + γ)
    (((continuousOn_const.add continuousOn_id).rpow_const
      (fun u (hu : 0 ≤ u) ↦ Or.inl (by dsimp; linarith))).sub
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)))
    (fun u hu ↦ ((((hasDerivAt_id' u).const_add 1).rpow_const (p := -γ)
      (Or.inl (by rw [interior_Ici, mem_Ioi] at hu; linarith))).sub
      (by simpa using ((hasDerivAt_id' u).const_mul γ).const_sub 1)).congr_deriv
      (by ring) |>.hasDerivWithinAt)
    (fun u hu ↦ by
      rw [interior_Ici, mem_Ioi] at hu
      nlinarith [Real.rpow_le_one_of_one_le_of_nonpos (by linarith : (1 : ℝ) ≤ 1 + u)
        (by linarith : -γ - 1 ≤ 0)]) (mem_Ici.2 le_rfl) ht ht
  simp only [add_zero, Real.one_rpow, mul_zero, sub_zero] at hge; linarith

lemma ae_Ioi_ne_one : ∀ᵐ τ ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 < τ ∧ τ ≠ 1 :=
  (ae_restrict_mem measurableSet_Ioi).and (ae_restrict_of_ae (ae_iff.2 (by simp)))

lemma ae_Ioi_imp_ne_one : ∀ᵐ τ : ℝ, τ ∈ Set.Ioi (0 : ℝ) → 0 < τ ∧ τ ≠ 1 :=
  (ae_restrict_iff' measurableSet_Ioi).1 ae_Ioi_ne_one

lemma rpow_add_rpow_neg_ge_two {x : ℝ} (hx : 0 < x) (γ : ℝ) : 2 ≤ x ^ γ + x ^ (-γ) := by
  have hmul : x ^ γ * x ^ (-γ) = 1 := by rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]
  nlinarith [sq_nonneg (x ^ γ - 1), Real.rpow_pos_of_pos hx γ,
    show (x ^ γ - 1) ^ 2 = x ^ γ * (x ^ γ + x ^ (-γ) - 2) by ring_nf; rw [hmul]; ring]

lemma inv_rpow_le_two_rpow {τ s : ℝ} (hτ : 1 / 2 ≤ τ) (hs : 0 < s) :
    (τ ^ (1 + 2 * s))⁻¹ ≤ 2 ^ (1 + 2 * s) :=
  (inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_le_rpow (by norm_num) hτ (by linarith))).trans_eq
    (by rw [one_div, Real.inv_rpow (by norm_num), inv_inv])

private lemma rpow_sq_mul_half {x : ℝ} (hx : 0 ≤ x) (p : ℝ) : (x ^ 2) ^ (p / 2) = x ^ p := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]; push_cast; ring_nf

lemma radialParamIntegral_rpow {s r p θ : ℝ} (hr : 0 < r) (hθ : |θ| ≤ 1) :
    fracConst s * r ^ (-2 * s) * ∫ τ in Set.Ioi (0 : ℝ),
        ((r ^ 2 * (1 + τ ^ 2 + 2 * τ * θ)) ^ (p / 2) +
          (r ^ 2 * (1 + τ ^ 2 - 2 * τ * θ)) ^ (p / 2) - 2 * (r ^ 2) ^ (p / 2)) / τ ^ (1 + 2 * s) =
    fracConst s * r ^ (p - 2 * s) * ∫ τ in Set.Ioi (0 : ℝ),
        ((1 + τ ^ 2 + 2 * τ * θ) ^ (p / 2) + (1 + τ ^ 2 - 2 * τ * θ) ^ (p / 2) - 2) /
          τ ^ (1 + 2 * s) := by
  have hθ1 := abs_le.1 hθ
  rw [show (∫ τ in Set.Ioi (0 : ℝ), ((r ^ 2 * (1 + τ ^ 2 + 2 * τ * θ)) ^ (p / 2) +
      (r ^ 2 * (1 + τ ^ 2 - 2 * τ * θ)) ^ (p / 2) - 2 * (r ^ 2) ^ (p / 2)) / τ ^ (1 + 2 * s)) =
      r ^ p * ∫ τ in Set.Ioi (0 : ℝ), ((1 + τ ^ 2 + 2 * τ * θ) ^ (p / 2) +
        (1 + τ ^ 2 - 2 * τ * θ) ^ (p / 2) - 2) / τ ^ (1 + 2 * s) by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    rw [Real.mul_rpow (sq_nonneg r) (by nlinarith [sq_nonneg (τ - 1), sq_nonneg (τ + 1)]),
      Real.mul_rpow (sq_nonneg r) (by nlinarith [sq_nonneg (τ - 1), sq_nonneg (τ + 1)]),
      rpow_sq_mul_half hr.le]; ring,
    ← mul_assoc, mul_assoc (fracConst s), ← Real.rpow_add hr]; congr 1; ring_nf

lemma dirFracOp_norm_rpow_eq_integral {N : ℕ} (s p : ℝ)
    {x ξ : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) (hξ : ‖ξ‖ = 1) :
    dirFracOp s ξ (fun y ↦ ‖y‖ ^ p) x = fracConst s * ‖x‖ ^ (p - 2 * s) *
      ∫ t in Set.Ioi (0 : ℝ), ((1 + t ^ 2 + 2 * t * (⟪x, ξ⟫_ℝ / ‖x‖)) ^ (p / 2) +
        (1 + t ^ 2 - 2 * t * (⟪x, ξ⟫_ℝ / ‖x‖)) ^ (p / 2) - 2) / t ^ (1 + 2 * s) := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hθ : |⟪x, ξ⟫_ℝ / ‖x‖| ≤ 1 := by
    rw [abs_div, abs_of_pos hxn, div_le_one hxn]; simpa [hξ] using abs_real_inner_le_norm x ξ
  let G : ℝ → ℝ := fun t ↦ (‖x‖ ^ 2 * (1 + t ^ 2 + 2 * t * (⟪x, ξ⟫_ℝ / ‖x‖))) ^ (p / 2) +
    (‖x‖ ^ 2 * (1 + t ^ 2 - 2 * t * (⟪x, ξ⟫_ℝ / ‖x‖))) ^ (p / 2) - 2 * (‖x‖ ^ 2) ^ (p / 2)
  have hpm : ∀ (τ c : ℝ), |c| = 1 → ‖x + (c * τ) • ξ‖ ^ 2 =
      ‖x‖ ^ 2 * (1 + (τ / ‖x‖) ^ 2 + c * (2 * (τ / ‖x‖) * (⟪x, ξ⟫_ℝ / ‖x‖))) := fun τ c hc ↦ by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs (c * τ), hξ, mul_one, sq_abs, mul_pow,
      ← sq_abs c, hc, one_pow, one_mul, real_inner_smul_right]; field_simp [hxn.ne']; ring
  rw [dirFracOp_def, setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by
    have hp := hpm τ 1 abs_one; have hm := hpm τ (-1) (by norm_num)
    simp only [one_mul, neg_one_mul, neg_smul, ← sub_eq_add_neg] at hp hm
    rw [secondDiffIntegrand_def, ← rpow_sq_mul_half (norm_nonneg (x + τ • ξ)),
      ← rpow_sq_mul_half (norm_nonneg (x - τ • ξ)), ← rpow_sq_mul_half (norm_nonneg x), hp, hm]]
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun τ : ℝ ↦ G (τ / ‖x‖) / τ ^ (1 + 2 * s)) 0 hxn; simp only [mul_zero, smul_eq_mul] at hsub
  rw [show (∫ τ in Set.Ioi (0 : ℝ), G (τ / ‖x‖) / τ ^ (1 + 2 * s)) =
      ‖x‖ * ((‖x‖ ^ (1 + 2 * s))⁻¹ * ∫ t in Set.Ioi (0 : ℝ), G t / t ^ (1 + 2 * s)) by
      rw [← inv_mul_eq_iff_eq_mul₀ hxn.ne', ← hsub, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [mul_div_cancel_left₀ _ hxn.ne', Real.mul_rpow hxn.le (mem_Ioi.1 ht).le]; ring,
    ← mul_assoc, ← mul_assoc, mul_assoc (fracConst s), show ‖x‖ * (‖x‖ ^ (1 + 2 * s))⁻¹ =
      ‖x‖ ^ (-2 * s) by
      rw [← Real.rpow_neg hxn.le, mul_comm, ← Real.rpow_add_one hxn.ne']; ring_nf]
  exact radialParamIntegral_rpow (s := s) (p := p) hxn hθ

lemma mid_rpow_log_triplet_le {u β B R : ℝ} (hu1 : 1 / 2 ≤ u) (huR : u ≤ R) (hR1 : 1 ≤ R)
    (hβ : |β| ≤ B) :
    let M := ((2 : ℝ) ^ B + R ^ B) * (1 + 4 * R + 16 * R ^ 2)
    u ^ β ≤ M ∧ u ^ β * |Real.log u| ≤ M ∧ u ^ β * (Real.log u) ^ 2 ≤ M := by
  intro M; have hp := rpow_bounded_Icc hu1 huR hβ
  have hP : 0 ≤ (2 : ℝ) ^ B + R ^ B := by positivity
  have hlog : |Real.log u| ≤ 4 * R := by
    have := abs_log_le_four_mul_abs_sub_one (x := u) (by linarith)
    have : |u - 1| ≤ R := abs_le.2 ⟨by linarith, by linarith⟩; linarith
  have hsq : (Real.log u) ^ 2 ≤ 16 * R ^ 2 := by
    rw [← sq_abs (Real.log u)]; exact (pow_le_pow_left₀ (abs_nonneg _) hlog 2).trans_eq (by ring)
  exact ⟨hp.trans (le_mul_of_one_le_right hP (by nlinarith)),
    (mul_le_mul hp hlog (abs_nonneg _) hP).trans (mul_le_mul_of_nonneg_left (by nlinarith) hP),
    (mul_le_mul hp hsq (sq_nonneg _) hP).trans (mul_le_mul_of_nonneg_left (by nlinarith) hP)⟩

lemma tail_rpow_log_triplet_le {u B β r δ : ℝ} (hu1 : 1 ≤ u) (huB : u ≤ B)
    (hβ : β ≤ r) (hr : 0 ≤ r) (hδ : 0 < δ) :
    let K := (1 + δ⁻¹ + δ⁻¹ ^ 2) * B ^ (r + 2 * δ)
    u ^ β ≤ K ∧ u ^ β * |Real.log u| ≤ K ∧ u ^ β * (Real.log u) ^ 2 ≤ K := by
  intro K; have hu0 : 0 < u := by linarith
  have hB1 : 1 ≤ B := hu1.trans huB; have hB0 : 0 < B := by linarith
  have hBnn : 0 ≤ B ^ (r + 2 * δ) := by positivity
  have hδnn : 0 ≤ δ⁻¹ := inv_nonneg.2 hδ.le
  have hl0 : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hp : u ^ β ≤ B ^ r :=
    (Real.rpow_le_rpow_of_exponent_le hu1 hβ).trans (Real.rpow_le_rpow hu0.le huB hr)
  have hll : Real.log u ≤ δ⁻¹ * B ^ δ := by
    have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu0 δ)
    rw [show Real.log u = δ⁻¹ * Real.log (u ^ δ) by rw [Real.log_rpow hu0]; field_simp [hδ.ne']]
    exact (mul_le_mul_of_nonneg_left (by linarith) hδnn).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu0.le huB hδ.le) hδnn)
  have hsq : (Real.log u) ^ 2 ≤ δ⁻¹ ^ 2 * B ^ (2 * δ) :=
    (pow_le_pow_left₀ hl0 hll 2).trans_eq (by
      rw [mul_pow, ← Real.rpow_natCast (B ^ δ) 2, ← Real.rpow_mul hB0.le]; push_cast; ring_nf)
  have h0 : u ^ β ≤ B ^ (r + 2 * δ) :=
    hp.trans (Real.rpow_le_rpow_of_exponent_le hB1 (by linarith))
  have h1 : u ^ β * |Real.log u| ≤ δ⁻¹ * B ^ (r + 2 * δ) := by
    rw [abs_of_nonneg hl0]
    exact ((mul_le_mul hp hll hl0 (by positivity)).trans_eq
      (by rw [← mul_assoc, mul_comm (B ^ r), mul_assoc, ← Real.rpow_add hB0])).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hB1 (by linarith)) hδnn)
  have h2 : u ^ β * (Real.log u) ^ 2 ≤ δ⁻¹ ^ 2 * B ^ (r + 2 * δ) :=
    (mul_le_mul hp hsq (sq_nonneg _) (by positivity)).trans_eq
      (by rw [← mul_assoc, mul_comm (B ^ r), mul_assoc, ← Real.rpow_add hB0])
  exact ⟨h0.trans (le_mul_of_one_le_left hBnn (by linarith [sq_nonneg δ⁻¹, hδnn])),
    h1.trans (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg δ⁻¹, hδnn]) hBnn),
    h2.trans (mul_le_mul_of_nonneg_right (by linarith [hδnn]) hBnn)⟩

lemma sing_rpow_log_triplet_le {u γ b₀ δ : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1)
    (hγb : γ ≤ b₀) (hδ : 0 < δ) :
    let K := (1 + δ⁻¹ + δ⁻¹ ^ 2) * u ^ (-b₀ - 2 * δ)
    u ^ (-γ) ≤ K ∧ u ^ (-γ) * |Real.log u| ≤ K ∧ u ^ (-γ) * (Real.log u) ^ 2 ≤ K := by
  intro K; have hδnn : 0 ≤ δ⁻¹ := inv_nonneg.2 hδ.le
  have hlog : |Real.log u| ≤ δ⁻¹ * u ^ (-δ) := by
    rw [abs_of_nonpos (Real.log_nonpos hu0.le hu1)]; exact neg_log_le_inv_mul_rpow_neg hδ hu0
  have hlog2 : (Real.log u) ^ 2 ≤ δ⁻¹ ^ 2 * u ^ (-2 * δ) := by
    rw [← sq_abs (Real.log u)]; exact (pow_le_pow_left₀ (abs_nonneg _) hlog 2).trans_eq
      (by rw [mul_pow, ← Real.rpow_natCast (u ^ (-δ)) 2, ← Real.rpow_mul hu0.le]
          push_cast; ring_nf)
  have hpow : ∀ c : ℝ, c ≤ 2 → u ^ (-γ - c * δ) ≤ u ^ (-b₀ - 2 * δ) := fun c hc ↦
    Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by linarith [mul_le_mul_of_nonneg_right hc hδ.le])
  have h0 : u ^ (-γ) ≤ u ^ (-b₀ - 2 * δ) := by simpa using hpow 0 zero_le_two
  have h1 : u ^ (-γ) * |Real.log u| ≤ δ⁻¹ * u ^ (-b₀ - 2 * δ) :=
    ((mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hu0.le _)).trans_eq
      (by rw [mul_left_comm, ← Real.rpow_add hu0]; congr 2; ring)).trans
      (mul_le_mul_of_nonneg_left (hpow 1 one_le_two) hδnn)
  have h2 : u ^ (-γ) * (Real.log u) ^ 2 ≤ δ⁻¹ ^ 2 * u ^ (-b₀ - 2 * δ) :=
    ((mul_le_mul_of_nonneg_left hlog2 (Real.rpow_nonneg hu0.le _)).trans_eq
      (by rw [mul_left_comm, ← Real.rpow_add hu0]; congr 2; ring)).trans
      (mul_le_mul_of_nonneg_left (hpow 2 le_rfl) (sq_nonneg _))
  have hunn : 0 ≤ u ^ (-b₀ - 2 * δ) := Real.rpow_nonneg hu0.le _
  exact ⟨by dsimp [K]; nlinarith [sq_nonneg δ⁻¹], by dsimp [K]; nlinarith [sq_nonneg δ⁻¹],
    by dsimp [K]; nlinarith [sq_nonneg δ⁻¹]⟩

lemma triplet_sum_div_le (C : ℝ) {x y lu lv A B τ p Bnd : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hτ : 0 < τ) (hx0 : x ≤ A) (hx1 : x * |lu| ≤ A) (hx2 : x * lu ^ 2 ≤ A)
    (hy0 : y ≤ B) (hy1 : y * |lv| ≤ B) (hy2 : y * lv ^ 2 ≤ B)
    (hAB : A + B + 2 ≤ C) (hdiv : C / τ ^ p ≤ Bnd) :
    |(x + y - 2) / τ ^ p| ≤ Bnd ∧ |(x * lu + y * lv) / τ ^ p| ≤ Bnd ∧
    |(x * lu ^ 2 + y * lv ^ 2) / τ ^ p| ≤ Bnd := by
  have hp : 0 < τ ^ p := Real.rpow_pos_of_pos hτ _
  have hd : ∀ {X : ℝ}, |X| ≤ C → |X / τ ^ p| ≤ Bnd := fun hX ↦ by
    rw [abs_div, abs_of_pos hp]; exact (div_le_div_of_nonneg_right hX hp.le).trans hdiv
  refine ⟨hd (by
      have h := abs_sub (x + y) 2; rw [abs_of_nonneg (add_nonneg hx hy), abs_two] at h; linarith),
    hd (((abs_add_le _ _).trans (add_le_add (by rw [abs_mul, abs_of_nonneg hx])
      (by rw [abs_mul, abs_of_nonneg hy]))).trans (by linarith)),
    hd (by rw [abs_of_nonneg (add_nonneg (mul_nonneg hx (sq_nonneg _))
      (mul_nonneg hy (sq_nonneg _)))]; linarith)⟩

private lemma integral_symm_zero_eq_two {g : ℝ → ℝ} {s : ℝ} :
    (∫ τ in Set.Ioi (0 : ℝ), (g τ + g τ) / τ ^ (1 + 2 * s)) =
      2 * ∫ τ in Set.Ioi (0 : ℝ), g τ / τ ^ (1 + 2 * s) := by
  rw [← integral_const_mul]; congr 1; ext τ; ring

lemma integral_quad_theta_one (s γ : ℝ) :
    (∫ τ in Set.Ioi (0 : ℝ), ((1 + τ ^ 2 + 2 * τ * 1) ^ (-γ / 2) +
        (1 + τ ^ 2 - 2 * τ * 1) ^ (-γ / 2) - 2) / τ ^ (1 + 2 * s)) =
      ∫ τ in Set.Ioi (0 : ℝ), ((1 + τ) ^ (-γ) + |1 - τ| ^ (-γ) - 2) / τ ^ (1 + 2 * s) := by
  refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
  rw [show 1 + τ ^ 2 + 2 * τ * 1 = (1 + τ) ^ 2 by ring,
    show 1 + τ ^ 2 - 2 * τ * 1 = |1 - τ| ^ 2 by rw [sq_abs]; ring,
    rpow_sq_mul_half (by linarith [mem_Ioi.1 ‹_›]), rpow_sq_mul_half (abs_nonneg _)]

private lemma integral_quad_theta_zero (s γ : ℝ) :
    (∫ τ in Set.Ioi (0 : ℝ), ((1 + τ ^ 2 + 2 * τ * 0) ^ (-γ / 2) +
        (1 + τ ^ 2 - 2 * τ * 0) ^ (-γ / 2) - 2) / τ ^ (1 + 2 * s)) =
      2 * ∫ τ in Set.Ioi (0 : ℝ), ((1 + τ ^ 2) ^ (-γ / 2) - 1) / τ ^ (1 + 2 * s) := by
  rw [← integral_const_mul]; congr 1; ext τ; simp only [mul_zero, add_zero, sub_zero]; ring

end Helpers

/-! ### Shared symmetric quadratic kernel (`symmQuad`) for `cRadial` and `cPerp` -/

section SymmQuad

/-- Symmetric quadratic fractional integral with parameter `a`. -/
@[expose] def symmQuadInt (a s γ : ℝ) : ℝ :=
  ∫ τ in Set.Ioi (0 : ℝ),
    ((1 + τ ^ 2 + a * τ) ^ (-γ / 2) + (1 + τ ^ 2 - a * τ) ^ (-γ / 2) - 2) / τ ^ (1 + 2 * s)

theorem symmQuadInt_def (a s γ : ℝ) :
    symmQuadInt a s γ = ∫ τ in Set.Ioi (0 : ℝ),
      ((1 + τ ^ 2 + a * τ) ^ (-γ / 2) + (1 + τ ^ 2 - a * τ) ^ (-γ / 2) - 2) / τ ^ (1 + 2 * s) :=
  rfl

/-- First $\gamma$-derivative of `symmQuadInt`. -/
@[expose] def symmQuadDeriv (a s γ : ℝ) : ℝ :=
  (-1 / 2) * ∫ τ in Set.Ioi (0 : ℝ),
    ((1 + τ ^ 2 + a * τ) ^ (-γ / 2) * Real.log (1 + τ ^ 2 + a * τ) +
      (1 + τ ^ 2 - a * τ) ^ (-γ / 2) * Real.log (1 + τ ^ 2 - a * τ)) / τ ^ (1 + 2 * s)

theorem symmQuadDeriv_def (a s γ : ℝ) :
    symmQuadDeriv a s γ = (-1 / 2) * ∫ τ in Set.Ioi (0 : ℝ),
      ((1 + τ ^ 2 + a * τ) ^ (-γ / 2) * Real.log (1 + τ ^ 2 + a * τ) +
        (1 + τ ^ 2 - a * τ) ^ (-γ / 2) * Real.log (1 + τ ^ 2 - a * τ)) / τ ^ (1 + 2 * s) :=
  rfl

/-- Second $\gamma$-derivative of `symmQuadInt`. -/
@[expose] def symmQuadDeriv2 (a s γ : ℝ) : ℝ :=
  (1 / 4) * ∫ τ in Set.Ioi (0 : ℝ),
    ((1 + τ ^ 2 + a * τ) ^ (-γ / 2) * (Real.log (1 + τ ^ 2 + a * τ)) ^ 2 +
      (1 + τ ^ 2 - a * τ) ^ (-γ / 2) * (Real.log (1 + τ ^ 2 - a * τ)) ^ 2) / τ ^ (1 + 2 * s)

theorem symmQuadDeriv2_def (a s γ : ℝ) :
    symmQuadDeriv2 a s γ = (1 / 4) * ∫ τ in Set.Ioi (0 : ℝ),
      ((1 + τ ^ 2 + a * τ) ^ (-γ / 2) * (Real.log (1 + τ ^ 2 + a * τ)) ^ 2 +
        (1 + τ ^ 2 - a * τ) ^ (-γ / 2) * (Real.log (1 + τ ^ 2 - a * τ)) ^ 2) /
        τ ^ (1 + 2 * s) :=
  rfl

lemma quad_ge_half {a : ℝ} (ha2 : a ^ 2 ≤ 2) (t : ℝ) : 1 / 2 ≤ 1 + t ^ 2 + a * t := by
  have : 4 * (1 + t ^ 2 + a * t) = (2 * t + a) ^ 2 + (4 - a ^ 2) := by ring
  linarith [sq_nonneg (2 * t + a)]

private lemma a_le_three_halves {a : ℝ} (ha0 : 0 ≤ a) (ha2 : a ^ 2 ≤ 2) : a ≤ 3 / 2 :=
  (sq_le_sq₀ ha0 (by norm_num)).1 (ha2.trans (by norm_num))

private lemma symmQuad_kernel_bounds {a : ℝ} (ha0 : 0 ≤ a) (ha2 : a ^ 2 ≤ 2)
    {s : ℝ} (hs₀ : 0 < s) (_hs₁ : s < 1) (a₀ b₀ : ℝ) (ha₀ : -s < a₀) (_hab : a₀ ≤ b₀) :
    ∃ bound : ℝ → ℝ, IntegrableOn bound (Set.Ioi 0) ∧
      ∀ γ ∈ Icc a₀ b₀, ∀ τ ∈ Ioi (0 : ℝ),
        |((1 + τ ^ 2 + a * τ) ^ (-γ / 2) + (1 + τ ^ 2 - a * τ) ^ (-γ / 2) - 2) /
            τ ^ (1 + 2 * s)| ≤ bound τ ∧
        |((1 + τ ^ 2 + a * τ) ^ (-γ / 2) * Real.log (1 + τ ^ 2 + a * τ) +
            (1 + τ ^ 2 - a * τ) ^ (-γ / 2) * Real.log (1 + τ ^ 2 - a * τ)) /
            τ ^ (1 + 2 * s)| ≤ bound τ ∧
        |((1 + τ ^ 2 + a * τ) ^ (-γ / 2) * (Real.log (1 + τ ^ 2 + a * τ)) ^ 2 +
            (1 + τ ^ 2 - a * τ) ^ (-γ / 2) * (Real.log (1 + τ ^ 2 - a * τ)) ^ 2) /
            τ ^ (1 + 2 * s)| ≤ bound τ := by
  have ha := a_le_three_halves ha0 ha2; let G : ℝ := max |a₀| |b₀| + 1
  have hγG : ∀ γ ∈ Icc a₀ b₀, |-γ / 2| ≤ G / 2 := fun γ hγ ↦ by
    rw [abs_div, abs_neg, abs_two]; dsimp [G]; linarith [abs_le_max_abs_Icc hγ]
  obtain ⟨M₁, _, hsmall⟩ := symm_rpow_log_small_triplet_le (g := fun t ↦ 1 + t ^ 2 + a * t)
    (g' := fun t ↦ 2 * t + a) (g'' := fun _ ↦ 2) (G₁ := a + 1) (G₂ := 2) (B := G / 2)
    (L := 1 + a) zero_le_two (by positivity) (by positivity) (by simp)
    (fun t _ ↦ (((hasDerivAt_pow 2 t).const_add 1).add
      ((hasDerivAt_id t).const_mul a)).congr_deriv (by ring))
    (fun t _ ↦ (((hasDerivAt_id t).const_mul 2).add_const a).congr_deriv (by ring))
    (fun t ht ↦ (abs_add_le _ _).trans (by
      rw [abs_mul, abs_two, abs_of_nonneg ha0]; linarith [abs_le.2 ⟨ht.1, ht.2⟩]))
    (fun _ _ ↦ by norm_num) (fun t ht ↦ ⟨quad_ge_half ha2 t, by nlinarith [ht.1, ht.2]⟩)
    (fun τ hτ ↦ ⟨by
      rw [show (1 + τ ^ 2 + a * τ) - 1 = τ * (τ + a) by ring, abs_mul, abs_of_nonneg hτ.1.le,
        abs_of_nonneg (by linarith [hτ.1])]; nlinarith [hτ.1, hτ.2], by
      rw [show (1 + (-τ) ^ 2 + a * (-τ)) - 1 = τ * (τ - a) by ring, abs_mul,
        abs_of_nonneg hτ.1.le, mul_comm (1 + a) τ]
      exact mul_le_mul_of_nonneg_left
        (abs_le.2 ⟨by linarith [hτ.1, hτ.2], by linarith [hτ.1, hτ.2]⟩) hτ.1.le⟩)
  let Mmid := ((2 : ℝ) ^ (G / 2) + (9 : ℝ) ^ (G / 2)) * (1 + 4 * 9 + 16 * 9 ^ 2)
  let M₂ : ℝ := (2 * Mmid + 2) * (2 : ℝ) ^ (1 + 2 * s)
  let r : ℝ := max (-a₀ / 2) 0; have hr_nn : 0 ≤ r := le_max_right _ _
  have h2rs : 2 * r < s := by
    dsimp [r]; linarith [max_lt (by linarith : -a₀ / 2 < s / 2) (half_pos hs₀)]
  let δ := s / 4; let K := (1 + δ⁻¹ + δ⁻¹ ^ 2) * (3 : ℝ) ^ (r + 2 * δ); let M₃ := 2 * K + 2
  refine ⟨fun τ ↦ if τ < 1 / 2 then M₁ * τ ^ (1 - 2 * s)
      else if τ ≤ 2 then M₂ else M₃ * τ ^ (2 * r - s - 1),
    integrableOn_three_pieces (((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 / 2)
        (by linarith)).1.mono_set Ioo_subset_Ioc_self).const_mul M₁)
      continuousOn_const.integrableOn_Icc ((integrableOn_Ioi_rpow_of_lt
        (a := 2 * r - s - 1) (by linarith) (by norm_num)).const_mul M₃),
    fun γ hγ τ (hτ : 0 < τ) ↦ ?_⟩
  dsimp only; split_ifs with hτs hτ2
  · have hq : 1 + (-τ) ^ 2 + a * (-τ) = 1 + τ ^ 2 - a * τ := by ring
    simpa only [hq] using hsmall (-γ / 2) s (hγG γ hγ) τ ⟨hτ, hτs⟩
  · obtain ⟨hp0, hp1, hp2⟩ := mid_rpow_log_triplet_le (u := 1 + τ ^ 2 + a * τ) (R := 9)
      (quad_ge_half ha2 τ) (by nlinarith) (by norm_num) (hγG γ hγ)
    obtain ⟨hq0, hq1, hq2⟩ := mid_rpow_log_triplet_le (u := 1 + τ ^ 2 - a * τ) (R := 9)
      (by linarith [quad_ge_half ha2 (-τ)]) (by nlinarith) (by norm_num) (hγG γ hγ)
    exact triplet_sum_div_le (2 * Mmid + 2)
      (Real.rpow_nonneg (by linarith [quad_ge_half ha2 τ]) _)
      (Real.rpow_nonneg (by linarith [quad_ge_half ha2 (-τ)]) _) hτ hp0 hp1 hp2 hq0 hq1 hq2
      (by linarith) (by
        rw [div_eq_mul_inv]; dsimp [M₂]
        exact mul_le_mul_of_nonneg_left (inv_rpow_le_two_rpow (not_lt.1 hτs) hs₀)
          (by dsimp [Mmid]; positivity))
  · have hτ2' : 2 < τ := not_le.1 hτ2
    have hβ_le : -γ / 2 ≤ r := (show -γ / 2 ≤ -a₀ / 2 by linarith [hγ.1]).trans (le_max_left _ _)
    obtain ⟨hp0, hp1, hp2⟩ := tail_rpow_log_triplet_le (u := 1 + τ ^ 2 + a * τ)
      (B := 3 * τ ^ 2) (by nlinarith) (by nlinarith) hβ_le hr_nn (by positivity : 0 < δ)
    obtain ⟨hq0, hq1, hq2⟩ := tail_rpow_log_triplet_le (u := 1 + τ ^ 2 - a * τ)
      (B := 3 * τ ^ 2) (by nlinarith) (by nlinarith) hβ_le hr_nn (by positivity : 0 < δ)
    have hK_eq : (1 + δ⁻¹ + δ⁻¹ ^ 2) * (3 * τ ^ 2) ^ (r + 2 * δ) = K * τ ^ (2 * r + s) := by
      rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast τ 2,
        ← Real.rpow_mul hτ.le]; push_cast; dsimp [K, δ]; ring_nf
    rw [hK_eq] at hp0 hp1 hp2 hq0 hq1 hq2
    have h1_le : 1 ≤ τ ^ (2 * r + s) := Real.one_le_rpow (by linarith) (by positivity)
    exact triplet_sum_div_le (M₃ * τ ^ (2 * r + s))
      (Real.rpow_nonneg (by linarith [quad_ge_half ha2 τ]) _)
      (Real.rpow_nonneg (by linarith [quad_ge_half ha2 (-τ)]) _) hτ hp0 hp1 hp2 hq0 hq1 hq2
      (by dsimp [M₃]; nlinarith) (by rw [mul_rpow_div_rpow_eq hτ]; ring_nf; rfl)

lemma symmQuad_integrableOn_all {a : ℝ} (ha0 : 0 ≤ a) (ha2 : a ^ 2 ≤ 2)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {γ : ℝ} (hγ : -s < γ) :
    IntegrableOn (fun τ : ℝ ↦ ((1 + τ ^ 2 + a * τ) ^ (-γ / 2) +
      (1 + τ ^ 2 - a * τ) ^ (-γ / 2) - 2) / τ ^ (1 + 2 * s)) (Set.Ioi 0) ∧
    IntegrableOn (fun τ : ℝ ↦ ((1 + τ ^ 2 + a * τ) ^ (-γ / 2) * Real.log (1 + τ ^ 2 + a * τ) +
      (1 + τ ^ 2 - a * τ) ^ (-γ / 2) * Real.log (1 + τ ^ 2 - a * τ)) / τ ^ (1 + 2 * s))
      (Set.Ioi 0) ∧
    IntegrableOn (fun τ : ℝ ↦
      ((1 + τ ^ 2 + a * τ) ^ (-γ / 2) * (Real.log (1 + τ ^ 2 + a * τ)) ^ 2 +
        (1 + τ ^ 2 - a * τ) ^ (-γ / 2) * (Real.log (1 + τ ^ 2 - a * τ)) ^ 2) /
        τ ^ (1 + 2 * s)) (Set.Ioi 0) := by
  obtain ⟨bound, hbd_int, hbd⟩ := symmQuad_kernel_bounds ha0 ha2 hs₀ hs₁ γ γ hγ le_rfl
  exact integrableOn_pair_rpow_log_of_bound (p := fun τ ↦ 1 + τ ^ 2 + a * τ)
    (q := fun τ ↦ 1 + τ ^ 2 - a * τ) (by fun_prop) (by fun_prop) hbd_int
    (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦ hbd γ ⟨le_rfl, le_rfl⟩ τ hτ)

lemma hasDerivAt_symmQuad_pair {a : ℝ} (ha0 : 0 ≤ a) (ha2 : a ^ 2 ≤ 2)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {γ₀ : ℝ} (hγ₀ : -s < γ₀) :
    HasDerivAt (symmQuadInt a s) (symmQuadDeriv a s γ₀) γ₀ ∧
    HasDerivAt (symmQuadDeriv a s) (symmQuadDeriv2 a s γ₀) γ₀ := by
  let a₀ := (γ₀ + (-s)) / 2; let b₀ := γ₀ + 1
  obtain ⟨bound, hbd_int, hbd⟩ := symmQuad_kernel_bounds ha0 ha2 hs₀ hs₁ a₀ b₀
    (by dsimp [a₀]; linarith) (by dsimp [a₀, b₀]; linarith)
  have hall := symmQuad_integrableOn_all ha0 ha2 hs₀ hs₁ hγ₀
  have hmul : ∀ {X B : ℝ}, |X| ≤ B → |(-1 / 2 : ℝ) * X| ≤ B := fun {X B} hX ↦ by
    rw [abs_mul, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]; linarith [abs_nonneg X]
  have hhalf : ∀ γ : ℝ, -1 / 2 * γ = -γ / 2 := fun _ ↦ by ring
  have hkey := hasDerivAt_pair_rpow_log_integral (a₀ := a₀) (b₀ := b₀) (γ₀ := γ₀)
    (p := fun τ ↦ 1 + τ ^ 2 + a * τ) (q := fun τ ↦ 1 + τ ^ 2 - a * τ) (α := -1 / 2) (β := 1)
    (s := s) (by dsimp [a₀]; linarith) (by dsimp [b₀]; linarith) (by fun_prop) (by fun_prop)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun τ _ ↦
      ⟨by linarith [quad_ge_half ha2 τ], by linarith [quad_ge_half ha2 (-τ)]⟩) hbd_int
    (by simpa [hhalf] using hall.1) (by simpa [hhalf] using hall.2.1)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ γ hγ ↦ by
      rw [mul_div_assoc]; exact hmul (by simpa [hhalf] using (hbd γ hγ τ hτ).2.1))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ γ hγ ↦ by
      rw [mul_div_assoc]; exact hmul (by simpa [hhalf] using (hbd γ hγ τ hτ).2.2))
  refine ⟨(hkey.1.congr_of_eventuallyEq (Eventually.of_forall fun γ ↦ by
      dsimp only; rw [symmQuadInt, one_mul]; congr 1; ext τ; simp [hhalf])).congr_deriv
      (by rw [symmQuadDeriv, one_mul]; congr 2; ext τ; simp [hhalf]),
    (hkey.2.congr_of_eventuallyEq (Eventually.of_forall fun γ ↦ by
      dsimp only; rw [symmQuadDeriv, one_mul]; congr 2; ext τ; simp [hhalf])).congr_deriv
      (by rw [symmQuadDeriv2, show (1 : ℝ) * (-1 / 2) ^ 2 = 1 / 4 by norm_num]; congr 2; ext τ
          simp [hhalf])⟩

lemma symmQuadDeriv2_pos {a : ℝ} (ha0 : 0 ≤ a) (ha2 : a ^ 2 ≤ 2)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {γ : ℝ} (hγ : -s < γ) : 0 < symmQuadDeriv2 a s γ :=
  mul_pos (by norm_num) (setIntegral_Ioi_pos (symmQuad_integrableOn_all ha0 ha2 hs₀ hs₁ hγ).2.2
    fun τ hτ ↦ let hp1 : 1 < 1 + τ ^ 2 + a * τ := by nlinarith [mem_Ioi.1 hτ]
      div_pos (add_pos_of_pos_of_nonneg (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hp1) _)
        (sq_pos_of_pos (Real.log_pos hp1)))
        (mul_nonneg (Real.rpow_nonneg (by linarith [quad_ge_half ha2 (-τ)]) _) (sq_nonneg _)))
        (Real.rpow_pos_of_pos hτ _))

private lemma symmQuadDeriv_zero_neg {a : ℝ} (ha0 : 0 ≤ a) (ha2 : a ^ 2 ≤ 2)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) : symmQuadDeriv a s 0 < 0 := by
  have hint_pos := setIntegral_Ioi_pos
    (symmQuad_integrableOn_all ha0 ha2 hs₀ hs₁ (by linarith : -s < 0)).2.1 fun τ (hτ : 0 < τ) ↦ by
    have hp_pos : 0 < 1 + τ ^ 2 + a * τ := by linarith [quad_ge_half ha2 τ]
    have hq_pos : 0 < 1 + τ ^ 2 - a * τ := by linarith [quad_ge_half ha2 (-τ)]
    rw [neg_zero, zero_div, Real.rpow_zero, one_mul, Real.rpow_zero, one_mul,
      ← Real.log_mul hp_pos.ne' hq_pos.ne']
    have hprod : (1 + τ ^ 2 + a * τ) * (1 + τ ^ 2 - a * τ) = 1 + (2 - a ^ 2) * τ ^ 2 + τ ^ 4 := by
      ring
    exact div_pos (Real.log_pos (by rw [hprod]; nlinarith [sq_nonneg τ, pow_pos hτ 4]))
      (Real.rpow_pos_of_pos hτ _)
  rw [symmQuadDeriv]; nlinarith

end SymmQuad

/-! ### Radial $\mathcal{I}^-_N$ characteristic exponent (`cRadial`, `gammaTilde`) -/

section RadialExponent

/-- Radial $\mathcal{I}^-_N$ characteristic exponent $c(\gamma)$. -/
@[expose] def cRadial (N : ℕ) (s γ : ℝ) : ℝ :=
  ∫ τ in Set.Ioi (0 : ℝ), ((1 + τ ^ 2 + (2 / Real.sqrt N) * τ) ^ (-γ / 2) +
    (1 + τ ^ 2 - (2 / Real.sqrt N) * τ) ^ (-γ / 2) - 2) / τ ^ (1 + 2 * s)

theorem cRadial_def (N : ℕ) (s γ : ℝ) : cRadial N s γ = ∫ τ in Set.Ioi (0 : ℝ),
    ((1 + τ ^ 2 + (2 / Real.sqrt N) * τ) ^ (-γ / 2) +
      (1 + τ ^ 2 - (2 / Real.sqrt N) * τ) ^ (-γ / 2) - 2) / τ ^ (1 + 2 * s) := rfl

@[simp] theorem cRadial_zero (N : ℕ) (s : ℝ) : cRadial N s 0 = 0 := by
  rw [cRadial_def]; simp only [neg_zero, zero_div, Real.rpow_zero]; norm_num

/-- First $\gamma$-derivative integral of `cRadial N s`. -/
@[expose] def cRadialDeriv (N : ℕ) (s γ : ℝ) : ℝ := (-1 / 2) * ∫ τ in Set.Ioi (0 : ℝ),
  ((1 + τ ^ 2 + (2 / Real.sqrt N) * τ) ^ (-γ / 2) *
      Real.log (1 + τ ^ 2 + (2 / Real.sqrt N) * τ) +
    (1 + τ ^ 2 - (2 / Real.sqrt N) * τ) ^ (-γ / 2) *
      Real.log (1 + τ ^ 2 - (2 / Real.sqrt N) * τ)) / τ ^ (1 + 2 * s)

theorem cRadialDeriv_def (N : ℕ) (s γ : ℝ) :
    cRadialDeriv N s γ = (-1 / 2) * ∫ τ in Set.Ioi (0 : ℝ),
      ((1 + τ ^ 2 + (2 / Real.sqrt N) * τ) ^ (-γ / 2) *
          Real.log (1 + τ ^ 2 + (2 / Real.sqrt N) * τ) +
        (1 + τ ^ 2 - (2 / Real.sqrt N) * τ) ^ (-γ / 2) *
          Real.log (1 + τ ^ 2 - (2 / Real.sqrt N) * τ)) / τ ^ (1 + 2 * s) := rfl

/-- Second $\gamma$-derivative integral of `cRadial N s`. -/
@[expose] def cRadialDeriv2 (N : ℕ) (s γ : ℝ) : ℝ := (1 / 4) * ∫ τ in Set.Ioi (0 : ℝ),
  ((1 + τ ^ 2 + (2 / Real.sqrt N) * τ) ^ (-γ / 2) *
      (Real.log (1 + τ ^ 2 + (2 / Real.sqrt N) * τ)) ^ 2 +
    (1 + τ ^ 2 - (2 / Real.sqrt N) * τ) ^ (-γ / 2) *
      (Real.log (1 + τ ^ 2 - (2 / Real.sqrt N) * τ)) ^ 2) / τ ^ (1 + 2 * s)

theorem cRadialDeriv2_def (N : ℕ) (s γ : ℝ) :
    cRadialDeriv2 N s γ = (1 / 4) * ∫ τ in Set.Ioi (0 : ℝ),
      ((1 + τ ^ 2 + (2 / Real.sqrt N) * τ) ^ (-γ / 2) *
          (Real.log (1 + τ ^ 2 + (2 / Real.sqrt N) * τ)) ^ 2 +
        (1 + τ ^ 2 - (2 / Real.sqrt N) * τ) ^ (-γ / 2) *
          (Real.log (1 + τ ^ 2 - (2 / Real.sqrt N) * τ)) ^ 2) / τ ^ (1 + 2 * s) := rfl

/-- Unique positive root $\tilde\gamma(N, s)$ of `cRadial N s`. -/
@[expose] def gammaTilde (N : ℕ) (s : ℝ) : ℝ := sInf {γ : ℝ | 0 < γ ∧ 0 ≤ cRadial N s γ}

theorem gammaTilde_def (N : ℕ) (s : ℝ) :
    gammaTilde N s = sInf {γ : ℝ | 0 < γ ∧ 0 ≤ cRadial N s γ} := rfl

private lemma two_div_sqrt_sq_le {N : ℕ} (hN : 2 ≤ N) :
    0 ≤ 2 / Real.sqrt N ∧ (2 / Real.sqrt N) ^ 2 ≤ 2 := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  refine ⟨by positivity, ?_⟩; rw [div_pow, Real.sq_sqrt hNpos.le, div_le_iff₀ hNpos]; linarith

lemma integrableOn_cRadial {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {γ : ℝ} (hγ : -s < γ) :
    IntegrableOn (fun τ : ℝ ↦ ((1 + τ ^ 2 + (2 / Real.sqrt N) * τ) ^ (-γ / 2) +
      (1 + τ ^ 2 - (2 / Real.sqrt N) * τ) ^ (-γ / 2) - 2) / τ ^ (1 + 2 * s)) (Set.Ioi 0) :=
  (symmQuad_integrableOn_all (two_div_sqrt_sq_le hN).1 (two_div_sqrt_sq_le hN).2 hs₀ hs₁ hγ).1

lemma hasDerivAt_cRadial {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {γ₀ : ℝ} (hγ₀ : -s < γ₀) : HasDerivAt (cRadial N s) (cRadialDeriv N s γ₀) γ₀ :=
  (hasDerivAt_symmQuad_pair (two_div_sqrt_sq_le hN).1 (two_div_sqrt_sq_le hN).2 hs₀ hs₁ hγ₀).1

lemma hasDerivAt_cRadialDeriv {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {γ₀ : ℝ} (hγ₀ : -s < γ₀) : HasDerivAt (cRadialDeriv N s) (cRadialDeriv2 N s γ₀) γ₀ :=
  (hasDerivAt_symmQuad_pair (two_div_sqrt_sq_le hN).1 (two_div_sqrt_sq_le hN).2 hs₀ hs₁ hγ₀).2

lemma hasDerivAt_deriv_cRadial {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {γ₀ : ℝ} (hγ₀ : -s < γ₀) : HasDerivAt (deriv (cRadial N s)) (cRadialDeriv2 N s γ₀) γ₀ :=
  (hasDerivAt_cRadialDeriv hN hs₀ hs₁ hγ₀).congr_of_eventuallyEq
    ((isOpen_Ioi.mem_nhds hγ₀ |> eventually_of_mem) fun _ hγ ↦
      (hasDerivAt_cRadial hN hs₀ hs₁ hγ).deriv)

lemma continuousOn_cRadial {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ContinuousOn (cRadial N s) (Set.Ici 0) := fun _ hγ ↦
  (hasDerivAt_cRadial hN hs₀ hs₁ (by linarith [mem_Ici.1 hγ])).continuousAt.continuousWithinAt

lemma cRadialDeriv2_pos {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {γ : ℝ} (hγ : -s < γ) : 0 < cRadialDeriv2 N s γ :=
  symmQuadDeriv2_pos (two_div_sqrt_sq_le hN).1 (two_div_sqrt_sq_le hN).2 hs₀ hs₁ hγ

lemma cRadial_deriv_zero_neg {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    HasDerivAt (cRadial N s) (cRadialDeriv N s 0) 0 ∧ cRadialDeriv N s 0 < 0 :=
  ⟨hasDerivAt_cRadial hN hs₀ hs₁ (by linarith),
    symmQuadDeriv_zero_neg (two_div_sqrt_sq_le hN).1 (two_div_sqrt_sq_le hN).2 hs₀ hs₁⟩

lemma strictConvexOn_cRadial {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    StrictConvexOn ℝ (Set.Ici 0) (cRadial N s) :=
  strictConvexOn_of_hasDerivAt2_pos (U := Ioi (-s)) (convex_Ici 0)
    (fun _ (hγ : 0 ≤ _) ↦ mem_Ioi.2 (by linarith))
    (fun _ hγ ↦ hasDerivAt_cRadial hN hs₀ hs₁ (mem_Ioi.1 hγ))
    (fun _ hγ ↦ hasDerivAt_cRadialDeriv hN hs₀ hs₁ (mem_Ioi.1 hγ))
    (fun _ hγ ↦
      cRadialDeriv2_pos hN hs₀ hs₁ (by rw [interior_Ici] at hγ; linarith [mem_Ioi.1 hγ]))

private lemma symmQuad_sub_two_ge_neg_gamma_mul_sq {a γ τ : ℝ} (ha2 : a ^ 2 ≤ 2) (hγ : 0 ≤ γ) :
    -γ * τ ^ 2 ≤ (1 + τ ^ 2 + a * τ) ^ (-γ / 2) + (1 + τ ^ 2 - a * τ) ^ (-γ / 2) - 2 := by
  have hp : 0 < 1 + τ ^ 2 + a * τ := by linarith [quad_ge_half ha2 τ]
  have hq : 0 < 1 + τ ^ 2 - a * τ := by linarith [quad_ge_half ha2 (-τ)]
  let A := (1 + τ ^ 2 + a * τ) ^ (-γ / 4); let B := (1 + τ ^ 2 - a * τ) ^ (-γ / 4)
  have hA2 : A ^ 2 = (1 + τ ^ 2 + a * τ) ^ (-γ / 2) := by
    dsimp [A]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hp.le]; push_cast; ring_nf
  have hB2 : B ^ 2 = (1 + τ ^ 2 - a * τ) ^ (-γ / 2) := by
    dsimp [B]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hq.le]; push_cast; ring_nf
  have hrpow_ge : (1 + τ ^ 2) ^ (-γ / 2) ≤ A * B := by
    rw [← rpow_sq_mul_half (by positivity : (0 : ℝ) ≤ 1 + τ ^ 2) (-γ / 2),
      show -γ / 2 / 2 = -γ / 4 by ring]
    dsimp [A, B]; rw [← Real.mul_rpow hp.le hq.le]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hp hq) (by nlinarith [sq_nonneg (a * τ)])
      (by linarith)
  have hge := one_add_rpow_neg_ge_one_sub (γ := γ / 2) (t := τ ^ 2) (by linarith) (sq_nonneg τ)
  rw [← hA2, ← hB2, show -(γ / 2) = -γ / 2 by ring] at *; nlinarith [sq_nonneg (A - B)]

lemma tendsto_cRadial_atTop {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    Tendsto (cRadial N s) atTop atTop := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  let a := 1 / (2 * Real.sqrt N); let b := 1 / Real.sqrt N; have ha0 : 0 < a := by positivity
  have hab : a < b := by
    dsimp [a, b]; rw [one_div_lt_one_div (by positivity) (by positivity)]
    linarith [Real.sqrt_pos.2 hNpos]
  let ρ : ℝ := 1 - 3 / (4 * (N : ℝ))
  have hρ0 : 0 < ρ := by dsimp [ρ]; rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith [show 0 < 3 / (4 * (N : ℝ)) by positivity]
  let C₁ : ℝ := ∫ τ in Ioc 0 a, τ ^ (1 - 2 * s); let C₂ : ℝ := ∫ τ in Ioc a b, (τ ^ (1 + 2 * s))⁻¹
  let C₃ : ℝ := ∫ τ in Ioi a, 2 / τ ^ (1 + 2 * s)
  have hint_inv : IntegrableOn (fun τ : ℝ ↦ (τ ^ (1 + 2 * s))⁻¹) (Ioc a b) :=
    (ContinuousOn.integrableOn_Icc (ContinuousOn.inv₀
      (continuousOn_id.rpow_const fun τ hτ ↦ Or.inl (ha0.trans_le hτ.1).ne')
      fun τ hτ ↦ (Real.rpow_pos_of_pos (ha0.trans_le hτ.1) _).ne')).mono_set Ioc_subset_Icc_self
  have hC₂ : 0 < C₂ := setIntegral_Ioc_pos hab hint_inv fun _ hτ ↦
    inv_pos.2 (Real.rpow_pos_of_pos (ha0.trans hτ.1) _)
  have hc1_int : IntegrableOn (fun τ : ℝ ↦ τ ^ (1 - 2 * s)) (Ioc 0 a) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a) (by linarith)).1
  have hc3_int : IntegrableOn (fun τ : ℝ ↦ 2 / τ ^ (1 + 2 * s)) (Ioi a) :=
    IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt (a := -(1 + 2 * s))
      (by linarith) ha0).const_mul 2)
      (fun τ hτ ↦ by rw [div_eq_mul_inv, Real.rpow_neg (ha0.trans hτ).le]) measurableSet_Ioi
  have hlb : ∀ γ : ℝ, 0 ≤ γ → C₂ * ρ ^ (-γ / 2) - C₁ * γ - C₃ ≤ cRadial N s γ := fun γ hγ ↦ by
    let F : ℝ → ℝ := fun τ ↦ ((1 + τ ^ 2 + (2 / Real.sqrt N) * τ) ^ (-γ / 2) +
      (1 + τ ^ 2 - (2 / Real.sqrt N) * τ) ^ (-γ / 2) - 2) / τ ^ (1 + 2 * s)
    have hF_int : IntegrableOn F (Ioi 0) := integrableOn_cRadial hN hs₀ hs₁ (by linarith)
    have hF_split : ∫ τ in Ioi (0 : ℝ), F τ = (∫ τ in Ioc 0 a, F τ) + ∫ τ in Ioi a, F τ := by
      rw [← Ioc_union_Ioi_eq_Ioi ha0.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hF_int.mono_set Ioc_subset_Ioi_self) (hF_int.mono_set (Ioi_subset_Ioi ha0.le))]
    have ⟨_, ha2⟩ := two_div_sqrt_sq_le hN
    have h1_le : -(C₁ * γ) ≤ ∫ τ in Ioc 0 a, F τ := by
      rw [show -(C₁ * γ) = ∫ τ in Ioc 0 a, (-γ) * τ ^ (1 - 2 * s) by
        rw [integral_const_mul]; dsimp [C₁]; ring]
      refine setIntegral_mono_on (hc1_int.const_mul (-γ)) (hF_int.mono_set Ioc_subset_Ioi_self)
        measurableSet_Ioc fun τ hτ ↦ ?_
      calc (-γ) * τ ^ (1 - 2 * s) = (-γ * τ ^ 2) / τ ^ (1 + 2 * s) := by
            rw [← Real.rpow_natCast τ 2, mul_rpow_div_rpow_eq hτ.1]; push_cast; congr 2; ring
        _ ≤ F τ := div_le_div_of_nonneg_right (symmQuad_sub_two_ge_neg_gamma_mul_sq ha2 hγ)
            (Real.rpow_nonneg hτ.1.le _)
    have hG_int : IntegrableOn (fun τ ↦ F τ + 2 / τ ^ (1 + 2 * s)) (Ioi a) :=
      (hF_int.mono_set (Ioi_subset_Ioi ha0.le)).add hc3_int
    have hG_eq : ∀ τ, F τ + 2 / τ ^ (1 + 2 * s) =
        ((1 + τ ^ 2 + (2 / Real.sqrt N) * τ) ^ (-γ / 2) +
          (1 + τ ^ 2 - (2 / Real.sqrt N) * τ) ^ (-γ / 2)) / τ ^ (1 + 2 * s) := fun τ ↦ by
      dsimp [F]; ring
    have hq_mid : ∀ τ ∈ Ioc a b, 1 + τ ^ 2 - (2 / Real.sqrt N) * τ ≤ ρ := fun τ hτ ↦ by
      have hsq : 1 + τ ^ 2 - (2 / Real.sqrt N) * τ = (τ - 1 / Real.sqrt N) ^ 2 + (1 - 1 / N) := by
        have : (Real.sqrt N)⁻¹ ^ 2 = 1 / (N : ℝ) := by rw [inv_pow, Real.sq_sqrt hNpos.le, one_div]
        ring_nf; rw [this]; ring
      have hdiff : |τ - 1 / Real.sqrt N| ≤ 1 / (2 * Real.sqrt N) := abs_le.2
        ⟨by have := hτ.1; dsimp [a] at this
            linarith [show 1 / (2 * Real.sqrt N) = 1 / Real.sqrt N - 1 / (2 * Real.sqrt N) by ring],
          by have := hτ.2; dsimp [b] at this; linarith [ha0]⟩
      have hsq_le : (τ - 1 / Real.sqrt N) ^ 2 ≤ 1 / (4 * (N : ℝ)) := by
        rw [← sq_abs (τ - 1 / Real.sqrt N)]
        exact (pow_le_pow_left₀ (abs_nonneg _) hdiff 2).trans_eq
          (by rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hNpos.le]; norm_num)
      have : 1 - 1 / (N : ℝ) + 1 / (4 * (N : ℝ)) = ρ := by dsimp [ρ]; field_simp; ring
      linarith
    have h2_le : C₂ * ρ ^ (-γ / 2) ≤ (∫ τ in Ioi a, F τ) + C₃ := by
      rw [← integral_add (hF_int.mono_set (Ioi_subset_Ioi ha0.le)) hc3_int]
      refine (setIntegral_mono_on (hint_inv.const_mul (ρ ^ (-γ / 2)))
        (hG_int.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun τ hτ ↦ by
          change ρ ^ (-γ / 2) * (τ ^ (1 + 2 * s))⁻¹ ≤ F τ + 2 / τ ^ (1 + 2 * s)
          rw [hG_eq, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_of_le
            (Real.rpow_nonneg (by linarith [quad_ge_half ha2 τ]) _)
            (Real.rpow_le_rpow_of_nonpos (z := -γ / 2)
              (by linarith [quad_ge_half ha2 (-τ)]) (hq_mid τ hτ) (by linarith)))
            (inv_nonneg.2 (Real.rpow_nonneg (ha0.trans hτ.1).le _))).trans'
          (by rw [integral_const_mul]; dsimp [C₂]; rw [mul_comm]) |>.trans
        (setIntegral_mono_set hG_int (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦ by
          change 0 ≤ F τ + 2 / τ ^ (1 + 2 * s); rw [hG_eq]; exact div_nonneg (add_nonneg
            (Real.rpow_nonneg (by linarith [quad_ge_half ha2 τ]) _)
            (Real.rpow_nonneg (by linarith [quad_ge_half ha2 (-τ)]) _))
            (Real.rpow_nonneg (ha0.trans hτ).le _)) (Eventually.of_forall Ioc_subset_Ioi_self))
    rw [cRadial_def]; change _ ≤ ∫ τ in Ioi 0, F τ; linarith
  let L := Real.log ρ⁻¹; have hL : 0 < L := Real.log_pos ((one_lt_inv₀ hρ0).2 hρ1)
  let A : ℝ := C₂ * L ^ 2 / 8; have hA : 0 < A := by positivity
  have hC1_nn : 0 ≤ C₁ := setIntegral_nonneg measurableSet_Ioc
    fun τ (hτ : τ ∈ Ioc 0 a) ↦ Real.rpow_nonneg hτ.1.le (1 - 2 * s)
  rw [tendsto_atTop_atTop]; intro M
  refine ⟨max 0 (2 * C₁ / A + 2 * max (M + C₃) 0 / A + 2), fun γ hγ ↦ ?_⟩
  have hγ0 : 0 ≤ γ := (le_max_left _ _).trans hγ
  have hγ1 : 2 * C₁ / A + 2 * max (M + C₃) 0 / A + 2 ≤ γ := (le_max_right _ _).trans hγ
  have hexp : 1 + (γ / 2 * L) + (γ / 2 * L) ^ 2 / 2 ≤ ρ ^ (-γ / 2) := by
    rw [show ρ ^ (-γ / 2) = Real.exp (γ / 2 * L) by
      rw [show ρ ^ (-γ / 2) = (ρ⁻¹) ^ (γ / 2) by
        rw [Real.inv_rpow hρ0.le, ← Real.rpow_neg hρ0.le, neg_div],
        Real.rpow_def_of_pos (inv_pos.2 hρ0), mul_comm]]
    simpa [Finset.sum_range_succ, Nat.factorial] using
      Real.sum_le_exp_of_nonneg (mul_nonneg (by linarith : 0 ≤ γ / 2) hL.le) 3
  have hquad : A * γ ^ 2 ≤ C₂ * ρ ^ (-γ / 2) := by
    rw [show A * γ ^ 2 = C₂ * ((γ / 2 * L) ^ 2 / 2) by dsimp [A]; ring]
    exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (by linarith : 0 ≤ γ / 2) hL.le])
      hC₂.le
  have hAγ : 2 * C₁ ≤ A * γ := by
    have : 0 ≤ A * (2 * max (M + C₃) 0 / A + 2) := by positivity
    nlinarith [mul_div_cancel₀ (2 * C₁) hA.ne']
  have hMγ : 2 * (M + C₃) ≤ A * γ := by
    have : 0 ≤ A * (2 * C₁ / A + 2) := by positivity
    nlinarith [mul_div_cancel₀ (2 * max (M + C₃) 0) hA.ne', le_max_left (M + C₃) 0]
  have : 0 ≤ 2 * C₁ / A + 2 * max (M + C₃) 0 / A := by positivity
  nlinarith [hlb γ hγ0]

/-- Existence, uniqueness, and sign characterization of $\tilde\gamma(N, s) > 0$. -/
lemma gammaTilde_spec {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    0 < gammaTilde N s ∧ cRadial N s (gammaTilde N s) = 0 ∧
      (∀ γ ∈ Set.Ioo 0 (gammaTilde N s), cRadial N s γ < 0) ∧
      (∀ γ, gammaTilde N s < γ → 0 < cRadial N s γ) := by
  have hconv := strictConvexOn_cRadial hN hs₀ hs₁
  obtain ⟨hd, hdneg⟩ := cRadial_deriv_zero_neg hN hs₀ hs₁
  obtain ⟨γ₁, hγ₁_mem, hγ₁_neg⟩ :=
    exists_neg_of_hasDerivAt_neg (cRadial_zero N s) zero_lt_one hd hdneg
  obtain ⟨R, hR⟩ := tendsto_atTop_atTop.1 (tendsto_cRadial_atTop hN hs₀ hs₁) 1
  obtain ⟨r, hrS, hr0, hfr⟩ := exists_root_of_strictConvexOn (convex_Ici 0) (mem_Ici.2 le_rfl)
    hconv (continuousOn_cRadial hN hs₀ hs₁) (cRadial_zero N s) hγ₁_mem.1.le hγ₁_mem.1 hγ₁_neg
    (zero_le_one.trans (le_max_right R 1)) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    (by linarith [hR (max R 1) (le_max_left _ _)])
  obtain ⟨hlt, hgt, hsInf⟩ := strictConvexOn_zero_root_unique (convex_Ici 0) (mem_Ici.2 le_rfl)
    hconv (cRadial_zero N s) hrS hr0 hfr
  rw [show {γ : ℝ | γ ∈ Set.Ici 0 ∧ 0 < γ ∧ 0 ≤ cRadial N s γ} =
      {γ : ℝ | 0 < γ ∧ 0 ≤ cRadial N s γ} by
    ext γ; simp only [mem_ofPred_eq, mem_Ici]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1.le, h⟩⟩,
    ← gammaTilde_def] at hsInf; subst hsInf
  exact ⟨hr0, hfr, hlt, fun γ hγ ↦ hgt γ (mem_Ici.2 (hr0.trans hγ).le) hγ⟩

/-- Radial integral evaluation of `t ↦ t ^ (-γ / 2)` at `θ = 1 / √N` in terms of `cRadial`. -/
lemma radialIntegral_rpow_eq_cRadial {N : ℕ} (hN : 2 ≤ N) {s r : ℝ} (hr : 0 < r) (γ : ℝ) :
    fracConst s * r ^ (-2 * s) * ∫ τ in Set.Ioi (0 : ℝ),
        ((r ^ 2 * (1 + τ ^ 2 + 2 * τ * (1 / Real.sqrt N))) ^ (-γ / 2) +
          (r ^ 2 * (1 + τ ^ 2 - 2 * τ * (1 / Real.sqrt N))) ^ (-γ / 2) -
          2 * (r ^ 2) ^ (-γ / 2)) / τ ^ (1 + 2 * s) =
      fracConst s * cRadial N s γ * r ^ (-γ - 2 * s) := by
  have hθ : |1 / Real.sqrt N| ≤ 1 := by
    have ha := a_le_three_halves (two_div_sqrt_sq_le hN).1 (two_div_sqrt_sq_le hN).2
    rw [abs_of_pos (by positivity)]; linarith [show 1 / Real.sqrt N = (2 / Real.sqrt N) / 2 by ring]
  have heq : (∫ τ in Set.Ioi (0 : ℝ), ((1 + τ ^ 2 + 2 * τ * (1 / Real.sqrt N)) ^ (-γ / 2) +
        (1 + τ ^ 2 - 2 * τ * (1 / Real.sqrt N)) ^ (-γ / 2) - 2) / τ ^ (1 + 2 * s)) =
      cRadial N s γ := by rw [cRadial_def]; congr 1; ext τ; ring_nf
  rw [radialParamIntegral_rpow (s := s) (p := -γ) hr hθ, heq]; ring

/-- Directional fractional operator on `y ↦ ‖y‖ ^ (-γ)` for a unit vector with
`∣⟪x, ξ⟫_ℝ∣ = ‖x‖ / √N`. -/
lemma dirFracOp_norm_rpow_eq_cRadial {N : ℕ} (_hN : 2 ≤ N) (s γ : ℝ)
    {x ξ : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) (hξ : ‖ξ‖ = 1)
    (hinner : |⟪x, ξ⟫_ℝ| = ‖x‖ / Real.sqrt N) :
    dirFracOp s ξ (fun y ↦ ‖y‖ ^ (-γ)) x = fracConst s * cRadial N s γ * ‖x‖ ^ (-γ - 2 * s) := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hθ : ⟪x, ξ⟫_ℝ / ‖x‖ = 1 / Real.sqrt N ∨ ⟪x, ξ⟫_ℝ / ‖x‖ = -(1 / Real.sqrt N) := by
    rcases abs_cases ⟪x, ξ⟫_ℝ with ⟨h, _⟩ | ⟨h, _⟩
    · left; rw [← h, hinner]; field_simp [hxn.ne']
    · right; rw [show ⟪x, ξ⟫_ℝ = -(‖x‖ / Real.sqrt N) by linarith]; field_simp [hxn.ne']
  rw [dirFracOp_norm_rpow_eq_integral s (-γ) hx hξ,
    show (∫ t in Set.Ioi (0 : ℝ), ((1 + t ^ 2 + 2 * t * (⟪x, ξ⟫_ℝ / ‖x‖)) ^ (-γ / 2) +
        (1 + t ^ 2 - 2 * t * (⟪x, ξ⟫_ℝ / ‖x‖)) ^ (-γ / 2) - 2) / t ^ (1 + 2 * s)) =
      cRadial N s γ by
        rw [cRadial_def]; congr 1; ext t; rcases hθ with h1 | h1 <;> rw [h1] <;> ring_nf]
  ring

end RadialExponent

end Papers.arxiv_2501_08657

end
