module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayanho Biswas, Soumitro Banerjee, Viktor
   Avrutin, Iryna Sushko, "Doubling bifurcations of invariant closed curves in 3D maps",
   arXiv:2509.12943 (v1), https://arxiv.org/abs/2509.12943v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12943.EvenPeriod.CircleModel
public import Papers.arxiv_2509_12943.InvariantCurves.DoublingStripManifold

import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Instances.Matrix

/-!
# Line-Bundle Monodromy Obstruction and Möbius Sharpness for Even-Period Cycles

Formalization of the sharp topological pre-bifurcation obstruction underlying Section 3.3 on the
shared `DoublingLineBundle` carrier from `InvariantCurves.DoublingStripManifold`:

1. **Cylindrical positivity (`even_period_cylindrical_pos_monodromy`,
   `even_period_cylindrical_monodromy_ne_neg_one`)**: for any cylindrical rank-1 doubling line
   bundle (`IsCylindricalDoubling c`), any continuous invertible-fiber bundle map `F` covering a
   base map `g : Sphere1 → Sphere1`, and any even period `p` with `(g^[p]) u₀ = u₀`, the `p`-step
   fiber monodromy multiplier `lineBundleIterateMult F p u₀` is strictly positive (so `-1`
   flip-doubling is obstructed).
2. **Möbius sharpness (`mobiusShiftBundleMap`, `even_period_mobius_neg_monodromy`)**: over the
   non-orientable Möbius bundle `orthogonalCircleMobiusCocycle 1`, for every even `p ≥ 2` there is
   an explicit continuous bundle map `mobiusShiftBundleMap p` covering `circleRatShift 1 p` (where
   every point has minimal period `p`) whose `p`-step fiber monodromy multiplier equals `-1` at
   every point of `Sphere1`.

## Main declarations

* `IsLineBundleMap`, `isLineBundleMap_def`, `isLineBundleMap_iff`.
* `lineBundleIterateMult`, `lineBundleIterateMult_def`.
* `even_period_cylindrical_pos_monodromy`, `even_period_cylindrical_monodromy_ne_neg_one`.
* `circleRatShift`, `circleRatShift_def`, `circleRatShift_apply`, `continuous_circleRatShift`,
  `circleRatShift_minimalPeriod`.
* `mobiusShiftBundleMap`, `mobiusShiftBundleMap_def`, `even_period_mobius_neg_monodromy`.

## Source correspondence

- Specification: `main.tex`, Section 3.3 (`lines 372–385`).
-/

public section

namespace Papers.arxiv_2509_12943

open AlgebraicTopology Bundle Dynamics Function Matrix Metric Set Topology

/-- Predicate that `F` is a continuous invertible-fiber linear bundle map covering `g`. -/
def IsLineBundleMap {c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ}
    (hc : IsTopOrthogonalCocycle circleTwoCover c)
    (F : DoublingLineBundle c hc → DoublingLineBundle c hc) (g : Sphere1 → Sphere1) : Prop :=
  Continuous F ∧ (∀ p, (F p).proj = g p.proj) ∧
    ∀ u : Sphere1, ∃ a : ℝ, a ≠ 0 ∧ ∀ y : ℝ, F ⟨u, y⟩ = ⟨g u, a * y⟩

/-- Definitional unfolding of `IsLineBundleMap`. -/
lemma isLineBundleMap_def {c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ}
    (hc : IsTopOrthogonalCocycle circleTwoCover c)
    (F : DoublingLineBundle c hc → DoublingLineBundle c hc) (g : Sphere1 → Sphere1) :
    IsLineBundleMap hc F g = (Continuous F ∧ (∀ p, (F p).proj = g p.proj) ∧
      ∀ u : Sphere1, ∃ a : ℝ, a ≠ 0 ∧ ∀ y : ℝ, F ⟨u, y⟩ = ⟨g u, a * y⟩) := by rfl

/-- Characterization of `IsLineBundleMap`. -/
@[simp, grind =] lemma isLineBundleMap_iff
    {c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ}
    (hc : IsTopOrthogonalCocycle circleTwoCover c)
    (F : DoublingLineBundle c hc → DoublingLineBundle c hc) (g : Sphere1 → Sphere1) :
    IsLineBundleMap hc F g ↔ Continuous F ∧ (∀ p, (F p).proj = g p.proj) ∧
      ∀ u : Sphere1, ∃ a : ℝ, a ≠ 0 ∧ ∀ y : ℝ, F ⟨u, y⟩ = ⟨g u, a * y⟩ := by rfl

/-- Intrinsic `p`-step fiber monodromy multiplier of `F` at `u₀ : Sphere1`. -/
noncomputable def lineBundleIterateMult
    {c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ}
    {hc : IsTopOrthogonalCocycle circleTwoCover c}
    (F : DoublingLineBundle c hc → DoublingLineBundle c hc) (p : ℕ) (u₀ : Sphere1) : ℝ :=
  lineBundleCoord ((F^[p]) ⟨u₀, (1 : ℝ)⟩)

/-- Definitional unfolding of `lineBundleIterateMult`. -/
lemma lineBundleIterateMult_def
    {c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ}
    {hc : IsTopOrthogonalCocycle circleTwoCover c}
    (F : DoublingLineBundle c hc → DoublingLineBundle c hc) (p : ℕ) (u₀ : Sphere1) :
    lineBundleIterateMult F p u₀ = ((F^[p]) ⟨u₀, (1 : ℝ)⟩).2 := by rfl

private lemma orth1_entry_sq (g : Matrix.orthogonalGroup (Fin 1) ℝ) : g.1 0 0 ^ 2 = 1 := by
  rcases orthogonalGroup_det_eq_one_or_neg_one g with hd | hd <;>
    rw [Matrix.det_fin_one] at hd <;> rw [hd] <;> norm_num

/-- **Sharp repaired pre-bifurcation obstruction**: on any cylindrical doubling line bundle, every
continuous invertible-fiber linear bundle map has strictly positive `p`-step monodromy multiplier
at every even-period point `(g^[p]) u₀ = u₀`. -/
theorem even_period_cylindrical_pos_monodromy
    {c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ}
    (hc : IsTopOrthogonalCocycle circleTwoCover c) (hcyl : IsCylindricalDoubling c)
    {F : DoublingLineBundle c hc → DoublingLineBundle c hc} {g : Sphere1 → Sphere1}
    (hF : IsLineBundleMap hc F g) {p : ℕ} (hp : Even p) {u₀ : Sphere1} (hfix : (g^[p]) u₀ = u₀) :
    0 < lineBundleIterateMult F p u₀ := by
  obtain ⟨Φ, η, hη_sq, hΦ_eval⟩ := exists_cylindricalLineTrivialization hc hcyl
  let F' : Sphere1 × ℝ → Sphere1 × ℝ := Φ ∘ F ∘ Φ.symm
  let μ : Sphere1 → ℝ := fun u ↦ (F' (u, 1)).2
  have hμ_cont : Continuous μ := continuous_snd.comp
    ((Φ.continuous.comp (hF.1.comp Φ.symm.continuous)).comp
      (continuous_id.prodMk continuous_const))
  have hη_ne : ∀ x : Sphere1, η x ≠ 0 := fun x h ↦ by
    have := hη_sq x; rw [h] at this; norm_num at this
  have hΦ_symm : ∀ (u : Sphere1) (t : ℝ), Φ.symm (u, t) = ⟨u, η u * t⟩ := fun u t ↦ by
    apply Φ.injective; rw [Φ.apply_symm_apply, hΦ_eval]
    exact Prod.ext rfl (by dsimp only; rw [← mul_assoc, ← sq, hη_sq u, one_mul])
  have hμ_eq : ∀ (u : Sphere1) {a : ℝ}, (∀ y : ℝ, F ⟨u, y⟩ = ⟨g u, a * y⟩) →
      μ u = η (g u) * (a * η u) := fun u {a} ha ↦ by
    dsimp only [μ, F']; rw [Function.comp_apply, Function.comp_apply, hΦ_symm u 1, mul_one,
      ha (η u), hΦ_eval (g u) (a * η u)]
  have hF'_formula : ∀ (u : Sphere1) (t : ℝ), F' (u, t) = (g u, μ u * t) := fun u t ↦ by
    obtain ⟨a, _, ha⟩ := hF.2.2 u
    dsimp only [F']; rw [Function.comp_apply, Function.comp_apply, hΦ_symm u t, ha (η u * t),
      hΦ_eval (g u) (a * (η u * t)), hμ_eq u ha]; exact Prod.ext rfl (by ring)
  have hμ_ne : ∀ u : Sphere1, μ u ≠ 0 := fun u ↦ by
    obtain ⟨a, ha_ne, ha⟩ := hF.2.2 u; rw [hμ_eq u ha]
    exact mul_ne_zero (hη_ne (g u)) (mul_ne_zero ha_ne (hη_ne u))
  have hF'_iter : ∀ (k : ℕ) (u : Sphere1) (t : ℝ),
      (F'^[k]) (u, t) = ((g^[k]) u, (∏ j ∈ Finset.range k, μ ((g^[j]) u)) * t) := fun k u t ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_apply' F' k, ih, hF'_formula, Finset.prod_range_succ,
        ← iterate_succ_apply' g k]
      exact Prod.ext rfl (by ring)
  have hΦ_iter : ∀ k : ℕ, Φ ((F^[k]) ⟨u₀, (1 : ℝ)⟩) = (F'^[k]) (Φ ⟨u₀, (1 : ℝ)⟩) := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply' F k, iterate_succ_apply' F' k, ← ih]
      dsimp only [F']; rw [Function.comp_apply, Function.comp_apply, Φ.symm_apply_apply]
  have hproj_p : ((F^[p]) ⟨u₀, (1 : ℝ)⟩).proj = u₀ := by
    have hpj : ∀ k : ℕ, ((F^[k]) ⟨u₀, (1 : ℝ)⟩).proj = (g^[k]) u₀ := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [iterate_succ_apply' F k, hF.2.1, ih, ← iterate_succ_apply' g k]
    exact (hpj p).trans hfix
  have hmult_eq : lineBundleIterateMult F p u₀ = ∏ j ∈ Finset.range p, μ ((g^[j]) u₀) := by
    have hp_eq : (F^[p]) ⟨u₀, (1 : ℝ)⟩ = ⟨u₀, lineBundleIterateMult F p u₀⟩ := by
      cases hfp : (F^[p]) ⟨u₀, (1 : ℝ)⟩ with | mk u y =>
      have hu : u = u₀ := by simpa [hfp] using hproj_p
      subst hu; rw [lineBundleIterateMult_def, hfp]
    have hev := hΦ_iter p
    rw [hp_eq, hΦ_eval u₀ (1 : ℝ), mul_one, hΦ_eval u₀ (lineBundleIterateMult F p u₀),
      hF'_iter p u₀ (η u₀)] at hev
    exact mul_left_cancel₀ (hη_ne u₀) (by linarith [congrArg Prod.snd hev])
  have _ : ConnectedSpace Sphere1 :=
    unitAddCircleEquivSphere2.surjective.connectedSpace unitAddCircleEquivSphere2.continuous
  have hsign : (∀ u : Sphere1, 0 < μ u) ∨ (∀ u : Sphere1, μ u < 0) := by
    by_contra hnot; rw [not_or, not_forall, not_forall] at hnot
    obtain ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩ := hnot
    obtain ⟨u, _, hu_pos, hu_neg⟩ :=
      (isPreconnected_univ : IsPreconnected (Set.univ : Set Sphere1))
        {u : Sphere1 | 0 < μ u} {u : Sphere1 | μ u < 0}
        (isOpen_lt continuous_const hμ_cont) (isOpen_lt hμ_cont continuous_const)
        (fun u _ ↦ lt_or_gt_of_ne (hμ_ne u).symm)
        ⟨u₂, trivial, lt_of_le_of_ne (not_lt.mp hu₂) (hμ_ne u₂).symm⟩
        ⟨u₁, trivial, lt_of_le_of_ne (not_lt.mp hu₁) (hμ_ne u₁)⟩
    exact absurd ((Set.mem_ofPred_eq.mp hu_pos).trans (Set.mem_ofPred_eq.mp hu_neg)) (lt_irrefl 0)
  rw [hmult_eq]; rcases hsign with hpos | hneg
  · exact Finset.prod_pos fun j _ ↦ hpos _
  · have hpos_prod : 0 < ∏ j ∈ Finset.range p, (-μ ((g^[j]) u₀)) :=
      Finset.prod_pos fun j _ ↦ neg_pos.mpr (hneg _)
    have heq_prod : ∏ j ∈ Finset.range p, μ ((g^[j]) u₀) =
        (-1 : ℝ) ^ p * ∏ j ∈ Finset.range p, (-μ ((g^[j]) u₀)) := calc
      _ = ∏ j ∈ Finset.range p, ((-1 : ℝ) * (-μ ((g^[j]) u₀))) :=
          Finset.prod_congr rfl fun j _ ↦ by ring
      _ = (∏ _j ∈ Finset.range p, (-1 : ℝ)) * ∏ j ∈ Finset.range p, (-μ ((g^[j]) u₀)) :=
          Finset.prod_mul_distrib
      _ = (-1 : ℝ) ^ p * ∏ j ∈ Finset.range p, (-μ ((g^[j]) u₀)) := by
          rw [Finset.prod_const, Finset.card_range]
    rw [heq_prod, hp.neg_one_pow, one_mul]; exact hpos_prod

/-- Corollary of `even_period_cylindrical_pos_monodromy`: the `p`-step monodromy multiplier on a
cylindrical doubling line bundle at an even-period point is neither `-1` nor negative. -/
theorem even_period_cylindrical_monodromy_ne_neg_one
    {c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ}
    (hc : IsTopOrthogonalCocycle circleTwoCover c) (hcyl : IsCylindricalDoubling c)
    {F : DoublingLineBundle c hc → DoublingLineBundle c hc} {g : Sphere1 → Sphere1}
    (hF : IsLineBundleMap hc F g) {p : ℕ} (hp : Even p) {u₀ : Sphere1} (hfix : (g^[p]) u₀ = u₀) :
    lineBundleIterateMult F p u₀ ≠ -1 ∧ ¬ lineBundleIterateMult F p u₀ < 0 :=
  have hpos := even_period_cylindrical_pos_monodromy hc hcyl hF hp hfix
  ⟨by linarith, not_lt.mpr hpos.le⟩

/-- Rational rotation on `Sphere1` by angle `2π * (k / p)`. -/
noncomputable def circleRatShift (k : ℤ) (p : ℕ) (u : Sphere1) : Sphere1 :=
  unitAddCircleEquivSphere2 (unitAddCircleEquivSphere2.symm u + ↑((k : ℝ) / p))

/-- Definitional unfolding of `circleRatShift`. -/
lemma circleRatShift_def (k : ℤ) (p : ℕ) (u : Sphere1) :
    circleRatShift k p u =
      unitAddCircleEquivSphere2 (unitAddCircleEquivSphere2.symm u + ↑((k : ℝ) / p)) := by rfl

/-- Evaluation of `circleRatShift` on angular representatives. -/
@[simp, grind =] lemma circleRatShift_apply (k : ℤ) (p : ℕ) (t : ℝ) :
    circleRatShift k p (unitAddCircleEquivSphere2 (t : UnitAddCircle)) =
      unitAddCircleEquivSphere2 ((t + (k : ℝ) / p : ℝ) : UnitAddCircle) := by
  rw [circleRatShift_def, unitAddCircleEquivSphere2.symm_apply_apply, AddCircle.coe_add]

/-- `circleRatShift k p` is continuous on `Sphere1`. -/
theorem continuous_circleRatShift (k : ℤ) (p : ℕ) : Continuous (circleRatShift k p) := by
  rw [show circleRatShift k p = fun u ↦
    unitAddCircleEquivSphere2 (unitAddCircleEquivSphere2.symm u + ↑((k : ℝ) / p)) from
      funext (circleRatShift_def k p)]
  exact unitAddCircleEquivSphere2.continuous.comp
    (unitAddCircleEquivSphere2.symm.continuous.add continuous_const)

private lemma circleRatShift_one_iterate (p n : ℕ) (u : Sphere1) :
    (circleRatShift 1 p)^[n] u =
      unitAddCircleEquivSphere2 (unitAddCircleEquivSphere2.symm u + ↑((n : ℝ) / p)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, circleRatShift_def, unitAddCircleEquivSphere2.symm_apply_apply,
      add_assoc, ← AddCircle.coe_add]; congr 2; push_cast; ring

/-- For `2 ≤ p`, every point `u : Sphere1` has minimal period `p` under `circleRatShift 1 p`. -/
theorem circleRatShift_minimalPeriod {p : ℕ} (hp : 2 ≤ p) (u : Sphere1) :
    minimalPeriod (circleRatShift 1 p) u = p := by
  have hp_pos : 0 < p := by omega
  have hper : IsPeriodicPt (circleRatShift 1 p) p u := by
    rw [IsPeriodicPt, IsFixedPt, circleRatShift_one_iterate,
      div_self (by positivity : (p : ℝ) ≠ 0), AddCircle.coe_period, add_zero,
      unitAddCircleEquivSphere2.apply_symm_apply]
  refine (hper.minimalPeriod_le hp_pos).antisymm (not_lt.mp fun hlt ↦ ?_)
  have hm_pos := hper.minimalPeriod_pos hp_pos
  have hm_fix := isPeriodicPt_minimalPeriod (circleRatShift 1 p) u
  rw [IsPeriodicPt, IsFixedPt, circleRatShift_one_iterate] at hm_fix
  have heq := congrArg unitAddCircleEquivSphere2.symm hm_fix
  rw [unitAddCircleEquivSphere2.symm_apply_apply, add_eq_left] at heq
  exact coe_unitAddCircle_ne_zero_of_Ioo (by positivity)
    ((div_lt_one (by positivity)).mpr (by exact_mod_cast hlt)) heq

/-- Circle embedding $t \mapsto e^{2\pi i t}$ from `ℝ` to `Sphere1`. -/
noncomputable def circlePt (t : ℝ) : Sphere1 :=
  unitAddCircleEquivSphere2 (t : UnitAddCircle)

private lemma circlePt_coord0 (t : ℝ) : (circlePt t).1 0 = Real.cos (2 * Real.pi * t) := by
  simp [circlePt, unitAddCircleEquivSphere2_coe]

private lemma circlePt_coord1 (t : ℝ) : (circlePt t).1 1 = Real.sin (2 * Real.pi * t) := by
  simp [circlePt, unitAddCircleEquivSphere2_coe]

private lemma circlePt_add_int (t : ℝ) (k : ℤ) : circlePt (t + k) = circlePt t := by
  rw [circlePt, AddCircle.coe_add, ← add_zero (t : UnitAddCircle), add_assoc, zero_add]
  congr 1; rw [add_eq_left, AddCircle.coe_eq_zero_iff]; exact ⟨k, by simp [zsmul_eq_mul]⟩

private lemma circlePt_eq_iff (t₁ t₂ : ℝ) : circlePt t₁ = circlePt t₂ ↔ ∃ k : ℤ, t₁ = t₂ + k := by
  rw [circlePt, circlePt, unitAddCircleEquivSphere2.injective.eq_iff, ← sub_eq_zero,
    ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  exact ⟨fun ⟨k, hk⟩ ↦
      ⟨k, by linarith [show (k : ℤ) • (1 : ℝ) = (k : ℝ) by simp [zsmul_eq_mul]]⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, by rw [hk]; simp [zsmul_eq_mul]⟩⟩

private noncomputable def posSign (x : ℝ) : ℝ := if 0 < x then 1 else -1

private lemma posSign_sq (x : ℝ) : posSign x ^ 2 = 1 := by
  dsimp only [posSign]; split_ifs <;> norm_num

private lemma posSign_neg {x : ℝ} (hx : x ≠ 0) : posSign (-x) = -posSign x := by
  rcases lt_or_gt_of_ne hx with h | h
  · simp [posSign, show 0 < -x by linarith, show ¬ 0 < x by linarith]
  · simp [posSign, h, show ¬ 0 < -x by linarith]

private lemma posSign_eventually_const {α : Type*} [TopologicalSpace α] {a₀ : α} {f : α → ℝ}
    (hf : ContinuousAt f a₀) (hf0 : f a₀ ≠ 0) : ∀ᶠ a in 𝓝 a₀, posSign (f a) = posSign (f a₀) := by
  rcases lt_or_gt_of_ne hf0 with h | h
  · exact (hf.eventually (gt_mem_nhds h)).mono fun a ha ↦ by
      simp [posSign, not_lt.mpr ha.le, not_lt.mpr h.le]
  · exact (hf.eventually (lt_mem_nhds h)).mono fun a ha ↦ by simp [posSign, ha, h]

/-- Chart-wise sign `±1` for trivializing the Möbius double cover on `circleTwoCover i`. -/
noncomputable def mobiusChartSign (i : Fin 2) (t : ℝ) : ℝ :=
  if i = 0 then posSign (Real.cos (Real.pi * (t - 1 / 4)))
  else posSign (-Real.cos (Real.pi * (t - 3 / 4)))

private lemma mobiusChartSign_sq (i : Fin 2) (t : ℝ) : mobiusChartSign i t ^ 2 = 1 := by
  dsimp only [mobiusChartSign]; split_ifs <;> exact posSign_sq _

private lemma sin_two_pi_eq_cos_sq_quarter (t : ℝ) :
    Real.sin (2 * Real.pi * t) = 2 * Real.cos (Real.pi * (t - 1 / 4)) ^ 2 - 1 := by
  have h1 := Real.cos_two_mul (Real.pi * (t - 1 / 4))
  rw [show 2 * (Real.pi * (t - 1 / 4)) = 2 * Real.pi * t - Real.pi / 2 by ring,
    Real.cos_sub_pi_div_two] at h1; linarith

private lemma sin_two_pi_eq_one_sub_cos_sq_three_quarter (t : ℝ) :
    Real.sin (2 * Real.pi * t) = 1 - 2 * Real.cos (Real.pi * (t - 3 / 4)) ^ 2 := by
  have h1 := Real.cos_two_mul (Real.pi * (t - 3 / 4))
  rw [show 2 * (Real.pi * (t - 3 / 4)) = (2 * Real.pi * t - Real.pi / 2) - Real.pi by ring,
    Real.cos_sub_pi, Real.cos_sub_pi_div_two] at h1; linarith

private lemma cos_two_pi_eq_prod_quarter (t : ℝ) :
    Real.cos (2 * Real.pi * t) =
      -2 * Real.cos (Real.pi * (t - 1 / 4)) * Real.cos (Real.pi * (t - 3 / 4)) := by
  have ha : Real.cos (Real.pi * (t - 1 / 4)) = -Real.sin (Real.pi * (t - 3 / 4)) := by
    rw [show Real.pi * (t - 1 / 4) = Real.pi * (t - 3 / 4) + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two]
  have hs := Real.sin_two_mul (Real.pi * (t - 3 / 4))
  rw [show 2 * (Real.pi * (t - 3 / 4)) = (2 * Real.pi * t - Real.pi / 2) - Real.pi by ring,
    Real.sin_sub_pi, Real.sin_sub_pi_div_two] at hs
  rw [ha]; linarith

private lemma mobiusChartSign_cos_ne_zero {i : Fin 2} {t : ℝ}
    (ht : circlePt t ∈ circleTwoCover i) :
    (i = 0 → Real.cos (Real.pi * (t - 1 / 4)) ≠ 0) ∧
      (i = 1 → Real.cos (Real.pi * (t - 3 / 4)) ≠ 0) := by
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · refine ⟨fun _ h ↦ ?_, fun h ↦ absurd h (by decide)⟩
    rw [mem_circleTwoCover_zero, circlePt_coord1, sin_two_pi_eq_cos_sq_quarter, h] at ht
    norm_num at ht
  · refine ⟨fun h ↦ absurd h (by decide), fun _ h ↦ ?_⟩
    rw [mem_circleTwoCover_one, circlePt_coord1,
      sin_two_pi_eq_one_sub_cos_sq_three_quarter, h] at ht
    norm_num at ht

private lemma mobiusChartSign_add_one {i : Fin 2} {t : ℝ} (ht : circlePt t ∈ circleTwoCover i) :
    mobiusChartSign i (t + 1) = -mobiusChartSign i t := by
  have hne := mobiusChartSign_cos_ne_zero ht
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · simp only [mobiusChartSign, ↓reduceIte,
      show Real.pi * (t + 1 - 1 / 4) = Real.pi * (t - 1 / 4) + Real.pi by ring, Real.cos_add_pi]
    exact posSign_neg (hne.1 rfl)
  · simp only [mobiusChartSign, one_ne_zero, ↓reduceIte,
      show Real.pi * (t + 1 - 3 / 4) = Real.pi * (t - 3 / 4) + Real.pi by ring, Real.cos_add_pi]
    exact posSign_neg (neg_ne_zero.mpr (hne.2 rfl))

private lemma mobiusChartSign_add_int {i : Fin 2} {t : ℝ}
    (ht : circlePt t ∈ circleTwoCover i) (k : ℤ) :
    mobiusChartSign i (t + k) = (-1 : ℝ) ^ k * mobiusChartSign i t := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have htn : circlePt (t + (n : ℤ)) ∈ circleTwoCover i := by rw [circlePt_add_int]; exact ht
    rw [show t + ((n + 1 : ℤ) : ℝ) = (t + (n : ℤ)) + 1 by push_cast; ring,
      mobiusChartSign_add_one htn, ih, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]; ring
  | pred n ih =>
    have htn : circlePt (t + ((-n - 1 : ℤ) : ℝ)) ∈ circleTwoCover i := by
      rw [circlePt_add_int]; exact ht
    have h1 := mobiusChartSign_add_one htn
    rw [show t + ((-n - 1 : ℤ) : ℝ) + 1 = t + ((-n : ℤ) : ℝ) by push_cast; ring, ih] at h1
    calc mobiusChartSign i (t + ((-n - 1 : ℤ) : ℝ)) =
          -((-1 : ℝ) ^ (-n : ℤ) * mobiusChartSign i t) := by linarith
      _ = ((-1 : ℝ) ^ (-n : ℤ) * (-1 : ℝ) ^ (-1 : ℤ)) * mobiusChartSign i t := by
          rw [show (-1 : ℝ) ^ (-1 : ℤ) = -1 by norm_num]; ring
      _ = (-1 : ℝ) ^ (-n - 1 : ℤ) * mobiusChartSign i t := by
          rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), show (-n : ℤ) + (-1 : ℤ) = -n - 1 by ring]

private lemma mobiusChartSign_cocycle_rel {i j : Fin 2} {t : ℝ}
    (hi : circlePt t ∈ circleTwoCover i) (hj : circlePt t ∈ circleTwoCover j) :
    (orthogonalCircleMobiusCocycle 1 i j (circlePt t)).1 0 0 * mobiusChartSign j t =
      mobiusChartSign i t := by
  have h01 : circlePt t ∈ circleTwoCover 0 → circlePt t ∈ circleTwoCover 1 →
      (orthogonalCircleMobiusCocycle 1 0 1 (circlePt t)).1 0 0 * mobiusChartSign 1 t =
        mobiusChartSign 0 t := fun h0 h1 ↦ by
    rw [orthogonalCircleMobiusCocycle_apply]
    have hne0 := circleTwoCover_inter_coord0_ne_zero h0 h1
    have hprod := cos_two_pi_eq_prod_quarter t; rw [← circlePt_coord0] at hprod
    dsimp only [mobiusChartSign, posSign]
    simp only [ne_eq, zero_ne_one, not_false_eq_true, true_and, ↓reduceIte, one_ne_zero]
    rcases lt_or_gt_of_ne hne0 with hneg | hpos
    · simp only [hneg, ↓reduceIte, orthogonalCoordRefl_coe, Matrix.diagonal_apply_eq]
      split_ifs <;> nlinarith
    · simp only [not_lt.mpr hpos.le, ↓reduceIte, OneMemClass.coe_one, Matrix.one_apply_eq, one_mul]
      split_ifs <;> nlinarith
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · simp [orthogonalCircleMobiusCocycle_apply]
  · exact h01 hi hj
  · have hc := h01 hj hi
    have hsymm : orthogonalCircleMobiusCocycle 1 1 0 (circlePt t) =
        orthogonalCircleMobiusCocycle 1 0 1 (circlePt t) := by
      simp [orthogonalCircleMobiusCocycle_apply]
    have hsq : ((orthogonalCircleMobiusCocycle 1 0 1 (circlePt t)).1 0 0) ^ 2 = 1 :=
      orth1_entry_sq _
    rw [hsymm, show (orthogonalCircleMobiusCocycle 1 0 1 (circlePt t)).1 0 0 * mobiusChartSign 0 t =
      ((orthogonalCircleMobiusCocycle 1 0 1 (circlePt t)).1 0 0) ^ 2 * mobiusChartSign 1 t by
      rw [← hc]; ring, hsq, one_mul]
  · simp [orthogonalCircleMobiusCocycle_apply]

/-- Quotient covering projection from `ℝ × ℝ` onto the Möbius doubling line bundle
`DoublingLineBundle (orthogonalCircleMobiusCocycle 1)`. -/
noncomputable def mobiusCoverProj :
    ℝ × ℝ → DoublingLineBundle (orthogonalCircleMobiusCocycle 1)
      (isTopOrthogonalCocycle_circleMobiusCocycle 1) :=
  fun q ↦ ⟨circlePt q.1, mobiusChartSign (circleCoverIndex (circlePt q.1)) q.1 * q.2⟩

private lemma mobiusCoverProj_add_int (t y : ℝ) (k : ℤ) :
    mobiusCoverProj (t + k, y) = mobiusCoverProj (t, (-1 : ℝ) ^ k * y) := by
  dsimp only [mobiusCoverProj]; rw [circlePt_add_int t k]; congr 1
  rw [mobiusChartSign_add_int (circleCoverIndex_mem (circlePt t)) k, mul_assoc,
    mul_left_comm (mobiusChartSign (circleCoverIndex (circlePt t)) t), ← mul_assoc]

private lemma mobiusChartSign_eventually_const {α : Type*} [TopologicalSpace α]
    {a₀ : α} {τ : α → ℝ} (hτ : ContinuousAt τ a₀) {i : Fin 2}
    (hmem : circlePt (τ a₀) ∈ circleTwoCover i) :
    ∀ᶠ a in 𝓝 a₀, mobiusChartSign i (τ a) = mobiusChartSign i (τ a₀) := by
  have hne := mobiusChartSign_cos_ne_zero hmem
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · simp only [mobiusChartSign, ↓reduceIte]
    exact posSign_eventually_const
      (Real.continuous_cos.continuousAt.comp (continuousAt_const.mul (hτ.sub continuousAt_const)))
      (hne.1 rfl)
  · simp only [mobiusChartSign, one_ne_zero, ↓reduceIte]
    exact posSign_eventually_const (Real.continuous_cos.continuousAt.comp
      (continuousAt_const.mul (hτ.sub continuousAt_const))).neg (neg_ne_zero.mpr (hne.2 rfl))

private lemma continuous_mobiusCoverProj : Continuous mobiusCoverProj := by
  let c := orthogonalCircleMobiusCocycle 1; let hc := isTopOrthogonalCocycle_circleMobiusCocycle 1
  let core := doublingLineBundleCore c hc
  rw [continuous_iff_continuousAt]; intro q₀; set i := circleCoverIndex (circlePt q₀.1)
  have hmem0 : circlePt q₀.1 ∈ circleTwoCover i := circleCoverIndex_mem _
  have hbase : (core.localTriv i).baseSet = circleTwoCover i := (core.baseSet_at i).symm
  have hcont_cPt : Continuous circlePt :=
    unitAddCircleEquivSphere2.continuous.comp (AddCircle.continuous_mk' _)
  have hU : (fun q : ℝ × ℝ ↦ circlePt q.1) ⁻¹' circleTwoCover i ∈ 𝓝 q₀ :=
    (hcont_cPt.comp continuous_fst).continuousAt.preimage_mem_nhds
      ((isOpen_circleTwoCover i).mem_nhds hmem0)
  have hsgn_loc := mobiusChartSign_eventually_const (continuous_fst.continuousAt (x := q₀)) hmem0
  have hsymm_cont : ContinuousAt (fun q : ℝ × ℝ ↦
      (core.localTriv i).toOpenPartialHomeomorph.symm
        (circlePt q.1, mobiusChartSign i q₀.1 * q.2)) q₀ :=
    ((core.localTriv i).toOpenPartialHomeomorph.continuousOn_invFun.continuousAt
      (by rw [Trivialization.target_eq, hbase]
          exact ((isOpen_circleTwoCover i).prod isOpen_univ).mem_nhds ⟨hmem0, trivial⟩)).comp
      ((hcont_cPt.comp continuous_fst).continuousAt.prodMk
        (continuous_const.mul continuous_snd).continuousAt)
  refine hsymm_cont.congr ?_; filter_upwards [hU, hsgn_loc] with q hq hsq
  dsimp only [mobiusCoverProj]; rw [core.localTriv_symm_apply]
  change (⟨circlePt q.1, core.coordChange i (circleCoverIndex (circlePt q.1)) (circlePt q.1)
    (mobiusChartSign i q₀.1 * q.2)⟩ : DoublingLineBundle c hc) = _
  rw [doublingLineBundleCore_coordChange, ← hsq, ← mul_assoc,
    mobiusChartSign_cocycle_rel (circleCoverIndex_mem (circlePt q.1)) hq]

private noncomputable def s1Complex (u : Sphere1) : ℂ := (u.1 0 : ℂ) + (u.1 1 : ℂ) * Complex.I

private lemma s1Complex_norm (u : Sphere1) : ‖s1Complex u‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq, one_pow]
  have h := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mpr (mem_sphere_zero_iff_norm.mp u.2)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
  simpa [s1Complex, Complex.normSq_add_mul_I, Real.norm_eq_abs, sq_abs] using h

private lemma s1Complex_ne_zero (u : Sphere1) : s1Complex u ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [s1Complex_norm]; exact one_ne_zero)

private lemma continuous_s1Complex : Continuous s1Complex :=
  (Complex.ofRealCLM.continuous.comp
    ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)).add
    ((Complex.ofRealCLM.continuous.comp
      ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val)).mul continuous_const)

private lemma circlePt_of_exp {t : ℝ} {u : Sphere1}
    (hexp : Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) = s1Complex u) : circlePt t = u := by
  have hre := congrArg Complex.re hexp; have him := congrArg Complex.im hexp
  rw [Complex.exp_ofReal_mul_I_re] at hre; rw [Complex.exp_ofReal_mul_I_im] at him
  apply Subtype.ext; ext i; fin_cases i
  · simpa [circlePt_coord0, s1Complex] using hre
  · simpa [circlePt_coord1, s1Complex] using him

/-- Principal-argument real lift $\theta \in (-1/2, 1/2]$ of a point `u : Sphere1`. -/
noncomputable def sphere1LiftReal (u : Sphere1) : ℝ :=
  Complex.arg (s1Complex u) / (2 * Real.pi)

private lemma circlePt_sphere1LiftReal (u : Sphere1) : circlePt (sphere1LiftReal u) = u := by
  refine circlePt_of_exp ?_; rw [sphere1LiftReal, mul_div_cancel₀ _ (by positivity)]
  have hnorm := Complex.norm_mul_exp_arg_mul_I (s1Complex u)
  rwa [s1Complex_norm, Complex.ofReal_one, one_mul] at hnorm

private lemma circlePt_half_add_arg_neg (u : Sphere1) :
    circlePt (1 / 2 + Complex.arg (-s1Complex u) / (2 * Real.pi)) = u := by
  refine circlePt_of_exp ?_
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  rw [show 2 * Real.pi * (1 / 2 + Complex.arg (-s1Complex u) / (2 * Real.pi)) =
      Real.pi + Complex.arg (-s1Complex u) by field_simp [hpi],
    Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  have hnorm := Complex.norm_mul_exp_arg_mul_I (-s1Complex u)
  rw [norm_neg, s1Complex_norm, Complex.ofReal_one, one_mul] at hnorm; rw [hnorm]; ring

/-- Explicit continuous bundle endomorphism on
`DoublingLineBundle (orthogonalCircleMobiusCocycle 1)` lifting `circleRatShift 1 p` with
single-step fiber negation. -/
noncomputable def mobiusShiftBundleMap (p : ℕ) :
    DoublingLineBundle (orthogonalCircleMobiusCocycle 1)
      (isTopOrthogonalCocycle_circleMobiusCocycle 1) →
    DoublingLineBundle (orthogonalCircleMobiusCocycle 1)
      (isTopOrthogonalCocycle_circleMobiusCocycle 1) :=
  fun q ↦
    let t := sphere1LiftReal q.proj; let y : ℝ := q.2
    mobiusCoverProj (t + 1 / (p : ℝ), -(mobiusChartSign (circleCoverIndex q.proj) t * y))

/-- Unapplied function-valued unfolding of `mobiusShiftBundleMap`. -/
lemma mobiusShiftBundleMap_def (p : ℕ) :
    mobiusShiftBundleMap p = fun q ↦
      let t := sphere1LiftReal q.proj; let y : ℝ := q.2
      mobiusCoverProj (t + 1 / (p : ℝ), -(mobiusChartSign (circleCoverIndex q.proj) t * y)) := by
  rfl

private lemma mobiusShiftBundleMap_of_circlePt (p : ℕ) (t : ℝ)
    (q : DoublingLineBundle (orthogonalCircleMobiusCocycle 1)
      (isTopOrthogonalCocycle_circleMobiusCocycle 1)) (ht : circlePt t = q.proj) :
    mobiusShiftBundleMap p q =
      let y : ℝ := q.2
      mobiusCoverProj (t + 1 / (p : ℝ), -(mobiusChartSign (circleCoverIndex q.proj) t * y)) := by
  rcases q with ⟨u, y⟩; let y' : ℝ := y
  change mobiusShiftBundleMap p ⟨u, y'⟩ =
    mobiusCoverProj (t + 1 / (p : ℝ), -(mobiusChartSign (circleCoverIndex u) t * y'))
  rw [mobiusShiftBundleMap_def]; dsimp only
  obtain ⟨k, hk⟩ := (circlePt_eq_iff (sphere1LiftReal u) t).mp
    ((circlePt_sphere1LiftReal u).trans ht.symm)
  have hmem : circlePt t ∈ circleTwoCover (circleCoverIndex u) := by
    rw [ht]; exact circleCoverIndex_mem u
  rw [hk, show t + ↑k + 1 / (p : ℝ) = (t + 1 / (p : ℝ)) + k by ring,
    mobiusCoverProj_add_int, mobiusChartSign_add_int hmem k]; congr 2
  have hk_sq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, _root_.zpow_mul]; norm_num
  calc (-1 : ℝ) ^ k * -((-1 : ℝ) ^ k * mobiusChartSign (circleCoverIndex u) t * y') =
        -((-1 : ℝ) ^ k * (-1 : ℝ) ^ k * (mobiusChartSign (circleCoverIndex u) t * y')) := by ring
    _ = -(mobiusChartSign (circleCoverIndex u) t * y') := by rw [hk_sq, one_mul]

private lemma continuousAt_mobiusShiftBundleMap_of_lift (p : ℕ)
    {q₀ : DoublingLineBundle (orthogonalCircleMobiusCocycle 1)
      (isTopOrthogonalCocycle_circleMobiusCocycle 1)}
    (τ : Sphere1 → ℝ) (hτ_lift : ∀ u, circlePt (τ u) = u) (hτ_cont : ContinuousAt τ q₀.proj) :
    ContinuousAt (mobiusShiftBundleMap p) q₀ := by
  let c := orthogonalCircleMobiusCocycle 1; let hc := isTopOrthogonalCocycle_circleMobiusCocycle 1
  let core := doublingLineBundleCore c hc; set i := circleCoverIndex q₀.proj
  have hmem0 : q₀.proj ∈ circleTwoCover i := circleCoverIndex_mem _
  have hU_cov : TotalSpace.proj ⁻¹' circleTwoCover i ∈ 𝓝 q₀ :=
    (FiberBundle.continuous_proj ℝ core.Fiber).continuousAt.preimage_mem_nhds
      ((isOpen_circleTwoCover i).mem_nhds hmem0)
  have htriv_cont :=
    continuous_snd.continuousAt.comp ((core.localTriv i).continuousOn.continuousAt hU_cov)
  have hτ_q := hτ_cont.comp (FiberBundle.continuous_proj ℝ core.Fiber).continuousAt
  have hsgn_loc := mobiusChartSign_eventually_const hτ_q
    (show circlePt (τ q₀.proj) ∈ circleTwoCover i by rw [hτ_lift]; exact hmem0)
  have hmap_cont : ContinuousAt (fun q : DoublingLineBundle c hc ↦
      mobiusCoverProj (τ q.proj + 1 / (p : ℝ),
        -(mobiusChartSign i (τ q₀.proj) * (core.localTriv i q).2))) q₀ :=
    continuous_mobiusCoverProj.continuousAt.comp
      ((hτ_q.add continuousAt_const).prodMk (continuousAt_const.mul htriv_cont).neg)
  refine hmap_cont.congr ?_; filter_upwards [hU_cov, hsgn_loc] with q hq hsq
  rcases q with ⟨u, y⟩; let y' : ℝ := y
  rw [mobiusShiftBundleMap_of_circlePt p (τ u) ⟨u, y'⟩ (hτ_lift u), FiberBundleCore.localTriv_apply]
  change mobiusCoverProj (τ u + 1 / (p : ℝ),
    -(mobiusChartSign i (τ q₀.proj) * core.coordChange (circleCoverIndex u) i u y')) =
    mobiusCoverProj (τ u + 1 / (p : ℝ), -(mobiusChartSign (circleCoverIndex u) (τ u) * y'))
  have hsq' : mobiusChartSign i (τ q₀.proj) = mobiusChartSign i (τ u) := hsq.symm
  congr 2; rw [hsq', doublingLineBundleCore_coordChange, ← mul_assoc]
  have hqu : circlePt (τ u) ∈ circleTwoCover i := by rw [hτ_lift u]; exact hq
  have hqc : circlePt (τ u) ∈ circleTwoCover (circleCoverIndex u) := by
    rw [hτ_lift u]; exact circleCoverIndex_mem u
  have hrel := mobiusChartSign_cocycle_rel hqu hqc
  rw [hτ_lift u] at hrel; dsimp only [c]
  set g00 := (orthogonalCircleMobiusCocycle 1 i (circleCoverIndex u) u).1 0 0
  rw [← hrel, mul_right_comm g00 _ _, ← sq, orth1_entry_sq, one_mul]

private lemma continuous_mobiusShiftBundleMap (p : ℕ) : Continuous (mobiusShiftBundleMap p) := by
  rw [continuous_iff_continuousAt]; intro q₀
  by_cases h : s1Complex q₀.proj ∈ Complex.slitPlane
  · exact continuousAt_mobiusShiftBundleMap_of_lift p sphere1LiftReal circlePt_sphere1LiftReal
      ((Complex.continuousAt_arg h).comp continuous_s1Complex.continuousAt |>.div_const _)
  · have hneg_slit : -s1Complex q₀.proj ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff_arg, not_and_or, not_not] at h
      rcases h with hpi | h0
      · have hre_neg := Complex.arg_eq_pi_iff.mp hpi
        have harg0 : (-s1Complex q₀.proj).arg = 0 :=
          Complex.arg_eq_zero_iff.mpr ⟨by simp; linarith, by simp [hre_neg.2]⟩
        exact Complex.mem_slitPlane_iff_arg.mpr
          ⟨by rw [harg0]; exact Real.pi_ne_zero.symm, neg_ne_zero.mpr (s1Complex_ne_zero _)⟩
      · exact absurd (not_not.mp h0) (s1Complex_ne_zero _)
    exact continuousAt_mobiusShiftBundleMap_of_lift p
      (fun u ↦ 1 / 2 + Complex.arg (-s1Complex u) / (2 * Real.pi)) circlePt_half_add_arg_neg
      (continuousAt_const.add
        ((((Complex.continuousAt_arg hneg_slit).comp continuousAt_neg).comp
          continuous_s1Complex.continuousAt).div_const _))

private lemma mobiusShiftBundleMap_mobiusCoverProj (p : ℕ) (t y : ℝ) :
    mobiusShiftBundleMap p (mobiusCoverProj (t, y)) = mobiusCoverProj (t + 1 / (p : ℝ), -y) := by
  rw [mobiusShiftBundleMap_of_circlePt p t (mobiusCoverProj (t, y)) rfl]
  dsimp only [mobiusCoverProj]
  refine congrArg (fun z : ℝ ↦
    (⟨circlePt (t + 1 / (p : ℝ)), z⟩ : DoublingLineBundle (orthogonalCircleMobiusCocycle 1)
      (isTopOrthogonalCocycle_circleMobiusCocycle 1))) ?_
  rw [← mul_assoc, ← sq, mobiusChartSign_sq, one_mul]

private lemma mobiusShiftBundleMap_iterate (p k : ℕ) (t y : ℝ) :
    (mobiusShiftBundleMap p)^[k] (mobiusCoverProj (t, y)) =
      mobiusCoverProj (t + (k : ℝ) / (p : ℝ), (-1 : ℝ) ^ k * y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', ih, mobiusShiftBundleMap_mobiusCoverProj]
    exact congrArg mobiusCoverProj (Prod.ext (by push_cast; ring) (by rw [pow_succ']; ring))

/-- **Möbius sharpness**: over the Möbius doubling line bundle `orthogonalCircleMobiusCocycle 1`,
for every even `p ≥ 2`, `mobiusShiftBundleMap p` is a continuous invertible-fiber bundle map
lifting `circleRatShift 1 p` (minimal period `p` everywhere) whose `p`-step fiber monodromy
multiplier equals `-1` at every point `u₀ : Sphere1`. -/
theorem even_period_mobius_neg_monodromy {p : ℕ} (hp : Even p) (hp2 : 2 ≤ p) :
    let c := orthogonalCircleMobiusCocycle 1
    let hc := isTopOrthogonalCocycle_circleMobiusCocycle 1
    IsMobiusDoubling c ∧ (∀ u : Sphere1, minimalPeriod (circleRatShift 1 p) u = p) ∧
      IsLineBundleMap hc (mobiusShiftBundleMap p) (circleRatShift 1 p) ∧
      ∀ u₀ : Sphere1, lineBundleIterateMult (mobiusShiftBundleMap p) p u₀ = -1 := by
  intro c hc
  have hmob : IsMobiusDoubling c := by
    rw [isMobiusDoubling_iff]; exact not_isTopOrthogonalOrientable_circleMobiusCocycle 1
  have hpj : ∀ u : Sphere1,
      circlePt (sphere1LiftReal u + 1 / (p : ℝ)) = circleRatShift 1 p u := by
    intro u; conv_rhs => rw [(circlePt_sphere1LiftReal u).symm, circlePt]
    rw [circleRatShift_apply, Int.cast_one]; rfl
  have hline : IsLineBundleMap hc (mobiusShiftBundleMap p) (circleRatShift 1 p) := by
    rw [isLineBundleMap_iff]
    refine ⟨continuous_mobiusShiftBundleMap p, fun q ↦ by
      rw [mobiusShiftBundleMap_def]; dsimp only [mobiusCoverProj]; exact hpj q.proj, fun u ↦ ?_⟩
    set t := sphere1LiftReal u; set s₁ := mobiusChartSign (circleCoverIndex u) t
    set s₂ := mobiusChartSign (circleCoverIndex (circleRatShift 1 p u)) (t + 1 / (p : ℝ))
    have hs1 : s₁ ≠ 0 := fun h ↦ by
      have hsq := mobiusChartSign_sq (circleCoverIndex u) t
      change s₁ ^ 2 = 1 at hsq; rw [h] at hsq; norm_num at hsq
    have hs2 : s₂ ≠ 0 := fun h ↦ by
      have hsq := mobiusChartSign_sq (circleCoverIndex (circleRatShift 1 p u)) (t + 1 / (p : ℝ))
      change s₂ ^ 2 = 1 at hsq; rw [h] at hsq; norm_num at hsq
    refine ⟨-s₂ * s₁, mul_ne_zero (neg_ne_zero.mpr hs2) hs1, fun y ↦ ?_⟩
    rw [mobiusShiftBundleMap_def]; dsimp only [mobiusCoverProj]
    change (⟨circlePt (t + 1 / (p : ℝ)),
      mobiusChartSign (circleCoverIndex (circlePt (t + 1 / (p : ℝ)))) (t + 1 / (p : ℝ)) *
        -(s₁ * y)⟩ : DoublingLineBundle c hc) = ⟨circleRatShift 1 p u, (-s₂ * s₁) * y⟩
    rw [hpj u]; congr 1; change s₂ * -(s₁ * y) = (-s₂ * s₁) * y; ring
  refine ⟨hmob, circleRatShift_minimalPeriod hp2, hline, fun u₀ ↦ ?_⟩
  rw [lineBundleIterateMult_def]
  set t₀ := sphere1LiftReal u₀; set ε₀ := mobiusChartSign (circleCoverIndex u₀) t₀
  have hε_sq : ε₀ ^ 2 = 1 := mobiusChartSign_sq _ _
  have hstart : (⟨u₀, (1 : ℝ)⟩ : DoublingLineBundle c hc) = mobiusCoverProj (t₀, ε₀) := by
    dsimp only [mobiusCoverProj]
    change (⟨u₀, (1 : ℝ)⟩ : DoublingLineBundle c hc) =
      ⟨circlePt t₀, mobiusChartSign (circleCoverIndex (circlePt t₀)) t₀ * ε₀⟩
    rw [circlePt_sphere1LiftReal u₀]; congr 1; rw [← sq, hε_sq]
  rw [hstart, mobiusShiftBundleMap_iterate, div_self (by positivity : (p : ℝ) ≠ 0), hp.neg_one_pow,
    one_mul, show t₀ + 1 = t₀ + ((1 : ℤ) : ℝ) by norm_num, mobiusCoverProj_add_int]
  dsimp only [mobiusCoverProj]; rw [circlePt_sphere1LiftReal u₀]
  calc ε₀ * ((-1 : ℝ) ^ (1 : ℤ) * ε₀) = -(ε₀ ^ 2) := by norm_num; ring
    _ = -1 := by rw [hε_sq]

end Papers.arxiv_2509_12943
