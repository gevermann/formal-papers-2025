module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander I. Bufetov, Ilya I. Zavolokin,
   "On the Picard-Lindelöf Argument and the Banach-Caccioppoli Contraction Mapping Principle",
   arXiv:2512.24283, https://arxiv.org/abs/2512.24283. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24283.RealPicardBase

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Jet-Vanishing Subspaces and Volterra Resolvent Bounds

Formalization of Section 3.2 of A. I. Bufetov and I. I. Zavolokin,
*On the Picard-Lindelöf Argument and the Banach-Caccioppoli Contraction Mapping Principle*
(`arXiv:2512.24283`, `Picard-301225.tex`, lines 253–291):

1. **Jet-vanishing subspaces `H_j` and weighted metrics `d_j`**: `OffCenterReal`, `realJetBound`
   (`C_j(f, y)`), `realJetSubspace` (`H_j`), `realJetSubspace_antitone`, and `realJetDist` (`d_j`).
2. **Volterra operator `𝒦` and resolvent `R_L`**: `volterraOp`, iterated Volterra kernel formula
   `volterraOp_iterate_apply`, `volterraResolvent`, monotonicity `volterraResolvent_mono`, and the
   one-sided Volterra resolvent comparison `volterra_ray_bound`.
3. **Finiteness of `d_j` on `H_j` and Section 3.2 counterexample**:
   `bddAbove_realJetDist`, `realJetDist_le_jetBound`, and `realJetDist_erratum_counterexample`.

## Main declarations

- `Papers.«arxiv-2512.24283».OffCenterReal`
- `Papers.«arxiv-2512.24283».realJetBound`
- `Papers.«arxiv-2512.24283».realJetSubspace`
- `Papers.«arxiv-2512.24283».realJetSubspace_antitone`
- `Papers.«arxiv-2512.24283».realJetDist`
- `Papers.«arxiv-2512.24283».volterraOp`
- `Papers.«arxiv-2512.24283».volterraOp_iterate_apply`
- `Papers.«arxiv-2512.24283».volterraResolvent`
- `Papers.«arxiv-2512.24283».volterraResolvent_mono`
- `Papers.«arxiv-2512.24283».volterra_ray_bound`
- `Papers.«arxiv-2512.24283».bddAbove_realJetDist`
- `Papers.«arxiv-2512.24283».realJetDist_le_jetBound`
- `Papers.«arxiv-2512.24283».realJetDist_erratum_counterexample`

## Source correspondence

- `Picard-301225.tex`, Section 3.2 (`\label{sup-j}`,
  `\label{sup-j-1}`, lines 253–291): `OffCenterReal`, `realJetBound`, `realJetSubspace`,
  `realJetSubspace_antitone`, `realJetDist`, `volterraOp`, `volterraOp_iterate_apply`,
  `volterraResolvent`, `volterraResolvent_mono`, `bddAbove_realJetDist`,
  `realJetDist_le_jetBound`, `realJetDist_erratum_counterexample`.

## Formalization notes

- In `Picard-301225.tex` (`arXiv:2512.24283v1`), Section 3.2, lines 280–286, expanding
  `(Id - L \mathcal{K})^{-1} |t - t_0|^j` yields
  `\sum_{m=1}^\infty L^m |t - t_0|^{j + m} / ((j + 1) \cdots (j + m))` rather than
  `\sum_{k=j+1}^\infty L^k |t - t_0|^k / ((j + 1) \cdots k)`. Factoring out `|t - t_0|^j`
  produces `e^{L \alpha} |t - t_0|^j` without the extra factor `L^j` before `(e^{L \alpha} - 1)`
  (`realJetDist_le_jetBound`, `realJetDist_erratum_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2512_24283

open Filter Topology

section JetDefinitions

/-- Off-center time domain `[t₀ - α, t₀ + α] \ {t₀}`. -/
abbrev OffCenterReal (t₀ α : ℝ) : Type :=
  {t : Set.Icc (t₀ - α) (t₀ + α) // t.1 ≠ t₀}

/-- Nonemptiness of `OffCenterReal t₀ α` when `0 < α`. -/
theorem nonempty_offCenterReal {t₀ α : ℝ} (hα : 0 < α) : Nonempty (OffCenterReal t₀ α) :=
  ⟨⟨⟨t₀ + α, Set.right_mem_Icc.mpr (by linarith)⟩, by simp [hα.ne']⟩⟩

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E → E} {t₀ : ℝ} {y₀ : E} {a b L M : ℝ}

/-- The `j`-th jet-vanishing discrepancy `C_j(f, y) = sup_{t ≠ t₀} ‖P y t - y t‖ / |t - t₀|^j`. -/
noncomputable def realJetBound (hf : RealPicardHyp f t₀ y₀ a b L M) (j : ℕ)
    (y : RealPicardBase t₀ y₀ a b M) : ℝ :=
  ⨆ t : OffCenterReal t₀ (picardRadius a b M),
    ‖realPicardOp hf y t.1 - y t.1‖ / |t.1.1 - t₀| ^ j

/-- The `j`-th jet-vanishing subspace `H_j ⊆ H_0`: `H_0 = Set.univ` and `H_{j+1}` consists of
curves `y` for which `t ↦ ‖P y t - y t‖ / |t - t₀|^(j+1)` is bounded on
`[t₀ - α, t₀ + α] \ {t₀}`. -/
def realJetSubspace (hf : RealPicardHyp f t₀ y₀ a b L M) :
    ℕ → Set (RealPicardBase t₀ y₀ a b M)
  | 0 => Set.univ
  | j + 1 =>
    {y | BddAbove (Set.range fun t : OffCenterReal t₀ (picardRadius a b M) ↦
      ‖realPicardOp hf y t.1 - y t.1‖ / |t.1.1 - t₀| ^ (j + 1))}

end

/-- Weighted jet metric `d_j(x, y) = sup_{t ≠ t₀} ‖x t - y t‖ / |t - t₀|^j`. -/
noncomputable def realJetDist {E : Type*} [NormedAddCommGroup E]
    (t₀ : ℝ) (y₀ : E) (a b M : ℝ) (j : ℕ)
    (x y : RealPicardBase t₀ y₀ a b M) : ℝ :=
  ⨆ t : OffCenterReal t₀ (picardRadius a b M),
    ‖x t.1 - y t.1‖ / |t.1.1 - t₀| ^ j

/-- Definitional unfolding of `realJetDist`. -/
theorem realJetDist_def {E : Type*} [NormedAddCommGroup E]
    (t₀ : ℝ) (y₀ : E) (a b M : ℝ) (j : ℕ)
    (x y : RealPicardBase t₀ y₀ a b M) :
    realJetDist t₀ y₀ a b M j x y =
      ⨆ t : OffCenterReal t₀ (picardRadius a b M),
        ‖x t.1 - y t.1‖ / |t.1.1 - t₀| ^ j :=
  rfl

/-- Nonnegativity of `realJetDist`. -/
theorem realJetDist_nonneg {E : Type*} [NormedAddCommGroup E]
    {t₀ : ℝ} {y₀ : E} {a b M : ℝ}
    (hα : 0 < picardRadius a b M) (j : ℕ) (x y : RealPicardBase t₀ y₀ a b M) :
    0 ≤ realJetDist t₀ y₀ a b M j x y := by
  have : Nonempty (OffCenterReal t₀ (picardRadius a b M)) := nonempty_offCenterReal hα
  exact Real.iSup_nonneg fun t ↦ div_nonneg (norm_nonneg _) (pow_nonneg (abs_nonneg _) j)

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E → E} {t₀ : ℝ} {y₀ : E} {a b L M : ℝ}

/-- Characterization of `y ∈ realJetSubspace hf j` via boundedness of jet quotients. -/
theorem bddAbove_realJetBound_iff (hf : RealPicardHyp f t₀ y₀ a b L M) (j : ℕ)
    (y : RealPicardBase t₀ y₀ a b M) :
    BddAbove (Set.range fun t : OffCenterReal t₀ (picardRadius a b M) ↦
      ‖realPicardOp hf y t.1 - y t.1‖ / |t.1.1 - t₀| ^ j) ↔
      y ∈ realJetSubspace hf j := by
  cases j with
  | zero =>
    simp only [pow_zero, div_one, realJetSubspace, Set.mem_univ, iff_true]
    exact ⟨dist (realPicardOp hf y) y,
      by rintro _ ⟨t, rfl⟩; exact (realPicardOp hf y).norm_sub_le_dist y t.1⟩
  | succ j => rfl

/-- Nonnegativity of `realJetBound hf j y`. -/
theorem realJetBound_nonneg (hf : RealPicardHyp f t₀ y₀ a b L M) (j : ℕ)
    (y : RealPicardBase t₀ y₀ a b M) :
    0 ≤ realJetBound hf j y := by
  have : Nonempty (OffCenterReal t₀ (picardRadius a b M)) :=
    nonempty_offCenterReal hf.picardRadius_pos
  exact Real.iSup_nonneg fun t ↦ div_nonneg (norm_nonneg _) (pow_nonneg (abs_nonneg _) j)

/-- Pointwise bound `‖P y t - y t‖ ≤ C_j(f, y) * |t - t₀|^j` for `y ∈ H_j`. -/
theorem norm_realPicardOp_sub_le_realJetBound (hf : RealPicardHyp f t₀ y₀ a b L M) {j : ℕ}
    {y : RealPicardBase t₀ y₀ a b M} (hy : y ∈ realJetSubspace hf j)
    (t : Set.Icc (t₀ - picardRadius a b M) (t₀ + picardRadius a b M)) :
    ‖realPicardOp hf y t - y t‖ ≤ realJetBound hf j y * |t.1 - t₀| ^ j := by
  by_cases ht : t.1 = t₀
  · rw [(realPicardOp hf y).at_t₀ t ht, y.at_t₀ t ht, sub_self, norm_zero]
    exact mul_nonneg (realJetBound_nonneg hf j y) (pow_nonneg (abs_nonneg _) j)
  · have hpos : 0 < |t.1 - t₀| ^ j := pow_pos (abs_pos.mpr (sub_ne_zero.mpr ht)) j
    exact (div_le_iff₀ hpos).mp
      (le_ciSup ((bddAbove_realJetBound_iff hf j y).mpr hy) ⟨t, ht⟩)

/-- The jet-vanishing subspaces `realJetSubspace hf` form an antitone filtration `H_{j+1} ⊆ H_j`. -/
theorem realJetSubspace_antitone (hf : RealPicardHyp f t₀ y₀ a b L M) :
    Antitone (realJetSubspace hf) := by
  refine antitone_nat_of_succ_le fun j y hy ↦ ?_
  cases j with
  | zero => exact Set.mem_univ y
  | succ j =>
    refine ⟨realJetBound hf (j + 2) y * picardRadius a b M, ?_⟩
    rintro _ ⟨t, rfl⟩
    have hpos : 0 < |t.1.1 - t₀| := abs_pos.mpr (sub_ne_zero.mpr t.2)
    have h2 : ‖realPicardOp hf y t.1 - y t.1‖ / |t.1.1 - t₀| ^ (j + 1) ≤
        realJetBound hf (j + 2) y * |t.1.1 - t₀| := by
      rw [div_le_iff₀ (pow_pos hpos (j + 1))]
      exact (norm_realPicardOp_sub_le_realJetBound hf hy t.1).trans_eq
        (by rw [pow_succ]; ring)
    exact h2.trans
      (mul_le_mul_of_nonneg_left (abs_sub_t₀_le_radius t.1) (realJetBound_nonneg hf (j + 2) y))

end

end JetDefinitions

section VolterraOperators

/-- The Volterra integral operator `(𝒦 g)(t) = ∫_{t₀}^t g(s) |ds|` on
`C(Set.Icc (t₀ - α) (t₀ + α), ℝ)`. -/
noncomputable def volterraOp {t₀ α : ℝ} (hα : 0 < α)
    (g : C(Set.Icc (t₀ - α) (t₀ + α), ℝ)) :
    C(Set.Icc (t₀ - α) (t₀ + α), ℝ) where
  toFun t :=
    if t₀ ≤ t.1 then ∫ s in t₀..t.1, g (realIntervalProj t₀ α hα s)
    else ∫ s in t.1..t₀, g (realIntervalProj t₀ α hα s)
  continuous_toFun := by
    have hg : Continuous (fun s : ℝ ↦ g (realIntervalProj t₀ α hα s)) :=
      g.continuous.comp (continuous_realIntervalProj t₀ α hα)
    have hint : ∀ u v : ℝ,
        IntervalIntegrable (fun s : ℝ ↦ g (realIntervalProj t₀ α hα s)) MeasureTheory.volume u v :=
      fun u v ↦ hg.intervalIntegrable u v
    have hc1 : Continuous (fun u : ℝ ↦ ∫ s in t₀..u, g (realIntervalProj t₀ α hα s)) :=
      intervalIntegral.continuous_primitive hint t₀
    have hc2 : Continuous (fun u : ℝ ↦ ∫ s in u..t₀, g (realIntervalProj t₀ α hα s)) := by
      have heq : (fun u : ℝ ↦ ∫ s in u..t₀, g (realIntervalProj t₀ α hα s)) =
          fun u : ℝ ↦ -(∫ s in t₀..u, g (realIntervalProj t₀ α hα s)) :=
        funext fun u ↦ intervalIntegral.integral_symm t₀ u
      rw [heq]; exact hc1.neg
    exact (Continuous.if_le hc1 hc2 continuous_const continuous_id
      (fun u hu ↦ by simp [hu])).comp continuous_subtype_val

private lemma hasDerivAt_integral_right {G : ℝ → ℝ} (hG : Continuous G) (t₀ u : ℝ) :
    HasDerivAt (fun x ↦ ∫ s in t₀..x, G s) (G u) u :=
  intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable t₀ u)
    (hG.stronglyMeasurableAtFilter _ _) hG.continuousAt

private lemma hasDerivAt_sub_left_pow_div (c : ℝ) (n : ℕ) (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (c - x) ^ (n + 1) / ((n + 1).factorial : ℝ))
      (-((c - u) ^ n / (n.factorial : ℝ))) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ c - x) (0 - 1) u := (hasDerivAt_const u c).sub (hasDerivAt_id u)
  rw [zero_sub] at h1
  have h2 := ((hasDerivAt_pow (n + 1) (c - u)).comp u h1).div_const (((n + 1).factorial : ℝ))
  have hval : (((n + 1 : ℕ) : ℝ) * (c - u) ^ (n + 1 - 1) * (-1)) / ((n + 1).factorial : ℝ) =
      -((c - u) ^ n / (n.factorial : ℝ)) := by
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    have hne1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hne2 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp
  rwa [hval] at h2

private lemma integral_primitive_mul_sub_pow {G : ℝ → ℝ} (hG : Continuous G) (a b : ℝ) (n : ℕ) :
    (∫ u in a..b, (∫ s in a..u, G s) * ((b - u) ^ n / (n.factorial : ℝ))) =
      ∫ u in a..b, G u * ((b - u) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
  let H : ℝ → ℝ := fun u ↦ ∫ s in a..u, G s
  let P : ℝ → ℝ := fun u ↦ (b - u) ^ (n + 1) / ((n + 1).factorial : ℝ)
  have hprod : ∀ u ∈ Set.uIcc a b, HasDerivAt (fun x ↦ H x * P x)
      (G u * P u - H u * ((b - u) ^ n / (n.factorial : ℝ))) u := by
    intro u _
    convert (hasDerivAt_integral_right hG a u).mul (hasDerivAt_sub_left_pow_div b n u) using 1
    ring
  have hH : Continuous H :=
    intervalIntegral.continuous_primitive (fun u v ↦ hG.intervalIntegrable u v) a
  have hP : Continuous P := ((continuous_const.sub continuous_id).pow (n + 1)).div_const _
  have hPn : Continuous (fun u ↦ (b - u) ^ n / (n.factorial : ℝ)) :=
    ((continuous_const.sub continuous_id).pow n).div_const _
  have hint1 : IntervalIntegrable (fun u ↦ G u * P u) MeasureTheory.volume a b :=
    (hG.mul hP).intervalIntegrable a b
  have hint2 : IntervalIntegrable (fun u ↦ H u * ((b - u) ^ n / (n.factorial : ℝ)))
      MeasureTheory.volume a b := (hH.mul hPn).intervalIntegrable a b
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hint1.sub hint2)
  simp only [H, P, intervalIntegral.integral_same, zero_mul, sub_self, ne_eq,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow, zero_div,
    mul_zero] at hftc
  have hsub := intervalIntegral.integral_sub hint1 hint2
  linarith

private lemma volterraOp_iterate_right {t₀ α : ℝ} (hα : 0 < α) (n : ℕ)
    (g : C(Set.Icc (t₀ - α) (t₀ + α), ℝ))
    (t : Set.Icc (t₀ - α) (t₀ + α)) (ht : t₀ ≤ t.1) :
    ((volterraOp hα)^[n + 1] g) t =
      ∫ s in t₀..t.1, g (realIntervalProj t₀ α hα s) * ((t.1 - s) ^ n / (n.factorial : ℝ)) := by
  induction n generalizing g with
  | zero =>
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    change (if t₀ ≤ t.1 then ∫ s in t₀..t.1, g (realIntervalProj t₀ α hα s)
      else ∫ s in t.1..t₀, g (realIntervalProj t₀ α hα s)) = _
    exact ite_eq_left_iff.mpr fun h ↦ absurd ht h
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (volterraOp hα g)]
    have hcongr : (∫ u in t₀..t.1,
          (volterraOp hα g) (realIntervalProj t₀ α hα u) * ((t.1 - u) ^ n / (n.factorial : ℝ))) =
        ∫ u in t₀..t.1,
          (∫ s in t₀..u, g (realIntervalProj t₀ α hα s)) * ((t.1 - u) ^ n / (n.factorial : ℝ)) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      have hval := realIntervalProj_coe_of_mem_uIcc hα t.2 hu
      rw [Set.uIcc_of_le ht] at hu
      dsimp [volterraOp]
      rw [hval, ite_eq_left_iff.mpr fun h ↦ absurd hu.1 h]
    rw [hcongr]
    exact integral_primitive_mul_sub_pow (g.continuous.comp (continuous_realIntervalProj t₀ α hα))
      t₀ t.1 n

private lemma volterraOp_iterate_left {t₀ α : ℝ} (hα : 0 < α) (n : ℕ)
    (g : C(Set.Icc (t₀ - α) (t₀ + α), ℝ))
    (t : Set.Icc (t₀ - α) (t₀ + α)) (ht : t.1 ≤ t₀) :
    ((volterraOp hα)^[n + 1] g) t =
      ∫ s in t.1..t₀, g (realIntervalProj t₀ α hα s) * ((s - t.1) ^ n / (n.factorial : ℝ)) := by
  induction n generalizing g with
  | zero =>
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    change (if t₀ ≤ t.1 then ∫ s in t₀..t.1, g (realIntervalProj t₀ α hα s)
      else ∫ s in t.1..t₀, g (realIntervalProj t₀ α hα s)) = _
    rcases lt_or_eq_of_le ht with hlt | heq
    · exact ite_eq_right_iff.mpr fun h ↦ absurd hlt (not_lt.mpr h)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq.ge h), heq]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (volterraOp hα g)]
    have hcongr : (∫ u in t.1..t₀,
          (volterraOp hα g) (realIntervalProj t₀ α hα u) * ((u - t.1) ^ n / (n.factorial : ℝ))) =
        ∫ u in t.1..t₀,
          (∫ s in u..t₀, g (realIntervalProj t₀ α hα s)) * ((u - t.1) ^ n / (n.factorial : ℝ)) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      have hval := realIntervalProj_coe_of_mem_uIcc hα t.2 (Set.uIcc_comm t₀ t.1 ▸ hu)
      rw [Set.uIcc_of_le ht] at hu
      dsimp [volterraOp]
      rw [hval]
      rcases lt_or_eq_of_le hu.2 with hlt | heq
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd hlt (not_lt.mpr h)]
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq.ge h), heq]
    rw [hcongr]
    let Gr : ℝ → ℝ := fun τ ↦ g (realIntervalProj t₀ α hα (t₀ - τ))
    have hGr : Continuous Gr := g.continuous.comp
      ((continuous_realIntervalProj t₀ α hα).comp (continuous_const.sub continuous_id))
    have h1 : (∫ u in t.1..t₀,
          (∫ s in u..t₀, g (realIntervalProj t₀ α hα s)) * ((u - t.1) ^ n / (n.factorial : ℝ))) =
        ∫ τ in (0 : ℝ)..(t₀ - t.1),
          (∫ ρ in (0 : ℝ)..τ, Gr ρ) * (((t₀ - t.1) - τ) ^ n / (n.factorial : ℝ)) := by
      have href := intervalIntegral.integral_comp_sub_left
        (fun u ↦ (∫ s in u..t₀, g (realIntervalProj t₀ α hα s)) *
          ((u - t.1) ^ n / (n.factorial : ℝ)))
        t₀ (a := (0 : ℝ)) (b := t₀ - t.1)
      simp only [sub_zero, sub_sub_cancel] at href
      rw [← href]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      have hsub : (∫ s in (t₀ - τ)..t₀, g (realIntervalProj t₀ α hα s)) =
          ∫ ρ in (0 : ℝ)..τ, Gr ρ := by
        have hr := intervalIntegral.integral_comp_sub_left
          (fun s ↦ g (realIntervalProj t₀ α hα s)) t₀ (a := (0 : ℝ)) (b := τ)
        simpa only [sub_zero, sub_sub_cancel] using hr.symm
      rw [hsub, show (t₀ - τ) - t.1 = (t₀ - t.1) - τ by ring]
    rw [h1, integral_primitive_mul_sub_pow hGr 0 (t₀ - t.1) n]
    have h2 := intervalIntegral.integral_comp_sub_left
      (fun s ↦ g (realIntervalProj t₀ α hα s) * ((s - t.1) ^ (n + 1) / ((n + 1).factorial : ℝ)))
      t₀ (a := (0 : ℝ)) (b := t₀ - t.1)
    simp only [sub_zero, sub_sub_cancel] at h2
    rw [← h2]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    dsimp [Gr]; rw [show (t₀ - τ) - t.1 = (t₀ - t.1) - τ by ring]

/-- Iterated Volterra kernel formula: for `n : ℕ`,
`((volterraOp hα)^[n + 1] g) t = ∫_{t₀}^t g(s) (|t - s|^n / n!) |ds|`. -/
theorem volterraOp_iterate_apply {t₀ α : ℝ} (hα : 0 < α) (n : ℕ)
    (g : C(Set.Icc (t₀ - α) (t₀ + α), ℝ))
    (t : Set.Icc (t₀ - α) (t₀ + α)) :
    ((volterraOp hα)^[n + 1] g) t =
      if t₀ ≤ t.1 then
        ∫ s in t₀..t.1, g (realIntervalProj t₀ α hα s) *
          (|t.1 - s| ^ n / (n.factorial : ℝ))
      else
        ∫ s in t.1..t₀, g (realIntervalProj t₀ α hα s) *
          (|t.1 - s| ^ n / (n.factorial : ℝ)) := by
  split_ifs with ht
  · rw [volterraOp_iterate_right hα n g t ht]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht] at hs
    rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
  · push Not at ht
    rw [volterraOp_iterate_left hα n g t ht.le]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.le] at hs
    rw [abs_of_nonpos (sub_nonpos.mpr hs.1), neg_sub]

/-- The Volterra resolvent operator
`(R_L g)(t) = g(t) + L ∫_{t₀}^t g(s) exp(L |t - s|) |ds|` on
`C(Set.Icc (t₀ - α) (t₀ + α), ℝ)`. -/
noncomputable def volterraResolvent {t₀ α : ℝ} (hα : 0 < α) (L : ℝ)
    (g : C(Set.Icc (t₀ - α) (t₀ + α), ℝ)) :
    C(Set.Icc (t₀ - α) (t₀ + α), ℝ) where
  toFun t :=
    g t + L *
      if t₀ ≤ t.1 then
        ∫ s in t₀..t.1, g (realIntervalProj t₀ α hα s) * Real.exp (L * |t.1 - s|)
      else
        ∫ s in t.1..t₀, g (realIntervalProj t₀ α hα s) * Real.exp (L * |t.1 - s|)
  continuous_toFun := by
    have hg : Continuous (fun s : ℝ ↦ g (realIntervalProj t₀ α hα s)) :=
      g.continuous.comp (continuous_realIntervalProj t₀ α hα)
    have hf1 : Continuous (fun s : ℝ ↦ g (realIntervalProj t₀ α hα s) * Real.exp (-L * s)) :=
      hg.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hf2 : Continuous (fun s : ℝ ↦ g (realIntervalProj t₀ α hα s) * Real.exp (L * s)) :=
      hg.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hc1 : Continuous (fun u : ℝ ↦
        Real.exp (L * u) * ∫ s in t₀..u, g (realIntervalProj t₀ α hα s) * Real.exp (-L * s)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (intervalIntegral.continuous_primitive (fun a b ↦ hf1.intervalIntegrable a b) t₀)
    have hc2 : Continuous (fun u : ℝ ↦
        Real.exp (-L * u) * ∫ s in u..t₀, g (realIntervalProj t₀ α hα s) * Real.exp (L * s)) := by
      have heq : (fun u : ℝ ↦
          Real.exp (-L * u) * ∫ s in u..t₀, g (realIntervalProj t₀ α hα s) * Real.exp (L * s)) =
          fun u : ℝ ↦ Real.exp (-L * u) *
            -(∫ s in t₀..u, g (realIntervalProj t₀ α hα s) * Real.exp (L * s)) :=
        funext fun u ↦ by rw [intervalIntegral.integral_symm t₀ u]
      rw [heq]
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (intervalIntegral.continuous_primitive (fun a b ↦ hf2.intervalIntegrable a b) t₀).neg
    have hif : Continuous (fun u : ℝ ↦
        if t₀ ≤ u then
          Real.exp (L * u) * ∫ s in t₀..u, g (realIntervalProj t₀ α hα s) * Real.exp (-L * s)
        else
          Real.exp (-L * u) * ∫ s in u..t₀, g (realIntervalProj t₀ α hα s) * Real.exp (L * s)) :=
      Continuous.if_le hc1 hc2 continuous_const continuous_id (fun u hu ↦ by simp [hu])
    have hfun_eq : (fun t : Set.Icc (t₀ - α) (t₀ + α) ↦
        g t + L *
          if t₀ ≤ t.1 then
            ∫ s in t₀..t.1, g (realIntervalProj t₀ α hα s) * Real.exp (L * |t.1 - s|)
          else
            ∫ s in t.1..t₀, g (realIntervalProj t₀ α hα s) * Real.exp (L * |t.1 - s|)) =
        fun t : Set.Icc (t₀ - α) (t₀ + α) ↦
          g t + L *
            (if t₀ ≤ t.1 then
              Real.exp (L * t.1) *
                ∫ s in t₀..t.1, g (realIntervalProj t₀ α hα s) * Real.exp (-L * s)
            else
              Real.exp (-L * t.1) *
                ∫ s in t.1..t₀, g (realIntervalProj t₀ α hα s) * Real.exp (L * s)) := by
      ext t; congr 2; split_ifs with ht
      · rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le ht] at hs
        rw [abs_of_nonneg (sub_nonneg.mpr hs.2), ← mul_assoc, mul_comm (Real.exp (L * t.1)),
          mul_assoc, ← Real.exp_add]
        congr 2; ring
      · push Not at ht
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le ht.le] at hs
        rw [abs_of_nonpos (sub_nonpos.mpr hs.1), neg_sub, ← mul_assoc,
          mul_comm (Real.exp (-L * t.1)), mul_assoc, ← Real.exp_add]
        congr 2; ring
    rw [hfun_eq]
    exact g.continuous.add (continuous_const.mul (hif.comp continuous_subtype_val))

/-- Monotonicity of the Volterra resolvent `volterraResolvent hα L` for `0 ≤ L`. -/
theorem volterraResolvent_mono {t₀ α L : ℝ} (hα : 0 < α) (hL : 0 ≤ L)
    {g₁ g₂ : C(Set.Icc (t₀ - α) (t₀ + α), ℝ)} (hg : ∀ t, g₁ t ≤ g₂ t)
    (t : Set.Icc (t₀ - α) (t₀ + α)) :
    (volterraResolvent hα L g₁) t ≤ (volterraResolvent hα L g₂) t := by
  have hexp : Continuous (fun s : ℝ ↦ Real.exp (L * |t.1 - s|)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_abs.comp (continuous_sub_left t.1)))
  have hcont1 :
      Continuous (fun s : ℝ ↦ g₁ (realIntervalProj t₀ α hα s) * Real.exp (L * |t.1 - s|)) :=
    (g₁.continuous.comp (continuous_realIntervalProj t₀ α hα)).mul hexp
  have hcont2 :
      Continuous (fun s : ℝ ↦ g₂ (realIntervalProj t₀ α hα s) * Real.exp (L * |t.1 - s|)) :=
    (g₂.continuous.comp (continuous_realIntervalProj t₀ α hα)).mul hexp
  have hpt : ∀ s : ℝ,
      g₁ (realIntervalProj t₀ α hα s) * Real.exp (L * |t.1 - s|) ≤
        g₂ (realIntervalProj t₀ α hα s) * Real.exp (L * |t.1 - s|) :=
    fun s ↦ mul_le_mul_of_nonneg_right (hg _) (Real.exp_pos _).le
  dsimp [volterraResolvent]
  refine add_le_add (hg t) (mul_le_mul_of_nonneg_left ?_ hL)
  split_ifs with ht
  · exact intervalIntegral.integral_mono_on ht (hcont1.intervalIntegrable t₀ t.1)
      (hcont2.intervalIntegrable t₀ t.1) (fun s _ ↦ hpt s)
  · push Not at ht
    exact intervalIntegral.integral_mono_on ht.le (hcont1.intervalIntegrable t.1 t₀)
      (hcont2.intervalIntegrable t.1 t₀) (fun s _ ↦ hpt s)

private lemma integral_sub_primitive_mul_exp {G : ℝ → ℝ} (hG : Continuous G) (L a b : ℝ) :
    (∫ s in a..b, (G s - L * ∫ r in a..s, G r) * Real.exp (L * (b - s))) =
      ∫ r in a..b, G r := by
  let H : ℝ → ℝ := fun s ↦ ∫ r in a..s, G r
  let E_exp : ℝ → ℝ := fun s ↦ Real.exp (L * (b - s))
  have hE : ∀ s : ℝ, HasDerivAt E_exp (-L * E_exp s) s := by
    intro s
    have h1 : HasDerivAt (fun x : ℝ ↦ L * (b - x)) (L * (0 - 1)) s :=
      ((hasDerivAt_const s b).sub (hasDerivAt_id s)).const_mul L
    have h2 := (Real.hasDerivAt_exp (L * (b - s))).comp s h1
    have hval : Real.exp (L * (b - s)) * (L * (0 - 1)) = -L * E_exp s := by dsimp [E_exp]; ring
    rwa [hval] at h2
  have hprod : ∀ s ∈ Set.uIcc a b, HasDerivAt (fun x ↦ H x * E_exp x)
      ((G s - L * H s) * E_exp s) s := by
    intro s _
    convert (hasDerivAt_integral_right hG a s).mul (hE s) using 1; ring
  have hH : Continuous H :=
    intervalIntegral.continuous_primitive (fun u v ↦ hG.intervalIntegrable u v) a
  have hE_cont : Continuous E_exp :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod
    (((hG.sub (continuous_const.mul hH)).mul hE_cont).intervalIntegrable a b)
  simp only [H, E_exp, sub_self, mul_zero, Real.exp_zero, mul_one,
    intervalIntegral.integral_same] at hftc
  linarith

private lemma volterraResolvent_sub_volterraOp {t₀ α L : ℝ} (hα : 0 < α)
    (u : C(Set.Icc (t₀ - α) (t₀ + α), ℝ))
    (t : Set.Icc (t₀ - α) (t₀ + α)) :
    (volterraResolvent hα L (u - L • volterraOp hα u)) t = u t := by
  have hu : Continuous (fun s : ℝ ↦ u (realIntervalProj t₀ α hα s)) :=
    u.continuous.comp (continuous_realIntervalProj t₀ α hα)
  dsimp [volterraResolvent]
  split_ifs with ht
  · have hcongr : (∫ s in t₀..t.1,
        (u (realIntervalProj t₀ α hα s) - L * (volterraOp hα u) (realIntervalProj t₀ α hα s)) *
          Real.exp (L * |t.1 - s|)) =
        ∫ s in t₀..t.1,
          (u (realIntervalProj t₀ α hα s) - L * ∫ r in t₀..s, u (realIntervalProj t₀ α hα r)) *
            Real.exp (L * (t.1 - s)) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hval := realIntervalProj_coe_of_mem_uIcc hα t.2 hs
      rw [Set.uIcc_of_le ht] at hs
      dsimp [volterraOp]
      rw [hval, ite_eq_left_iff.mpr (fun h ↦ absurd hs.1 h), abs_of_nonneg (sub_nonneg.mpr hs.2)]
    rw [hcongr, integral_sub_primitive_mul_exp hu L t₀ t.1]
    dsimp [volterraOp]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]; ring
  · push Not at ht
    have hcongr : (∫ s in t.1..t₀,
        (u (realIntervalProj t₀ α hα s) - L * (volterraOp hα u) (realIntervalProj t₀ α hα s)) *
          Real.exp (L * |t.1 - s|)) =
        ∫ s in t.1..t₀,
          (u (realIntervalProj t₀ α hα s) - L * ∫ r in s..t₀, u (realIntervalProj t₀ α hα r)) *
            Real.exp (L * (s - t.1)) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hval := realIntervalProj_coe_of_mem_uIcc hα t.2 (Set.uIcc_comm t₀ t.1 ▸ hs)
      rw [Set.uIcc_of_le ht.le] at hs
      dsimp [volterraOp]
      rw [hval, abs_of_nonpos (sub_nonpos.mpr hs.1), neg_sub]
      rcases lt_or_eq_of_le hs.2 with hlt | heq
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd hlt (not_lt.mpr h)]
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq.ge h), heq]
    let Ur : ℝ → ℝ := fun τ ↦ u (realIntervalProj t₀ α hα (t₀ - τ))
    have hUr : Continuous Ur := u.continuous.comp
      ((continuous_realIntervalProj t₀ α hα).comp (continuous_const.sub continuous_id))
    have h1 : (∫ s in t.1..t₀,
          (u (realIntervalProj t₀ α hα s) - L * ∫ r in s..t₀, u (realIntervalProj t₀ α hα r)) *
            Real.exp (L * (s - t.1))) =
        ∫ τ in (0 : ℝ)..(t₀ - t.1),
          (Ur τ - L * ∫ ρ in (0 : ℝ)..τ, Ur ρ) * Real.exp (L * ((t₀ - t.1) - τ)) := by
      have href := intervalIntegral.integral_comp_sub_left
        (fun s ↦
          (u (realIntervalProj t₀ α hα s) - L * ∫ r in s..t₀, u (realIntervalProj t₀ α hα r)) *
            Real.exp (L * (s - t.1))) t₀ (a := (0 : ℝ)) (b := t₀ - t.1)
      simp only [sub_zero, sub_sub_cancel] at href
      rw [← href]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      have hsub : (∫ r in (t₀ - τ)..t₀, u (realIntervalProj t₀ α hα r)) =
          ∫ ρ in (0 : ℝ)..τ, Ur ρ := by
        have hr := intervalIntegral.integral_comp_sub_left
          (fun r ↦ u (realIntervalProj t₀ α hα r)) t₀ (a := (0 : ℝ)) (b := τ)
        simpa only [sub_zero, sub_sub_cancel] using hr.symm
      rw [hsub, show (t₀ - τ) - t.1 = (t₀ - t.1) - τ by ring]
    have h2 : (∫ ρ in (0 : ℝ)..(t₀ - t.1), Ur ρ) =
        ∫ r in t.1..t₀, u (realIntervalProj t₀ α hα r) := by
      have hr := intervalIntegral.integral_comp_sub_left
        (fun r ↦ u (realIntervalProj t₀ α hα r)) t₀ (a := (0 : ℝ)) (b := t₀ - t.1)
      simpa only [sub_zero, sub_sub_cancel] using hr
    rw [hcongr, h1, integral_sub_primitive_mul_exp hUr L 0 (t₀ - t.1), h2]
    dsimp [volterraOp]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd ht (not_lt.mpr h)]; ring

private lemma integral_mul_exp_sub_right (L a b : ℝ) :
    (∫ s in a..b, L * Real.exp (L * (b - s))) = Real.exp (L * (b - a)) - 1 := by
  have hderiv : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ ↦ -Real.exp (L * (b - x))) (L * Real.exp (L * (b - s))) s := by
    intro s _
    have h1 : HasDerivAt (fun x : ℝ ↦ L * (b - x)) (L * (0 - 1)) s :=
      ((hasDerivAt_const s b).sub (hasDerivAt_id s)).const_mul L
    have h2 := ((Real.hasDerivAt_exp (L * (b - s))).comp s h1).neg
    have hval : -(Real.exp (L * (b - s)) * (L * (0 - 1))) = L * Real.exp (L * (b - s)) := by ring
    rwa [hval] at h2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id)))).intervalIntegrable a b)
  simp only [sub_self, mul_zero, Real.exp_zero] at hftc
  linarith

private lemma sub_pow_add_exp_bound {L r α : ℝ} (hL : 0 ≤ L) (hr0 : 0 ≤ r) (hrα : r ≤ α) (j : ℕ)
    (a b : ℝ) (hab : b - a = r) :
    r ^ j + L * ∫ s in a..b, (s - a) ^ j * Real.exp (L * (b - s)) ≤
      Real.exp (L * α) * r ^ j := by
  have hab_le : a ≤ b := by linarith
  have hmono : (∫ s in a..b, (s - a) ^ j * Real.exp (L * (b - s))) ≤
      ∫ s in a..b, r ^ j * Real.exp (L * (b - s)) :=
    intervalIntegral.integral_mono_on hab_le
      ((((continuous_id.sub continuous_const).pow j).mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))).intervalIntegrable a b)
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))).intervalIntegrable a b)
      fun s hs ↦ mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (sub_nonneg.mpr hs.1) (by linarith [hs.2]) j) (Real.exp_pos _).le
  have hlin : L * ∫ s in a..b, r ^ j * Real.exp (L * (b - s)) =
      (Real.exp (L * r) - 1) * r ^ j := by
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm L (r ^ j),
      mul_assoc, ← intervalIntegral.integral_const_mul L, integral_mul_exp_sub_right, hab, mul_comm]
  calc
    r ^ j + L * ∫ s in a..b, (s - a) ^ j * Real.exp (L * (b - s))
        ≤ r ^ j + L * ∫ s in a..b, r ^ j * Real.exp (L * (b - s)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hmono hL)
    _ = Real.exp (L * r) * r ^ j := by rw [hlin]; ring
    _ ≤ Real.exp (L * α) * r ^ j :=
      mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrα hL)) (pow_nonneg hr0 j)

private lemma volterraResolvent_pow_abs_le {t₀ α L : ℝ} (hα : 0 < α) (hL : 0 ≤ L) (j : ℕ)
    (t : Set.Icc (t₀ - α) (t₀ + α)) :
    (volterraResolvent hα L
      ⟨fun s : Set.Icc (t₀ - α) (t₀ + α) ↦ |s.1 - t₀| ^ j,
        (continuous_abs.comp (continuous_subtype_val.sub continuous_const)).pow j⟩) t ≤
      Real.exp (L * α) * |t.1 - t₀| ^ j := by
  dsimp [volterraResolvent]
  split_ifs with ht
  · have hcongr : (∫ s in t₀..t.1,
        |(realIntervalProj t₀ α hα s).1 - t₀| ^ j * Real.exp (L * |t.1 - s|)) =
        ∫ s in t₀..t.1, (s - t₀) ^ j * Real.exp (L * (t.1 - s)) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hval := realIntervalProj_coe_of_mem_uIcc hα t.2 hs
      rw [Set.uIcc_of_le ht] at hs
      rw [hval, abs_of_nonneg (sub_nonneg.mpr hs.1), abs_of_nonneg (sub_nonneg.mpr hs.2)]
    rw [hcongr, abs_of_nonneg (sub_nonneg.mpr ht)]
    exact sub_pow_add_exp_bound hL (sub_nonneg.mpr ht)
      ((abs_of_nonneg (sub_nonneg.mpr ht)).symm.trans_le (abs_sub_t₀_le_radius t)) j t₀ t.1 rfl
  · push Not at ht
    have hcongr : (∫ s in t.1..t₀,
        |(realIntervalProj t₀ α hα s).1 - t₀| ^ j * Real.exp (L * |t.1 - s|)) =
        ∫ s in t.1..t₀, (t₀ - s) ^ j * Real.exp (L * (s - t.1)) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hval := realIntervalProj_coe_of_mem_uIcc hα t.2 (Set.uIcc_comm t₀ t.1 ▸ hs)
      rw [Set.uIcc_of_le ht.le] at hs
      rw [hval, abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub,
        abs_of_nonpos (sub_nonpos.mpr hs.1), neg_sub]
    have href := intervalIntegral.integral_comp_sub_left
      (fun s ↦ (t₀ - s) ^ j * Real.exp (L * (s - t.1))) t₀ (a := (0 : ℝ)) (b := t₀ - t.1)
    simp only [sub_zero, sub_sub_cancel] at href
    have hcongr2 : (∫ τ in (0 : ℝ)..(t₀ - t.1), τ ^ j * Real.exp (L * ((t₀ - τ) - t.1))) =
        ∫ τ in (0 : ℝ)..(t₀ - t.1), (τ - 0) ^ j * Real.exp (L * ((t₀ - t.1) - τ)) :=
      intervalIntegral.integral_congr fun τ _ ↦ by
        rw [sub_zero, show (t₀ - τ) - t.1 = (t₀ - t.1) - τ by ring]
    rw [hcongr, ← href, hcongr2, abs_of_nonpos (sub_nonpos.mpr ht.le), neg_sub]
    exact sub_pow_add_exp_bound hL (sub_nonneg.mpr ht.le)
      ((by rw [abs_of_nonpos (sub_nonpos.mpr ht.le), neg_sub] : t₀ - t.1 = |t.1 - t₀|).trans_le
        (abs_sub_t₀_le_radius t)) j 0 (t₀ - t.1) (sub_zero _)

/-- General Volterra comparison on `[t₀ - α, t₀ + α]`: if `u` is continuous on
`[t₀ - α, t₀ + α]` and `(u - L • volterraOp hα u) t ≤ C * |t.1 - t₀|^j` with `0 ≤ L` and `0 ≤ C`,
then `u t ≤ C * Real.exp (L * α) * |t.1 - t₀|^j`. -/
theorem volterra_comparison_le {t₀ α L C : ℝ} (hα : 0 < α) (hL : 0 ≤ L) (hC : 0 ≤ C) (j : ℕ)
    (u : C(Set.Icc (t₀ - α) (t₀ + α), ℝ))
    (hu : ∀ s : Set.Icc (t₀ - α) (t₀ + α),
      (u - L • volterraOp hα u) s ≤ C * |s.1 - t₀| ^ j)
    (t : Set.Icc (t₀ - α) (t₀ + α)) :
    u t ≤ C * Real.exp (L * α) * |t.1 - t₀| ^ j := by
  let proj := realIntervalProj t₀ α hα
  let phi : C(Set.Icc (t₀ - α) (t₀ + α), ℝ) :=
    ⟨fun s ↦ |s.1 - t₀| ^ j,
      (continuous_abs.comp (continuous_subtype_val.sub continuous_const)).pow j⟩
  have hres := volterraResolvent_mono hα hL (g₁ := u - L • volterraOp hα u) (g₂ := C • phi) hu t
  rw [volterraResolvent_sub_volterraOp hα u t] at hres
  have hw_eq : (volterraResolvent hα L (C • phi)) t = C * (volterraResolvent hα L phi) t := by
    dsimp [volterraResolvent]
    split_ifs with ht
    · have hcongr : (∫ s in t₀..t.1, (C * phi (proj s)) * Real.exp (L * |t.1 - s|)) =
          C * ∫ s in t₀..t.1, phi (proj s) * Real.exp (L * |t.1 - s|) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ by ring
      rw [hcongr]; ring
    · have hcongr : (∫ s in t.1..t₀, (C * phi (proj s)) * Real.exp (L * |t.1 - s|)) =
          C * ∫ s in t.1..t₀, phi (proj s) * Real.exp (L * |t.1 - s|) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ by ring
      rw [hcongr]; ring
  rw [hw_eq] at hres
  exact hres.trans
    ((mul_le_mul_of_nonneg_left (volterraResolvent_pow_abs_le hα hL j t) hC).trans_eq (by ring))

/-- One-sided Volterra ray bound on `[0, r]`: if `0 < r`, `0 ≤ L`, `0 ≤ C`, and a continuous
function `u : [0, r] → ℝ` satisfies
`u(τ) - L * ∫ s in (0 : ℝ)..τ, u(proj s) ≤ C * τ^j` for all `τ ∈ [0, r]`,
then `u(r) ≤ C * Real.exp (L * r) * r^j`. -/
theorem volterra_ray_bound {r L C : ℝ} (hr : 0 < r) (hL : 0 ≤ L) (hC : 0 ≤ C) (j : ℕ)
    (u : C(Set.Icc (0 : ℝ) r, ℝ))
    (hu0 : 0 ≤ u ⟨0, Set.left_mem_Icc.mpr hr.le⟩)
    (hu : ∀ τ : Set.Icc (0 : ℝ) r,
      u τ - L * ∫ s in (0 : ℝ)..τ.1, u (Set.projIcc 0 r hr.le s) ≤ C * τ.1 ^ j) :
    u ⟨r, Set.right_mem_Icc.mpr hr.le⟩ ≤ C * Real.exp (L * r) * r ^ j := by
  let u' : C(Set.Icc ((0 : ℝ) - r) ((0 : ℝ) + r), ℝ) :=
    ⟨fun τ ↦ u (Set.projIcc 0 r hr.le τ.1),
      u.continuous.comp ((continuous_projIcc (h := hr.le)).comp continuous_subtype_val)⟩
  have hu' : ∀ τ : Set.Icc ((0 : ℝ) - r) ((0 : ℝ) + r),
      (u' - L • volterraOp hr u') τ ≤ C * |τ.1 - (0 : ℝ)| ^ j := by
    intro τ
    change u (Set.projIcc 0 r hr.le τ.1) - L *
      (if (0 : ℝ) ≤ τ.1 then
        ∫ s in (0 : ℝ)..τ.1, u (Set.projIcc 0 r hr.le (realIntervalProj 0 r hr s).1)
      else
        ∫ s in τ.1..(0 : ℝ), u (Set.projIcc 0 r hr.le (realIntervalProj 0 r hr s).1)) ≤
      C * |τ.1 - (0 : ℝ)| ^ j
    by_cases hτ0 : (0 : ℝ) ≤ τ.1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hτ0 h), sub_zero, abs_of_nonneg hτ0]
      have hτ_mem : τ.1 ∈ Set.Icc (0 : ℝ) r := ⟨hτ0, by linarith [τ.2.2]⟩
      have hproj_τ : Set.projIcc 0 r hr.le τ.1 = ⟨τ.1, hτ_mem⟩ :=
        Set.projIcc_of_mem hr.le hτ_mem
      have hcongr : (∫ s in (0 : ℝ)..τ.1,
            u (Set.projIcc 0 r hr.le (realIntervalProj 0 r hr s).1)) =
          ∫ s in (0 : ℝ)..τ.1, u (Set.projIcc 0 r hr.le s) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [realIntervalProj_coe_of_mem_uIcc hr τ.2 hs]
      rw [hproj_τ, hcongr]
      exact hu ⟨τ.1, hτ_mem⟩
    · push Not at hτ0
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd hτ0 (not_lt.mpr h))]
      have hτ_le : τ.1 ≤ 0 := hτ0.le
      have hproj_τ : Set.projIcc 0 r hr.le τ.1 = ⟨0, Set.left_mem_Icc.mpr hr.le⟩ :=
        Set.projIcc_of_le_left hr.le hτ_le
      have hint0 : (∫ s in τ.1..(0 : ℝ),
            u (Set.projIcc 0 r hr.le (realIntervalProj 0 r hr s).1)) =
          ∫ _ in τ.1..(0 : ℝ), u ⟨0, Set.left_mem_Icc.mpr hr.le⟩ := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        have hval := realIntervalProj_coe_of_mem_uIcc hr τ.2 (Set.uIcc_comm 0 τ.1 ▸ hs)
        rw [Set.uIcc_of_le hτ_le] at hs
        rw [hval, Set.projIcc_of_le_left hr.le hs.2]
      rw [hproj_τ, hint0, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      have h0 := hu ⟨0, Set.left_mem_Icc.mpr hr.le⟩
      simp only [intervalIntegral.integral_same, mul_zero, sub_zero] at h0
      have hLτ : 0 ≤ L * ((0 - τ.1) * u ⟨0, Set.left_mem_Icc.mpr hr.le⟩) :=
        mul_nonneg hL (mul_nonneg (by linarith) hu0)
      have hpow : C * (0 : ℝ) ^ j ≤ C * |τ.1 - 0| ^ j :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ le_rfl (abs_nonneg _) j) hC
      rw [sub_zero] at hpow
      linarith
  have hcomp := volterra_comparison_le hr hL hC j u' hu' ⟨r, by constructor <;> linarith⟩
  have hproj_r : Set.projIcc 0 r hr.le r = ⟨r, Set.right_mem_Icc.mpr hr.le⟩ :=
    Set.projIcc_of_mem hr.le (Set.right_mem_Icc.mpr hr.le)
  have hu'_r : u' ⟨r, by constructor <;> linarith⟩ = u ⟨r, Set.right_mem_Icc.mpr hr.le⟩ := by
    change u (Set.projIcc 0 r hr.le r) = _
    rw [hproj_r]
  rw [hu'_r, sub_zero, abs_of_pos hr] at hcomp
  exact hcomp

end VolterraOperators

section JetResolventBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E → E} {t₀ : ℝ} {y₀ : E} {a b L M : ℝ}

/-- Pointwise Volterra resolvent bound on `‖x t - y t‖` for `x, y ∈ H_j`. -/
theorem norm_sub_le_volterra_of_mem_jetSubspace (hf : RealPicardHyp f t₀ y₀ a b L M) {j : ℕ}
    {x y : RealPicardBase t₀ y₀ a b M}
    (hx : x ∈ realJetSubspace hf j) (hy : y ∈ realJetSubspace hf j)
    (t : Set.Icc (t₀ - picardRadius a b M) (t₀ + picardRadius a b M)) :
    ‖x t - y t‖ ≤
      (realJetBound hf j x + realJetBound hf j y) * Real.exp (L * picardRadius a b M) *
        |t.1 - t₀| ^ j := by
  let hα := hf.picardRadius_pos
  let proj := realIntervalProj t₀ (picardRadius a b M) hα
  let u : C(Set.Icc (t₀ - picardRadius a b M) (t₀ + picardRadius a b M), ℝ) :=
    ⟨fun s ↦ ‖x s - y s‖, continuous_norm.comp (x.toFun.continuous.sub y.toFun.continuous)⟩
  let C : ℝ := realJetBound hf j x + realJetBound hf j y
  have hC : 0 ≤ C := add_nonneg (realJetBound_nonneg hf j x) (realJetBound_nonneg hf j y)
  refine volterra_comparison_le hα hf.L_nonneg hC j u (fun s ↦ ?_) t
  have htri : ‖x s - y s‖ ≤
      ‖x s - realPicardOp hf x s‖ + ‖realPicardOp hf y s - y s‖ +
        ‖realPicardOp hf x s - realPicardOp hf y s‖ := by
    have h1 : x s - y s =
        (x s - realPicardOp hf x s) + (realPicardOp hf y s - y s) +
          (realPicardOp hf x s - realPicardOp hf y s) := by abel
    rw [h1]
    exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  have hp_le : ‖realPicardOp hf x s - realPicardOp hf y s‖ ≤ L * (volterraOp hα u) s := by
    have hx_int : IntervalIntegrable _ MeasureTheory.volume t₀ s.1 :=
      (continuous_realPicardIntegrand hf x).intervalIntegrable t₀ s.1
    have hy_int : IntervalIntegrable _ MeasureTheory.volume t₀ s.1 :=
      (continuous_realPicardIntegrand hf y).intervalIntegrable t₀ s.1
    have hsub_eq : realPicardOp hf x s - realPicardOp hf y s =
        ∫ r in t₀..s.1, (f (proj r).1 (x (proj r)) - f (proj r).1 (y (proj r))) := by
      rw [realPicardOp_apply_proj, realPicardOp_apply_proj, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub hx_int hy_int]
    have hLu_cont : Continuous (fun r : ℝ ↦ L * u (proj r)) :=
      continuous_const.mul
        (u.continuous.comp (continuous_realIntervalProj t₀ (picardRadius a b M) hα))
    rw [hsub_eq]
    change ‖∫ r in t₀..s.1, (f (proj r).1 (x (proj r)) - f (proj r).1 (y (proj r)))‖ ≤
      L * (if t₀ ≤ s.1 then ∫ r in t₀..s.1, u (proj r) else ∫ r in s.1..t₀, u (proj r))
    split_ifs with hs
    · have hnorm := intervalIntegral.norm_integral_le_of_norm_le hs
        (Filter.Eventually.of_forall fun r _ ↦ by
          have hmx := realPicardProj_mem_box hf x r
          have hmy := realPicardProj_mem_box hf y r
          exact hf.lipschitzOn _ hmx.1 _ hmx.2 _ hmy.2)
        (hLu_cont.intervalIntegrable (μ := MeasureTheory.volume) t₀ s.1)
      rwa [intervalIntegral.integral_const_mul] at hnorm
    · push Not at hs
      rw [← norm_neg, ← intervalIntegral.integral_symm]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le hs.le
        (Filter.Eventually.of_forall fun r _ ↦ by
          have hmx := realPicardProj_mem_box hf x r
          have hmy := realPicardProj_mem_box hf y r
          exact hf.lipschitzOn _ hmx.1 _ hmx.2 _ hmy.2)
        (hLu_cont.intervalIntegrable (μ := MeasureTheory.volume) s.1 t₀)
      rwa [intervalIntegral.integral_const_mul] at hnorm
  have hjet_x : ‖x s - realPicardOp hf x s‖ ≤ realJetBound hf j x * |s.1 - t₀| ^ j := by
    rw [norm_sub_rev]; exact norm_realPicardOp_sub_le_realJetBound hf hx s
  have hjet_y : ‖realPicardOp hf y s - y s‖ ≤ realJetBound hf j y * |s.1 - t₀| ^ j :=
    norm_realPicardOp_sub_le_realJetBound hf hy s
  change ‖x s - y s‖ - L * (volterraOp hα u) s ≤ C * |s.1 - t₀| ^ j
  exact (sub_le_sub_right (htri.trans (add_le_add (add_le_add hjet_x hjet_y) hp_le)) _).trans_eq
    (by dsimp [C]; ring)

/-- Boundedness of the weighted jet quotients `‖x t - y t‖ / |t - t₀|^j` for `x, y ∈ H_j`. -/
theorem bddAbove_realJetDist (hf : RealPicardHyp f t₀ y₀ a b L M) (j : ℕ)
    {x y : RealPicardBase t₀ y₀ a b M}
    (hx : x ∈ realJetSubspace hf j) (hy : y ∈ realJetSubspace hf j) :
    BddAbove (Set.range fun t : OffCenterReal t₀ (picardRadius a b M) ↦
      ‖x t.1 - y t.1‖ / |t.1.1 - t₀| ^ j) := by
  refine ⟨(realJetBound hf j x + realJetBound hf j y) * Real.exp (L * picardRadius a b M), ?_⟩
  rintro _ ⟨t, rfl⟩
  have hpos : 0 < |t.1.1 - t₀| ^ j := pow_pos (abs_pos.mpr (sub_ne_zero.mpr t.2)) j
  rw [div_le_iff₀ hpos]
  exact norm_sub_le_volterra_of_mem_jetSubspace hf hx hy t.1

/-- Quantitative Volterra resolvent bound on `realJetDist`: for `x, y ∈ H_j`,
`d_j(x, y) ≤ (C_j(f, x) + C_j(f, y)) * exp(L * α)`. -/
theorem realJetDist_le_jetBound (hf : RealPicardHyp f t₀ y₀ a b L M) (j : ℕ)
    {x y : RealPicardBase t₀ y₀ a b M}
    (hx : x ∈ realJetSubspace hf j) (hy : y ∈ realJetSubspace hf j) :
    realJetDist t₀ y₀ a b M j x y ≤
      (realJetBound hf j x + realJetBound hf j y) * Real.exp (L * picardRadius a b M) := by
  have : Nonempty (OffCenterReal t₀ (picardRadius a b M)) :=
    nonempty_offCenterReal hf.picardRadius_pos
  refine ciSup_le fun t ↦ ?_
  have hpos : 0 < |t.1.1 - t₀| ^ j := pow_pos (abs_pos.mpr (sub_ne_zero.mpr t.2)) j
  rw [div_le_iff₀ hpos]
  exact norm_sub_le_volterra_of_mem_jetSubspace hf hx hy t.1

/-- Pointwise distance bound `‖x t - y t‖ ≤ d_j(x, y) * |t - t₀|^j` for `x, y ∈ H_j`. -/
theorem norm_sub_le_realJetDist (hf : RealPicardHyp f t₀ y₀ a b L M) {j : ℕ}
    {x y : RealPicardBase t₀ y₀ a b M}
    (hx : x ∈ realJetSubspace hf j) (hy : y ∈ realJetSubspace hf j)
    (t : Set.Icc (t₀ - picardRadius a b M) (t₀ + picardRadius a b M)) :
    ‖x t - y t‖ ≤ realJetDist t₀ y₀ a b M j x y * |t.1 - t₀| ^ j := by
  by_cases ht : t.1 = t₀
  · rw [x.at_t₀ t ht, y.at_t₀ t ht, sub_self, norm_zero]
    exact mul_nonneg (realJetDist_nonneg hf.picardRadius_pos j x y) (pow_nonneg (abs_nonneg _) j)
  · have hpos : 0 < |t.1 - t₀| ^ j := pow_pos (abs_pos.mpr (sub_ne_zero.mpr ht)) j
    exact (div_le_iff₀ hpos).mp (le_ciSup (bddAbove_realJetDist hf j hx hy) ⟨t, ht⟩)

end JetResolventBounds

section Section32Erratum

/-- Counterexample to the extra `L ^ j` factor in Section 3.2 of `Picard-301225.tex` (lines
280–286): with `j = 1`, `t₀ = 0`, `y₀ = 0`, `a = 1`, `b = 2`, `L = 1 / 10`, `M = 2`,
`f(t, y) = y / 10 + 1`, `x(t) = 10 * (exp(t / 10) - 1)`, and `y(t) = 0`, we have `x, y ∈ H_1`,
`C_1(f, x) + C_1(f, y) = 1`, and
`(C_1(f, x) + C_1(f, y)) * (1 + L ^ 1 * (exp(L * α) - 1)) < d_1(x, y)`. -/
theorem realJetDist_erratum_counterexample :
    let f : ℝ → ℝ → ℝ := fun _ y ↦ y / 10 + 1
    ∃ (hf : RealPicardHyp f 0 (0 : ℝ) 1 2 (1 / 10) 2)
      (x y : RealPicardBase 0 (0 : ℝ) 1 2 2),
      x ∈ realJetSubspace hf 1 ∧ y ∈ realJetSubspace hf 1 ∧
        (realJetBound hf 1 x + realJetBound hf 1 y) *
          (1 + (1 / 10 : ℝ) ^ 1 * (Real.exp ((1 / 10 : ℝ) * picardRadius 1 2 2) - 1)) <
          realJetDist 0 (0 : ℝ) 1 2 2 1 x y := by
  dsimp only
  have hrad : picardRadius 1 2 2 = 1 := by simp [picardRadius_def]
  have hexp_upper : Real.exp (1 / 10 : ℝ) ≤ 112 / 100 := by
    have hb := Real.exp_bound (x := (1 / 10 : ℝ)) (by norm_num) (n := 2) (by omega)
    rw [abs_le] at hb
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    linarith [hb.2]
  have hexp_lower : (1105 / 1000 : ℝ) ≤ Real.exp (1 / 10 : ℝ) := by
    have hs := Real.sum_le_exp_of_nonneg (x := (1 / 10 : ℝ)) (by norm_num) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs
    linarith
  have hf : RealPicardHyp (fun _ (y : ℝ) ↦ y / 10 + 1) 0 0 1 2 (1 / 10) 2 :=
    { a_pos := by norm_num
      b_pos := by norm_num
      L_nonneg := by norm_num
      M_pos := by norm_num
      continuousOn := ((continuous_snd.div_const 10).add continuous_const).continuousOn
      lipschitzOn := fun _ _ y₁ _ y₂ _ ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        have hsub : (y₁ / 10 + 1) - (y₂ / 10 + 1) = (1 / 10) * (y₁ - y₂) := by ring
        rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
      norm_le := fun _ _ y hy ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hy
        rw [Real.norm_eq_abs, abs_le]
        have hy' := abs_le.mp hy
        constructor <;> linarith }
  let x : RealPicardBase 0 (0 : ℝ) 1 2 2 :=
    { toFun := ⟨fun t ↦ 10 * (Real.exp (t.1 / 10) - 1),
        continuous_const.mul ((Real.continuous_exp.comp
          (continuous_subtype_val.div_const 10)).sub continuous_const)⟩
      at_t₀ := fun t ht ↦ by
        change 10 * (Real.exp (t.1 / 10) - 1) = 0
        simp [ht]
      mem_closedBall := fun t ↦ by
        have ht : t.1 ∈ Set.Icc (-1 : ℝ) 1 :=
          ⟨by linarith [t.2.1, hrad], by linarith [t.2.2, hrad]⟩
        change ‖10 * (Real.exp (t.1 / 10) - 1) - 0‖ ≤ 2
        rw [sub_zero, Real.norm_eq_abs, abs_le]
        have hle1 : Real.exp (t.1 / 10) ≤ Real.exp (1 / 10) :=
          Real.exp_le_exp.mpr (by linarith [ht.2])
        have hge_neg : Real.exp (-1 / 10 : ℝ) ≤ Real.exp (t.1 / 10) :=
          Real.exp_le_exp.mpr (by linarith [ht.1])
        have hge_lin : (9 / 10 : ℝ) ≤ Real.exp (-1 / 10 : ℝ) := by
          linarith [Real.add_one_le_exp (-1 / 10 : ℝ)]
        constructor <;> linarith }
  let y : RealPicardBase 0 (0 : ℝ) 1 2 2 := RealPicardBase.const (by norm_num)
  have hPx : realPicardOp hf x = x := by
    ext t
    rw [realPicardOp_apply]
    have hcongr : (∫ s in (0 : ℝ)..t.1,
          (x (realIntervalProj 0 (picardRadius 1 2 2) hf.picardRadius_pos s) / 10 + 1)) =
        ∫ s in (0 : ℝ)..t.1, Real.exp (s / 10) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hval := realIntervalProj_coe_of_mem_uIcc hf.picardRadius_pos t.2 hs
      have hsub : (x (realIntervalProj 0 (picardRadius 1 2 2) hf.picardRadius_pos s) : ℝ) =
          10 * (Real.exp ((realIntervalProj 0 (picardRadius 1 2 2)
            hf.picardRadius_pos s).1 / 10) - 1) := rfl
      rw [hsub, hval]
      ring
    rw [hcongr]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t.1,
        HasDerivAt (fun r : ℝ ↦ 10 * Real.exp (r / 10)) (Real.exp (s / 10)) s := by
      intro s _
      have h1 : HasDerivAt (fun r : ℝ ↦ r / 10) (1 / 10) s := (hasDerivAt_id s).div_const 10
      have h2 := ((Real.hasDerivAt_exp (s / 10)).comp s h1).const_mul 10
      exact h2.congr_deriv (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp (continuous_id.div_const 10)).intervalIntegrable 0 t.1)
    rw [hftc]
    change 0 + (10 * Real.exp (t.1 / 10) - 10 * Real.exp (0 / 10)) = 10 * (Real.exp (t.1 / 10) - 1)
    simp; ring
  have hPy : ∀ t : Set.Icc ((0 : ℝ) - picardRadius 1 2 2) (0 + picardRadius 1 2 2),
      realPicardOp hf y t = t.1 := by
    intro t
    rw [realPicardOp_apply]
    have hcongr : (∫ s in (0 : ℝ)..t.1,
          (y (realIntervalProj 0 (picardRadius 1 2 2) hf.picardRadius_pos s) / 10 + 1)) =
        ∫ _ in (0 : ℝ)..t.1, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hy0 : (y (realIntervalProj 0 (picardRadius 1 2 2) hf.picardRadius_pos s) : ℝ) = 0 := rfl
      rw [hy0]; norm_num
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero, zero_add]
  have hx_mem : x ∈ realJetSubspace hf 1 := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    dsimp only
    rw [hPx, sub_self, norm_zero, zero_div]
  have hy_mem : y ∈ realJetSubspace hf 1 := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, rfl⟩
    dsimp only
    rw [hPy t.1]
    have hy0 : (y t.1 : ℝ) = 0 := rfl
    rw [hy0, sub_zero, Real.norm_eq_abs, pow_one,
      div_self (abs_ne_zero.mpr (by simpa using t.2))]
  have hCx : realJetBound hf 1 x = 0 := by
    have : Nonempty (OffCenterReal 0 (picardRadius 1 2 2)) :=
      nonempty_offCenterReal hf.picardRadius_pos
    simp only [realJetBound, hPx, sub_self, norm_zero, zero_div, ciSup_const]
  have hCy : realJetBound hf 1 y = 1 := by
    have : Nonempty (OffCenterReal 0 (picardRadius 1 2 2)) :=
      nonempty_offCenterReal hf.picardRadius_pos
    have hconst : (fun t : OffCenterReal 0 (picardRadius 1 2 2) ↦
        ‖realPicardOp hf y t.1 - y t.1‖ / |t.1.1 - 0| ^ 1) = fun _ ↦ 1 := by
      ext t
      rw [hPy t.1]
      have hy0 : (y t.1 : ℝ) = 0 := rfl
      rw [hy0, sub_zero, Real.norm_eq_abs, pow_one,
        div_self (abs_ne_zero.mpr (by simpa using t.2))]
    simp only [realJetBound, hconst, ciSup_const]
  have hd_ge : 10 * (Real.exp (1 / 10 : ℝ) - 1) ≤ realJetDist 0 (0 : ℝ) 1 2 2 1 x y := by
    let t₁ : OffCenterReal 0 (picardRadius 1 2 2) :=
      ⟨⟨1, by rw [hrad]; norm_num⟩, by norm_num⟩
    have hle := le_ciSup (bddAbove_realJetDist hf 1 hx_mem hy_mem) t₁
    have hy0 : (y t₁.1 : ℝ) = 0 := rfl
    have hx1 : (x t₁.1 : ℝ) = 10 * (Real.exp (1 / 10 : ℝ) - 1) := rfl
    change ‖x t₁.1 - y t₁.1‖ / |t₁.1.1 - 0| ^ 1 ≤ realJetDist 0 (0 : ℝ) 1 2 2 1 x y at hle
    rw [hx1, hy0] at hle
    have hpos : 0 ≤ 10 * (Real.exp (1 / 10 : ℝ) - 1) := by linarith
    simpa only [t₁, sub_zero, Real.norm_eq_abs, abs_of_nonneg hpos, abs_one, one_pow,
      div_one] using hle
  refine ⟨hf, x, y, hx_mem, hy_mem, ?_⟩
  rw [hCx, hCy, hrad]
  linarith

end Section32Erratum

end Papers.arxiv_2512_24283
