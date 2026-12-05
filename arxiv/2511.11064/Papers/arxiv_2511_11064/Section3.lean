module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Majumder, Nabadwip Sarkar, Molla
   Basir Ahamed, "Differential Operators, Multiple Schwarz Functions, and the Bohr Radius of
   Stable Harmonic Maps", arXiv:2511.11064, https://arxiv.org/abs/2511.11064. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11064.Section2

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Improved Bohr Inequalities for Harmonic Differential Operators with Schwarz Functions

Formalizes Section 3 of Majumder, Sarkar, and Ahamed (`arXiv:2511.11064`) on improved Bohr
inequalities for the first-order harmonic differential operators $D$ (`harmonicD`) and
$\mathscr{D}$ (`harmonicScriptD`) composed with higher-order Schwarz functions
$\omega_m \in \mathcal{B}_m$ (`Complex.IsSchwarzMapOfOrder`):

* `existsUnique_root_3_1`–`existsUnique_root_3_4` and `bohrRadius3_1`–`bohrRadius3_4`:
  existence, uniqueness, and canonical defining APIs for the sharp radii in $(0, 1)$, proved
  under standard Lean axioms via composition with the monotonicity helpers from `Section2.lean`.
* `theorem_3_1`, `theorem_3_1_sharpness`, `remark_3_1`: sharp Bohr inequality for stable
  harmonic univalent maps (via `lemma_2_1`, using the allowlisted de Branges megatheorem),
  extremal sharpness on `Complex.koebeFun` (under standard Lean axioms), and specialization to
  $\omega_m = \omega_p = \mathrm{id}$, $m = p = 1$.
* `theorem_3_2`, `theorem_3_2_sharpness`, `remark_3_2`: sharp Bohr inequality for stable
  harmonic convex maps, extremal sharpness on `Complex.convexHalfPlaneFun`, and specialization
  to $\omega_m = \omega_p = \mathrm{id}$, $m = p = 1$, all under standard Lean axioms.
* `theorem_3_3`, `theorem_3_3_sharpness`, `remark_3_3`: sharp power-sum Bohr inequality
  $|Df(\omega_m(z))|^s + |f(\omega_q(z))|^p \le 1$ for stable harmonic univalent maps (via
  `lemma_2_1`, using the allowlisted de Branges megatheorem), Koebe sharpness (under standard
  Lean axioms), and specialization to $\omega_m = \omega_q = \mathrm{id}$, $m = q = 1$, $s = 2$,
  $p = 1$.
* `theorem_3_4`, `theorem_3_4_sharpness`, `remark_3_4`: sharp power-sum Bohr inequality for
  stable harmonic convex maps, half-plane sharpness, and specialization to
  $\omega_m = \omega_q = \mathrm{id}$, $m = q = 1$, $s = 2$, $p = 1$, all under standard Lean
  axioms.

## Source correspondence

In `Majumder.tex` (`\label{Sec-3}`):

* `\label{Th-3.1}`, `\label{rmp}`: `bohrEq3_1`, `existsUnique_root_3_1`, `bohrRadius3_1`,
  `theorem_3_1`, `theorem_3_1_sharpness`; Remark 3.1: `remark_3_1`.
* `\label{Th-3.2}`, `\label{rmp2}`: `bohrEq3_2`, `existsUnique_root_3_2`, `bohrRadius3_2`,
  `theorem_3_2`, `theorem_3_2_sharpness`; Remark 3.2: `remark_3_2`.
* `\label{Th-3.3}`, `\label{rmp3}`: `bohrEq3_3`, `existsUnique_root_3_3`, `bohrRadius3_3`,
  `theorem_3_3`, `theorem_3_3_sharpness`; Remark 3.3: `remark_3_3` (the remark text writes
  `\omega_p(z) = z` for `\omega_q(z) = z` alongside $m = p = 1$, $s = 2$, matching row 1 of
  Table 3.3).
* `\label{Th-3.4}`, `\label{rmp4}`: `bohrEq3_4`, `existsUnique_root_3_4`, `bohrRadius3_4`,
  `theorem_3_4`, `theorem_3_4_sharpness`; Remark 3.4: `remark_3_4` (same remark notation
  note, matching row 1 of Table 3.4).
-/

public section

namespace Papers.arxiv_2511_11064

open Filter Metric Set
open scoped ComplexConjugate Topology

/-! ### Monotonicity, continuity, and boundary-limit helpers on `[0, 1)` -/

section RootHelpers

private lemma pow_mapsTo_Ico {m : ℕ} (hm : 1 ≤ m) :
    Set.MapsTo (fun r : ℝ ↦ r ^ m) (Ico 0 1) (Ico 0 1) :=
  fun _ hr ↦ ⟨pow_nonneg hr.1 m, pow_lt_one₀ hr.1 hr.2 (by omega)⟩

private lemma pow_strictMonoOn_Ico {m : ℕ} (hm : 1 ≤ m) :
    StrictMonoOn (fun r : ℝ ↦ r ^ m) (Ico 0 1) :=
  fun _ ha _ _ hab ↦ pow_lt_pow_left₀ hab ha.1 (by omega)

private lemma strictMonoOn_pow_comp {f : ℝ → ℝ} {s m : ℕ}
    (hf_mono : StrictMonoOn f (Ico 0 1)) (hf_nonneg : ∀ t ∈ Ico (0 : ℝ) 1, 0 ≤ f t)
    (hs : 1 ≤ s) (hm : 1 ≤ m) : StrictMonoOn (fun r : ℝ ↦ (f (r ^ m)) ^ s) (Ico 0 1) := by
  intro a ha b hb hab
  have ham := pow_mapsTo_Ico hm ha
  have hbm := pow_mapsTo_Ico hm hb
  exact pow_lt_pow_left₀ (hf_mono ham hbm (pow_strictMonoOn_Ico hm ha hb hab))
    (hf_nonneg _ ham) (by omega)

private lemma strictMonoOn_add_sub_const {f g : ℝ → ℝ} (c : ℝ)
    (hf : StrictMonoOn f (Ico 0 1)) (hg : StrictMonoOn g (Ico 0 1)) :
    StrictMonoOn (fun r : ℝ ↦ f r + g r - c) (Ico 0 1) :=
  fun _ ha _ hb hab ↦ sub_lt_sub_right (add_lt_add (hf ha hb hab) (hg ha hb hab)) c

private lemma div_one_sub_nonneg {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : 0 ≤ t / (1 - t) :=
  div_nonneg ht.1 (sub_nonneg.mpr ht.2.le)

private lemma div_one_sub_sq_nonneg {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    0 ≤ t / (1 - t) ^ 2 :=
  div_nonneg ht.1 (sq_nonneg _)

private lemma mul_one_add_div_one_sub_cube_nonneg {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    0 ≤ t * (1 + t) / (1 - t) ^ 3 :=
  div_nonneg (mul_nonneg ht.1 (by linarith [ht.1])) (pow_nonneg (sub_nonneg.mpr ht.2.le) 3)

private lemma continuousOn_div_one_sub :
    ContinuousOn (fun t : ℝ ↦ t / (1 - t)) (Ico 0 1) :=
  continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun _ ht ↦
    sub_ne_zero.mpr ht.2.ne'

private lemma continuousOn_div_one_sub_sq :
    ContinuousOn (fun t : ℝ ↦ t / (1 - t) ^ 2) (Ico 0 1) :=
  continuousOn_id.div ((continuousOn_const.sub continuousOn_id).pow 2) fun _ ht ↦
    pow_ne_zero 2 (sub_ne_zero.mpr ht.2.ne')

private lemma continuousOn_mul_one_add_div_one_sub_cube :
    ContinuousOn (fun t : ℝ ↦ t * (1 + t) / (1 - t) ^ 3) (Ico 0 1) :=
  (continuousOn_id.mul (continuousOn_const.add continuousOn_id)).div
    ((continuousOn_const.sub continuousOn_id).pow 3) fun _ ht ↦
      pow_ne_zero 3 (sub_ne_zero.mpr ht.2.ne')

private lemma continuousOn_add_sub_const {f g : ℝ → ℝ} (c : ℝ)
    (hf : ContinuousOn f (Ico 0 1)) (hg : ContinuousOn g (Ico 0 1)) :
    ContinuousOn (fun r : ℝ ↦ f r + g r - c) (Ico 0 1) :=
  (hf.add hg).sub continuousOn_const

private lemma continuousOn_pow_comp {f : ℝ → ℝ} {s m : ℕ}
    (hf : ContinuousOn f (Ico 0 1)) (hm : 1 ≤ m) :
    ContinuousOn (fun r : ℝ ↦ (f (r ^ m)) ^ s) (Ico 0 1) :=
  (hf.comp (continuous_pow m).continuousOn (pow_mapsTo_Ico hm)).pow s

private lemma tendsto_pow_nhdsLT_one {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun r : ℝ ↦ r ^ m) (𝓝[<] (1 : ℝ)) (𝓝[<] (1 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [one_pow] using
      ((continuous_pow m : Continuous fun r : ℝ ↦ r ^ m).tendsto 1).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact pow_lt_one₀ hr.1.le hr.2 (by omega)

private lemma tendsto_div_one_sub_atTop :
    Tendsto (fun t : ℝ ↦ t / (1 - t)) (𝓝[<] (1 : ℝ)) atTop := by
  have hsub : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    have hid1 : Tendsto (fun t : ℝ ↦ t) (𝓝 (1 : ℝ)) (𝓝 (1 : ℝ)) := continuousAt_id
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [sub_self] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hid1).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun _ ht ↦ sub_pos.mpr ht
  have hinv : Tendsto (fun t : ℝ ↦ (1 - t)⁻¹) (𝓝[<] (1 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsub
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) :=
    continuousAt_id.continuousWithinAt
  simpa only [div_eq_mul_inv] using hid.pos_mul_atTop zero_lt_one hinv

private lemma tendsto_div_one_sub_pow_atTop {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun r : ℝ ↦ r ^ m / (1 - r ^ m)) (𝓝[<] (1 : ℝ)) atTop :=
  tendsto_div_one_sub_atTop.comp (tendsto_pow_nhdsLT_one hm)

private lemma div_one_sub_le_div_one_sub_sq {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    t / (1 - t) ≤ t / (1 - t) ^ 2 := by
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
  have h1t_le : 1 - t ≤ 1 := by linarith [ht.1]
  have hsq : (1 - t) ^ 2 ≤ 1 - t := by nlinarith
  exact div_le_div_of_nonneg_left ht.1.le (sq_pos_of_pos h1t_pos) hsq

private lemma div_one_sub_sq_le_mul_cube {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    t / (1 - t) ^ 2 ≤ t * (1 + t) / (1 - t) ^ 3 := by
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
  have h1t_le : 1 - t ≤ 1 := by linarith [ht.1]
  have hcube : (1 - t) ^ 3 ≤ (1 - t) ^ 2 := by nlinarith [sq_nonneg (1 - t)]
  calc
    t / (1 - t) ^ 2 ≤ t * (1 + t) / (1 - t) ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith [ht.1]) (sq_nonneg _)
    _ ≤ t * (1 + t) / (1 - t) ^ 3 :=
      div_le_div_of_nonneg_left (mul_nonneg ht.1.le (by linarith [ht.1]))
        (pow_pos h1t_pos 3) hcube

private lemma tendsto_div_one_sub_sq_pow_atTop {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun r : ℝ ↦ r ^ m / (1 - r ^ m) ^ 2) (𝓝[<] (1 : ℝ)) atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_div_one_sub_pow_atTop hm)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact div_one_sub_le_div_one_sub_sq
    ⟨pow_pos hr.1 m, pow_lt_one₀ hr.1.le hr.2 (by omega)⟩

private lemma tendsto_mul_cube_pow_atTop {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun r : ℝ ↦ r ^ m * (1 + r ^ m) / (1 - r ^ m) ^ 3) (𝓝[<] (1 : ℝ)) atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_div_one_sub_sq_pow_atTop hm)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact div_one_sub_sq_le_mul_cube
    ⟨pow_pos hr.1 m, pow_lt_one₀ hr.1.le hr.2 (by omega)⟩

private lemma tendsto_pow_atTop_of_tendsto {f : ℝ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hf : Tendsto f (𝓝[<] (1 : ℝ)) atTop) :
    Tendsto (fun r : ℝ ↦ (f r) ^ s) (𝓝[<] (1 : ℝ)) atTop := by
  refine tendsto_atTop_mono' _ ?_ hf
  filter_upwards [hf.eventually (Filter.Ici_mem_atTop (1 : ℝ))] with r hr
  simpa only [pow_one] using pow_right_mono₀ hr hs

private lemma tendsto_add_nonneg_sub_const_atTop {f g : ℝ → ℝ} (c : ℝ)
    (hf : Tendsto f (𝓝[<] (1 : ℝ)) atTop) (hg : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 ≤ g r) :
    Tendsto (fun r : ℝ ↦ f r + g r - c) (𝓝[<] (1 : ℝ)) atTop :=
  tendsto_atTop_mono' _ (hg.mono fun _ h ↦ by linarith)
    (hf.atTop_add (tendsto_const_nhds (x := -c)))

private lemma rootProps_of_eqOn {G H : ℝ → ℝ} (hEq : Set.EqOn G H (Ico 0 1))
    (hcont : ContinuousOn H (Ico 0 1)) (hmono : StrictMonoOn H (Ico 0 1))
    (h0 : H 0 < 0) (htop : Tendsto H (𝓝[<] (1 : ℝ)) atTop) :
    ContinuousOn G (Ico 0 1) ∧ StrictMonoOn G (Ico 0 1) ∧ G 0 < 0 ∧
      Tendsto G (𝓝[<] (1 : ℝ)) atTop := by
  refine ⟨hcont.congr hEq, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    rw [hEq ha, hEq hb]
    exact hmono ha hb hab
  · rw [hEq (left_mem_Ico.mpr zero_lt_one)]
    exact h0
  · refine htop.congr' ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    exact (hEq hr).symm

end RootHelpers

/-! ### Defining equations, algebraic identities, and unique Bohr radii -/

section EquationsAndRadii

/-- Defining equation for the sharp radius in the SHU first-order Bohr inequality with
two Schwarz functions. -/
noncomputable def bohrEq3_1 (m p : ℕ) (r : ℝ) : ℝ :=
  r ^ m + r ^ p + r ^ (2 * m) * (4 - 3 * r ^ m + r ^ (2 * m)) / (1 - r ^ m) ^ 3 +
    (2 * r ^ (2 * p) - r ^ (3 * p)) / (1 - r ^ p) ^ 2 - 1 / 4

/-- Definitional formula for `bohrEq3_1`. -/
theorem bohrEq3_1_def (m p : ℕ) : bohrEq3_1 m p = fun r ↦
    r ^ m + r ^ p + r ^ (2 * m) * (4 - 3 * r ^ m + r ^ (2 * m)) / (1 - r ^ m) ^ 3 +
      (2 * r ^ (2 * p) - r ^ (3 * p)) / (1 - r ^ p) ^ 2 - 1 / 4 := by rfl

/-- Pointwise evaluation formula for `bohrEq3_1`. -/
@[simp, grind =]
theorem bohrEq3_1_apply (m p : ℕ) (r : ℝ) : bohrEq3_1 m p r =
    r ^ m + r ^ p + r ^ (2 * m) * (4 - 3 * r ^ m + r ^ (2 * m)) / (1 - r ^ m) ^ 3 +
      (2 * r ^ (2 * p) - r ^ (3 * p)) / (1 - r ^ p) ^ 2 - 1 / 4 := by rfl

/-- Simplified rational identity for `bohrEq3_1` whenever `1 - r ^ m ≠ 0` and
`1 - r ^ p ≠ 0`. -/
theorem bohrEq3_1_eq {m p : ℕ} {r : ℝ} (hm : 1 - r ^ m ≠ 0) (hp : 1 - r ^ p ≠ 0) :
    bohrEq3_1 m p r =
      r ^ m * (1 + r ^ m) / (1 - r ^ m) ^ 3 + r ^ p / (1 - r ^ p) ^ 2 - 1 / 4 := by
  have hm2 : r ^ (2 * m) = (r ^ m) ^ 2 := by rw [mul_comm, pow_mul]
  have hp2 : r ^ (2 * p) = (r ^ p) ^ 2 := by rw [mul_comm, pow_mul]
  have hp3 : r ^ (3 * p) = (r ^ p) ^ 3 := by rw [mul_comm, pow_mul]
  rw [bohrEq3_1_apply, hm2, hp2, hp3]
  field_simp [hm, hp]
  ring

private lemma bohrEq3_1_props {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) :
    ContinuousOn (bohrEq3_1 m p) (Ico 0 1) ∧ StrictMonoOn (bohrEq3_1 m p) (Ico 0 1) ∧
      bohrEq3_1 m p 0 < 0 ∧ Tendsto (bohrEq3_1 m p) (𝓝[<] (1 : ℝ)) atTop := by
  let G : ℝ → ℝ := fun r ↦
    r ^ m * (1 + r ^ m) / (1 - r ^ m) ^ 3 + r ^ p / (1 - r ^ p) ^ 2 - 1 / 4
  have hEq : Set.EqOn (bohrEq3_1 m p) G (Ico 0 1) := fun r hr ↦
    bohrEq3_1_eq (sub_ne_zero.mpr (pow_lt_one₀ hr.1 hr.2 (by omega)).ne')
      (sub_ne_zero.mpr (pow_lt_one₀ hr.1 hr.2 (by omega)).ne')
  refine rootProps_of_eqOn hEq ?_ ?_ ?_ ?_
  · dsimp only [G]
    simpa only [pow_one] using continuousOn_add_sub_const (1 / 4 : ℝ)
      (continuousOn_pow_comp (s := 1) continuousOn_mul_one_add_div_one_sub_cube hm)
      (continuousOn_pow_comp (s := 1) continuousOn_div_one_sub_sq hp)
  · dsimp only [G]
    simpa only [pow_one] using strictMonoOn_add_sub_const (1 / 4 : ℝ)
      (strictMonoOn_pow_comp (s := 1) mul_one_add_div_one_sub_cube_strictMono
        (fun _ ht ↦ mul_one_add_div_one_sub_cube_nonneg ht) le_rfl hm)
      (strictMonoOn_pow_comp (s := 1) div_one_sub_sq_strictMono
        (fun _ ht ↦ div_one_sub_sq_nonneg ht) le_rfl hp)
  · simp [G, zero_pow (by omega : m ≠ 0), zero_pow (by omega : p ≠ 0)]
  · refine tendsto_add_nonneg_sub_const_atTop (1 / 4) (tendsto_mul_cube_pow_atTop hm) ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    exact div_one_sub_sq_nonneg (pow_mapsTo_Ico hp hr)

/-- Existence and uniqueness of the root of `bohrEq3_1 m p r = 0` in `(0, 1)`. -/
theorem existsUnique_root_3_1 {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) :
    ∃! r : ℝ, r ∈ Ioo 0 1 ∧ bohrEq3_1 m p r = 0 :=
  have ⟨hc, hs, h0, ht⟩ := bohrEq3_1_props hm hp
  existsUnique_root_Ioo_of_continuousOn_strictMono hc hs h0 ht

/-- Canonical Bohr radius $r_{1,m,p} \in (0, 1)$ for stable harmonic univalent mappings with
two Schwarz functions of orders `m` and `p`. -/
noncomputable def bohrRadius3_1 (m p : ℕ) (hm : 1 ≤ m) (hp : 1 ≤ p) : ℝ :=
  have h := bohrEq3_1_props hm hp
  uniqueRootIoo h.1 h.2.1 h.2.2.1 h.2.2.2

/-- Membership `bohrRadius3_1 m p hm hp ∈ Set.Ioo 0 1`. -/
theorem bohrRadius3_1_mem_Ioo {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) :
    bohrRadius3_1 m p hm hp ∈ Ioo 0 1 :=
  uniqueRootIoo_mem_Ioo _ _ _ _

/-- `bohrRadius3_1 m p hm hp` satisfies `bohrEq3_1 m p r = 0`. -/
theorem bohrRadius3_1_eval_eq_zero {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) :
    bohrEq3_1 m p (bohrRadius3_1 m p hm hp) = 0 :=
  uniqueRootIoo_eval_eq_zero _ _ _ _

/-- Any root of `bohrEq3_1 m p` in `(0, 1)` equals `bohrRadius3_1 m p hm hp`. -/
theorem bohrRadius3_1_eq_of_eq_zero {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) {r : ℝ}
    (hr : r ∈ Ioo 0 1) (hGr : bohrEq3_1 m p r = 0) :
    bohrRadius3_1 m p hm hp = r :=
  uniqueRootIoo_eq_of_eq_zero _ _ _ _ hr hGr

/-- On `[0, bohrRadius3_1 m p hm hp]`, `bohrEq3_1 m p r ≤ 0`. -/
theorem bohrRadius3_1_le_zero_of_le {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ bohrRadius3_1 m p hm hp) : bohrEq3_1 m p r ≤ 0 :=
  uniqueRootIoo_le_zero_of_le _ _ _ _ hr0 hr

/-- On `(bohrRadius3_1 m p hm hp, 1)`, `0 < bohrEq3_1 m p r`. -/
theorem bohrRadius3_1_pos_of_gt {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) {r : ℝ}
    (hr : bohrRadius3_1 m p hm hp < r) (hr1 : r < 1) : 0 < bohrEq3_1 m p r :=
  uniqueRootIoo_pos_of_gt _ _ _ _ hr hr1

/-- Defining equation for the sharp radius in the SHC first-order Bohr inequality with
two Schwarz functions. -/
noncomputable def bohrEq3_2 (m p : ℕ) (r : ℝ) : ℝ :=
  r ^ m + r ^ p + (2 * r ^ (2 * m) - r ^ (3 * m)) / (1 - r ^ m) ^ 2 +
    r ^ (2 * p) / (1 - r ^ p) - 1 / 2

/-- Definitional formula for `bohrEq3_2`. -/
theorem bohrEq3_2_def (m p : ℕ) : bohrEq3_2 m p = fun r ↦
    r ^ m + r ^ p + (2 * r ^ (2 * m) - r ^ (3 * m)) / (1 - r ^ m) ^ 2 +
      r ^ (2 * p) / (1 - r ^ p) - 1 / 2 := by rfl

/-- Pointwise evaluation formula for `bohrEq3_2`. -/
@[simp, grind =]
theorem bohrEq3_2_apply (m p : ℕ) (r : ℝ) : bohrEq3_2 m p r =
    r ^ m + r ^ p + (2 * r ^ (2 * m) - r ^ (3 * m)) / (1 - r ^ m) ^ 2 +
      r ^ (2 * p) / (1 - r ^ p) - 1 / 2 := by rfl

/-- Simplified rational identity for `bohrEq3_2` whenever `1 - r ^ m ≠ 0` and
`1 - r ^ p ≠ 0`. -/
theorem bohrEq3_2_eq {m p : ℕ} {r : ℝ} (hm : 1 - r ^ m ≠ 0) (hp : 1 - r ^ p ≠ 0) :
    bohrEq3_2 m p r = r ^ m / (1 - r ^ m) ^ 2 + r ^ p / (1 - r ^ p) - 1 / 2 := by
  have hm2 : r ^ (2 * m) = (r ^ m) ^ 2 := by rw [mul_comm, pow_mul]
  have hm3 : r ^ (3 * m) = (r ^ m) ^ 3 := by rw [mul_comm, pow_mul]
  have hp2 : r ^ (2 * p) = (r ^ p) ^ 2 := by rw [mul_comm, pow_mul]
  rw [bohrEq3_2_apply, hm2, hm3, hp2]
  field_simp [hm, hp]
  ring

private lemma bohrEq3_2_props {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) :
    ContinuousOn (bohrEq3_2 m p) (Ico 0 1) ∧ StrictMonoOn (bohrEq3_2 m p) (Ico 0 1) ∧
      bohrEq3_2 m p 0 < 0 ∧ Tendsto (bohrEq3_2 m p) (𝓝[<] (1 : ℝ)) atTop := by
  let G : ℝ → ℝ := fun r ↦ r ^ m / (1 - r ^ m) ^ 2 + r ^ p / (1 - r ^ p) - 1 / 2
  have hEq : Set.EqOn (bohrEq3_2 m p) G (Ico 0 1) := fun r hr ↦
    bohrEq3_2_eq (sub_ne_zero.mpr (pow_lt_one₀ hr.1 hr.2 (by omega)).ne')
      (sub_ne_zero.mpr (pow_lt_one₀ hr.1 hr.2 (by omega)).ne')
  refine rootProps_of_eqOn hEq ?_ ?_ ?_ ?_
  · dsimp only [G]
    simpa only [pow_one] using continuousOn_add_sub_const (1 / 2 : ℝ)
      (continuousOn_pow_comp (s := 1) continuousOn_div_one_sub_sq hm)
      (continuousOn_pow_comp (s := 1) continuousOn_div_one_sub hp)
  · dsimp only [G]
    simpa only [pow_one] using strictMonoOn_add_sub_const (1 / 2 : ℝ)
      (strictMonoOn_pow_comp (s := 1) div_one_sub_sq_strictMono
        (fun _ ht ↦ div_one_sub_sq_nonneg ht) le_rfl hm)
      (strictMonoOn_pow_comp (s := 1) div_one_sub_strictMono
        (fun _ ht ↦ div_one_sub_nonneg ht) le_rfl hp)
  · simp [G, zero_pow (by omega : m ≠ 0), zero_pow (by omega : p ≠ 0)]
  · refine tendsto_add_nonneg_sub_const_atTop (1 / 2) (tendsto_div_one_sub_sq_pow_atTop hm) ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    exact div_one_sub_nonneg (pow_mapsTo_Ico hp hr)

/-- Existence and uniqueness of the root of `bohrEq3_2 m p r = 0` in `(0, 1)`. -/
theorem existsUnique_root_3_2 {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) :
    ∃! r : ℝ, r ∈ Ioo 0 1 ∧ bohrEq3_2 m p r = 0 :=
  have ⟨hc, hs, h0, ht⟩ := bohrEq3_2_props hm hp
  existsUnique_root_Ioo_of_continuousOn_strictMono hc hs h0 ht

/-- Canonical Bohr radius $r_{2,m,p} \in (0, 1)$ for stable harmonic convex mappings with two
Schwarz functions of orders `m` and `p`. -/
noncomputable def bohrRadius3_2 (m p : ℕ) (hm : 1 ≤ m) (hp : 1 ≤ p) : ℝ :=
  have h := bohrEq3_2_props hm hp
  uniqueRootIoo h.1 h.2.1 h.2.2.1 h.2.2.2

/-- Membership `bohrRadius3_2 m p hm hp ∈ Set.Ioo 0 1`. -/
theorem bohrRadius3_2_mem_Ioo {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) :
    bohrRadius3_2 m p hm hp ∈ Ioo 0 1 :=
  uniqueRootIoo_mem_Ioo _ _ _ _

/-- `bohrRadius3_2 m p hm hp` satisfies `bohrEq3_2 m p r = 0`. -/
theorem bohrRadius3_2_eval_eq_zero {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) :
    bohrEq3_2 m p (bohrRadius3_2 m p hm hp) = 0 :=
  uniqueRootIoo_eval_eq_zero _ _ _ _

/-- Any root of `bohrEq3_2 m p` in `(0, 1)` equals `bohrRadius3_2 m p hm hp`. -/
theorem bohrRadius3_2_eq_of_eq_zero {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) {r : ℝ}
    (hr : r ∈ Ioo 0 1) (hGr : bohrEq3_2 m p r = 0) :
    bohrRadius3_2 m p hm hp = r :=
  uniqueRootIoo_eq_of_eq_zero _ _ _ _ hr hGr

/-- On `[0, bohrRadius3_2 m p hm hp]`, `bohrEq3_2 m p r ≤ 0`. -/
theorem bohrRadius3_2_le_zero_of_le {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ bohrRadius3_2 m p hm hp) : bohrEq3_2 m p r ≤ 0 :=
  uniqueRootIoo_le_zero_of_le _ _ _ _ hr0 hr

/-- On `(bohrRadius3_2 m p hm hp, 1)`, `0 < bohrEq3_2 m p r`. -/
theorem bohrRadius3_2_pos_of_gt {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) {r : ℝ}
    (hr : bohrRadius3_2 m p hm hp < r) (hr1 : r < 1) : 0 < bohrEq3_2 m p r :=
  uniqueRootIoo_pos_of_gt _ _ _ _ hr hr1

/-- Defining equation for the sharp radius in the SHU power-sum Bohr inequality. -/
noncomputable def bohrEq3_3 (s m p q : ℕ) (r : ℝ) : ℝ :=
  r ^ (s * m) * (1 + r ^ m) ^ s / (1 - r ^ m) ^ (3 * s) + (r ^ q / (1 - r ^ q) ^ 2) ^ p - 1

/-- Definitional formula for `bohrEq3_3`. -/
theorem bohrEq3_3_def (s m p q : ℕ) : bohrEq3_3 s m p q = fun r ↦
    r ^ (s * m) * (1 + r ^ m) ^ s / (1 - r ^ m) ^ (3 * s) + (r ^ q / (1 - r ^ q) ^ 2) ^ p -
      1 := by rfl

/-- Pointwise evaluation formula for `bohrEq3_3`. -/
@[simp, grind =]
theorem bohrEq3_3_apply (s m p q : ℕ) (r : ℝ) : bohrEq3_3 s m p q r =
    r ^ (s * m) * (1 + r ^ m) ^ s / (1 - r ^ m) ^ (3 * s) + (r ^ q / (1 - r ^ q) ^ 2) ^ p -
      1 := by rfl

/-- Factored power form of `bohrEq3_3`. -/
theorem bohrEq3_3_eq (s m p q : ℕ) (r : ℝ) :
    bohrEq3_3 s m p q r =
      (r ^ m * (1 + r ^ m) / (1 - r ^ m) ^ 3) ^ s + (r ^ q / (1 - r ^ q) ^ 2) ^ p - 1 := by
  simp only [bohrEq3_3_apply, div_pow, mul_pow, ← pow_mul]
  rw [mul_comm s m]

private lemma bohrEq3_3_props {s m p q : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) (hp : 1 ≤ p)
    (hq : 1 ≤ q) :
    ContinuousOn (bohrEq3_3 s m p q) (Ico 0 1) ∧ StrictMonoOn (bohrEq3_3 s m p q) (Ico 0 1) ∧
      bohrEq3_3 s m p q 0 < 0 ∧ Tendsto (bohrEq3_3 s m p q) (𝓝[<] (1 : ℝ)) atTop := by
  let G : ℝ → ℝ := fun r ↦
    (r ^ m * (1 + r ^ m) / (1 - r ^ m) ^ 3) ^ s + (r ^ q / (1 - r ^ q) ^ 2) ^ p - 1
  have hEq : Set.EqOn (bohrEq3_3 s m p q) G (Ico 0 1) := fun r _ ↦ bohrEq3_3_eq s m p q r
  refine rootProps_of_eqOn hEq ?_ ?_ ?_ ?_
  · exact continuousOn_add_sub_const (1 : ℝ)
      (continuousOn_pow_comp continuousOn_mul_one_add_div_one_sub_cube hm)
      (continuousOn_pow_comp continuousOn_div_one_sub_sq hq)
  · exact strictMonoOn_add_sub_const (1 : ℝ)
      (strictMonoOn_pow_comp mul_one_add_div_one_sub_cube_strictMono
        (fun _ ht ↦ mul_one_add_div_one_sub_cube_nonneg ht) hs hm)
      (strictMonoOn_pow_comp div_one_sub_sq_strictMono
        (fun _ ht ↦ div_one_sub_sq_nonneg ht) hp hq)
  · simp [G, zero_pow (by omega : m ≠ 0), zero_pow (by omega : q ≠ 0),
      zero_pow (by omega : s ≠ 0), zero_pow (by omega : p ≠ 0)]
  · refine tendsto_add_nonneg_sub_const_atTop 1
      (tendsto_pow_atTop_of_tendsto hs (tendsto_mul_cube_pow_atTop hm)) ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    exact pow_nonneg (div_one_sub_sq_nonneg (pow_mapsTo_Ico hq hr)) p

/-- Existence and uniqueness of the root of `bohrEq3_3 s m p q r = 0` in `(0, 1)`. -/
theorem existsUnique_root_3_3 {s m p q : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) (hp : 1 ≤ p)
    (hq : 1 ≤ q) : ∃! r : ℝ, r ∈ Ioo 0 1 ∧ bohrEq3_3 s m p q r = 0 :=
  have ⟨hc, hmono, h0, ht⟩ := bohrEq3_3_props hs hm hp hq
  existsUnique_root_Ioo_of_continuousOn_strictMono hc hmono h0 ht

/-- Canonical Bohr radius $r_{3,s,m,p,q} \in (0, 1)$ for the power-sum Bohr inequality on
stable harmonic univalent mappings. -/
noncomputable def bohrRadius3_3 (s m p q : ℕ) (hs : 1 ≤ s) (hm : 1 ≤ m) (hp : 1 ≤ p)
    (hq : 1 ≤ q) : ℝ :=
  have h := bohrEq3_3_props hs hm hp hq
  uniqueRootIoo h.1 h.2.1 h.2.2.1 h.2.2.2

/-- Membership `bohrRadius3_3 s m p q hs hm hp hq ∈ Set.Ioo 0 1`. -/
theorem bohrRadius3_3_mem_Ioo {s m p q : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) (hp : 1 ≤ p)
    (hq : 1 ≤ q) : bohrRadius3_3 s m p q hs hm hp hq ∈ Ioo 0 1 :=
  uniqueRootIoo_mem_Ioo _ _ _ _

/-- `bohrRadius3_3 s m p q hs hm hp hq` satisfies `bohrEq3_3 s m p q r = 0`. -/
theorem bohrRadius3_3_eval_eq_zero {s m p q : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) (hp : 1 ≤ p)
    (hq : 1 ≤ q) : bohrEq3_3 s m p q (bohrRadius3_3 s m p q hs hm hp hq) = 0 :=
  uniqueRootIoo_eval_eq_zero _ _ _ _

/-- Any root of `bohrEq3_3 s m p q` in `(0, 1)` equals `bohrRadius3_3 s m p q hs hm hp hq`. -/
theorem bohrRadius3_3_eq_of_eq_zero {s m p q : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) (hp : 1 ≤ p)
    (hq : 1 ≤ q) {r : ℝ} (hr : r ∈ Ioo 0 1) (hGr : bohrEq3_3 s m p q r = 0) :
    bohrRadius3_3 s m p q hs hm hp hq = r :=
  uniqueRootIoo_eq_of_eq_zero _ _ _ _ hr hGr

/-- On `[0, bohrRadius3_3 s m p q hs hm hp hq]`, `bohrEq3_3 s m p q r ≤ 0`. -/
theorem bohrRadius3_3_le_zero_of_le {s m p q : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) (hp : 1 ≤ p)
    (hq : 1 ≤ q) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ bohrRadius3_3 s m p q hs hm hp hq) :
    bohrEq3_3 s m p q r ≤ 0 :=
  uniqueRootIoo_le_zero_of_le _ _ _ _ hr0 hr

/-- On `(bohrRadius3_3 s m p q hs hm hp hq, 1)`, `0 < bohrEq3_3 s m p q r`. -/
theorem bohrRadius3_3_pos_of_gt {s m p q : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) (hp : 1 ≤ p)
    (hq : 1 ≤ q) {r : ℝ} (hr : bohrRadius3_3 s m p q hs hm hp hq < r) (hr1 : r < 1) :
    0 < bohrEq3_3 s m p q r :=
  uniqueRootIoo_pos_of_gt _ _ _ _ hr hr1

/-- Defining equation for the sharp radius in the SHC power-sum Bohr inequality. -/
noncomputable def bohrEq3_4 (s m p q : ℕ) (r : ℝ) : ℝ :=
  r ^ (s * m) / (1 - r ^ m) ^ (2 * s) + (r ^ q / (1 - r ^ q)) ^ p - 1

/-- Definitional formula for `bohrEq3_4`. -/
theorem bohrEq3_4_def (s m p q : ℕ) : bohrEq3_4 s m p q = fun r ↦
    r ^ (s * m) / (1 - r ^ m) ^ (2 * s) + (r ^ q / (1 - r ^ q)) ^ p - 1 := by rfl

/-- Pointwise evaluation formula for `bohrEq3_4`. -/
@[simp, grind =]
theorem bohrEq3_4_apply (s m p q : ℕ) (r : ℝ) : bohrEq3_4 s m p q r =
    r ^ (s * m) / (1 - r ^ m) ^ (2 * s) + (r ^ q / (1 - r ^ q)) ^ p - 1 := by rfl

/-- Factored power form of `bohrEq3_4`. -/
theorem bohrEq3_4_eq (s m p q : ℕ) (r : ℝ) :
    bohrEq3_4 s m p q r = (r ^ m / (1 - r ^ m) ^ 2) ^ s + (r ^ q / (1 - r ^ q)) ^ p - 1 := by
  simp only [bohrEq3_4_apply, div_pow, ← pow_mul]
  rw [mul_comm s m]

private lemma bohrEq3_4_props {s m p q : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) (hp : 1 ≤ p)
    (hq : 1 ≤ q) :
    ContinuousOn (bohrEq3_4 s m p q) (Ico 0 1) ∧ StrictMonoOn (bohrEq3_4 s m p q) (Ico 0 1) ∧
      bohrEq3_4 s m p q 0 < 0 ∧ Tendsto (bohrEq3_4 s m p q) (𝓝[<] (1 : ℝ)) atTop := by
  let G : ℝ → ℝ := fun r ↦ (r ^ m / (1 - r ^ m) ^ 2) ^ s + (r ^ q / (1 - r ^ q)) ^ p - 1
  have hEq : Set.EqOn (bohrEq3_4 s m p q) G (Ico 0 1) := fun r _ ↦ bohrEq3_4_eq s m p q r
  refine rootProps_of_eqOn hEq ?_ ?_ ?_ ?_
  · exact continuousOn_add_sub_const (1 : ℝ)
      (continuousOn_pow_comp continuousOn_div_one_sub_sq hm)
      (continuousOn_pow_comp continuousOn_div_one_sub hq)
  · exact strictMonoOn_add_sub_const (1 : ℝ)
      (strictMonoOn_pow_comp div_one_sub_sq_strictMono
        (fun _ ht ↦ div_one_sub_sq_nonneg ht) hs hm)
      (strictMonoOn_pow_comp div_one_sub_strictMono
        (fun _ ht ↦ div_one_sub_nonneg ht) hp hq)
  · simp [G, zero_pow (by omega : m ≠ 0), zero_pow (by omega : q ≠ 0),
      zero_pow (by omega : s ≠ 0), zero_pow (by omega : p ≠ 0)]
  · refine tendsto_add_nonneg_sub_const_atTop 1
      (tendsto_pow_atTop_of_tendsto hs (tendsto_div_one_sub_sq_pow_atTop hm)) ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    exact pow_nonneg (div_one_sub_nonneg (pow_mapsTo_Ico hq hr)) p

/-- Existence and uniqueness of the root of `bohrEq3_4 s m p q r = 0` in `(0, 1)`. -/
theorem existsUnique_root_3_4 {s m p q : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) (hp : 1 ≤ p)
    (hq : 1 ≤ q) : ∃! r : ℝ, r ∈ Ioo 0 1 ∧ bohrEq3_4 s m p q r = 0 :=
  have ⟨hc, hmono, h0, ht⟩ := bohrEq3_4_props hs hm hp hq
  existsUnique_root_Ioo_of_continuousOn_strictMono hc hmono h0 ht

/-- Canonical Bohr radius $r_{4,s,m,p,q} \in (0, 1)$ for the power-sum Bohr inequality on
stable harmonic convex mappings. -/
noncomputable def bohrRadius3_4 (s m p q : ℕ) (hs : 1 ≤ s) (hm : 1 ≤ m) (hp : 1 ≤ p)
    (hq : 1 ≤ q) : ℝ :=
  have h := bohrEq3_4_props hs hm hp hq
  uniqueRootIoo h.1 h.2.1 h.2.2.1 h.2.2.2

/-- Membership `bohrRadius3_4 s m p q hs hm hp hq ∈ Set.Ioo 0 1`. -/
theorem bohrRadius3_4_mem_Ioo {s m p q : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) (hp : 1 ≤ p)
    (hq : 1 ≤ q) : bohrRadius3_4 s m p q hs hm hp hq ∈ Ioo 0 1 :=
  uniqueRootIoo_mem_Ioo _ _ _ _

/-- `bohrRadius3_4 s m p q hs hm hp hq` satisfies `bohrEq3_4 s m p q r = 0`. -/
theorem bohrRadius3_4_eval_eq_zero {s m p q : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) (hp : 1 ≤ p)
    (hq : 1 ≤ q) : bohrEq3_4 s m p q (bohrRadius3_4 s m p q hs hm hp hq) = 0 :=
  uniqueRootIoo_eval_eq_zero _ _ _ _

/-- Any root of `bohrEq3_4 s m p q` in `(0, 1)` equals `bohrRadius3_4 s m p q hs hm hp hq`. -/
theorem bohrRadius3_4_eq_of_eq_zero {s m p q : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) (hp : 1 ≤ p)
    (hq : 1 ≤ q) {r : ℝ} (hr : r ∈ Ioo 0 1) (hGr : bohrEq3_4 s m p q r = 0) :
    bohrRadius3_4 s m p q hs hm hp hq = r :=
  uniqueRootIoo_eq_of_eq_zero _ _ _ _ hr hGr

/-- On `[0, bohrRadius3_4 s m p q hs hm hp hq]`, `bohrEq3_4 s m p q r ≤ 0`. -/
theorem bohrRadius3_4_le_zero_of_le {s m p q : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) (hp : 1 ≤ p)
    (hq : 1 ≤ q) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ bohrRadius3_4 s m p q hs hm hp hq) :
    bohrEq3_4 s m p q r ≤ 0 :=
  uniqueRootIoo_le_zero_of_le _ _ _ _ hr0 hr

/-- On `(bohrRadius3_4 s m p q hs hm hp hq, 1)`, `0 < bohrEq3_4 s m p q r`. -/
theorem bohrRadius3_4_pos_of_gt {s m p q : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) (hp : 1 ≤ p)
    (hq : 1 ≤ q) {r : ℝ} (hr : bohrRadius3_4 s m p q hs hm hp hq < r) (hr1 : r < 1) :
    0 < bohrEq3_4 s m p q r :=
  uniqueRootIoo_pos_of_gt _ _ _ _ hr hr1

end EquationsAndRadii

/-! ### Main Bohr inequalities, sharpness, and specializations -/

section MainTheorems

private lemma real_pow_mem_ball {r : ℝ} {m : ℕ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hm : 1 ≤ m) :
    (r : ℂ) ^ m ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
  exact pow_lt_one₀ hr0 hr1 (by omega)

private lemma norm_harmonicD_koebeFun_real_pow {r : ℝ} {m : ℕ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hm : 1 ≤ m) :
    ‖harmonicD Complex.koebeFun ((r : ℂ) ^ m)‖ = r ^ m * (1 + r ^ m) / (1 - r ^ m) ^ 3 := by
  have ht : r ^ m ∈ Ico (0 : ℝ) 1 := ⟨pow_nonneg hr0 m, pow_lt_one₀ hr0 hr1 (by omega)⟩
  rw [harmonicD_koebeFun (real_pow_mem_ball hr0 hr1 hm),
    show (r : ℂ) ^ m * (1 + (r : ℂ) ^ m) / (1 - (r : ℂ) ^ m) ^ 3 =
      ((r ^ m * (1 + r ^ m) / (1 - r ^ m) ^ 3 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (mul_one_add_div_one_sub_cube_nonneg ht)]

private lemma norm_harmonicScriptD_koebeFun_real_pow {r : ℝ} {m : ℕ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hm : 1 ≤ m) :
    ‖harmonicScriptD Complex.koebeFun ((r : ℂ) ^ m)‖ =
      r ^ m * (1 + r ^ m) / (1 - r ^ m) ^ 3 := by
  have ht : r ^ m ∈ Ico (0 : ℝ) 1 := ⟨pow_nonneg hr0 m, pow_lt_one₀ hr0 hr1 (by omega)⟩
  rw [harmonicScriptD_koebeFun (real_pow_mem_ball hr0 hr1 hm),
    show (r : ℂ) ^ m * (1 + (r : ℂ) ^ m) / (1 - (r : ℂ) ^ m) ^ 3 =
      ((r ^ m * (1 + r ^ m) / (1 - r ^ m) ^ 3 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (mul_one_add_div_one_sub_cube_nonneg ht)]

private lemma norm_harmonicD_convexHalfPlaneFun_real_pow {r : ℝ} {m : ℕ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hm : 1 ≤ m) :
    ‖harmonicD Complex.convexHalfPlaneFun ((r : ℂ) ^ m)‖ = r ^ m / (1 - r ^ m) ^ 2 := by
  have ht : r ^ m ∈ Ico (0 : ℝ) 1 := ⟨pow_nonneg hr0 m, pow_lt_one₀ hr0 hr1 (by omega)⟩
  rw [harmonicD_convexHalfPlaneFun (real_pow_mem_ball hr0 hr1 hm),
    show (r : ℂ) ^ m / (1 - (r : ℂ) ^ m) ^ 2 =
      ((r ^ m / (1 - r ^ m) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (div_one_sub_sq_nonneg ht)]

private lemma norm_harmonicScriptD_convexHalfPlaneFun_real_pow {r : ℝ} {m : ℕ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hm : 1 ≤ m) :
    ‖harmonicScriptD Complex.convexHalfPlaneFun ((r : ℂ) ^ m)‖ =
      r ^ m / (1 - r ^ m) ^ 2 := by
  have ht : r ^ m ∈ Ico (0 : ℝ) 1 := ⟨pow_nonneg hr0 m, pow_lt_one₀ hr0 hr1 (by omega)⟩
  rw [harmonicScriptD_convexHalfPlaneFun (real_pow_mem_ball hr0 hr1 hm),
    show (r : ℂ) ^ m / (1 - (r : ℂ) ^ m) ^ 2 =
      ((r ^ m / (1 - r ^ m) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (div_one_sub_sq_nonneg ht)]

/-- Improved Bohr inequality for first-order differential operators on stable harmonic univalent
mappings with two Schwarz functions `ωm ∈ B_m` and `ωp ∈ B_p`. -/
theorem theorem_3_1 {f h g ωm ωp : ℂ → ℂ} {m p : ℕ}
    (hf : Complex.IsStableHarmonicUnivalent f)
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg0 : g 0 = 0) (hfg : Set.EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    (hωm : Complex.IsSchwarzMapOfOrder m ωm) (hωp : Complex.IsSchwarzMapOfOrder p ωp)
    {z : ℂ} (hz : ‖z‖ ≤ bohrRadius3_1 m p hωm.one_le hωp.one_le) :
    ‖harmonicD f (ωm z)‖ + bohrMajorantPair h g ‖ωp z‖ ≤ boundaryDist f ∧
      ‖harmonicScriptD f (ωm z)‖ + bohrMajorantPair h g ‖ωp z‖ ≤ boundaryDist f := by
  have hm := hωm.one_le
  have hp := hωp.one_le
  have hz_lt : ‖z‖ < 1 := hz.trans_lt (bohrRadius3_1_mem_Ioo hm hp).2
  have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz_lt
  have hzm_lt : ‖z‖ ^ m < 1 := pow_lt_one₀ (norm_nonneg z) hz_lt (by omega)
  have hzp_lt : ‖z‖ ^ p < 1 := pow_lt_one₀ (norm_nonneg z) hz_lt (by omega)
  have hωm_ball : ωm z ∈ ball (0 : ℂ) 1 := hωm.isSchwarzMap.mapsTo hz_ball
  have hωm_op : ‖ωm z‖ * (1 + ‖ωm z‖) / (1 - ‖ωm z‖) ^ 3 ≤
      ‖z‖ ^ m * (1 + ‖z‖ ^ m) / (1 - ‖z‖ ^ m) ^ 3 :=
    mul_one_add_div_one_sub_cube_mono (norm_nonneg _) (hωm.norm_le_norm_pow hz_ball) hzm_lt
  have hMaj : bohrMajorantPair h g ‖ωp z‖ ≤ ‖z‖ ^ p / (1 - ‖z‖ ^ p) ^ 2 :=
    (bohrMajorantPair_mono hh hg (norm_nonneg _) (hωp.norm_le_norm_pow hz_ball) hzp_lt).trans
      (bohrMajorantPair_le_of_shu hf hh hg hg0 hfg (pow_nonneg (norm_nonneg z) p) hzp_lt)
  have hEq := bohrRadius3_1_le_zero_of_le hm hp (norm_nonneg z) hz
  rw [bohrEq3_1_eq (sub_ne_zero.mpr hzm_lt.ne') (sub_ne_zero.mpr hzp_lt.ne')] at hEq
  have hSum : ‖z‖ ^ m * (1 + ‖z‖ ^ m) / (1 - ‖z‖ ^ m) ^ 3 +
      bohrMajorantPair h g ‖ωp z‖ ≤ boundaryDist f :=
    ((add_le_add le_rfl hMaj).trans (by linarith)).trans (quarter_le_boundaryDist_of_shu hf)
  exact ⟨(add_le_add ((norm_harmonicD_le_of_shu hf hωm_ball).trans hωm_op) le_rfl).trans hSum,
    (add_le_add ((norm_harmonicScriptD_le_of_shu hf hωm_ball).trans hωm_op) le_rfl).trans hSum⟩

/-- Sharpness of the radius `bohrRadius3_1 m p hm hp` witnessed by `Complex.koebeFun`,
`ωm z = z ^ m`, `ωp z = z ^ p`, and `z = (r : ℂ)`. -/
theorem theorem_3_1_sharpness {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) {r : ℝ}
    (hr : bohrRadius3_1 m p hm hp < r) (hr1 : r < 1) :
    Complex.IsStableHarmonicUnivalent Complex.koebeFun ∧
      Complex.IsSchwarzMapOfOrder m (fun z : ℂ ↦ z ^ m) ∧
      Complex.IsSchwarzMapOfOrder p (fun z : ℂ ↦ z ^ p) ∧
      ‖(r : ℂ)‖ = r ∧
      boundaryDist Complex.koebeFun <
        ‖harmonicD Complex.koebeFun ((r : ℂ) ^ m)‖ +
          bohrMajorantPair Complex.koebeFun (fun _ ↦ 0) ‖(r : ℂ) ^ p‖ ∧
      boundaryDist Complex.koebeFun <
        ‖harmonicScriptD Complex.koebeFun ((r : ℂ) ^ m)‖ +
          bohrMajorantPair Complex.koebeFun (fun _ ↦ 0) ‖(r : ℂ) ^ p‖ := by
  have hr0 : 0 < r := (bohrRadius3_1_mem_Ioo hm hp).1.trans hr
  have hrm1 : r ^ m < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
  have hrp1 : r ^ p < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
  have hMaj : bohrMajorantPair Complex.koebeFun (fun _ ↦ 0) ‖(r : ℂ) ^ p‖ =
      r ^ p / (1 - r ^ p) ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      bohrMajorantPair_koebeFun (pow_nonneg hr0.le p) hrp1]
  have hpos := bohrRadius3_1_pos_of_gt hm hp hr hr1
  rw [bohrEq3_1_eq (sub_ne_zero.mpr hrm1.ne') (sub_ne_zero.mpr hrp1.ne')] at hpos
  refine ⟨Complex.isStableHarmonicUnivalent_koebeFun, Complex.isSchwarzMapOfOrder_pow hm,
    Complex.isSchwarzMapOfOrder_pow hp, by simp [hr0.le], ?_, ?_⟩
  · rw [boundaryDist_koebeFun, norm_harmonicD_koebeFun_real_pow hr0.le hr1 hm, hMaj]; linarith
  · rw [boundaryDist_koebeFun, norm_harmonicScriptD_koebeFun_real_pow hr0.le hr1 hm, hMaj]
    linarith

/-- Specialization of the SHU first-order Bohr inequality to `ωm = id`, `ωp = id`, `m = 1`,
and `p = 1`. -/
theorem remark_3_1 {f h g : ℂ → ℂ} (hf : Complex.IsStableHarmonicUnivalent f)
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg0 : g 0 = 0) (hfg : Set.EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    {z : ℂ} (hz : ‖z‖ ≤ bohrRadius3_1 1 1 le_rfl le_rfl) :
    ‖harmonicD f z‖ + bohrMajorantPair h g ‖z‖ ≤ boundaryDist f ∧
      ‖harmonicScriptD f z‖ + bohrMajorantPair h g ‖z‖ ≤ boundaryDist f :=
  theorem_3_1 hf hh hg hg0 hfg Complex.isSchwarzMapOfOrder_id Complex.isSchwarzMapOfOrder_id hz

/-- Improved Bohr inequality for first-order differential operators on stable harmonic convex
mappings with two Schwarz functions `ωm ∈ B_m` and `ωp ∈ B_p`. -/
theorem theorem_3_2 {f h g ωm ωp : ℂ → ℂ} {m p : ℕ}
    (hf : Complex.IsStableHarmonicConvex f)
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg0 : g 0 = 0) (hfg : Set.EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    (hωm : Complex.IsSchwarzMapOfOrder m ωm) (hωp : Complex.IsSchwarzMapOfOrder p ωp)
    {z : ℂ} (hz : ‖z‖ ≤ bohrRadius3_2 m p hωm.one_le hωp.one_le) :
    ‖harmonicD f (ωm z)‖ + bohrMajorantPair h g ‖ωp z‖ ≤ boundaryDist f ∧
      ‖harmonicScriptD f (ωm z)‖ + bohrMajorantPair h g ‖ωp z‖ ≤ boundaryDist f := by
  have hm := hωm.one_le
  have hp := hωp.one_le
  have hz_lt : ‖z‖ < 1 := hz.trans_lt (bohrRadius3_2_mem_Ioo hm hp).2
  have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz_lt
  have hzm_lt : ‖z‖ ^ m < 1 := pow_lt_one₀ (norm_nonneg z) hz_lt (by omega)
  have hzp_lt : ‖z‖ ^ p < 1 := pow_lt_one₀ (norm_nonneg z) hz_lt (by omega)
  have hωm_ball : ωm z ∈ ball (0 : ℂ) 1 := hωm.isSchwarzMap.mapsTo hz_ball
  have hωm_op : ‖ωm z‖ / (1 - ‖ωm z‖) ^ 2 ≤ ‖z‖ ^ m / (1 - ‖z‖ ^ m) ^ 2 :=
    div_one_sub_sq_mono (norm_nonneg _) (hωm.norm_le_norm_pow hz_ball) hzm_lt
  have hMaj : bohrMajorantPair h g ‖ωp z‖ ≤ ‖z‖ ^ p / (1 - ‖z‖ ^ p) :=
    (bohrMajorantPair_mono hh hg (norm_nonneg _) (hωp.norm_le_norm_pow hz_ball) hzp_lt).trans
      (bohrMajorantPair_le_of_shc hf hh hg hg0 hfg (pow_nonneg (norm_nonneg z) p) hzp_lt)
  have hEq := bohrRadius3_2_le_zero_of_le hm hp (norm_nonneg z) hz
  rw [bohrEq3_2_eq (sub_ne_zero.mpr hzm_lt.ne') (sub_ne_zero.mpr hzp_lt.ne')] at hEq
  have hSum : ‖z‖ ^ m / (1 - ‖z‖ ^ m) ^ 2 + bohrMajorantPair h g ‖ωp z‖ ≤ boundaryDist f :=
    ((add_le_add le_rfl hMaj).trans (by linarith)).trans (half_le_boundaryDist_of_shc hf)
  exact ⟨(add_le_add ((norm_harmonicD_le_of_shc hf hωm_ball).trans hωm_op) le_rfl).trans hSum,
    (add_le_add ((norm_harmonicScriptD_le_of_shc hf hωm_ball).trans hωm_op) le_rfl).trans hSum⟩

/-- Sharpness of the radius `bohrRadius3_2 m p hm hp` witnessed by `Complex.convexHalfPlaneFun`,
`ωm z = z ^ m`, `ωp z = z ^ p`, and `z = (r : ℂ)`. -/
theorem theorem_3_2_sharpness {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) {r : ℝ}
    (hr : bohrRadius3_2 m p hm hp < r) (hr1 : r < 1) :
    Complex.IsStableHarmonicConvex Complex.convexHalfPlaneFun ∧
      Complex.IsSchwarzMapOfOrder m (fun z : ℂ ↦ z ^ m) ∧
      Complex.IsSchwarzMapOfOrder p (fun z : ℂ ↦ z ^ p) ∧
      ‖(r : ℂ)‖ = r ∧
      boundaryDist Complex.convexHalfPlaneFun <
        ‖harmonicD Complex.convexHalfPlaneFun ((r : ℂ) ^ m)‖ +
          bohrMajorantPair Complex.convexHalfPlaneFun (fun _ ↦ 0) ‖(r : ℂ) ^ p‖ ∧
      boundaryDist Complex.convexHalfPlaneFun <
        ‖harmonicScriptD Complex.convexHalfPlaneFun ((r : ℂ) ^ m)‖ +
          bohrMajorantPair Complex.convexHalfPlaneFun (fun _ ↦ 0) ‖(r : ℂ) ^ p‖ := by
  have hr0 : 0 < r := (bohrRadius3_2_mem_Ioo hm hp).1.trans hr
  have hrm1 : r ^ m < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
  have hrp1 : r ^ p < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
  have hMaj : bohrMajorantPair Complex.convexHalfPlaneFun (fun _ ↦ 0) ‖(r : ℂ) ^ p‖ =
      r ^ p / (1 - r ^ p) := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      bohrMajorantPair_convexHalfPlaneFun (pow_nonneg hr0.le p) hrp1]
  have hpos := bohrRadius3_2_pos_of_gt hm hp hr hr1
  rw [bohrEq3_2_eq (sub_ne_zero.mpr hrm1.ne') (sub_ne_zero.mpr hrp1.ne')] at hpos
  refine ⟨Complex.isStableHarmonicConvex_convexHalfPlaneFun, Complex.isSchwarzMapOfOrder_pow hm,
    Complex.isSchwarzMapOfOrder_pow hp, by simp [hr0.le], ?_, ?_⟩
  · rw [boundaryDist_convexHalfPlaneFun,
      norm_harmonicD_convexHalfPlaneFun_real_pow hr0.le hr1 hm, hMaj]; linarith
  · rw [boundaryDist_convexHalfPlaneFun,
      norm_harmonicScriptD_convexHalfPlaneFun_real_pow hr0.le hr1 hm, hMaj]; linarith

/-- Specialization of the SHC first-order Bohr inequality to `ωm = id`, `ωp = id`, `m = 1`,
and `p = 1`. -/
theorem remark_3_2 {f h g : ℂ → ℂ} (hf : Complex.IsStableHarmonicConvex f)
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg0 : g 0 = 0) (hfg : Set.EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    {z : ℂ} (hz : ‖z‖ ≤ bohrRadius3_2 1 1 le_rfl le_rfl) :
    ‖harmonicD f z‖ + bohrMajorantPair h g ‖z‖ ≤ boundaryDist f ∧
      ‖harmonicScriptD f z‖ + bohrMajorantPair h g ‖z‖ ≤ boundaryDist f :=
  theorem_3_2 hf hh hg hg0 hfg Complex.isSchwarzMapOfOrder_id Complex.isSchwarzMapOfOrder_id hz

/-- Power-sum Bohr inequality `‖Df(ωm z)‖ ^ s + ‖f(ωq z)‖ ^ p ≤ 1` and its $\mathscr{D}$
counterpart for stable harmonic univalent mappings with `1 ≤ s`, `1 ≤ p`. -/
theorem theorem_3_3 {f ωm ωq : ℂ → ℂ} {s m p q : ℕ} (hs : 1 ≤ s) (hp : 1 ≤ p)
    (hf : Complex.IsStableHarmonicUnivalent f)
    (hωm : Complex.IsSchwarzMapOfOrder m ωm) (hωq : Complex.IsSchwarzMapOfOrder q ωq)
    {z : ℂ} (hz : ‖z‖ ≤ bohrRadius3_3 s m p q hs hωm.one_le hp hωq.one_le) :
    ‖harmonicD f (ωm z)‖ ^ s + ‖f (ωq z)‖ ^ p ≤ 1 ∧
      ‖harmonicScriptD f (ωm z)‖ ^ s + ‖f (ωq z)‖ ^ p ≤ 1 := by
  have hm := hωm.one_le
  have hq := hωq.one_le
  have hz_lt : ‖z‖ < 1 := hz.trans_lt (bohrRadius3_3_mem_Ioo hs hm hp hq).2
  have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz_lt
  have hzm_lt : ‖z‖ ^ m < 1 := pow_lt_one₀ (norm_nonneg z) hz_lt (by omega)
  have hzq_lt : ‖z‖ ^ q < 1 := pow_lt_one₀ (norm_nonneg z) hz_lt (by omega)
  have hωm_ball : ωm z ∈ ball (0 : ℂ) 1 := hωm.isSchwarzMap.mapsTo hz_ball
  have hωq_ball : ωq z ∈ ball (0 : ℂ) 1 := hωq.isSchwarzMap.mapsTo hz_ball
  have hωm_op : ‖ωm z‖ * (1 + ‖ωm z‖) / (1 - ‖ωm z‖) ^ 3 ≤
      ‖z‖ ^ m * (1 + ‖z‖ ^ m) / (1 - ‖z‖ ^ m) ^ 3 :=
    mul_one_add_div_one_sub_cube_mono (norm_nonneg _) (hωm.norm_le_norm_pow hz_ball) hzm_lt
  have hf_bd : ‖f (ωq z)‖ ≤ ‖z‖ ^ q / (1 - ‖z‖ ^ q) ^ 2 :=
    ((lemma_2_3_i hf).1 (ωq z) hωq_ball).2.trans
      (div_one_sub_sq_mono (norm_nonneg _) (hωq.norm_le_norm_pow hz_ball) hzq_lt)
  have hf_pow : ‖f (ωq z)‖ ^ p ≤ (‖z‖ ^ q / (1 - ‖z‖ ^ q) ^ 2) ^ p :=
    pow_le_pow_left₀ (norm_nonneg _) hf_bd p
  have hEq := bohrRadius3_3_le_zero_of_le hs hm hp hq (norm_nonneg z) hz
  rw [bohrEq3_3_eq] at hEq
  have hSum : (‖z‖ ^ m * (1 + ‖z‖ ^ m) / (1 - ‖z‖ ^ m) ^ 3) ^ s + ‖f (ωq z)‖ ^ p ≤ 1 :=
    (add_le_add le_rfl hf_pow).trans (by linarith)
  exact ⟨(add_le_add (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_harmonicD_le_of_shu hf hωm_ball).trans hωm_op) s) le_rfl).trans hSum,
    (add_le_add (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_harmonicScriptD_le_of_shu hf hωm_ball).trans hωm_op) s) le_rfl).trans hSum⟩

/-- Sharpness of the radius `bohrRadius3_3 s m p q hs hm hp hq` witnessed by `Complex.koebeFun`,
`ωm z = z ^ m`, `ωq z = z ^ q`, and `z = (r : ℂ)`. -/
theorem theorem_3_3_sharpness {s m p q : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) (hp : 1 ≤ p)
    (hq : 1 ≤ q) {r : ℝ} (hr : bohrRadius3_3 s m p q hs hm hp hq < r) (hr1 : r < 1) :
    Complex.IsStableHarmonicUnivalent Complex.koebeFun ∧
      Complex.IsSchwarzMapOfOrder m (fun z : ℂ ↦ z ^ m) ∧
      Complex.IsSchwarzMapOfOrder q (fun z : ℂ ↦ z ^ q) ∧
      ‖(r : ℂ)‖ = r ∧
      (1 : ℝ) < ‖harmonicD Complex.koebeFun ((r : ℂ) ^ m)‖ ^ s +
        ‖Complex.koebeFun ((r : ℂ) ^ q)‖ ^ p ∧
      (1 : ℝ) < ‖harmonicScriptD Complex.koebeFun ((r : ℂ) ^ m)‖ ^ s +
        ‖Complex.koebeFun ((r : ℂ) ^ q)‖ ^ p := by
  have hr0 : 0 < r := (bohrRadius3_3_mem_Ioo hs hm hp hq).1.trans hr
  have hrq1 : r ^ q < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
  have hK : ‖Complex.koebeFun ((r : ℂ) ^ q)‖ = r ^ q / (1 - r ^ q) ^ 2 := by
    rw [Complex.koebeFun_apply,
      show (r : ℂ) ^ q / (1 - (r : ℂ) ^ q) ^ 2 =
        ((r ^ q / (1 - r ^ q) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real,
      Real.norm_of_nonneg (div_one_sub_sq_nonneg ⟨pow_nonneg hr0.le q, hrq1⟩)]
  have hpos := bohrRadius3_3_pos_of_gt hs hm hp hq hr hr1
  rw [bohrEq3_3_eq] at hpos
  refine ⟨Complex.isStableHarmonicUnivalent_koebeFun, Complex.isSchwarzMapOfOrder_pow hm,
    Complex.isSchwarzMapOfOrder_pow hq, by simp [hr0.le], ?_, ?_⟩
  · rw [norm_harmonicD_koebeFun_real_pow hr0.le hr1 hm, hK]; linarith
  · rw [norm_harmonicScriptD_koebeFun_real_pow hr0.le hr1 hm, hK]; linarith

/-- Specialization of the SHU power-sum Bohr inequality to `ωm = id`, `ωq = id`, `m = q = 1`,
`s = 2`, and `p = 1`. -/
theorem remark_3_3 {f : ℂ → ℂ} (hf : Complex.IsStableHarmonicUnivalent f) {z : ℂ}
    (hz : ‖z‖ ≤ bohrRadius3_3 2 1 1 1 (by decide) le_rfl le_rfl le_rfl) :
    ‖harmonicD f z‖ ^ 2 + ‖f z‖ ≤ 1 ∧ ‖harmonicScriptD f z‖ ^ 2 + ‖f z‖ ≤ 1 := by
  simpa only [pow_one, id_eq] using theorem_3_3 (by decide : 1 ≤ 2) (le_rfl : 1 ≤ 1) hf
    Complex.isSchwarzMapOfOrder_id Complex.isSchwarzMapOfOrder_id hz

/-- Power-sum Bohr inequality `‖Df(ωm z)‖ ^ s + ‖f(ωq z)‖ ^ p ≤ 1` and its $\mathscr{D}$
counterpart for stable harmonic convex mappings with `1 ≤ s`, `1 ≤ p`. -/
theorem theorem_3_4 {f ωm ωq : ℂ → ℂ} {s m p q : ℕ} (hs : 1 ≤ s) (hp : 1 ≤ p)
    (hf : Complex.IsStableHarmonicConvex f)
    (hωm : Complex.IsSchwarzMapOfOrder m ωm) (hωq : Complex.IsSchwarzMapOfOrder q ωq)
    {z : ℂ} (hz : ‖z‖ ≤ bohrRadius3_4 s m p q hs hωm.one_le hp hωq.one_le) :
    ‖harmonicD f (ωm z)‖ ^ s + ‖f (ωq z)‖ ^ p ≤ 1 ∧
      ‖harmonicScriptD f (ωm z)‖ ^ s + ‖f (ωq z)‖ ^ p ≤ 1 := by
  have hm := hωm.one_le
  have hq := hωq.one_le
  have hz_lt : ‖z‖ < 1 := hz.trans_lt (bohrRadius3_4_mem_Ioo hs hm hp hq).2
  have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz_lt
  have hzm_lt : ‖z‖ ^ m < 1 := pow_lt_one₀ (norm_nonneg z) hz_lt (by omega)
  have hzq_lt : ‖z‖ ^ q < 1 := pow_lt_one₀ (norm_nonneg z) hz_lt (by omega)
  have hωm_ball : ωm z ∈ ball (0 : ℂ) 1 := hωm.isSchwarzMap.mapsTo hz_ball
  have hωq_ball : ωq z ∈ ball (0 : ℂ) 1 := hωq.isSchwarzMap.mapsTo hz_ball
  have hωm_op : ‖ωm z‖ / (1 - ‖ωm z‖) ^ 2 ≤ ‖z‖ ^ m / (1 - ‖z‖ ^ m) ^ 2 :=
    div_one_sub_sq_mono (norm_nonneg _) (hωm.norm_le_norm_pow hz_ball) hzm_lt
  have hf_bd : ‖f (ωq z)‖ ≤ ‖z‖ ^ q / (1 - ‖z‖ ^ q) :=
    ((lemma_2_3_ii hf).1 (ωq z) hωq_ball).2.trans
      (div_one_sub_mono (norm_nonneg _) (hωq.norm_le_norm_pow hz_ball) hzq_lt)
  have hf_pow : ‖f (ωq z)‖ ^ p ≤ (‖z‖ ^ q / (1 - ‖z‖ ^ q)) ^ p :=
    pow_le_pow_left₀ (norm_nonneg _) hf_bd p
  have hEq := bohrRadius3_4_le_zero_of_le hs hm hp hq (norm_nonneg z) hz
  rw [bohrEq3_4_eq] at hEq
  have hSum : (‖z‖ ^ m / (1 - ‖z‖ ^ m) ^ 2) ^ s + ‖f (ωq z)‖ ^ p ≤ 1 :=
    (add_le_add le_rfl hf_pow).trans (by linarith)
  exact ⟨(add_le_add (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_harmonicD_le_of_shc hf hωm_ball).trans hωm_op) s) le_rfl).trans hSum,
    (add_le_add (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_harmonicScriptD_le_of_shc hf hωm_ball).trans hωm_op) s) le_rfl).trans hSum⟩

/-- Sharpness of the radius `bohrRadius3_4 s m p q hs hm hp hq` witnessed by
`Complex.convexHalfPlaneFun`, `ωm z = z ^ m`, `ωq z = z ^ q`, and `z = (r : ℂ)`. -/
theorem theorem_3_4_sharpness {s m p q : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) (hp : 1 ≤ p)
    (hq : 1 ≤ q) {r : ℝ} (hr : bohrRadius3_4 s m p q hs hm hp hq < r) (hr1 : r < 1) :
    Complex.IsStableHarmonicConvex Complex.convexHalfPlaneFun ∧
      Complex.IsSchwarzMapOfOrder m (fun z : ℂ ↦ z ^ m) ∧
      Complex.IsSchwarzMapOfOrder q (fun z : ℂ ↦ z ^ q) ∧
      ‖(r : ℂ)‖ = r ∧
      (1 : ℝ) < ‖harmonicD Complex.convexHalfPlaneFun ((r : ℂ) ^ m)‖ ^ s +
        ‖Complex.convexHalfPlaneFun ((r : ℂ) ^ q)‖ ^ p ∧
      (1 : ℝ) < ‖harmonicScriptD Complex.convexHalfPlaneFun ((r : ℂ) ^ m)‖ ^ s +
        ‖Complex.convexHalfPlaneFun ((r : ℂ) ^ q)‖ ^ p := by
  have hr0 : 0 < r := (bohrRadius3_4_mem_Ioo hs hm hp hq).1.trans hr
  have hrq1 : r ^ q < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
  have hL : ‖Complex.convexHalfPlaneFun ((r : ℂ) ^ q)‖ = r ^ q / (1 - r ^ q) := by
    rw [Complex.convexHalfPlaneFun_apply,
      show (r : ℂ) ^ q / (1 - (r : ℂ) ^ q) =
        ((r ^ q / (1 - r ^ q) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (div_one_sub_nonneg ⟨pow_nonneg hr0.le q, hrq1⟩)]
  have hpos := bohrRadius3_4_pos_of_gt hs hm hp hq hr hr1
  rw [bohrEq3_4_eq] at hpos
  refine ⟨Complex.isStableHarmonicConvex_convexHalfPlaneFun, Complex.isSchwarzMapOfOrder_pow hm,
    Complex.isSchwarzMapOfOrder_pow hq, by simp [hr0.le], ?_, ?_⟩
  · rw [norm_harmonicD_convexHalfPlaneFun_real_pow hr0.le hr1 hm, hL]; linarith
  · rw [norm_harmonicScriptD_convexHalfPlaneFun_real_pow hr0.le hr1 hm, hL]; linarith

/-- Specialization of the SHC power-sum Bohr inequality to `ωm = id`, `ωq = id`, `m = q = 1`,
`s = 2`, and `p = 1`. -/
theorem remark_3_4 {f : ℂ → ℂ} (hf : Complex.IsStableHarmonicConvex f) {z : ℂ}
    (hz : ‖z‖ ≤ bohrRadius3_4 2 1 1 1 (by decide) le_rfl le_rfl le_rfl) :
    ‖harmonicD f z‖ ^ 2 + ‖f z‖ ≤ 1 ∧ ‖harmonicScriptD f z‖ ^ 2 + ‖f z‖ ≤ 1 := by
  simpa only [pow_one, id_eq] using theorem_3_4 (by decide : 1 ≤ 2) (le_rfl : 1 ≤ 1) hf
    Complex.isSchwarzMapOfOrder_id Complex.isSchwarzMapOfOrder_id hz

end MainTheorems

end Papers.arxiv_2511_11064
