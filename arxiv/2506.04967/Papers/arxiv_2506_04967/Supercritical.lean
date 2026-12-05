module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudianor O. Alves, Rui Ding, Chao Ji,
   "Existence and multiplicity of normalized solutions for the generalized
   Kadomtsev-Petviashvili equation in $\mathbb{R}^2$", arXiv:2506.04967,
   https://arxiv.org/abs/2506.04967. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Connected.PathConnected
public import Papers.arxiv_2506_04967.Defs
public import TauCeti.Topology.Algebra.Module.WeakSpace

import PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding.FractionalCompactness
import PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding.Pohozaev
import PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding.ProfileSplitting

/-!
# $L^2$-Supercritical Mountain-Pass Geometry (`arXiv:2506.04967v1`, Section 4 Part 1)

Formalizes the Section 4 mountain-pass geometry, scaling limits, and Jeanjean
Palais--Smale--Pohozaev sequence construction (Lemmas 4.1, 4.2, and 4.5) of Alves, Ding, and Ji
(`arXiv:2506.04967v1`) in the $L^2$-supercritical pure-power regime `10 / 3 < q < 6` under
standard Lean axioms (Lemmas 4.3, 4.4, 4.6--4.9 and Theorem 1.3 follow in
`Papers.arxiv_2506_04967.SupercriticalGroundState`):

* Auxiliary scaled energy functional `tildePowerEnergy` (`\tilde{J}(u, t) = J(\mathcal{H}(u, t))`),
  Pohozaev functional `powerPohozaev` (`P(u)`), Pohozaev manifold `pohozaevSet` (`\mathcal{P}(a)`),
  and geometric sets `supercritSetA`, `supercritSetB`, `supercritSetC`.
* **Lemma 4.1**: anisotropic scaling limits `supercritical_scaling_limits`.
* **Lemma 4.2**: mountain-pass geometry `supercritical_mountain_pass_geometry`.
* **Lemma 4.5**: path-connectedness of `supercritSetA` and `supercritSetC` and
  endpoint independence of `gammaLevel` (`isPathConnected_supercritSetA`,
  `isPathConnected_supercritSetC`, `gammaLevel_eq_of_mem_AC`).
* Jeanjean minimax level `gammaLevel`, equality `augSphereMountainPassLevel_eq_gammaLevel`, and
  Palais--Smale--Pohozaev sequence `exists_jeanjean_ps_seq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_04967

open Filter MeasureTheory Metric Set PlanarKP TauCeti TauCeti.PlanarKPEnergy Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Real

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-! ### Section 4 definitions: scaled functional, Pohozaev manifold, and mountain-pass sets -/

/-- The auxiliary scaled pure-power functional `\tilde{J}(u, t) = J(\mathcal{H}(u, t))` on
`PlanarKPEnergy × ℝ` (Section 4, line 573). -/
def tildePowerEnergy (q : ℝ) (p : PlanarKPEnergy × ℝ) : ℝ :=
  powerEnergy q (kpScale p.1 p.2)

/-- Definitional unfolding lemma for `tildePowerEnergy`. -/
theorem tildePowerEnergy_def (q : ℝ) (p : PlanarKPEnergy × ℝ) :
    tildePowerEnergy q p = powerEnergy q (kpScale p.1 p.2) := by rfl

/-- Evaluation of `tildePowerEnergy` on a pair `(u, t)`. -/
@[simp] theorem tildePowerEnergy_mk (q : ℝ) (u : PlanarKPEnergy) (t : ℝ) :
    tildePowerEnergy q (u, t) = powerEnergy q (kpScale u t) := by rfl

/-- Restricting `tildePowerEnergy q` to `t = 0` recovers `powerEnergy q`. -/
theorem tildePowerEnergy_zero_snd (q : ℝ) (u : PlanarKPEnergy) :
    tildePowerEnergy q (u, 0) = powerEnergy q u := by
  rw [tildePowerEnergy_mk, kpScale_zero]

/-- Joint $C^1$ regularity of `tildePowerEnergy q` on `PlanarKPEnergy × ℝ` for `2 < q < 6`. -/
theorem contDiff_tildePowerEnergy {q : ℝ} (hq2 : 2 < q) (hq6 : q < 6) :
    ContDiff ℝ 1 (tildePowerEnergy q) := by
  have heq : tildePowerEnergy q =
      fun p : PlanarKPEnergy × ℝ ↦ kpCombinedFunctional 1 0 q q (kpScale p.1 p.2) := by
    ext ⟨u, t⟩
    rw [tildePowerEnergy_mk, powerEnergy_eq_kpCombinedFunctional hq2 hq6]
  rw [heq]
  exact contDiff_kpCombinedFunctional_kpScale 1 0 hq2 le_rfl hq6

/-- $C^1$ regularity of `powerEnergy q` on `PlanarKPEnergy` for `2 < q < 6`. -/
theorem contDiff_powerEnergy {q : ℝ} (hq2 : 2 < q) (hq6 : q < 6) :
    ContDiff ℝ 1 (powerEnergy q) := by
  rw [powerEnergy_eq_kpCombinedFunctional hq2 hq6]
  exact contDiff_kpCombinedFunctional 1 0 hq2 le_rfl hq6

/-- Continuity of `powerEnergy q` on `PlanarKPEnergy` for `2 < q < 6`. -/
theorem continuous_powerEnergy {q : ℝ} (hq2 : 2 < q) (hq6 : q < 6) :
    Continuous (powerEnergy q) :=
  (contDiff_powerEnergy hq2 hq6).continuous

/-- The pure-power KP-II Pohozaev functional
`P(u) = (2 / 3) * ‖u‖₀² - ((q - 2) / q) * ∫_{ℝ²} |u|^q` (`\eqref{EQ111**}`, lines 694, 796). -/
def powerPohozaev (q : ℝ) (u : PlanarKPEnergy) : ℝ :=
  (2 / 3 : ℝ) * homoNormSq u - ((q - 2) / q) * ∫ z : E₂, |u.val z| ^ q

/-- Definitional unfolding lemma for `powerPohozaev`. -/
theorem powerPohozaev_def (q : ℝ) (u : PlanarKPEnergy) :
    powerPohozaev q u =
      (2 / 3 : ℝ) * homoNormSq u - ((q - 2) / q) * ∫ z : E₂, |u.val z| ^ q := by rfl

/-- `powerPohozaev q 0 = 0` for `0 < q`. -/
@[simp] theorem powerPohozaev_zero {q : ℝ} (hq : 0 < q) : powerPohozaev q 0 = 0 := by
  simp [powerPohozaev_def, Real.zero_rpow hq.ne']

/-- Spatial translation invariance of `powerPohozaev q`. -/
theorem powerPohozaev_translate (q : ℝ) (z : E₂) (u : PlanarKPEnergy) :
    powerPohozaev q (translate z u) = powerPohozaev q u := by
  rw [powerPohozaev_def, powerPohozaev_def, homoNormSq_translate, integral_abs_rpow_translate]

/-- Anisotropic scaling formula for `powerPohozaev q (kpScale u t)` (`2 ≤ q ≤ 6`, line 843). -/
theorem powerPohozaev_kpScale {q : ℝ} (hq2 : 2 ≤ q) (hq6 : q ≤ 6) (u : PlanarKPEnergy) (t : ℝ) :
    powerPohozaev q (kpScale u t) =
      (2 / 3 : ℝ) * Real.exp (4 / 3 * t) * homoNormSq u -
        ((q - 2) / q) * Real.exp ((q - 2) * t) * ∫ z : E₂, |u.val z| ^ q := by
  rw [powerPohozaev_def, homoNormSq_kpScale, integral_abs_rpow_kpScale hq2 hq6 u t]
  ring

/-- Continuity of `powerPohozaev q` on `PlanarKPEnergy` for `2 < q < 6`. -/
theorem continuous_powerPohozaev {q : ℝ} (hq2 : 2 < q) (hq6 : q < 6) :
    Continuous (powerPohozaev q) := by
  have heq : powerPohozaev q = fun u : PlanarKPEnergy ↦
      (2 / 3 : ℝ) * homoNormSq u - ((q - 2) / q) * ∫ z : E₂, |u.val z| ^ q := rfl
  rw [heq]
  exact (continuous_const.mul continuous_homoNormSq).sub
    (continuous_const.mul (contDiff_integral_abs_rpow hq2 hq6).continuous)

/-- Fiberwise scaling derivative `HasDerivAt (s ↦ powerEnergy q (kpScale u s))` equals
`powerPohozaev q (kpScale u t)` (`2 < q < 6`, line 847). -/
theorem hasDerivAt_powerEnergy_kpScale {q : ℝ} (hq2 : 2 < q) (hq6 : q < 6)
    (u : PlanarKPEnergy) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ powerEnergy q (kpScale u s))
      (powerPohozaev q (kpScale u t)) t := by
  rw [powerEnergy_eq_kpCombinedFunctional hq2 hq6]
  refine (hasDerivAt_kpCombinedFunctional_kpScale 1 0 hq2 le_rfl hq6 u t).congr_deriv ?_
  rw [powerPohozaev_def]
  ring

/-- Formula `deriv (s ↦ powerEnergy q (kpScale u s)) t = powerPohozaev q (kpScale u t)`
(lines 686--695, 847). -/
theorem deriv_powerEnergy_kpScale {q : ℝ} (hq2 : 2 < q) (hq6 : q < 6)
    (u : PlanarKPEnergy) (t : ℝ) :
    deriv (fun s : ℝ ↦ powerEnergy q (kpScale u s)) t = powerPohozaev q (kpScale u t) :=
  (hasDerivAt_powerEnergy_kpScale hq2 hq6 u t).deriv

/-- The Pohozaev constraint set `\mathcal{P}(a) = {u ∈ S(a) : P(u) = 0}` (line 792). -/
def pohozaevSet (q a : ℝ) : Set PlanarKPEnergy :=
  {u ∈ sphere a | powerPohozaev q u = 0}

/-- Definitional unfolding lemma for `pohozaevSet`. -/
theorem pohozaevSet_def (q a : ℝ) :
    pohozaevSet q a = {u ∈ sphere a | powerPohozaev q u = 0} := by rfl

/-- Membership characterization for `pohozaevSet q a`. -/
@[simp] theorem mem_pohozaevSet_iff {q a : ℝ} {u : PlanarKPEnergy} :
    u ∈ pohozaevSet q a ↔ u ∈ sphere a ∧ powerPohozaev q u = 0 := by rfl

/-- The sublevel set `A = {u ∈ S(a) : ‖u‖₀² ≤ K}` of **Lemma 4.2** and **Lemma 4.5**
(lines 629, 820). -/
def supercritSetA (a K : ℝ) : Set PlanarKPEnergy :=
  {u ∈ sphere a | homoNormSq u ≤ K}

/-- Definitional unfolding lemma for `supercritSetA`. -/
theorem supercritSetA_def (a K : ℝ) :
    supercritSetA a K = {u ∈ sphere a | homoNormSq u ≤ K} := by rfl

/-- Membership characterization for `supercritSetA a K`. -/
@[simp] theorem mem_supercritSetA_iff {a K : ℝ} {u : PlanarKPEnergy} :
    u ∈ supercritSetA a K ↔ u ∈ sphere a ∧ homoNormSq u ≤ K := by rfl

/-- The sphere slice `B = {u ∈ S(a) : ‖u‖₀² = 2 K}` of **Lemma 4.2** (line 633). -/
def supercritSetB (a K : ℝ) : Set PlanarKPEnergy :=
  {u ∈ sphere a | homoNormSq u = 2 * K}

/-- Definitional unfolding lemma for `supercritSetB`. -/
theorem supercritSetB_def (a K : ℝ) :
    supercritSetB a K = {u ∈ sphere a | homoNormSq u = 2 * K} := by rfl

/-- Membership characterization for `supercritSetB a K`. -/
@[simp] theorem mem_supercritSetB_iff {a K : ℝ} {u : PlanarKPEnergy} :
    u ∈ supercritSetB a K ↔ u ∈ sphere a ∧ homoNormSq u = 2 * K := by rfl

/-- The supercritical negative-energy set
`\mathcal{C} = {u ∈ S(a) : 2 K ≤ ‖u‖₀² ∧ J(u) ≤ 0}` of **Lemma 4.5** (line 821). -/
def supercritSetC (q a K : ℝ) : Set PlanarKPEnergy :=
  {u ∈ sphere a | 2 * K ≤ homoNormSq u ∧ powerEnergy q u ≤ 0}

/-- Definitional unfolding lemma for `supercritSetC`. -/
theorem supercritSetC_def (q a K : ℝ) :
    supercritSetC q a K = {u ∈ sphere a | 2 * K ≤ homoNormSq u ∧ powerEnergy q u ≤ 0} := by rfl

/-- Membership characterization for `supercritSetC q a K`. -/
@[simp] theorem mem_supercritSetC_iff {q a K : ℝ} {u : PlanarKPEnergy} :
    u ∈ supercritSetC q a K ↔ u ∈ sphere a ∧ 2 * K ≤ homoNormSq u ∧ powerEnergy q u ≤ 0 := by rfl

/-! ### Lemma 4.1: Anisotropic scaling limits -/

private lemma tendsto_exp_const_mul_atBot {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ Real.exp (c * t)) atBot (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hc)

private lemma tendsto_exp_const_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ Real.exp (c * t)) atTop atTop :=
  Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)

/-- **Lemma 4.1** (`\label{M1}`, lines 580--619):
For `10 / 3 < q < 6`, `0 < a`, and `u ∈ sphere a`, under the mass-preserving scaling
`\mathcal{H}(u, t) = kpScale u t`:
(i) as `t → -∞`, `homoNormSq (kpScale u t) → 0` and `powerEnergy q (kpScale u t) → 0`;
(ii) as `t → +∞`, `homoNormSq (kpScale u t) → +∞` and `powerEnergy q (kpScale u t) → -∞`. -/
theorem supercritical_scaling_limits {q a : ℝ} (hq10 : 10 / 3 < q) (hq6 : q < 6) (ha : 0 < a)
    {u : PlanarKPEnergy} (hu : u ∈ sphere a) :
    (Tendsto (fun t : ℝ ↦ homoNormSq (kpScale u t)) atBot (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ powerEnergy q (kpScale u t)) atBot (𝓝 0)) ∧
    (Tendsto (fun t : ℝ ↦ homoNormSq (kpScale u t)) atTop atTop ∧
      Tendsto (fun t : ℝ ↦ powerEnergy q (kpScale u t)) atTop atBot) := by
  have hu_ne : u ≠ 0 := ne_zero_of_mem_sphere ha hu
  have hH_pos : 0 < homoNormSq u := homoNormSq_pos_of_ne_zero hu_ne
  have hq2 : 2 ≤ q := by linarith
  have hI_pos : 0 < ∫ z : E₂, |u.val z| ^ q := integral_abs_rpow_val_pos hu_ne hq2 hq6.le
  refine ⟨⟨tendsto_homoNormSq_kpScale_atBot u, ?_⟩, ⟨?_, ?_⟩⟩
  · simp_rw [powerEnergy_kpScale hq2 hq6.le u]
    have h1 : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.exp (4 / 3 * t) * homoNormSq u)
        atBot (𝓝 0) := by
      simpa using ((tendsto_exp_const_mul_atBot (by norm_num : (0 : ℝ) < 4 / 3)).const_mul
        (1 / 2 : ℝ)).mul_const (homoNormSq u)
    have h2 : Tendsto (fun t : ℝ ↦ (1 / q) * Real.exp ((q - 2) * t) * ∫ z : E₂, |u.val z| ^ q)
        atBot (𝓝 0) := by
      simpa using ((tendsto_exp_const_mul_atBot (by linarith : 0 < q - 2)).const_mul
        (1 / q)).mul_const (∫ z : E₂, |u.val z| ^ q)
    simpa using h1.sub h2
  · simp_rw [homoNormSq_kpScale u]
    exact (tendsto_exp_const_mul_atTop (by norm_num : (0 : ℝ) < 4 / 3)).atTop_mul_const hH_pos
  · have hq0 : 0 < q := by linarith
    let c₀ : ℝ := (1 / (2 * q)) * ∫ z : E₂, |u.val z| ^ q
    have hc₀ : 0 < c₀ := by positivity
    have hdec : Tendsto (fun t : ℝ ↦
        (1 / 2 : ℝ) * Real.exp ((4 / 3 - (q - 2)) * t) * homoNormSq u -
          (1 / q) * ∫ z : E₂, |u.val z| ^ q)
        atTop (𝓝 (-(1 / q) * ∫ z : E₂, |u.val z| ^ q)) := by
      have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp ((4 / 3 - (q - 2)) * t)) atTop (𝓝 0) := by
        have hneg : 4 / 3 - (q - 2) < 0 := by linarith
        exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)
      have hterm : Tendsto (fun t : ℝ ↦
          (1 / 2 : ℝ) * Real.exp ((4 / 3 - (q - 2)) * t) * homoNormSq u) atTop (𝓝 0) := by
        simpa using (hexp0.const_mul (1 / 2 : ℝ)).mul_const (homoNormSq u)
      simpa [zero_sub, neg_mul] using hterm.sub tendsto_const_nhds
    have hev : ∀ᶠ t : ℝ in atTop,
        powerEnergy q (kpScale u t) ≤ -c₀ * Real.exp ((q - 2) * t) := by
      have hlt : -(1 / q) * (∫ z : E₂, |u.val z| ^ q) < -c₀ := by
        dsimp only [c₀]
        have h1 : 1 / (2 * q) < 1 / q :=
          div_lt_div_of_pos_left one_pos hq0 (by linarith)
        nlinarith
      filter_upwards [hdec.eventually (gt_mem_nhds hlt)] with t ht
      rw [powerEnergy_kpScale hq2 hq6.le u t]
      have hsplit : Real.exp (4 / 3 * t) =
          Real.exp ((q - 2) * t) * Real.exp ((4 / 3 - (q - 2)) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit]
      have hexp_pos : 0 < Real.exp ((q - 2) * t) := Real.exp_pos _
      nlinarith
    have hbot : Tendsto (fun t : ℝ ↦ -c₀ * Real.exp ((q - 2) * t)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc₀)
        (tendsto_exp_const_mul_atTop (by linarith : 0 < q - 2))
    exact tendsto_atBot_mono' atTop hev hbot

/-! ### Lemma 4.2: Mountain-pass geometry on $S(a)$ -/

/-- Explicit threshold `K(a) > 0` for the mountain-pass sets `A`, `B`, `C` of **Lemma 4.2** and
**Lemma 4.5** (`\label{PJ1}`, lines 623--635, 817--823). -/
def supercritK (q a : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (1 / (8 * ((gnConst q / q) * a ^ ((1 - gnBeta q) * q)))) ^
      (1 / (q * gnBeta q / 2 - 1))

/-- Definitional unfolding lemma for `supercritK`. -/
theorem supercritK_def (q a : ℝ) :
    supercritK q a =
      (1 / 2 : ℝ) *
        (1 / (8 * ((gnConst q / q) * a ^ ((1 - gnBeta q) * q)))) ^
          (1 / (q * gnBeta q / 2 - 1)) := by rfl

/-- Positivity `0 < supercritK q a` for `0 < q` and `0 < a`. -/
theorem supercritK_pos {q a : ℝ} (hq0 : 0 < q) (ha : 0 < a) : 0 < supercritK q a := by
  rw [supercritK_def]
  have hgn : 0 < gnConst q := gnConst_pos q
  positivity

private lemma exists_kpScale_homoNormSq_eq {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    {u : PlanarKPEnergy} (hu : u ∈ sphere a) :
    ∃ t : ℝ, kpScale u t ∈ sphere a ∧ homoNormSq (kpScale u t) = r := by
  have hH : 0 < homoNormSq u := homoNormSq_pos_of_ne_zero (ne_zero_of_mem_sphere ha hu)
  let t : ℝ := (3 / 4 : ℝ) * Real.log (r / homoNormSq u)
  refine ⟨t, kpScale_mem_sphere hu t, ?_⟩
  rw [homoNormSq_kpScale, show (4 / 3 : ℝ) * t = Real.log (r / homoNormSq u) by dsimp [t]; ring,
    Real.exp_log (div_pos hr hH), div_mul_cancel₀ r hH.ne']

private lemma integral_rpow_div_le_eighth_homoNormSq {q a : ℝ} (hq10 : 10 / 3 < q) (hq6 : q < 6)
    (ha : 0 < a) {u : PlanarKPEnergy} (hu : u ∈ sphere a)
    (hH_le : homoNormSq u ≤ 2 * supercritK q a) :
    (1 / q) * (∫ z : E₂, |u.val z| ^ q) ≤ (1 / 8 : ℝ) * homoNormSq u := by
  have hq0 : 0 < q := by linarith
  have hH_pos : 0 < homoNormSq u := homoNormSq_pos_of_ne_zero (ne_zero_of_mem_sphere ha hu)
  have hp_pos : 0 < q * gnBeta q / 2 - 1 := by
    have h2 := two_lt_mul_gnBeta_of_ten_thirds_lt hq10
    linarith
  let C_gn : ℝ := (gnConst q / q) * a ^ ((1 - gnBeta q) * q)
  have hC_pos : 0 < C_gn := by
    dsimp only [C_gn]; have := gnConst_pos q; positivity
  have h2K : 2 * supercritK q a = (1 / (8 * C_gn)) ^ (1 / (q * gnBeta q / 2 - 1)) := by
    rw [supercritK_def]; dsimp only [C_gn]; ring
  have h2K_pow : C_gn * (2 * supercritK q a) ^ (q * gnBeta q / 2 - 1) = 1 / 8 := by
    rw [h2K, ← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    field_simp [hC_pos.ne']
  have hgn := gagliardo_nirenberg ⟨by linarith, hq6.le⟩ u
  rw [norm_val_of_mem_sphere ha.le hu] at hgn
  have hdiv : (1 / q) * (∫ z : E₂, |u.val z| ^ q) ≤
      C_gn * (homoNormSq u) ^ (q * gnBeta q / 2) := by
    have hmul := mul_le_mul_of_nonneg_left hgn (by positivity : 0 ≤ 1 / q)
    refine hmul.trans_eq ?_
    dsimp only [C_gn]; ring
  have hsplit : (homoNormSq u) ^ (q * gnBeta q / 2) =
      (homoNormSq u) ^ (q * gnBeta q / 2 - 1) * homoNormSq u := by
    conv_rhs => rhs; rw [← Real.rpow_one (homoNormSq u)]
    rw [← Real.rpow_add hH_pos]; congr 1; ring
  have hpow_le : (homoNormSq u) ^ (q * gnBeta q / 2 - 1) ≤
      (2 * supercritK q a) ^ (q * gnBeta q / 2 - 1) :=
    Real.rpow_le_rpow hH_pos.le hH_le hp_pos.le
  calc (1 / q) * (∫ z : E₂, |u.val z| ^ q)
      ≤ C_gn * ((homoNormSq u) ^ (q * gnBeta q / 2 - 1) * homoNormSq u) := by
        rwa [← hsplit]
    _ ≤ C_gn * ((2 * supercritK q a) ^ (q * gnBeta q / 2 - 1) * homoNormSq u) := by
        gcongr
    _ = (C_gn * (2 * supercritK q a) ^ (q * gnBeta q / 2 - 1)) * homoNormSq u := by ring
    _ = (1 / 8 : ℝ) * homoNormSq u := by rw [h2K_pow]

private lemma powerEnergy_ge_three_eighths_homoNormSq {q a : ℝ} (hq10 : 10 / 3 < q) (hq6 : q < 6)
    (ha : 0 < a) {u : PlanarKPEnergy} (hu : u ∈ sphere a)
    (hH_le : homoNormSq u ≤ 2 * supercritK q a) :
    (3 / 8 : ℝ) * homoNormSq u ≤ powerEnergy q u := by
  have hbd := integral_rpow_div_le_eighth_homoNormSq hq10 hq6 ha hu hH_le
  rw [powerEnergy_def]
  linarith

private lemma powerEnergy_le_half_homoNormSq {q : ℝ} (hq0 : 0 ≤ q) (u : PlanarKPEnergy) :
    powerEnergy q u ≤ (1 / 2 : ℝ) * homoNormSq u := by
  rw [powerEnergy_def]
  have hint : 0 ≤ (1 / q) * ∫ z : E₂, |u.val z| ^ q :=
    mul_nonneg (one_div_nonneg.mpr hq0)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  linarith

/-- **Lemma 4.2** (`\label{PJ1}`, lines 623--665):
For `10 / 3 < q < 6` and `0 < a`, the threshold `K = supercritK q a > 0` makes both
`A = supercritSetA a K` and `B = supercritSetB a K` nonempty, bounds `J` from above on `A` and
from below on `B`, makes `J(u) > 0` for every `u ∈ A`, and satisfies
`0 < sSup (J '' A) < sInf (J '' B)`. -/
theorem supercritical_mountain_pass_geometry {q a : ℝ} (hq10 : 10 / 3 < q) (hq6 : q < 6)
    (ha : 0 < a) :
    0 < supercritK q a ∧
      (supercritSetA a (supercritK q a)).Nonempty ∧
      (supercritSetB a (supercritK q a)).Nonempty ∧
      BddAbove (powerEnergy q '' supercritSetA a (supercritK q a)) ∧
      BddBelow (powerEnergy q '' supercritSetB a (supercritK q a)) ∧
      (∀ u ∈ supercritSetA a (supercritK q a), 0 < powerEnergy q u) ∧
      0 < sSup (powerEnergy q '' supercritSetA a (supercritK q a)) ∧
      sSup (powerEnergy q '' supercritSetA a (supercritK q a)) <
        sInf (powerEnergy q '' supercritSetB a (supercritK q a)) := by
  have hq0 : 0 < q := by linarith
  have hK : 0 < supercritK q a := supercritK_pos hq0 ha
  obtain ⟨u₀, hu₀⟩ := sphere_nonempty ha
  obtain ⟨tA, htA_sph, htA_eq⟩ := exists_kpScale_homoNormSq_eq ha hK hu₀
  obtain ⟨tB, htB_sph, htB_eq⟩ :=
    exists_kpScale_homoNormSq_eq ha (by positivity : 0 < 2 * supercritK q a) hu₀
  have hA_ne : (supercritSetA a (supercritK q a)).Nonempty :=
    ⟨kpScale u₀ tA, htA_sph, htA_eq.le⟩
  have hB_ne : (supercritSetB a (supercritK q a)).Nonempty :=
    ⟨kpScale u₀ tB, htB_sph, htB_eq⟩
  have hA_ub : ∀ u ∈ supercritSetA a (supercritK q a),
      powerEnergy q u ≤ supercritK q a / 2 := fun u hu ↦ by
    have h1 := powerEnergy_le_half_homoNormSq hq0.le u
    linarith [hu.2]
  have hB_lb : ∀ v ∈ supercritSetB a (supercritK q a),
      (3 / 4 : ℝ) * supercritK q a ≤ powerEnergy q v := fun v hv ↦ by
    have h1 := powerEnergy_ge_three_eighths_homoNormSq hq10 hq6 ha hv.1 hv.2.le
    linarith [hv.2]
  have hA_bdd : BddAbove (powerEnergy q '' supercritSetA a (supercritK q a)) :=
    ⟨supercritK q a / 2, by rintro _ ⟨u, hu, rfl⟩; exact hA_ub u hu⟩
  have hB_bdd : BddBelow (powerEnergy q '' supercritSetB a (supercritK q a)) :=
    ⟨(3 / 4 : ℝ) * supercritK q a, by rintro _ ⟨v, hv, rfl⟩; exact hB_lb v hv⟩
  have hA_pos : ∀ u ∈ supercritSetA a (supercritK q a), 0 < powerEnergy q u := fun u hu ↦ by
    have hH_pos : 0 < homoNormSq u := homoNormSq_pos_of_ne_zero (ne_zero_of_mem_sphere ha hu.1)
    have h1 := powerEnergy_ge_three_eighths_homoNormSq hq10 hq6 ha hu.1 (by linarith [hu.2])
    linarith
  have huA_mem : kpScale u₀ tA ∈ supercritSetA a (supercritK q a) := ⟨htA_sph, htA_eq.le⟩
  have hsSup_pos : 0 < sSup (powerEnergy q '' supercritSetA a (supercritK q a)) :=
    (hA_pos _ huA_mem).trans_le (le_csSup hA_bdd (mem_image_of_mem _ huA_mem))
  have hsSup_le : sSup (powerEnergy q '' supercritSetA a (supercritK q a)) ≤
      supercritK q a / 2 :=
    csSup_le (Set.Nonempty.image _ hA_ne) (by rintro _ ⟨u, hu, rfl⟩; exact hA_ub u hu)
  have hsInf_ge : (3 / 4 : ℝ) * supercritK q a ≤
      sInf (powerEnergy q '' supercritSetB a (supercritK q a)) :=
    le_csInf (Set.Nonempty.image _ hB_ne) (by rintro _ ⟨v, hv, rfl⟩; exact hB_lb v hv)
  exact ⟨hK, hA_ne, hB_ne, hA_bdd, hB_bdd, hA_pos, hsSup_pos, by linarith⟩

/-! ### Path-connectedness of $S(a)$, $A$, and $\mathcal{C}$ (Lemma 4.5 part 1) -/

private lemma joinedIn_sphere_of_val_add_ne_zero {a : ℝ} (ha : 0 < a) {u v : PlanarKPEnergy}
    (hu : u ∈ sphere a) (hv : v ∈ sphere a) (hsum : u.val + v.val ≠ 0) :
    JoinedIn (sphere a) u v := by
  have hu_norm : ‖u.val‖ = a := norm_val_of_mem_sphere ha.le hu
  have hv_norm : ‖v.val‖ = a := norm_val_of_mem_sphere ha.le hv
  have hcomb_ne : ∀ θ ∈ Icc (0 : ℝ) 1, ((1 - θ) • u + θ • v).val ≠ 0 := by
    intro θ hθ h0
    rw [val_add, val_smul, val_smul] at h0
    have heq : (1 - θ) • u.val = -(θ • v.val) := eq_neg_of_add_eq_zero_left h0
    have hn := congrArg norm heq
    rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hθ.2), abs_of_nonneg hθ.1, hu_norm, hv_norm] at hn
    have hθ_half : θ = 1 / 2 := by nlinarith
    rw [hθ_half, show (1 - 1 / 2 : ℝ) = 1 / 2 by ring, ← smul_add] at h0
    exact hsum ((smul_eq_zero.mp h0).resolve_left (by norm_num))
  let g : ℝ → PlanarKPEnergy := fun θ ↦ (1 - θ) • u + θ • v
  have hg_cont : Continuous g :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let f : ℝ → PlanarKPEnergy := fun θ ↦ (a / ‖(g θ).val‖) • g θ
  have hf_cont : ContinuousOn f unitInterval := by
    have hnorm_cont : Continuous fun θ : ℝ ↦ ‖(g θ).val‖ := by
      simpa only [Function.comp_def, valCLM_apply] using (valCLM.continuous.comp hg_cont).norm
    exact ((continuousOn_const (c := a)).div hnorm_cont.continuousOn
      fun θ hθ ↦ norm_ne_zero_iff.mpr (hcomb_ne θ hθ)).smul hg_cont.continuousOn
  have hf0 : f 0 = u := by
    dsimp only [f, g]
    simp [hu_norm, div_self ha.ne']
  have hf1 : f 1 = v := by
    dsimp only [f, g]
    simp [hv_norm, div_self ha.ne']
  refine JoinedIn.ofLine hf_cont hf0 hf1 ?_
  rintro _ ⟨θ, hθ, rfl⟩
  have hpos : 0 < ‖(g θ).val‖ := norm_pos_iff.mpr (hcomb_ne θ hθ)
  rw [mem_sphere_iff_norm_val ha.le]
  dsimp only [f]
  rw [val_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ha hpos),
    div_mul_cancel₀ a hpos.ne']

/-- For `0 < a`, the $L^2$-constraint sphere `sphere a` is path-connected in `PlanarKPEnergy`. -/
theorem isPathConnected_sphere {a : ℝ} (ha : 0 < a) : IsPathConnected (sphere a) := by
  refine isPathConnected_iff.mpr ⟨sphere_nonempty ha, fun w₀ hw₀ w₁ hw₁ ↦ ?_⟩
  by_cases hsum : w₀.val + w₁.val ≠ 0
  · exact joinedIn_sphere_of_val_add_ne_zero ha hw₀ hw₁ hsum
  push Not at hsum
  let w₂ : PlanarKPEnergy := kpScale w₀ 1
  have hw₂ : w₂ ∈ sphere a := kpScale_mem_sphere hw₀ 1
  have hH₀ : 0 < homoNormSq w₀ := homoNormSq_pos_of_ne_zero (ne_zero_of_mem_sphere ha hw₀)
  have hH₂_gt : homoNormSq w₀ < homoNormSq w₂ := by
    dsimp only [w₂]
    rw [homoNormSq_kpScale]
    have hexp : 1 < Real.exp (4 / 3 * 1) := Real.one_lt_exp_iff.mpr (by norm_num)
    nlinarith
  have h02 : w₀.val + w₂.val ≠ 0 := by
    intro h0
    have heq : w₂ = -w₀ := ext_val (by rw [val_neg]; exact eq_neg_of_add_eq_zero_right h0)
    have hH_eq : homoNormSq w₂ = homoNormSq w₀ := by
      rw [heq, show (-w₀ : PlanarKPEnergy) = (-1 : ℝ) • w₀ by simp, homoNormSq_smul]; ring
    linarith
  have h21 : w₂.val + w₁.val ≠ 0 := by
    intro h0
    have hw₁_eq : w₁.val = -w₀.val := eq_neg_of_add_eq_zero_right hsum
    have heq : w₂ = w₀ := ext_val (sub_eq_zero.mp (by rwa [sub_eq_add_neg, ← hw₁_eq]))
    rw [heq] at hH₂_gt
    exact lt_irrefl _ hH₂_gt
  exact (joinedIn_sphere_of_val_add_ne_zero ha hw₀ hw₂ h02).trans
    (joinedIn_sphere_of_val_add_ne_zero ha hw₂ hw₁ h21)

/-- **Lemma 4.5 (part 1a)** (`\label{arc}`, lines 816--824):
For `0 < a` and `0 < K`, `supercritSetA a K = {u ∈ S(a) : ‖u‖₀² ≤ K}` is path-connected. -/
theorem isPathConnected_supercritSetA {a K : ℝ} (ha : 0 < a) (hK : 0 < K) :
    IsPathConnected (supercritSetA a K) := by
  obtain ⟨u₀, hu₀⟩ := sphere_nonempty ha
  obtain ⟨t₀, ht₀_sph, ht₀_eq⟩ := exists_kpScale_homoNormSq_eq ha hK hu₀
  refine isPathConnected_iff.mpr ⟨⟨kpScale u₀ t₀, ht₀_sph, ht₀_eq.le⟩, fun v₁ hv₁ v₂ hv₂ ↦ ?_⟩
  have hseg : ∀ {v : PlanarKPEnergy}, v ∈ supercritSetA a K → ∀ {T : ℝ}, 0 ≤ T →
      JoinedIn (supercritSetA a K) v (kpScale v (-T)) := by
    intro v hv T hT
    let f : ℝ → PlanarKPEnergy := fun s ↦ kpScale v (-(s * T))
    have hf_cont : Continuous f :=
      (continuous_kpScale_right v).comp (continuous_id.mul continuous_const).neg
    refine JoinedIn.ofLine hf_cont.continuousOn (by simp [f]) (by simp [f]) ?_
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨kpScale_mem_sphere hv.1 _, ?_⟩
    dsimp only [f]
    rw [homoNormSq_kpScale]
    have hexp_le : Real.exp (4 / 3 * -(s * T)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
    calc Real.exp (4 / 3 * -(s * T)) * homoNormSq v
        ≤ 1 * homoNormSq v := mul_le_mul_of_nonneg_right hexp_le (homoNormSq_nonneg v)
      _ ≤ K := by linarith [hv.2]
  have hσ := (isPathConnected_sphere ha).joinedIn v₁ hv₁.1 v₂ hv₂.1
  let σ := hσ.somePath
  obtain ⟨t_max, -, ht_max⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (continuous_homoNormSq.comp σ.continuous).continuousOn
  let M : ℝ := max K (homoNormSq (σ t_max))
  have hM_pos : 0 < M := hK.trans_le (le_max_left _ _)
  let T : ℝ := (3 / 4 : ℝ) * Real.log (M / K)
  have hT_nonneg : 0 ≤ T :=
    mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hK).mpr (le_max_left _ _)))
  have hmid : JoinedIn (supercritSetA a K) (kpScale v₁ (-T)) (kpScale v₂ (-T)) := by
    let p : Path (kpScale v₁ (-T)) (kpScale v₂ (-T)) :=
      σ.map (continuous_kpScale.comp (continuous_id.prodMk continuous_const))
    refine ⟨p, fun t ↦ ⟨kpScale_mem_sphere (hσ.somePath_mem t) (-T), ?_⟩⟩
    change homoNormSq (kpScale (σ t) (-T)) ≤ K
    rw [homoNormSq_kpScale,
      show (4 / 3 : ℝ) * (-T) = -Real.log (M / K) by dsimp [T]; ring,
      Real.exp_neg, Real.exp_log (div_pos hM_pos hK), inv_div]
    have hle_M : homoNormSq (σ t) ≤ M :=
      (ht_max (mem_univ t)).trans (le_max_right K _)
    calc (K / M) * homoNormSq (σ t) ≤ (K / M) * M :=
          mul_le_mul_of_nonneg_left hle_M (div_nonneg hK.le hM_pos.le)
      _ = K := div_mul_cancel₀ K hM_pos.ne'
  exact (hseg hv₁ hT_nonneg).trans (hmid.trans (JoinedIn.symm (hseg hv₂ hT_nonneg)))

private lemma kpScale_mem_supercritSetC {q a K : ℝ} (hq10 : 10 / 3 < q) (hq6 : q < 6)
    {v : PlanarKPEnergy} (hv : v ∈ supercritSetC q a K) {r : ℝ} (hr : 0 ≤ r) :
    kpScale v r ∈ supercritSetC q a K := by
  have hq2 : 2 ≤ q := by linarith
  refine ⟨kpScale_mem_sphere hv.1 r, ?_, ?_⟩
  · rw [homoNormSq_kpScale]
    have hexp : 1 ≤ Real.exp (4 / 3 * r) := Real.one_le_exp (by positivity)
    calc 2 * K ≤ 1 * homoNormSq v := by linarith [hv.2.1]
      _ ≤ Real.exp (4 / 3 * r) * homoNormSq v :=
          mul_le_mul_of_nonneg_right hexp (homoNormSq_nonneg v)
  · rw [powerEnergy_kpScale hq2 hq6.le v r]
    have hexp_le : Real.exp (4 / 3 * r) ≤ Real.exp ((q - 2) * r) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hint_nn : 0 ≤ (1 / q) * ∫ z : E₂, |v.val z| ^ q :=
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    have hmul : (1 / q) * Real.exp (4 / 3 * r) * (∫ z : E₂, |v.val z| ^ q) ≤
        (1 / q) * Real.exp ((q - 2) * r) * ∫ z : E₂, |v.val z| ^ q := by
      have := mul_le_mul_of_nonneg_left hexp_le hint_nn
      linarith
    have hJ : powerEnergy q v ≤ 0 := hv.2.2
    rw [powerEnergy_def] at hJ
    have hexp_pos : 0 < Real.exp (4 / 3 * r) := Real.exp_pos _
    nlinarith

/-- **Lemma 4.5 (part 1b)** (`\label{arc}`, lines 816--824):
For `10 / 3 < q < 6`, `0 < a`, and `0 < K`,
`supercritSetC q a K = {u ∈ S(a) : 2 K ≤ ‖u‖₀² ∧ J(u) ≤ 0}` is path-connected. -/
theorem isPathConnected_supercritSetC {q a K : ℝ} (hq10 : 10 / 3 < q) (hq6 : q < 6)
    (ha : 0 < a) (hK : 0 < K) :
    IsPathConnected (supercritSetC q a K) := by
  have hq2 : 2 < q := by linarith
  have hC_ne : (supercritSetC q a K).Nonempty := by
    obtain ⟨u₀, hu₀⟩ := sphere_nonempty ha
    obtain ⟨_, hH_top, hJ_bot⟩ := supercritical_scaling_limits hq10 hq6 ha hu₀
    obtain ⟨t, ht⟩ := ((tendsto_atTop.mp hH_top (2 * K)).and
      (tendsto_atBot.mp hJ_bot 0)).exists
    exact ⟨kpScale u₀ t, kpScale_mem_sphere hu₀ t, ht.1, ht.2⟩
  refine isPathConnected_iff.mpr ⟨hC_ne, fun v₁ hv₁ v₂ hv₂ ↦ ?_⟩
  have hseg : ∀ {v : PlanarKPEnergy}, v ∈ supercritSetC q a K → ∀ {T : ℝ}, 0 ≤ T →
      JoinedIn (supercritSetC q a K) v (kpScale v T) := by
    intro v hv T hT
    let f : ℝ → PlanarKPEnergy := fun s ↦ kpScale v (s * T)
    have hf_cont : Continuous f :=
      (continuous_kpScale_right v).comp (continuous_id.mul continuous_const)
    refine JoinedIn.ofLine hf_cont.continuousOn (by simp [f]) (by simp [f]) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact kpScale_mem_supercritSetC hq10 hq6 hv (mul_nonneg hs.1 hT)
  have hσ := (isPathConnected_sphere ha).joinedIn v₁ hv₁.1 v₂ hv₂.1
  let σ := hσ.somePath
  obtain ⟨t_minH, -, ht_minH⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (continuous_homoNormSq.comp σ.continuous).continuousOn
  obtain ⟨t_maxH, -, ht_maxH⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (continuous_homoNormSq.comp σ.continuous).continuousOn
  obtain ⟨t_minI, -, ht_minI⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    ((contDiff_integral_abs_rpow hq2 hq6).continuous.comp σ.continuous).continuousOn
  let m₀ : ℝ := homoNormSq (σ t_minH)
  let M₀ : ℝ := homoNormSq (σ t_maxH)
  let m_q : ℝ := ∫ z : E₂, |(σ t_minI).val z| ^ q
  have hm₀_pos : 0 < m₀ :=
    homoNormSq_pos_of_ne_zero (ne_zero_of_mem_sphere ha (hσ.somePath_mem t_minH))
  have hM₀_pos : 0 < M₀ := hm₀_pos.trans_le (ht_minH (mem_univ t_maxH))
  have hm_q_pos : 0 < m_q :=
    integral_abs_rpow_val_pos (ne_zero_of_mem_sphere ha (hσ.somePath_mem t_minI)) hq2.le hq6.le
  let T₁ : ℝ := (3 / 4 : ℝ) * Real.log (2 * K / m₀)
  let T₂ : ℝ := (1 / (q - 10 / 3)) * Real.log ((q * M₀) / (2 * m_q))
  let T : ℝ := max 0 (max T₁ T₂)
  have hT_nonneg : 0 ≤ T := le_max_left _ _
  have hT₁_le : T₁ ≤ T := (le_max_left T₁ T₂).trans (le_max_right _ _)
  have hT₂_le : T₂ ≤ T := (le_max_right T₁ T₂).trans (le_max_right _ _)
  have hmid : JoinedIn (supercritSetC q a K) (kpScale v₁ T) (kpScale v₂ T) := by
    let p : Path (kpScale v₁ T) (kpScale v₂ T) :=
      σ.map (continuous_kpScale.comp (continuous_id.prodMk continuous_const))
    refine ⟨p, fun t ↦ ⟨kpScale_mem_sphere (hσ.somePath_mem t) T, ?_, ?_⟩⟩
    · change 2 * K ≤ homoNormSq (kpScale (σ t) T)
      rw [homoNormSq_kpScale]
      have hexp1 : 2 * K / m₀ ≤ Real.exp (4 / 3 * T) := by
        rw [← Real.exp_log (div_pos (by positivity) hm₀_pos)]
        exact Real.exp_le_exp.mpr (by dsimp [T₁] at hT₁_le; linarith)
      calc 2 * K = (2 * K / m₀) * m₀ := (div_mul_cancel₀ _ hm₀_pos.ne').symm
        _ ≤ Real.exp (4 / 3 * T) * m₀ := mul_le_mul_of_nonneg_right hexp1 hm₀_pos.le
        _ ≤ Real.exp (4 / 3 * T) * homoNormSq (σ t) :=
            mul_le_mul_of_nonneg_left (ht_minH (mem_univ t)) (Real.exp_pos _).le
    · change powerEnergy q (kpScale (σ t) T) ≤ 0
      rw [powerEnergy_kpScale hq2.le hq6.le (σ t) T]
      have hq10_pos : 0 < q - 10 / 3 := by linarith
      have hexp2 : (q * M₀) / (2 * m_q) ≤ Real.exp ((q - 10 / 3) * T) := by
        rw [← Real.exp_log (by positivity : 0 < (q * M₀) / (2 * m_q))]
        refine Real.exp_le_exp.mpr ?_
        have hmul := mul_le_mul_of_nonneg_left hT₂_le hq10_pos.le
        change (q - 10 / 3) * ((1 / (q - 10 / 3)) * Real.log ((q * M₀) / (2 * m_q))) ≤ _ at hmul
        rwa [← mul_assoc, mul_one_div_cancel hq10_pos.ne', one_mul] at hmul
      have hM_le : (1 / 2 : ℝ) * M₀ ≤ (1 / q) * Real.exp ((q - 10 / 3) * T) * m_q := by
        have hq0 : 0 < q := by linarith
        have h1 := mul_le_mul_of_nonneg_right hexp2 (by positivity : 0 ≤ (1 / q) * m_q)
        have h2 : ((q * M₀) / (2 * m_q)) * ((1 / q) * m_q) = (1 / 2 : ℝ) * M₀ := by
          field_simp [hq0.ne', hm_q_pos.ne']
        linarith
      have hsplit : Real.exp ((q - 2) * T) =
          Real.exp (4 / 3 * T) * Real.exp ((q - 10 / 3) * T) := by
        rw [← Real.exp_add]; congr 1; ring
      have hH_le : homoNormSq (σ t) ≤ M₀ := ht_maxH (mem_univ t)
      have hI_ge : m_q ≤ ∫ z : E₂, |(σ t).val z| ^ q := ht_minI (mem_univ t)
      have hexp43 : 0 < Real.exp (4 / 3 * T) := Real.exp_pos _
      have hexpq : 0 ≤ (1 / q) * Real.exp ((q - 2) * T) := by positivity
      have h3 : (1 / 2 : ℝ) * Real.exp (4 / 3 * T) * homoNormSq (σ t) ≤
          (1 / 2 : ℝ) * Real.exp (4 / 3 * T) * M₀ := by nlinarith
      have h4 : (1 / 2 : ℝ) * Real.exp (4 / 3 * T) * M₀ ≤
          (1 / q) * Real.exp ((q - 2) * T) * m_q := by
        rw [hsplit]
        have := mul_le_mul_of_nonneg_left hM_le hexp43.le
        linarith
      have h5 : (1 / q) * Real.exp ((q - 2) * T) * m_q ≤
          (1 / q) * Real.exp ((q - 2) * T) * ∫ z : E₂, |(σ t).val z| ^ q :=
        mul_le_mul_of_nonneg_left hI_ge hexpq
      linarith
  exact (hseg hv₁ hT_nonneg).trans (hmid.trans (JoinedIn.symm (hseg hv₂ hT_nonneg)))

/-! ### Mountain-pass level `\gamma(a)`, Lemma 4.5 part 2, and Jeanjean `(PS)` sequence -/

/-- Existence of canonical mountain-pass endpoints `u₁ = kpScale u₀ s₁` (`s₁ < 0`) and
`u₂ = kpScale u₀ s₂` (`0 < s₂`) on `sphere a` satisfying `‖u₁‖₀² < K(a) / 2`, `‖u₂‖₀² > 2 K(a)`,
`J(u₁) > 0`, and `J(u₂) < 0` (lines 668--670). -/
theorem exists_mountain_pass_endpoints {q a : ℝ} (hq10 : 10 / 3 < q) (hq6 : q < 6)
    (ha : 0 < a) :
    ∃ (u₁ u₂ : PlanarKPEnergy),
      (∃ u₀ ∈ sphere a, ∃ s₁ < (0 : ℝ), ∃ s₂ > (0 : ℝ),
        u₁ = kpScale u₀ s₁ ∧ u₂ = kpScale u₀ s₂) ∧
      u₁ ∈ sphere a ∧ u₂ ∈ sphere a ∧
      homoNormSq u₁ < supercritK q a / 2 ∧
      2 * supercritK q a < homoNormSq u₂ ∧
      0 < powerEnergy q u₁ ∧
      powerEnergy q u₂ < 0 := by
  have hK : 0 < supercritK q a := supercritK_pos (by linarith) ha
  obtain ⟨u₀, hu₀⟩ := sphere_nonempty ha
  obtain ⟨⟨hH_bot, _⟩, ⟨hH_top, hJ_bot⟩⟩ := supercritical_scaling_limits hq10 hq6 ha hu₀
  obtain ⟨s₁, hs₁_neg, hs₁_lt⟩ :=
    ((eventually_lt_atBot (0 : ℝ)).and (hH_bot.eventually (gt_mem_nhds (half_pos hK)))).exists
  obtain ⟨s₂, ⟨hs₂_pos, hs₂_gt⟩, hs₂_J⟩ :=
    (((eventually_gt_atTop (0 : ℝ)).and
      (hH_top.eventually (eventually_gt_atTop (2 * supercritK q a)))).and
      (hJ_bot.eventually (eventually_lt_atBot (0 : ℝ)))).exists
  let u₁ := kpScale u₀ s₁
  let u₂ := kpScale u₀ s₂
  have hu₁ : u₁ ∈ sphere a := kpScale_mem_sphere hu₀ s₁
  have hu₂ : u₂ ∈ sphere a := kpScale_mem_sphere hu₀ s₂
  have hu₁_pos : 0 < powerEnergy q u₁ := by
    have hH₁ : 0 < homoNormSq u₁ := homoNormSq_pos_of_ne_zero (ne_zero_of_mem_sphere ha hu₁)
    have hge := powerEnergy_ge_three_eighths_homoNormSq hq10 hq6 ha hu₁ (by linarith)
    linarith
  exact ⟨u₁, u₂, ⟨u₀, hu₀, s₁, hs₁_neg, s₂, hs₂_pos, rfl, rfl⟩, hu₁, hu₂, hs₁_lt, hs₂_gt,
    hu₁_pos, hs₂_J⟩

/-- Canonical left endpoint `u₁ ∈ S(a)` (`‖u₁‖₀² < K(a) / 2`, `J(u₁) > 0`) for the mountain-pass
level `gammaLevel q a` (lines 668--670). -/
def supercritEndpointLeft (q a : ℝ) : PlanarKPEnergy :=
  if h : 10 / 3 < q ∧ q < 6 ∧ 0 < a then
    (exists_mountain_pass_endpoints h.1 h.2.1 h.2.2).choose
  else 0

/-- Canonical right endpoint `u₂ ∈ S(a)` (`‖u₂‖₀² > 2 K(a)`, `J(u₂) < 0`) for the mountain-pass
level `gammaLevel q a` (lines 668--670). -/
def supercritEndpointRight (q a : ℝ) : PlanarKPEnergy :=
  if h : 10 / 3 < q ∧ q < 6 ∧ 0 < a then
    (exists_mountain_pass_endpoints h.1 h.2.1 h.2.2).choose_spec.choose
  else 0

/-- Joint specification of `supercritEndpointLeft q a` and `supercritEndpointRight q a`
(lines 668--670). -/
theorem supercritEndpoints_spec {q a : ℝ} (hq10 : 10 / 3 < q) (hq6 : q < 6) (ha : 0 < a) :
    supercritEndpointLeft q a ∈ supercritSetA a (supercritK q a) ∧
      supercritEndpointRight q a ∈ supercritSetC q a (supercritK q a) ∧
      homoNormSq (supercritEndpointLeft q a) < supercritK q a / 2 ∧
      2 * supercritK q a < homoNormSq (supercritEndpointRight q a) ∧
      0 < powerEnergy q (supercritEndpointLeft q a) ∧
      powerEnergy q (supercritEndpointRight q a) < 0 := by
  have hcond : 10 / 3 < q ∧ q < 6 ∧ 0 < a := ⟨hq10, hq6, ha⟩
  have hK : 0 < supercritK q a := supercritK_pos (by linarith) ha
  have hspec := (exists_mountain_pass_endpoints hq10 hq6 ha).choose_spec.choose_spec
  have hL : supercritEndpointLeft q a = (exists_mountain_pass_endpoints hq10 hq6 ha).choose :=
    dite_eq_left_of_eq_true (eq_true hcond)
  have hR : supercritEndpointRight q a =
      (exists_mountain_pass_endpoints hq10 hq6 ha).choose_spec.choose :=
    dite_eq_left_of_eq_true (eq_true hcond)
  rw [hL, hR]
  rcases hspec with ⟨_, hu₁, hu₂, hH₁, hH₂, hJ₁, hJ₂⟩
  exact ⟨⟨hu₁, by linarith⟩, ⟨hu₂, hH₂.le, hJ₂.le⟩, hH₁, hH₂, hJ₁, hJ₂⟩

/-- The $L^2$-supercritical mountain-pass level
`\gamma(a) = \inf_{h ∈ \Gamma} \max_{t ∈ [0, 1]} J(h(t))` on `sphere a` (lines 673--679). -/
def gammaLevel (q a : ℝ) : ℝ :=
  Variational.sphereMountainPassLevel valCLM a
    (supercritEndpointLeft q a) (supercritEndpointRight q a) (powerEnergy q)

/-- Definitional unfolding lemma for `gammaLevel`. -/
theorem gammaLevel_def (q a : ℝ) :
    gammaLevel q a =
      Variational.sphereMountainPassLevel valCLM a
        (supercritEndpointLeft q a) (supercritEndpointRight q a) (powerEnergy q) := by rfl

private lemma toContinuousMap_mem_spherePaths {a : ℝ} (ha : 0 ≤ a) {v₁ v₂ : PlanarKPEnergy}
    (p : Path v₁ v₂) (hp : ∀ t, p t ∈ sphere a) :
    p.toContinuousMap ∈ Variational.spherePaths valCLM a v₁ v₂ := by
  rw [Variational.mem_spherePaths_iff]
  refine ⟨fun t ↦ ?_, p.source, p.target⟩
  rw [valCLM_apply]
  exact norm_val_of_mem_sphere ha (hp t)

private lemma spherePaths_nonempty_of_mem {a : ℝ} (ha : 0 < a) {v₁ v₂ : PlanarKPEnergy}
    (hv₁ : v₁ ∈ sphere a) (hv₂ : v₂ ∈ sphere a) :
    (Variational.spherePaths valCLM a v₁ v₂).Nonempty := by
  have hj := (isPathConnected_sphere ha).joinedIn v₁ hv₁ v₂ hv₂
  exact ⟨hj.somePath.toContinuousMap, toContinuousMap_mem_spherePaths ha.le _ hj.somePath_mem⟩

private lemma bddAbove_powerEnergy_comp {q : ℝ} (hq2 : 2 < q) (hq6 : q < 6)
    (γ : C(Icc (0 : ℝ) 1, PlanarKPEnergy)) :
    BddAbove (range fun t ↦ powerEnergy q (γ t)) :=
  (isCompact_range ((continuous_powerEnergy hq2 hq6).comp γ.continuous)).bddAbove

private lemma sInf_B_le_iSup_of_mem_AC {q a : ℝ} (hq10 : 10 / 3 < q) (hq6 : q < 6) (ha : 0 < a)
    {v₁ v₂ : PlanarKPEnergy} (hv₁ : v₁ ∈ supercritSetA a (supercritK q a))
    (hv₂ : 2 * supercritK q a ≤ homoNormSq v₂)
    {γ : C(Icc (0 : ℝ) 1, PlanarKPEnergy)} (hγ : γ ∈ Variational.spherePaths valCLM a v₁ v₂) :
    sInf (powerEnergy q '' supercritSetB a (supercritK q a)) ≤ ⨆ t, powerEnergy q (γ t) := by
  have hq2 : 2 < q := by linarith
  have hK : 0 < supercritK q a := supercritK_pos (by linarith) ha
  obtain ⟨_, _, _, _, hB_bdd, _, _, _⟩ := supercritical_mountain_pass_geometry hq10 hq6 ha
  rw [Variational.mem_spherePaths_iff] at hγ
  let g : ℝ → ℝ := fun s ↦ homoNormSq (γ (projIcc 0 1 zero_le_one s))
  have hg_cont : Continuous g :=
    continuous_homoNormSq.comp (γ.continuous.comp continuous_projIcc)
  have hg0 : g 0 = homoNormSq v₁ := by
    dsimp only [g]
    rw [projIcc_of_le_left zero_le_one le_rfl, hγ.2.1]
  have hg1 : g 1 = homoNormSq v₂ := by
    dsimp only [g]
    rw [projIcc_of_right_le zero_le_one le_rfl, hγ.2.2]
  have hmem_Icc : 2 * supercritK q a ∈ Icc (g 0) (g 1) := by
    rw [hg0, hg1]
    exact ⟨by linarith [hv₁.2], hv₂⟩
  obtain ⟨s₀, -, hs₀⟩ := intermediate_value_Icc zero_le_one hg_cont.continuousOn hmem_Icc
  let t₀ : Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one s₀
  have ht₀_B : γ t₀ ∈ supercritSetB a (supercritK q a) := by
    refine ⟨(mem_sphere_iff_norm_val ha.le).mpr ?_, hs₀⟩
    have hv := hγ.1 t₀
    rwa [valCLM_apply] at hv
  exact (csInf_le hB_bdd (mem_image_of_mem _ ht₀_B)).trans
    (le_ciSup (bddAbove_powerEnergy_comp hq2 hq6 γ) t₀)

/-- Positivity and mountain-pass separation of `gammaLevel q a` (lines 674--683):
`0 < sSup (J '' A) < sInf (J '' B) ≤ gammaLevel q a`, and every path `h` joining the canonical
endpoints satisfies `max (J u₁) (J u₂) < ⨆ t, J (h t)` (`max (J u₁) (J u₂) < gammaLevel q a`). -/
theorem gammaLevel_pos_and_sep {q a : ℝ} (hq10 : 10 / 3 < q) (hq6 : q < 6) (ha : 0 < a) :
    0 < gammaLevel q a ∧
      sInf (powerEnergy q '' supercritSetB a (supercritK q a)) ≤ gammaLevel q a ∧
      max (powerEnergy q (supercritEndpointLeft q a))
        (powerEnergy q (supercritEndpointRight q a)) < gammaLevel q a ∧
      ∀ h ∈ Variational.spherePaths valCLM a
          (supercritEndpointLeft q a) (supercritEndpointRight q a),
        max (powerEnergy q (supercritEndpointLeft q a))
          (powerEnergy q (supercritEndpointRight q a)) < ⨆ t, powerEnergy q (h t) := by
  obtain ⟨hu₁A, hu₂C, _, _, _, hu₂J⟩ := supercritEndpoints_spec hq10 hq6 ha
  obtain ⟨_, _, _, hA_bdd, _, _, hsSup_pos, hsSup_lt⟩ :=
    supercritical_mountain_pass_geometry hq10 hq6 ha
  have hne := spherePaths_nonempty_of_mem ha hu₁A.1 hu₂C.1
  obtain ⟨η₀, hη₀⟩ := hne
  have hmax_le : max (powerEnergy q (supercritEndpointLeft q a))
      (powerEnergy q (supercritEndpointRight q a)) ≤
      sSup (powerEnergy q '' supercritSetA a (supercritK q a)) :=
    max_le (le_csSup hA_bdd (mem_image_of_mem _ hu₁A)) (by linarith)
  have hsInf_le_γ : sInf (powerEnergy q '' supercritSetB a (supercritK q a)) ≤ gammaLevel q a := by
    rw [gammaLevel_def, Variational.sphereMountainPassLevel_def]
    refine le_csInf ⟨⨆ t, powerEnergy q (η₀ t), η₀, hη₀, rfl⟩ ?_
    rintro _ ⟨h, hh, rfl⟩
    exact sInf_B_le_iSup_of_mem_AC hq10 hq6 ha hu₁A hu₂C.2.1 hh
  exact ⟨by linarith, hsInf_le_γ, by linarith, fun h hh ↦
    (hmax_le.trans_lt hsSup_lt).trans_le (sInf_B_le_iSup_of_mem_AC hq10 hq6 ha hu₁A hu₂C.2.1 hh)⟩

/-- Positivity `0 < gammaLevel q a` for `10 / 3 < q < 6` and `0 < a` (line 674). -/
theorem gammaLevel_pos {q a : ℝ} (hq10 : 10 / 3 < q) (hq6 : q < 6) (ha : 0 < a) :
    0 < gammaLevel q a :=
  (gammaLevel_pos_and_sep hq10 hq6 ha).1

private lemma sphereMountainPassLevel_le_of_mem_AC {q a : ℝ} (hq10 : 10 / 3 < q) (hq6 : q < 6)
    (ha : 0 < a) {v₁ w₁ v₂ w₂ : PlanarKPEnergy}
    (hv₁ : v₁ ∈ supercritSetA a (supercritK q a))
    (hw₁ : w₁ ∈ supercritSetA a (supercritK q a))
    (hv₂ : v₂ ∈ supercritSetC q a (supercritK q a))
    (hw₂ : w₂ ∈ supercritSetC q a (supercritK q a)) :
    Variational.sphereMountainPassLevel valCLM a v₁ v₂ (powerEnergy q) ≤
      Variational.sphereMountainPassLevel valCLM a w₁ w₂ (powerEnergy q) := by
  have hq2 : 2 < q := by linarith
  obtain ⟨hK, _, _, hA_bdd, _, _, hsSup_pos, hsSup_lt⟩ :=
    supercritical_mountain_pass_geometry hq10 hq6 ha
  obtain ⟨η₀, hη₀⟩ := spherePaths_nonempty_of_mem ha hw₁.1 hw₂.1
  rw [Variational.sphereMountainPassLevel_def valCLM a w₁ w₂]
  refine le_csInf ⟨⨆ t, powerEnergy q (η₀ t), η₀, hη₀, rfl⟩ ?_
  rintro _ ⟨γ, hγ, rfl⟩
  have hB_le := sInf_B_le_iSup_of_mem_AC hq10 hq6 ha hw₁ hw₂.2.1 hγ
  have hjA := (isPathConnected_supercritSetA ha hK).joinedIn v₁ hv₁ w₁ hw₁
  have hjC := (isPathConnected_supercritSetC hq10 hq6 ha hK).joinedIn w₂ hw₂ v₂ hv₂
  have hγ_iff := Variational.mem_spherePaths_iff.mp hγ
  let pγ : Path w₁ w₂ := ⟨γ, hγ_iff.2.1, hγ_iff.2.2⟩
  let p : Path v₁ v₂ := (hjA.somePath.trans pγ).trans hjC.somePath
  have hp_cases : ∀ t : unitInterval,
      (∃ s, p t = hjA.somePath s) ∨ (∃ s, p t = γ s) ∨ (∃ s, p t = hjC.somePath s) := by
    intro t
    have hmem : p t ∈ range ((hjA.somePath.trans pγ).trans hjC.somePath) := mem_range_self t
    rw [Path.trans_range, Path.trans_range] at hmem
    rcases hmem with (⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩
    · exact Or.inl ⟨s, hs.symm⟩
    · exact Or.inr (Or.inl ⟨s, hs.symm⟩)
    · exact Or.inr (Or.inr ⟨s, hs.symm⟩)
  have hp_sph : ∀ t, p t ∈ sphere a := by
    intro t
    rcases hp_cases t with ⟨s, hs⟩ | ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [hs]; exact (hjA.somePath_mem s).1
    · rw [hs]; refine (mem_sphere_iff_norm_val ha.le).mpr ?_
      have hv := hγ_iff.1 s; rwa [valCLM_apply] at hv
    · rw [hs]; exact (hjC.somePath_mem s).1
  have hp_mem : p.toContinuousMap ∈ Variational.spherePaths valCLM a v₁ v₂ :=
    toContinuousMap_mem_spherePaths ha.le p hp_sph
  have hbdd_v : BddBelow {s | ∃ η ∈ Variational.spherePaths valCLM a v₁ v₂,
      s = ⨆ t, powerEnergy q (η t)} := by
    refine ⟨sInf (powerEnergy q '' supercritSetB a (supercritK q a)), ?_⟩
    rintro _ ⟨η, hη, rfl⟩
    exact sInf_B_le_iSup_of_mem_AC hq10 hq6 ha hv₁ hv₂.2.1 hη
  have hcsInf : Variational.sphereMountainPassLevel valCLM a v₁ v₂ (powerEnergy q) ≤
      ⨆ t, powerEnergy q (p.toContinuousMap t) := by
    rw [Variational.sphereMountainPassLevel_def]
    exact csInf_le hbdd_v ⟨p.toContinuousMap, hp_mem, rfl⟩
  refine hcsInf.trans (ciSup_le fun t ↦ ?_)
  change powerEnergy q (p t) ≤ _
  rcases hp_cases t with ⟨s, hs⟩ | ⟨s, hs⟩ | ⟨s, hs⟩
  · rw [hs]
    exact (le_csSup hA_bdd (mem_image_of_mem _ (hjA.somePath_mem s))).trans
      (hsSup_lt.le.trans hB_le)
  · rw [hs]
    exact le_ciSup (bddAbove_powerEnergy_comp hq2 hq6 γ) s
  · rw [hs]
    have hle0 : powerEnergy q (hjC.somePath s) ≤ 0 := (hjC.somePath_mem s).2.2
    linarith

/-- **Lemma 4.5 (part 2)** (`\label{arc}`, lines 824--831):
For any `v₁ ∈ supercritSetA a (supercritK q a)` and `v₂ ∈ supercritSetC q a (supercritK q a)`,
the mountain-pass level over `spherePaths valCLM a v₁ v₂` equals `gammaLevel q a`. -/
theorem gammaLevel_eq_of_mem_AC {q a : ℝ} (hq10 : 10 / 3 < q) (hq6 : q < 6) (ha : 0 < a)
    {v₁ v₂ : PlanarKPEnergy} (hv₁ : v₁ ∈ supercritSetA a (supercritK q a))
    (hv₂ : v₂ ∈ supercritSetC q a (supercritK q a)) :
    gammaLevel q a = Variational.sphereMountainPassLevel valCLM a v₁ v₂ (powerEnergy q) := by
  obtain ⟨hu₁A, hu₂C, _, _, _, _⟩ := supercritEndpoints_spec hq10 hq6 ha
  rw [gammaLevel_def]
  exact le_antisymm
    (sphereMountainPassLevel_le_of_mem_AC hq10 hq6 ha hu₁A hv₁ hu₂C hv₂)
    (sphereMountainPassLevel_le_of_mem_AC hq10 hq6 ha hv₁ hu₁A hv₂ hu₂C)

/-- Agreement between Jeanjean's augmented mountain-pass level on `S(a) × ℝ` and `gammaLevel q a`
(lines 673--687). -/
theorem augSphereMountainPassLevel_eq_gammaLevel {q a : ℝ} (hq10 : 10 / 3 < q) (hq6 : q < 6)
    (ha : 0 < a) :
    Variational.augSphereMountainPassLevel valCLM a
        (supercritEndpointLeft q a) (supercritEndpointRight q a) (tildePowerEnergy q) =
      gammaLevel q a := by
  have hq2 : 2 < q := by linarith
  obtain ⟨hu₁A, hu₂C, _, _, _, _⟩ := supercritEndpoints_spec hq10 hq6 ha
  have hne := spherePaths_nonempty_of_mem ha hu₁A.1 hu₂C.1
  have hcont : Continuous (tildePowerEnergy q) := (contDiff_tildePowerEnergy hq2 hq6).continuous
  refine le_antisymm ?_ ?_
  · have hle := Variational.augSphereMountainPassLevel_le_sphereMountainPassLevel
      (J_tilde := tildePowerEnergy q) hcont hne
    have hfun : (fun x ↦ tildePowerEnergy q (x, 0)) = powerEnergy q := by
      ext x; exact tildePowerEnergy_zero_snd q x
    rwa [hfun, ← gammaLevel_def] at hle
  · rw [Variational.augSphereMountainPassLevel_def]
    obtain ⟨η₀, hη₀⟩ := hne
    refine le_csInf ⟨⨆ t, tildePowerEnergy q (Variational.liftSpherePath η₀ t),
        Variational.liftSpherePath η₀, Variational.liftSpherePath_mem_augSpherePaths hη₀, rfl⟩ ?_
    rintro _ ⟨γ, hγ, rfl⟩
    rw [Variational.mem_augSpherePaths_iff] at hγ
    let η : C(Icc (0 : ℝ) 1, PlanarKPEnergy) :=
      ⟨fun t ↦ kpScale (γ t).1 (γ t).2, continuous_kpScale.comp γ.continuous⟩
    have hη_apply : ∀ t, η t = kpScale (γ t).1 (γ t).2 := fun _ ↦ rfl
    have hη_mem : η ∈ Variational.spherePaths valCLM a
        (supercritEndpointLeft q a) (supercritEndpointRight q a) := by
      rw [Variational.mem_spherePaths_iff]
      refine ⟨fun t ↦ ?_, ?_, ?_⟩
      · rw [hη_apply, valCLM_apply, norm_kpScale_val, ← valCLM_apply, hγ.1 t]
      · rw [hη_apply, hγ.2.1, kpScale_zero]
      · rw [hη_apply, hγ.2.2, kpScale_zero]
    have hbdd : BddBelow {s | ∃ η' ∈ Variational.spherePaths valCLM a
        (supercritEndpointLeft q a) (supercritEndpointRight q a),
        s = ⨆ t, powerEnergy q (η' t)} := by
      refine ⟨sInf (powerEnergy q '' supercritSetB a (supercritK q a)), ?_⟩
      rintro _ ⟨η', hη', rfl⟩
      exact sInf_B_le_iSup_of_mem_AC hq10 hq6 ha hu₁A hu₂C.2.1 hη'
    have hsup_eq : (⨆ t, tildePowerEnergy q (γ t)) = ⨆ t, powerEnergy q (η t) :=
      iSup_congr fun t ↦ by rw [hη_apply, tildePowerEnergy_def]
    rw [gammaLevel_def, Variational.sphereMountainPassLevel_def]
    exact csInf_le hbdd ⟨η, hη_mem, hsup_eq⟩

/-- Existence of a Jeanjean Palais--Smale--Pohozaev sequence `(u_n) ⊂ S(a)` at level
`gammaLevel q a` with `P(u_n) → 0` (`\eqref{EQ1111**}`, lines 684--695). -/
theorem exists_jeanjean_ps_seq {q a : ℝ} (hq10 : 10 / 3 < q) (hq6 : q < 6) (ha : 0 < a) :
    ∃ u : ℕ → PlanarKPEnergy,
      IsSpherePSSeq (powerEnergy q) a (gammaLevel q a) u ∧
      Tendsto (fun n ↦ powerPohozaev q (u n)) atTop (𝓝 0) := by
  have hq2 : 2 < q := by linarith
  obtain ⟨hu₁A, hu₂C, _, _, _, _⟩ := supercritEndpoints_spec hq10 hq6 ha
  have hne := spherePaths_nonempty_of_mem ha hu₁A.1 hu₂C.1
  have hc_eq := augSphereMountainPassLevel_eq_gammaLevel hq10 hq6 ha
  have hfun0 : (fun x ↦ tildePowerEnergy q (x, 0)) = powerEnergy q := by
    ext x; exact tildePowerEnergy_zero_snd q x
  have hc_eq' : Variational.augSphereMountainPassLevel valCLM a
      (supercritEndpointLeft q a) (supercritEndpointRight q a) (tildePowerEnergy q) =
      Variational.sphereMountainPassLevel valCLM a
        (supercritEndpointLeft q a) (supercritEndpointRight q a)
        (fun x ↦ tildePowerEnergy q (x, 0)) := by
    rw [hfun0, ← gammaLevel_def, hc_eq]
  have hend : max (tildePowerEnergy q (supercritEndpointLeft q a, 0))
      (tildePowerEnergy q (supercritEndpointRight q a, 0)) <
      Variational.augSphereMountainPassLevel valCLM a
        (supercritEndpointLeft q a) (supercritEndpointRight q a) (tildePowerEnergy q) := by
    rw [tildePowerEnergy_zero_snd, tildePowerEnergy_zero_snd, hc_eq]
    exact (gammaLevel_pos_and_sep hq10 hq6 ha).2.2.1
  obtain ⟨v, s, hv_sph, hs_lim, hJ_lim, htan_lim, hder_lim⟩ :=
    Variational.exists_ps_seq_augSphere ha (contDiff_tildePowerEnergy hq2 hq6) hne hc_eq' hend
  let u : ℕ → PlanarKPEnergy := fun n ↦ kpScale (v n) (s n)
  refine ⟨u, (isSpherePSSeq_iff _ _ _ _).mpr ⟨fun n ↦ ?_, ?_, ?_⟩, ?_⟩
  · refine kpScale_mem_sphere ((mem_sphere_iff_norm_val ha.le).mpr ?_) (s n)
    have hv := hv_sph n; rwa [valCLM_apply] at hv
  · rw [← hc_eq]
    exact hJ_lim.congr fun n ↦ tildePowerEnergy_mk q (v n) (s n)
  · let g_exp : ℝ → ℝ := fun r ↦ max (1 : ℝ) (Real.exp (2 / 3 * (-r)))
    have hg_cont : Continuous g_exp :=
      continuous_const.max (Real.continuous_exp.comp (continuous_const.mul continuous_neg))
    have hg0 : g_exp 0 = 1 := by
      dsimp only [g_exp]
      rw [neg_zero, mul_zero, Real.exp_zero, max_self]
    have hmax_lim : Tendsto (fun n ↦ max (1 : ℝ) (Real.exp (2 / 3 * (-s n)))) atTop (𝓝 1) := by
      have hc := (hg_cont.tendsto 0).comp hs_lim
      rwa [hg0] at hc
    have hprod_lim := hmax_lim.mul htan_lim
    rw [mul_zero] at hprod_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprod_lim
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hJ_diff : DifferentiableAt ℝ (powerEnergy q) (kpScale (v n) (s n)) :=
      ((contDiff_powerEnergy hq2 hq6).differentiable one_ne_zero) _
    refine (norm_sphereDeriv_kpScale_le hJ_diff).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (le_trans zero_le_one (le_max_left _ _))
    have hfun : (fun x ↦ powerEnergy q (kpScale x (s n))) =
        fun x ↦ tildePowerEnergy q (x, s n) := by
      ext x; rw [tildePowerEnergy_mk]
    let K_sub : Submodule ℝ PlanarKPEnergy :=
      LinearMap.ker (((InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume : Measure E₂))
        (valCLM (v n)) : _ →L[ℝ] ℝ).comp valCLM) : PlanarKPEnergy →ₗ[ℝ] ℝ)
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
    have hw_ker : w.1 ∈ K_sub := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
        valCLM_apply, valCLM_apply, InnerProductSpace.toDual_apply_apply]
      exact mem_sphereTangent_iff.mp w.2
    let w' : K_sub := ⟨w.1, hw_ker⟩
    have hnorm_eq : ‖w'‖ = ‖w‖ := rfl
    calc ‖((fderiv ℝ (fun x ↦ powerEnergy q (kpScale x (s n))) (v n)).comp
            (sphereTangent (v n)).subtypeL) w‖
        = ‖fderiv ℝ (fun x ↦ powerEnergy q (kpScale x (s n))) (v n) w.1‖ := by
          rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
      _ = ‖fderiv ℝ (fun x ↦ tildePowerEnergy q (x, s n)) (v n) w'.1‖ := by
          rw [hfun]
      _ = ‖((fderiv ℝ (fun x ↦ tildePowerEnergy q (x, s n)) (v n)).comp K_sub.subtypeL) w'‖ := by
          rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
      _ ≤ ‖(fderiv ℝ (fun x ↦ tildePowerEnergy q (x, s n)) (v n)).comp K_sub.subtypeL‖ * ‖w'‖ :=
          ContinuousLinearMap.le_opNorm _ w'
      _ = ‖(fderiv ℝ (fun x ↦ tildePowerEnergy q (x, s n)) (v n)).comp K_sub.subtypeL‖ * ‖w‖ := by
          rw [hnorm_eq]
  · refine hder_lim.congr fun n ↦ ?_
    have hfun : (fun r ↦ tildePowerEnergy q (v n, r)) =
        fun r ↦ powerEnergy q (kpScale (v n) r) := by
      ext r; rw [tildePowerEnergy_mk]
    rw [hfun]
    exact deriv_powerEnergy_kpScale hq2 hq6 (v n) (s n)

end Papers.arxiv_2506_04967
