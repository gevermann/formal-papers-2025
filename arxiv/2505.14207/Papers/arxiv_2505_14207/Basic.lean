module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Belov, Aleksei Kulikov, "Gabor frames
   for functions supported on a semi-axis", arXiv:2505.14207, https://arxiv.org/abs/2505.14207,
   DOI: https://doi.org/10.1016/j.acha.2026.101892. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_14207/README.md.
-/

public import PaperLib.Analysis.Gabor.Basic

/-!
# Stably Decreasing Windows and Support Bounds (`arXiv:2505.14207`)

Core definitions, nonnegative support suprema, exponential decay, Wiener shift-space and
$L^2(\mathbb{R})$ membership, left-limit existence at finite support endpoints, compact-support
strict-monotonicity characterization, and benchmark witnesses for stably decreasing window
functions on $[0, \infty)$ from Yurii Belov and Aleksei Kulikov, *Gabor frames for functions
supported on a semi-axis* (`GF_on_semiaxis.tex`).

## Main declarations

- Stably decreasing functions (`Papers.arxiv_2505_14207`): `IsStablyDecreasing`,
  `isStablyDecreasing_def`, `isStablyDecreasing_iff`.
- Nonnegative support supremum (`Papers.arxiv_2505_14207`): `posSupportSup`,
  `posSupportSup_def`, `posSupportSup_eq_top_iff`, `posSupportSup_ne_top_iff`,
  `posSupportSup_eq_ofReal_sSup`, `posSupportSup_eq_zero_of_empty`.
- Structural, decay, and $L^2$ properties (`Papers.arxiv_2505_14207`):
  `IsStablyDecreasing.nonneg`, `IsStablyDecreasing.antitoneOn`, `IsStablyDecreasing.le_of_le`,
  `IsStablyDecreasing.le_mul_pow_div`, `IsStablyDecreasing.memWienerShiftSpace`,
  `IsStablyDecreasing.memLp_two`, `aestronglyMeasurable_of_memLp_ofReal`,
  `IsStablyDecreasing.pos_of_lt_posSupportSup`,
  `IsStablyDecreasing.eq_zero_of_posSupportSup_lt`, `IsStablyDecreasing.exists_tendsto_left`,
  `IsStablyDecreasing.strictAntiOn_Icc`, `isStablyDecreasing_of_strictAntiOn_Icc`,
  `isStablyDecreasing_iff_strictAntiOn_Icc`.
- Benchmark witnesses (`Papers.arxiv_2505_14207`): `isStablyDecreasing_one_sub_indicator_Icc`,
  `isStablyDecreasing_exp_neg_indicator_Icc`, `isStablyDecreasing_exp_neg_mul_indicator_Ici`,
  `not_isStablyDecreasing_indicator_Icc`.

## Source correspondence

From `GF_on_semiaxis.tex`:
- Definition 1 (Eq. (1.2)): `IsStablyDecreasing`, `isStablyDecreasing_def`,
  `isStablyDecreasing_iff`.
- Theorem 1.1 setup and support supremum: `posSupportSup`, `posSupportSup_def`,
  `posSupportSup_eq_top_iff`, `posSupportSup_ne_top_iff`, `posSupportSup_eq_ofReal_sSup`,
  `posSupportSup_eq_zero_of_empty`, `IsStablyDecreasing.nonneg`,
  `IsStablyDecreasing.antitoneOn`, `IsStablyDecreasing.le_of_le`,
  `IsStablyDecreasing.le_mul_pow_div`, `IsStablyDecreasing.memWienerShiftSpace`,
  `IsStablyDecreasing.memLp_two`, `aestronglyMeasurable_of_memLp_ofReal`,
  `IsStablyDecreasing.pos_of_lt_posSupportSup`,
  `IsStablyDecreasing.eq_zero_of_posSupportSup_lt`, `IsStablyDecreasing.exists_tendsto_left`.
- Line 253 (compactly supported strictly decreasing characterization and Section 1 windows):
  `IsStablyDecreasing.strictAntiOn_Icc`, `isStablyDecreasing_of_strictAntiOn_Icc`,
  `isStablyDecreasing_iff_strictAntiOn_Icc`,
  `isStablyDecreasing_one_sub_indicator_Icc`, `isStablyDecreasing_exp_neg_indicator_Icc`,
  `isStablyDecreasing_exp_neg_mul_indicator_Ici`, `not_isStablyDecreasing_indicator_Icc`.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Papers.arxiv_2505_14207

open Gabor

/-! ### Stably decreasing functions -/

/-- A function `g : ℝ → ℝ` is stably decreasing on `[0, ∞)` if it is nonnegative on `[0, ∞)`
and for every `t > 0` there exists `q ∈ (0, 1)` such that `g (x + t) ≤ q * g x` for all
`x ≥ 0`. -/
def IsStablyDecreasing (g : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 0 ≤ x → 0 ≤ g x) ∧
    ∀ t : ℝ, 0 < t → ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ x : ℝ, 0 ≤ x → g (x + t) ≤ q * g x

theorem isStablyDecreasing_def (g : ℝ → ℝ) :
    IsStablyDecreasing g =
      ((∀ x : ℝ, 0 ≤ x → 0 ≤ g x) ∧
        ∀ t : ℝ, 0 < t → ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ x : ℝ, 0 ≤ x → g (x + t) ≤ q * g x) := by
  rfl

@[simp, grind =] theorem isStablyDecreasing_iff {g : ℝ → ℝ} :
    IsStablyDecreasing g ↔
      (∀ x : ℝ, 0 ≤ x → 0 ≤ g x) ∧
        ∀ t : ℝ, 0 < t → ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ x : ℝ, 0 ≤ x → g (x + t) ≤ q * g x := by
  rfl

/-! ### Nonnegative support supremum -/

/-- Extended nonnegative supremum `x₀ = sup {x ≥ 0 : g x > 0}` in `ℝ≥0∞`. -/
def posSupportSup (g : ℝ → ℝ) : ℝ≥0∞ :=
  sSup (ENNReal.ofReal '' {x : ℝ | 0 ≤ x ∧ 0 < g x})

theorem posSupportSup_def (g : ℝ → ℝ) :
    posSupportSup g = sSup (ENNReal.ofReal '' {x : ℝ | 0 ≤ x ∧ 0 < g x}) := by
  rfl

/-- `posSupportSup g = ⊤` if and only if `{x : ℝ | 0 ≤ x ∧ 0 < g x}` is not bounded above. -/
theorem posSupportSup_eq_top_iff {g : ℝ → ℝ} :
    posSupportSup g = ⊤ ↔ ¬ BddAbove {x : ℝ | 0 ≤ x ∧ 0 < g x} := by
  rw [posSupportSup_def]
  constructor
  · intro htop ⟨M, hM⟩
    have hle : sSup (ENNReal.ofReal '' {x : ℝ | 0 ≤ x ∧ 0 < g x}) ≤ ENNReal.ofReal M := by
      refine sSup_le ?_
      rintro _ ⟨x, hx, rfl⟩
      exact ENNReal.ofReal_le_ofReal (hM hx)
    rw [htop] at hle
    exact (ENNReal.ofReal_lt_top.not_ge hle).elim
  · intro hunbdd
    rw [sSup_eq_top]
    intro b hb
    obtain ⟨x, hx, hbx⟩ := not_bddAbove_iff.mp hunbdd b.toReal
    refine ⟨ENNReal.ofReal x, ⟨x, hx, rfl⟩, ?_⟩
    have hbx' : ENNReal.ofReal b.toReal < ENNReal.ofReal x :=
      (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hbx)).mpr hbx
    simpa only [ENNReal.ofReal_toReal hb.ne] using hbx'

/-- `posSupportSup g ≠ ⊤` if and only if `{x : ℝ | 0 ≤ x ∧ 0 < g x}` is bounded above. -/
theorem posSupportSup_ne_top_iff {g : ℝ → ℝ} :
    posSupportSup g ≠ ⊤ ↔ BddAbove {x : ℝ | 0 ≤ x ∧ 0 < g x} := by
  rw [ne_eq, posSupportSup_eq_top_iff, not_not]

/-- When `{x : ℝ | 0 ≤ x ∧ 0 < g x}` is nonempty and bounded above, `posSupportSup g` equals
`ENNReal.ofReal (sSup {x : ℝ | 0 ≤ x ∧ 0 < g x})`. -/
theorem posSupportSup_eq_ofReal_sSup {g : ℝ → ℝ}
    (hbdd : BddAbove {x : ℝ | 0 ≤ x ∧ 0 < g x})
    (hne : {x : ℝ | 0 ≤ x ∧ 0 < g x}.Nonempty) :
    posSupportSup g = ENNReal.ofReal (sSup {x : ℝ | 0 ≤ x ∧ 0 < g x}) := by
  refine le_antisymm ?_ ?_
  · rw [posSupportSup_def]
    refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ENNReal.ofReal_le_ofReal (le_csSup hbdd hx)
  · have hntop : posSupportSup g ≠ ⊤ := posSupportSup_ne_top_iff.mpr hbdd
    have hcs : sSup {x : ℝ | 0 ≤ x ∧ 0 < g x} ≤ (posSupportSup g).toReal := by
      refine csSup_le hne fun x hx ↦ ?_
      refine (ENNReal.ofReal_le_iff_le_toReal hntop).mp ?_
      rw [posSupportSup_def]
      exact le_sSup ⟨x, hx, rfl⟩
    calc
      ENNReal.ofReal (sSup {x : ℝ | 0 ≤ x ∧ 0 < g x})
          ≤ ENNReal.ofReal (posSupportSup g).toReal := ENNReal.ofReal_le_ofReal hcs
      _ = posSupportSup g := ENNReal.ofReal_toReal hntop

/-- If `{x : ℝ | 0 ≤ x ∧ 0 < g x}` is empty, then `posSupportSup g = 0`. -/
theorem posSupportSup_eq_zero_of_empty {g : ℝ → ℝ}
    (h : {x : ℝ | 0 ≤ x ∧ 0 < g x} = ∅) : posSupportSup g = 0 := by
  rw [posSupportSup_def, h, Set.image_empty, sSup_empty]
  rfl

/-! ### Structural, decay, and Wiener shift-space properties -/

/-- A stably decreasing function is nonnegative on `[0, ∞)`. -/
theorem IsStablyDecreasing.nonneg {g : ℝ → ℝ} (hg : IsStablyDecreasing g) {x : ℝ}
    (hx : 0 ≤ x) : 0 ≤ g x :=
  hg.1 x hx

/-- A stably decreasing function is antitone on `[0, ∞)`. -/
theorem IsStablyDecreasing.antitoneOn {g : ℝ → ℝ} (hg : IsStablyDecreasing g) :
    AntitoneOn g (Set.Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · obtain ⟨q, _, hq1, hq⟩ := hg.2 (y - x) (sub_pos.mpr hlt)
    have hstep := hq x hx
    rw [add_sub_cancel] at hstep
    exact hstep.trans (mul_le_of_le_one_left (hg.nonneg hx) hq1.le)

/-- Monotonicity along `[0, ∞)`: if `0 ≤ x ≤ y`, then `g y ≤ g x`. -/
theorem IsStablyDecreasing.le_of_le {g : ℝ → ℝ} (hg : IsStablyDecreasing g) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : g y ≤ g x :=
  hg.antitoneOn hx (hx.trans hxy) hxy

/-- Geometric decay along arithmetic steps of size `t > 0`: there exists `q ∈ (0, 1)` such that
`g x ≤ g 0 * q ^ ⌊x / t⌋₊` for every `x ≥ 0`. -/
theorem IsStablyDecreasing.le_mul_pow_div {g : ℝ → ℝ} (hg : IsStablyDecreasing g) {t : ℝ}
    (ht : 0 < t) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ x : ℝ, 0 ≤ x → g x ≤ g 0 * q ^ ⌊x / t⌋₊ := by
  obtain ⟨q, hq0, hq1, hq⟩ := hg.2 t ht
  refine ⟨q, hq0, hq1, fun x hx ↦ ?_⟩
  have hstep : ∀ n : ℕ, g ((n : ℝ) * t) ≤ g 0 * q ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : 0 ≤ (n : ℝ) * t := mul_nonneg (Nat.cast_nonneg n) ht.le
      calc
        g (((n + 1 : ℕ) : ℝ) * t) = g ((n : ℝ) * t + t) := by push_cast; ring_nf
        _ ≤ q * g ((n : ℝ) * t) := hq ((n : ℝ) * t) hn
        _ ≤ q * (g 0 * q ^ n) := mul_le_mul_of_nonneg_left ih hq0.le
        _ = g 0 * q ^ (n + 1) := by ring
  have hnt_le : ((⌊x / t⌋₊ : ℕ) : ℝ) * t ≤ x :=
    (le_div_iff₀ ht).mp (Nat.floor_le (div_nonneg hx ht.le))
  have hnt_nonneg : 0 ≤ ((⌊x / t⌋₊ : ℕ) : ℝ) * t :=
    mul_nonneg (Nat.cast_nonneg _) ht.le
  exact (hg.le_of_le hnt_nonneg hnt_le).trans (hstep ⌊x / t⌋₊)

/-- Every measurable stably decreasing function vanishing on `(-∞, 0)` embeds into the Wiener
shift space `W(L∞, ℓ¹)`. -/
theorem IsStablyDecreasing.memWienerShiftSpace {g : ℝ → ℝ} (hg : IsStablyDecreasing g)
    (hmeas : AEStronglyMeasurable g volume) (hsupp : ∀ x : ℝ, x < 0 → g x = 0) :
    MemWienerShiftSpace (fun x ↦ (g x : ℂ)) := by
  obtain ⟨q, hq0, hq1, hq⟩ := hg.le_mul_pow_div zero_lt_one
  have hg0 : 0 ≤ g 0 := hg.nonneg le_rfl
  rw [memWienerShiftSpace_iff]
  refine ⟨Complex.continuous_ofReal.comp_aestronglyMeasurable hmeas,
    fun k ↦ g 0 * q ^ k.natAbs, fun k ↦ mul_nonneg hg0 (pow_nonneg hq0.le _), ?_,
    fun k x hx ↦ ?_⟩
  · rw [summable_int_iff_summable_nat_and_neg]
    have hnat : Summable (fun n : ℕ ↦ g 0 * q ^ n) :=
      (summable_geometric_of_lt_one hq0.le hq1).mul_left (g 0)
    exact ⟨by simpa only [Int.natAbs_natCast] using hnat,
      by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hnat⟩
  · rw [Complex.norm_real, Real.norm_eq_abs]
    by_cases hk : k < 0
    · have hxneg : x + (k : ℝ) < 0 := by
        have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
        linarith [hx.2]
      rw [hsupp _ hxneg, abs_zero]
      exact mul_nonneg hg0 (pow_nonneg hq0.le _)
    · have hk0 : 0 ≤ k := not_lt.mp hk
      have hk_real : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
      have hxk : 0 ≤ x + (k : ℝ) := add_nonneg hx.1 hk_real
      rw [abs_of_nonneg (hg.nonneg hxk)]
      have hfloor : ⌊(x + (k : ℝ)) / 1⌋₊ = k.natAbs := by
        rw [div_one, Nat.floor_eq_iff hxk]
        have hkn : (k.natAbs : ℝ) = (k : ℝ) := by
          rw [← Int.cast_natCast, Int.natAbs_of_nonneg hk0]
        rw [hkn]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      simpa only [hfloor] using hq (x + (k : ℝ)) hxk

/-- Every measurable stably decreasing function vanishing on `(-∞, 0)` belongs to `L²(ℝ, ℂ)`. -/
theorem IsStablyDecreasing.memLp_two {g : ℝ → ℝ} (hg : IsStablyDecreasing g)
    (hmeas : AEStronglyMeasurable g volume) (hsupp : ∀ x : ℝ, x < 0 → g x = 0) :
    MemLp (fun x ↦ (g x : ℂ)) 2 volume :=
  (hg.memWienerShiftSpace hmeas hsupp).memLp_two

/-- A real-valued function whose complexification lies in `L²(ℝ, ℂ)` is `AEStronglyMeasurable`
with respect to `volume`. -/
theorem aestronglyMeasurable_of_memLp_ofReal {g : ℝ → ℝ}
    (hg : MemLp (fun x ↦ (g x : ℂ)) 2 volume) : AEStronglyMeasurable g volume := by
  simpa only [Function.comp_def, Complex.ofReal_re] using
    Complex.continuous_re.comp_aestronglyMeasurable hg.aestronglyMeasurable

/-- Strict positivity below the support supremum: if `0 ≤ x` and
`ENNReal.ofReal x < posSupportSup g`, then `0 < g x`. -/
theorem IsStablyDecreasing.pos_of_lt_posSupportSup {g : ℝ → ℝ} (hg : IsStablyDecreasing g)
    {x : ℝ} (hx0 : 0 ≤ x) (hx : ENNReal.ofReal x < posSupportSup g) : 0 < g x := by
  rw [posSupportSup_def] at hx
  obtain ⟨_, ⟨y, ⟨hy0, hgy⟩, rfl⟩, hxy⟩ := lt_sSup_iff.mp hx
  have hlt : x < y := by
    by_contra hnot
    exact hxy.not_ge (ENNReal.ofReal_le_ofReal (not_lt.mp hnot))
  exact hgy.trans_le (hg.le_of_le hx0 hlt.le)

/-- Vanishing above the support supremum: if `0 ≤ x` and `posSupportSup g < ENNReal.ofReal x`,
then `g x = 0`. -/
theorem IsStablyDecreasing.eq_zero_of_posSupportSup_lt {g : ℝ → ℝ} (hg : IsStablyDecreasing g)
    {x : ℝ} (hx0 : 0 ≤ x) (hx : posSupportSup g < ENNReal.ofReal x) : g x = 0 := by
  refine le_antisymm ?_ (hg.nonneg hx0)
  by_contra hnot
  have hmem : ENNReal.ofReal x ∈ ENNReal.ofReal '' {y : ℝ | 0 ≤ y ∧ 0 < g y} :=
    ⟨x, ⟨hx0, not_le.mp hnot⟩, rfl⟩
  rw [posSupportSup_def] at hx
  exact hx.not_ge (le_sSup hmem)

/-- Left-hand limit at a finite support endpoint `x₀`: if `g` is stably decreasing, vanishes on
`(-∞, 0)`, and `posSupportSup g = ENNReal.ofReal x₀`, then `g` has a nonnegative left limit
`L = lim_{x → x₀⁻} g x` satisfying `L ≤ g x` on `[0, x₀)`. -/
theorem IsStablyDecreasing.exists_tendsto_left {g : ℝ → ℝ} (hg : IsStablyDecreasing g)
    (hsupp : ∀ x : ℝ, x < 0 → g x = 0) {x₀ : ℝ}
    (hx₀ : posSupportSup g = ENNReal.ofReal x₀) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto g (𝓝[<] x₀) (𝓝 L) ∧ ∀ x : ℝ, 0 ≤ x → x < x₀ → L ≤ g x := by
  rcases le_or_gt x₀ 0 with hx₀_le | hx₀_pos
  · refine ⟨0, le_rfl, ?_, fun x hx _ ↦ hg.nonneg hx⟩
    have hev : g =ᶠ[𝓝[<] x₀] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ hsupp y (hy.trans_le hx₀_le)
    exact tendsto_const_nhds.congr' hev.symm
  · let L : ℝ := sInf (g '' Set.Ico 0 x₀)
    have hne : (g '' Set.Ico 0 x₀).Nonempty := ⟨g 0, 0, ⟨le_rfl, hx₀_pos⟩, rfl⟩
    have hbdd : BddBelow (g '' Set.Ico 0 x₀) :=
      ⟨0, fun y ⟨x, hx, hy⟩ ↦ hy ▸ hg.nonneg hx.1⟩
    have hL_nonneg : 0 ≤ L := by
      refine le_csInf hne ?_
      rintro y ⟨x, hx, rfl⟩
      have hlt : ENNReal.ofReal x < posSupportSup g := by
        rw [hx₀]
        exact (ENNReal.ofReal_lt_ofReal_iff hx₀_pos).mpr hx.2
      exact (hg.pos_of_lt_posSupportSup hx.1 hlt).le
    have hL_le : ∀ x : ℝ, 0 ≤ x → x < x₀ → L ≤ g x :=
      fun x hx hxlt ↦ csInf_le hbdd ⟨x, ⟨hx, hxlt⟩, rfl⟩
    refine ⟨L, hL_nonneg, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_, hL_le⟩
    obtain ⟨z, ⟨a, ha, rfl⟩, hza⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right L hε)
    have hmem : Set.Ioo a x₀ ∈ 𝓝[<] x₀ := by
      rw [← Set.Ioi_inter_Iio]
      exact Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds ha.2)) self_mem_nhdsWithin
    refine Filter.eventually_of_mem hmem fun y hy ↦ ?_
    have hLy : L ≤ g y := hL_le y (ha.1.trans hy.1.le) hy.2
    have hya : g y ≤ g a := hg.le_of_le ha.1 hy.1.le
    rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith, by linarith⟩

/-- A stably decreasing function with finite support supremum `x₀` is strictly decreasing on
`[0, x₀]`. -/
theorem IsStablyDecreasing.strictAntiOn_Icc {g : ℝ → ℝ} (hg : IsStablyDecreasing g)
    {x₀ : ℝ} (hx₀ : posSupportSup g = ENNReal.ofReal x₀) :
    StrictAntiOn g (Set.Icc (0 : ℝ) x₀) := by
  intro x hx y hy hxy
  have hx₀_pos : 0 < x₀ := hx.1.trans_lt (hxy.trans_le hy.2)
  have hxg_pos : 0 < g x := by
    have hlt : ENNReal.ofReal x < posSupportSup g := by
      rw [hx₀]
      exact (ENNReal.ofReal_lt_ofReal_iff hx₀_pos).mpr (hxy.trans_le hy.2)
    exact hg.pos_of_lt_posSupportSup hx.1 hlt
  have hdec_of_pos : 0 < g y → g y < g x := fun hgy ↦ by
    obtain ⟨q, _, hq1, hq⟩ := hg.2 (y - x) (sub_pos.mpr hxy)
    have hstep : g y ≤ q * g x := by simpa only [add_sub_cancel] using hq x hx.1
    exact hstep.trans_lt (mul_lt_of_lt_one_left hxg_pos hq1)
  rcases lt_or_eq_of_le hy.2 with hy_lt | rfl
  · have hlt : ENNReal.ofReal y < posSupportSup g := by
      rw [hx₀]
      exact (ENNReal.ofReal_lt_ofReal_iff hx₀_pos).mpr hy_lt
    exact hdec_of_pos (hg.pos_of_lt_posSupportSup hy.1 hlt)
  · rcases eq_or_lt_of_le (hg.nonneg hy.1) with hgy0 | hgy_pos
    · rw [← hgy0]
      exact hxg_pos
    · exact hdec_of_pos hgy_pos

/-- Conversely, every nonnegative function supported on `(-∞, x₀]` (`0 ≤ x₀`) that is strictly
decreasing on `[0, x₀]` is stably decreasing on `[0, ∞)` with
`posSupportSup g = ENNReal.ofReal x₀`. -/
theorem isStablyDecreasing_of_strictAntiOn_Icc {g : ℝ → ℝ} {x₀ : ℝ} (hx₀ : 0 ≤ x₀)
    (hnonneg : ∀ x ∈ Set.Icc (0 : ℝ) x₀, 0 ≤ g x) (hzero : ∀ x : ℝ, x₀ < x → g x = 0)
    (hanti : StrictAntiOn g (Set.Icc (0 : ℝ) x₀)) :
    IsStablyDecreasing g ∧ posSupportSup g = ENNReal.ofReal x₀ := by
  have hg_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ g x := fun x hx ↦ by
    by_cases hxx₀ : x ≤ x₀
    · exact hnonneg x ⟨hx, hxx₀⟩
    · rw [hzero x (not_le.mp hxx₀)]
  have hsd : IsStablyDecreasing g := by
    refine ⟨hg_nn, fun t ht ↦ ?_⟩
    obtain ⟨s, hs_sub, hs_fin, hcov⟩ := isCompact_Icc.elim_finite_subcover_image
      (fun (c : ℝ) (_ : c ∈ Set.Icc (0 : ℝ) x₀) ↦ Metric.isOpen_ball (x := c) (ε := t / 4))
      fun c _ ↦ Set.mem_iUnion₂.mpr ⟨c, ‹_›, Metric.mem_ball_self (by positivity)⟩
    let sF : Finset ℝ := hs_fin.toFinset
    have hs_ne : sF.Nonempty := by
      have h0 : (0 : ℝ) ∈ ⋃ c ∈ s, Metric.ball c (t / 4) := hcov ⟨le_rfl, hx₀⟩
      obtain ⟨c, hc, _⟩ := Set.mem_iUnion₂.mp h0
      exact ⟨c, hs_fin.mem_toFinset.mpr hc⟩
    let qc : ℝ → ℝ := fun c ↦
      if c + 3 * t / 4 ≤ x₀ then max (1 / 2) (g (c + 3 * t / 4) / g (c + t / 4)) else 1 / 2
    have hqc_lt : ∀ c ∈ sF, 0 < qc c ∧ qc c < 1 := fun c hc ↦ by
      have hc_mem : c ∈ Set.Icc (0 : ℝ) x₀ := hs_sub (hs_fin.mem_toFinset.mp hc)
      dsimp only [qc]
      split_ifs with hle
      · have hc1 : c + t / 4 ∈ Set.Icc (0 : ℝ) x₀ := ⟨by linarith [hc_mem.1], by linarith⟩
        have hc3 : c + 3 * t / 4 ∈ Set.Icc (0 : ℝ) x₀ := ⟨by linarith [hc_mem.1], hle⟩
        have hlt : g (c + 3 * t / 4) < g (c + t / 4) := hanti hc1 hc3 (by linarith)
        have hnn3 : 0 ≤ g (c + 3 * t / 4) := hnonneg _ hc3
        have hpos1 : 0 < g (c + t / 4) := hnn3.trans_lt hlt
        exact ⟨lt_max_of_lt_left (by norm_num),
          max_lt (by norm_num) ((div_lt_one hpos1).mpr hlt)⟩
      · norm_num
    let q : ℝ := sF.sup' hs_ne qc
    have hq_pos : 0 < q := by
      obtain ⟨c₀, hc₀⟩ := hs_ne
      exact (hqc_lt c₀ hc₀).1.trans_le (Finset.le_sup' qc hc₀)
    have hq_lt : q < 1 := (Finset.sup'_lt_iff hs_ne).mpr fun c hc ↦ (hqc_lt c hc).2
    refine ⟨q, hq_pos, hq_lt, fun x hx ↦ ?_⟩
    by_cases hxt : x₀ < x + t
    · rw [hzero _ hxt]
      exact mul_nonneg hq_pos.le (hg_nn x hx)
    · have hxt_le : x + t ≤ x₀ := not_lt.mp hxt
      have hx_mem : x ∈ Set.Icc (0 : ℝ) x₀ := ⟨hx, by linarith⟩
      obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp (hcov hx_mem)
      have hc_mem : c ∈ Set.Icc (0 : ℝ) x₀ := hs_sub hc
      have hcF : c ∈ sF := hs_fin.mem_toFinset.mpr hc
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hxc
      have hle_x₀ : c + 3 * t / 4 ≤ x₀ := by linarith
      have hc1 : c + t / 4 ∈ Set.Icc (0 : ℝ) x₀ := ⟨by linarith [hc_mem.1], by linarith⟩
      have hc3 : c + 3 * t / 4 ∈ Set.Icc (0 : ℝ) x₀ := ⟨by linarith [hc_mem.1], hle_x₀⟩
      have hxt_mem : x + t ∈ Set.Icc (0 : ℝ) x₀ := ⟨by linarith, hxt_le⟩
      have hlt_c1 : g (c + t / 4) ≤ g x := hanti.antitoneOn hx_mem hc1 (by linarith)
      have hlt_c3 : g (x + t) ≤ g (c + 3 * t / 4) := hanti.antitoneOn hc3 hxt_mem (by linarith)
      have hpos1 : 0 < g (c + t / 4) := (hnonneg _ hc3).trans_lt (hanti hc1 hc3 (by linarith))
      have hqc_eq : qc c = max (1 / 2) (g (c + 3 * t / 4) / g (c + t / 4)) := ite_eq_left hle_x₀
      have hratio : g (c + 3 * t / 4) / g (c + t / 4) ≤ q :=
        (le_max_right _ _).trans (hqc_eq ▸ Finset.le_sup' qc hcF)
      calc
        g (x + t) ≤ g (c + 3 * t / 4) := hlt_c3
        _ = (g (c + 3 * t / 4) / g (c + t / 4)) * g (c + t / 4) :=
            (div_mul_cancel₀ _ hpos1.ne').symm
        _ ≤ q * g (c + t / 4) := mul_le_mul_of_nonneg_right hratio hpos1.le
        _ ≤ q * g x := mul_le_mul_of_nonneg_left hlt_c1 hq_pos.le
  refine ⟨hsd, ?_⟩
  rcases eq_or_lt_of_le hx₀ with rfl | hx₀_pos
  · simp only [ENNReal.ofReal_zero]
    rw [posSupportSup_def]
    refine le_antisymm (sSup_le ?_) zero_le
    rintro _ ⟨x, ⟨hx0, hgx⟩, rfl⟩
    have hx_le : x ≤ 0 := by
      by_contra hnot
      rw [hzero x (not_le.mp hnot)] at hgx
      exact lt_irrefl 0 hgx
    rw [le_antisymm hx_le hx0, ENNReal.ofReal_zero]
  · have hsub : Set.Ico (0 : ℝ) x₀ ⊆ {x : ℝ | 0 ≤ x ∧ 0 < g x} := fun x hx ↦
      ⟨hx.1, (hnonneg x₀ ⟨hx₀, le_rfl⟩).trans_lt (hanti ⟨hx.1, hx.2.le⟩ ⟨hx₀, le_rfl⟩ hx.2)⟩
    have hsup_sub : {x : ℝ | 0 ≤ x ∧ 0 < g x} ⊆ Set.Icc (0 : ℝ) x₀ := fun x ⟨hx0, hgx⟩ ↦
      ⟨hx0, by
        by_contra hnot
        rw [hzero x (not_le.mp hnot)] at hgx
        exact lt_irrefl 0 hgx⟩
    have hbdd : BddAbove {x : ℝ | 0 ≤ x ∧ 0 < g x} := bddAbove_Icc.mono hsup_sub
    have hne : {x : ℝ | 0 ≤ x ∧ 0 < g x}.Nonempty :=
      ⟨0, hsub ⟨le_rfl, hx₀_pos⟩⟩
    rw [posSupportSup_eq_ofReal_sSup hbdd hne]
    congr 1
    exact le_antisymm
      (csSup_le hne fun x hx ↦ (hsup_sub hx).2)
      ((csSup_Ico hx₀_pos).symm ▸ csSup_le_csSup hbdd ⟨0, le_rfl, hx₀_pos⟩ hsub)

/-- Compactly supported equivalence: for a nonnegative function supported on `(-∞, x₀]` (`0 ≤ x₀`),
`IsStablyDecreasing g ∧ posSupportSup g = ENNReal.ofReal x₀` holds if and only if `g` is strictly
decreasing on `[0, x₀]`. -/
theorem isStablyDecreasing_iff_strictAntiOn_Icc {g : ℝ → ℝ} {x₀ : ℝ} (hx₀ : 0 ≤ x₀)
    (hnonneg : ∀ x ∈ Set.Icc (0 : ℝ) x₀, 0 ≤ g x) (hzero : ∀ x : ℝ, x₀ < x → g x = 0) :
    (IsStablyDecreasing g ∧ posSupportSup g = ENNReal.ofReal x₀) ↔
      StrictAntiOn g (Set.Icc (0 : ℝ) x₀) :=
  ⟨fun ⟨hg, hsup⟩ ↦ hg.strictAntiOn_Icc hsup,
    isStablyDecreasing_of_strictAntiOn_Icc hx₀ hnonneg hzero⟩

/-! ### Benchmark witnesses -/

/-- Positive witness (vanishing left limit): `(1 - x) * 1_{[0, 1]}(x)` is stably decreasing with
support supremum `1` and left limit `0` at `1⁻`. -/
theorem isStablyDecreasing_one_sub_indicator_Icc :
    IsStablyDecreasing (fun x : ℝ ↦ if x ∈ Set.Icc (0 : ℝ) 1 then 1 - x else 0) ∧
      posSupportSup (fun x : ℝ ↦ if x ∈ Set.Icc (0 : ℝ) 1 then 1 - x else 0) =
        ENNReal.ofReal 1 ∧
      Tendsto (fun x : ℝ ↦ if x ∈ Set.Icc (0 : ℝ) 1 then 1 - x else 0) (𝓝[<] 1) (𝓝 0) := by
  let g : ℝ → ℝ := fun x ↦ if x ∈ Set.Icc (0 : ℝ) 1 then 1 - x else 0
  have hg_nonneg : ∀ y : ℝ, 0 ≤ g y := fun y ↦ by
    dsimp only [g]
    split_ifs with hy
    · linarith [hy.2]
    · exact le_rfl
  have hsupp_eq : {x : ℝ | 0 ≤ x ∧ 0 < g x} = Set.Ico (0 : ℝ) 1 := by
    ext x
    simp only [g, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ico]
    constructor
    · rintro ⟨hx0, hpos⟩
      split_ifs at hpos with hx
      · exact ⟨hx0, by linarith⟩
      · exact (lt_irrefl 0 hpos).elim
    · rintro ⟨hx0, hx1⟩
      refine ⟨hx0, ?_⟩
      simp only [hx0, hx1.le, and_self, ↓reduceIte]
      linarith
  refine ⟨⟨fun x _ ↦ hg_nonneg x, fun t ht ↦ ?_⟩, ?_, ?_⟩
  · refine ⟨if t < 1 then 1 - t else 1 / 2, ?_, ?_, fun x hx ↦ ?_⟩
    · split_ifs <;> linarith
    · split_ifs <;> linarith
    · by_cases hxt : x + t ∈ Set.Icc (0 : ℝ) 1
      · by_cases hlt1 : x + t < 1
        · have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx, by linarith⟩
          have ht_lt : t < 1 := by linarith
          dsimp only
          simp only [hxt, hx_mem, ht_lt, ↓reduceIte]
          nlinarith
        · have h1 : x + t = 1 := le_antisymm hxt.2 (not_lt.mp hlt1)
          dsimp only
          simp only [hxt, ↓reduceIte]
          rw [h1, sub_self]
          exact mul_nonneg (by split_ifs <;> linarith) (hg_nonneg x)
      · dsimp only
        simp only [hxt, ↓reduceIte]
        exact mul_nonneg (by split_ifs <;> linarith) (hg_nonneg x)
  · rw [posSupportSup_eq_ofReal_sSup (by rw [hsupp_eq]; exact bddAbove_Ico)
      (by rw [hsupp_eq]; exact ⟨0, ⟨le_rfl, zero_lt_one⟩⟩), hsupp_eq, csSup_Ico zero_lt_one]
  · have hmem : Set.Ico (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := by
      rw [← Set.Ici_inter_Iio]
      exact Filter.inter_mem (nhdsWithin_le_nhds (Ici_mem_nhds zero_lt_one)) self_mem_nhdsWithin
    have hev : g =ᶠ[𝓝[<] (1 : ℝ)] fun x ↦ 1 - x :=
      Filter.eventually_of_mem hmem fun x hx ↦ by
        dsimp only [g]
        simp only [Set.mem_Icc, hx.1, hx.2.le, and_self, ↓reduceIte]
    have htend : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have hcont : Continuous (fun x : ℝ ↦ (1 : ℝ) - x) := by fun_prop
      rw [← sub_self (1 : ℝ)]
      exact hcont.continuousWithinAt
    exact htend.congr' hev.symm

/-- Positive witness (strictly positive left limit): `exp (-x) * 1_{[0, 1]}(x)` is stably
decreasing with support supremum `1` and positive left limit `exp (-1)` at `1⁻`. -/
theorem isStablyDecreasing_exp_neg_indicator_Icc :
    IsStablyDecreasing (fun x : ℝ ↦ if x ∈ Set.Icc (0 : ℝ) 1 then Real.exp (-x) else 0) ∧
      posSupportSup (fun x : ℝ ↦ if x ∈ Set.Icc (0 : ℝ) 1 then Real.exp (-x) else 0) =
        ENNReal.ofReal 1 ∧
      Tendsto (fun x : ℝ ↦ if x ∈ Set.Icc (0 : ℝ) 1 then Real.exp (-x) else 0)
        (𝓝[<] 1) (𝓝 (Real.exp (-1))) ∧
      0 < Real.exp (-1) := by
  let g : ℝ → ℝ := fun x ↦ if x ∈ Set.Icc (0 : ℝ) 1 then Real.exp (-x) else 0
  have hg_nonneg : ∀ y : ℝ, 0 ≤ g y := fun y ↦ by
    dsimp only [g]
    split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have hsupp_eq : {x : ℝ | 0 ≤ x ∧ 0 < g x} = Set.Icc (0 : ℝ) 1 := by
    ext x
    simp only [g, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨hx0, hpos⟩
      split_ifs at hpos with hx
      · exact hx
      · exact (lt_irrefl 0 hpos).elim
    · intro hx
      refine ⟨hx.1, ?_⟩
      simp only [hx.1, hx.2, and_self, ↓reduceIte]
      exact Real.exp_pos (-x)
  refine ⟨⟨fun x _ ↦ hg_nonneg x, fun t ht ↦ ?_⟩, ?_, ?_, Real.exp_pos (-1)⟩
  · refine ⟨Real.exp (-t), Real.exp_pos (-t), Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht),
      fun x hx ↦ ?_⟩
    by_cases hxt : x + t ∈ Set.Icc (0 : ℝ) 1
    · have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx, by linarith [hxt.2]⟩
      dsimp only
      simp only [hxt, hx_mem, ↓reduceIte, neg_add, Real.exp_add, mul_comm (Real.exp (-x))]
      exact le_rfl
    · dsimp only
      simp only [hxt, ↓reduceIte]
      exact mul_nonneg (Real.exp_pos (-t)).le (hg_nonneg x)
  · rw [posSupportSup_eq_ofReal_sSup (by rw [hsupp_eq]; exact bddAbove_Icc)
      (by rw [hsupp_eq]; exact ⟨0, ⟨le_rfl, zero_le_one⟩⟩), hsupp_eq, csSup_Icc zero_le_one]
  · have hmem : Set.Ico (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := by
      rw [← Set.Ici_inter_Iio]
      exact Filter.inter_mem (nhdsWithin_le_nhds (Ici_mem_nhds zero_lt_one)) self_mem_nhdsWithin
    have hev : g =ᶠ[𝓝[<] (1 : ℝ)] fun x ↦ Real.exp (-x) :=
      Filter.eventually_of_mem hmem fun x hx ↦ by
        dsimp only [g]
        simp only [Set.mem_Icc, hx.1, hx.2.le, and_self, ↓reduceIte]
    have htend : Tendsto (fun x : ℝ ↦ Real.exp (-x)) (𝓝[<] (1 : ℝ)) (𝓝 (Real.exp (-1))) :=
      (Real.continuous_exp.comp continuous_neg).continuousWithinAt
    exact htend.congr' hev.symm

/-- Positive witness (unbounded support): for `c > 0`, `exp (-c * x) * 1_{[0, ∞)}(x)` is stably
decreasing with `posSupportSup = ⊤`. -/
theorem isStablyDecreasing_exp_neg_mul_indicator_Ici {c : ℝ} (hc : 0 < c) :
    IsStablyDecreasing (fun x : ℝ ↦ if 0 ≤ x then Real.exp (-c * x) else 0) ∧
      posSupportSup (fun x : ℝ ↦ if 0 ≤ x then Real.exp (-c * x) else 0) = ⊤ := by
  let g : ℝ → ℝ := fun x ↦ if 0 ≤ x then Real.exp (-c * x) else 0
  have hsupp_eq : {x : ℝ | 0 ≤ x ∧ 0 < g x} = Set.Ici (0 : ℝ) := by
    ext x
    simp only [g, Set.mem_ofPred_eq, Set.mem_Ici]
    constructor
    · exact fun h ↦ h.1
    · intro hx
      refine ⟨hx, ?_⟩
      simp only [hx, ↓reduceIte]
      exact Real.exp_pos (-c * x)
  refine ⟨⟨fun x hx ↦ ?_, fun t ht ↦ ?_⟩, ?_⟩
  · dsimp only [g]
    simp only [hx, ↓reduceIte, (Real.exp_pos _).le]
  · refine ⟨Real.exp (-c * t), Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith),
      fun x hx ↦ ?_⟩
    dsimp only [g]
    simp only [add_nonneg hx ht.le, hx, ↓reduceIte,
      show -c * (x + t) = -c * t + -c * x by ring, Real.exp_add, le_rfl]
  · rw [posSupportSup_eq_top_iff, hsupp_eq]
    exact not_bddAbove_Ici 0

/-- Negative witness: the interval indicator `1_{[0, 1]}` is nonincreasing on `[0, ∞)` and
compactly supported, yet is not stably decreasing. -/
theorem not_isStablyDecreasing_indicator_Icc :
    ¬ IsStablyDecreasing (fun x : ℝ ↦ if x ∈ Set.Icc (0 : ℝ) 1 then 1 else 0) := by
  intro hg
  obtain ⟨q, _, hq1, hq⟩ := hg.2 (1 / 2) (by norm_num)
  have h0 := hq 0 le_rfl
  norm_num at h0
  linarith

end Papers.arxiv_2505_14207
