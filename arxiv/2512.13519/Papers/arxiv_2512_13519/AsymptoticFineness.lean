module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amadou Sy, Masseye Gaye, "Récurrence ou
   non minimalité des adhérences des d'orbites irréguliéres du flot horocyclique de finesse
   infinie", arXiv:2512.13519, https://arxiv.org/abs/2512.13519. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2512_13519.BusemannAndCrossRatio
public import Papers.arxiv_2512_13519.LimitSet
public import TauCeti.Analysis.Complex.Fuchsian.ProperAction
public import TauCeti.Analysis.Complex.Fuchsian.Shimizu
public import TauCeti.Analysis.Complex.UpperHalfPlane.Compactification
public import TauCeti.Analysis.Complex.UpperHalfPlane.Displacement
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import TauCeti.Topology.MetricSpace.IsometricSMul

/-!
# Injectivity Radius, Asymptotic Fineness, and Matrix Estimates

Formalization of the injectivity radius, asymptotic fineness along geodesic rays, vertical
geodesic displacement identity, and the key matrix-coefficient extraction lemmas from Sections 1
and 3 of Masseye Gaye and Amadou Sy, *R\'ecurrence ou non minimalit\'e des adh\'erences des
orbites irr\'eguli\`eres du flot horocyclique de finesse infinie* (`arXiv:2512.13519v2`,
`Minimality.tex`). In the proof of Lemma 3.2, we use `t_n = Real.log |b_n|` (rather than the
manuscript's `t_n = ln(b_n^2)`) to obtain the intended simplification without altering Lemma 3.2's
statement; see `README.md` (`Formalization Notes`) and `Papers.arxiv_2512_13519.Errata`.

## Main declarations

* `Papers.arxiv_2512_13519.injRadius`, `Papers.arxiv_2512_13519.injRadius_def`,
  `Papers.arxiv_2512_13519.injRadius_smul`, `Papers.arxiv_2512_13519.le_injRadius_iff`,
  `Papers.arxiv_2512_13519.injRadius_le_of_ne_one`,
  `Papers.arxiv_2512_13519.injRadius_eq_top_of_subsingleton`: the injectivity radius of `Γ \ ℍ`
  at `z : ℍ` in `ℝ≥0∞` and its `Γ`-invariance and order characterization.
* `Papers.arxiv_2512_13519.rayAsymptoticFineness`,
  `Papers.arxiv_2512_13519.rayAsymptoticFineness_def`,
  `Papers.arxiv_2512_13519.rayAsymptoticFineness_mul`,
  `Papers.arxiv_2512_13519.rayAsymptoticFineness_eq_top_iff`,
  `Papers.arxiv_2512_13519.tendsto_dist_geodesicLine_of_rayAsymptoticFineness_eq_top`: the
  asymptotic fineness `liminf_{t → +∞} injRadius Γ (geodesicLine g t)` along a geodesic ray,
  left-invariance under `Γ`, and divergence of nontrivial displacements under infinite fineness.
* `Papers.arxiv_2512_13519.cosh_dist_geodesicLine_one_smul`: hyperbolic cosine of the
  displacement of `i e^t` under `A ∈ SL(2, ℝ)` in terms of the matrix entries of `A`.
* `Papers.arxiv_2512_13519.exists_seq_of_infty_mem_irregularLimitSet` and
  `Papers.arxiv_2512_13519.exists_gamma_seq_of_infty_mem_irregularLimitSet`: extraction of a
  sequence in `Γ` (and lifted representatives in `SL(2, ℝ)`) witnessing `∞ ∈ Λ_irr(Γ)` with
  controlled imaginary parts, `γ_n • I → ∞`, `γ_n • ∞ → ∞`, and convergent lower-row entries.
* `Papers.arxiv_2512_13519.tendsto_abs_topLeft_atTop_of_infiniteFineness`: divergence `|a_n| → +∞`
  of the upper-left entries of such a sequence when the upward vertical ray has infinite
  asymptotic fineness.

## Source correspondence

* `Minimality.tex` (`arXiv:2512.13519v2`):
  - Section 1 and Section 3: `injRadius`, `rayAsymptoticFineness`, `rayAsymptoticFineness_mul`,
    `rayAsymptoticFineness_eq_top_iff`,
    `tendsto_dist_geodesicLine_of_rayAsymptoticFineness_eq_top`, and
    `cosh_dist_geodesicLine_one_smul`.
  - Section 3, Lemma 3.1: `exists_seq_of_infty_mem_irregularLimitSet` and
    `exists_gamma_seq_of_infty_mem_irregularLimitSet`.
  - Section 3, Lemma 3.2: `tendsto_abs_topLeft_atTop_of_infiniteFineness`.
-/

public section

noncomputable section

open Bornology Filter Matrix MulAction OnePoint Set Topology UpperHalfPlane
open Matrix.ProjectiveSpecialLinearGroup (isParabolic_upperRightHom_iff
  mk_smul_infty_eq_infty_iff upperRightHom)
open Matrix.SpecialLinearGroup (cosh_dist_smul_I dilation dilation_conj_apply_one_one
  dilation_conj_apply_one_zero dilation_conj_apply_zero_one dilation_conj_apply_zero_zero
  dilation_inv)
open TauCeti.UpperHalfPlane (exists_coe_smul_eq_mul_add_of_smul_infty geodesicLine
  geodesicLine_one_eq_dilation_smul_I isCompact_setOf_re_mem_Icc_im_mem_Icc smul_geodesicLine
  upperRightHom_smul)
open scoped ENNReal MatrixGroups OnePoint Pointwise Topology

namespace Papers.arxiv_2512_13519

/-! ### Injectivity Radius on `Γ \ ℍ` -/

/-- The injectivity radius of the quotient `Γ \ ℍ` at a lift `z : ℍ`, defined in `ℝ≥0∞` as the
infimum of the hyperbolic distances `dist z (γ • z)` over all nontrivial elements `γ ∈ Γ`. -/
@[expose] def injRadius (Γ : Subgroup PSL(2, ℝ)) (z : ℍ) : ℝ≥0∞ :=
  ⨅ γ ∈ {γ : Γ | γ ≠ 1}, ENNReal.ofReal (dist z ((γ : PSL(2, ℝ)) • z))

/-- Unfolding equation for `injRadius`. -/
theorem injRadius_def (Γ : Subgroup PSL(2, ℝ)) (z : ℍ) :
    injRadius Γ z = ⨅ γ ∈ {γ : Γ | γ ≠ 1}, ENNReal.ofReal (dist z ((γ : PSL(2, ℝ)) • z)) :=
  rfl

/-- Lower-bound characterization for `injRadius`: `r ≤ injRadius Γ z` if and only if every
nontrivial `γ ∈ Γ` displaces `z` by at least `r`. -/
theorem le_injRadius_iff {Γ : Subgroup PSL(2, ℝ)} {z : ℍ} {r : ℝ≥0∞} :
    r ≤ injRadius Γ z ↔ ∀ γ : Γ, γ ≠ 1 → r ≤ ENNReal.ofReal (dist z ((γ : PSL(2, ℝ)) • z)) := by
  simp [injRadius_def]

/-- Any nontrivial element `γ ∈ Γ` bounds `injRadius Γ z` from above by `dist z (γ • z)`. -/
theorem injRadius_le_of_ne_one {Γ : Subgroup PSL(2, ℝ)} (z : ℍ) {γ : Γ} (hγ : γ ≠ 1) :
    injRadius Γ z ≤ ENNReal.ofReal (dist z ((γ : PSL(2, ℝ)) • z)) :=
  iInf₂_le γ hγ

/-- When `Γ` is trivial (`Subsingleton Γ`), the injectivity radius is `⊤` everywhere. -/
theorem injRadius_eq_top_of_subsingleton (Γ : Subgroup PSL(2, ℝ)) [Subsingleton Γ] (z : ℍ) :
    injRadius Γ z = ⊤ := by
  rw [eq_top_iff, le_injRadius_iff]
  intro γ hγ
  exact absurd (Subsingleton.elim γ 1) hγ

/-- The injectivity radius is invariant under the left action of `Γ` on `ℍ`. -/
@[simp]
theorem injRadius_smul (Γ : Subgroup PSL(2, ℝ)) (γ : Γ) (z : ℍ) :
    injRadius Γ ((γ : PSL(2, ℝ)) • z) = injRadius Γ z := by
  refine le_antisymm ?_ ?_
  · rw [le_injRadius_iff]
    intro α hα
    let β : Γ := γ * α * γ⁻¹
    have hβ : β ≠ 1 := by
      intro h1
      have hconj : γ * α * γ⁻¹ = 1 := h1
      have hα1 : α = 1 := by
        calc α = γ⁻¹ * (γ * α * γ⁻¹) * γ := by group
          _ = γ⁻¹ * 1 * γ := by rw [hconj]
          _ = 1 := by group
      exact hα hα1
    have hdist :
        dist ((γ : PSL(2, ℝ)) • z) ((β : PSL(2, ℝ)) • ((γ : PSL(2, ℝ)) • z)) =
          dist z ((α : PSL(2, ℝ)) • z) := by
      have hmul : (β : PSL(2, ℝ)) * (γ : PSL(2, ℝ)) = (γ : PSL(2, ℝ)) * (α : PSL(2, ℝ)) := by
        simp only [β, Subgroup.coe_mul, Subgroup.coe_inv]
        group
      rw [← mul_smul, hmul, mul_smul, dist_smul]
    rw [← hdist]
    exact injRadius_le_of_ne_one ((γ : PSL(2, ℝ)) • z) hβ
  · rw [le_injRadius_iff]
    intro α hα
    let β : Γ := γ⁻¹ * α * γ
    have hβ : β ≠ 1 := by
      intro h1
      have hconj : γ⁻¹ * α * γ = 1 := h1
      have hα1 : α = 1 := by
        calc α = γ * (γ⁻¹ * α * γ) * γ⁻¹ := by group
          _ = γ * 1 * γ⁻¹ := by rw [hconj]
          _ = 1 := by group
      exact hα hα1
    have hdist :
        dist z ((β : PSL(2, ℝ)) • z) =
          dist ((γ : PSL(2, ℝ)) • z) ((α : PSL(2, ℝ)) • ((γ : PSL(2, ℝ)) • z)) := by
      have hmul : (γ : PSL(2, ℝ)) * (β : PSL(2, ℝ)) = (α : PSL(2, ℝ)) * (γ : PSL(2, ℝ)) := by
        simp only [β, Subgroup.coe_mul, Subgroup.coe_inv]
        group
      rw [← dist_smul (γ : PSL(2, ℝ)), ← mul_smul, hmul, mul_smul]
    rw [← hdist]
    exact injRadius_le_of_ne_one z hβ

/-! ### Asymptotic Fineness Along a Geodesic Ray -/

/-- The asymptotic fineness of the geodesic ray `t ↦ geodesicLine g t` (`t ≥ 0`) on `Γ \ ℍ`,
defined as `liminf_{t → +∞} injRadius Γ (geodesicLine g t)` in `ℝ≥0∞`. -/
@[expose] def rayAsymptoticFineness (Γ : Subgroup PSL(2, ℝ)) (g : PSL(2, ℝ)) : ℝ≥0∞ :=
  Filter.liminf (fun t : ℝ ↦ injRadius Γ (geodesicLine g t)) atTop

/-- Unfolding equation for `rayAsymptoticFineness`. -/
theorem rayAsymptoticFineness_def (Γ : Subgroup PSL(2, ℝ)) (g : PSL(2, ℝ)) :
    rayAsymptoticFineness Γ g =
      Filter.liminf (fun t : ℝ ↦ injRadius Γ (geodesicLine g t)) atTop :=
  rfl

/-- Left multiplication by an element of `Γ` leaves `rayAsymptoticFineness` unchanged. -/
theorem rayAsymptoticFineness_mul (Γ : Subgroup PSL(2, ℝ)) (γ : Γ) (g : PSL(2, ℝ)) :
    rayAsymptoticFineness Γ ((γ : PSL(2, ℝ)) * g) = rayAsymptoticFineness Γ g := by
  simp only [rayAsymptoticFineness_def, ← smul_geodesicLine, injRadius_smul]

/-- Infinite asymptotic fineness along `geodesicLine g` is equivalent to
`injRadius Γ (geodesicLine g t)` converging to `⊤` as `t → +∞`. -/
theorem rayAsymptoticFineness_eq_top_iff (Γ : Subgroup PSL(2, ℝ)) (g : PSL(2, ℝ)) :
    rayAsymptoticFineness Γ g = ⊤ ↔
      Tendsto (fun t : ℝ ↦ injRadius Γ (geodesicLine g t)) atTop (𝓝 ⊤) := by
  refine ⟨fun htop ↦ ?_, fun htend ↦ htend.liminf_eq⟩
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ (not_top_lt ha).elim⟩
  have hlt : a < Filter.liminf (fun t : ℝ ↦ injRadius Γ (geodesicLine g t)) atTop := by
    rw [← rayAsymptoticFineness_def, htop]
    exact ha
  exact Filter.eventually_lt_of_lt_liminf hlt

/-- If a geodesic ray `geodesicLine g` has infinite asymptotic fineness, then for every sequence of
times `t n → +∞` and every sequence `γ n ∈ Γ \ {1}`, the displacements
`dist (geodesicLine g (t n)) (γ n • geodesicLine g (t n))` diverge to `+∞`. -/
theorem tendsto_dist_geodesicLine_of_rayAsymptoticFineness_eq_top
    {Γ : Subgroup PSL(2, ℝ)} {g : PSL(2, ℝ)} (hfin : rayAsymptoticFineness Γ g = ⊤)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {γ : ℕ → Γ} (hγ : ∀ n, γ n ≠ 1) :
    Tendsto
      (fun n ↦ dist (geodesicLine g (t n)) ((γ n : PSL(2, ℝ)) • geodesicLine g (t n)))
      atTop atTop := by
  have htop : Tendsto (fun n ↦ injRadius Γ (geodesicLine g (t n))) atTop (𝓝 ⊤) :=
    ((rayAsymptoticFineness_eq_top_iff Γ g).mp hfin).comp ht
  rw [tendsto_atTop]
  intro R
  let B : ℝ := max R 0
  have hB : 0 ≤ B := le_max_right R 0
  have hev : ∀ᶠ n in atTop, ENNReal.ofReal B < injRadius Γ (geodesicLine g (t n)) :=
    (tendsto_order.mp htop).1 (ENNReal.ofReal B) ENNReal.ofReal_lt_top
  filter_upwards [hev] with n hn
  have hle : ENNReal.ofReal B <
      ENNReal.ofReal (dist (geodesicLine g (t n)) ((γ n : PSL(2, ℝ)) • geodesicLine g (t n))) :=
    lt_of_lt_of_le hn (injRadius_le_of_ne_one (geodesicLine g (t n)) (hγ n))
  exact (le_max_left R 0).trans ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hB).mp hle).le

/-! ### Hyperbolic Displacement Along the Vertical Geodesic -/

/-- Exact formula for `cosh (dist (i e^t) (A • (i e^t)))` in terms of the matrix entries of
`A ∈ SL(2, ℝ)`. -/
theorem cosh_dist_geodesicLine_one_smul (A : SL(2, ℝ)) (t : ℝ) :
    Real.cosh (dist (geodesicLine 1 t) ((A : PSL(2, ℝ)) • geodesicLine 1 t)) =
      (A 0 1 ^ 2 * Real.exp (-2 * t) + A 1 0 ^ 2 * Real.exp (2 * t) + A 0 0 ^ 2 + A 1 1 ^ 2) /
        2 := by
  rw [geodesicLine_one_eq_dilation_smul_I, UpperHalfPlane.pslMk_smul, dist_comm]
  have hconj :
      dist (A • (dilation t • UpperHalfPlane.I)) (dilation t • UpperHalfPlane.I) =
        dist ((dilation (-t) * A * dilation (-(-t))) • UpperHalfPlane.I) UpperHalfPlane.I := by
    have h := (TauCeti.dist_conj_smul (dilation t)⁻¹ A UpperHalfPlane.I).symm
    simpa [dilation_inv] using h
  rw [hconj, cosh_dist_smul_I, dilation_conj_apply_zero_zero, dilation_conj_apply_zero_one,
    dilation_conj_apply_one_zero, dilation_conj_apply_one_one, neg_neg]
  have he1 : (Real.exp (-t) * A 0 1) ^ 2 = A 0 1 ^ 2 * Real.exp (-2 * t) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    push_cast
    ring_nf
  have he2 : (Real.exp t * A 1 0) ^ 2 = A 1 0 ^ 2 * Real.exp (2 * t) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    push_cast
    ring_nf
  rw [he1, he2]
  ring

/-! ### Extraction of Matrix Sequences at an Irregular Limit Point at Infinity -/

private theorem ne_one_smul_infty_of_infty_mem_irregularLimitSet
    {Γ : Subgroup PSL(2, ℝ)} (hinf : (∞ : OnePoint ℝ) ∈ irregularLimitSet Γ)
    {γ : Γ} (hγ : γ ≠ 1) : (γ : PSL(2, ℝ)) • (∞ : OnePoint ℝ) ≠ (∞ : OnePoint ℝ) := by
  obtain ⟨hlim, hnh, -, hnp⟩ := mem_irregularLimitSet_iff.mp hinf
  obtain ⟨M₀, -, hbound⟩ := (infty_notMem_horocyclicLimitSet_iff Γ hlim).mp hnh
  intro hfix
  obtain ⟨μ, hμ, r, hc⟩ := exists_coe_smul_eq_mul_add_of_smul_infty hfix
  by_cases hμ1 : μ = 1
  · have htr : (γ : PSL(2, ℝ)) = upperRightHom r := by
      apply @eq_of_smul_eq_smul PSL(2, ℝ) ℍ _ _
      intro z
      apply UpperHalfPlane.coe_injective
      rw [hc z, hμ1, upperRightHom_smul, UpperHalfPlane.coe_vadd]
      push_cast
      ring
    have hr0 : r ≠ 0 := by
      intro hr
      apply hγ
      ext1
      simp [htr, hr]
    exact hnp ⟨hlim, γ, htr ▸ isParabolic_upperRightHom_iff.mpr hr0, hfix⟩
  · have him (g : PSL(2, ℝ)) {ν c₀ : ℝ}
        (hg : ∀ z : ℍ, ((g • z : ℍ) : ℂ) = ν * (z : ℂ) + c₀) (k : ℕ) :
        ((g ^ k • UpperHalfPlane.I : ℍ)).im = ν ^ k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_smul, ← UpperHalfPlane.coe_im, hg]
        simp [ih, pow_succ']
    rcases lt_trichotomy μ 1 with hlt | rfl | hgt
    · have hinv : ∀ z : ℍ, (((γ⁻¹ : Γ) : PSL(2, ℝ)) • z : ℍ).im = μ⁻¹ * z.im := by
        intro z
        have h1 := congrArg Complex.im (hc (((γ⁻¹ : Γ) : PSL(2, ℝ)) • z))
        simp only [Subgroup.coe_inv, smul_inv_smul, UpperHalfPlane.coe_im, Complex.add_im,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at h1
        rw [Subgroup.coe_inv]
        exact (eq_inv_mul_iff_mul_eq₀ hμ.ne').mpr h1.symm
      have hinv_pow (k : ℕ) : (((γ⁻¹ ^ k : Γ) : PSL(2, ℝ)) • UpperHalfPlane.I).im = μ⁻¹ ^ k := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', Subgroup.coe_mul, mul_smul, hinv, ih, pow_succ']
      have hgt1 : 1 < μ⁻¹ := one_lt_inv₀ hμ |>.mpr hlt
      obtain ⟨k, hk⟩ := (tendsto_pow_atTop_atTop_of_one_lt hgt1).eventually_gt_atTop M₀ |>.exists
      exact not_lt.mpr (hbound (γ⁻¹ ^ k)) (hinv_pow k ▸ hk)
    · exact hμ1 rfl
    · obtain ⟨k, hk⟩ := (tendsto_pow_atTop_atTop_of_one_lt hgt).eventually_gt_atTop M₀ |>.exists
      have hbound_k := hbound (γ ^ k)
      rw [Subgroup.coe_pow, him (γ : PSL(2, ℝ)) hc k] at hbound_k
      exact not_lt.mpr hbound_k hk

private theorem exists_injective_seq_of_infty_notMem_discreteLimitSet
    {Γ : Subgroup PSL(2, ℝ)} (hlim : (∞ : OnePoint ℝ) ∈ limitSet Γ)
    (hnd : (∞ : OnePoint ℝ) ∉ discreteLimitSet Γ) :
    ∃ (R : ℝ) (α : ℕ → Γ),
      0 < R ∧
      (∀ n, α n ≠ 1) ∧
      Function.Injective (fun n ↦ (α n : PSL(2, ℝ)) • UpperHalfPlane.I) ∧
      ∀ n, R < ((α n : PSL(2, ℝ)) • UpperHalfPlane.I).im := by
  classical
  rw [mem_discreteLimitSet_iff, not_and] at hnd
  have hnot_all := hnd hlim
  push Not at hnot_all
  obtain ⟨O, hO, hinf_set⟩ := hnot_all
  obtain ⟨R, hR, rfl⟩ := isOpenHoroballAt_infty_iff.mp hO
  let S : Set ℍ := horoballAtInfty R ∩ Set.range (fun γ : Γ ↦ (γ : PSL(2, ℝ)) • UpperHalfPlane.I)
  have hS_inf : S.Infinite := hinf_set
  have hex_seq : ∃ u : ℕ → ℍ, Function.Injective u ∧ ∀ n, u n ∈ S := by
    let step : ∀ n : ℕ, {l : List ℍ // l.Nodup ∧ l.length = n + 1 ∧ ∀ z ∈ l, z ∈ S} :=
      Nat.rec
        ⟨[Classical.choose hS_inf.nonempty],
          List.nodup_singleton _, rfl, fun z hz ↦ by
            rw [List.mem_singleton] at hz
            exact hz ▸ Classical.choose_spec hS_inf.nonempty⟩
        fun _ prev ↦
          have hrem : (S \ prev.1.toFinset).Infinite := hS_inf.sdiff prev.1.toFinset.finite_toSet
          let x := Classical.choose hrem.nonempty
          have hx : x ∈ S ∧ x ∉ prev.1.toFinset := Classical.choose_spec hrem.nonempty
          have hx_not : x ∉ prev.1 := by simpa using hx.2
          ⟨x :: prev.1, List.nodup_cons.mpr ⟨hx_not, prev.2.1⟩, by simp [prev.2.2],
            fun z hz ↦ by
              rw [List.mem_cons] at hz
              rcases hz with rfl | hz'
              · exact hx.1
              · exact prev.2.2.2 z hz'⟩
    refine ⟨fun n ↦ (step n).1.head (List.ne_nil_of_length_eq_add_one (step n).2.2.1), ?_, ?_⟩
    · have hmem_le {m n : ℕ} (hmn : m ≤ n) :
          (step m).1.head (List.ne_nil_of_length_eq_add_one (step m).2.2.1) ∈ (step n).1 := by
        induction n, hmn using Nat.le_induction with
        | base => exact List.head_mem _
        | succ k hmk ih => exact List.mem_cons_of_mem _ ih
      have hne_of_lt {m n : ℕ} (hmn : m < n) :
          (step n).1.head (List.ne_nil_of_length_eq_add_one (step n).2.2.1) ≠
            (step m).1.head (List.ne_nil_of_length_eq_add_one (step m).2.2.1) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
        have hnodup := (step (m + k + 1)).2.1
        rw [List.nodup_cons] at hnodup
        intro heq
        have hmem : (step m).1.head (List.ne_nil_of_length_eq_add_one (step m).2.2.1) ∈
            (step (m + k)).1 := hmem_le (Nat.le_add_right m k)
        rw [← heq] at hmem
        exact hnodup.1 hmem
      intro m n heq
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · exact absurd heq.symm (hne_of_lt hlt)
      · rfl
      · exact absurd heq (hne_of_lt hgt)
    · intro n
      exact (step n).2.2.2 _ (List.head_mem _)
  obtain ⟨u, hu_inj, hu_mem⟩ := hex_seq
  choose β hβ using fun n ↦ (hu_mem n).2
  have hβ_inj : Function.Injective β := by
    intro m n hmn
    apply hu_inj
    rw [← hβ m, ← hβ n, hmn]
  have hfin_one : {n : ℕ | β n = 1}.Finite :=
    (Set.finite_singleton (1 : Γ)).preimage hβ_inj.injOn
  obtain ⟨N₀, -, hN₀⟩ := hfin_one.bddAbove.exists_ge 0
  refine ⟨R, fun n ↦ β (n + N₀ + 1), hR, fun n h1 ↦ ?_, fun m n hmn ↦ ?_, fun n ↦ ?_⟩
  · have hle := hN₀ (n + N₀ + 1) h1
    omega
  · have h1 := hu_inj (by simpa [hβ] using hmn)
    omega
  · have hmem_R : u (n + N₀ + 1) ∈ horoballAtInfty R := (hu_mem (n + N₀ + 1)).1
    rwa [← hβ (n + N₀ + 1)] at hmem_R

private theorem tendsto_upperHalfPlaneToSphere_infty_of_injective_im_mem_Icc
    {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ] {m M : ℝ} (hm : 0 < m)
    {γ : ℕ → Γ} (hinj : Function.Injective (fun n ↦ (γ n : PSL(2, ℝ)) • UpperHalfPlane.I))
    (him : ∀ n, m ≤ ((γ n : PSL(2, ℝ)) • UpperHalfPlane.I).im ∧
      ((γ n : PSL(2, ℝ)) • UpperHalfPlane.I).im ≤ M) :
    Tendsto (fun n ↦ upperHalfPlaneToSphere ((γ n : PSL(2, ℝ)) • UpperHalfPlane.I))
      atTop (𝓝 (∞ : OnePoint ℂ)) := by
  apply TauCeti.tendsto_coe_infty_of_tendsto_cobounded
  rw [← tendsto_norm_atTop_iff_cobounded, tendsto_atTop]
  intro B
  let R : ℝ := max B 0
  let C : Set ℍ := {z : ℍ | z.re ∈ Set.Icc (-R) R ∧ z.im ∈ Set.Icc m M}
  have hC : IsCompact C := isCompact_setOf_re_mem_Icc_im_mem_Icc hm
  let T : Set Γ := {g : Γ | ((g • ·) '' ({UpperHalfPlane.I} : Set ℍ) ∩ C).Nonempty}
  have hT_fin : T.Finite :=
    ProperlyDiscontinuousSMul.finite_disjoint_inter_image isCompact_singleton hC
  have h_pre_fin : {n : ℕ | (γ n : PSL(2, ℝ)) • UpperHalfPlane.I ∈ C}.Finite := by
    refine Set.Finite.of_finite_image (f := fun n ↦ (γ n : PSL(2, ℝ)) • UpperHalfPlane.I) ?_
      hinj.injOn
    refine (hT_fin.image (fun g : Γ ↦ (g : PSL(2, ℝ)) • UpperHalfPlane.I)).subset ?_
    rintro _ ⟨n, hn, rfl⟩
    refine ⟨γ n, ⟨(γ n : PSL(2, ℝ)) • UpperHalfPlane.I, ⟨UpperHalfPlane.I, rfl, ?_⟩, hn⟩, rfl⟩
    rfl
  obtain ⟨N, -, hN⟩ := h_pre_fin.bddAbove.exists_ge 0
  rw [eventually_atTop]
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  have hnotC : (γ n : PSL(2, ℝ)) • UpperHalfPlane.I ∉ C := by
    intro hmem
    have := hN n hmem
    omega
  simp only [C, Set.mem_ofPred_eq, him n, and_true, Set.mem_Icc, not_and_or, not_le] at hnotC
  have hre_gt : R < |((γ n : PSL(2, ℝ)) • UpperHalfPlane.I).re| := by
    rcases hnotC with hlt | hgt
    · rw [abs_of_neg (by linarith [le_max_right B 0])]
      linarith
    · rw [abs_of_pos (lt_of_le_of_lt (le_max_right B 0) hgt)]
      exact hgt
  have hnorm : |((γ n : PSL(2, ℝ)) • UpperHalfPlane.I).re| ≤
      ‖(((γ n : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ)‖ := by
    simpa [UpperHalfPlane.coe_re] using
      Complex.abs_re_le_norm (((γ n : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ)
  exact (le_max_left B 0).trans (hre_gt.le.trans hnorm)

private theorem exists_subseq_abs_atTop_or_tendsto (x : ℕ → ℝ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ((Tendsto (fun k ↦ |x (ψ k)|) atTop atTop) ∨
        (∃ a : ℝ, Tendsto (fun k ↦ x (ψ k)) atTop (𝓝 a))) := by
  classical
  by_cases hbdd : ∃ R : ℝ, Set.Infinite {n : ℕ | |x n| ≤ R}
  · obtain ⟨R, hR⟩ := hbdd
    let e : ℕ → ℕ :=
      Nat.rec (Classical.choose hR.nonempty) fun _ prev ↦ Classical.choose (hR.exists_gt prev)
    have he_mono : StrictMono e :=
      strictMono_nat_of_lt_succ fun k ↦ (Classical.choose_spec (hR.exists_gt (e k))).2
    have he_mem (k : ℕ) : x (e k) ∈ Metric.closedBall (0 : ℝ) R := by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      cases k with
      | zero => exact Classical.choose_spec hR.nonempty
      | succ k => exact (Classical.choose_spec (hR.exists_gt (e k))).1
    obtain ⟨a, -, χ, hχ_mono, hχ_lim⟩ :=
      (isCompact_closedBall (0 : ℝ) R).tendsto_subseq he_mem
    exact ⟨e ∘ χ, he_mono.comp hχ_mono, Or.inr ⟨a, hχ_lim⟩⟩
  · push Not at hbdd
    refine ⟨id, strictMono_id, Or.inl ?_⟩
    rw [tendsto_atTop]
    intro B
    obtain ⟨N, -, hN⟩ := (hbdd B).bddAbove.exists_ge 0
    rw [eventually_atTop]
    refine ⟨N + 1, fun n hn ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have := hN n hlt.le
    omega

private theorem not_tendsto_zero_of_im_le {Γ : Subgroup PSL(2, ℝ)} {M : ℝ}
    (hbound : ∀ γ : Γ, ((γ : PSL(2, ℝ)) • UpperHalfPlane.I).im ≤ M)
    {A : ℕ → SL(2, ℝ)} (hA_mem : ∀ n, ((A n : PSL(2, ℝ))) ∈ Γ)
    (hc_ne : ∀ n, A n 1 0 ≠ 0)
    (hc_zero : Tendsto (fun n ↦ A n 1 0) atTop (𝓝 0))
    (ha_zero : Tendsto (fun n ↦ A n 0 0) atTop (𝓝 0)) : False := by
  have hsum_zero : Tendsto (fun n ↦ A n 1 0 ^ 2 + A n 0 0 ^ 2) atTop (𝓝 0) := by
    simpa using (hc_zero.pow 2).add (ha_zero.pow 2)
  have hpos (n : ℕ) : 0 < A n 1 0 ^ 2 + A n 0 0 ^ 2 := by
    positivity [hc_ne n]
  have him_inv (n : ℕ) :
      ((((A n)⁻¹ : PSL(2, ℝ)) • UpperHalfPlane.I).im) =
        1 / (A n 1 0 ^ 2 + A n 0 0 ^ 2) := by
    rw [← UpperHalfPlane.coe_im, ← QuotientGroup.mk_inv, UpperHalfPlane.pslMk_smul,
      UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Algebra.algebraMap_self, RingHom.id_apply,
      UpperHalfPlane.coe_I, Complex.div_im, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
      mul_one, sub_self, zero_add, Complex.add_im, Complex.mul_im, add_zero,
      Complex.normSq_apply]
    have hdet := (A n).fin_two_mul_sub_mul_eq_one
    have hnum : A n 1 1 * A n 0 0 - -A n 0 1 * -A n 1 0 = 1 := by
      ring_nf at hdet ⊢
      linarith
    rw [← sub_div, hnum]
    ring
  have hM'_pos : 0 < max M 1 := by positivity
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (hsum_zero.eventually (Iio_mem_nhds (one_div_pos.mpr hM'_pos)))
  have hlt : max M 1 < 1 / (A N 1 0 ^ 2 + A N 0 0 ^ 2) :=
    (lt_one_div hM'_pos (hpos N)).mpr (hN N le_rfl)
  have hle := hbound ⟨((A N)⁻¹ : PSL(2, ℝ)), Γ.inv_mem (hA_mem N)⟩
  rw [him_inv N] at hle
  linarith [le_max_left M 1]

private theorem tendsto_smul_infty_of_tendsto_entries {Γ : Subgroup PSL(2, ℝ)}
    {M c d : ℝ} (hbound : ∀ γ : Γ, ((γ : PSL(2, ℝ)) • UpperHalfPlane.I).im ≤ M)
    {A : ℕ → SL(2, ℝ)} (hA_mem : ∀ n, ((A n : PSL(2, ℝ))) ∈ Γ)
    (hA_ne_infty : ∀ n, ((A n : PSL(2, ℝ))) • (∞ : OnePoint ℝ) ≠ (∞ : OnePoint ℝ))
    (hA_I : Tendsto (fun n ↦ upperHalfPlaneToSphere (((A n : PSL(2, ℝ))) • UpperHalfPlane.I))
      atTop (𝓝 (∞ : OnePoint ℂ)))
    (hc : Tendsto (fun n ↦ A n 1 0) atTop (𝓝 c))
    (hd : Tendsto (fun n ↦ A n 1 1) atTop (𝓝 d))
    (hcd : 0 < c ^ 2 + d ^ 2)
    (ha_dich : (Tendsto (fun n ↦ |A n 0 0|) atTop atTop) ∨
      (∃ a : ℝ, Tendsto (fun n ↦ A n 0 0) atTop (𝓝 a))) :
    Tendsto (fun n ↦ ((A n : PSL(2, ℝ))) • (∞ : OnePoint ℝ)) atTop (𝓝 (∞ : OnePoint ℝ)) := by
  have hc_ne (n : ℕ) : A n 1 0 ≠ 0 := by
    intro hc0
    exact hA_ne_infty n ((mk_smul_infty_eq_infty_iff (A n)).mpr hc0)
  have hsmul_eq (n : ℕ) :
      ((A n : PSL(2, ℝ))) • (∞ : OnePoint ℝ) = ((A n 0 0 / A n 1 0 : ℝ) : OnePoint ℝ) :=
    mk_smul_infty_eq_div (hc_ne n)
  simp_rw [hsmul_eq]
  apply TauCeti.tendsto_coe_infty_of_tendsto_cobounded
  rw [← tendsto_norm_atTop_iff_cobounded]
  simp_rw [Real.norm_eq_abs]
  by_cases hc0 : c = 0
  · subst hc0
    have hc_zero : Tendsto (fun n ↦ A n 1 0) atTop (𝓝 0) := hc
    have hc_abs_zero : Tendsto (fun n ↦ |A n 1 0|) atTop (𝓝 0) := by
      have h0 : (|0| : ℝ) = 0 := abs_zero
      exact h0 ▸ (continuous_abs.tendsto 0).comp hc_zero
    have hev_c : ∀ᶠ n in atTop, |A n 1 0| ≤ 1 :=
      hc_abs_zero.eventually (Iic_mem_nhds zero_lt_one)
    rcases ha_dich with ha_top | ⟨a, ha_lim⟩
    · rw [tendsto_atTop] at ha_top ⊢
      intro B
      filter_upwards [ha_top (max B 0), hev_c] with n hn_a hn_c
      have hc_pos : 0 < |A n 1 0| := abs_pos.mpr (hc_ne n)
      rw [abs_div]
      have h1 : |A n 0 0| ≤ |A n 0 0| / |A n 1 0| :=
        (le_div_iff₀ hc_pos).mpr (mul_le_of_le_one_right (abs_nonneg _) hn_c)
      exact (le_max_left B 0).trans (hn_a.trans h1)
    · have ha_ne : a ≠ 0 := fun ha0 ↦
        not_tendsto_zero_of_im_le hbound hA_mem hc_ne hc_zero (ha0 ▸ ha_lim)
      have ha_abs_pos : 0 < |a| := abs_pos.mpr ha_ne
      have ha_abs_lim : Tendsto (fun n ↦ |A n 0 0|) atTop (𝓝 |a|) :=
        (continuous_abs.tendsto a).comp ha_lim
      rw [tendsto_atTop]
      intro B
      let B' : ℝ := max B 1
      have hB'_pos : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
      have hev_a : ∀ᶠ n in atTop, |a| / 2 < |A n 0 0| :=
        ha_abs_lim.eventually (Ioi_mem_nhds (half_lt_self ha_abs_pos))
      have hev_c' : ∀ᶠ n in atTop, |A n 1 0| < (|a| / 2) / B' :=
        hc_abs_zero.eventually (Iio_mem_nhds (by positivity))
      filter_upwards [hev_a, hev_c'] with n hn_a hn_c
      have hc_pos : 0 < |A n 1 0| := abs_pos.mpr (hc_ne n)
      rw [abs_div]
      refine (le_max_left B 1).trans ?_
      rw [le_div_iff₀ hc_pos]
      have h1 : B' * |A n 1 0| ≤ B' * ((|a| / 2) / B') :=
        mul_le_mul_of_nonneg_left hn_c.le hB'_pos.le
      have h2 : B' * ((|a| / 2) / B') = |a| / 2 := mul_div_cancel₀ _ hB'_pos.ne'
      linarith
  · have hre_rel (n : ℕ) :
        A n 0 0 / A n 1 0 =
          (((A n : PSL(2, ℝ)) • UpperHalfPlane.I).re) +
            A n 1 1 / (A n 1 0 * (A n 1 0 ^ 2 + A n 1 1 ^ 2)) := by
      have hden_pos : 0 < A n 1 0 ^ 2 + A n 1 1 ^ 2 := by positivity [hc_ne n]
      have hre :
          (((A n : PSL(2, ℝ)) • UpperHalfPlane.I).re) =
            (A n 0 0 * A n 1 0 + A n 0 1 * A n 1 1) / (A n 1 0 ^ 2 + A n 1 1 ^ 2) := by
        rw [← UpperHalfPlane.coe_re, UpperHalfPlane.pslMk_smul,
          UpperHalfPlane.coe_specialLinearGroup_apply]
        simp only [Algebra.algebraMap_self, RingHom.id_apply, UpperHalfPlane.coe_I, Complex.div_re,
          Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, zero_add, Complex.add_im,
          Complex.mul_im, add_zero, Complex.normSq_apply]
        ring
      rw [hre]
      have hdet := (A n).fin_two_mul_sub_mul_eq_one
      have h1 : A n 1 0 ≠ 0 := hc_ne n
      have h2 : A n 1 0 ^ 2 + A n 1 1 ^ 2 ≠ 0 := hden_pos.ne'
      field_simp
      linear_combination A n 1 1 * hdet
    have herr_lim :
        Tendsto (fun n ↦ A n 1 1 / (A n 1 0 * (A n 1 0 ^ 2 + A n 1 1 ^ 2))) atTop
          (𝓝 (d / (c * (c ^ 2 + d ^ 2)))) :=
      hd.div (hc.mul ((hc.pow 2).add (hd.pow 2))) (mul_ne_zero hc0 hcd.ne')
    have herr_abs_lim :
        Tendsto (fun n ↦ |A n 1 1 / (A n 1 0 * (A n 1 0 ^ 2 + A n 1 1 ^ 2))|) atTop
          (𝓝 (|d / (c * (c ^ 2 + d ^ 2))|)) :=
      (continuous_abs.tendsto _).comp herr_lim
    have hnorm_top :
        Tendsto (fun n ↦ ‖(((A n : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ)‖) atTop atTop := by
      rw [tendsto_norm_atTop_iff_cobounded]
      exact tendsto_cobounded_of_tendsto_onePoint_infty hA_I
    have hre_abs_top :
        Tendsto (fun n ↦ |(((A n : PSL(2, ℝ)) • UpperHalfPlane.I).re)|) atTop atTop := by
      rw [tendsto_atTop] at hnorm_top ⊢
      intro B
      filter_upwards [hnorm_top (B + max M 0)] with n hn
      have him_le : |(((A n : PSL(2, ℝ)) • UpperHalfPlane.I).im)| ≤ max M 0 := by
        rw [abs_of_pos ((A n : PSL(2, ℝ)) • UpperHalfPlane.I).im_pos]
        exact (hbound ⟨(A n : PSL(2, ℝ)), hA_mem n⟩).trans (le_max_left M 0)
      have htri : ‖(((A n : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ)‖ ≤
          |(((A n : PSL(2, ℝ)) • UpperHalfPlane.I).re)| +
            |(((A n : PSL(2, ℝ)) • UpperHalfPlane.I).im)| := by
        simpa [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] using
          Complex.norm_le_abs_re_add_abs_im (((A n : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ)
      linarith
    let L : ℝ := |d / (c * (c ^ 2 + d ^ 2))| + 1
    have hev_err :
        ∀ᶠ n in atTop, |A n 1 1 / (A n 1 0 * (A n 1 0 ^ 2 + A n 1 1 ^ 2))| < L :=
      herr_abs_lim.eventually (Iio_mem_nhds (lt_add_one _))
    rw [tendsto_atTop] at hre_abs_top ⊢
    intro B
    filter_upwards [hre_abs_top (B + L), hev_err] with n hn_re hn_err
    rw [hre_rel n]
    have htri := abs_sub_abs_le_abs_sub
      (((A n : PSL(2, ℝ)) • UpperHalfPlane.I).re)
      (-(A n 1 1 / (A n 1 0 * (A n 1 0 ^ 2 + A n 1 1 ^ 2))))
    rw [sub_neg_eq_add, abs_neg] at htri
    linarith

/-- If `Γ ≤ PSL(2, ℝ)` is a discrete subgroup and `∞ ∈ Λ_irr(Γ)`, there exist `0 < m < M`,
`c, d ∈ ℝ` with `0 < c² + d²`, and a sequence `A : ℕ → SL(2, ℝ)` projecting into `Γ \ {1}` such
that `A n • I` are pairwise distinct with imaginary parts in `[m, M]`, `A n • I → ∞`,
`A n • ∞ → ∞`, `A n 1 0 → c`, `A n 1 1 → d`, and either `|A n 0 0| → +∞` or `A n 0 0` converges
in `ℝ`. -/
theorem exists_seq_of_infty_mem_irregularLimitSet (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] (hinf : (∞ : OnePoint ℝ) ∈ irregularLimitSet Γ) :
    ∃ (m M c d : ℝ) (A : ℕ → SL(2, ℝ)),
      0 < m ∧ m < M ∧
      (∀ n, ((A n : PSL(2, ℝ))) ∈ Γ) ∧
      (∀ n, ((A n : PSL(2, ℝ))) ≠ 1) ∧
      Function.Injective (fun n ↦ ((A n : PSL(2, ℝ))) • UpperHalfPlane.I) ∧
      (∀ n, m ≤ (((A n : PSL(2, ℝ))) • UpperHalfPlane.I).im ∧
        (((A n : PSL(2, ℝ))) • UpperHalfPlane.I).im ≤ M) ∧
      Tendsto (fun n ↦ upperHalfPlaneToSphere (((A n : PSL(2, ℝ))) • UpperHalfPlane.I))
        atTop (𝓝 (∞ : OnePoint ℂ)) ∧
      Tendsto (fun n ↦ ((A n : PSL(2, ℝ))) • (∞ : OnePoint ℝ)) atTop (𝓝 (∞ : OnePoint ℝ)) ∧
      Tendsto (fun n ↦ A n 1 0) atTop (𝓝 c) ∧
      Tendsto (fun n ↦ A n 1 1) atTop (𝓝 d) ∧
      0 < c ^ 2 + d ^ 2 ∧
      ((Tendsto (fun n ↦ |A n 0 0|) atTop atTop) ∨
        (∃ a : ℝ, Tendsto (fun n ↦ A n 0 0) atTop (𝓝 a))) := by
  obtain ⟨hlim, hnh, hnd, -⟩ := mem_irregularLimitSet_iff.mp hinf
  obtain ⟨M₀, -, hbound⟩ := (infty_notMem_horocyclicLimitSet_iff Γ hlim).mp hnh
  obtain ⟨R, α, hR, hα_ne, hα_inj, hα_im⟩ :=
    exists_injective_seq_of_infty_notMem_discreteLimitSet hlim hnd
  let m : ℝ := R / 2
  let M : ℝ := M₀ + 1
  have hm : 0 < m := half_pos hR
  have hm_lt_M : m < M := by
    have h0 : R < M₀ := lt_of_lt_of_le (hα_im 0) (hbound (α 0))
    dsimp [m, M]
    linarith
  let A₀ : ℕ → SL(2, ℝ) := fun n ↦ ((α n : PSL(2, ℝ))).out
  have hA₀_mk (n : ℕ) : ((A₀ n : PSL(2, ℝ))) = (α n : PSL(2, ℝ)) := Quotient.out_eq _
  have hA₀_im (n : ℕ) :
      m ≤ (((A₀ n : PSL(2, ℝ)) • UpperHalfPlane.I).im) ∧
        (((A₀ n : PSL(2, ℝ)) • UpperHalfPlane.I).im) ≤ M := by
    rw [hA₀_mk]
    refine ⟨?_, (hbound (α n)).trans (le_add_of_nonneg_right zero_le_one)⟩
    exact (half_lt_self hR).le.trans (hα_im n).le
  have hA₀_den (n : ℕ) : A₀ n 1 0 ^ 2 + A₀ n 1 1 ^ 2 ≤ 1 / m := by
    have him : (((A₀ n : PSL(2, ℝ)) • UpperHalfPlane.I).im) =
        1 / (A₀ n 1 0 ^ 2 + A₀ n 1 1 ^ 2) := by
      rw [← UpperHalfPlane.coe_im, UpperHalfPlane.pslMk_smul,
        UpperHalfPlane.coe_specialLinearGroup_apply]
      simp only [Algebra.algebraMap_self, RingHom.id_apply, UpperHalfPlane.coe_I, Complex.div_im,
        Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, zero_add, Complex.add_im,
        Complex.mul_im, add_zero, Complex.normSq_apply]
      have hdet := (A₀ n).fin_two_mul_sub_mul_eq_one
      linear_combination (1 / (A₀ n 1 0 ^ 2 + A₀ n 1 1 ^ 2)) * hdet
    have hpos : 0 < A₀ n 1 0 ^ 2 + A₀ n 1 1 ^ 2 := by
      have him_pos := ((A₀ n : PSL(2, ℝ)) • UpperHalfPlane.I).im_pos
      rw [him] at him_pos
      exact one_div_pos.mp him_pos
    have hle := (hA₀_im n).1
    rw [him] at hle
    exact (le_one_div hm hpos).mp hle
  let B : ℝ := Real.sqrt (1 / m)
  have hB_mem (n : ℕ) :
      (A₀ n 1 0, A₀ n 1 1) ∈ Metric.closedBall (0 : ℝ) B ×ˢ Metric.closedBall (0 : ℝ) B := by
    simp only [Set.mem_prod, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    have hden := hA₀_den n
    refine ⟨?_, ?_⟩
    · rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (A₀ n 1 1)])
    · rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (A₀ n 1 0)])
  obtain ⟨⟨c, d⟩, -, φ, hφ_mono, hφ_lim⟩ :=
    ((isCompact_closedBall (0 : ℝ) B).prod (isCompact_closedBall (0 : ℝ) B)).tendsto_subseq hB_mem
  obtain ⟨ψ, hψ_mono, ha_dich⟩ := exists_subseq_abs_atTop_or_tendsto (fun k ↦ A₀ (φ k) 0 0)
  let σ : ℕ → ℕ := φ ∘ ψ
  have hσ_mono : StrictMono σ := hφ_mono.comp hψ_mono
  let A : ℕ → SL(2, ℝ) := fun n ↦ A₀ (σ n)
  have hA_mem (n : ℕ) : ((A n : PSL(2, ℝ))) ∈ Γ := by
    rw [hA₀_mk]
    exact (α (σ n)).2
  have hA_ne (n : ℕ) : ((A n : PSL(2, ℝ))) ≠ 1 := by
    rw [hA₀_mk]
    exact Subtype.coe_ne_coe.mpr (hα_ne (σ n))
  have hA_inj : Function.Injective (fun n ↦ ((A n : PSL(2, ℝ))) • UpperHalfPlane.I) := by
    intro i j hij
    apply hσ_mono.injective
    apply hα_inj
    simpa [A, hA₀_mk] using hij
  have hA_im (n : ℕ) :
      m ≤ (((A n : PSL(2, ℝ))) • UpperHalfPlane.I).im ∧
        (((A n : PSL(2, ℝ))) • UpperHalfPlane.I).im ≤ M :=
    hA₀_im (σ n)
  have hA_I :
      Tendsto (fun n ↦ upperHalfPlaneToSphere (((A n : PSL(2, ℝ))) • UpperHalfPlane.I))
        atTop (𝓝 (∞ : OnePoint ℂ)) :=
    tendsto_upperHalfPlaneToSphere_infty_of_injective_im_mem_Icc
      (γ := fun n ↦ ⟨(A n : PSL(2, ℝ)), hA_mem n⟩) hm hA_inj hA_im
  have hc : Tendsto (fun n ↦ A n 1 0) atTop (𝓝 c) :=
    (continuous_fst.tendsto (c, d)).comp (hφ_lim.comp hψ_mono.tendsto_atTop)
  have hd : Tendsto (fun n ↦ A n 1 1) atTop (𝓝 d) :=
    (continuous_snd.tendsto (c, d)).comp (hφ_lim.comp hψ_mono.tendsto_atTop)
  have hcd : 0 < c ^ 2 + d ^ 2 := by
    have hden_ge (n : ℕ) : 1 / M ≤ A n 1 0 ^ 2 + A n 1 1 ^ 2 := by
      have him : (((A n : PSL(2, ℝ)) • UpperHalfPlane.I).im) =
          1 / (A n 1 0 ^ 2 + A n 1 1 ^ 2) := by
        rw [← UpperHalfPlane.coe_im, UpperHalfPlane.pslMk_smul,
          UpperHalfPlane.coe_specialLinearGroup_apply]
        simp only [Algebra.algebraMap_self, RingHom.id_apply, UpperHalfPlane.coe_I, Complex.div_im,
          Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, zero_add, Complex.add_im,
          Complex.mul_im, add_zero, Complex.normSq_apply]
        have hdet := (A n).fin_two_mul_sub_mul_eq_one
        linear_combination (1 / (A n 1 0 ^ 2 + A n 1 1 ^ 2)) * hdet
      have hpos : 0 < A n 1 0 ^ 2 + A n 1 1 ^ 2 := by
        have him_pos := ((A n : PSL(2, ℝ)) • UpperHalfPlane.I).im_pos
        rw [him] at him_pos
        exact one_div_pos.mp him_pos
      have hle := (hA_im n).2
      rw [him] at hle
      exact (one_div_le hpos (lt_trans hm hm_lt_M)).mp hle
    have hlim_sum : Tendsto (fun n ↦ A n 1 0 ^ 2 + A n 1 1 ^ 2) atTop (𝓝 (c ^ 2 + d ^ 2)) :=
      (hc.pow 2).add (hd.pow 2)
    have hge : 1 / M ≤ c ^ 2 + d ^ 2 :=
      ge_of_tendsto' hlim_sum hden_ge
    exact lt_of_lt_of_le (one_div_pos.mpr (lt_trans hm hm_lt_M)) hge
  have hA_ne_infty (n : ℕ) : ((A n : PSL(2, ℝ))) • (∞ : OnePoint ℝ) ≠ (∞ : OnePoint ℝ) :=
    ne_one_smul_infty_of_infty_mem_irregularLimitSet hinf
      (γ := ⟨(A n : PSL(2, ℝ)), hA_mem n⟩) (Subtype.coe_ne_coe.mp (hA_ne n))
  have hA_infty :
      Tendsto (fun n ↦ ((A n : PSL(2, ℝ))) • (∞ : OnePoint ℝ)) atTop (𝓝 (∞ : OnePoint ℝ)) :=
    tendsto_smul_infty_of_tendsto_entries hbound hA_mem hA_ne_infty hA_I hc hd hcd ha_dich
  exact ⟨m, M, c, d, A, hm, hm_lt_M, hA_mem, hA_ne, hA_inj, hA_im, hA_I, hA_infty, hc, hd, hcd,
    ha_dich⟩

/-- Corollary in terms of a sequence `γ : ℕ → Γ`: under the same hypotheses, there exist
`0 < m < M` and a sequence `γ : ℕ → Γ` of nontrivial elements with pairwise distinct orbit
points `γ n • I` satisfying `m ≤ Im(γ n • I) ≤ M`, `γ n • I → ∞`, and `γ n • ∞ → ∞`. -/
theorem exists_gamma_seq_of_infty_mem_irregularLimitSet (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] (hinf : (∞ : OnePoint ℝ) ∈ irregularLimitSet Γ) :
    ∃ (m M : ℝ) (γ : ℕ → Γ),
      0 < m ∧ m < M ∧
      (∀ n, γ n ≠ 1) ∧
      Function.Injective (fun n ↦ (γ n : PSL(2, ℝ)) • UpperHalfPlane.I) ∧
      (∀ n, m ≤ ((γ n : PSL(2, ℝ)) • UpperHalfPlane.I).im ∧
        ((γ n : PSL(2, ℝ)) • UpperHalfPlane.I).im ≤ M) ∧
      Tendsto (fun n ↦ upperHalfPlaneToSphere ((γ n : PSL(2, ℝ)) • UpperHalfPlane.I))
        atTop (𝓝 (∞ : OnePoint ℂ)) ∧
      Tendsto (fun n ↦ (γ n : PSL(2, ℝ)) • (∞ : OnePoint ℝ)) atTop (𝓝 (∞ : OnePoint ℝ)) := by
  obtain ⟨m, M, -, -, A, hm, hmM, hA_mem, hA_ne, hA_inj, hA_im, hA_I, hA_infty, -⟩ :=
    exists_seq_of_infty_mem_irregularLimitSet Γ hinf
  refine ⟨m, M, fun n ↦ ⟨(A n : PSL(2, ℝ)), hA_mem n⟩, hm, hmM, ?_, hA_inj, hA_im, hA_I, hA_infty⟩
  intro n
  exact Subtype.coe_ne_coe.mp (hA_ne n)

/-! ### Divergence of Upper-Left Matrix Entries Under Infinite Fineness -/

private theorem normSq_smul_I_eq (A : SL(2, ℝ)) :
    Complex.normSq (((A : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ) =
      (A 0 0 ^ 2 + A 0 1 ^ 2) / (A 1 0 ^ 2 + A 1 1 ^ 2) := by
  rw [UpperHalfPlane.pslMk_smul, UpperHalfPlane.coe_specialLinearGroup_apply, map_div₀]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, UpperHalfPlane.coe_I,
    Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, zero_add, Complex.add_im,
    Complex.mul_im, add_zero]
  ring

private theorem tendsto_sq_topRight_atTop_of_tendsto_infty {A : ℕ → SL(2, ℝ)}
    (hA_I : Tendsto (fun n ↦ upperHalfPlaneToSphere (((A n : PSL(2, ℝ))) • UpperHalfPlane.I))
      atTop (𝓝 (∞ : OnePoint ℂ)))
    {c d a : ℝ}
    (hc : Tendsto (fun n ↦ A n 1 0) atTop (𝓝 c))
    (hd : Tendsto (fun n ↦ A n 1 1) atTop (𝓝 d))
    (hcd : 0 < c ^ 2 + d ^ 2)
    (ha : Tendsto (fun n ↦ A n 0 0) atTop (𝓝 a)) :
    Tendsto (fun n ↦ A n 0 1 ^ 2) atTop atTop := by
  have hnorm_top :
      Tendsto (fun n ↦ ‖(((A n : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ)‖) atTop atTop :=
    tendsto_norm_atTop_of_tendsto_upperHalfPlaneToSphere hA_I
  have hnormSq_top :
      Tendsto (fun n ↦ Complex.normSq (((A n : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ))
        atTop atTop := by
    rw [tendsto_atTop] at hnorm_top ⊢
    intro B
    filter_upwards [hnorm_top (Real.sqrt (max B 0))] with n hn
    have hsq : max B 0 ≤ ‖(((A n : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ)‖ ^ 2 := by
      have h0 : 0 ≤ Real.sqrt (max B 0) := Real.sqrt_nonneg _
      have := mul_self_le_mul_self h0 hn
      rwa [Real.mul_self_sqrt (le_max_right B 0), ← sq] at this
    rw [Complex.normSq_eq_norm_sq]
    exact (le_max_left B 0).trans hsq
  have hden_lim : Tendsto (fun n ↦ A n 1 0 ^ 2 + A n 1 1 ^ 2) atTop (𝓝 (c ^ 2 + d ^ 2)) :=
    (hc.pow 2).add (hd.pow 2)
  have hev_den : ∀ᶠ n in atTop, (c ^ 2 + d ^ 2) / 2 < A n 1 0 ^ 2 + A n 1 1 ^ 2 :=
    hden_lim.eventually (Ioi_mem_nhds (half_lt_self hcd))
  have ha_sq_lim : Tendsto (fun n ↦ A n 0 0 ^ 2) atTop (𝓝 (a ^ 2)) := ha.pow 2
  have hev_a : ∀ᶠ n in atTop, A n 0 0 ^ 2 < a ^ 2 + 1 :=
    ha_sq_lim.eventually (Iio_mem_nhds (lt_add_one _))
  rw [tendsto_atTop] at hnormSq_top ⊢
  intro B
  let M : ℝ := max ((B + a ^ 2 + 1) / ((c ^ 2 + d ^ 2) / 2)) 0
  filter_upwards [hnormSq_top M, hev_den, hev_a] with n hn_ns hn_den hn_a
  have hden_pos : 0 < A n 1 0 ^ 2 + A n 1 1 ^ 2 := lt_trans (half_pos hcd) hn_den
  rw [normSq_smul_I_eq] at hn_ns
  have h1 : M * (A n 1 0 ^ 2 + A n 1 1 ^ 2) ≤ A n 0 0 ^ 2 + A n 0 1 ^ 2 :=
    (le_div_iff₀ hden_pos).mp hn_ns
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have h2 : (B + a ^ 2 + 1) / ((c ^ 2 + d ^ 2) / 2) ≤ M := le_max_left _ _
  have h3 : B + a ^ 2 + 1 ≤ M * ((c ^ 2 + d ^ 2) / 2) :=
    (div_le_iff₀ (half_pos hcd)).mp h2
  have h4 : M * ((c ^ 2 + d ^ 2) / 2) ≤ M * (A n 1 0 ^ 2 + A n 1 1 ^ 2) :=
    mul_le_mul_of_nonneg_left hn_den.le hM_nonneg
  linarith

/-- If the upward vertical geodesic ray has infinite asymptotic fineness and `A : ℕ → SL(2, ℝ)`
projects into `Γ \ {1}` with `A n • I → ∞`, convergent bottom-row entries `(c, d)` with
`c² + d² > 0`, and upper-left entries either diverging in absolute value or converging in `ℝ`,
then necessarily `|A n 0 0| → +∞`. -/
theorem tendsto_abs_topLeft_atTop_of_infiniteFineness (Γ : Subgroup PSL(2, ℝ))
    (hfin : rayAsymptoticFineness Γ 1 = ⊤)
    (A : ℕ → SL(2, ℝ)) (hA_mem : ∀ n, ((A n : PSL(2, ℝ))) ∈ Γ)
    (hA_ne : ∀ n, ((A n : PSL(2, ℝ))) ≠ 1)
    (hA_I : Tendsto (fun n ↦ upperHalfPlaneToSphere (((A n : PSL(2, ℝ))) • UpperHalfPlane.I))
      atTop (𝓝 (∞ : OnePoint ℂ)))
    {c d : ℝ}
    (hc : Tendsto (fun n ↦ A n 1 0) atTop (𝓝 c))
    (hd : Tendsto (fun n ↦ A n 1 1) atTop (𝓝 d))
    (hcd : 0 < c ^ 2 + d ^ 2)
    (ha_dich : (Tendsto (fun n ↦ |A n 0 0|) atTop atTop) ∨
      (∃ a : ℝ, Tendsto (fun n ↦ A n 0 0) atTop (𝓝 a))) :
    Tendsto (fun n ↦ |A n 0 0|) atTop atTop := by
  rcases ha_dich with ha_top | ⟨a, ha_lim⟩
  · exact ha_top
  · exfalso
    have hb_sq_top : Tendsto (fun n ↦ A n 0 1 ^ 2) atTop atTop :=
      tendsto_sq_topRight_atTop_of_tendsto_infty hA_I hc hd hcd ha_lim
    have hb_abs_top : Tendsto (fun n ↦ |A n 0 1|) atTop atTop := by
      rw [tendsto_atTop] at hb_sq_top ⊢
      intro B
      filter_upwards [hb_sq_top (max B 0 ^ 2)] with n hn
      have h0 : 0 ≤ max B 0 := le_max_right B 0
      have hle : max B 0 ≤ |A n 0 1| := by
        nlinarith [sq_abs (A n 0 1), abs_nonneg (A n 0 1)]
      exact (le_max_left B 0).trans hle
    let t : ℕ → ℝ := fun n ↦ Real.log |A n 0 1|
    have ht_top : Tendsto t atTop atTop := Real.tendsto_log_atTop.comp hb_abs_top
    have hdist_top :
        Tendsto (fun n ↦ dist (geodesicLine 1 (t n)) ((A n : PSL(2, ℝ)) • geodesicLine 1 (t n)))
          atTop atTop :=
      tendsto_dist_geodesicLine_of_rayAsymptoticFineness_eq_top hfin ht_top
        (γ := fun n ↦ ⟨(A n : PSL(2, ℝ)), hA_mem n⟩)
        (fun n ↦ Subtype.coe_ne_coe.mp (hA_ne n))
    have hcosh_top :
        Tendsto
          (fun n ↦
            Real.cosh (dist (geodesicLine 1 (t n)) ((A n : PSL(2, ℝ)) • geodesicLine 1 (t n))))
          atTop atTop := by
      rw [tendsto_atTop] at hdist_top ⊢
      intro B
      filter_upwards [hdist_top (Real.log (max (2 * B) 1))] with n hn
      have hpos : 0 < max (2 * B) 1 := lt_of_lt_of_le zero_lt_one (le_max_right (2 * B) 1)
      have hexp : max (2 * B) 1 ≤
          Real.exp (dist (geodesicLine 1 (t n)) ((A n : PSL(2, ℝ)) • geodesicLine 1 (t n))) := by
        calc max (2 * B) 1
            = Real.exp (Real.log (max (2 * B) 1)) := (Real.exp_log hpos).symm
          _ ≤ Real.exp (dist (geodesicLine 1 (t n)) ((A n : PSL(2, ℝ)) • geodesicLine 1 (t n))) :=
              Real.exp_le_exp.mpr hn
      have hcosh :
          Real.exp (dist (geodesicLine 1 (t n)) ((A n : PSL(2, ℝ)) • geodesicLine 1 (t n))) / 2 ≤
            Real.cosh (dist (geodesicLine 1 (t n)) ((A n : PSL(2, ℝ)) • geodesicLine 1 (t n))) := by
        rw [Real.cosh_eq]
        have := Real.exp_pos
          (-(dist (geodesicLine 1 (t n)) ((A n : PSL(2, ℝ)) • geodesicLine 1 (t n))))
        linarith
      have hB : 2 * B ≤ max (2 * B) 1 := le_max_left (2 * B) 1
      linarith
    have hbc_lim : Tendsto (fun n ↦ A n 0 1 * A n 1 0) atTop (𝓝 (a * d - 1)) := by
      have hprod : Tendsto (fun n ↦ A n 0 0 * A n 1 1 - 1) atTop (𝓝 (a * d - 1)) :=
        (ha_lim.mul hd).sub_const 1
      refine hprod.congr fun n ↦ ?_
      have hdet := (A n).fin_two_mul_sub_mul_eq_one
      linarith
    have hcosh_lim :
        Tendsto
          (fun n ↦
            Real.cosh (dist (geodesicLine 1 (t n)) ((A n : PSL(2, ℝ)) • geodesicLine 1 (t n))))
          atTop (𝓝 ((1 + (a * d - 1) ^ 2 + a ^ 2 + d ^ 2) / 2)) := by
      have hrhs_lim :
          Tendsto
            (fun n ↦ (1 + (A n 0 1 * A n 1 0) ^ 2 + A n 0 0 ^ 2 + A n 1 1 ^ 2) / 2)
            atTop (𝓝 ((1 + (a * d - 1) ^ 2 + a ^ 2 + d ^ 2) / 2)) :=
        (((tendsto_const_nhds.add (hbc_lim.pow 2)).add (ha_lim.pow 2)).add (hd.pow 2)).div_const 2
      refine Tendsto.congr' ?_ hrhs_lim
      filter_upwards [hb_abs_top.eventually_gt_atTop 0] with n hb_pos
      rw [cosh_dist_geodesicLine_one_smul]
      have hexp : Real.exp (t n) = |A n 0 1| := Real.exp_log hb_pos
      have hexp2 : Real.exp (2 * t n) = A n 0 1 ^ 2 := by
        rw [two_mul, Real.exp_add, hexp, ← sq, sq_abs]
      have hexp_neg2 : Real.exp (-2 * t n) = (A n 0 1 ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) * t n = -(2 * t n) by ring, Real.exp_neg, hexp2]
      have hb_ne : A n 0 1 ≠ 0 := abs_pos.mp hb_pos
      have hb_sq_ne : A n 0 1 ^ 2 ≠ 0 := pow_ne_zero 2 hb_ne
      rw [hexp2, hexp_neg2, mul_inv_cancel₀ hb_sq_ne]
      congr 1
      ring
    exact not_tendsto_atTop_of_tendsto_nhds hcosh_lim hcosh_top

end Papers.arxiv_2512_13519
