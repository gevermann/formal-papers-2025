module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjay Ramassamy, Benjamin Terlat,
   "Wall-crossing phenomenon for the liquid bin model", arXiv:2504.00301,
   https://arxiv.org/abs/2504.00301, DOI: https://doi.org/10.4171/aihpd/237. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Dimension.CoveringDimension
public import Papers.arxiv_2504_00301.Parameters

import PaperLib.Topology.Dimension.EuclideanDimension
import PaperLib.Topology.Dimension.TotallyNormal
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Parameter Space API, Scaling, Truncation, and Covering Dimension

This module formalizes the structured operations on `ParamSpace N` ($P^{2N}$), together with its
openness, Euclidean homeomorphism, and Lebesgue covering dimension (`arXiv:2504.00301`), under
standard Lean axioms:

1. **Projections and constructors on `ParamSpace N`**: `ParamSpace.loc`, `ParamSpace.rate`,
   `ParamSpace.step`, `ParamSpace.cum`, `ParamSpace.pref`, `ParamSpace.ofStepRate`, and the
   canonical witness `canonicalParam`.
2. **Scaling and truncation**: positive location rescaling `ParamSpace.scaleLoc` and last-rule
   truncation `ParamSpace.truncLast`.
3. **Topology and Lebesgue covering dimension**: openness `isOpen_paramSpace`, the explicit
   homeomorphism `paramSpaceHomeomorphPi : ParamSpace N ≃ₜ (Fin (2 * N) → ℝ)`, the exact dimension
   formula `coveringDim_paramSpace` ($\dim P^{2N} = 2N$), and the open-chart dimension criterion
   `coveringDim_eq_of_isEmbedding_of_nonempty_isOpen`.

## Main declarations

- `Papers.arxiv_2504_00301.ParamSpace.loc`, `Papers.arxiv_2504_00301.ParamSpace.rate`,
  `Papers.arxiv_2504_00301.ParamSpace.step`, `Papers.arxiv_2504_00301.ParamSpace.cum`,
  `Papers.arxiv_2504_00301.ParamSpace.pref`, `Papers.arxiv_2504_00301.ParamSpace.ofStepRate`,
  `Papers.arxiv_2504_00301.canonicalParam`, `Papers.arxiv_2504_00301.ParamSpace.scaleLoc`,
  `Papers.arxiv_2504_00301.ParamSpace.truncLast`
- `Papers.arxiv_2504_00301.isOpen_paramSpace`,
  `Papers.arxiv_2504_00301.paramSpaceHomeomorphPi`,
  `Papers.arxiv_2504_00301.coveringDim_paramSpace`,
  `Papers.arxiv_2504_00301.coveringDim_eq_of_isEmbedding_of_nonempty_isOpen`

## Source correspondence

- `main.tex`:
  - `\label{subsec:LBMproperties}` (lines 184, 210, 251): `ParamSpace.*`, `coveringDim_paramSpace`.
  - `\label{theorem:convergenceOfDynamics}` (line 671): `ParamSpace.contractionFactor_nonneg`,
    `ParamSpace.contractionFactor_lt_one`.
  - `\label{lemma:continuityInParameterPN}` (line 1049): `ParamSpace.truncLast`.
  - `\label{lemma:step3}` proof (lines 1618–1631, 1643): `ParamSpace.scaleLoc`,
    `coveringDim_eq_of_isEmbedding_of_nonempty_isOpen`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_00301

open Function Set Topology

namespace ParamSpace

/-- Location vector $\underline{a} : \mathrm{Fin}\,N \to \mathbb{R}$ of a parameter point
$w \in P^{2N}$. -/
def loc {N : ℕ} (w : ParamSpace N) : Fin N → ℝ := w.val.1

/-- Rate vector $\underline{p} : \mathrm{Fin}\,N \to \mathbb{R}$ of a parameter point
$w \in P^{2N}$. -/
def rate {N : ℕ} (w : ParamSpace N) : Fin N → ℝ := w.val.2

/-- Consecutive step-distance vector $\underline{d} : \mathrm{Fin}\,N \to \mathbb{R}$ of
$w \in P^{2N}$. -/
def step {N : ℕ} (w : ParamSpace N) : Fin N → ℝ := stepDist w.loc

/-- Cumulative addition-rate vector $\underline{q} : \mathrm{Fin}\,N \to \mathbb{R}$ of
$w \in P^{2N}$. -/
def cum {N : ℕ} (w : ParamSpace N) : Fin N → ℝ := cumRate w.rate

/-- Prefix addition rate $q_k \in \mathbb{R}$ ($k \in \mathbb{N}$, with $q_0 = 0$) of
$w \in P^{2N}$. -/
def pref {N : ℕ} (w : ParamSpace N) (k : ℕ) : ℝ := prefixRate w.rate k

/-- Definitional formula for `ParamSpace.loc`. -/
theorem loc_def {N : ℕ} (w : ParamSpace N) : w.loc = w.val.1 := by rfl

/-- Definitional formula for `ParamSpace.rate`. -/
theorem rate_def {N : ℕ} (w : ParamSpace N) : w.rate = w.val.2 := by rfl

/-- Definitional formula for `ParamSpace.step`. -/
theorem step_def {N : ℕ} (w : ParamSpace N) : w.step = stepDist w.loc := by rfl

/-- Definitional formula for `ParamSpace.cum`. -/
theorem cum_def {N : ℕ} (w : ParamSpace N) : w.cum = cumRate w.rate := by rfl

/-- Definitional formula for `ParamSpace.pref`. -/
theorem pref_def {N : ℕ} (w : ParamSpace N) (k : ℕ) : w.pref k = prefixRate w.rate k := by rfl

/-- Two points in $P^{2N}$ are equal if and only if their location and rate vectors coincide. -/
@[ext]
theorem ext {N : ℕ} {w₁ w₂ : ParamSpace N} (hloc : w₁.loc = w₂.loc) (hrate : w₁.rate = w₂.rate) :
    w₁ = w₂ :=
  Subtype.ext (Prod.ext hloc hrate)

@[simp, grind =]
theorem mk_loc {N : ℕ} (ap : (Fin N → ℝ) × (Fin N → ℝ)) (h : ap ∈ paramSpace N) :
    loc ⟨ap, h⟩ = ap.1 := by rfl

@[simp, grind =]
theorem mk_rate {N : ℕ} (ap : (Fin N → ℝ) × (Fin N → ℝ)) (h : ap ∈ paramSpace N) :
    rate ⟨ap, h⟩ = ap.2 := by rfl

@[simp, grind =]
theorem stepDist_loc {N : ℕ} (w : ParamSpace N) : stepDist w.loc = w.step := by rfl

@[simp, grind =]
theorem cumRate_rate {N : ℕ} (w : ParamSpace N) : cumRate w.rate = w.cum := by rfl

@[simp, grind =]
theorem prefixRate_rate {N : ℕ} (w : ParamSpace N) (k : ℕ) :
    prefixRate w.rate k = w.pref k := by rfl

@[simp, grind =]
theorem partialSumDist_step {N : ℕ} (w : ParamSpace N) :
    partialSumDist w.step = w.loc := partialSumDist_stepDist w.loc

/-- At index $0$ in $\mathrm{Fin}\,N$ ($0 < N$), `w.step` equals `w.loc`. -/
theorem step_mk_zero {N : ℕ} (hN : 0 < N) (w : ParamSpace N) :
    w.step ⟨0, hN⟩ = w.loc ⟨0, hN⟩ := stepDist_mk_zero hN w.loc

/-- At successor index $k + 1 < N$, `w.step` equals $a_{k+1} - a_k$. -/
theorem step_mk_succ {N : ℕ} (w : ParamSpace N) (k : ℕ) (hk : k + 1 < N) :
    w.step ⟨k + 1, hk⟩ = w.loc ⟨k + 1, hk⟩ - w.loc ⟨k, Nat.lt_of_succ_lt hk⟩ :=
  stepDist_mk_succ w.loc k hk

@[simp, grind =]
theorem step_zero {N : ℕ} (w : ParamSpace (N + 1)) : w.step 0 = w.loc 0 := stepDist_zero w.loc

@[simp, grind =]
theorem step_succ {N : ℕ} (w : ParamSpace (N + 1)) (i : Fin N) :
    w.step i.succ = w.loc i.succ - w.loc i.castSucc := stepDist_succ w.loc i

/-- At index $0$ in $\mathrm{Fin}\,N$ ($0 < N$), `w.cum` equals `w.rate`. -/
theorem cum_mk_zero {N : ℕ} (hN : 0 < N) (w : ParamSpace N) :
    w.cum ⟨0, hN⟩ = w.rate ⟨0, hN⟩ := cumRate_mk_zero hN w.rate

/-- Recurrence $q_{k+1} = q_k + p_{k+1}$ for `w.cum` at $k + 1 < N$. -/
theorem cum_mk_succ {N : ℕ} (w : ParamSpace N) (k : ℕ) (hk : k + 1 < N) :
    w.cum ⟨k + 1, hk⟩ = w.cum ⟨k, Nat.lt_of_succ_lt hk⟩ + w.rate ⟨k + 1, hk⟩ := by
  rw [cum_def, cumRate_eq_partialSumDist]
  exact partialSumDist_mk_succ w.rate k hk

@[simp, grind =]
theorem cum_zero {N : ℕ} (w : ParamSpace (N + 1)) : w.cum 0 = w.rate 0 := cumRate_zero w.rate

@[simp, grind =]
theorem cum_succ {N : ℕ} (w : ParamSpace (N + 1)) (i : Fin N) :
    w.cum i.succ = w.cum i.castSucc + w.rate i.succ := cumRate_succ w.rate i

@[simp, grind =]
theorem pref_zero {N : ℕ} (w : ParamSpace N) : w.pref 0 = 0 := prefixRate_zero w.rate

@[simp, grind =]
theorem pref_succ_eq_cum {N : ℕ} (w : ParamSpace N) (i : Fin N) :
    w.pref (i.val + 1) = w.cum i :=
  prefixRate_succ_eq_cumRate w.rate i

/-- Step recurrence `w.pref (k + 1) = w.pref k + w.rate ⟨k, hk⟩` when $k < N$. -/
theorem pref_succ {N : ℕ} (w : ParamSpace N) {k : ℕ} (hk : k < N) :
    w.pref (k + 1) = w.pref k + w.rate ⟨k, hk⟩ :=
  prefixRate_succ w.rate hk

@[simp, grind =]
theorem pref_succ_sub {N : ℕ} (w : ParamSpace N) {k : ℕ} (hk : k < N) :
    w.pref (k + 1) - w.pref k = w.rate ⟨k, hk⟩ :=
  prefixRate_succ_sub w.rate hk

/-- Difference identity `w.cum i - w.pref i.val = w.rate i` for $i \in \mathrm{Fin}\,N$. -/
theorem cum_sub_pref {N : ℕ} (w : ParamSpace N) (i : Fin N) :
    w.cum i - w.pref i.val = w.rate i :=
  cumRate_sub_prefixRate w.rate i

/-- For $N \le k$, `w.pref k` equals $\sum_j p_j$. -/
theorem pref_of_le {N : ℕ} (w : ParamSpace N) {k : ℕ} (hk : N ≤ k) :
    w.pref k = ∑ j : Fin N, w.rate j :=
  prefixRate_of_le w.rate hk

/-- Continuity of `ParamSpace.loc`. -/
theorem continuous_loc {N : ℕ} : Continuous (loc (N := N)) :=
  continuous_fst.comp continuous_subtype_val

/-- Continuity of `ParamSpace.rate`. -/
theorem continuous_rate {N : ℕ} : Continuous (rate (N := N)) :=
  continuous_snd.comp continuous_subtype_val

/-- Continuity of `ParamSpace.step`. -/
theorem continuous_step {N : ℕ} : Continuous (step (N := N)) :=
  continuous_stepDist.comp continuous_loc

/-- Continuity of `ParamSpace.cum`. -/
theorem continuous_cum {N : ℕ} : Continuous (cum (N := N)) :=
  continuous_cumRate.comp continuous_rate

/-- Continuity of `ParamSpace.pref` at any prefix index $k \in \mathbb{N}$. -/
theorem continuous_pref {N : ℕ} (k : ℕ) : Continuous (fun w : ParamSpace N ↦ w.pref k) :=
  (continuous_prefixRate k).comp continuous_rate

/-- Every location $a_i$ of $w \in P^{2N}$ is strictly positive. -/
theorem loc_pos {N : ℕ} (w : ParamSpace N) (i : Fin N) : 0 < w.loc i :=
  (mem_paramSpace_iff.mp w.property).1 i

/-- The location vector $\underline{a}$ of $w \in P^{2N}$ is strictly increasing. -/
theorem loc_strictMono {N : ℕ} (w : ParamSpace N) : StrictMono w.loc :=
  (mem_paramSpace_iff.mp w.property).2.1

/-- Every addition rate $p_i$ of $w \in P^{2N}$ is strictly positive. -/
theorem rate_pos {N : ℕ} (w : ParamSpace N) (i : Fin N) : 0 < w.rate i :=
  (mem_paramSpace_iff.mp w.property).2.2 i

/-- Every step distance $d_i$ of $w \in P^{2N}$ is strictly positive. -/
theorem step_pos {N : ℕ} (w : ParamSpace N) (i : Fin N) : 0 < w.step i :=
  stepDist_pos_of_pos_of_strictMono w.loc_pos w.loc_strictMono i

/-- Every cumulative rate $q_i$ of $w \in P^{2N}$ is strictly positive. -/
theorem cum_pos {N : ℕ} (w : ParamSpace N) (i : Fin N) : 0 < w.cum i :=
  cumRate_pos w.rate_pos i

/-- The cumulative rate vector $\underline{q}$ of $w \in P^{2N}$ is strictly increasing. -/
theorem cum_strictMono {N : ℕ} (w : ParamSpace N) : StrictMono w.cum :=
  cumRate_strictMono w.rate_pos

/-- Every prefix rate `w.pref k` is nonnegative. -/
theorem pref_nonneg {N : ℕ} (w : ParamSpace N) (k : ℕ) : 0 ≤ w.pref k :=
  prefixRate_nonneg (fun j ↦ (w.rate_pos j).le) k

/-- The prefix rate sequence `w.pref` is monotone nondecreasing. -/
theorem pref_mono {N : ℕ} (w : ParamSpace N) : Monotone w.pref :=
  prefixRate_mono fun j ↦ (w.rate_pos j).le

/-- Nonnegativity $0 \le 1 - q_1 / q_N$ of the car-dynamics contraction factor for $N > 0$. -/
theorem contractionFactor_nonneg {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    0 ≤ 1 - w.cum ⟨0, hN⟩ / w.cum ⟨N - 1, by omega⟩ := by
  refine sub_nonneg.mpr ((div_le_one (w.cum_pos _)).mpr ?_)
  exact w.cum_strictMono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))

/-- Strict upper bound $1 - q_1 / q_N < 1$ of the car-dynamics contraction factor for $N > 0$. -/
theorem contractionFactor_lt_one {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    1 - w.cum ⟨0, hN⟩ / w.cum ⟨N - 1, by omega⟩ < 1 :=
  sub_lt_self 1 (div_pos (w.cum_pos _) (w.cum_pos _))

/-- Constructive builder of a parameter point $w \in P^{2N}$ from strictly positive step distances
$d$ and strictly positive addition rates $p$. -/
def ofStepRate {N : ℕ} (d p : Fin N → ℝ) (hd : ∀ i, 0 < d i) (hp : ∀ i, 0 < p i) :
    ParamSpace N :=
  ⟨(partialSumDist d, p), mem_paramSpace_iff_stepDist.mpr ⟨by simpa using hd, hp⟩⟩

/-- Definitional formula for `ParamSpace.ofStepRate`. -/
theorem ofStepRate_def {N : ℕ} (d p : Fin N → ℝ) (hd : ∀ i, 0 < d i) (hp : ∀ i, 0 < p i) :
    ofStepRate d p hd hp =
      ⟨(partialSumDist d, p), mem_paramSpace_iff_stepDist.mpr ⟨by simpa using hd, hp⟩⟩ := by rfl

@[simp, grind =]
theorem ofStepRate_loc {N : ℕ} (d p : Fin N → ℝ) (hd : ∀ i, 0 < d i) (hp : ∀ i, 0 < p i) :
    (ofStepRate d p hd hp).loc = partialSumDist d := by rfl

@[simp, grind =]
theorem ofStepRate_rate {N : ℕ} (d p : Fin N → ℝ) (hd : ∀ i, 0 < d i) (hp : ∀ i, 0 < p i) :
    (ofStepRate d p hd hp).rate = p := by rfl

@[simp, grind =]
theorem ofStepRate_step {N : ℕ} (d p : Fin N → ℝ) (hd : ∀ i, 0 < d i) (hp : ∀ i, 0 < p i) :
    (ofStepRate d p hd hp).step = d := stepDist_partialSumDist d

@[simp, grind =]
theorem ofStepRate_cum {N : ℕ} (d p : Fin N → ℝ) (hd : ∀ i, 0 < d i) (hp : ∀ i, 0 < p i) :
    (ofStepRate d p hd hp).cum = cumRate p := by rfl

@[simp, grind =]
theorem ofStepRate_pref {N : ℕ} (d p : Fin N → ℝ) (hd : ∀ i, 0 < d i) (hp : ∀ i, 0 < p i)
    (k : ℕ) : (ofStepRate d p hd hp).pref k = prefixRate p k := by rfl

@[simp, grind =]
theorem ofStepRate_step_rate {N : ℕ} (w : ParamSpace N) :
    ofStepRate w.step w.rate w.step_pos w.rate_pos = w := ext w.partialSumDist_step rfl

/-- Rescaling $(\underline{a}, \underline{p}) \mapsto (c\underline{a}, \underline{p})$ of location
parameters by $c > 0$. -/
def scaleLoc {N : ℕ} (c : ℝ) (hc : 0 < c) (w : ParamSpace N) : ParamSpace N :=
  ⟨(c • w.loc, w.rate),
    mem_paramSpace_iff.mpr
      ⟨fun i ↦ mul_pos hc (w.loc_pos i),
        fun _ _ hij ↦ mul_lt_mul_of_pos_left (w.loc_strictMono hij) hc,
        w.rate_pos⟩⟩

/-- Definitional formula for `ParamSpace.scaleLoc`. -/
theorem scaleLoc_def {N : ℕ} (c : ℝ) (hc : 0 < c) (w : ParamSpace N) :
    scaleLoc c hc w =
      ⟨(c • w.loc, w.rate),
        mem_paramSpace_iff.mpr
          ⟨fun i ↦ mul_pos hc (w.loc_pos i),
            fun _ _ hij ↦ mul_lt_mul_of_pos_left (w.loc_strictMono hij) hc,
            w.rate_pos⟩⟩ := by rfl

@[simp, grind =]
theorem scaleLoc_loc {N : ℕ} (c : ℝ) (hc : 0 < c) (w : ParamSpace N) :
    (scaleLoc c hc w).loc = c • w.loc := by rfl

@[simp, grind =]
theorem scaleLoc_rate {N : ℕ} (c : ℝ) (hc : 0 < c) (w : ParamSpace N) :
    (scaleLoc c hc w).rate = w.rate := by rfl

@[simp, grind =]
theorem scaleLoc_step {N : ℕ} (c : ℝ) (hc : 0 < c) (w : ParamSpace N) :
    (scaleLoc c hc w).step = c • w.step := stepDist_smul c w.loc

@[simp, grind =]
theorem scaleLoc_cum {N : ℕ} (c : ℝ) (hc : 0 < c) (w : ParamSpace N) :
    (scaleLoc c hc w).cum = w.cum := by rfl

@[simp, grind =]
theorem scaleLoc_pref {N : ℕ} (c : ℝ) (hc : 0 < c) (w : ParamSpace N) (k : ℕ) :
    (scaleLoc c hc w).pref k = w.pref k := by rfl

@[simp, grind =]
theorem scaleLoc_one {N : ℕ} (hc : (0 : ℝ) < 1) (w : ParamSpace N) :
    scaleLoc 1 hc w = w := ext (one_smul ℝ w.loc) rfl

@[simp, grind =]
theorem scaleLoc_scaleLoc {N : ℕ} (c₁ : ℝ) (hc₁ : 0 < c₁) (c₂ : ℝ) (hc₂ : 0 < c₂)
    (w : ParamSpace N) :
    scaleLoc c₁ hc₁ (scaleLoc c₂ hc₂ w) = scaleLoc (c₁ * c₂) (mul_pos hc₁ hc₂) w :=
  ext (smul_smul c₁ c₂ w.loc) rfl

/-- Joint continuity of `ParamSpace.scaleLoc` along continuous positive scale and parameter maps. -/
theorem continuous_scaleLoc {X : Type*} [TopologicalSpace X] {N : ℕ} {c : X → ℝ}
    {f : X → ParamSpace N} (hc : Continuous c) (hc_pos : ∀ x, 0 < c x) (hf : Continuous f) :
    Continuous (fun x ↦ scaleLoc (c x) (hc_pos x) (f x)) :=
  ((hc.smul (continuous_loc.comp hf)).prodMk (continuous_rate.comp hf)).subtype_mk _

/-- Joint continuity of `(c, w) ↦ scaleLoc c.1 c.2 w` on $(0, \infty) \times P^{2N}$. -/
theorem continuous_scaleLoc_prod {N : ℕ} :
    Continuous (fun cw : Ioi (0 : ℝ) × ParamSpace N ↦ scaleLoc cw.1.1 cw.1.2 cw.2) :=
  continuous_scaleLoc (continuous_subtype_val.comp continuous_fst) (fun cw ↦ cw.1.2) continuous_snd

/-- Dropping the last coordinate of `w.loc` and `w.rate` preserves membership in `paramSpace`. -/
theorem truncLast_mem_paramSpace {N : ℕ} (w : ParamSpace (N + 1)) :
    (initVec w.loc, initVec w.rate) ∈ paramSpace N := by
  refine mem_paramSpace_iff.mpr ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · simp only [initVec_apply]; exact w.loc_pos i.castSucc
  · simp only [initVec_apply]; exact w.loc_strictMono (Fin.castSucc_lt_castSucc_iff.mpr hij)
  · simp only [initVec_apply]; exact w.rate_pos i.castSucc

/-- Truncation $(\underline{a}^\dagger, \underline{p}^\dagger) \in P^{2N}$ obtained by dropping the
last rule of $w \in P^{2(N+1)}$. -/
def truncLast {N : ℕ} (w : ParamSpace (N + 1)) : ParamSpace N :=
  ⟨(initVec w.loc, initVec w.rate), truncLast_mem_paramSpace w⟩

/-- Definitional formula for `ParamSpace.truncLast`. -/
theorem truncLast_def {N : ℕ} (w : ParamSpace (N + 1)) :
    w.truncLast = ⟨(initVec w.loc, initVec w.rate), truncLast_mem_paramSpace w⟩ := by rfl

@[simp, grind =]
theorem truncLast_loc {N : ℕ} (w : ParamSpace (N + 1)) : w.truncLast.loc = initVec w.loc := by rfl

@[simp, grind =]
theorem truncLast_rate {N : ℕ} (w : ParamSpace (N + 1)) :
    w.truncLast.rate = initVec w.rate := by rfl

@[simp, grind =]
theorem truncLast_step {N : ℕ} (w : ParamSpace (N + 1)) :
    w.truncLast.step = initVec w.step := by
  ext i
  rw [step_def, truncLast_loc, stepDist_initVec, initVec_apply, step_def]

@[simp, grind =]
theorem truncLast_cum {N : ℕ} (w : ParamSpace (N + 1)) :
    w.truncLast.cum = initVec w.cum := by
  ext i
  rw [cum_def, truncLast_rate, cumRate_initVec, initVec_apply, cum_def]

/-- For $k \le N$, `w.truncLast.pref k` agrees with `w.pref k`. -/
theorem truncLast_pref_of_le {N : ℕ} (w : ParamSpace (N + 1)) {k : ℕ} (hk : k ≤ N) :
    w.truncLast.pref k = w.pref k :=
  prefixRate_initVec_of_le w.rate hk

/-- Continuity of `ParamSpace.truncLast`. -/
theorem continuous_truncLast {N : ℕ} : Continuous (truncLast (N := N)) :=
  ((continuous_initVec.comp continuous_loc).prodMk
    (continuous_initVec.comp continuous_rate)).subtype_mk _

end ParamSpace

section CanonicalParam

private lemma partialSumDist_one_mk {N : ℕ} :
    ∀ (k : ℕ) (hk : k < N), partialSumDist (fun _ : Fin N ↦ (1 : ℝ)) ⟨k, hk⟩ = (k : ℝ) + 1
  | 0, hk => by simp [partialSumDist_mk_zero]
  | k + 1, hk => by
    rw [partialSumDist_mk_succ, partialSumDist_one_mk k (Nat.lt_of_succ_lt hk)]
    push_cast
    ring

/-- Canonical parameter witness in $P^{2N}$ with unit steps $d_i = 1$ (so $a_i = i + 1$) and unit
rates $p_i = 1$. -/
def canonicalParam (N : ℕ) : ParamSpace N :=
  ParamSpace.ofStepRate (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)

/-- Definitional formula for `canonicalParam`. -/
theorem canonicalParam_def (N : ℕ) :
    canonicalParam N =
      ParamSpace.ofStepRate (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
        (fun _ ↦ zero_lt_one) := by rfl

@[simp, grind =]
theorem canonicalParam_loc_apply (N : ℕ) (i : Fin N) :
    (canonicalParam N).loc i = (i.val : ℝ) + 1 :=
  partialSumDist_one_mk i.val i.isLt

@[simp, grind =]
theorem canonicalParam_rate (N : ℕ) : (canonicalParam N).rate = fun _ ↦ 1 := by rfl

@[simp, grind =]
theorem canonicalParam_step (N : ℕ) : (canonicalParam N).step = fun _ ↦ 1 :=
  ParamSpace.ofStepRate_step _ _ _ _

@[simp, grind =]
theorem canonicalParam_cum_apply (N : ℕ) (i : Fin N) :
    (canonicalParam N).cum i = (i.val : ℝ) + 1 := by
  rw [canonicalParam_def, ParamSpace.ofStepRate_cum, cumRate_eq_partialSumDist]
  exact partialSumDist_one_mk i.val i.isLt

/-- For every $N \in \mathbb{N}$, the parameter space $P^{2N}$ is nonempty. -/
instance instNonemptyParamSpace (N : ℕ) : Nonempty (ParamSpace N) :=
  ⟨canonicalParam N⟩

end CanonicalParam

section TopologyAndCoveringDim

/-- The parameter set $P^{2N}$ is an open subset of $\mathbb{R}^N \times \mathbb{R}^N$. -/
theorem isOpen_paramSpace (N : ℕ) : IsOpen (paramSpace N) := by
  have heq : paramSpace N =
      (⋂ i : Fin N, {ap : (Fin N → ℝ) × (Fin N → ℝ) | 0 < stepDist ap.1 i}) ∩
        (⋂ i : Fin N, {ap : (Fin N → ℝ) × (Fin N → ℝ) | 0 < ap.2 i}) := by
    ext ap
    simp only [mem_paramSpace_iff_stepDist, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  rw [heq]
  have h1 : IsOpen (⋂ i : Fin N, {ap : (Fin N → ℝ) × (Fin N → ℝ) | 0 < stepDist ap.1 i}) :=
    isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const
      ((continuous_apply i).comp (continuous_stepDist.comp continuous_fst))
  have h2 : IsOpen (⋂ i : Fin N, {ap : (Fin N → ℝ) × (Fin N → ℝ) | 0 < ap.2 i}) :=
    isOpen_iInter_of_finite fun i ↦
      isOpen_lt continuous_const ((continuous_apply i).comp continuous_snd)
  exact h1.inter h2

/-- Coordinatewise log/exp homeomorphism between $P^{2N}$ and $\mathbb{R}^N \times \mathbb{R}^N$. -/
private noncomputable def paramSpaceHomeomorphProd (N : ℕ) :
    ParamSpace N ≃ₜ (Fin N → ℝ) × (Fin N → ℝ) where
  toFun w := (fun i ↦ Real.log (w.step i), fun i ↦ Real.log (w.rate i))
  invFun uv := ParamSpace.ofStepRate (fun i ↦ Real.exp (uv.1 i)) (fun i ↦ Real.exp (uv.2 i))
    (fun i ↦ Real.exp_pos (uv.1 i)) (fun i ↦ Real.exp_pos (uv.2 i))
  left_inv w := ParamSpace.ext
    (by
      change partialSumDist (fun i ↦ Real.exp (Real.log (w.step i))) = w.loc
      rw [show (fun i ↦ Real.exp (Real.log (w.step i))) = w.step from
        funext fun i ↦ Real.exp_log (w.step_pos i), w.partialSumDist_step])
    (funext fun i ↦ Real.exp_log (w.rate_pos i))
  right_inv uv := Prod.ext (funext fun i ↦ by simp [Real.log_exp])
    (funext fun i ↦ by simp [Real.log_exp])
  continuous_toFun :=
    (continuous_pi fun i ↦ Continuous.log
      ((continuous_apply i).comp ParamSpace.continuous_step) fun w ↦ (w.step_pos i).ne').prodMk
      (continuous_pi fun i ↦ Continuous.log
        ((continuous_apply i).comp ParamSpace.continuous_rate) fun w ↦ (w.rate_pos i).ne')
  continuous_invFun :=
    let c1 : Continuous (fun uv : (Fin N → ℝ) × (Fin N → ℝ) ↦
        partialSumDist (fun i ↦ Real.exp (uv.1 i))) :=
      continuous_partialSumDist.comp
        (continuous_pi fun i ↦ Real.continuous_exp.comp ((continuous_apply i).comp continuous_fst))
    let c2 : Continuous (fun uv : (Fin N → ℝ) × (Fin N → ℝ) ↦ fun i ↦ Real.exp (uv.2 i)) :=
      continuous_pi fun i ↦ Real.continuous_exp.comp ((continuous_apply i).comp continuous_snd)
    (c1.prodMk c2).subtype_mk _

/-- Explicit homeomorphism between the parameter space $P^{2N}$ and $\mathbb{R}^{2N}$
(`Fin (2 * N) → ℝ`), constructed via log/exp on $(\underline{d}, \underline{p})$ and
`finSumFinEquiv`. -/
noncomputable def paramSpaceHomeomorphPi (N : ℕ) : ParamSpace N ≃ₜ (Fin (2 * N) → ℝ) :=
  (paramSpaceHomeomorphProd N).trans <|
    (Homeomorph.sumPiEquivProdPi (Fin N) (Fin N) (fun _ ↦ ℝ)).symm.trans <|
      Homeomorph.piCongrLeft (Y := fun _ : Fin (2 * N) ↦ ℝ)
        (finSumFinEquiv.trans (finCongr (Nat.two_mul N).symm))

/-- The Lebesgue covering dimension of the parameter space $P^{2N}$ is $2N$. -/
@[simp]
theorem coveringDim_paramSpace (N : ℕ) : coveringDim (ParamSpace N) = 2 * N := by
  rw [(paramSpaceHomeomorphPi N).coveringDim_congr, coveringDim_pi_real (2 * N)]
  push_cast
  rfl

/-- If $X$ embeds topologically into $\mathbb{R}^d$ (`Fin d → ℝ`) with image containing a nonempty
open set $U \subseteq \mathbb{R}^d$, then $X$ has Lebesgue covering dimension $\dim X = d$. -/
theorem coveringDim_eq_of_isEmbedding_of_nonempty_isOpen {X : Type*} [TopologicalSpace X]
    {d : ℕ} {U : Set (Fin d → ℝ)} (f : X → (Fin d → ℝ)) (hf : Topology.IsEmbedding f)
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) (hU_sub : U ⊆ Set.range f) :
    coveringDim X = d := by
  refine le_antisymm (hf.coveringDim_le.trans_eq (coveringDim_pi_real d)) ?_
  obtain ⟨x₀, hx₀⟩ := hU_ne
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀
  have hr2 : 0 < r / 2 := half_pos hr_pos
  let aff : (Fin d → ℝ) ≃ₜ (Fin d → ℝ) :=
    { toFun := fun y ↦ x₀ + (r / 2) • y
      invFun := fun z ↦ (r / 2)⁻¹ • (z - x₀)
      left_inv := fun y ↦ by dsimp only; rw [add_sub_cancel_left, inv_smul_smul₀ hr2.ne']
      right_inv := fun z ↦ by dsimp only; rw [smul_inv_smul₀ hr2.ne', add_sub_cancel]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hmem : ∀ y : Icc (0 : Fin d → ℝ) 1, aff y.1 ∈ Set.range f := fun y ↦ by
    refine hU_sub (hball (Metric.mem_ball.mpr ?_))
    have hy_norm : ‖y.1‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (y.2.1 i)]
      exact y.2.2 i
    calc
      dist (x₀ + (r / 2) • y.1) x₀ = ‖(r / 2) • y.1‖ := by simp [dist_eq_norm]
      _ = (r / 2) * ‖y.1‖ := by rw [norm_smul, Real.norm_of_nonneg hr2.le]
      _ ≤ (r / 2) * 1 := mul_le_mul_of_nonneg_left hy_norm hr2.le
      _ < r := by linarith
  have hcube_emb : Topology.IsEmbedding
      (hf.toHomeomorph.symm ∘ Set.codRestrict (fun y : Icc (0 : Fin d → ℝ) 1 ↦ aff y.1)
        (Set.range f) hmem) :=
    hf.toHomeomorph.symm.isEmbedding.comp
      ((aff.isEmbedding.comp Topology.IsEmbedding.subtypeVal).codRestrict (Set.range f) hmem)
  have hX_tn : TotallyNormalSpace X := hf.isInducing.totallyNormalSpace
  exact (coveringDim_unitCube_pi d).symm.trans_le hcube_emb.coveringDim_le

end TopologyAndCoveringDim

end Papers.arxiv_2504_00301

end
