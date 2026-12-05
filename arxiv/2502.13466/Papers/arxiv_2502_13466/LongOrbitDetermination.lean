module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Ivanov, M. Konstantinov, N. Zlateva,
   "Subdifferential determination of a primal lower regular function on a Banach space",
   arXiv:2502.13466v1, https://arxiv.org/abs/2502.13466v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.SubdifferentialSum
public import Papers.arxiv_2502_13466.SlopeRegularity

import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Long Orbit Empty Value Determination and Clarke--Rockafellar Calculus
(`arXiv:2502.13466v1`, Sections 2 & 3)

Formalization of the second half of Section 2 (LOEV variational induction, graphical density,
sharp minima, and slope determination) and Section 3 (Clarke--Rockafellar Sum Theorem and
minimal-norm subgradient slope characterization) of M. Ivanov, M. Konstantinov, and N. Zlateva,
*"Subdifferential determination of a primal lower regular function on a Banach space"*
(`arXiv:2502.13466v1`):

1. **Orbits, Property $(\ast)$, and the LOEV principle**: `orbitDom`, `IsFiniteOrbit`,
   `finiteOrbitLength`, `IsInfiniteOrbit`, `HasPropertyStar`,
   `EndsOutsideDom`, and `long_orbit_empty_value`.
2. **Graphical density, sharp minima, and slope determination**: `iInf_sub_effDom_eq`,
`IsSharpMinAt`, strict slope determination
   `strict_slope_determination`, weak slope determination
   `weak_slope_determination`, and `[Nontrivial]` witnesses.
3. **Section 3 Sum Theorem and slope identification**: `sum_theorem_frechetRegular` and
   `clarkeRockafellarSubdiff_sum_eq`, together with
   `effDomSlope_eq_effDomSubdiff_of_frechetRegular` and `localSlope_eq_min_norm_subdiff`.

## Main declarations

- `Papers.arxiv_2502_13466.orbitDom`, `Papers.arxiv_2502_13466.IsFiniteOrbit`,
  `Papers.arxiv_2502_13466.finiteOrbitLength`, `Papers.arxiv_2502_13466.IsInfiniteOrbit`,
  `Papers.arxiv_2502_13466.HasPropertyStar`, `Papers.arxiv_2502_13466.EndsOutsideDom`,
  `Papers.arxiv_2502_13466.long_orbit_empty_value`.
- `Papers.arxiv_2502_13466.iInf_sub_effDom_eq`,
  `Papers.arxiv_2502_13466.IsSharpMinAt`,
  `Papers.arxiv_2502_13466.strict_slope_determination`,
  `Papers.arxiv_2502_13466.weak_slope_determination`,
  `Papers.arxiv_2502_13466.exists_nontrivial_hasPropertyStar`,
  `Papers.arxiv_2502_13466.exists_nontrivial_not_hasPropertyStar`,
  `Papers.arxiv_2502_13466.exists_nontrivial_isSharpMinAt`,
  `Papers.arxiv_2502_13466.exists_nontrivial_not_isSharpMinAt`.
- `Papers.arxiv_2502_13466.sum_theorem_frechetRegular`,
  `Papers.arxiv_2502_13466.clarkeRockafellarSubdiff_sum_eq`,
  `Papers.arxiv_2502_13466.effDomSlope_eq_effDomSubdiff_of_frechetRegular`,
  `Papers.arxiv_2502_13466.localSlope_eq_min_norm_subdiff`.

## Source correspondence

- Definition 13: `orbitDom`, `IsFiniteOrbit`, `finiteOrbitLength`,
  `IsInfiniteOrbit`, `HasPropertyStar`, `EndsOutsideDom`.
- Theorem 14: `long_orbit_empty_value`.
- Lemma 15: `iInf_sub_effDom_eq`.
- Definition 16: `IsSharpMinAt`, `isSharpMinAt_def`, `isSharpMinAt_iff`,
  `IsSharpMinAt.isMinOn`, `IsSharpMinAt.mem_effDom`, `IsSharpMinAt.localSlope_eq_zero`,
  `IsSharpMinAt.const_mul`.
- Proposition 17: `strict_slope_determination`.
- Theorem 18: `weak_slope_determination`.
- Theorem 19: `sum_theorem_frechetRegular`, `clarkeRockafellarSubdiff_sum_eq`.
- Proposition 20: `effDomSlope_eq_effDomSubdiff_of_frechetRegular`,
  `localSlope_eq_min_norm_subdiff`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology VariationalAnalysis PaperLib.VariationalAnalysis
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2502_13466

/-! ### Section 2.3: Orbits, Property (*), and the LOEV Principle -/

section LongOrbitPrinciple

/-- Effective domain $\mathrm{dom}\, S := \{x \in X : S(x) \neq \emptyset\}$ of a set-valued map
$S : X \rightrightarrows X$. -/
def orbitDom {X : Type*} (S : X → Set X) : Set X := {x | (S x).Nonempty}

/-- Definitional unfolding of `orbitDom`. -/
theorem orbitDom_def {X : Type*} (S : X → Set X) : orbitDom S = {x | (S x).Nonempty} := rfl

/-- Membership characterization for `orbitDom`. -/
@[simp, grind =]
theorem mem_orbitDom_iff {X : Type*} {S : X → Set X} {x : X} :
    x ∈ orbitDom S ↔ (S x).Nonempty := Iff.rfl

/-- A finite sequence $x_0, \dots, x_n$ ($n \ge 0$) is a *finite $S$-orbit* if
$x_{i+1} \in S(x_i)$ for all $0 \le i < n$. -/
def IsFiniteOrbit {X : Type*} (S : X → Set X) (n : ℕ) (x : Fin (n + 1) → X) : Prop :=
  ∀ i : Fin n, x i.succ ∈ S (x i.castSucc)

/-- Definitional unfolding of `IsFiniteOrbit`. -/
theorem isFiniteOrbit_def {X : Type*} (S : X → Set X) (n : ℕ) (x : Fin (n + 1) → X) :
    IsFiniteOrbit S n x = (∀ i : Fin n, x i.succ ∈ S (x i.castSucc)) := rfl

/-- Logical equivalence characterizing `IsFiniteOrbit`. -/
@[simp, grind =]
theorem isFiniteOrbit_iff {X : Type*} {S : X → Set X} {n : ℕ} {x : Fin (n + 1) → X} :
    IsFiniteOrbit S n x ↔ ∀ i : Fin n, x i.succ ∈ S (x i.castSucc) := Iff.rfl

/-- Length $\sum_{i=0}^{n-1} d(x_{i+1}, x_i)$ of a finite sequence $x_0, \dots, x_n$. -/
noncomputable def finiteOrbitLength {X : Type*} [PseudoMetricSpace X] (n : ℕ)
    (x : Fin (n + 1) → X) : ℝ :=
  ∑ i : Fin n, dist (x i.succ) (x i.castSucc)

/-- Definitional unfolding of `finiteOrbitLength`. -/
theorem finiteOrbitLength_def {X : Type*} [PseudoMetricSpace X] (n : ℕ)
    (x : Fin (n + 1) → X) :
    finiteOrbitLength n x = ∑ i : Fin n, dist (x i.succ) (x i.castSucc) := rfl

/-- The length of any finite sequence is nonnegative. -/
theorem finiteOrbitLength_nonneg {X : Type*} [PseudoMetricSpace X] (n : ℕ)
    (x : Fin (n + 1) → X) : 0 ≤ finiteOrbitLength n x :=
  Finset.sum_nonneg fun _ _ ↦ dist_nonneg

/-- An infinite sequence $(x_n)_{n \ge 0}$ is an *infinite $S$-orbit* if
$x_{n+1} \in S(x_n)$ for all $n \ge 0$. -/
def IsInfiniteOrbit {X : Type*} (S : X → Set X) (x : ℕ → X) : Prop :=
  ∀ n : ℕ, x (n + 1) ∈ S (x n)

/-- Definitional unfolding of `IsInfiniteOrbit`. -/
theorem isInfiniteOrbit_def {X : Type*} (S : X → Set X) (x : ℕ → X) :
    IsInfiniteOrbit S x = (∀ n : ℕ, x (n + 1) ∈ S (x n)) := rfl

/-- Logical equivalence characterizing `IsInfiniteOrbit`. -/
@[simp, grind =]
theorem isInfiniteOrbit_iff {X : Type*} {S : X → Set X} {x : ℕ → X} :
    IsInfiniteOrbit S x ↔ ∀ n : ℕ, x (n + 1) ∈ S (x n) := Iff.rfl

/-- A set-valued map $S : X \rightrightarrows X$ satisfies *property $(\ast)$* if $x \notin
S(x)$ for all $x \in X$, and for every infinite $S$-orbit
$(x_n)_{n \ge 0}$ of finite length converging to $x_\infty$, every $y \in S(x_\infty)$ belongs to
$S(x_n)$ for all sufficiently large $n$. -/
def HasPropertyStar {X : Type*} [PseudoMetricSpace X] (S : X → Set X) : Prop :=
  (∀ x : X, x ∉ S x) ∧
    ∀ (x : ℕ → X) (xInf : X), IsInfiniteOrbit S x →
      Summable (fun n ↦ dist (x (n + 1)) (x n)) → Tendsto x atTop (𝓝 xInf) →
      ∀ y ∈ S xInf, ∃ N : ℕ, ∀ n > N, y ∈ S (x n)

/-- Definitional unfolding of `HasPropertyStar`. -/
theorem hasPropertyStar_def {X : Type*} [PseudoMetricSpace X] (S : X → Set X) :
    HasPropertyStar S =
      ((∀ x : X, x ∉ S x) ∧
        ∀ (x : ℕ → X) (xInf : X), IsInfiniteOrbit S x →
          Summable (fun n ↦ dist (x (n + 1)) (x n)) → Tendsto x atTop (𝓝 xInf) →
          ∀ y ∈ S xInf, ∃ N : ℕ, ∀ n > N, y ∈ S (x n)) := rfl

/-- Logical equivalence characterizing `HasPropertyStar`. -/
@[simp, grind =]
theorem hasPropertyStar_iff {X : Type*} [PseudoMetricSpace X] {S : X → Set X} :
    HasPropertyStar S ↔
      (∀ x : X, x ∉ S x) ∧
        ∀ (x : ℕ → X) (xInf : X), IsInfiniteOrbit S x →
          Summable (fun n ↦ dist (x (n + 1)) (x n)) → Tendsto x atTop (𝓝 xInf) →
          ∀ y ∈ S xInf, ∃ N : ℕ, ∀ n > N, y ∈ S (x n) := Iff.rfl

/-- Predicate expressing that there exists an $S$-orbit of finite length starting at $x_0$ and
ending at a point outside $\mathrm{dom}\, S$ (either a finite orbit $x_0, \dots, x_n$ with
$S(x_n) = \emptyset$, or a convergent infinite orbit of finite length whose limit $x_\infty$
satisfies $S(x_\infty) = \emptyset$). -/
def EndsOutsideDom {X : Type*} [PseudoMetricSpace X] (S : X → Set X) (x₀ : X) : Prop :=
  (∃ (n : ℕ) (x : Fin (n + 1) → X),
    x 0 = x₀ ∧ IsFiniteOrbit S n x ∧ S (x (Fin.last n)) = ∅) ∨
  (∃ (x : ℕ → X) (xInf : X),
    x 0 = x₀ ∧ IsInfiniteOrbit S x ∧ Summable (fun n ↦ dist (x (n + 1)) (x n)) ∧
      Tendsto x atTop (𝓝 xInf) ∧ S xInf = ∅)

/-- Definitional unfolding of `EndsOutsideDom`. -/
theorem endsOutsideDom_def {X : Type*} [PseudoMetricSpace X] (S : X → Set X) (x₀ : X) :
    EndsOutsideDom S x₀ =
      ((∃ (n : ℕ) (x : Fin (n + 1) → X),
        x 0 = x₀ ∧ IsFiniteOrbit S n x ∧ S (x (Fin.last n)) = ∅) ∨
      (∃ (x : ℕ → X) (xInf : X),
        x 0 = x₀ ∧ IsInfiniteOrbit S x ∧ Summable (fun n ↦ dist (x (n + 1)) (x n)) ∧
          Tendsto x atTop (𝓝 xInf) ∧ S xInf = ∅)) := rfl

/-- Logical equivalence characterizing `EndsOutsideDom`. -/
@[simp, grind =]
theorem endsOutsideDom_iff {X : Type*} [PseudoMetricSpace X] {S : X → Set X} {x₀ : X} :
    EndsOutsideDom S x₀ ↔
      (∃ (n : ℕ) (x : Fin (n + 1) → X),
        x 0 = x₀ ∧ IsFiniteOrbit S n x ∧ S (x (Fin.last n)) = ∅) ∨
      (∃ (x : ℕ → X) (xInf : X),
        x 0 = x₀ ∧ IsInfiniteOrbit S x ∧ Summable (fun n ↦ dist (x (n + 1)) (x n)) ∧
          Tendsto x atTop (𝓝 xInf) ∧ S xInf = ∅) := Iff.rfl

/-- Long Orbit Empty Value (LOEV) principle: on a complete metric space, for
any set-valued map $S : X \rightrightarrows X$ satisfying property $(\ast)$ and any initial point
$x_0 \in X$, either there exists an $S$-orbit of finite length starting at $x_0$ and ending
outside $\mathrm{dom}\, S$, or there exists an infinite $S$-orbit starting at $x_0$ of infinite
length. -/
theorem long_orbit_empty_value {X : Type*} [MetricSpace X] [CompleteSpace X] {S : X → Set X}
    (hS : HasPropertyStar S) (x₀ : X) :
    EndsOutsideDom S x₀ ∨
      ∃ x : ℕ → X, x 0 = x₀ ∧ IsInfiniteOrbit S x ∧
        ¬ Summable (fun n ↦ dist (x (n + 1)) (x n)) := by
  classical
  have hstep_ex : ∀ z : X, (S z).Nonempty →
      ∃ y ∈ S z, min (1 : ℝ≥0∞) ((⨆ w ∈ S z, edist w z) / 2) < edist y z := by
    intro z hz
    set ν : ℝ≥0∞ := ⨆ w ∈ S z, edist w z
    obtain ⟨y₀, hy₀⟩ := hz
    have hyz : y₀ ≠ z := fun h ↦ hS.1 z (h ▸ hy₀)
    have hν_pos : 0 < ν := (edist_pos.2 hyz).trans_le (le_biSup (fun w ↦ edist w z) hy₀)
    have hthresh : min (1 : ℝ≥0∞) (ν / 2) < ν := by
      rcases le_or_gt ν 1 with hν1 | hν1
      · have hν_top : ν ≠ ⊤ := (hν1.trans_lt ENNReal.one_lt_top).ne
        exact (min_le_right 1 (ν / 2)).trans_lt (ENNReal.half_lt_self hν_pos.ne' hν_top)
      · exact (min_le_left 1 (ν / 2)).trans_lt hν1
    exact lt_biSup_iff.1 hthresh
  obtain ⟨step, hstep⟩ :
      ∃ step : X → X, ∀ z : X, (S z).Nonempty →
        step z ∈ S z ∧ min (1 : ℝ≥0∞) ((⨆ w ∈ S z, edist w z) / 2) < edist (step z) z := by
    refine ⟨fun z ↦ if h : (S z).Nonempty then (hstep_ex z h).choose else z, fun z hz ↦ ?_⟩
    dsimp only
    split_ifs
    exact (hstep_ex z hz).choose_spec
  let x : ℕ → X := fun n ↦ step^[n] x₀
  have hx_succ : ∀ n : ℕ, x (n + 1) = step (x n) :=
    fun n ↦ Function.iterate_succ_apply' step n x₀
  by_cases hdom : ∀ n : ℕ, (S (x n)).Nonempty
  · have hx_orb : IsInfiniteOrbit S x := fun n ↦ hx_succ n ▸ (hstep (x n) (hdom n)).1
    have hx_dist : ∀ n : ℕ,
        min (1 : ℝ≥0∞) ((⨆ w ∈ S (x n), edist w (x n)) / 2) < edist (x (n + 1)) (x n) :=
      fun n ↦ hx_succ n ▸ (hstep (x n) (hdom n)).2
    by_cases hsum : Summable (fun n ↦ dist (x (n + 1)) (x n))
    · have hcauchy : CauchySeq x :=
        cauchySeq_of_summable_dist (by simpa only [dist_comm] using hsum)
      obtain ⟨xInf, hx_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
      have hxInf_empty : S xInf = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro y hy
        have hy_ne : y ≠ xInf := fun h ↦ hS.1 xInf (h ▸ hy)
        have hy_pos : 0 < dist y xInf := dist_pos.2 hy_ne
        obtain ⟨N, hN⟩ := hS.2 x xInf hx_orb hsum hx_lim y hy
        set c₀ : ℝ := min 1 (dist y xInf / 4)
        have hc₀_pos : 0 < c₀ := lt_min zero_lt_one (by positivity)
        have hdist_lim : Tendsto (fun n ↦ dist y (x n)) atTop (𝓝 (dist y xInf)) :=
          tendsto_const_nhds.dist hx_lim
        have hev_dist : ∀ᶠ n in atTop, dist y xInf / 2 < dist y (x n) :=
          hdist_lim (Ioi_mem_nhds (half_lt_self hy_pos))
        have hev_gt : ∀ᶠ n in atTop, c₀ < dist (x (n + 1)) (x n) := by
          filter_upwards [eventually_gt_atTop N, hev_dist] with n hn hyn
          have hle_sup : edist y (x n) ≤ ⨆ w ∈ S (x n), edist w (x n) :=
            le_biSup (fun w ↦ edist w (x n)) (hN n hn)
          have hc₀_le : ENNReal.ofReal c₀ ≤
              min (1 : ℝ≥0∞) ((⨆ w ∈ S (x n), edist w (x n)) / 2) := by
            refine le_min ?_ ?_
            · rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
            · have h1 : ENNReal.ofReal c₀ ≤ ENNReal.ofReal (dist y (x n) / 2) :=
                ENNReal.ofReal_le_ofReal ((min_le_right 1 (dist y xInf / 4)).trans (by linarith))
              have h2 : ENNReal.ofReal (dist y (x n) / 2) = edist y (x n) / 2 := by
                rw [edist_dist, ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
              exact h1.trans (h2 ▸ ENNReal.div_le_div_right hle_sup 2)
          have hlt_ed : ENNReal.ofReal c₀ < ENNReal.ofReal (dist (x (n + 1)) (x n)) :=
            (hc₀_le.trans_lt (hx_dist n)).trans_eq (edist_dist _ _)
          exact ((ENNReal.ofReal_lt_ofReal_iff').1 hlt_ed).1
        have hev_lt : ∀ᶠ n in atTop, dist (x (n + 1)) (x n) < c₀ :=
          hsum.tendsto_atTop_zero (Iio_mem_nhds hc₀_pos)
        obtain ⟨n, hn1, hn2⟩ := (hev_gt.and hev_lt).exists
        exact absurd (hn1.trans hn2) (lt_irrefl _)
      exact Or.inl (Or.inr ⟨x, xInf, rfl, hx_orb, hsum, hx_lim, hxInf_empty⟩)
    · exact Or.inr ⟨x, rfl, hx_orb, hsum⟩
  · push Not at hdom
    let n : ℕ := Nat.find hdom
    have hn_empty : S (x n) = ∅ := Nat.find_spec hdom
    have hk_dom : ∀ k < n, (S (x k)).Nonempty :=
      fun k hk ↦ Set.nonempty_iff_ne_empty.2 (Nat.find_min hdom hk)
    let xf : Fin (n + 1) → X := fun i ↦ x i
    have hfin : IsFiniteOrbit S n xf := fun i ↦ by
      change x (i + 1) ∈ S (x i)
      exact hx_succ i ▸ (hstep (x i) (hk_dom i i.isLt)).1
    exact Or.inl (Or.inl ⟨n, xf, rfl, hfin, hn_empty⟩)

end LongOrbitPrinciple

/-! ### Section 2.4: Graphical Density, Sharp Minima, and Slope Determination -/

section SharpMinAndDetermination

/-- Graphical density infimum coincidence:
$\inf_{\mathrm{dom}\, f}(f - g) = \inf_{\mathrm{dom}|\nabla f|}(f - g)$ for proper lower
semicontinuous $f$ and lower semicontinuous $g$ on a complete metric space. -/
theorem iInf_sub_effDom_eq {X : Type*} [MetricSpace X] [CompleteSpace X]
    {f g : X → EReal} (hf_prop : IsProperPotential f) (hf_lsc : LowerSemicontinuous f)
    (hg_lsc : LowerSemicontinuous g) :
    (⨅ x ∈ effDom f, (f x - g x)) = ⨅ x ∈ effDomSlope f, (f x - g x) := by
  refine le_antisymm (le_iInf₂ fun x hx ↦ iInf₂_le x (effDomSlope_subset_effDom f hx)) ?_
  refine le_iInf₂ fun z hz ↦ ?_
  set I : EReal := ⨅ x ∈ effDomSlope f, (f x - g x)
  have happrox : ∀ (r η : ℝ), (r : EReal) < g z → 0 < η →
      I ≤ (((f z).toReal + η - r : ℝ) : EReal) := by
    intro r η hr hη
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.1 (hg_lsc z r hr)
    obtain ⟨x, hx_sdom, hx_dist, hx_val⟩ :=
      exists_near_mem_effDomSlope_of_mem_effDom hf_prop hf_lsc hz (lt_min hη hδ_pos)
    have hx_dom : x ∈ effDom f := effDomSlope_subset_effDom f hx_sdom
    have hgx : (r : EReal) < g x := hδ_sub (hx_dist.trans_le (min_le_right _ _))
    have hfx_lt : (f x).toReal < (f z).toReal + η := by
      linarith [(abs_sub_lt_iff.1 hx_val).1, min_le_left η δ]
    refine (iInf₂_le x hx_sdom).trans ?_
    cases hgx_eq : g x with
    | bot => simp [hgx_eq] at hgx
    | top =>
      rw [← EReal.coe_toReal hx_dom (hf_prop.ne_bot x)]
      simp
    | coe s =>
      rw [hgx_eq, EReal.coe_lt_coe_iff] at hgx
      rw [← EReal.coe_toReal hx_dom (hf_prop.ne_bot x), ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
  cases hgz : g z with
  | bot =>
    rw [← EReal.coe_toReal hz (hf_prop.ne_bot z)]
    simp
  | top =>
    have hbot : I = ⊥ := by
      cases hI : I with
      | bot => rfl
      | coe u =>
        have h := happrox ((f z).toReal + 2 - u) 1 (hgz ▸ EReal.coe_lt_top _) zero_lt_one
        rw [hI, EReal.coe_le_coe_iff] at h
        linarith
      | top =>
        have h := happrox 0 1 (hgz ▸ EReal.coe_lt_top _) zero_lt_one
        rw [hI] at h
        exact absurd (top_le_iff.1 h) (EReal.coe_ne_top _)
    rw [hbot]
    exact bot_le
  | coe b =>
    rw [← EReal.coe_toReal hz (hf_prop.ne_bot z), ← EReal.coe_sub]
    cases hI : I with
    | bot => exact bot_le
    | top =>
      have h := happrox (b - 1) 1 (by rw [hgz, EReal.coe_lt_coe_iff]; linarith) zero_lt_one
      rw [hI] at h
      exact absurd (top_le_iff.1 h) (EReal.coe_ne_top _)
    | coe u =>
      rw [EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have h := happrox (b - ε / 2) (ε / 2)
        (by rw [hgz, EReal.coe_lt_coe_iff]; linarith) (half_pos hε)
      rw [hI, EReal.coe_le_coe_iff] at h
      linarith

/-- A functional $f : X \to \overline{\mathbb{R}}$ has a *sharp minimum* at $\bar{x} \in X$ if
$f(\bar{x}) \le f(x)$ for all $x \in X$ and
$\inf_{x \neq \bar{x}} |\nabla f|(x) > 0$. -/
def IsSharpMinAt {X : Type*} [PseudoMetricSpace X] (f : X → EReal) (xBar : X) : Prop :=
  IsMinOn f Set.univ xBar ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : X, x ≠ xBar → ENNReal.ofReal ε ≤ localSlope f x

/-- Definitional unfolding of `IsSharpMinAt`. -/
theorem isSharpMinAt_def {X : Type*} [PseudoMetricSpace X] (f : X → EReal) (xBar : X) :
    IsSharpMinAt f xBar =
      (IsMinOn f Set.univ xBar ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ x : X, x ≠ xBar → ENNReal.ofReal ε ≤ localSlope f x) := rfl

/-- Logical equivalence characterizing `IsSharpMinAt`. -/
@[simp, grind =]
theorem isSharpMinAt_iff {X : Type*} [PseudoMetricSpace X] {f : X → EReal} {xBar : X} :
    IsSharpMinAt f xBar ↔
      IsMinOn f Set.univ xBar ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ x : X, x ≠ xBar → ENNReal.ofReal ε ≤ localSlope f x := Iff.rfl

/-- A sharp minimum at $\bar{x}$ is in particular a global minimum on $X$. -/
theorem IsSharpMinAt.isMinOn {X : Type*} [PseudoMetricSpace X] {f : X → EReal} {xBar : X}
    (h : IsSharpMinAt f xBar) : IsMinOn f Set.univ xBar := h.1

/-- For a proper functional, any sharp minimizer lies in $\mathrm{dom}(f)$. -/
theorem IsSharpMinAt.mem_effDom {X : Type*} [PseudoMetricSpace X] {f : X → EReal}
    (hf_prop : IsProperPotential f) {xBar : X} (h : IsSharpMinAt f xBar) :
    xBar ∈ effDom f := by
  obtain ⟨z₀, hz₀⟩ := hf_prop.exists_ne_top
  exact ne_top_of_le_ne_top hz₀ (h.isMinOn (Set.mem_univ z₀))

/-- For a proper functional, the local slope vanishes at a sharp minimizer. -/
theorem IsSharpMinAt.localSlope_eq_zero {X : Type*} [PseudoMetricSpace X] {f : X → EReal}
    (hf_prop : IsProperPotential f) {xBar : X} (h : IsSharpMinAt f xBar) :
    localSlope f xBar = 0 :=
  localSlope_eq_zero_of_isLocalMin (h.mem_effDom hf_prop) (h.isMinOn.isLocalMin univ_mem)

private lemma ereal_coe_mul_le_mul_loev {α : ℝ} (hα : 0 < α) {u v : EReal} (huv : u ≤ v) :
    (α : EReal) * u ≤ (α : EReal) * v := by
  cases u <;> cases v <;> simp_all [EReal.coe_mul_bot_of_pos, EReal.coe_mul_top_of_pos,
    ← EReal.coe_mul]

/-- Scaling a functional with a sharp minimum at $\bar{x}$ by $\alpha > 0$ preserves the sharp
minimum at $\bar{x}$. -/
theorem IsSharpMinAt.const_mul {X : Type*} [PseudoMetricSpace X] {f : X → EReal} {xBar : X}
    {α : ℝ} (h : IsSharpMinAt f xBar) (hα : 0 < α) :
    IsSharpMinAt (fun y ↦ (α : EReal) * f y) xBar := by
  refine ⟨fun y _ ↦ ereal_coe_mul_le_mul_loev hα (h.isMinOn (Set.mem_univ y)), ?_⟩
  obtain ⟨ε, hε, hsharp⟩ := h.2
  refine ⟨α * ε, mul_pos hα hε, fun x hx ↦ ?_⟩
  rw [localSlope_const_mul hα.le, ENNReal.ofReal_mul hα.le]
  exact mul_le_mul_of_nonneg_left (hsharp x hx) bot_le

private lemma tendsto_toReal_of_quad_bound {X : Type*} [PseudoMetricSpace X]
    {f g : X → EReal} {c M : ℝ} (hc : 0 < c)
    (hg_prop : IsProperPotential g) (hg_lsc : LowerSemicontinuous g)
    {x : ℕ → X} {xInf : X} (hx : Tendsto x atTop (𝓝 xInf))
    (hx_sdom : ∀ n, x n ∈ effDomSlope f) (hxInf_sdom : xInf ∈ effDomSlope f)
    (hg_ne_top : ∀ z ∈ effDomSlope f, g z ≠ ⊤)
    (hslope_le : ∀ n, (localSlope f (x n)).toReal ≤ M)
    (hquad : ∀ z ∈ effDomSlope f, ∀ y : X,
      g z ≤ g y + (((localSlope f z).toReal * dist y z +
        c * ((localSlope f z).toReal + 1) * dist y z ^ 2 : ℝ) : EReal)) :
    Tendsto (fun n ↦ (g (x n)).toReal) atTop (𝓝 (g xInf).toReal) := by
  have hxInf_gtop : g xInf ≠ ⊤ := hg_ne_top xInf hxInf_sdom
  have hx_gtop : ∀ n, g (x n) ≠ ⊤ := fun n ↦ hg_ne_top (x n) (hx_sdom n)
  rw [Metric.tendsto_atTop]
  intro η hη
  have hlt_xInf : (((g xInf).toReal - η : ℝ) : EReal) < g xInf := by
    conv_rhs => rw [← EReal.coe_toReal hxInf_gtop (hg_prop.ne_bot xInf)]
    exact EReal.coe_lt_coe_iff.2 (by linarith)
  have hlsc_ev : ∀ᶠ n in atTop, (((g xInf).toReal - η : ℝ) : EReal) < g (x n) :=
    hx (hg_lsc xInf _ hlt_xInf)
  have hquad_ev : ∀ᶠ n in atTop,
      M * dist xInf (x n) + c * (M + 1) * dist xInf (x n) ^ 2 < η := by
    have hcont : Continuous fun z : X ↦ M * dist xInf z + c * (M + 1) * dist xInf z ^ 2 := by
      fun_prop
    exact hx (hcont.continuousAt.eventually_lt continuousAt_const (by simpa using hη))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlsc_ev.and hquad_ev)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn
  rw [← EReal.coe_toReal (hx_gtop n) (hg_prop.ne_bot (x n)), EReal.coe_lt_coe_iff] at h1
  have hq := hquad (x n) (hx_sdom n) xInf
  rw [← EReal.coe_toReal (hx_gtop n) (hg_prop.ne_bot (x n)),
    ← EReal.coe_toReal hxInf_gtop (hg_prop.ne_bot xInf), ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hq
  have hr_nonneg : 0 ≤ (localSlope f (x n)).toReal := ENNReal.toReal_nonneg
  have hr_le : (localSlope f (x n)).toReal ≤ M := hslope_le n
  have hd_nonneg : 0 ≤ dist xInf (x n) := dist_nonneg
  have hmono : (localSlope f (x n)).toReal * dist xInf (x n) +
      c * ((localSlope f (x n)).toReal + 1) * dist xInf (x n) ^ 2 ≤
      M * dist xInf (x n) + c * (M + 1) * dist xInf (x n) ^ 2 := by
    have hlin : (localSlope f (x n)).toReal * dist xInf (x n) ≤ M * dist xInf (x n) :=
      mul_le_mul_of_nonneg_right hr_le hd_nonneg
    have hsq : c * ((localSlope f (x n)).toReal + 1) * dist xInf (x n) ^ 2 ≤
        c * (M + 1) * dist xInf (x n) ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) hc.le) (sq_nonneg _)
    linarith
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

/-- Strict slope comparison: let $f, g : X \to \overline{\mathbb{R}}$ be
proper and lower semicontinuous on a complete metric space, suppose $f$ is regularly sloped of
order~$2$ with coefficient $c > 0$ and has a sharp minimum at $\bar{x}$, and assume
$|\nabla g|(x) < |\nabla f|(x)$ for all $x \in \mathrm{dom}|\nabla f| \setminus \{\bar{x}\}$
together with the quadratic lower bound
$g(y) \ge g(x) - |\nabla f|(x)\, d(y, x) - c(|\nabla f|(x) + 1)\, d(y, x)^2$
for all $x \in \mathrm{dom}|\nabla f|$ and $y \in X$. Then
$f(x) - g(x) \ge f(\bar{x}) - g(\bar{x})$ for all $x \in \mathrm{dom}(f)$. -/
theorem strict_slope_determination {X : Type*} [MetricSpace X] [CompleteSpace X]
    {f g : X → EReal} {c : ℝ} {xBar : X}
    (hf_prop : IsProperPotential f) (hf_lsc : LowerSemicontinuous f)
    (hg_prop : IsProperPotential g) (hg_lsc : LowerSemicontinuous g)
    (hf_reg : IsRegularlySloped f c) (hf_sharp : IsSharpMinAt f xBar)
    (hlt : ∀ x ∈ effDomSlope f, x ≠ xBar → localSlope g x < localSlope f x)
    (hquad : ∀ x ∈ effDomSlope f, ∀ y : X,
      g x ≤ g y + (((localSlope f x).toReal * dist y x +
        c * ((localSlope f x).toReal + 1) * dist y x ^ 2 : ℝ) : EReal)) :
    ∀ x ∈ effDom f, f xBar - g xBar ≤ f x - g x := by
  classical
  have hxBar_dom : xBar ∈ effDom f := hf_sharp.mem_effDom hf_prop
  by_cases hgxBar_top : g xBar = ⊤
  · intro x _
    have hsub_bot : f xBar - g xBar = ⊥ := by simp [hgxBar_top]
    rw [hsub_bot]
    exact bot_le
  have hg_ne_top : ∀ z ∈ effDomSlope f, g z ≠ ⊤ := fun z hz ↦ by
    have hq := hquad z hz xBar
    have hrhs_top : g xBar + (((localSlope f z).toReal * dist xBar z +
        c * ((localSlope f z).toReal + 1) * dist xBar z ^ 2 : ℝ) : EReal) ≠ ⊤ :=
      EReal.add_ne_top hgxBar_top (EReal.coe_ne_top _)
    exact ne_top_of_le_ne_top hrhs_top hq
  have hiInf_le : f xBar - g xBar ≤ ⨅ x ∈ effDomSlope f, (f x - g x) := by
    refine le_iInf₂ fun x₀ hx₀_sdom ↦ ?_
    by_contra! hlt_goal
    have hx₀_dom : x₀ ∈ effDom f := effDomSlope_subset_effDom f hx₀_sdom
    have hx₀_gtop : g x₀ ≠ ⊤ := hg_ne_top x₀ hx₀_sdom
    have hx₀_ne : x₀ ≠ xBar := by rintro rfl; exact lt_irrefl _ hlt_goal
    have hlt_real : (f x₀).toReal - (g x₀).toReal < (f xBar).toReal - (g xBar).toReal := by
      rw [← EReal.coe_toReal hx₀_dom (hf_prop.ne_bot x₀),
        ← EReal.coe_toReal hx₀_gtop (hg_prop.ne_bot x₀),
        ← EReal.coe_toReal hxBar_dom (hf_prop.ne_bot xBar),
        ← EReal.coe_toReal hgxBar_top (hg_prop.ne_bot xBar),
        ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hlt_goal
      exact hlt_goal
    obtain ⟨ε₀, hε₀_pos, hsharp₀⟩ := hf_sharp.2
    set ε : ℝ := ε₀ / 2
    have hε_pos : 0 < ε := half_pos hε₀_pos
    have hc_pos : 0 < c := hf_reg.pos
    let S : X → Set X := fun x ↦
      if hx : x ∈ effDomSlope f ∧ x ≠ xBar then
        {y : X | y ∈ effDomSlope f ∧
          (f y).toReal - (g y).toReal < (f x).toReal - (g x).toReal ∧
          (f y).toReal < (f x).toReal - ε * dist y x ∧
          (localSlope f y).toReal <
            (localSlope f x).toReal + 2 * c * (2 + (localSlope f x).toReal) * dist y x}
      else ∅
    have hS_mem_iff : ∀ {x y : X}, x ∈ effDomSlope f → x ≠ xBar →
        (y ∈ S x ↔ y ∈ effDomSlope f ∧
          (f y).toReal - (g y).toReal < (f x).toReal - (g x).toReal ∧
          (f y).toReal < (f x).toReal - ε * dist y x ∧
          (localSlope f y).toReal <
            (localSlope f x).toReal + 2 * c * (2 + (localSlope f x).toReal) * dist y x) := by
      intro x y hx1 hx2
      dsimp only [S]
      rw [dite_eq_left_iff.2 fun h ↦ False.elim (h ⟨hx1, hx2⟩)]
      rfl
    have hS_nonempty : ∀ x ∈ effDomSlope f, x ≠ xBar → (S x).Nonempty := by
      intro x hx_sdom hx_ne
      have hpos : 0 < localSlope f x := (ENNReal.ofReal_pos.2 hε₀_pos).trans_le (hsharp₀ x hx_ne)
      have htop : localSlope f x ≠ ⊤ := hx_sdom
      set r : ℝ := (localSlope f x).toReal
      have hr_pos : 0 < r := ENNReal.toReal_pos hpos.ne' htop
      have hε_lt_r : ε < r := by
        have h1 : ε < ε₀ := half_lt_self hε₀_pos
        have h2 : ε₀ ≤ r := by
          simpa [r, ENNReal.toReal_ofReal hε₀_pos.le] using
            ENNReal.toReal_mono htop (hsharp₀ x hx_ne)
        linarith
      have hg_slope_lt : localSlope g x < localSlope f x := hlt x hx_sdom hx_ne
      have hg_sdom : x ∈ effDomSlope g := ne_top_of_lt hg_slope_lt
      have hg_dom : x ∈ effDom g := effDomSlope_subset_effDom g hg_sdom
      set q : ℝ := ((localSlope g x).toReal + r) / 2
      have hg_real_lt : (localSlope g x).toReal < r :=
        (ENNReal.toReal_lt_toReal hg_sdom htop).2 hg_slope_lt
      have hq_pos : 0 < q := half_pos (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hr_pos)
      have hq_lt_r : q < r := by dsimp only [q]; linarith
      have hg_lt_q : localSlope g x < ENNReal.ofReal q := by
        conv_lhs => rw [← ENNReal.ofReal_toReal hg_sdom]
        exact (ENNReal.ofReal_lt_ofReal_iff hq_pos).2 (by dsimp only [q]; linarith)
      rw [localSlope_of_ne_top hg_dom] at hg_lt_q
      have hg_ev : ∀ᶠ y in 𝓝[≠] x, (g x - g y).toENNReal / edist x y < ENNReal.ofReal q :=
        eventually_lt_of_limsup_lt hg_lt_q
      obtain ⟨u, hu_lim, hu_ne, hu_slope, hu_ord2⟩ :=
        regularlySloped_slope_realization hf_prop hf_lsc hf_reg hpos htop
      have hu_within : Tendsto u atTop (𝓝[≠] x) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim
          (Eventually.of_forall hu_ne)
      have hu_g : ∀ᶠ n in atTop,
          (g x - g (u n)).toENNReal / edist x (u n) < ENNReal.ofReal q := hu_within hg_ev
      have hu_f : ∀ᶠ n in atTop,
          max ε q < ((f x).toReal - (f (u n)).toReal) / dist x (u n) :=
        hu_slope (Ioi_mem_nhds (max_lt hε_lt_r hq_lt_r))
      have hu_n : ∀ᶠ n : ℕ in atTop, 1 / r < (n : ℝ) := by
        filter_upwards [eventually_gt_atTop (Nat.floor (1 / r) + 1)] with n hn
        have h1 : (1 / r : ℝ) < Nat.floor (1 / r) + 1 := Nat.lt_floor_add_one (1 / r)
        have h2 : ((Nat.floor (1 / r) + 1 : ℕ) : ℝ) < n := Nat.cast_lt.2 hn
        push_cast at h2
        linarith
      obtain ⟨n, hng, hnf, hnn⟩ := (hu_g.and (hu_f.and hu_n)).exists
      set y : X := u n
      obtain ⟨hy_sdom, hy_ord2⟩ := hu_ord2 n hnn
      have hy_gtop : g y ≠ ⊤ := hg_ne_top y hy_sdom
      have hd_pos : 0 < dist x y := dist_pos.2 (hu_ne n).symm
      have hf_div_eps : ε < ((f x).toReal - (f y).toReal) / dist x y :=
        (le_max_left ε q).trans_lt hnf
      have hf_div_q : q < ((f x).toReal - (f y).toReal) / dist x y :=
        (le_max_right ε q).trans_lt hnf
      have hf_sub_eps : (f y).toReal < (f x).toReal - ε * dist y x := by
        have h1 := (lt_div_iff₀ hd_pos).1 hf_div_eps
        rw [dist_comm x y] at h1
        linarith
      have hf_sub_q : q * dist x y < (f x).toReal - (f y).toReal :=
        (lt_div_iff₀ hd_pos).1 hf_div_q
      have hg_sub_q : (g x).toReal - (g y).toReal < q * dist x y := by
        rcases le_or_gt ((g x).toReal - (g y).toReal) 0 with hle0 | hpos0
        · exact hle0.trans_lt (mul_pos hq_pos hd_pos)
        · have hsub_eq : (g x - g y).toENNReal = ENNReal.ofReal ((g x).toReal - (g y).toReal) := by
            conv_lhs =>
              rw [← EReal.coe_toReal hg_dom (hg_prop.ne_bot x),
                ← EReal.coe_toReal hy_gtop (hg_prop.ne_bot y),
                ← EReal.coe_sub, EReal.real_coe_toENNReal]
          rw [hsub_eq, edist_dist, ← ENNReal.ofReal_div_of_pos hd_pos,
            ENNReal.ofReal_lt_ofReal_iff hq_pos] at hng
          exact (div_lt_iff₀ hd_pos).1 hng
      have hfg_sub : (f y).toReal - (g y).toReal < (f x).toReal - (g x).toReal := by linarith
      have hy_slope_lt : (localSlope f y).toReal <
          r + 2 * c * (2 + r) * dist y x := by
        rw [dist_comm y x, add_comm 2 r]
        linarith
      exact ⟨y, (hS_mem_iff hx_sdom hx_ne).2 ⟨hy_sdom, hfg_sub, hf_sub_eps, hy_slope_lt⟩⟩
    have hS_star : HasPropertyStar S := by
      refine ⟨fun x hx ↦ ?_, fun x xInf hx_orb hsum hx_lim y hy ↦ ?_⟩
      · by_cases hcond : x ∈ effDomSlope f ∧ x ≠ xBar
        · rw [hS_mem_iff hcond.1 hcond.2] at hx
          have hlt_self : (f x).toReal < (f x).toReal - ε * dist x x := hx.2.2.1
          simp only [dist_self, mul_zero, sub_zero] at hlt_self
          exact lt_irrefl _ hlt_self
        · dsimp only [S] at hx
          split_ifs at hx
          exact hx
      · have hxInf_cond : xInf ∈ effDomSlope f ∧ xInf ≠ xBar := by
          by_contra hnot
          dsimp only [S] at hy
          split_ifs at hy
          exact hy
        obtain ⟨hxInf_sdom, hxInf_ne⟩ := hxInf_cond
        rw [hS_mem_iff hxInf_sdom hxInf_ne] at hy
        obtain ⟨hy_sdom, hy_fg, hy_f, hy_slope⟩ := hy
        have hx_cond : ∀ n : ℕ, x n ∈ effDomSlope f ∧ x n ≠ xBar := fun n ↦ by
          by_contra hnot
          have hmem := hx_orb n
          dsimp only [S] at hmem
          split_ifs at hmem
          exact hmem
        have hx_sdom : ∀ n, x n ∈ effDomSlope f := fun n ↦ (hx_cond n).1
        have hx_ne : ∀ n, x n ≠ xBar := fun n ↦ (hx_cond n).2
        have hx_step : ∀ n : ℕ,
            (localSlope f (x (n + 1))).toReal - (localSlope f (x n)).toReal <
              2 * c * (2 + (localSlope f (x n)).toReal) * dist (x (n + 1)) (x n) := fun n ↦ by
          have hmem := (hS_mem_iff (hx_sdom n) (hx_ne n)).1 (hx_orb n)
          linarith [hmem.2.2.2]
        have hx_slope_pos : ∀ n : ℕ, 0 < (localSlope f (x n)).toReal := fun n ↦
          ENNReal.toReal_pos ((ENNReal.ofReal_pos.2 hε₀_pos).trans_le
            (hsharp₀ (x n) (hx_ne n))).ne' (hx_sdom n)
        obtain ⟨M, hM⟩ := bddAbove_of_gronwall_series
          (fun _ ↦ dist_nonneg) hx_slope_pos hsum hc_pos hx_step
        set M' : ℝ := max M 0
        have hM'_nonneg : 0 ≤ M' := le_max_right M 0
        have hM'_real : ∀ n : ℕ, (localSlope f (x n)).toReal ≤ M' :=
          fun n ↦ (hM ⟨n, rfl⟩).trans (le_max_left M 0)
        have hM'_enn : ∀ n : ℕ, localSlope f (x n) ≤ ENNReal.ofReal M' := fun n ↦ by
          conv_lhs => rw [← ENNReal.ofReal_toReal (hx_sdom n)]
          exact ENNReal.ofReal_le_ofReal (hM'_real n)
        obtain ⟨-, -, hf_lim⟩ :=
          hf_reg.tendsto_of_bddAbove_localSlope hf_prop hf_lsc hx_lim ⟨M', hM'_enn⟩
        have hg_lim : Tendsto (fun n ↦ (g (x n)).toReal) atTop (𝓝 (g xInf).toReal) :=
          tendsto_toReal_of_quad_bound hc_pos hg_prop hg_lsc hx_lim
            hx_sdom hxInf_sdom hg_ne_top hM'_real hquad
        have hev1 : ∀ᶠ n in atTop,
            (f y).toReal - (g y).toReal < (f (x n)).toReal - (g (x n)).toReal :=
          (hf_lim.sub hg_lim) (Ioi_mem_nhds hy_fg)
        have hev2 : ∀ᶠ n in atTop, (f y).toReal < (f (x n)).toReal - ε * dist y (x n) := by
          have hlim2 : Tendsto (fun n ↦ (f (x n)).toReal - ε * dist y (x n)) atTop
              (𝓝 ((f xInf).toReal - ε * dist y xInf)) :=
            hf_lim.sub (tendsto_const_nhds.mul (tendsto_const_nhds.dist hx_lim))
          exact hlim2 (Ioi_mem_nhds hy_f)
        have hev3 : ∀ᶠ n in atTop, (localSlope f y).toReal <
            (localSlope f (x n)).toReal + 2 * c * (2 + (localSlope f (x n)).toReal) *
              dist y (x n) := by
          set rInf : ℝ := (localSlope f xInf).toReal
          have hrInf_pos : 0 < rInf := ENNReal.toReal_pos
            ((ENNReal.ofReal_pos.2 hε₀_pos).trans_le (hsharp₀ xInf hxInf_ne)).ne' hxInf_sdom
          let φ : ℝ → ℝ := fun r ↦ r + 2 * c * (2 + r) * dist y xInf
          have hφ_cont : Continuous φ := by fun_prop
          obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
            Metric.mem_nhds_iff.1 (hφ_cont.continuousAt (Ioi_mem_nhds hy_slope))
          set r' : ℝ := max (rInf / 2) (rInf - δ / 2)
          have hr'_pos : 0 < r' := lt_of_lt_of_le (half_pos hrInf_pos) (le_max_left _ _)
          have hr'_lt : r' < rInf := max_lt (half_lt_self hrInf_pos) (by linarith)
          have hr'_dist : dist r' rInf < δ := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.2 hr'_lt), neg_sub]
            linarith [le_max_right (rInf / 2) (rInf - δ / 2)]
          have hy_lt_φ : (localSlope f y).toReal < r' + 2 * c * (2 + r') * dist y xInf :=
            hδ_sub hr'_dist
          have hr'_enn : ENNReal.ofReal r' < localSlope f xInf := by
            conv_rhs => rw [← ENNReal.ofReal_toReal hxInf_sdom]
            exact (ENNReal.ofReal_lt_ofReal_iff hrInf_pos).2 hr'_lt
          have hlsc_slope : LowerSemicontinuous (localSlope f) :=
            lowerSemicontinuous_localSlope_of_regularlySloped hf_prop hf_lsc hf_reg
          have hev_r' : ∀ᶠ n in atTop, r' < (localSlope f (x n)).toReal := by
            filter_upwards [hx_lim (hlsc_slope xInf (ENNReal.ofReal r') hr'_enn)] with n hn
            change ENNReal.ofReal r' < localSlope f (x n) at hn
            conv_rhs at hn => rw [← ENNReal.ofReal_toReal (hx_sdom n)]
            exact (ENNReal.ofReal_lt_ofReal_iff (hx_slope_pos n)).1 hn
          have hlim_d : Tendsto (fun n ↦ r' + 2 * c * (2 + r') * dist y (x n)) atTop
              (𝓝 (r' + 2 * c * (2 + r') * dist y xInf)) :=
            tendsto_const_nhds.add
              (tendsto_const_nhds.mul (tendsto_const_nhds.dist hx_lim))
          have hev_d : ∀ᶠ n in atTop,
              (localSlope f y).toReal < r' + 2 * c * (2 + r') * dist y (x n) :=
            hlim_d (Ioi_mem_nhds hy_lt_φ)
          filter_upwards [hev_r', hev_d] with n hnr hnd
          have hmono : r' + 2 * c * (2 + r') * dist y (x n) ≤
              (localSlope f (x n)).toReal + 2 * c * (2 + (localSlope f (x n)).toReal) *
                dist y (x n) := by
            have h1 : 2 * c * (2 + r') * dist y (x n) ≤
                2 * c * (2 + (localSlope f (x n)).toReal) * dist y (x n) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) dist_nonneg
            linarith
          exact hnd.trans_le hmono
        obtain ⟨N, hN⟩ := eventually_atTop.1 (hev1.and (hev2.and hev3))
        refine ⟨N, fun n hn ↦ ?_⟩
        obtain ⟨h1, h2, h3⟩ := hN n hn.le
        exact (hS_mem_iff (hx_sdom n) (hx_ne n)).2 ⟨hy_sdom, h1, h2, h3⟩
    rcases long_orbit_empty_value hS_star x₀ with hEnd | ⟨x, hx0, hx_orb, hnot_sum⟩
    · rcases hEnd with ⟨n, xf, hxf0, hfin, hn_empty⟩ |
          ⟨x, xInf, hx0, hx_orb, hsum, hx_lim, hxInf_empty⟩
      · have hind : ∀ k : ℕ, (hk : k ≤ n) →
            xf ⟨k, Nat.lt_succ_of_le hk⟩ ∈ effDomSlope f ∧
            (f (xf ⟨k, Nat.lt_succ_of_le hk⟩)).toReal -
              (g (xf ⟨k, Nat.lt_succ_of_le hk⟩)).toReal <
              (f xBar).toReal - (g xBar).toReal := by
          intro k
          induction k with
          | zero =>
            intro hk
            have h0_eq : (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) = 0 := rfl
            rw [h0_eq, hxf0]
            exact ⟨hx₀_sdom, hlt_real⟩
          | succ k ih =>
            intro hk
            obtain ⟨hk_sdom, hk_lt⟩ := ih (Nat.le_of_succ_le hk)
            have hk_ne : xf ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ ≠ xBar := by
              rintro heq
              rw [heq] at hk_lt
              exact lt_irrefl _ hk_lt
            have hstep_mem := hfin ⟨k, hk⟩
            have hcast_eq : (⟨k, hk⟩ : Fin n).castSucc =
                ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ := rfl
            have hsucc_eq : (⟨k, hk⟩ : Fin n).succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
            rw [hcast_eq, hsucc_eq] at hstep_mem
            rw [hS_mem_iff hk_sdom hk_ne] at hstep_mem
            exact ⟨hstep_mem.1, hstep_mem.2.1.trans hk_lt⟩
        obtain ⟨hlast_sdom, hlast_lt⟩ := hind n le_rfl
        have hlast_eq : (⟨n, Nat.lt_succ_of_le le_rfl⟩ : Fin (n + 1)) = Fin.last n := rfl
        rw [hlast_eq] at hlast_sdom hlast_lt
        have hlast_ne : xf (Fin.last n) ≠ xBar := by
          rintro heq
          rw [heq] at hlast_lt
          exact lt_irrefl _ hlast_lt
        obtain ⟨y, hy⟩ := hS_nonempty (xf (Fin.last n)) hlast_sdom hlast_ne
        rw [hn_empty] at hy
        exact hy
      · have hx_cond : ∀ n : ℕ, x n ∈ effDomSlope f ∧ x n ≠ xBar := fun n ↦ by
          by_contra hnot
          have hmem := hx_orb n
          dsimp only [S] at hmem
          split_ifs at hmem
          exact hmem
        have hx_sdom : ∀ n, x n ∈ effDomSlope f := fun n ↦ (hx_cond n).1
        have hx_ne : ∀ n, x n ≠ xBar := fun n ↦ (hx_cond n).2
        have hx_fg_dec : ∀ n : ℕ,
            (f (x (n + 1))).toReal - (g (x (n + 1))).toReal ≤
              (f (x n)).toReal - (g (x n)).toReal := fun n ↦
          ((hS_mem_iff (hx_sdom n) (hx_ne n)).1 (hx_orb n)).2.1.le
        have hx_fg_le0 : ∀ n : ℕ,
            (f (x n)).toReal - (g (x n)).toReal ≤ (f x₀).toReal - (g x₀).toReal := fun n ↦ by
          induction n with
          | zero => rw [hx0]
          | succ n ih => exact (hx_fg_dec n).trans ih
        have hx_step : ∀ n : ℕ,
            (localSlope f (x (n + 1))).toReal - (localSlope f (x n)).toReal <
              2 * c * (2 + (localSlope f (x n)).toReal) * dist (x (n + 1)) (x n) := fun n ↦ by
          have hmem := (hS_mem_iff (hx_sdom n) (hx_ne n)).1 (hx_orb n)
          linarith [hmem.2.2.2]
        have hx_slope_pos : ∀ n : ℕ, 0 < (localSlope f (x n)).toReal := fun n ↦
          ENNReal.toReal_pos ((ENNReal.ofReal_pos.2 hε₀_pos).trans_le
            (hsharp₀ (x n) (hx_ne n))).ne' (hx_sdom n)
        obtain ⟨M, hM⟩ := bddAbove_of_gronwall_series
          (fun _ ↦ dist_nonneg) hx_slope_pos hsum hc_pos hx_step
        set M' : ℝ := max M 0
        have hM'_real : ∀ n : ℕ, (localSlope f (x n)).toReal ≤ M' :=
          fun n ↦ (hM ⟨n, rfl⟩).trans (le_max_left M 0)
        have hM'_enn : ∀ n : ℕ, localSlope f (x n) ≤ ENNReal.ofReal M' := fun n ↦ by
          conv_lhs => rw [← ENNReal.ofReal_toReal (hx_sdom n)]
          exact ENNReal.ofReal_le_ofReal (hM'_real n)
        obtain ⟨-, -, hf_lim⟩ :=
          hf_reg.tendsto_of_bddAbove_localSlope hf_prop hf_lsc hx_lim ⟨M', hM'_enn⟩
        have hxInf_sdom : xInf ∈ effDomSlope f := by
          have hlsc_slope := lowerSemicontinuous_localSlope_of_regularlySloped hf_prop hf_lsc hf_reg
          have hle_lim : localSlope f xInf ≤ ENNReal.ofReal M' := by
            by_contra! hgt
            have hev_lim : ∀ᶠ n in atTop, ENNReal.ofReal M' < localSlope f (x n) :=
              hx_lim (hlsc_slope xInf (ENNReal.ofReal M') hgt)
            obtain ⟨n, hn⟩ := hev_lim.exists
            exact absurd (hn.trans_le (hM'_enn n)) (lt_irrefl _)
          exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_lim
        have hg_lim : Tendsto (fun n ↦ (g (x n)).toReal) atTop (𝓝 (g xInf).toReal) :=
          tendsto_toReal_of_quad_bound hc_pos hg_prop hg_lsc hx_lim
            hx_sdom hxInf_sdom hg_ne_top hM'_real hquad
        have hlim_le0 : (f xInf).toReal - (g xInf).toReal ≤ (f x₀).toReal - (g x₀).toReal :=
          le_of_tendsto (hf_lim.sub hg_lim) (Eventually.of_forall hx_fg_le0)
        have hxInf_ne : xInf ≠ xBar := by
          rintro rfl
          linarith
        obtain ⟨y, hy⟩ := hS_nonempty xInf hxInf_sdom hxInf_ne
        rw [hxInf_empty] at hy
        exact hy
    · apply hnot_sum
      have hx_cond : ∀ n : ℕ, x n ∈ effDomSlope f ∧ x n ≠ xBar := fun n ↦ by
        by_contra hnot
        have hmem := hx_orb n
        dsimp only [S] at hmem
        split_ifs at hmem
        exact hmem
      have hx_sdom : ∀ n, x n ∈ effDomSlope f := fun n ↦ (hx_cond n).1
      have hx_ne : ∀ n, x n ≠ xBar := fun n ↦ (hx_cond n).2
      refine summable_of_sum_range_le (fun _ ↦ dist_nonneg)
        (c := ((f x₀).toReal - (f xBar).toReal) / ε) fun n ↦ ?_
      have hterm : ∀ i : ℕ,
          dist (x (i + 1)) (x i) ≤ ((f (x i)).toReal - (f (x (i + 1))).toReal) / ε := fun i ↦ by
        have hmem := ((hS_mem_iff (hx_sdom i) (hx_ne i)).1 (hx_orb i)).2.2.1
        rw [le_div_iff₀ hε_pos]
        linarith
      have hsum_le : ∑ i ∈ Finset.range n, dist (x (i + 1)) (x i) ≤
          ∑ i ∈ Finset.range n, ((f (x i)).toReal - (f (x (i + 1))).toReal) / ε :=
        Finset.sum_le_sum fun i _ ↦ hterm i
      rw [← Finset.sum_div, Finset.sum_range_sub' (fun i ↦ (f (x i)).toReal) n, hx0] at hsum_le
      have hmin_n : (f xBar).toReal ≤ (f (x n)).toReal := by
        have hmin : f xBar ≤ f (x n) := hf_sharp.isMinOn (Set.mem_univ (x n))
        have hxn_dom : x n ∈ effDom f := effDomSlope_subset_effDom f (hx_sdom n)
        rw [← EReal.coe_toReal hxBar_dom (hf_prop.ne_bot xBar),
          ← EReal.coe_toReal hxn_dom (hf_prop.ne_bot (x n)), EReal.coe_le_coe_iff] at hmin
        exact hmin
      exact hsum_le.trans (div_le_div_of_nonneg_right (by linarith) hε_pos.le)
  rw [← iInf_sub_effDom_eq hf_prop hf_lsc hg_lsc] at hiInf_le
  exact fun x hx ↦ hiInf_le.trans (iInf₂_le x hx)

private lemma isProperPotential_sub_coe_loev {X : Type*} {f : X → EReal}
    (hf : IsProperPotential f) (a : ℝ) : IsProperPotential (fun y ↦ f y - (a : EReal)) := by
  refine ⟨fun y ↦ ?_, ?_⟩
  · dsimp only
    cases hy : f y with
    | bot => exact absurd hy (hf.ne_bot y)
    | coe u => rw [← EReal.coe_sub]; exact EReal.coe_ne_bot _
    | top => simp
  · obtain ⟨z₀, hz₀⟩ := hf.exists_ne_top
    refine ⟨z₀, ?_⟩
    dsimp only
    rw [← EReal.coe_toReal hz₀ (hf.ne_bot z₀), ← EReal.coe_sub]
    exact EReal.coe_ne_top _

private lemma lowerSemicontinuous_sub_coe_loev {X : Type*} [TopologicalSpace X] {f : X → EReal}
    (hf : LowerSemicontinuous f) (a : ℝ) :
    LowerSemicontinuous (fun y ↦ f y - (a : EReal)) := by
  intro x t ht
  have heq : ∀ y : X, t < f y - (a : EReal) ↔ t + (a : EReal) < f y := fun y ↦ by
    cases t <;> cases hy : f y <;> simp [← EReal.coe_add, ← EReal.coe_sub, lt_sub_iff_add_lt]
  simp_rw [heq]
  exact hf x (t + (a : EReal)) ((heq x).1 ht)

private lemma isProperPotential_const_mul_loev {X : Type*} {f : X → EReal}
    (hf : IsProperPotential f) {α : ℝ} (hα : 0 < α) :
    IsProperPotential (fun y ↦ (α : EReal) * f y) := by
  refine ⟨fun y ↦ ?_, ?_⟩
  · dsimp only
    cases hy : f y with
    | bot => exact absurd hy (hf.ne_bot y)
    | coe u => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
    | top => rw [EReal.coe_mul_top_of_pos hα]; exact top_ne_bot
  · obtain ⟨z₀, hz₀⟩ := hf.exists_ne_top
    refine ⟨z₀, ?_⟩
    dsimp only
    rw [← EReal.coe_toReal hz₀ (hf.ne_bot z₀), ← EReal.coe_mul]
    exact EReal.coe_ne_top _

private lemma lowerSemicontinuous_const_mul_loev {X : Type*} [TopologicalSpace X] {f : X → EReal}
    (hf : LowerSemicontinuous f) {α : ℝ} (hα : 0 < α) :
    LowerSemicontinuous (fun y ↦ (α : EReal) * f y) := by
  intro x t ht
  have hiff : ∀ y : X, t < (α : EReal) * f y ↔
      (if t = ⊤ then ⊤ else if t = ⊥ then ⊥ else ((t.toReal / α : ℝ) : EReal)) < f y := by
    intro y
    cases t with
    | bot =>
      simp only [↓reduceIte, bot_lt_iff_ne_bot]
      cases hy : f y <;>
        simp [EReal.coe_mul_bot_of_pos hα, EReal.coe_mul_top_of_pos hα, ← EReal.coe_mul]
    | top => simp
    | coe u =>
      simp only [EReal.coe_ne_top, ↓reduceIte, EReal.coe_ne_bot, EReal.toReal_coe]
      cases hy : f y with
      | bot => simp [EReal.coe_mul_bot_of_pos hα]
      | top => simp [EReal.coe_mul_top_of_pos hα]
      | coe v =>
        rw [← EReal.coe_mul, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff, div_lt_iff₀ hα, mul_comm]
  simp_rw [hiff]
  exact hf x _ ((hiff x).1 ht)

/-- Weak slope comparison: let $f, g : X \to \overline{\mathbb{R}}$ be
proper and lower semicontinuous on a complete metric space, suppose $f$ is regularly sloped of
order~$2$ with coefficient $c > 0$ and has a sharp minimum at $\bar{x}$, and assume
$|\nabla g|(x) \le |\nabla f|(x)$ for all $x \in X$ together with the quadratic lower bound
$g(y) \ge g(x) - |\nabla f|(x)\, d(y, x) - c(|\nabla f|(x) + 1)\, d(y, x)^2$
for all $x \in \mathrm{dom}|\nabla f|$ and $y \in X$. Then
$f(x) \ge (f(\bar{x}) - g(\bar{x})) + g(x)$ for all $x \in X$. -/
theorem weak_slope_determination {X : Type*} [MetricSpace X] [CompleteSpace X]
    {f g : X → EReal} {c : ℝ} {xBar : X}
    (hf_prop : IsProperPotential f) (hf_lsc : LowerSemicontinuous f)
    (hg_prop : IsProperPotential g) (hg_lsc : LowerSemicontinuous g)
    (hf_reg : IsRegularlySloped f c) (hf_sharp : IsSharpMinAt f xBar)
    (hle : ∀ x : X, localSlope g x ≤ localSlope f x)
    (hquad : ∀ x ∈ effDomSlope f, ∀ y : X,
      g x ≤ g y + (((localSlope f x).toReal * dist y x +
        c * ((localSlope f x).toReal + 1) * dist y x ^ 2 : ℝ) : EReal)) :
    ∀ x : X, (f xBar - g xBar) + g x ≤ f x := by
  have hxBar_fdom : xBar ∈ effDom f := hf_sharp.mem_effDom hf_prop
  have hf_slope0 : localSlope f xBar = 0 := hf_sharp.localSlope_eq_zero hf_prop
  have hg_slope0 : localSlope g xBar = 0 := nonpos_iff_eq_zero.1 ((hle xBar).trans_eq hf_slope0)
  have hxBar_gdom : xBar ∈ effDom g := fun htop ↦ by
    simp [localSlope_of_eq_top htop] at hg_slope0
  set a : ℝ := (f xBar).toReal
  set b : ℝ := (g xBar).toReal
  have hfxBar : f xBar = (a : EReal) := (EReal.coe_toReal hxBar_fdom (hf_prop.ne_bot xBar)).symm
  have hgxBar : g xBar = (b : EReal) := (EReal.coe_toReal hxBar_gdom (hg_prop.ne_bot xBar)).symm
  have hsub_eq : f xBar - g xBar = ((a - b : ℝ) : EReal) := by
    rw [hfxBar, hgxBar, ← EReal.coe_sub]
  let f₀ : X → EReal := fun y ↦ f y - (a : EReal)
  let g₀ : X → EReal := fun y ↦ g y - (b : EReal)
  have hf₀_xBar : f₀ xBar = 0 := by simp [f₀, hfxBar]
  have hg₀_xBar : g₀ xBar = 0 := by simp [g₀, hgxBar]
  have hf₀_prop : IsProperPotential f₀ := isProperPotential_sub_coe_loev hf_prop a
  have hg₀_prop : IsProperPotential g₀ := isProperPotential_sub_coe_loev hg_prop b
  have hf₀_lsc : LowerSemicontinuous f₀ := lowerSemicontinuous_sub_coe_loev hf_lsc a
  have hg₀_lsc : LowerSemicontinuous g₀ := lowerSemicontinuous_sub_coe_loev hg_lsc b
  have hf₀_slope : ∀ y, localSlope f₀ y = localSlope f y :=
    fun y ↦ localSlope_sub_real_const f a y
  have hg₀_slope : ∀ y, localSlope g₀ y = localSlope g y :=
    fun y ↦ localSlope_sub_real_const g b y
  have hf₀_reg : IsRegularlySloped f₀ c := by
    refine ⟨hf_reg.pos, fun y hy z ↦ ?_⟩
    rw [mem_effDomSlope_iff, hf₀_slope] at hy
    rw [hf₀_slope]
    have hbase := hf_reg.2 y hy z
    cases hfy : f y <;> cases hfz : f z <;> simp_all [f₀, ← EReal.coe_add, ← EReal.coe_sub]
    linarith
  have hf₀_sharp : IsSharpMinAt f₀ xBar := by
    refine ⟨fun y _ ↦ ?_, ?_⟩
    · have hmin := hf_sharp.isMinOn (Set.mem_univ y)
      cases hfy : f y <;> simp_all [f₀, ← EReal.coe_sub]
    · obtain ⟨ε, hε, hsharp⟩ := hf_sharp.2
      exact ⟨ε, hε, fun y hy ↦ (hf₀_slope y).symm ▸ hsharp y hy⟩
  have hg₀_quad : ∀ y ∈ effDomSlope f₀, ∀ z : X,
      g₀ y ≤ g₀ z + (((localSlope f₀ y).toReal * dist z y +
        c * ((localSlope f₀ y).toReal + 1) * dist z y ^ 2 : ℝ) : EReal) := by
    intro y hy z
    rw [mem_effDomSlope_iff, hf₀_slope] at hy
    rw [hf₀_slope]
    have hbase := hquad y hy z
    cases hgy : g y <;> cases hgz : g z <;> simp_all [g₀, ← EReal.coe_add, ← EReal.coe_sub]
    linarith
  intro x
  rcases eq_or_ne (f x) ⊤ with hx_top | hx_dom
  · rw [hx_top]
    exact le_top
  have hx₀_dom : x ∈ effDom f₀ := by
    dsimp only [f₀]
    rw [mem_effDom_iff, ← EReal.coe_toReal hx_dom (hf_prop.ne_bot x)]
    simp [← EReal.coe_sub]
  have hf₀_nonneg : 0 ≤ (f₀ x).toReal := by
    have hmin : f₀ xBar ≤ f₀ x := hf₀_sharp.isMinOn (Set.mem_univ x)
    rw [hf₀_xBar, ← EReal.coe_toReal hx₀_dom (hf₀_prop.ne_bot x), EReal.coe_nonneg] at hmin
    exact hmin
  have hle_delta : ∀ δ : ℝ, 0 < δ →
      (0 : EReal) ≤ ((1 + δ : ℝ) : EReal) * f₀ x - g₀ x := by
    intro δ hδ
    have h1δ_pos : 0 < 1 + δ := by linarith
    have h1δ_ge : 1 ≤ 1 + δ := by linarith
    let fδ : X → EReal := fun y ↦ ((1 + δ : ℝ) : EReal) * f₀ y
    have hfδ_prop : IsProperPotential fδ := isProperPotential_const_mul_loev hf₀_prop h1δ_pos
    have hfδ_lsc : LowerSemicontinuous fδ := lowerSemicontinuous_const_mul_loev hf₀_lsc h1δ_pos
    have hfδ_reg : IsRegularlySloped fδ ((1 + δ) * c) := hf₀_reg.const_mul h1δ_ge
    have hfδ_sharp : IsSharpMinAt fδ xBar := hf₀_sharp.const_mul h1δ_pos
    have hlt_δ : ∀ y ∈ effDomSlope fδ, y ≠ xBar → localSlope g₀ y < localSlope fδ y := by
      intro y hy hy_ne
      rw [mem_effDomSlope_iff, localSlope_const_mul h1δ_pos.le] at hy
      have hy_f₀ : y ∈ effDomSlope f₀ := fun htop ↦
        hy (by rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 h1δ_pos).ne'])
      obtain ⟨ε, hε, hsharp⟩ := hf₀_sharp.2
      have hy_pos : 0 < localSlope f₀ y := (ENNReal.ofReal_pos.2 hε).trans_le (hsharp y hy_ne)
      have h1_lt : (1 : ℝ≥0∞) < ENNReal.ofReal (1 + δ) := by
        rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff h1δ_pos]
        exact lt_add_of_pos_right 1 hδ
      calc localSlope g₀ y = localSlope g y := hg₀_slope y
        _ ≤ localSlope f y := hle y
        _ = localSlope f₀ y := (hf₀_slope y).symm
        _ = 1 * localSlope f₀ y := (one_mul _).symm
        _ < ENNReal.ofReal (1 + δ) * localSlope f₀ y :=
            ENNReal.mul_lt_mul_left hy_pos.ne' hy_f₀ h1_lt
        _ = localSlope fδ y := (localSlope_const_mul h1δ_pos.le f₀ y).symm
    have hquad_δ : ∀ y ∈ effDomSlope fδ, ∀ z : X,
        g₀ y ≤ g₀ z + (((localSlope fδ y).toReal * dist z y +
          ((1 + δ) * c) * ((localSlope fδ y).toReal + 1) * dist z y ^ 2 : ℝ) : EReal) := by
      intro y hy z
      rw [mem_effDomSlope_iff, localSlope_const_mul h1δ_pos.le] at hy
      have hy_f₀ : y ∈ effDomSlope f₀ := fun htop ↦
        hy (by rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 h1δ_pos).ne'])
      have hslope_eq : (localSlope fδ y).toReal = (1 + δ) * (localSlope f₀ y).toReal := by
        rw [localSlope_const_mul h1δ_pos.le, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal h1δ_pos.le]
      rw [hslope_eq]
      refine (hg₀_quad y hy_f₀ z).trans (add_le_add le_rfl (EReal.coe_le_coe_iff.2 ?_))
      set r : ℝ := (localSlope f₀ y).toReal
      have hr : 0 ≤ r := ENNReal.toReal_nonneg
      have hc : 0 < c := hf_reg.pos
      have h1 : r ≤ (1 + δ) * r := le_mul_of_one_le_left hr h1δ_ge
      have h2 : c * (r + 1) ≤ (1 + δ) * c * ((1 + δ) * r + 1) := by
        have h2a : c * (r + 1) ≤ (1 + δ) * c * (r + 1) :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hc.le h1δ_ge) (by positivity)
        have h2b : (1 + δ) * c * (r + 1) ≤ (1 + δ) * c * ((1 + δ) * r + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        exact h2a.trans h2b
      gcongr
    have hx_fδ : x ∈ effDom fδ := by
      change ((1 + δ : ℝ) : EReal) * f₀ x ≠ ⊤
      rw [← EReal.coe_toReal hx₀_dom (hf₀_prop.ne_bot x), ← EReal.coe_mul]
      exact EReal.coe_ne_top _
    have hres := strict_slope_determination hfδ_prop hfδ_lsc hg₀_prop hg₀_lsc
      hfδ_reg hfδ_sharp hlt_δ hquad_δ x hx_fδ
    change ((1 + δ : ℝ) : EReal) * f₀ xBar - g₀ xBar ≤
      ((1 + δ : ℝ) : EReal) * f₀ x - g₀ x at hres
    rw [hf₀_xBar, hg₀_xBar, mul_zero, sub_zero] at hres
    exact hres
  rw [hsub_eq]
  cases hg₀x : g₀ x with
  | bot =>
    have hgx_bot : g x = ⊥ := by
      cases hgx : g x with
      | bot => rfl
      | coe v => simp [g₀, hgx, ← EReal.coe_sub] at hg₀x
      | top => simp [g₀, hgx] at hg₀x
    rw [hgx_bot, EReal.add_bot]
    exact bot_le
  | top =>
    have h1 := hle_delta 1 zero_lt_one
    rw [hg₀x, ← EReal.coe_toReal hx₀_dom (hf₀_prop.ne_bot x)] at h1
    simp at h1
  | coe u =>
    have hu_le : u ≤ (f₀ x).toReal := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      set δ : ℝ := ε / ((f₀ x).toReal + 1)
      have hδ_pos : 0 < δ := div_pos hε (by linarith)
      have hδ_ineq := hle_delta δ hδ_pos
      rw [hg₀x, ← EReal.coe_toReal hx₀_dom (hf₀_prop.ne_bot x), ← EReal.coe_mul,
        ← EReal.coe_sub, EReal.coe_nonneg] at hδ_ineq
      have hprod : δ * (f₀ x).toReal ≤ ε := by
        calc δ * (f₀ x).toReal = ε * ((f₀ x).toReal / ((f₀ x).toReal + 1)) := by
              dsimp only [δ]; ring
          _ ≤ ε * 1 := mul_le_mul_of_nonneg_left
              ((div_le_one (by linarith)).2 (by linarith)) hε.le
          _ = ε := mul_one ε
      linarith
    have hgx_ne_top : g x ≠ ⊤ := by
      intro htop
      simp [g₀, htop] at hg₀x
    have hgx_eq : g x = ((b + u : ℝ) : EReal) := by
      rw [← EReal.coe_toReal hgx_ne_top (hg_prop.ne_bot x)]
      have hsub : (g x).toReal - b = u := by
        dsimp only [g₀] at hg₀x
        rw [← EReal.coe_toReal hgx_ne_top (hg_prop.ne_bot x), ← EReal.coe_sub,
          EReal.coe_eq_coe_iff] at hg₀x
        exact hg₀x
      rw [show (g x).toReal = b + u by linarith]
    have hfx_eq : (f₀ x).toReal = (f x).toReal - a := by
      change (f x - (a : EReal)).toReal = (f x).toReal - a
      rw [← EReal.coe_toReal hx_dom (hf_prop.ne_bot x), ← EReal.coe_sub,
        EReal.toReal_coe, EReal.toReal_coe]
    rw [hgx_eq, ← EReal.coe_toReal hx_dom (hf_prop.ne_bot x), ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    linarith

/-! ### Concrete `[Nontrivial]` Witnesses for `HasPropertyStar` and `IsSharpMinAt` -/

/-- On any nontrivial pseudometric space, there exists a non-constant set-valued map
$S : X \rightrightarrows X$ satisfying property $(\ast)$. -/
theorem exists_nontrivial_hasPropertyStar (X : Type*) [PseudoMetricSpace X] [Nontrivial X] :
    ∃ (S : X → Set X) (a b : X), a ≠ b ∧ S a ≠ S b ∧ HasPropertyStar S := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  refine ⟨fun x ↦ if x = a then {b} else ∅, a, b, hab, ?_, ?_, ?_⟩
  · intro heq
    dsimp only at heq
    have hb : b ∈ (if a = a then ({b} : Set X) else ∅) := by simp
    rw [heq, ite_eq_right_iff.2 fun h ↦ False.elim (hab.symm h)] at hb
    exact hb
  · intro x hx
    dsimp only at hx
    split_ifs at hx with hxa
    · exact hab (hxa ▸ hx)
    · exact hx
  · intro x _ hx_orb _ _ y _
    exfalso
    have hx1 := hx_orb 0
    have hx2 := hx_orb 1
    dsimp only at hx1 hx2
    split_ifs at hx1
    · rw [hx1, ite_eq_right_iff.2 fun h ↦ False.elim (hab.symm h)] at hx2
      exact hx2
    · exact hx1

/-- On any nontrivial pseudometric space, there exists a non-constant set-valued map
$S : X \rightrightarrows X$ failing property $(\ast)$. -/
theorem exists_nontrivial_not_hasPropertyStar (X : Type*) [PseudoMetricSpace X] [Nontrivial X] :
    ∃ (S : X → Set X) (a b : X), a ≠ b ∧ S a ≠ S b ∧ ¬ HasPropertyStar S := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  refine ⟨fun x ↦ {x}, a, b, hab, ?_, fun hstar ↦ hstar.1 a (Set.mem_singleton a)⟩
  intro heq
  dsimp only at heq
  have ha : a ∈ ({a} : Set X) := Set.mem_singleton a
  rw [heq, Set.mem_singleton_iff] at ha
  exact hab ha

/-- On any nontrivial real normed space, $x \mapsto \|x\|$ provides a non-constant, proper,
lower semicontinuous functional attaining a sharp minimum at $0$. -/
theorem exists_nontrivial_isSharpMinAt (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (f : E → EReal) (xBar a b : E),
      a ≠ b ∧ f a ≠ f b ∧ IsProperPotential f ∧ LowerSemicontinuous f ∧
        IsSharpMinAt f xBar := by
  obtain ⟨b, hb⟩ := exists_ne (0 : E)
  refine ⟨fun x : E ↦ (‖x‖ : EReal), 0, 0, b, hb.symm, fun h ↦ ?_,
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    (continuous_coe_real_ereal.comp continuous_norm).lowerSemicontinuous, ?_⟩
  · dsimp only at h
    rw [norm_zero, EReal.coe_zero, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at h
    exact hb (norm_eq_zero.1 h.symm)
  · refine ⟨fun x _ ↦ EReal.coe_le_coe_iff.2 (by simp [norm_nonneg]),
      1, zero_lt_one, fun x hx ↦ ?_⟩
    rw [localSlope_of_ne_top (f := fun z : E ↦ (‖z‖ : EReal)) (EReal.coe_ne_top _),
      ENNReal.ofReal_one]
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hmap : Tendsto (fun t : ℝ ↦ (1 - t) • x) (𝓝[>] 0) (𝓝[≠] x) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_nhdsWithin_of_tendsto_nhds
          (Continuous.tendsto' (by fun_prop) 0 x (by simp)))
        (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
      rw [sub_smul, one_smul, Set.mem_compl_iff, Set.mem_singleton_iff, sub_eq_self]
      exact smul_ne_zero ht.ne' hx
    have hle : ∀ᶠ t : ℝ in 𝓝[>] 0,
        (1 : ℝ≥0∞) ≤
          (((‖x‖ : EReal) - (‖(1 - t) • x‖ : EReal)).toENNReal /
            edist x ((1 - t) • x)) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
      have h1t : 0 < 1 - t := sub_pos.2 ht1
      have hnorm : ‖(1 - t) • x‖ = (1 - t) * ‖x‖ := by
        rw [norm_smul, Real.norm_of_nonneg h1t.le]
      have hed : edist x ((1 - t) • x) = ENNReal.ofReal (t * ‖x‖) := by
        rw [edist_dist, dist_eq_norm,
          show x - (1 - t) • x = t • x by module, norm_smul, Real.norm_of_nonneg ht0.le]
      rw [← EReal.coe_sub, hnorm, show ‖x‖ - (1 - t) * ‖x‖ = t * ‖x‖ by ring,
        EReal.real_coe_toENNReal, hed,
        ENNReal.div_self (ENNReal.ofReal_pos.2 (mul_pos ht0 hx_pos)).ne'
          ENNReal.ofReal_ne_top]
    have hconst : (1 : ℝ≥0∞) = limsup (fun _ : ℝ ↦ (1 : ℝ≥0∞)) (𝓝[>] 0) :=
      (Filter.limsup_const _).symm
    rw [hconst]
    exact (limsup_le_limsup hle).trans
      ((limsup_comp (fun z ↦ (((‖x‖ : EReal) - (‖z‖ : EReal)).toENNReal / edist x z))
        (fun t : ℝ ↦ (1 - t) • x) (𝓝[>] 0)).trans_le (limsup_le_limsup_of_le hmap))

/-- On any nontrivial real normed space, $x \mapsto \|x\|^2$ provides a non-constant, proper,
lower semicontinuous functional failing to have a sharp minimum at any point. -/
theorem exists_nontrivial_not_isSharpMinAt (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (f : E → EReal) (a b : E),
      a ≠ b ∧ f a ≠ f b ∧ IsProperPotential f ∧ LowerSemicontinuous f ∧
        ∀ xBar : E, ¬ IsSharpMinAt f xBar := by
  obtain ⟨b, hb⟩ := exists_ne (0 : E)
  refine ⟨fun x : E ↦ (‖x‖ ^ 2 : EReal), 0, b, hb.symm, fun h ↦ ?_,
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    (continuous_coe_real_ereal.comp (continuous_norm.pow 2)).lowerSemicontinuous, ?_⟩
  · dsimp only at h
    rw [norm_zero, ← EReal.coe_pow, ← EReal.coe_pow, EReal.coe_eq_coe_iff,
      zero_pow two_ne_zero] at h
    exact hb (norm_eq_zero.1 (sq_eq_zero_iff.1 h.symm))
  · intro xBar ⟨hmin, ε, hε, hsharp⟩
    by_cases hxBar : xBar = 0
    · subst hxBar
      set t : ℝ := ε / 4
      have ht_pos : 0 < t := by positivity
      set x : E := (t / ‖b‖) • b
      have hb_pos : 0 < ‖b‖ := norm_pos_iff.2 hb
      have hx_norm : ‖x‖ = t := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg ht_pos.le hb_pos.le),
          div_mul_cancel₀ _ hb_pos.ne']
      have hx_ne : x ≠ 0 := by
        intro hx0
        rw [hx0, norm_zero] at hx_norm
        linarith
      have hslope_le : localSlope (fun z : E ↦ (‖z‖ ^ 2 : EReal)) x ≤
          ENNReal.ofReal (3 * t) := by
        rw [localSlope_of_ne_top (f := fun z : E ↦ (‖z‖ ^ 2 : EReal)) (EReal.coe_ne_top _)]
        refine limsup_le_of_le (h := ?_)
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x ht_pos)] with z hz
        rw [Metric.mem_ball, dist_eq_norm] at hz
        have hz_norm : ‖z‖ ≤ 2 * t := by
          have htri : ‖z‖ ≤ ‖x‖ + ‖z - x‖ := by
            calc ‖z‖ = ‖x + (z - x)‖ := by rw [add_sub_cancel]
              _ ≤ ‖x‖ + ‖z - x‖ := norm_add_le _ _
          linarith
        have hdiff : ‖x‖ ^ 2 - ‖z‖ ^ 2 ≤ (3 * t) * dist x z := by
          rw [hx_norm, dist_eq_norm]
          have hsub : t - ‖z‖ ≤ ‖x - z‖ := by rw [← hx_norm]; exact norm_sub_norm_le x z
          have hfac : t ^ 2 - ‖z‖ ^ 2 = (t - ‖z‖) * (t + ‖z‖) := by ring
          have hsum : t + ‖z‖ ≤ 3 * t := by linarith
          rcases le_total (t - ‖z‖) 0 with hneg | hpos
          · have hle0 : t ^ 2 - ‖z‖ ^ 2 ≤ 0 := by
              rw [hfac]
              exact mul_nonpos_of_nonpos_of_nonneg hneg (by positivity)
            exact hle0.trans (mul_nonneg (by positivity) (norm_nonneg _))
          · calc t ^ 2 - ‖z‖ ^ 2 = (t - ‖z‖) * (t + ‖z‖) := hfac
              _ ≤ ‖x - z‖ * (3 * t) :=
                  mul_le_mul hsub hsum (by positivity) (norm_nonneg _)
              _ = (3 * t) * ‖x - z‖ := by ring
        refine ENNReal.div_le_of_le_mul ?_
        rw [← EReal.coe_pow, ← EReal.coe_pow, ← EReal.coe_sub, EReal.real_coe_toENNReal,
          edist_dist, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hdiff
      have hlt_eps : ENNReal.ofReal (3 * t) < ENNReal.ofReal ε :=
        (ENNReal.ofReal_lt_ofReal_iff hε).2 (by dsimp only [t]; linarith)
      exact absurd ((hsharp x hx_ne).trans hslope_le) (not_le_of_gt hlt_eps)
    · have h0 : (fun z : E ↦ (‖z‖ ^ 2 : EReal)) xBar ≤ (fun z : E ↦ (‖z‖ ^ 2 : EReal)) 0 :=
        hmin (Set.mem_univ 0)
      dsimp only at h0
      rw [norm_zero, ← EReal.coe_pow, ← EReal.coe_pow, EReal.coe_le_coe_iff] at h0
      have hxBar_pos : 0 < ‖xBar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hxBar)
      linarith

end SharpMinAndDetermination

/-! ### Section 3: Clarke--Rockafellar Sum Theorem and Slope Identification -/

section Section3ClarkeRockafellar

/-- Global $F$-regularity preservation in the Sum Theorem: if $f$ is proper,
lower semicontinuous, and $F$-regular, and $h : E \to \mathbb{R}$ is locally Lipschitz and
$F$-regular, then $f + h$ is $F$-regular. -/
theorem sum_theorem_frechetRegular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} {h : E → ℝ} (hf_prop : IsProperPotential f)
    (hf_lsc : LowerSemicontinuous f) (hh_lip : LocallyLipschitz h)
    (hf_reg : IsFrechetRegular f)
    (hh_reg : IsFrechetRegular (fun z ↦ (h z : EReal))) :
    IsFrechetRegular (fun z ↦ f z + (h z : EReal)) := by
  intro x
  have hh_loc : IsLocallyLipschitzAt h x :=
    locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hh_lip x
  by_cases hx : x ∈ effDom f
  · refine IsFrechetRegularAt.of_clarkeRockafellarSubdiff_subset ?_
    refine (clarkeRockafellarSubdiff_add_coe_subset hf_prop
      (hf_lsc.lowerSemicontinuousAt x) hx hh_loc).trans ?_
    rw [← isFrechetRegularAt_iff.1 (hf_reg x), ← isFrechetRegularAt_iff.1 (hh_reg x)]
    rintro _ ⟨p, hp, q, hq, rfl⟩
    exact add_mem_frechetSubdiff hf_prop.ne_bot (fun _ ↦ EReal.coe_ne_bot _) hp hq
  · have htop : f x = ⊤ := not_not.1 hx
    have hsum_top : (fun z ↦ f z + (h z : EReal)) x = ⊤ := htop ▸ EReal.top_add_coe (h x)
    rw [isFrechetRegularAt_iff,
      frechetSubdiff_of_eq_top (f := fun z ↦ f z + (h z : EReal)) hsum_top,
      clarkeRockafellarSubdiff_of_eq_top (f := fun z ↦ f z + (h z : EReal)) hsum_top]

/-- Global subdifferential sum rule in the Sum Theorem:
$\partial(f + h)(x) = \partial f(x) + \partial h(x)$ for all $x \in E$. -/
theorem clarkeRockafellarSubdiff_sum_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} {h : E → ℝ} (hf_prop : IsProperPotential f)
    (hf_lsc : LowerSemicontinuous f) (hh_lip : LocallyLipschitz h)
    (hf_reg : IsFrechetRegular f)
    (hh_reg : IsFrechetRegular (fun z ↦ (h z : EReal))) (x : E) :
    clarkeRockafellarSubdiff (fun z ↦ f z + (h z : EReal)) x =
      clarkeRockafellarSubdiff f x + clarkeRockafellarSubdiff (fun z ↦ (h z : EReal)) x := by
  have hh_loc : IsLocallyLipschitzAt h x :=
    locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hh_lip x
  by_cases hx : x ∈ effDom f
  · refine Subset.antisymm (clarkeRockafellarSubdiff_add_coe_subset hf_prop
      (hf_lsc.lowerSemicontinuousAt x) hx hh_loc) ?_
    rw [← isFrechetRegularAt_iff.1 (hf_reg x), ← isFrechetRegularAt_iff.1 (hh_reg x)]
    rintro _ ⟨p, hp, q, hq, rfl⟩
    exact frechetSubdiff_subset_clarkeRockafellarSubdiff _ x
      (add_mem_frechetSubdiff hf_prop.ne_bot (fun _ ↦ EReal.coe_ne_bot _) hp hq)
  · have htop : f x = ⊤ := not_not.1 hx
    have hsum_top : (fun z ↦ f z + (h z : EReal)) x = ⊤ := htop ▸ EReal.top_add_coe (h x)
    rw [clarkeRockafellarSubdiff_of_eq_top (f := fun z ↦ f z + (h z : EReal)) hsum_top,
      clarkeRockafellarSubdiff_of_eq_top htop, Set.empty_add]

private lemma localSlope_le_norm_of_mem_frechetSubdiff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {x : E} {p : E →L[ℝ] ℝ}
    (hp : p ∈ frechetSubdiff f x) :
    x ∈ effDomSlope f ∧ (localSlope f x).toReal ≤ ‖p‖ := by
  rcases mem_frechetSubdiff_iff.1 hp with ⟨hbot, htop, hfrechet⟩
  have hbound : ∀ ε > (0 : ℝ), localSlope f x ≤ ENNReal.ofReal (‖p‖ + ε) := by
    intro ε hε; rw [localSlope_of_ne_top htop]; refine limsup_le_of_le (h := ?_)
    filter_upwards [nhdsWithin_le_nhds (hfrechet ε hε)] with y hy
    rcases eq_or_ne (f y) ⊤ with hy_top | hy_top
    · simp [hy_top]
    · have hy_bot : f y ≠ ⊥ := fun hbot_y ↦ by
        rw [hbot_y] at hy; exact EReal.coe_ne_bot _ (le_bot_iff.1 hy)
      have hy_real : (f x).toReal + p (y - x) - ε * ‖y - x‖ ≤ (f y).toReal := by
        have hy' := hy; conv_rhs at hy' => rw [← EReal.coe_toReal hy_top hy_bot]
        exact EReal.coe_le_coe_iff.1 hy'
      have hp_neg : -p (y - x) ≤ ‖p‖ * ‖y - x‖ := (neg_le_abs _).trans (p.le_opNorm (y - x))
      have hdiff : (f x).toReal - (f y).toReal ≤ (‖p‖ + ε) * dist x y := by
        rw [dist_comm, dist_eq_norm]; linarith
      refine ENNReal.div_le_of_le_mul ?_
      rw [← EReal.coe_toReal htop hbot, ← EReal.coe_toReal hy_top hy_bot, ← EReal.coe_sub,
        EReal.real_coe_toENNReal, edist_dist, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hdiff
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound 1 zero_lt_one),
    le_of_forall_pos_le_add fun ε hε ↦ ENNReal.toReal_le_of_le_ofReal (by positivity) (hbound ε hε)⟩

/-- Coincidence of effective domains $\mathrm{dom}|\nabla f| = \mathrm{dom}\,\partial f$. -/
theorem effDomSlope_eq_effDomSubdiff_of_frechetRegular {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} (hf_prop : IsProperPotential f)
    (hf_lsc : LowerSemicontinuous f) (hf_reg : IsFrechetRegular f) :
    effDomSlope f = effDomSubdiff f := by
  ext x
  refine ⟨fun hx ↦ (effDomSlope_subset_effDomSubdiff_and_exists_norm_le hf_prop
    (hf_lsc.lowerSemicontinuousAt x) hx).1, fun ⟨p, hp⟩ ↦ ?_⟩
  rw [← isFrechetRegularAt_iff.1 (hf_reg x)] at hp
  exact (localSlope_le_norm_of_mem_frechetSubdiff hp).1

/-- Minimal-norm subgradient characterization of the local slope:
for proper, lower semicontinuous, $F$-regular $f$ and $x \in \mathrm{dom}|\nabla f|$,
$|\nabla f|(x) = \min\{\|p\| : p \in \partial f(x)\}$. -/
theorem localSlope_eq_min_norm_subdiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} (hf_prop : IsProperPotential f)
    (hf_lsc : LowerSemicontinuous f) (hf_reg : IsFrechetRegular f)
    {x : E} (hx : x ∈ effDomSlope f) :
    ∃ p₀ ∈ clarkeRockafellarSubdiff f x,
      (localSlope f x).toReal = ‖p₀‖ ∧ ∀ p ∈ clarkeRockafellarSubdiff f x, ‖p₀‖ ≤ ‖p‖ := by
  obtain ⟨_, p₁, hp₁, hp₁_le⟩ :=
    effDomSlope_subset_effDomSubdiff_and_exists_norm_le hf_prop
      (hf_lsc.lowerSemicontinuousAt x) hx
  obtain ⟨p₀, hp₀, hmin⟩ := exists_isLeast_norm_clarkeRockafellarSubdiff ⟨p₁, hp₁⟩
  have hle_norm : (localSlope f x).toReal ≤ ‖p₀‖ :=
    (localSlope_le_norm_of_mem_frechetSubdiff (isFrechetRegularAt_iff.1 (hf_reg x) ▸ hp₀)).2
  exact ⟨p₀, hp₀, le_antisymm hle_norm ((hmin p₁ hp₁).trans hp₁_le), hmin⟩

end Section3ClarkeRockafellar

end Papers.arxiv_2502_13466
