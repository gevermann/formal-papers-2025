module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natthaya Boonyam, Parin Chaipunya, Poom Kumam, "Variational principles using a non-symmetric
non-triangular distance", arXiv:2504.20575 (v1), https://arxiv.org/abs/2504.20575v1. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2504_20575/README.md. -/

public import Papers.arxiv_2504_20575.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Ekeland Variational Principle for Non-Symmetric Locally Triangular Distances

Strong and weak forms of the Ekeland variational principle (`\label{thm: evp}` and
`\label{thm: evp weak}`), an exact necessary-and-sufficient `iff` characterization via the unit-ball
triangle inequality, genuine Bregman counterexamples to the unguarded statements, and a genuinely
non-symmetric non-triangular distance witness (`arXiv:2504.20575v1`, Section 4).

## Main declarations

- `Papers.arxiv_2504_20575.IsLocallyTriangular`: local oriented triangle inequality at threshold
  $r \in \mathbb{R}$, requiring $d(x, z) \le d(x, y) + d(y, z)$ whenever $d(x, y) + d(y, z) < r$.
- `ekeland`: repaired strong Ekeland variational principle, proving that under
  `IsLocallyTriangular d 1` and right sequential $d$-lower
  semicontinuity in the first argument ($y \mapsto d(y, x)$), every $\varepsilon$-approximate
  minimizer $z_0$ ($f(z_0) < \inf_X f + \varepsilon$) admits $\bar{z} \in X$ with
  $d(\bar{z}, z_0) \le 1$, $f(\bar{z}) + \varepsilon d(\bar{z}, z_0) \le f(z_0)$, and
  $f(\bar{z}) \le f(z) + \varepsilon d(z, \bar{z})$ for all $z \in X$.
- `Papers.arxiv_2504_20575.ekeland_iff_isLocallyTriangular_one`: exact necessary-and-sufficient
  equivalence showing that on any right complete, right Hausdorff, first-argument right sequentially
  $d$-lower semicontinuous distance space $(X, d)$, the strong Ekeland variational principle holds
  for all bounded-below right sequentially $d$-lower semicontinuous $f \colon X \to \mathbb{R} \cup
  \{+\infty\}$ if and only if `IsLocallyTriangular d 1` holds.
- `Papers.arxiv_2504_20575.ekeland_weak` and `Papers.arxiv_2504_20575.ekeland_weak_swapped`:
  repaired weak Ekeland variational principles on any nonempty space $X$
  admitting some radius $r > 0$ with `IsLocallyTriangular d r`, holding both under first-argument
  right sequential $d$-lower semicontinuity (`ekeland_weak`) and under Theorem 4.2's literal prose
  hypothesis of first-argument right sequential $d$-continuity and second-argument right sequential
  $d$-lower semicontinuity (`ekeland_weak_swapped`).
- `Papers.arxiv_2504_20575.not_ekeland_and_not_ekeland_weak_realQuarticBregman`: counterexample on
  $(\mathbb{R}, D_4)$ with $f(x) = e^{-x}$ and $\varepsilon = 1$, refuting both unguarded Theorem
  4.1 and unguarded Theorem 4.2 under all standing and local assumptions of `arXiv:2504.20575v1`.
- `Papers.arxiv_2504_20575.asymLocalDist` and
  `Papers.arxiv_2504_20575.ekeland_asymLocalDist_witness`: genuinely non-symmetric, globally
  non-triangular distance $d(x, y) = |x - y| + \max(0, x - y - 1)$ on $\mathbb{R}$ satisfying
  `IsLocallyTriangular asymLocalDist 1` and instantiating `ekeland` and `ekeland_weak`.

## Source correspondence

Read against `main.tex` (`arXiv:2504.20575v1`):

- Section 4, Theorem 4.1 (`\label{thm: evp}`, `main.tex` lines 547–606):
  `Papers.arxiv_2504_20575.ekeland`,
  `Papers.arxiv_2504_20575.ekeland_iff_isLocallyTriangular_one`,
  `Papers.arxiv_2504_20575.not_ekeland_and_not_ekeland_weak_realQuarticBregman`.
- Section 4, Theorem 4.2 (`\label{thm: evp weak}`, `main.tex` lines 609–617):
  `Papers.arxiv_2504_20575.ekeland_weak`, `Papers.arxiv_2504_20575.ekeland_weak_swapped`,
  `Papers.arxiv_2504_20575.not_ekeland_and_not_ekeland_weak_realQuarticBregman`.

## Formalization Notes

- In Section 4, Theorem 4.1 (`\label{thm: evp}`, `main.tex` lines 547–606) and Theorem 4.2
  (`\label{thm: evp weak}`, `main.tex` lines 609–617), the proof sets
  $S_i := \{z \in X \mid f(z) + \varepsilon d(z, z_i) \le f(z_i)\}$ (`main.tex` line 585) and uses
  $S_j \subseteq S_{j-1}$ (`main.tex` lines 578, 587, 592) without the triangle inequality. Without
  local subadditivity, both theorems fail on the paper's smooth Bregman target domain: on
  $(\mathbb{R}, D_4)$ with $f(x) = e^{-x}$, $\varepsilon = 1$, and $z_0 = 0$, every $\bar{z} \in
  \mathbb{R}$ admits $z > \bar{z}$ with $f(z) + D_4(z, \bar{z}) < f(\bar{z})$ because
  $D_4(\bar{z} + h, \bar{z}) = O(h^2)$ as $h \downarrow 0$ while $(e^{-x})'(\bar{z}) = -e^{-\bar{z}}
  < 0$ (`not_ekeland_and_not_ekeland_weak_realQuarticBregman`). Moreover,
  `ekeland_iff_isLocallyTriangular_one` proves that the unit-threshold triangle condition
  `IsLocallyTriangular d 1` ($d(x, y) + d(y, z) < 1 \implies d(x, z) \le d(x, y) + d(y, z)$) is
  both necessary and sufficient for Theorem 4.1, and `IsLocallyTriangular d r` for any $r > 0$
  suffices for Theorem 4.2 while still admitting genuinely non-symmetric, globally non-triangular
  distances (`asymLocalDist`). Also note a minor typo $\delta_0 / 2$ for $\varepsilon / 2$ in
  `main.tex` line 572.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_20575

section LocalTriangleAndEkeland

variable {X : Type*}

/-- A distance function $d \colon X \times X \to \mathbb{R}$ is *locally triangular up to threshold
$r$* if $d(x, z) \le d(x, y) + d(y, z)$ whenever $d(x, y) + d(y, z) < r$. -/
def IsLocallyTriangular (d : X → X → ℝ) (r : ℝ) : Prop :=
  ∀ ⦃x y z : X⦄, d x y + d y z < r → d x z ≤ d x y + d y z

/-- Definitional unfolding of `Papers.arxiv_2504_20575.IsLocallyTriangular`. -/
theorem isLocallyTriangular_def (d : X → X → ℝ) (r : ℝ) :
    IsLocallyTriangular d r =
      (∀ ⦃x y z : X⦄, d x y + d y z < r → d x z ≤ d x y + d y z) := rfl

@[grind =]
theorem isLocallyTriangular_iff {d : X → X → ℝ} {r : ℝ} :
    IsLocallyTriangular d r ↔
      ∀ ⦃x y z : X⦄, d x y + d y z < r → d x z ≤ d x y + d y z := Iff.rfl

/-- Monotonicity of `IsLocallyTriangular` under decreasing the threshold $r' \le r$. -/
theorem IsLocallyTriangular.mono {d : X → X → ℝ} {r r' : ℝ}
    (h : IsLocallyTriangular d r) (hr : r' ≤ r) : IsLocallyTriangular d r' :=
  fun _ _ _ hlt ↦ h (hlt.trans_le hr)

/-- Every globally triangular function satisfies `IsLocallyTriangular d r` for all $r \in
\mathbb{R}$. -/
theorem isLocallyTriangular_of_triangle {d : X → X → ℝ}
    (htri : ∀ x y z : X, d x z ≤ d x y + d y z) (r : ℝ) : IsLocallyTriangular d r :=
  fun x y z _ ↦ htri x y z

variable (X) in
/-- Every metric space `dist` satisfies `IsLocallyTriangular dist r` for all $r \in \mathbb{R}$. -/
theorem isLocallyTriangular_dist [MetricSpace X] (r : ℝ) :
    IsLocallyTriangular (dist : X → X → ℝ) r :=
  isLocallyTriangular_of_triangle dist_triangle r

/-- Scaling a locally triangular distance by $c > 0$ scales the threshold by $c$. -/
theorem IsLocallyTriangular.const_mul {d : X → X → ℝ} {r c : ℝ}
    (h : IsLocallyTriangular d r) (hc : 0 < c) :
    IsLocallyTriangular (fun x y ↦ c * d x y) (c * r) := by
  intro x y z hlt
  rw [← mul_add] at hlt ⊢
  exact mul_le_mul_of_nonneg_left (h (lt_of_mul_lt_mul_left hlt hc.le)) hc.le

private structure EVPStage (d : X → X → ℝ) (f : X → WithTop ℝ) (ε : ℝ) (z₀ : X) (i : ℕ) where
  pt : X
  fin_val : f pt ≠ ⊤
  le_z0 : f pt ≤ f z₀
  rad_le : ∀ z : X, f z + ((ε * d z pt : ℝ) : WithTop ℝ) ≤ f pt → d z pt ≤ 1 / 2 ^ i

/-- **Ekeland variational principle** (`\label{thm: evp}`, repaired with `IsLocallyTriangular d 1`):
let $d$ be a right complete, right Hausdorff distance function on $X$ satisfying the local triangle
inequality `IsLocallyTriangular d 1` and right sequential $d$-lower semicontinuity in the first
argument ($y \mapsto d(y, x)$). Let $f \colon X \to \mathbb{R} \cup \{+\infty\}$ be right
sequentially $d$-lower semicontinuous and bounded below, and let $\varepsilon > 0$ and $z_0 \in X$
satisfy $f(z_0) < \inf_X f + \varepsilon$. Then there exists $\bar{z} \in X$ such that
$d(\bar{z}, z_0) \le 1$, $f(\bar{z}) + \varepsilon d(\bar{z}, z_0) \le f(z_0)$, and
$f(\bar{z}) \le f(z) + \varepsilon d(z, \bar{z})$ for all $z \in X$. -/
theorem ekeland {d : X → X → ℝ} (hd : IsDistanceFunction d)
    (hcomp : IsRightComplete d) (hhaus : IsRightHausdorff d)
    (htri : IsLocallyTriangular d 1)
    (hd_fst_lsc : ∀ x : X, IsRightSeqLSC d (fun y ↦ (d y x : WithTop ℝ)))
    {f : X → WithTop ℝ} (hf : IsRightSeqLSC d f) (hbdd : BddBelow (range f))
    {ε : ℝ} (hε : 0 < ε) {z₀ : X} (hz₀ : f z₀ < (⨅ x, f x) + (ε : WithTop ℝ)) :
    ∃ z_bar : X,
      d z_bar z₀ ≤ 1 ∧
      f z_bar + ((ε * d z_bar z₀ : ℝ) : WithTop ℝ) ≤ f z₀ ∧
      ∀ z : X, f z_bar ≤ f z + ((ε * d z z_bar : ℝ) : WithTop ℝ) := by
  classical
  have hf_z0_fin : f z₀ ≠ ⊤ := (lt_of_lt_of_le hz₀ le_top).ne
  obtain ⟨r₀, hr₀⟩ := WithTop.ne_top_iff_exists.mp hf_z0_fin
  have hinf_fin : (⨅ x, f x) ≠ ⊤ :=
    (lt_of_le_of_lt (ciInf_le hbdd z₀) (lt_top_iff_ne_top.mpr hf_z0_fin)).ne
  obtain ⟨m_inf, hm_inf⟩ := WithTop.ne_top_iff_exists.mp hinf_fin
  have hr₀_lt : r₀ < m_inf + ε := by
    have hlt := hz₀
    rw [← hr₀, ← hm_inf, ← WithTop.coe_add, WithTop.coe_lt_coe] at hlt
    exact hlt
  let cone : X → Set X := fun x ↦ {z : X | f z + ((ε * d z x : ℝ) : WithTop ℝ) ≤ f x}
  have hcone_self : ∀ x : X, x ∈ cone x := fun x ↦ by simp [cone, hd.self x]
  have hcone_closed : ∀ x : X, IsRightSeqClosed d (cone x) := fun x ↦
    isRightSeqClosed_sublevelSetTop (hf.add ((hd_fst_lsc x).const_mul_real hε.le)) (f x)
  -- Key local-triangle transitivity: if `f x ≤ f z₀`, `y ∈ cone x`, and `z ∈ cone y`, then
  -- `d z y + d y x < 1`, so `htri` gives `d z x ≤ d z y + d y x` and hence `z ∈ cone x`!
  have hcone_trans : ∀ {x y z : X}, f x ≤ f z₀ → y ∈ cone x → z ∈ cone y → z ∈ cone x := by
    intro x y z hfx hy hz
    have hfx_fin : f x ≠ ⊤ :=
      (lt_of_le_of_lt hfx (lt_top_iff_ne_top.mpr hf_z0_fin)).ne
    have hfy_le_fx : f y ≤ f x :=
      (le_add_of_nonneg_right (WithTop.coe_le_coe.mpr (mul_nonneg hε.le (hd.nonneg y x)))).trans hy
    have hfy_fin : f y ≠ ⊤ :=
      (lt_of_le_of_lt hfy_le_fx (lt_top_iff_ne_top.mpr hfx_fin)).ne
    have hfz_le_fy : f z ≤ f y :=
      (le_add_of_nonneg_right (WithTop.coe_le_coe.mpr (mul_nonneg hε.le (hd.nonneg z y)))).trans hz
    have hfz_fin : f z ≠ ⊤ :=
      (lt_of_le_of_lt hfz_le_fy (lt_top_iff_ne_top.mpr hfy_fin)).ne
    have hfz_inf : (m_inf : WithTop ℝ) ≤ f z := hm_inf ▸ ciInf_le hbdd z
    obtain ⟨rx, hrx⟩ := WithTop.ne_top_iff_exists.mp hfx_fin
    obtain ⟨ry, hry⟩ := WithTop.ne_top_iff_exists.mp hfy_fin
    obtain ⟨rz, hrz⟩ := WithTop.ne_top_iff_exists.mp hfz_fin
    have hrx_le : rx ≤ r₀ := WithTop.coe_le_coe.mp (hrx ▸ hr₀ ▸ hfx)
    have hrz_ge : m_inf ≤ rz := WithTop.coe_le_coe.mp (hrz ▸ hfz_inf)
    have hy' : ry + ε * d y x ≤ rx := by
      have h1 : f y + ((ε * d y x : ℝ) : WithTop ℝ) ≤ f x := hy
      rw [← hry, ← hrx, ← WithTop.coe_add, WithTop.coe_le_coe] at h1
      exact h1
    have hz' : rz + ε * d z y ≤ ry := by
      have h1 : f z + ((ε * d z y : ℝ) : WithTop ℝ) ≤ f y := hz
      rw [← hrz, ← hry, ← WithTop.coe_add, WithTop.coe_le_coe] at h1
      exact h1
    have hsum_lt : d z y + d y x < 1 := by
      have hmul : ε * (d z y + d y x) < ε * 1 := by linarith
      exact lt_of_mul_lt_mul_left hmul hε.le
    have hdzx : d z x ≤ d z y + d y x := htri hsum_lt
    have hgoal : rz + ε * d z x ≤ rx := by nlinarith
    change f z + ((ε * d z x : ℝ) : WithTop ℝ) ≤ f x
    rw [← hrz, ← hrx, ← WithTop.coe_add, WithTop.coe_le_coe]
    exact hgoal
  have hrad0 : ∀ z : X, z ∈ cone z₀ → d z z₀ ≤ 1 / 2 ^ 0 := by
    intro z hz
    have hfz_le : f z ≤ f z₀ :=
      (le_add_of_nonneg_right (WithTop.coe_le_coe.mpr (mul_nonneg hε.le (hd.nonneg z z₀)))).trans hz
    have hfz_fin : f z ≠ ⊤ :=
      (lt_of_le_of_lt hfz_le (lt_top_iff_ne_top.mpr hf_z0_fin)).ne
    obtain ⟨rz, hrz⟩ := WithTop.ne_top_iff_exists.mp hfz_fin
    have hrz_ge : m_inf ≤ rz := WithTop.coe_le_coe.mp (hrz ▸ hm_inf ▸ ciInf_le hbdd z)
    have hz' : rz + ε * d z z₀ ≤ r₀ := by
      have h1 : f z + ((ε * d z z₀ : ℝ) : WithTop ℝ) ≤ f z₀ := hz
      rw [← hrz, ← hr₀, ← WithTop.coe_add, WithTop.coe_le_coe] at h1
      exact h1
    norm_num
    nlinarith
  let stage0 : EVPStage d f ε z₀ 0 :=
    { pt := z₀
      fin_val := hf_z0_fin
      le_z0 := le_rfl
      rad_le := hrad0 }
  let nextStage : ∀ (i : ℕ) (st : EVPStage d f ε z₀ i),
      {st' : EVPStage d f ε z₀ (i + 1) // st'.pt ∈ cone st.pt} := fun i st ↦ by
    have hbdd_sub : BddBelow (f '' cone st.pt) := hbdd.mono (image_subset_range f _)
    have htol_pos : 0 < ε / 2 ^ (i + 1) := div_pos hε (by positivity)
    have hex := exists_mem_le_csInf_add_pos hbdd_sub (hcone_self st.pt) st.fin_val htol_pos
    let z_next : X := hex.choose
    have hz_next_mem : z_next ∈ cone st.pt := hex.choose_spec.1
    have hz_next_le : f z_next ≤ sInf (f '' cone st.pt) + ((ε / 2 ^ (i + 1) : ℝ) : WithTop ℝ) :=
      hex.choose_spec.2.1
    have hz_next_fin : f z_next ≠ ⊤ := hex.choose_spec.2.2
    have hle_prev : f z_next ≤ f st.pt :=
      (le_add_of_nonneg_right (WithTop.coe_le_coe.mpr
        (mul_nonneg hε.le (hd.nonneg z_next st.pt)))).trans hz_next_mem
    have hle_z0' : f z_next ≤ f z₀ := hle_prev.trans st.le_z0
    have hrad_next : ∀ z : X, z ∈ cone z_next → d z z_next ≤ 1 / 2 ^ (i + 1) := by
      intro z hz_cone
      have hz_in_prev : z ∈ cone st.pt := hcone_trans st.le_z0 hz_next_mem hz_cone
      have hfz_le : f z ≤ f z_next :=
        (le_add_of_nonneg_right (WithTop.coe_le_coe.mpr
          (mul_nonneg hε.le (hd.nonneg z z_next)))).trans hz_cone
      have hfz_fin : f z ≠ ⊤ :=
        (lt_of_le_of_lt hfz_le (lt_top_iff_ne_top.mpr hz_next_fin)).ne
      have hinf_le : sInf (f '' cone st.pt) ≤ f z :=
        csInf_le hbdd_sub (mem_image_of_mem f hz_in_prev)
      have hinf_fin : sInf (f '' cone st.pt) ≠ ⊤ :=
        (lt_of_le_of_lt hinf_le (lt_top_iff_ne_top.mpr hfz_fin)).ne
      obtain ⟨rz, hrz⟩ := WithTop.ne_top_iff_exists.mp hfz_fin
      obtain ⟨rn, hrn⟩ := WithTop.ne_top_iff_exists.mp hz_next_fin
      obtain ⟨rinf, hrinf⟩ := WithTop.ne_top_iff_exists.mp hinf_fin
      have h1 : rz + ε * d z z_next ≤ rn := by
        have hc : f z + ((ε * d z z_next : ℝ) : WithTop ℝ) ≤ f z_next := hz_cone
        rw [← hrz, ← hrn, ← WithTop.coe_add, WithTop.coe_le_coe] at hc
        exact hc
      have h2 : rinf ≤ rz := WithTop.coe_le_coe.mp (hrinf ▸ hrz ▸ hinf_le)
      have h3 : rn ≤ rinf + ε / 2 ^ (i + 1) := by
        rw [← hrn, ← hrinf, ← WithTop.coe_add, WithTop.coe_le_coe] at hz_next_le
        exact hz_next_le
      have hmul : ε * d z z_next ≤ ε * (1 / 2 ^ (i + 1)) := by
        have : ε / 2 ^ (i + 1) = ε * (1 / 2 ^ (i + 1)) := by ring
        linarith
      exact le_of_mul_le_mul_left hmul hε
    exact ⟨⟨z_next, hz_next_fin, hle_z0', hrad_next⟩, hz_next_mem⟩
  let stages : ∀ i : ℕ, EVPStage d f ε z₀ i :=
    Nat.rec stage0 (fun i st ↦ (nextStage i st).1)
  let z_seq : ℕ → X := fun i ↦ (stages i).pt
  let S_seq : ℕ → Set X := fun i ↦ cone (z_seq i)
  have hz_seq_zero : z_seq 0 = z₀ := rfl
  have hz_step_mem : ∀ i : ℕ, z_seq (i + 1) ∈ S_seq i :=
    fun i ↦ (nextStage i (stages i)).2
  have hS_step : ∀ i : ℕ, S_seq (i + 1) ⊆ S_seq i :=
    fun i _ hz ↦ hcone_trans (stages i).le_z0 (hz_step_mem i) hz
  have hS_anti : Antitone S_seq := antitone_nat_of_succ_le hS_step
  have hS_closed : ∀ i : ℕ, IsRightSeqClosed d (S_seq i) := fun i ↦ hcone_closed (z_seq i)
  have hz_mem : ∀ i : ℕ, z_seq i ∈ S_seq i := fun i ↦ hcone_self (z_seq i)
  let r_seq : ℕ → ℝ := fun i ↦ 2 * (1 / 2 : ℝ) ^ i
  have hS_ball : ∀ i : ℕ, S_seq i ⊆ rightBall d (z_seq i) (r_seq i) := by
    intro i z hz
    rw [mem_rightBall_iff]
    have hle := (stages i).rad_le z hz
    have hpos : 0 < (1 / 2 : ℝ) ^ i := by positivity
    have hrew : (1 : ℝ) / 2 ^ i = (1 / 2 : ℝ) ^ i := by simp [one_div]
    rw [hrew] at hle
    dsimp only [r_seq]
    linarith
  have hr_lim : Tendsto r_seq atTop (𝓝 0) := by
    dsimp only [r_seq]
    rw [← mul_zero (2 : ℝ)]
    exact tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  obtain ⟨z_bar, hz_conv, hInter⟩ :=
    cantor_intersection hd hcomp hhaus hS_anti hS_closed hz_mem hS_ball hr_lim
  have hz_bar_mem : ∀ i : ℕ, z_bar ∈ S_seq i := fun i ↦ by
    have : z_bar ∈ ⋂ k : ℕ, S_seq k := hInter.symm ▸ mem_singleton z_bar
    exact mem_iInter.mp this i
  have hbound_a : d z_bar z₀ ≤ 1 := by
    have h0 : d z_bar z₀ ≤ 1 / 2 ^ 0 := (stages 0).rad_le z_bar (hz_bar_mem 0)
    simpa using h0
  have hbound_b : f z_bar + ((ε * d z_bar z₀ : ℝ) : WithTop ℝ) ≤ f z₀ := by
    simpa [S_seq, cone, hz_seq_zero] using hz_bar_mem 0
  have hf_bar_le_z0 : f z_bar ≤ f z₀ :=
    (le_add_of_nonneg_right (WithTop.coe_le_coe.mpr
      (mul_nonneg hε.le (hd.nonneg z_bar z₀)))).trans hbound_b
  have hf_bar_fin : f z_bar ≠ ⊤ :=
    (lt_of_le_of_lt hf_bar_le_z0 (lt_top_iff_ne_top.mpr hf_z0_fin)).ne
  obtain ⟨rb, hrb⟩ := WithTop.ne_top_iff_exists.mp hf_bar_fin
  have hrb_le : rb ≤ r₀ := WithTop.coe_le_coe.mp (hrb ▸ hr₀ ▸ hf_bar_le_z0)
  refine ⟨z_bar, hbound_a, hbound_b, fun z ↦ ?_⟩
  by_cases hzeq : z = z_bar
  · subst hzeq; simp [hd.self z]
  · by_cases hfz_top : f z = ⊤
    · simp [hfz_top]
    · obtain ⟨rz, hrz⟩ := WithTop.ne_top_iff_exists.mp hfz_top
      have hrz_ge : m_inf ≤ rz := WithTop.coe_le_coe.mp (hrz ▸ hm_inf ▸ ciInf_le hbdd z)
      by_cases hd_lt : d z z_bar < 1
      · -- Local-triangle limit argument! Since d(z_bar, z_j) → 0 and d(z, z_bar) < 1,
        -- eventually d(z, z_bar) + d(z_bar, z_j) < 1, so d(z, z_j) ≤ d(z, z_bar) + d(z_bar, z_j)!
        have hz_not_inter : z ∉ ⋂ i : ℕ, S_seq i := by
          rw [hInter, mem_singleton_iff]; exact hzeq
        rw [mem_iInter, not_forall] at hz_not_inter
        obtain ⟨i₀, hi₀⟩ := hz_not_inter
        have hev_not : ∀ j ≥ i₀, z ∉ S_seq j :=
          fun j hj hz_in ↦ hi₀ (hS_anti hj hz_in)
        have hlim_zero : Tendsto (fun j : ℕ ↦ rb - rz - ε * d z_bar (z_seq j)) atTop
            (𝓝 (rb - rz - ε * 0)) :=
          tendsto_const_nhds.sub (hz_conv.const_mul ε)
        have hev_small : ∀ᶠ j : ℕ in atTop, d z z_bar + d z_bar (z_seq j) < 1 := by
          have hpos : 0 < 1 - d z z_bar := sub_pos.mpr hd_lt
          filter_upwards [Metric.tendsto_atTop.mp hz_conv (1 - d z z_bar) hpos |>
            eventually_atTop.mpr] with j hj
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg z_bar (z_seq j))] at hj
          linarith
        have hev_le : ∀ᶠ j : ℕ in atTop, rb - rz - ε * d z_bar (z_seq j) ≤ ε * d z z_bar := by
          filter_upwards [eventually_ge_atTop i₀, hev_small] with j hj hsmall
          have hnot : ¬ (f z + ((ε * d z (z_seq j) : ℝ) : WithTop ℝ) ≤ f (z_seq j)) :=
            hev_not j hj
          have hbar_in : f z_bar + ((ε * d z_bar (z_seq j) : ℝ) : WithTop ℝ) ≤ f (z_seq j) :=
            hz_bar_mem j
          have hlt_w : f z_bar + ((ε * d z_bar (z_seq j) : ℝ) : WithTop ℝ) <
              f z + ((ε * d z (z_seq j) : ℝ) : WithTop ℝ) :=
            hbar_in.trans_lt (not_le.mp hnot)
          rw [← hrb, ← hrz, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe] at hlt_w
          have htri_j : d z (z_seq j) ≤ d z z_bar + d z_bar (z_seq j) := htri hsmall
          have hmul : ε * d z (z_seq j) ≤ ε * (d z z_bar + d z_bar (z_seq j)) :=
            mul_le_mul_of_nonneg_left htri_j hε.le
          rw [mul_add] at hmul
          have hnonneg_j : 0 ≤ ε * d z_bar (z_seq j) :=
            mul_nonneg hε.le (hd.nonneg z_bar (z_seq j))
          linarith
        have hlim_le : rb - rz - ε * 0 ≤ ε * d z z_bar := le_of_tendsto hlim_zero hev_le
        rw [← hrb, ← hrz, ← WithTop.coe_add, WithTop.coe_le_coe]
        linarith
      · -- Large-distance case `1 ≤ d z z_bar`: immediate from `rb ≤ r₀ < m_inf + ε ≤ rz + ε`!
        push Not at hd_lt
        rw [← hrb, ← hrz, ← WithTop.coe_add, WithTop.coe_le_coe]
        nlinarith

/-- Finite subsets of any right Hausdorff distance space are right sequentially $d$-closed. -/
private lemma isRightSeqClosed_insert_of_hausdorff {d : X → X → ℝ}
    (hd : IsDistanceFunction d) (hhaus : IsRightHausdorff d) {a : X} {S : Set X}
    (hS : IsRightSeqClosed d S) : IsRightSeqClosed d (insert a S) := by
  intro u x hu hconv
  by_cases hfreq : ∃ᶠ i in atTop, u i = a
  · obtain ⟨φ, hφ, heq⟩ := Filter.extraction_of_frequently_atTop hfreq
    have hconst : RightConvergesTo d (u ∘ φ) a := by
      have hfun : (u ∘ φ) = fun _ ↦ a := funext heq
      rw [hfun]
      exact rightConvergesTo_const (hd.self a)
    exact mem_insert_iff.mpr (Or.inl (hhaus (hconv.comp_strictMono hφ) hconst))
  · have hev : ∀ᶠ i in atTop, u i ∈ S := by
      have hna : ∀ᶠ i in atTop, u i ≠ a := by simpa only [not_frequently] using hfreq
      exact hna.mono fun i hi ↦ (hu i).resolve_left hi
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    exact mem_insert_of_mem a (hS (fun k ↦ hN (k + N) (Nat.le_add_left N k)) (hconv.shift N))

/-- **Exact characterization of the Ekeland variational principle**: on any
right complete, right Hausdorff, first-argument right sequentially $d$-lower semicontinuous distance
space $(X, d)$, the strong Ekeland variational principle holds for all bounded-below right
sequentially $d$-lower semicontinuous functions $f \colon X \to \mathbb{R} \cup \{+\infty\}$ if and
only if `IsLocallyTriangular d 1` holds. -/
theorem ekeland_iff_isLocallyTriangular_one {d : X → X → ℝ}
    (hd : IsDistanceFunction d) (hcomp : IsRightComplete d) (hhaus : IsRightHausdorff d)
    (hd_fst_lsc : ∀ x : X, IsRightSeqLSC d (fun y ↦ (d y x : WithTop ℝ))) :
    (∀ (f : X → WithTop ℝ), IsRightSeqLSC d f → BddBelow (range f) →
      ∀ {ε : ℝ}, 0 < ε → ∀ {z₀ : X}, f z₀ < (⨅ x, f x) + (ε : WithTop ℝ) →
        ∃ z_bar : X,
          d z_bar z₀ ≤ 1 ∧
          f z_bar + ((ε * d z_bar z₀ : ℝ) : WithTop ℝ) ≤ f z₀ ∧
          ∀ z : X, f z_bar ≤ f z + ((ε * d z z_bar : ℝ) : WithTop ℝ)) ↔
    IsLocallyTriangular d 1 := by
  refine ⟨fun hevp w y z₀ hsum_lt ↦ ?_,
    fun htri f hf hbdd _ hε _ hz₀ ↦ ekeland hd hcomp hhaus htri hd_fst_lsc hf hbdd hε hz₀⟩
  classical
  by_contra hnot_tri
  push Not at hnot_tri
  -- Note w, y, z₀ must be pairwise distinct when d(w, y) + d(y, z₀) < d(w, z₀)!
  have hwy_ne : w ≠ y := by
    rintro rfl; rw [hd.self w, zero_add] at hnot_tri; linarith
  have hyz_ne : y ≠ z₀ := by
    rintro rfl; rw [hd.self y, add_zero] at hnot_tri; linarith
  have hwz_ne : w ≠ z₀ := by
    rintro rfl; rw [hd.self w] at hnot_tri
    linarith [hd.nonneg w y, hd.nonneg y w]
  -- Choose slack η > 0 small enough that BOTH `d w y + d y z₀ + 2 * η < 1` and
  -- `d w y + d y z₀ + 2 * η < d w z₀`!
  let η : ℝ := (min (1 - (d w y + d y z₀)) (d w z₀ - (d w y + d y z₀))) / 4
  have hη_pos : 0 < η := by
    dsimp only [η]
    have h1 : 0 < 1 - (d w y + d y z₀) := sub_pos.mpr hsum_lt
    have h2 : 0 < d w z₀ - (d w y + d y z₀) := sub_pos.mpr hnot_tri
    positivity
  have hη_lt_one : d w y + d y z₀ + 2 * η < 1 := by
    have hle : min (1 - (d w y + d y z₀)) (d w z₀ - (d w y + d y z₀)) ≤ 1 - (d w y + d y z₀) :=
      min_le_left _ _
    dsimp only [η]; linarith
  have hη_lt_dwz : d w y + d y z₀ + 2 * η < d w z₀ := by
    have hle : min (1 - (d w y + d y z₀)) (d w z₀ - (d w y + d y z₀)) ≤ d w z₀ - (d w y + d y z₀) :=
      min_le_right _ _
    dsimp only [η]; linarith
  -- Construct 3-point extended-real function f on X
  let f : X → WithTop ℝ := fun x ↦
    if x = w then 0
    else if x = y then ((d w y + η : ℝ) : WithTop ℝ)
    else if x = z₀ then ((d w y + d y z₀ + 2 * η : ℝ) : WithTop ℝ)
    else ⊤
  have hf_w : f w = 0 := by simp [f]
  have hf_y : f y = ((d w y + η : ℝ) : WithTop ℝ) := by simp [f, hwy_ne.symm]
  have hf_z0 : f z₀ = ((d w y + d y z₀ + 2 * η : ℝ) : WithTop ℝ) := by
    simp [f, hwz_ne.symm, hyz_ne.symm]
  have hf_nonneg : ∀ x : X, (0 : WithTop ℝ) ≤ f x := by
    intro x
    dsimp only [f]
    split_ifs
    · exact le_rfl
    · exact WithTop.coe_le_coe.mpr (by linarith [hd.nonneg w y])
    · exact WithTop.coe_le_coe.mpr (by linarith [hd.nonneg w y, hd.nonneg y z₀])
    · exact le_top
  -- Prove f is right sequentially d-lower semicontinuous (since all singletons are d-closed!)
  have hf_lsc : IsRightSeqLSC d f := by
    intro x u hconv
    by_cases hfreq_out : ∀ᶠ i in atTop, u i ∉ ({w, y, z₀} : Set X)
    · have htop : ∀ᶠ i in atTop, toEReal (f (u i)) = ⊤ := by
        refine hfreq_out.mono fun i hi ↦ ?_
        simp only [mem_insert_iff, mem_singleton_iff, not_or] at hi
        simp [f, hi.1, hi.2.1, hi.2.2]
      refine le_trans le_top (le_liminf_of_le (by isBoundedDefault) ?_)
      exact htop.mono fun i hi ↦ hi.ge
    · have hfreq_in : ∃ᶠ i in atTop, u i ∈ ({w, y, z₀} : Set X) := by
        simpa only [not_eventually, not_not] using hfreq_out
      -- Every sublevel set `{x | f x ≤ a}` is a subset of `{w, y, z₀}` (or `univ` if `a = ⊤`),
      -- hence finite, hence right sequentially d-closed.
      rw [Filter.le_liminf_iff]
      intro b hb
      induction b using EReal.rec with
      | bot =>
        exact Eventually.of_forall fun i ↦ (EReal.bot_lt_coe 0).trans_le
          (by simpa using toEReal_le_iff.mpr (hf_nonneg (u i)))
      | coe r =>
        -- `{z | f z ≤ r}` is a subset of `{w, y, z₀}` not containing `x`!
        let Sub : Set X := {z : X | f z ≤ (r : WithTop ℝ)}
        have hx_not_Sub : x ∉ Sub := by
          rw [mem_ofPred_eq, not_le]
          exact toEReal_lt_iff.mp hb
        -- `Sub` is a subset of `{w, y, z₀}`, hence right sequentially d-closed.
        have hSub_closed : IsRightSeqClosed d Sub := by
          intro v p hv hp
          -- Since v i ∈ Sub, f (v i) ≤ r < ⊤, so v i ∈ {w, y, z₀}!
          have hv_fin : ∀ i, v i ∈ ({w, y, z₀} : Set X) := by
            intro i
            have hle : f (v i) ≤ (r : WithTop ℝ) := hv i
            by_contra hout
            simp only [mem_insert_iff, mem_singleton_iff, not_or] at hout
            have htop : f (v i) = ⊤ := by simp [f, hout.1, hout.2.1, hout.2.2]
            rw [htop] at hle
            exact (WithTop.coe_lt_top r).not_ge hle
          -- Extract constant subsequence among w, y, z₀:
          by_cases hfw : ∃ᶠ i in atTop, v i = w
          · obtain ⟨φ, hφ, heq⟩ := Filter.extraction_of_frequently_atTop hfw
            have hconst : RightConvergesTo d (v ∘ φ) w := by
              have hfun : (v ∘ φ) = fun _ ↦ w := funext heq
              rw [hfun]
              exact rightConvergesTo_const (hd.self w)
            have hp_eq : p = w := hhaus (hp.comp_strictMono hφ) hconst
            simpa [hp_eq, ← heq 0] using hv (φ 0)
          · by_cases hfy : ∃ᶠ i in atTop, v i = y
            · obtain ⟨φ, hφ, heq⟩ := Filter.extraction_of_frequently_atTop hfy
              have hconst : RightConvergesTo d (v ∘ φ) y := by
                have hfun : (v ∘ φ) = fun _ ↦ y := funext heq
                rw [hfun]
                exact rightConvergesTo_const (hd.self y)
              have hp_eq : p = y := hhaus (hp.comp_strictMono hφ) hconst
              simpa [hp_eq, ← heq 0] using hv (φ 0)
            · have hev_z0 : ∀ᶠ i in atTop, v i = z₀ := by
                have hnw : ∀ᶠ i in atTop, v i ≠ w := by simpa only [not_frequently] using hfw
                have hny : ∀ᶠ i in atTop, v i ≠ y := by simpa only [not_frequently] using hfy
                filter_upwards [hnw, hny] with i hiw hiy
                rcases hv_fin i with rfl | rfl | rfl
                · exact False.elim (hiw rfl)
                · exact False.elim (hiy rfl)
                · rfl
              obtain ⟨N, hN⟩ := eventually_atTop.mp hev_z0
              have hp_eq : p = z₀ := hhaus (hp.shift N)
                ((funext fun k ↦ hN (k + N) (Nat.le_add_left N k)) ▸
                  rightConvergesTo_const (hd.self z₀))
              simpa [hp_eq, ← hN N le_rfl] using hv N
        have hev_out : ∀ᶠ i in atTop, u i ∉ Sub := by
          by_contra hnot
          have hfreq_S : ∃ᶠ i in atTop, u i ∈ Sub := by
            simpa only [not_eventually, not_not] using hnot
          obtain ⟨φ, hφ, hmem⟩ := Filter.extraction_of_frequently_atTop hfreq_S
          exact hx_not_Sub (hSub_closed hmem (hconv.comp_strictMono hφ))
        refine hev_out.mono fun i hi ↦ ?_
        rw [mem_ofPred_eq, not_le] at hi
        exact toEReal_lt_iff.mpr hi
      | top => exact False.elim (not_top_lt hb)
  have hbdd : BddBelow (range f) := bddBelow_range_withTop_iff.mpr ⟨0, hf_nonneg⟩
  let _ : Nonempty X := ⟨w⟩
  have hinf_eq : (⨅ x : X, f x) = 0 :=
    le_antisymm (hf_w ▸ ciInf_le hbdd w) (le_ciInf hf_nonneg)
  have hz₀_approx : f z₀ < (⨅ x : X, f x) + ((1 : ℝ) : WithTop ℝ) := by
    rw [hf_z0, hinf_eq, zero_add, WithTop.coe_lt_coe]
    exact hη_lt_one
  obtain ⟨z_bar, -, hdesc, hmin⟩ := hevp f hf_lsc hbdd zero_lt_one hz₀_approx
  -- Check all cases for z_bar!
  by_cases hbw : z_bar = w
  · subst hbw
    rw [hf_w, hf_z0, zero_add, one_mul, WithTop.coe_le_coe] at hdesc
    linarith
  · by_cases hby : z_bar = y
    · subst hby
      have hm := hmin w
      rw [hf_y, hf_w, zero_add, one_mul, WithTop.coe_le_coe] at hm
      linarith
    · by_cases hbz0 : z_bar = z₀
      · subst hbz0
        have hm := hmin y
        rw [hf_z0, hf_y, one_mul, ← WithTop.coe_add, WithTop.coe_le_coe] at hm
        linarith
      · have htop : f z_bar = ⊤ := by simp [f, hbw, hby, hbz0]
        rw [htop, top_add, hf_z0] at hdesc
        exact (WithTop.coe_lt_top _).not_ge hdesc

/-- **Ekeland variational principle: Weak form** (`\label{thm: evp weak}`, repaired with
`IsLocallyTriangular d r` for some $r > 0$): on any nonempty space $X$, if $d$ is right complete,
right Hausdorff, locally triangular up to some positive radius $r > 0$, and right sequentially
$d$-lower semicontinuous in the first argument ($y \mapsto d(y, x)$), and $f \colon X \to
\mathbb{R} \cup \{+\infty\}$ is right sequentially $d$-lower semicontinuous and bounded below, then
for every $\varepsilon > 0$ there exists $\bar{z} \in X$ minimizing $z \mapsto f(z) + \varepsilon
d(z, \bar{z})$ globally on $X$. -/
theorem ekeland_weak [Nonempty X] {d : X → X → ℝ} (hd : IsDistanceFunction d)
    (hcomp : IsRightComplete d) (hhaus : IsRightHausdorff d)
    {r : ℝ} (hr : 0 < r) (htri : IsLocallyTriangular d r)
    (hd_fst_lsc : ∀ x : X, IsRightSeqLSC d (fun y ↦ (d y x : WithTop ℝ)))
    {f : X → WithTop ℝ} (hf : IsRightSeqLSC d f) (hbdd : BddBelow (range f))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z_bar : X, ∀ z : X, f z_bar ≤ f z + ((ε * d z z_bar : ℝ) : WithTop ℝ) := by
  by_cases hproper : ∃ x : X, f x ≠ ⊤
  · obtain ⟨x₀, hx₀⟩ := hproper
    -- Rescale distance to `d'(x, y) := r⁻¹ * d(x, y)` so `IsLocallyTriangular d' 1` holds!
    let r_inv : ℝ := r⁻¹
    have hr_inv : 0 < r_inv := inv_pos.mpr hr
    let d' : X → X → ℝ := fun x y ↦ r_inv * d x y
    have hd' : IsDistanceFunction d' := hd.const_mul hr_inv
    have hconv_iff : ∀ {u : ℕ → X} {x : X}, RightConvergesTo d' u x ↔ RightConvergesTo d u x := by
      intro u x
      constructor
      · intro h
        have hmul := h.const_mul r
        simpa [d', r_inv, mul_zero, ← mul_assoc, mul_inv_cancel₀ hr.ne'] using hmul
      · intro h
        simpa [d', mul_zero] using h.const_mul r_inv
    have hcomp' : IsRightComplete d' := by
      intro u hu
      have hcauchy : IsRightCauchySeq d u := by
        rw [isRightCauchySeq_iff_eps] at hu ⊢
        intro δ hδ
        obtain ⟨N, hN⟩ := hu (r_inv * δ) (mul_pos hr_inv hδ)
        exact ⟨N, fun i hi j hji ↦ lt_of_mul_lt_mul_left (hN i hi j hji) hr_inv.le⟩
      obtain ⟨x, hx⟩ := hcomp u hcauchy
      exact ⟨x, hconv_iff.mpr hx⟩
    have hhaus' : IsRightHausdorff d' :=
      fun _ _ _ hx hy ↦ hhaus (hconv_iff.mp hx) (hconv_iff.mp hy)
    have htri' : IsLocallyTriangular d' 1 := by
      simpa [d', r_inv, inv_mul_cancel₀ hr.ne'] using htri.const_mul hr_inv
    have hd'_fst_lsc : ∀ x : X, IsRightSeqLSC d' (fun y ↦ (d' y x : WithTop ℝ)) := by
      intro x y u hu
      exact ((hd_fst_lsc x).const_mul_real hr_inv.le) y (hconv_iff.mp hu)
    have hf' : IsRightSeqLSC d' f := fun x _ hu ↦ hf x (hconv_iff.mp hu)
    let ε' : ℝ := ε * r
    have hε' : 0 < ε' := mul_pos hε hr
    have hbdd_univ : BddBelow (f '' univ) := by simpa [image_univ] using hbdd
    obtain ⟨z₀, -, hz₀_le, -⟩ :=
      exists_mem_le_csInf_add_pos hbdd_univ (mem_univ x₀) hx₀ (half_pos hε')
    rw [image_univ, ← iInf] at hz₀_le
    have hinf_fin : (⨅ x, f x) ≠ ⊤ :=
      (lt_of_le_of_lt (ciInf_le hbdd x₀) (lt_top_iff_ne_top.mpr hx₀)).ne
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hinf_fin
    have hz₀_lt : f z₀ < (⨅ x, f x) + (ε' : WithTop ℝ) := by
      refine hz₀_le.trans_lt ?_
      rw [← hm, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe]
      linarith
    obtain ⟨z_bar, -, -, hmin⟩ :=
      ekeland hd' hcomp' hhaus' htri' hd'_fst_lsc hf' hbdd hε' hz₀_lt
    refine ⟨z_bar, fun z ↦ ?_⟩
    have h := hmin z
    have hrew : ε' * d' z z_bar = ε * d z z_bar := by
      dsimp only [ε', d', r_inv]
      field_simp [hr.ne']
    rwa [hrew] at h
  · push Not at hproper
    let ⟨z_bar⟩ := ‹Nonempty X›
    exact ⟨z_bar, fun z ↦ by simp [hproper z_bar, hproper z]⟩

/-- **Weak Ekeland variational principle under Theorem 4.2's literal continuity hypotheses**
(`main.tex` lines 609–617): since right sequential $d$-continuity in the first argument implies
right sequential $d$-lower semicontinuity in the first argument, `ekeland_weak` holds a fortiori
when $d$ is right sequentially $d$-continuous in its first argument and right sequentially $d$-lower
semicontinuous in its second argument, provided `IsLocallyTriangular d r` holds for some $r > 0$. -/
theorem ekeland_weak_swapped [Nonempty X] {d : X → X → ℝ} (hd : IsDistanceFunction d)
    (hcomp : IsRightComplete d) (hhaus : IsRightHausdorff d)
    {r : ℝ} (hr : 0 < r) (htri : IsLocallyTriangular d r)
    (hd_fst_cont : ∀ x : X, IsRightSeqContinuous d (fun y ↦ (d y x : WithTop ℝ)))
    {f : X → WithTop ℝ} (hf : IsRightSeqLSC d f) (hbdd : BddBelow (range f))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z_bar : X, ∀ z : X, f z_bar ≤ f z + ((ε * d z z_bar : ℝ) : WithTop ℝ) :=
  ekeland_weak hd hcomp hhaus hr htri (fun x ↦ (hd_fst_cont x).isRightSeqLSC) hf hbdd hε

/-! ### Genuine Bregman Counterexample to Unguarded Theorems 4.1 and 4.2, and Asymmetric Witness -/

/-- **Counterexample to unguarded Theorems 4.1 and 4.2 on $(\mathbb{R}, D_4)$**: the quartic
Bregman divergence `realQuarticBregman` on $\mathbb{R}$ satisfies every standing and local
assumption of `arXiv:2504.20575v1` (it is a right complete, right Hausdorff, jointly and separately
right sequentially continuous distance function), and $f(x) = e^{-x}$ is right sequentially
continuous, bounded below by $0$, and satisfies $f(0) = 1 < \inf_{\mathbb{R}} f + 2$ (and $f(1) =
e^{-1} < \inf_{\mathbb{R}} f + 1$). Yet for $\varepsilon = 1$, *no* point $\bar{z} \in \mathbb{R}$
satisfies $f(\bar{z}) \le f(z) + D_4(z, \bar{z})$ for all $z \in \mathbb{R}$, refuting both the
unguarded strong Ekeland principle (Theorem 4.1) and the unguarded weak Ekeland principle (Theorem
4.2). -/
theorem not_ekeland_and_not_ekeland_weak_realQuarticBregman :
    let d := realQuarticBregman
    let f : ℝ → WithTop ℝ := fun x ↦ ((Real.exp (-x) : ℝ) : WithTop ℝ)
    IsDistanceFunction d ∧ IsRightComplete d ∧ IsRightHausdorff d ∧
      IsSeparatelyRightSeqContinuous d ∧ IsRightSeqLSC d f ∧ BddBelow (range f) ∧
      f 1 < (⨅ x : ℝ, f x) + ((1 : ℝ) : WithTop ℝ) ∧
      ¬ ∃ z_bar : ℝ, ∀ z : ℝ, f z_bar ≤ f z + ((1 * d z z_bar : ℝ) : WithTop ℝ) := by
  let d := realQuarticBregman
  let f : ℝ → WithTop ℝ := fun x ↦ ((Real.exp (-x) : ℝ) : WithTop ℝ)
  have hf_lsc : IsRightSeqLSC d f := by
    refine IsRightSeqContinuous.isRightSeqLSC fun x ↦ isRightSeqContinuousAt_coe_iff.mpr ?_
    intro u hu
    exact ((Real.continuous_exp.comp continuous_neg).tendsto x).comp
      (rightConvergesTo_realQuarticBregman_iff.mp hu)
  have hbdd : BddBelow (range f) :=
    bddBelow_range_withTop_iff.mpr ⟨0, fun x ↦ WithTop.coe_le_coe.mpr (Real.exp_pos (-x)).le⟩
  have hinf_eq : (⨅ x : ℝ, f x) = 0 := by
    have hnonneg : (0 : WithTop ℝ) ≤ ⨅ x : ℝ, f x :=
      le_ciInf fun x ↦ WithTop.coe_le_coe.mpr (Real.exp_pos (-x)).le
    have hle : (⨅ x : ℝ, f x) ≤ 0 := by
      by_contra hnot
      push Not at hnot
      have hfin : (⨅ x : ℝ, f x) ≠ ⊤ :=
        (lt_of_le_of_lt (ciInf_le hbdd (0 : ℝ)) (WithTop.coe_lt_top _)).ne
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hfin
      have hm_pos : 0 < m := WithTop.coe_lt_coe.mp (hm ▸ hnot)
      have hx : Real.exp (-(-Real.log (m / 2))) < m := by
        rw [neg_neg, Real.exp_log (half_pos hm_pos)]
        linarith
      have hlt : f (-Real.log (m / 2)) < ⨅ x : ℝ, f x := by
        rw [← hm]
        exact WithTop.coe_lt_coe.mpr hx
      exact (ciInf_le hbdd (-Real.log (m / 2))).not_gt hlt
    exact le_antisymm hle hnonneg
  have hf1_lt : f 1 < (⨅ x : ℝ, f x) + ((1 : ℝ) : WithTop ℝ) := by
    rw [hinf_eq, zero_add]
    change ((Real.exp (-1) : ℝ) : WithTop ℝ) < ((1 : ℝ) : WithTop ℝ)
    rw [WithTop.coe_lt_coe]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  refine ⟨isDistanceFunction_realQuarticBregman, isRightComplete_realQuarticBregman,
    isRightHausdorff_realQuarticBregman, isSeparatelyRightSeqContinuous_realQuarticBregman,
    hf_lsc, hbdd, hf1_lt, ?_⟩
  rintro ⟨z_bar, hmin⟩
  set h : ℝ := min 1 (Real.exp (-z_bar) / (6 * (z_bar ^ 2 + 1)))
  have hh_pos : 0 < h := lt_min zero_lt_one (div_pos (Real.exp_pos (-z_bar)) (by positivity))
  have hh_le_one : h ≤ 1 := min_le_left 1 _
  have hh_le_quot : h ≤ Real.exp (-z_bar) / (6 * (z_bar ^ 2 + 1)) := min_le_right 1 _
  have hexp_h_bound : Real.exp (-h) ≤ 1 - h / 2 := by
    have h1 : h + 1 ≤ Real.exp h := Real.add_one_le_exp h
    have h2 : (h + 1) * Real.exp (-h) ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-h)).le
      rw [Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos h).ne'] at hmul
      rwa [Real.exp_neg]
    nlinarith [Real.exp_pos (-h)]
  have hexp_split : Real.exp (-(z_bar + h)) = Real.exp (-z_bar) * Real.exp (-h) := by
    rw [neg_add, Real.exp_add]
  have hbreg_bound :
      realQuarticBregman (z_bar + h) z_bar ≤ (5 / 2 : ℝ) * (z_bar ^ 2 + 1) * h ^ 2 := by
    rw [realQuarticBregman_eq]
    have hid :
        (z_bar + h) ^ 4 / 4 - z_bar ^ 4 / 4 - z_bar ^ 3 * (z_bar + h - z_bar) =
          h ^ 2 * (6 * z_bar ^ 2 + 4 * z_bar * h + h ^ 2) / 4 := by ring
    rw [hid]
    have hquad : 6 * z_bar ^ 2 + 4 * z_bar * h + h ^ 2 ≤ 10 * (z_bar ^ 2 + 1) := by
      nlinarith [sq_nonneg (z_bar - 1), sq_nonneg (z_bar + 1), sq_nonneg h]
    nlinarith [sq_nonneg h]
  have hstep_quad : (5 / 2 : ℝ) * (z_bar ^ 2 + 1) * h ^ 2 < Real.exp (-z_bar) * (h / 2) := by
    have hmul : 6 * (z_bar ^ 2 + 1) * h ≤ Real.exp (-z_bar) :=
      (le_div_iff₀' (by positivity)).mp hh_le_quot
    have hpos_term : 0 < (z_bar ^ 2 + 1) * h ^ 2 := by positivity
    nlinarith [hh_pos]
  have hexp_prod : Real.exp (-z_bar) * Real.exp (-h) ≤ Real.exp (-z_bar) * (1 - h / 2) :=
    mul_le_mul_of_nonneg_left hexp_h_bound (Real.exp_pos (-z_bar)).le
  have hlin_exp :
      Real.exp (-z_bar) * (1 - h / 2) + Real.exp (-z_bar) * (h / 2) = Real.exp (-z_bar) := by ring
  have hcontra := hmin (z_bar + h)
  simp only [one_mul, ← WithTop.coe_add, WithTop.coe_le_coe] at hcontra
  rw [hexp_split] at hcontra
  linarith

/-- Genuinely non-symmetric, globally non-triangular distance
$d_{\mathrm{loc}}(x, y) = |x - y| + \max(0, x - y - 1)$ on $\mathbb{R}$, which coincides with
$|x - y|$ at distances $\le 1$ and therefore satisfies `IsLocallyTriangular asymLocalDist 1`. -/
def asymLocalDist (x y : ℝ) : ℝ :=
  |x - y| + max 0 (x - y - 1)

theorem asymLocalDist_def (x y : ℝ) :
    asymLocalDist x y = |x - y| + max 0 (x - y - 1) := rfl

@[simp, grind =]
theorem asymLocalDist_apply (x y : ℝ) :
    asymLocalDist x y = |x - y| + max 0 (x - y - 1) := rfl

theorem isDistanceFunction_asymLocalDist : IsDistanceFunction asymLocalDist := by
  refine ⟨fun x y ↦ add_nonneg (abs_nonneg _) (le_max_left 0 _), fun x y ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · rw [asymLocalDist_apply] at h
    have habs : |x - y| = 0 :=
      le_antisymm (by linarith [le_max_left (0 : ℝ) (x - y - 1)]) (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp habs)
  · subst h; simp

theorem not_symm_asymLocalDist : ¬ ∀ x y : ℝ, asymLocalDist x y = asymLocalDist y x := by
  intro h
  have h20 := h 2 0
  simp only [asymLocalDist_apply] at h20
  norm_num at h20

theorem not_triangle_asymLocalDist :
    ¬ ∀ x y z : ℝ, asymLocalDist x z ≤ asymLocalDist x y + asymLocalDist y z := by
  intro h
  have h210 := h 2 1 0
  simp only [asymLocalDist_apply] at h210
  norm_num at h210

theorem isLocallyTriangular_asymLocalDist : IsLocallyTriangular asymLocalDist 1 := by
  intro x y z hlt
  have hxy : |x - y| ≤ asymLocalDist x y := le_add_of_nonneg_right (le_max_left 0 _)
  have hyz : |y - z| ≤ asymLocalDist y z := le_add_of_nonneg_right (le_max_left 0 _)
  have hxz_abs : |x - z| ≤ |x - y| + |y - z| := abs_sub_le x y z
  have hxz_le_one : x - z ≤ 1 := (le_abs_self (x - z)).trans (hxz_abs.trans (by linarith))
  have hmax : max 0 (x - z - 1) = 0 := max_eq_left (by linarith)
  rw [asymLocalDist_apply, hmax, add_zero]
  linarith

theorem rightConvergesTo_asymLocalDist_iff {u : ℕ → ℝ} {x : ℝ} :
    RightConvergesTo asymLocalDist u x ↔ Tendsto u atTop (𝓝 x) := by
  constructor
  · intro hu
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) (fun i ↦ ?_) hu)
    rw [Real.dist_eq, abs_sub_comm]
    exact le_add_of_nonneg_right (le_max_left 0 _)
  · intro hu
    have hcont : Continuous (fun y : ℝ ↦ asymLocalDist x y) := by
      unfold asymLocalDist; fun_prop
    have hlim := (hcont.tendsto x).comp hu
    rwa [isDistanceFunction_asymLocalDist.self x] at hlim

theorem isRightHausdorff_asymLocalDist : IsRightHausdorff asymLocalDist :=
  fun _ _ _ hx hy ↦ tendsto_nhds_unique
    (rightConvergesTo_asymLocalDist_iff.mp hx) (rightConvergesTo_asymLocalDist_iff.mp hy)

theorem isRightComplete_asymLocalDist : IsRightComplete asymLocalDist := by
  intro u hu
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := isRightCauchySeq_iff_eps.mp hu (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmN : dist (u m) (u N) < ε / 2 :=
      (le_add_of_nonneg_right (le_max_left 0 _)).trans_lt (hN N le_rfl m hm)
    have hnN : dist (u n) (u N) < ε / 2 :=
      (le_add_of_nonneg_right (le_max_left 0 _)).trans_lt (hN N le_rfl n hn)
    calc dist (u m) (u n)
        ≤ dist (u m) (u N) + dist (u n) (u N) := dist_triangle_right _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hmN hnN
      _ = ε := add_halves ε
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨x, rightConvergesTo_asymLocalDist_iff.mpr hx⟩

theorem isJointlyRightSeqContinuous_asymLocalDist :
    IsJointlyRightSeqContinuous asymLocalDist := by
  intro u v x y hu hv
  have hcont : Continuous (fun p : ℝ × ℝ ↦ asymLocalDist p.1 p.2) := by
    unfold asymLocalDist; fun_prop
  exact (hcont.tendsto (x, y)).comp
    ((rightConvergesTo_asymLocalDist_iff.mp hu).prodMk_nhds
      (rightConvergesTo_asymLocalDist_iff.mp hv))

/-- Intended-domain non-vacuity witness for `ekeland` on $(\mathbb{R}, d_{\mathrm{loc}})$ (a
genuinely non-symmetric, globally non-triangular distance space) with $f(x) = e^{-x}$ (which has
no global minimum on $\mathbb{R}$). -/
theorem ekeland_asymLocalDist_witness :
    let d := asymLocalDist
    let f : ℝ → WithTop ℝ := fun x ↦ ((Real.exp (-x) : ℝ) : WithTop ℝ)
    (¬ ∀ x y : ℝ, d x y = d y x) ∧
    (¬ ∀ x y z : ℝ, d x z ≤ d x y + d y z) ∧
    ∃ z_bar : ℝ,
      d z_bar 1 ≤ 1 ∧
      f z_bar + ((1 * d z_bar 1 : ℝ) : WithTop ℝ) ≤ f 1 ∧
      ∀ z : ℝ, f z_bar ≤ f z + ((1 * d z z_bar : ℝ) : WithTop ℝ) := by
  refine ⟨not_symm_asymLocalDist, not_triangle_asymLocalDist, ?_⟩
  let f : ℝ → WithTop ℝ := fun x ↦ ((Real.exp (-x) : ℝ) : WithTop ℝ)
  have hf_lsc : IsRightSeqLSC asymLocalDist f := by
    refine IsRightSeqContinuous.isRightSeqLSC fun x ↦ isRightSeqContinuousAt_coe_iff.mpr ?_
    intro u hu
    exact ((Real.continuous_exp.comp continuous_neg).tendsto x).comp
      (rightConvergesTo_asymLocalDist_iff.mp hu)
  have hbdd : BddBelow (range f) :=
    bddBelow_range_withTop_iff.mpr ⟨0, fun x ↦ WithTop.coe_le_coe.mpr (Real.exp_pos (-x)).le⟩
  have hinf_eq : (⨅ x : ℝ, f x) = 0 := by
    have hnonneg : (0 : WithTop ℝ) ≤ ⨅ x : ℝ, f x :=
      le_ciInf fun x ↦ WithTop.coe_le_coe.mpr (Real.exp_pos (-x)).le
    have hle : (⨅ x : ℝ, f x) ≤ 0 := by
      by_contra hnot
      push Not at hnot
      have hfin : (⨅ x : ℝ, f x) ≠ ⊤ :=
        (lt_of_le_of_lt (ciInf_le hbdd (0 : ℝ)) (WithTop.coe_lt_top _)).ne
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hfin
      have hm_pos : 0 < m := WithTop.coe_lt_coe.mp (hm ▸ hnot)
      have hx : Real.exp (-(-Real.log (m / 2))) < m := by
        rw [neg_neg, Real.exp_log (half_pos hm_pos)]
        linarith
      have hlt : f (-Real.log (m / 2)) < ⨅ x : ℝ, f x := by
        rw [← hm]
        exact WithTop.coe_lt_coe.mpr hx
      exact (ciInf_le hbdd (-Real.log (m / 2))).not_gt hlt
    exact le_antisymm hle hnonneg
  have hf1_lt : f 1 < (⨅ x : ℝ, f x) + ((1 : ℝ) : WithTop ℝ) := by
    rw [hinf_eq, zero_add]
    exact WithTop.coe_lt_coe.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hd_sep := (isJointlyRightSeqContinuous_asymLocalDist.isSeparatelyRightSeqContinuous
    isDistanceFunction_asymLocalDist).isSeparatelyRightSeqLSC
  exact ekeland isDistanceFunction_asymLocalDist isRightComplete_asymLocalDist
    isRightHausdorff_asymLocalDist isLocallyTriangular_asymLocalDist hd_sep.2
    hf_lsc hbdd zero_lt_one hf1_lt

end LocalTriangleAndEkeland

end Papers.arxiv_2504_20575
