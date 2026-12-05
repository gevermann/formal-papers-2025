module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natthaya Boonyam, Parin Chaipunya, Poom Kumam, "Variational principles using a non-symmetric
non-triangular distance", arXiv:2504.20575 (v1), https://arxiv.org/abs/2504.20575v1. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2504_20575/README.md. -/

public import Papers.arxiv_2504_20575.Ekeland

/-!
# Equilibrium Problems via Non-Symmetric Non-Triangular Distances

Formalization of Section 6 of *Variational principles using a non-symmetric non-triangular
distance* (`arXiv:2504.20575v1`), defining the equilibrium solution set $\mathrm{ep}(F, C)$,
proving the equilibrium existence theorem (`main.tex` lines 679–702) both directly from right
sequential $d$-compactness and via the paper's Ekeland-sequence approximation method, and
instantiating it on $([0, 1], D_4)$ with a non-potential bifunction.

## Main declarations

- `Papers.arxiv_2504_20575.equilibriumSet`: equilibrium solution set
  $\mathrm{ep}(F, C) := \{x \in C \mid \forall y \in C,\, 0 \le F(x, y)\}$ (`main.tex` line 673).
- `Papers.arxiv_2504_20575.equilibrium_existence`: existence of an equilibrium point in
  $\mathrm{ep}(F, X)$ (`main.tex` lines 679–687) on any nonempty right complete, right Hausdorff,
  separately right sequentially $d$-continuous, right sequentially $d$-compact distance space
  $(X, d)$ for any bifunction $F \colon X \times X \to \mathbb{R}$ right sequentially $d$-upper
  semicontinuous in its first argument and satisfying $F(x, y) \ge \varphi(y) - \varphi(x)$ for a
  bounded-below right sequentially $d$-lower semicontinuous function $\varphi \colon X \to
  \mathbb{R}$.
- `Papers.arxiv_2504_20575.equilibrium_existence_via_ekeland`: proof of the equilibrium
  existence theorem via the paper's sequence of $\varepsilon_i$-approximate Ekeland solutions
  (`main.tex` lines 688–702) when `IsLocallyTriangular d r` holds for some $r > 0$.
- `Papers.arxiv_2504_20575.equilibrium_realQuarticBregman_witness`: intended-domain non-vacuity
  witness on $([0, 1], D_4)$ with the non-potential bifunction $F(x, y) = (y - x)(1 + x^2)$.

## Source correspondence

Read against `main.tex` (`arXiv:2504.20575v1`):

- Section 6, equilibrium problem & solution set (`\eqref{eqn: equilibrium problem}`, `main.tex`
  lines 669–673): `Papers.arxiv_2504_20575.equilibriumSet`.
- Section 6, Theorem 6.1 (`main.tex` lines 679–702):
  `Papers.arxiv_2504_20575.equilibrium_existence`,
  `Papers.arxiv_2504_20575.equilibrium_existence_via_ekeland`.

## Formalization Notes

- None. (Theorem 6.1 holds unconditionally on any nonempty space under its stated hypotheses; note
  a minor typographical omission of the subscript $i$ on $\varepsilon_i$ in `main.tex` line 692.)
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_20575

section EquilibriumProblem

variable {X : Type*}

/-- Solution set $\mathrm{ep}(F, C) := \{x \in C \mid \forall y \in C,\, 0 \le F(x, y)\}$ of the
equilibrium problem associated with a bifunction $F \colon X \times X \to \mathbb{R}$ over a
constraint set $C \subseteq X$ (`main.tex` line 673). -/
def equilibriumSet (F : X → X → ℝ) (C : Set X) : Set X :=
  {x ∈ C | ∀ y ∈ C, 0 ≤ F x y}

theorem equilibriumSet_def (F : X → X → ℝ) (C : Set X) :
    equilibriumSet F C = {x ∈ C | ∀ y ∈ C, 0 ≤ F x y} := rfl

@[simp, grind =]
theorem mem_equilibriumSet_iff {F : X → X → ℝ} {C : Set X} {x : X} :
    x ∈ equilibriumSet F C ↔ x ∈ C ∧ ∀ y ∈ C, 0 ≤ F x y := Iff.rfl

/-- **Existence theorem for equilibrium problems** (`main.tex` lines 679–687): on a nonempty
right complete, right Hausdorff, separately right sequentially $d$-continuous, right sequentially
$d$-compact distance space $(X, d)$, if a bifunction $F \colon X \times X \to \mathbb{R}$ is right
sequentially $d$-upper semicontinuous in its first argument and satisfies
$F(x, y) \ge \varphi(y) - \varphi(x)$ for some bounded-below right sequentially $d$-lower
semicontinuous function $\varphi \colon X \to \mathbb{R}$, then $\mathrm{ep}(F, X) \ne \emptyset$.
-/
theorem equilibrium_existence [Nonempty X] {d : X → X → ℝ}
    (_hd : IsDistanceFunction d) (_hcomp : IsRightComplete d) (_hhaus : IsRightHausdorff d)
    (_hd_cont : IsSeparatelyRightSeqContinuous d)
    {F : X → X → ℝ} (_hF_usc : ∀ y : X, IsRightSeqUSC d (fun x ↦ (F x y : WithTop ℝ)))
    {φ : X → ℝ} (hφ_lsc : IsRightSeqLSC d (fun x ↦ (φ x : WithTop ℝ)))
    (hφ_bdd : BddBelow (range φ))
    (hlow : ∀ x y : X, φ y - φ x ≤ F x y)
    (hcompact : IsRightSeqCompact d univ) :
    (equilibriumSet F univ).Nonempty := by
  classical
  have hne_range : (range φ).Nonempty := range_nonempty φ
  -- Construct a minimizing sequence `(x_i)` for `φ` on `X`.
  have hex_seq : ∀ i : ℕ, ∃ x : X, φ x < sInf (range φ) + 1 / ((i : ℝ) + 1) := by
    intro i
    have hpos : 0 < 1 / ((i : ℝ) + 1) := by positivity
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ :=
      exists_lt_of_csInf_lt hne_range (lt_add_of_pos_right _ hpos)
    exact ⟨x, hx⟩
  let x_seq : ℕ → X := fun i ↦ (hex_seq i).choose
  have hx_seq_lt : ∀ i : ℕ, φ (x_seq i) < sInf (range φ) + 1 / ((i : ℝ) + 1) :=
    fun i ↦ (hex_seq i).choose_spec
  -- Extract a right `d`-convergent subsequence `(x_{ψ k}) → x_bar`.
  obtain ⟨ψ, hψ_mono, x_bar, -, hx_conv⟩ := hcompact x_seq (fun _ ↦ trivial)
  -- Show `φ x_bar ≤ sInf (range φ)` via `hφ_lsc`.
  have hx_sub_lt : ∀ k : ℕ, φ (x_seq (ψ k)) < sInf (range φ) + 1 / ((k : ℝ) + 1) := by
    intro k
    have hk_cast : (k : ℝ) ≤ (ψ k : ℝ) := Nat.cast_le.mpr (hψ_mono.id_le k)
    have hk_le : (k : ℝ) + 1 ≤ (ψ k : ℝ) + 1 := by linarith
    have hdiv : 1 / ((ψ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hk_le
    linarith [hx_seq_lt (ψ k)]
  have hlim_rhs : Tendsto (fun k : ℕ ↦ ((sInf (range φ) + 1 / ((k : ℝ) + 1) : ℝ) : EReal))
      atTop (𝓝 ((sInf (range φ) : ℝ) : EReal)) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hsum : Tendsto (fun k : ℕ ↦ sInf (range φ) + 1 / ((k : ℝ) + 1))
        atTop (𝓝 (sInf (range φ))) := by
      simpa using tendsto_const_nhds.add h0
    exact (continuous_toEReal.tendsto _).comp
      (WithTop.continuous_coe.continuousAt.tendsto.comp hsum)
  have hliminf_le : liminf (fun k : ℕ ↦ toEReal ((φ (x_seq (ψ k)) : ℝ) : WithTop ℝ)) atTop ≤
      ((sInf (range φ) : ℝ) : EReal) :=
    (liminf_le_liminf (Eventually.of_forall fun k ↦
      EReal.coe_le_coe_iff.mpr (hx_sub_lt k).le)).trans_eq hlim_rhs.liminf_eq
  have hφ_bar_le_inf : φ x_bar ≤ sInf (range φ) := by
    have hlsc := (hφ_lsc x_bar hx_conv).trans hliminf_le
    rw [toEReal_coe] at hlsc
    exact EReal.coe_le_coe_iff.mp hlsc
  refine ⟨x_bar, mem_equilibriumSet_iff.mpr ⟨trivial, fun y _ ↦ ?_⟩⟩
  have hinf_le_y : sInf (range φ) ≤ φ y := csInf_le hφ_bdd (mem_range_self y)
  linarith [hlow x_bar y]

/-- **Ekeland-sequence approximation proof of Theorem 6.1** (`main.tex` lines 688–702): when `d`
additionally admits a local triangle threshold `IsLocallyTriangular d r` ($r > 0$), applying
`ekeland_weak` with $\varepsilon_i = 1 / (i + 1)$ produces a sequence $(x_i)$ satisfying
$F(x_i, y) \ge -\varepsilon_i d(y, x_i)$, any right $d$-convergent subsequence limit $\bar{x}$ of
which lies in $\mathrm{ep}(F, X)$. -/
theorem equilibrium_existence_via_ekeland [Nonempty X] {d : X → X → ℝ}
    (hd : IsDistanceFunction d) (hcomp : IsRightComplete d) (hhaus : IsRightHausdorff d)
    {r : ℝ} (hr : 0 < r) (htri : IsLocallyTriangular d r)
    (hd_cont : IsSeparatelyRightSeqContinuous d)
    {F : X → X → ℝ} (hF_usc : ∀ y : X, IsRightSeqUSC d (fun x ↦ (F x y : WithTop ℝ)))
    {φ : X → ℝ} (hφ_lsc : IsRightSeqLSC d (fun x ↦ (φ x : WithTop ℝ)))
    (hφ_bdd : BddBelow (range φ))
    (hlow : ∀ x y : X, φ y - φ x ≤ F x y)
    (hcompact : IsRightSeqCompact d univ) :
    (equilibriumSet F univ).Nonempty := by
  classical
  have hd_fst_lsc : ∀ x : X, IsRightSeqLSC d (fun y ↦ (d y x : WithTop ℝ)) :=
    (hd_cont.isSeparatelyRightSeqLSC).2
  have hφ_bdd_top : BddBelow (range (fun x : X ↦ (φ x : WithTop ℝ))) :=
    bddBelow_range_withTop_iff.mpr (by
      obtain ⟨m, hm⟩ := hφ_bdd
      exact ⟨m, fun x ↦ WithTop.coe_le_coe.mpr (hm (mem_range_self x))⟩)
  let ε : ℕ → ℝ := fun i ↦ 1 / ((i : ℝ) + 1)
  have hε_pos : ∀ i : ℕ, 0 < ε i := fun i ↦ by dsimp only [ε]; positivity
  have hex_ek : ∀ i : ℕ, ∃ x : X, ∀ y : X, -(ε i * d y x) ≤ F x y := by
    intro i
    obtain ⟨x_i, hmin⟩ :=
      ekeland_weak hd hcomp hhaus hr htri hd_fst_lsc hφ_lsc hφ_bdd_top (hε_pos i)
    refine ⟨x_i, fun y ↦ ?_⟩
    have hmi := hmin y
    rw [← WithTop.coe_add, WithTop.coe_le_coe] at hmi
    linarith [hlow x_i y]
  let x_seq : ℕ → X := fun i ↦ (hex_ek i).choose
  have hx_approx : ∀ (i : ℕ) (y : X), -(ε i * d y (x_seq i)) ≤ F (x_seq i) y :=
    fun i ↦ (hex_ek i).choose_spec
  obtain ⟨ψ, hψ_mono, x_bar, -, hx_conv⟩ := hcompact x_seq (fun _ ↦ trivial)
  refine ⟨x_bar, mem_equilibriumSet_iff.mpr ⟨trivial, fun y _ ↦ ?_⟩⟩
  have hε_sub_lim : Tendsto (fun k : ℕ ↦ ε (ψ k)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop
  have hd_sub_lim : Tendsto (fun k : ℕ ↦ d y (x_seq (ψ k))) atTop (𝓝 (d y x_bar)) :=
    (isRightSeqContinuousAt_coe_iff.mp (hd_cont.1 y x_bar)) hx_conv
  have hneg_lim : Tendsto (fun k : ℕ ↦ -((ε (ψ k) * d y (x_seq (ψ k)) : ℝ))) atTop
      (𝓝 (-(0 * d y x_bar))) :=
    (hε_sub_lim.mul hd_sub_lim).neg
  rw [zero_mul, neg_zero] at hneg_lim
  have hlimsup_le : limsup (fun k : ℕ ↦ toEReal ((F (x_seq (ψ k)) y : ℝ) : WithTop ℝ)) atTop ≤
      toEReal ((F x_bar y : ℝ) : WithTop ℝ) :=
    hF_usc y x_bar hx_conv
  have hzero_le_limsup : (0 : EReal) ≤
      limsup (fun k : ℕ ↦ toEReal ((F (x_seq (ψ k)) y : ℝ) : WithTop ℝ)) atTop := by
    have hlim_ereal : Tendsto
        (fun k : ℕ ↦ toEReal ((-((ε (ψ k) * d y (x_seq (ψ k)))) : ℝ) : WithTop ℝ))
        atTop (𝓝 (0 : EReal)) :=
      (continuous_toEReal.tendsto _).comp
        (WithTop.continuous_coe.continuousAt.tendsto.comp hneg_lim)
    have hinf_le :
        liminf (fun k : ℕ ↦ toEReal ((-((ε (ψ k) * d y (x_seq (ψ k)))) : ℝ) : WithTop ℝ))
          atTop ≤
        liminf (fun k : ℕ ↦ toEReal ((F (x_seq (ψ k)) y : ℝ) : WithTop ℝ)) atTop :=
      liminf_le_liminf
        (Eventually.of_forall fun k ↦ EReal.coe_le_coe_iff.mpr (hx_approx (ψ k) y))
    have hinf_le_sup :
        liminf (fun k : ℕ ↦ toEReal ((F (x_seq (ψ k)) y : ℝ) : WithTop ℝ)) atTop ≤
        limsup (fun k : ℕ ↦ toEReal ((F (x_seq (ψ k)) y : ℝ) : WithTop ℝ)) atTop :=
      liminf_le_limsup
    exact hlim_ereal.liminf_eq.symm.trans_le (hinf_le.trans hinf_le_sup)
  have hle_ereal : (0 : EReal) ≤ ((F x_bar y : ℝ) : EReal) := by
    have h := hzero_le_limsup.trans hlimsup_le
    rwa [toEReal_coe] at h
  exact EReal.coe_le_coe_iff.mp hle_ereal

/-- Intended-domain non-vacuity witness for `equilibrium_existence` on $([0, 1], D_4)$ (a
genuinely non-symmetric, non-triangular right sequentially compact Bregman space) with the
non-potential bifunction $F(x, y) = (y - x) + (y - x)^2 \ge y - x$. -/
theorem equilibrium_realQuarticBregman_witness :
    let C : Set ℝ := Icc 0 1
    let d := restrictDist C realQuarticBregman
    let F : C → C → ℝ := fun x y ↦ (y.1 - x.1) + (y.1 - x.1) ^ 2
    (¬ ∀ x y : C, d x y = d y x) ∧
    (¬ ∀ x y z : C, d x z ≤ d x y + d y z) ∧
    (equilibriumSet F univ).Nonempty := by
  let C : Set ℝ := Icc (0 : ℝ) 1
  let d := restrictDist C realQuarticBregman
  let F : C → C → ℝ := fun x y ↦ (y.1 - x.1) + (y.1 - x.1) ^ 2
  let φ : C → ℝ := fun x ↦ x.1
  let _ : Nonempty C := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩⟩
  have hnot_symm : ¬ ∀ x y : C, d x y = d y x := by
    intro h
    have h01 := h ⟨0, left_mem_Icc.mpr zero_le_one⟩ ⟨1, right_mem_Icc.mpr zero_le_one⟩
    dsimp only [d] at h01
    rw [restrictDist_apply, restrictDist_apply, realQuarticBregman_eq, realQuarticBregman_eq] at h01
    norm_num at h01
  have hnot_tri : ¬ ∀ x y z : C, d x z ≤ d x y + d y z := by
    intro h
    have hhalf : (1 / 2 : ℝ) ∈ C := ⟨by norm_num, by norm_num⟩
    have h1 := h ⟨1, right_mem_Icc.mpr zero_le_one⟩ ⟨1 / 2, hhalf⟩
      ⟨0, left_mem_Icc.mpr zero_le_one⟩
    dsimp only [d] at h1
    rw [restrictDist_apply, restrictDist_apply, restrictDist_apply,
      realQuarticBregman_eq, realQuarticBregman_eq, realQuarticBregman_eq] at h1
    norm_num at h1
  have hC_closed : IsRightSeqClosed realQuarticBregman C := by
    intro u x hu hconv
    exact isClosed_Icc.mem_of_tendsto (rightConvergesTo_realQuarticBregman_iff.mp hconv)
      (Eventually.of_forall hu)
  have hd_dist : IsDistanceFunction d :=
    isDistanceFunction_restrictDist isDistanceFunction_realQuarticBregman
  have hd_comp : IsRightComplete d :=
    isRightComplete_restrictDist isRightComplete_realQuarticBregman hC_closed
  have hd_haus : IsRightHausdorff d :=
    isRightHausdorff_restrictDist isRightHausdorff_realQuarticBregman
  have hd_cont : IsSeparatelyRightSeqContinuous d :=
    (isJointlyRightSeqContinuous_restrictDist
      isJointlyRightSeqContinuous_realQuarticBregman).isSeparatelyRightSeqContinuous hd_dist
  have hF_usc : ∀ y : C, IsRightSeqUSC d (fun x ↦ (F x y : WithTop ℝ)) := by
    intro y x
    refine IsRightSeqContinuousAt.isRightSeqUSCAt fun u hu ↦ ?_
    have hu' : Tendsto u atTop (𝓝 x) := tendsto_subtype_rng.mpr
      (rightConvergesTo_realQuarticBregman_iff.mp (rightConvergesTo_restrictDist_iff.mp hu))
    have hcont : Continuous (fun z : C ↦ ((F z y : ℝ) : WithTop ℝ)) := by
      refine WithTop.continuous_coe.comp ?_
      dsimp only [F]
      fun_prop
    exact (hcont.tendsto x).comp hu'
  have hφ_lsc : IsRightSeqLSC d (fun x ↦ (φ x : WithTop ℝ)) := by
    intro x
    refine IsRightSeqContinuousAt.isRightSeqLSCAt fun u hu ↦ ?_
    have hu' : Tendsto u atTop (𝓝 x) := tendsto_subtype_rng.mpr
      (rightConvergesTo_realQuarticBregman_iff.mp (rightConvergesTo_restrictDist_iff.mp hu))
    have hcont : Continuous (fun z : C ↦ ((φ z : ℝ) : WithTop ℝ)) :=
      WithTop.continuous_coe.comp continuous_subtype_val
    exact (hcont.tendsto x).comp hu'
  have hφ_bdd : BddBelow (range φ) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; exact x.2.1⟩
  have hlow : ∀ x y : C, φ y - φ x ≤ F x y := by
    intro x y
    dsimp only [φ, F]
    nlinarith [sq_nonneg (y.1 - x.1)]
  have hcompact : IsRightSeqCompact d univ :=
    isRightSeqCompact_univ_restrictDist isRightSeqCompact_Icc_realQuarticBregman
  exact ⟨hnot_symm, hnot_tri,
    equilibrium_existence hd_dist hd_comp hd_haus hd_cont hF_usc hφ_lsc hφ_bdd hlow hcompact⟩

end EquilibriumProblem

end Papers.arxiv_2504_20575
