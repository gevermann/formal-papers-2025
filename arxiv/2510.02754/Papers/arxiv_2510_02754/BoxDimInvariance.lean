module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lai Jiang, Xiao-Hui Li, Zhen Liang, Huo-Jun
   Ruan, "Box dimension of the graphs of recurrent fractal interpolation functions",
   arXiv:2510.02754, https://arxiv.org/abs/2510.02754. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02754.BoxDimOscillation
public import Papers.arxiv_2510_02754.MatrixTheory

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Oscillation Transfer, Box Dimension Invariance, and Complement Estimates

Formalizes Sections 4.2 and 4.3 of `RFIF-JLLR-1002.tex`: oscillation transfer under the
contraction maps $L_n$ (`lem:3-osci-1`, `eq:Lem4-3-1`), box-dimension invariance of $\Gamma f|_J$
under $L_n$ (`lem:box-pass`, `cor:box-pass`), and the complement upper box dimension sequence
$\overline{\lambda}_{r, k}$ (`lem:box-up-eks`).

## Main declarations

- `Papers.arxiv_2510_02754.GenAffineRFIF.gridDomainLeft`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.gridDomainRight`
- `Papers.arxiv_2510_02754.GenAffineRFIF.oscillation_image_L_sub`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.oscSum_image_L_bounds`
- `Papers.arxiv_2510_02754.GenAffineRFIF.lowerBoxDim_graph_image_L_le`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.upperBoxDim_graph_image_L_le`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.boxDim_graph_image_L_eq_of_ne_zero`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.boxDim_graph_image_L_eq_of_pos`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.upperBoxDim_graph_gridInterval_le_gridDomain`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.boxDim_graph_gridInterval_eq_gridDomain_of_ne_zero`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.boxDim_graph_gridInterval_eq_gridDomain_of_pos`
- `Papers.arxiv_2510_02754.GenAffineRFIF.upperLambda`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.one_le_upperLambda`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.upperLambda_le_two`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.upperLambda_succ_le_zero`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.upperBoxDim_graph_basicSet_one_sdiff_eq_upperLambda`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.upperBoxDim_graph_basicSet_one_sdiff_le`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.upperLambda_eq_of_ne_zero`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.upperLambda_eq_of_pos`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.upperLambda_zero_eq_one_of_basicSet_eq`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.upperLambda_zero_le_of_forall`

## Source correspondence

- `RFIF-JLLR-1002.tex`:
  - Section 4.2 (`L1061-L1203`): `lem:3-osci-1`, `eq:Lem4-3-1`, `lem:box-pass`, `cor:box-pass`
  - Section 4.3 (`L1214-L1265`): `upperLambda`, `lem:box-up-eks`
-/

public section

namespace Papers.arxiv_2510_02754

open Filter Metric Set
open scoped ENNReal NNReal Topology

namespace GenAffineRFIF

section GridDomainEndpoints

/-- Left endpoint of `g.gridDomain r m i`. -/
noncomputable def gridDomainLeft (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) : ℝ :=
  if 0 < g.a (g.gridOwner r m i) then
    g.toRFIFData.domainMapInv (g.gridOwner r m i) (g.gridLeft r m i)
  else g.toRFIFData.domainMapInv (g.gridOwner r m i) (g.gridRight r m i)

/-- Right endpoint of `g.gridDomain r m i`. -/
noncomputable def gridDomainRight (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) : ℝ :=
  if 0 < g.a (g.gridOwner r m i) then
    g.toRFIFData.domainMapInv (g.gridOwner r m i) (g.gridRight r m i)
  else g.toRFIFData.domainMapInv (g.gridOwner r m i) (g.gridLeft r m i)

/-- Definitional unfolding of `gridDomainLeft`. -/
lemma gridDomainLeft_def (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) :
    g.gridDomainLeft r m i =
      if 0 < g.a (g.gridOwner r m i) then
        g.toRFIFData.domainMapInv (g.gridOwner r m i) (g.gridLeft r m i)
      else g.toRFIFData.domainMapInv (g.gridOwner r m i) (g.gridRight r m i) := by rfl

/-- Definitional unfolding of `gridDomainRight`. -/
lemma gridDomainRight_def (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) :
    g.gridDomainRight r m i =
      if 0 < g.a (g.gridOwner r m i) then
        g.toRFIFData.domainMapInv (g.gridOwner r m i) (g.gridRight r m i)
      else g.toRFIFData.domainMapInv (g.gridOwner r m i) (g.gridLeft r m i) := by rfl

/-- Representation `gridDomain r m i = Icc (gridDomainLeft r m i) (gridDomainRight r m i)` and
strict endpoint order `gridDomainLeft r m i < gridDomainRight r m i`. -/
theorem gridDomain_eq_Icc_and_lt (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) :
    g.gridDomain r m i = Icc (g.gridDomainLeft r m i) (g.gridDomainRight r m i) ∧
      g.gridDomainLeft r m i < g.gridDomainRight r m i := by
  let n := g.gridOwner r m i
  have hlt_I : g.gridLeft r m i < g.gridRight r m i := g.gridLeft_lt_gridRight r m i
  have hsub_I : g.gridInterval r m i ⊆ g.subinterval n := g.gridInterval_subset_subinterval r m i
  have hl_mem : g.gridLeft r m i ∈ g.subinterval n := by
    refine hsub_I ?_; rw [g.gridInterval_eq_Icc]; exact left_mem_Icc.mpr hlt_I.le
  have hr_mem : g.gridRight r m i ∈ g.subinterval n := by
    refine hsub_I ?_; rw [g.gridInterval_eq_Icc]; exact right_mem_Icc.mpr hlt_I.le
  have hL_inv_l := g.toRFIFData.domainMap_domainMapInv n hl_mem
  have hL_inv_r := g.toRFIFData.domainMap_domainMapInv n hr_mem
  have him_dom : g.L n '' g.gridDomain r m i = g.gridInterval r m i := g.image_L_gridDomain r m i
  have hdom_sub : g.gridDomain r m i ⊆ g.domainInterval n :=
    g.gridDomain_subset_domainInterval r m i
  rw [gridDomainLeft_def, gridDomainRight_def]
  dsimp only [n] at *
  rcases g.domainMap_cases (g.gridOwner r m i) with ⟨ha, _, _, _⟩ | ⟨ha, _, _, _⟩
  · have hite1 : (if 0 < g.a (g.gridOwner r m i) then
          g.toRFIFData.domainMapInv (g.gridOwner r m i) (g.gridLeft r m i)
        else g.toRFIFData.domainMapInv (g.gridOwner r m i) (g.gridRight r m i)) =
        g.toRFIFData.domainMapInv (g.gridOwner r m i) (g.gridLeft r m i) :=
      ite_eq_left_iff.mpr fun h ↦ absurd ha h
    have hite2 : (if 0 < g.a (g.gridOwner r m i) then
          g.toRFIFData.domainMapInv (g.gridOwner r m i) (g.gridRight r m i)
        else g.toRFIFData.domainMapInv (g.gridOwner r m i) (g.gridLeft r m i)) =
        g.toRFIFData.domainMapInv (g.gridOwner r m i) (g.gridRight r m i) :=
      ite_eq_left_iff.mpr fun h ↦ absurd ha h
    rw [hite1, hite2]
    have hlt_u : g.toRFIFData.domainMapInv n (g.gridLeft r m i) <
        g.toRFIFData.domainMapInv n (g.gridRight r m i) := by
      by_contra hge; rw [not_lt] at hge
      have hL_le : g.L n (g.toRFIFData.domainMapInv n (g.gridRight r m i)) ≤
          g.L n (g.toRFIFData.domainMapInv n (g.gridLeft r m i)) := by
        rw [g.hL_eq, g.hL_eq]; nlinarith
      rw [hL_inv_l, hL_inv_r] at hL_le; linarith
    have him_eq : g.L n '' Icc (g.toRFIFData.domainMapInv n (g.gridLeft r m i))
        (g.toRFIFData.domainMapInv n (g.gridRight r m i)) = g.gridInterval r m i := by
      rw [g.image_L_Icc, ite_eq_left_iff.mpr fun h ↦ absurd ha h, hL_inv_l, hL_inv_r,
        g.gridInterval_eq_Icc]
    have hIcc_sub : Icc (g.toRFIFData.domainMapInv n (g.gridLeft r m i))
        (g.toRFIFData.domainMapInv n (g.gridRight r m i)) ⊆ g.domainInterval n := by
      intro x hx
      exact Icc_subset_Icc_iff hlt_u.le |>.mpr
        ⟨(g.toRFIFData.domainMapInv_mem_domainInterval n hl_mem).1,
         (g.toRFIFData.domainMapInv_mem_domainInterval n hr_mem).2⟩ hx
    have hEq := congrArg (g.toRFIFData.domainMapInv n '' ·) (him_eq.trans him_dom.symm)
    rw [g.image_domainMapInv_image_L n hIcc_sub, g.image_domainMapInv_image_L n hdom_sub] at hEq
    exact ⟨hEq.symm, hlt_u⟩
  · have hnot : ¬ (0 < g.a (g.gridOwner r m i)) := not_lt.mpr ha.le
    have hite1 : (if 0 < g.a (g.gridOwner r m i) then
          g.toRFIFData.domainMapInv (g.gridOwner r m i) (g.gridLeft r m i)
        else g.toRFIFData.domainMapInv (g.gridOwner r m i) (g.gridRight r m i)) =
        g.toRFIFData.domainMapInv (g.gridOwner r m i) (g.gridRight r m i) :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot
    have hite2 : (if 0 < g.a (g.gridOwner r m i) then
          g.toRFIFData.domainMapInv (g.gridOwner r m i) (g.gridRight r m i)
        else g.toRFIFData.domainMapInv (g.gridOwner r m i) (g.gridLeft r m i)) =
        g.toRFIFData.domainMapInv (g.gridOwner r m i) (g.gridLeft r m i) :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot
    rw [hite1, hite2]
    have hlt_u : g.toRFIFData.domainMapInv n (g.gridRight r m i) <
        g.toRFIFData.domainMapInv n (g.gridLeft r m i) := by
      by_contra hge; rw [not_lt] at hge
      have hL_le : g.L n (g.toRFIFData.domainMapInv n (g.gridRight r m i)) ≤
          g.L n (g.toRFIFData.domainMapInv n (g.gridLeft r m i)) := by
        have ha' : g.a n < 0 := ha
        rw [g.hL_eq, g.hL_eq]; nlinarith
      dsimp only [n] at hL_le
      rw [hL_inv_l, hL_inv_r] at hL_le; linarith
    have him_eq : g.L n '' Icc (g.toRFIFData.domainMapInv n (g.gridRight r m i))
        (g.toRFIFData.domainMapInv n (g.gridLeft r m i)) = g.gridInterval r m i := by
      rw [g.image_L_Icc, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, hL_inv_l, hL_inv_r,
        g.gridInterval_eq_Icc]
    have hIcc_sub : Icc (g.toRFIFData.domainMapInv n (g.gridRight r m i))
        (g.toRFIFData.domainMapInv n (g.gridLeft r m i)) ⊆ g.domainInterval n := by
      intro x hx
      exact Icc_subset_Icc_iff hlt_u.le |>.mpr
        ⟨(g.toRFIFData.domainMapInv_mem_domainInterval n hr_mem).1,
         (g.toRFIFData.domainMapInv_mem_domainInterval n hl_mem).2⟩ hx
    have hEq := congrArg (g.toRFIFData.domainMapInv n '' ·) (him_eq.trans him_dom.symm)
    rw [g.image_domainMapInv_image_L n hIcc_sub, g.image_domainMapInv_image_L n hdom_sub] at hEq
    exact ⟨hEq.symm, hlt_u⟩

/-- `gridDomain r m i = Icc (gridDomainLeft r m i) (gridDomainRight r m i)`. -/
theorem gridDomain_eq_Icc (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) :
    g.gridDomain r m i = Icc (g.gridDomainLeft r m i) (g.gridDomainRight r m i) :=
  (g.gridDomain_eq_Icc_and_lt r m i).1

/-- Strict endpoint inequality `gridDomainLeft r m i < gridDomainRight r m i`. -/
theorem gridDomainLeft_lt_gridDomainRight (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) :
    g.gridDomainLeft r m i < g.gridDomainRight r m i :=
  (g.gridDomain_eq_Icc_and_lt r m i).2

/-- Image of `gridDomain r m i` endpoints under `L_{gridOwner r m i}` recovers `gridLeft` and
`gridRight` as `min`/`max`. -/
theorem min_max_L_gridDomain_eq (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) :
    min (g.L (g.gridOwner r m i) (g.gridDomainLeft r m i))
        (g.L (g.gridOwner r m i) (g.gridDomainRight r m i)) = g.gridLeft r m i ∧
    max (g.L (g.gridOwner r m i) (g.gridDomainLeft r m i))
        (g.L (g.gridOwner r m i) (g.gridDomainRight r m i)) = g.gridRight r m i := by
  let n := g.gridOwner r m i
  have hlt := g.gridLeft_lt_gridRight r m i
  have hsub := g.gridInterval_subset_subinterval r m i
  have hl_mem : g.gridLeft r m i ∈ g.subinterval n :=
    hsub (g.gridInterval_eq_Icc r m i ▸ left_mem_Icc.mpr hlt.le)
  have hr_mem : g.gridRight r m i ∈ g.subinterval n :=
    hsub (g.gridInterval_eq_Icc r m i ▸ right_mem_Icc.mpr hlt.le)
  rw [gridDomainLeft_def, gridDomainRight_def]
  change min (g.L n (if 0 < g.a n then _ else _)) (g.L n (if 0 < g.a n then _ else _)) = _ ∧
    max (g.L n (if 0 < g.a n then _ else _)) (g.L n (if 0 < g.a n then _ else _)) = _
  split_ifs
  · rw [g.toRFIFData.domainMap_domainMapInv n hl_mem,
      g.toRFIFData.domainMap_domainMapInv n hr_mem]
    exact ⟨min_eq_left hlt.le, max_eq_right hlt.le⟩
  · rw [g.toRFIFData.domainMap_domainMapInv n hr_mem,
      g.toRFIFData.domainMap_domainMapInv n hl_mem]
    exact ⟨min_eq_right hlt.le, max_eq_left hlt.le⟩

end GridDomainEndpoints

section OscillationTransfer

/-- Image of a closed interval `Icc a b` (`a ≤ b`) under `g.L n` as `Icc (min ...) (max ...)`. -/
theorem image_L_Icc_min_max (g : GenAffineRFIF) (n : Fin g.N) {a b : ℝ} (hab : a ≤ b) :
    g.L n '' Icc a b = Icc (min (g.L n a) (g.L n b)) (max (g.L n a) (g.L n b)) := by
  rw [g.image_L_Icc]
  rcases g.domainMap_cases n with ⟨ha, _, _, _⟩ | ⟨ha, _, _, _⟩
  · have hle : g.L n a ≤ g.L n b := by rw [g.hL_eq, g.hL_eq]; nlinarith
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h, min_eq_left hle, max_eq_right hle]
  · have hle : g.L n b ≤ g.L n a := by rw [g.hL_eq, g.hL_eq]; nlinarith
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt ha), min_eq_right hle, max_eq_left hle]

/-- **Lemma `lem:3-osci-1`, equation `eq:Lem4.4`** (`L1063-L1093`):
$|O(f, L_n(J)) - |S_n(x)| \cdot O(f, J)| \le 2 M_{f, J} O(S_n, J) + O(q_n, J)$. -/
theorem oscillation_image_L_sub (g : GenAffineRFIF) (n : Fin g.N) {J : Set ℝ}
    (hJ : J ⊆ g.domainInterval n) {x : ℝ} (hx : x ∈ J) :
    |oscillation g.toRFIFData.rfifFun (g.L n '' J) -
        |g.S n x| * oscillation g.toRFIFData.rfifFun J| ≤
      2 * absSupOn g.toRFIFData.rfifFun J * oscillation (g.S n) J + oscillation (g.q n) J := by
  let f := g.toRFIFData.rfifFun
  have hD_comp : IsCompact (g.domainInterval n) := by
    rw [RFIFData.domainInterval_def]; exact isCompact_Icc
  have hI_comp : IsCompact (g.subinterval n) := by
    rw [RFIFData.subinterval_def]; exact isCompact_Icc
  have hf_dom : ContinuousOn f (g.domainInterval n) :=
    g.toRFIFData.continuousOn_rfifFun.mono (g.domainInterval_subset_total n)
  have hS_dom : ContinuousOn (g.S n) (g.domainInterval n) := (g.hA2 n).1
  have hq_dom : ContinuousOn (g.q n) (g.domainInterval n) := (g.hA3 n).1
  have hL_sub : g.L n '' J ⊆ g.subinterval n :=
    (image_mono hJ).trans (g.hL_bij n).image_eq.subset
  have hf_sub : ContinuousOn f (g.subinterval n) :=
    g.toRFIFData.continuousOn_rfifFun.mono (g.subinterval_subset_total n)
  have hle_osc : ∀ {h : ℝ → ℝ} {U V : Set ℝ}, IsCompact V → ContinuousOn h V → U ⊆ V →
      ∀ {x' x'' : ℝ}, x' ∈ U → x'' ∈ U → |h x' - h x''| ≤ oscillation h U := by
    intro h U V hV hhV hUV x' x'' hx' hx''
    have hbdd : BddAbove { d : ℝ | ∃ a ∈ U, ∃ b ∈ U, d = |h a - h b| } := by
      refine (bddAbove_oscSet_of_isCompact hV hhV).mono ?_
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, hUV ha, b, hUV hb, rfl⟩
    rw [oscillation_def]
    exact le_csSup hbdd ⟨x', hx', x'', hx'', rfl⟩
  let M := absSupOn f J
  have hM_nn : 0 ≤ M := absSupOn_nonneg f J
  have h_pt : ∀ x₁ ∈ J, ∀ x₂ ∈ J,
      |f (g.L n x₁) - f (g.L n x₂) - g.S n x * (f x₁ - f x₂)| ≤
        2 * M * oscillation (g.S n) J + oscillation (g.q n) J := fun x₁ hx₁ x₂ hx₂ ↦ by
    dsimp only [f]
    rw [g.rfifFun_domainMap_eq n (hJ hx₁), g.rfifFun_domainMap_eq n (hJ hx₂)]
    have hid : g.S n x₁ * f x₁ + g.q n x₁ - (g.S n x₂ * f x₂ + g.q n x₂) -
        g.S n x * (f x₁ - f x₂) =
        (g.S n x₁ - g.S n x) * f x₁ - (g.S n x₂ - g.S n x) * f x₂ +
          (g.q n x₁ - g.q n x₂) := by ring
    rw [hid]
    have hS1 := hle_osc hD_comp hS_dom hJ hx₁ hx
    have hS2 := hle_osc hD_comp hS_dom hJ hx₂ hx
    have hf1 := abs_le_absSupOn_of_subset hD_comp hf_dom hJ hx₁
    have hf2 := abs_le_absSupOn_of_subset hD_comp hf_dom hJ hx₂
    have hq12 := hle_osc hD_comp hq_dom hJ hx₁ hx₂
    calc |(g.S n x₁ - g.S n x) * f x₁ - (g.S n x₂ - g.S n x) * f x₂ + (g.q n x₁ - g.q n x₂)|
        ≤ |(g.S n x₁ - g.S n x) * f x₁ - (g.S n x₂ - g.S n x) * f x₂| +
            |g.q n x₁ - g.q n x₂| := abs_add_le _ _
      _ ≤ (|(g.S n x₁ - g.S n x) * f x₁| + |(g.S n x₂ - g.S n x) * f x₂|) +
            oscillation (g.q n) J := add_le_add (abs_sub _ _) hq12
      _ = |g.S n x₁ - g.S n x| * |f x₁| + |g.S n x₂ - g.S n x| * |f x₂| +
            oscillation (g.q n) J := by rw [abs_mul, abs_mul]
      _ ≤ oscillation (g.S n) J * M + oscillation (g.S n) J * M + oscillation (g.q n) J :=
            add_le_add (add_le_add
              (mul_le_mul hS1 hf1 (abs_nonneg _) (oscillation_nonneg _ _))
              (mul_le_mul hS2 hf2 (abs_nonneg _) (oscillation_nonneg _ _))) le_rfl
      _ = 2 * M * oscillation (g.S n) J + oscillation (g.q n) J := by ring
  let E := 2 * M * oscillation (g.S n) J + oscillation (g.q n) J
  have hE_nn : 0 ≤ E := add_nonneg (mul_nonneg (by positivity) (oscillation_nonneg _ _))
    (oscillation_nonneg _ _)
  have h_upper : oscillation f (g.L n '' J) ≤ |g.S n x| * oscillation f J + E := by
    refine oscillation_le_of_forall_le
      (add_nonneg (mul_nonneg (abs_nonneg _) (oscillation_nonneg _ _)) hE_nn) ?_
    rintro y₁ ⟨x₁, hx₁, rfl⟩ y₂ ⟨x₂, hx₂, rfl⟩
    have htri := (abs_sub_abs_le_abs_sub (f (g.L n x₁) - f (g.L n x₂))
      (g.S n x * (f x₁ - f x₂))).trans (h_pt x₁ hx₁ x₂ hx₂)
    have h2 : |g.S n x * (f x₁ - f x₂)| ≤ |g.S n x| * oscillation f J := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hle_osc hD_comp hf_dom hJ hx₁ hx₂) (abs_nonneg _)
    linarith [htri]
  have h_lower : |g.S n x| * oscillation f J ≤ oscillation f (g.L n '' J) + E := by
    rcases eq_or_lt_of_le (abs_nonneg (g.S n x)) with h0 | hpos
    · rw [← h0, zero_mul]
      exact add_nonneg (oscillation_nonneg _ _) hE_nn
    · have hosc_le : oscillation f J ≤ (oscillation f (g.L n '' J) + E) / |g.S n x| := by
        refine oscillation_le_of_forall_le
          (div_nonneg (add_nonneg (oscillation_nonneg _ _) hE_nn) hpos.le) fun x₁ hx₁ x₂ hx₂ ↦ ?_
        have hpt' : |g.S n x * (f x₁ - f x₂) - (f (g.L n x₁) - f (g.L n x₂))| ≤ E := by
          rw [abs_sub_comm]; exact h_pt x₁ hx₁ x₂ hx₂
        have htri := (abs_sub_abs_le_abs_sub (g.S n x * (f x₁ - f x₂))
          (f (g.L n x₁) - f (g.L n x₂))).trans hpt'
        have h2 : |f (g.L n x₁) - f (g.L n x₂)| ≤ oscillation f (g.L n '' J) :=
          hle_osc hI_comp hf_sub hL_sub ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩
        have h3 : |g.S n x| * |f x₁ - f x₂| ≤ oscillation f (g.L n '' J) + E := by
          rw [← abs_mul]; linarith [htri, h2]
        exact (le_div_iff₀' hpos).mpr h3
      exact (le_div_iff₀' hpos).mp hosc_le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Equation `eq:Lem4-3-1`** (`L1129-L1132`): for `Icc a b ⊆ D_n` (`a < b`), `T ≥ 1`, and
`s_lo ≤ |S_n(x)| ≤ s_hi` on `[a, b]`,
`s_lo * O_{T, p}(f, [a, b]) - ξ ≤ O_{T, p}(f, L_n([a, b])) ≤ s_hi * O_{T, p}(f, [a, b]) + ξ`
where `ξ = 2 M_{f, [a,b]} Var(S_n, [a,b]) + Var(q_n, [a,b])`. -/
theorem oscSum_image_L_bounds (g : GenAffineRFIF) {T : ℕ} (hT : 0 < T) (p : ℕ) (n : Fin g.N)
    {a b s_lo s_hi : ℝ} (hab : a < b) (hsub : Icc a b ⊆ g.domainInterval n)
    (hs_lo : ∀ x ∈ Icc a b, s_lo ≤ |g.S n x|) (hs_hi : ∀ x ∈ Icc a b, |g.S n x| ≤ s_hi) :
    let f := g.toRFIFData.rfifFun
    let c' := min (g.L n a) (g.L n b)
    let d' := max (g.L n a) (g.L n b)
    let ξ := 2 * absSupOn f (Icc a b) * (eVariationOn (g.S n) (Icc a b)).toReal +
      (eVariationOn (g.q n) (Icc a b)).toReal
    s_lo * oscSum T p f a b - ξ ≤ oscSum T p f c' d' ∧
      oscSum T p f c' d' ≤ s_hi * oscSum T p f a b + ξ := by
  intro f c' d' ξ
  have hTp_pos : (0 : ℝ) < (T ^ p : ℝ) := by positivity
  have hf_cont : ContinuousOn f (Icc a b) :=
    g.toRFIFData.continuousOn_rfifFun.mono (hsub.trans (g.domainInterval_subset_total n))
  let J : Fin (T ^ p) → Set ℝ := fun k ↦
    Icc (a + (k.1 : ℝ) / (T ^ p : ℝ) * (b - a))
        (a + ((k.1 : ℝ) + 1) / (T ^ p : ℝ) * (b - a))
  have hJ_sub : ∀ k : Fin (T ^ p), J k ⊆ Icc a b :=
    fun k ↦ grid_Icc_subset_Icc hT hab.le k
  have hJ_mem : ∀ k : Fin (T ^ p), a + (k.1 : ℝ) / (T ^ p : ℝ) * (b - a) ∈ J k := fun k ↦ by
    refine left_mem_Icc.mpr ?_
    have hba : 0 ≤ b - a := (sub_pos.mpr hab).le
    gcongr; linarith
  have hosc_sum_im :
      oscSum T p f c' d' = ∑ k : Fin (T ^ p), oscillation f (g.L n '' J k) := by
    rw [oscSum_def]
    rcases g.domainMap_cases n with ⟨ha, _, _, _⟩ | ⟨ha, _, _, _⟩
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hc' : c' = g.L n a := min_eq_left (by rw [g.hL_eq, g.hL_eq]; nlinarith)
      have hd' : d' = g.L n b := max_eq_right (by rw [g.hL_eq, g.hL_eq]; nlinarith)
      rw [hc', hd', g.image_L_Icc, ite_eq_left_iff.mpr fun h ↦ absurd ha h]
      have h1 : g.L n a + (k.1 : ℝ) / (T ^ p : ℝ) * (g.L n b - g.L n a) =
          g.L n (a + (k.1 : ℝ) / (T ^ p : ℝ) * (b - a)) := by
        rw [g.hL_eq, g.hL_eq, g.hL_eq]; ring
      have h2 : g.L n a + ((k.1 : ℝ) + 1) / (T ^ p : ℝ) * (g.L n b - g.L n a) =
          g.L n (a + ((k.1 : ℝ) + 1) / (T ^ p : ℝ) * (b - a)) := by
        rw [g.hL_eq, g.hL_eq, g.hL_eq]; ring
      rw [h1, h2]
    · have hnot : ¬ (0 < g.a n) := not_lt.mpr ha.le
      let rev : Fin (T ^ p) ≃ Fin (T ^ p) :=
        { toFun := fun ℓ ↦ ⟨T ^ p - 1 - ℓ.1, by have := ℓ.isLt; omega⟩
          invFun := fun k ↦ ⟨T ^ p - 1 - k.1, by have := k.isLt; omega⟩
          left_inv := fun ℓ ↦ Fin.ext (by dsimp; have := ℓ.isLt; omega)
          right_inv := fun k ↦ Fin.ext (by dsimp; have := k.isLt; omega) }
      rw [← Equiv.sum_comp rev.symm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hc' : c' = g.L n b := min_eq_right (by rw [g.hL_eq, g.hL_eq]; nlinarith)
      have hd' : d' = g.L n a := max_eq_left (by rw [g.hL_eq, g.hL_eq]; nlinarith)
      have hrev_k : ((rev.symm k).1 : ℝ) = (T ^ p : ℝ) - 1 - (k.1 : ℝ) := by
        change ((T ^ p - 1 - k.1 : ℕ) : ℝ) = _
        have h1 : 1 ≤ T ^ p := pow_pos hT p
        have h2 : k.1 ≤ T ^ p - 1 := Nat.le_sub_one_of_lt k.isLt
        rw [Nat.cast_sub h2, Nat.cast_sub h1, Nat.cast_one, Nat.cast_pow]
      rw [hc', hd', g.image_L_Icc, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, hrev_k]
      have h1 : g.L n b + ((T ^ p : ℝ) - 1 - (k.1 : ℝ)) / (T ^ p : ℝ) * (g.L n a - g.L n b) =
          g.L n (a + ((k.1 : ℝ) + 1) / (T ^ p : ℝ) * (b - a)) := by
        rw [g.hL_eq, g.hL_eq, g.hL_eq]; field_simp; ring
      have h2 : g.L n b + (((T ^ p : ℝ) - 1 - (k.1 : ℝ)) + 1) / (T ^ p : ℝ) *
            (g.L n a - g.L n b) =
          g.L n (a + (k.1 : ℝ) / (T ^ p : ℝ) * (b - a)) := by
        rw [g.hL_eq, g.hL_eq, g.hL_eq]; field_simp; ring
      rw [h1, h2]
  have hS_sum : (∑ k : Fin (T ^ p), oscillation (g.S n) (J k)) ≤
      (eVariationOn (g.S n) (Icc a b)).toReal := by
    rw [← oscSum_def]; exact oscSum_le_eVariationOn T p (g.S n) hab.le ((g.hA2 n).2.1.mono hsub)
  have hq_sum : (∑ k : Fin (T ^ p), oscillation (g.q n) (J k)) ≤
      (eVariationOn (g.q n) (Icc a b)).toReal := by
    rw [← oscSum_def]; exact oscSum_le_eVariationOn T p (g.q n) hab.le ((g.hA3 n).2.mono hsub)
  have h_pt : ∀ k : Fin (T ^ p),
      |oscillation f (g.L n '' J k) -
          |g.S n (a + (k.1 : ℝ) / (T ^ p : ℝ) * (b - a))| * oscillation f (J k)| ≤
        2 * absSupOn f (Icc a b) * oscillation (g.S n) (J k) + oscillation (g.q n) (J k) := by
    intro k
    have hk := g.oscillation_image_L_sub n ((hJ_sub k).trans hsub) (hJ_mem k)
    have hM_le : absSupOn f (J k) ≤ absSupOn f (Icc a b) :=
      absSupOn_mono isCompact_Icc hf_cont (hJ_sub k) Subset.rfl ⟨_, hJ_mem k⟩
    refine hk.trans (add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hM_le zero_le_two) (oscillation_nonneg _ _)) le_rfl)
  have herr_sum :
      ∑ k : Fin (T ^ p),
          (2 * absSupOn f (Icc a b) * oscillation (g.S n) (J k) + oscillation (g.q n) (J k)) ≤
        ξ := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add
      (mul_le_mul_of_nonneg_left hS_sum (mul_nonneg zero_le_two (absSupOn_nonneg _ _)))
      hq_sum
  rw [hosc_sum_im, oscSum_def]
  refine ⟨?_, ?_⟩
  · have h_step : ∀ k : Fin (T ^ p),
        s_lo * oscillation f (J k) -
          (2 * absSupOn f (Icc a b) * oscillation (g.S n) (J k) + oscillation (g.q n) (J k)) ≤
        oscillation f (g.L n '' J k) := fun k ↦ by
      have h1 := (abs_le.mp (h_pt k)).1
      have hs := hs_lo _ (hJ_sub k (hJ_mem k))
      have h2 : s_lo * oscillation f (J k) ≤
          |g.S n (a + (k.1 : ℝ) / (T ^ p : ℝ) * (b - a))| * oscillation f (J k) :=
        mul_le_mul_of_nonneg_right hs (oscillation_nonneg _ _)
      linarith
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ h_step k
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    dsimp only [J] at hsum herr_sum
    linarith
  · have h_step : ∀ k : Fin (T ^ p),
        oscillation f (g.L n '' J k) ≤
          s_hi * oscillation f (J k) +
            (2 * absSupOn f (Icc a b) * oscillation (g.S n) (J k) +
              oscillation (g.q n) (J k)) := fun k ↦ by
      have h1 := (abs_le.mp (h_pt k)).2
      have hs := hs_hi _ (hJ_sub k (hJ_mem k))
      have h2 : |g.S n (a + (k.1 : ℝ) / (T ^ p : ℝ) * (b - a))| * oscillation f (J k) ≤
          s_hi * oscillation f (J k) :=
        mul_le_mul_of_nonneg_right hs (oscillation_nonneg _ _)
      linarith
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ h_step k
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at herr_sum
    dsimp only [J] at hsum herr_sum
    linarith

end OscillationTransfer

section BoxDimInvariance

private lemma boxDim_le_of_oscSum_le {T : ℕ} (hT : 2 ≤ T) {h₁ h₂ : ℝ → ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    (h1 : a₁ < b₁) (h2 : a₂ < b₂) (hc1 : ContinuousOn h₁ (Icc a₁ b₁))
    (hc2 : ContinuousOn h₂ (Icc a₂ b₂)) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hosc : ∀ p : ℕ, 1 ≤ p → oscSum T p h₁ a₁ b₁ ≤ A * oscSum T p h₂ a₂ b₂ + B) :
    Metric.lowerBoxDim (graph h₁ (Icc a₁ b₁)) ≤ Metric.lowerBoxDim (graph h₂ (Icc a₂ b₂)) ∧
      Metric.upperBoxDim (graph h₁ (Icc a₁ b₁)) ≤ Metric.upperBoxDim (graph h₂ (Icc a₂ b₂)) := by
  rw [lowerBoxDim_graph_eq hT h1 hc1, lowerBoxDim_graph_eq hT h2 hc2,
    upperBoxDim_graph_eq hT h1 hc1, upperBoxDim_graph_eq hT h2 hc2]
  let K : ℝ := A + B + 1
  have hK1 : 1 ≤ K := by dsimp [K]; linarith
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hlogT : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg hK1
  let f1 : ℕ → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (Real.log (oscSum T p h₁ a₁ b₁ + 1) / ((p : ℝ) * Real.log T))
  let f2 : ℕ → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (Real.log (oscSum T p h₂ a₂ b₂ + 1) / ((p : ℝ) * Real.log T))
  let err : ℕ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (Real.log K / ((p : ℝ) * Real.log T))
  have herr_tendsto : Tendsto err atTop (𝓝 0) := by
    have hreal : Tendsto (fun p : ℕ ↦ Real.log K / ((p : ℝ) * Real.log T)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.atTop_mul_const hlogT tendsto_natCast_atTop_atTop)
    simpa only [err, Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  have hev : ∀ᶠ p : ℕ in atTop, f1 p ≤ f2 p + err p := by
    filter_upwards [eventually_ge_atTop 1] with p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    have hdenom : 0 < (p : ℝ) * Real.log T := mul_pos hp_pos hlogT
    have hosc2_nn := oscSum_nonneg T p h₂ a₂ b₂
    have hosc1_pos : 0 < oscSum T p h₁ a₁ b₁ + 1 := by linarith [oscSum_nonneg T p h₁ a₁ b₁]
    have hosc2_pos : 0 < oscSum T p h₂ a₂ b₂ + 1 := by linarith
    have hmul_le : oscSum T p h₁ a₁ b₁ + 1 ≤ K * (oscSum T p h₂ a₂ b₂ + 1) := by
      have h1p := hosc p hp
      have h_extra : 0 ≤ B * oscSum T p h₂ a₂ b₂ + oscSum T p h₂ a₂ b₂ + A := by positivity
      dsimp [K]; linarith
    have hlog_le : Real.log (oscSum T p h₁ a₁ b₁ + 1) ≤
        Real.log K + Real.log (oscSum T p h₂ a₂ b₂ + 1) := by
      calc Real.log (oscSum T p h₁ a₁ b₁ + 1)
          ≤ Real.log (K * (oscSum T p h₂ a₂ b₂ + 1)) := Real.log_le_log hosc1_pos hmul_le
        _ = Real.log K + Real.log (oscSum T p h₂ a₂ b₂ + 1) :=
            Real.log_mul hK_pos.ne' hosc2_pos.ne'
    have hdiv : Real.log (oscSum T p h₁ a₁ b₁ + 1) / ((p : ℝ) * Real.log T) ≤
        Real.log (oscSum T p h₂ a₂ b₂ + 1) / ((p : ℝ) * Real.log T) +
          Real.log K / ((p : ℝ) * Real.log T) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith only [hlog_le]) hdenom.le
    calc f1 p ≤ ENNReal.ofReal (Real.log (oscSum T p h₂ a₂ b₂ + 1) / ((p : ℝ) * Real.log T) +
            Real.log K / ((p : ℝ) * Real.log T)) := ENNReal.ofReal_le_ofReal hdiv
      _ ≤ f2 p + err p := ENNReal.ofReal_add_le
  have hliminf_le : liminf f1 atTop ≤ liminf f2 atTop := by
    by_cases htop : liminf f2 atTop = ⊤
    · rw [htop]; exact le_top
    refine ENNReal.le_of_forall_pos_le_add fun t ht _ ↦ ?_
    have ht2 : (0 : ℝ≥0∞) < (t : ℝ≥0∞) / 2 := ENNReal.half_pos (ENNReal.coe_pos.mpr ht).ne'
    have hfreq_b :=
      frequently_lt_of_liminf_lt (by isBoundedDefault) (ENNReal.lt_add_right htop ht2.ne')
    have hev_t := (tendsto_order.1 herr_tendsto).2 ((t : ℝ≥0∞) / 2) ht2
    refine liminf_le_of_frequently_le'
      ((hfreq_b.and_eventually (hev.and hev_t)).mono fun p ⟨hb, ha, he_t⟩ ↦ ?_)
    have h1 : f1 p ≤ (liminf f2 atTop + (t : ℝ≥0∞) / 2) + (t : ℝ≥0∞) / 2 :=
      ha.trans (add_le_add hb.le he_t.le)
    rwa [add_assoc, ENNReal.add_halves] at h1
  have hlimsup_le : limsup f1 atTop ≤ limsup f2 atTop := by
    by_cases htop : limsup f2 atTop = ⊤
    · rw [htop]; exact le_top
    refine ENNReal.le_of_forall_pos_le_add fun t ht _ ↦ ?_
    have ht2 : (0 : ℝ≥0∞) < (t : ℝ≥0∞) / 2 := ENNReal.half_pos (ENNReal.coe_pos.mpr ht).ne'
    have hev_b :=
      eventually_lt_of_limsup_lt (ENNReal.lt_add_right htop ht2.ne') (by isBoundedDefault)
    have hev_t := (tendsto_order.1 herr_tendsto).2 ((t : ℝ≥0∞) / 2) ht2
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hev, hev_b, hev_t] with p ha hb he_t
    have h1 : f1 p ≤ (limsup f2 atTop + (t : ℝ≥0∞) / 2) + (t : ℝ≥0∞) / 2 :=
      ha.trans (add_le_add hb.le he_t.le)
    rwa [add_assoc, ENNReal.add_halves] at h1
  exact ⟨add_le_add le_rfl hliminf_le, add_le_add le_rfl hlimsup_le⟩

/-- Unconditional lower and upper box dimension bounds under $L_n$:
$\underline{\dim}_B \Gamma f|_{L_n([a, b])} \le \underline{\dim}_B \Gamma f|_{[a, b]}$ and
$\overline{\dim}_B \Gamma f|_{L_n([a, b])} \le \overline{\dim}_B \Gamma f|_{[a, b]}$. -/
theorem boxDim_graph_image_L_le (g : GenAffineRFIF) (n : Fin g.N) {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ g.domainInterval n) :
    let f := g.toRFIFData.rfifFun
    Metric.lowerBoxDim (graph f (g.L n '' Icc a b)) ≤ Metric.lowerBoxDim (graph f (Icc a b)) ∧
      Metric.upperBoxDim (graph f (g.L n '' Icc a b)) ≤ Metric.upperBoxDim (graph f (Icc a b)) := by
  intro f
  rw [g.image_L_Icc_min_max n hab.le]
  let c' := min (g.L n a) (g.L n b)
  let d' := max (g.L n a) (g.L n b)
  have hcd : c' < d' := by
    have ha := g.a_ne_zero n
    rcases lt_or_gt_of_ne ha with haneg | hapos
    · have hlt : g.L n b < g.L n a := by rw [g.hL_eq, g.hL_eq]; nlinarith
      dsimp [c', d']; rw [min_eq_right hlt.le, max_eq_left hlt.le]; exact hlt
    · have hlt : g.L n a < g.L n b := by rw [g.hL_eq, g.hL_eq]; nlinarith
      dsimp [c', d']; rw [min_eq_left hlt.le, max_eq_right hlt.le]; exact hlt
  have hsub_im : Icc c' d' ⊆ g.subinterval n := by
    rw [← g.image_L_Icc_min_max n hab.le]
    exact (image_mono hsub).trans (g.hL_bij n).image_eq.subset
  have hc_ab : ContinuousOn f (Icc a b) :=
    g.toRFIFData.continuousOn_rfifFun.mono (hsub.trans (g.domainInterval_subset_total n))
  have hc_cd : ContinuousOn f (Icc c' d') :=
    g.toRFIFData.continuousOn_rfifFun.mono (hsub_im.trans (g.subinterval_subset_total n))
  let M_S := absSupOn (g.S n) (Icc a b)
  let ξ := 2 * absSupOn f (Icc a b) * (eVariationOn (g.S n) (Icc a b)).toReal +
    (eVariationOn (g.q n) (Icc a b)).toReal
  have hM_S_nn : 0 ≤ M_S := absSupOn_nonneg _ _
  have hξ_nn : 0 ≤ ξ := add_nonneg (mul_nonneg (mul_nonneg zero_le_two (absSupOn_nonneg _ _))
    ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  have hs_hi : ∀ x ∈ Icc a b, |g.S n x| ≤ M_S := fun x hx ↦
    abs_le_absSupOn isCompact_Icc ((g.hA2 n).1.mono hsub) hx
  have hosc : ∀ p : ℕ, 1 ≤ p → oscSum 2 p f c' d' ≤ M_S * oscSum 2 p f a b + ξ := fun p _ ↦
    (g.oscSum_image_L_bounds zero_lt_two p n hab hsub (fun _ _ ↦ abs_nonneg _) hs_hi).2
  exact boxDim_le_of_oscSum_le le_rfl hcd hab hc_cd hc_ab hM_S_nn hξ_nn hosc

/-- **Lemma `lem:box-pass`(1)** (`L1104`):
$\overline{\dim}_B(\Gamma f|_{L_n(J)}) \le \overline{\dim}_B(\Gamma f|_J)$ for closed intervals
$J = [a, b] \subseteq D_n$ ($a < b$). -/
theorem upperBoxDim_graph_image_L_le (g : GenAffineRFIF) (n : Fin g.N) {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ g.domainInterval n) :
    Metric.upperBoxDim (graph g.toRFIFData.rfifFun (g.L n '' Icc a b)) ≤
      Metric.upperBoxDim (graph g.toRFIFData.rfifFun (Icc a b)) :=
  (g.boxDim_graph_image_L_le n hab hsub).2

/-- **Lemma `lem:box-pass`(2)** (sharp nonvanishing form, `L1105-L1109`):
if $S_n(x) \ne 0$ on $J = [a, b] \subseteq D_n$ ($a < b$), then
$\overline{\dim}_B(\Gamma f|_{L_n(J)}) = \overline{\dim}_B(\Gamma f|_J)$ and
$\underline{\dim}_B(\Gamma f|_{L_n(J)}) = \underline{\dim}_B(\Gamma f|_J)$. -/
theorem boxDim_graph_image_L_eq_of_ne_zero (g : GenAffineRFIF) (n : Fin g.N) {a b : ℝ}
    (hab : a < b) (hsub : Icc a b ⊆ g.domainInterval n)
    (hS : ∀ x ∈ Icc a b, g.S n x ≠ 0) :
    let f := g.toRFIFData.rfifFun
    Metric.upperBoxDim (graph f (g.L n '' Icc a b)) = Metric.upperBoxDim (graph f (Icc a b)) ∧
      Metric.lowerBoxDim (graph f (g.L n '' Icc a b)) = Metric.lowerBoxDim (graph f (Icc a b)) := by
  intro f
  obtain ⟨hlo_le, hhi_le⟩ := g.boxDim_graph_image_L_le n hab hsub
  have hS_cont : ContinuousOn (g.S n) (Icc a b) := (g.hA2 n).1.mono hsub
  obtain ⟨x₀, hx₀, hx₀_eq⟩ :=
    exists_mem_absInfOn_eq isCompact_Icc ⟨a, left_mem_Icc.mpr hab.le⟩ hS_cont
  let s_lo := absInfOn (g.S n) (Icc a b)
  have hs_lo_pos : 0 < s_lo := by
    dsimp only [s_lo]; rw [← hx₀_eq]; exact abs_pos.mpr (hS x₀ hx₀)
  have hs_lo : ∀ x ∈ Icc a b, s_lo ≤ |g.S n x| := fun _ hx ↦ absInfOn_le_abs hx
  let c' := min (g.L n a) (g.L n b)
  let d' := max (g.L n a) (g.L n b)
  have hcd : c' < d' := by
    rcases lt_or_gt_of_ne (g.a_ne_zero n) with haneg | hapos
    · have hlt : g.L n b < g.L n a := by rw [g.hL_eq, g.hL_eq]; nlinarith
      dsimp [c', d']; rw [min_eq_right hlt.le, max_eq_left hlt.le]; exact hlt
    · have hlt : g.L n a < g.L n b := by rw [g.hL_eq, g.hL_eq]; nlinarith
      dsimp [c', d']; rw [min_eq_left hlt.le, max_eq_right hlt.le]; exact hlt
  have hsub_im : Icc c' d' ⊆ g.subinterval n := by
    rw [← g.image_L_Icc_min_max n hab.le]
    exact (image_mono hsub).trans (g.hL_bij n).image_eq.subset
  have hc_ab : ContinuousOn f (Icc a b) :=
    g.toRFIFData.continuousOn_rfifFun.mono (hsub.trans (g.domainInterval_subset_total n))
  have hc_cd : ContinuousOn f (Icc c' d') :=
    g.toRFIFData.continuousOn_rfifFun.mono (hsub_im.trans (g.subinterval_subset_total n))
  let ξ := 2 * absSupOn f (Icc a b) * (eVariationOn (g.S n) (Icc a b)).toReal +
    (eVariationOn (g.q n) (Icc a b)).toReal
  have hξ_nn : 0 ≤ ξ := add_nonneg (mul_nonneg (mul_nonneg zero_le_two (absSupOn_nonneg _ _))
    ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  have hosc_rev : ∀ p : ℕ, 1 ≤ p →
      oscSum 2 p f a b ≤ s_lo⁻¹ * oscSum 2 p f c' d' + s_lo⁻¹ * ξ := fun p _ ↦ by
    have hbd := (g.oscSum_image_L_bounds zero_lt_two p n hab hsub hs_lo
      (fun x hx ↦ abs_le_absSupOn isCompact_Icc hS_cont hx)).1
    have hmul : s_lo * oscSum 2 p f a b ≤ oscSum 2 p f c' d' + ξ := by linarith
    have hdiv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hs_lo_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hs_lo_pos.ne', one_mul, mul_add] at hdiv
  obtain ⟨hlo_ge, hhi_ge⟩ := boxDim_le_of_oscSum_le le_rfl hab hcd hc_ab hc_cd
    (inv_nonneg.mpr hs_lo_pos.le) (mul_nonneg (inv_nonneg.mpr hs_lo_pos.le) hξ_nn) hosc_rev
  rw [← g.image_L_Icc_min_max n hab.le] at hlo_ge hhi_ge
  exact ⟨le_antisymm hhi_le hhi_ge, le_antisymm hlo_le hlo_ge⟩

/-- **Lemma `lem:box-pass`(2)** (literal positivity corollary). -/
theorem boxDim_graph_image_L_eq_of_pos (g : GenAffineRFIF) (n : Fin g.N) {a b : ℝ}
    (hab : a < b) (hsub : Icc a b ⊆ g.domainInterval n)
    (hS : ∀ x ∈ Icc a b, 0 < g.S n x) :
    let f := g.toRFIFData.rfifFun
    Metric.upperBoxDim (graph f (g.L n '' Icc a b)) = Metric.upperBoxDim (graph f (Icc a b)) ∧
      Metric.lowerBoxDim (graph f (g.L n '' Icc a b)) = Metric.lowerBoxDim (graph f (Icc a b)) :=
  g.boxDim_graph_image_L_eq_of_ne_zero n hab hsub fun x hx ↦ (hS x hx).ne'

/-- **Corollary `cor:box-pass`(1)** (`L1195`):
$\overline{\dim}_B(\Gamma f|_{I_{r, i}^{m+1}}) \le
\overline{\dim}_B(\Gamma f|_{D_{r, i}^{m+1}})$. -/
theorem upperBoxDim_graph_gridInterval_le_gridDomain (g : GenAffineRFIF) (r : Fin g.sccCount)
    (m : ℕ) (i : Fin (g.gridCount r m)) :
    Metric.upperBoxDim (graph g.toRFIFData.rfifFun (g.gridInterval r m i)) ≤
      Metric.upperBoxDim (graph g.toRFIFData.rfifFun (g.gridDomain r m i)) := by
  rw [← g.image_L_gridDomain r m i, g.gridDomain_eq_Icc r m i]
  exact g.upperBoxDim_graph_image_L_le (g.gridOwner r m i)
    (g.gridDomainLeft_lt_gridDomainRight r m i)
    ((g.gridDomain_eq_Icc r m i).symm ▸ g.gridDomain_subset_domainInterval r m i)

/-- **Corollary `cor:box-pass`(2)** (sharp nonvanishing form, `L1196-L1201`):
if $S_{\mathrm{owner}(i)} \ne 0$ on $D_{r, i}^{m+1}$, then graph box dimensions on $I_{r, i}^{m+1}$
and $D_{r, i}^{m+1}$ coincide. -/
theorem boxDim_graph_gridInterval_eq_gridDomain_of_ne_zero (g : GenAffineRFIF)
    (r : Fin g.sccCount) (m : ℕ) (i : Fin (g.gridCount r m))
    (hS : ∀ x ∈ g.gridDomain r m i, g.S (g.gridOwner r m i) x ≠ 0) :
    let f := g.toRFIFData.rfifFun
    Metric.upperBoxDim (graph f (g.gridInterval r m i)) =
        Metric.upperBoxDim (graph f (g.gridDomain r m i)) ∧
      Metric.lowerBoxDim (graph f (g.gridInterval r m i)) =
        Metric.lowerBoxDim (graph f (g.gridDomain r m i)) := by
  intro f
  rw [← g.image_L_gridDomain r m i, g.gridDomain_eq_Icc r m i]
  exact g.boxDim_graph_image_L_eq_of_ne_zero (g.gridOwner r m i)
    (g.gridDomainLeft_lt_gridDomainRight r m i)
    ((g.gridDomain_eq_Icc r m i).symm ▸ g.gridDomain_subset_domainInterval r m i)
    ((g.gridDomain_eq_Icc r m i).symm ▸ hS)

/-- **Corollary `cor:box-pass`(2)** (literal positivity corollary). -/
theorem boxDim_graph_gridInterval_eq_gridDomain_of_pos (g : GenAffineRFIF) (r : Fin g.sccCount)
    (m : ℕ) (i : Fin (g.gridCount r m))
    (hS : ∀ x ∈ g.gridDomain r m i, 0 < g.S (g.gridOwner r m i) x) :
    let f := g.toRFIFData.rfifFun
    Metric.upperBoxDim (graph f (g.gridInterval r m i)) =
        Metric.upperBoxDim (graph f (g.gridDomain r m i)) ∧
      Metric.lowerBoxDim (graph f (g.gridInterval r m i)) =
        Metric.lowerBoxDim (graph f (g.gridDomain r m i)) :=
  g.boxDim_graph_gridInterval_eq_gridDomain_of_ne_zero r m i fun x hx ↦ (hS x hx).ne'

end BoxDimInvariance

section ComplementBoxDim

private lemma upperBoxDim_graph_Icc_bounds {h : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hh : ContinuousOn h (Icc a b)) :
    1 ≤ (Metric.upperBoxDim (graph h (Icc a b))).toReal ∧
      (Metric.upperBoxDim (graph h (Icc a b))).toReal ≤ 2 ∧
      ENNReal.ofReal (Metric.upperBoxDim (graph h (Icc a b))).toReal =
        Metric.upperBoxDim (graph h (Icc a b)) := by
  have h1 : (1 : ℝ≥0∞) ≤ Metric.upperBoxDim (graph h (Icc a b)) :=
    (one_le_lowerBoxDim_graph h hab).trans (Metric.lowerBoxDim_le_upperBoxDim _)
  have h2 : Metric.upperBoxDim (graph h (Icc a b)) ≤ 2 := upperBoxDim_graph_le_two hab hh
  have hne : Metric.upperBoxDim (graph h (Icc a b)) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) h2
  refine ⟨?_, ?_, ENNReal.ofReal_toReal hne⟩
  · simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hne h1
  · simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_mono (by simp) h2

private lemma upperBoxDim_biUnion_finset {α : Type*} (S : Finset α) (gSet : α → Set (ℝ × ℝ)) :
    Metric.upperBoxDim (⋃ x ∈ S, gSet x) ≤ S.sup fun x ↦ Metric.upperBoxDim (gSet x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Metric.upperBoxDim_empty]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Metric.upperBoxDim_union, Finset.sup_insert]
    exact sup_le_sup_left ih _

private lemma ENNReal.ofReal_finset_sup' {α : Type*} {S : Finset α} (hS : S.Nonempty)
    (F : α → ℝ) :
    ENNReal.ofReal (S.sup' hS F) = S.sup' hS fun x ↦ ENNReal.ofReal (F x) := by
  refine le_antisymm ?_ (Finset.sup'_le hS _ fun x hx ↦
    ENNReal.ofReal_le_ofReal (Finset.le_sup' F hx))
  obtain ⟨x, hx, hxeq⟩ := Finset.exists_mem_eq_sup' hS F
  rw [hxeq]
  exact Finset.le_sup' (fun y ↦ ENNReal.ofReal (F y)) hx

private noncomputable def complSubintervals (g : GenAffineRFIF) (r : Fin g.sccCount) :
    Finset (Fin g.N) :=
  @Finset.filter (Fin g.N)
    (fun i ↦ g.subinterval i ⊆ g.basicSet r 0 ∧ ¬ (g.subinterval i ⊆ g.basicSet r 1))
    (Classical.decPred _) Finset.univ

private noncomputable def complGrid (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    Finset (Fin (g.gridCount r (m + 1))) :=
  Finset.univ.filter fun i' ↦ i' ∉ g.thetaSet r (m + 1)

private lemma mem_complSubintervals_iff (g : GenAffineRFIF) (r : Fin g.sccCount)
    (i : Fin g.N) :
    i ∈ complSubintervals g r ↔
      g.subinterval i ⊆ g.basicSet r 0 ∧ ¬ (g.subinterval i ⊆ g.basicSet r 1) := by
  classical
  simp [complSubintervals]

private lemma mem_complGrid_iff (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i' : Fin (g.gridCount r (m + 1))) :
    i' ∈ complGrid g r m ↔ i' ∉ g.thetaSet r (m + 1) := by
  simp [complGrid]

/-- Complement upper box dimension sequence $\overline{\lambda}_{r, k}$ (`L1214-L1218`), indexed
by `m : ℕ` where `m = 0` is $\overline{\lambda}_{r, 1}$ and `m + 1` is
$\overline{\lambda}_{r, m + 2}$. -/
noncomputable def upperLambda (g : GenAffineRFIF) (r : Fin g.sccCount) : ℕ → ℝ
  | 0 =>
    if hne : (complSubintervals g r).Nonempty then
      (complSubintervals g r).sup' hne fun i ↦
        (Metric.upperBoxDim (graph g.toRFIFData.rfifFun (g.subinterval i))).toReal
    else 1
  | m + 1 =>
    if hne : (complGrid g r m).Nonempty then
      (complGrid g r m).sup' hne fun i' ↦
        (Metric.upperBoxDim (graph g.toRFIFData.rfifFun (g.gridInterval r (m + 1) i'))).toReal
    else 1

private lemma upperLambda_zero_def (g : GenAffineRFIF) (r : Fin g.sccCount) :
    g.upperLambda r 0 =
      if hne : (complSubintervals g r).Nonempty then
        (complSubintervals g r).sup' hne fun i ↦
          (Metric.upperBoxDim (graph g.toRFIFData.rfifFun (g.subinterval i))).toReal
      else 1 := by
  rfl

private lemma upperLambda_succ_def (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    g.upperLambda r (m + 1) =
      if hne : (complGrid g r m).Nonempty then
        (complGrid g r m).sup' hne fun i' ↦
          (Metric.upperBoxDim (graph g.toRFIFData.rfifFun (g.gridInterval r (m + 1) i'))).toReal
      else 1 := by
  rfl

private lemma complSubintervals_nonempty_iff (g : GenAffineRFIF) (r : Fin g.sccCount) :
    (complSubintervals g r).Nonempty ↔ g.basicSet r 0 ≠ g.basicSet r 1 := by
  constructor
  · rintro ⟨i, hi⟩ heq
    rw [mem_complSubintervals_iff] at hi
    exact hi.2 (heq ▸ hi.1)
  · intro hne
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ i : Fin g.N, g.subinterval i ⊆ g.basicSet r 0 →
        g.subinterval i ⊆ g.basicSet r 1 := fun i hi ↦ by
      by_contra hnot
      have hmem : i ∈ complSubintervals g r := (mem_complSubintervals_iff g r i).mpr ⟨hi, hnot⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty i hmem
    apply hne
    refine Subset.antisymm (fun x hx ↦ ?_) (g.basicSet_one_subset_zero r)
    rw [basicSet_zero] at hx
    obtain ⟨n, hn, hxD⟩ := mem_iUnion₂.mp hx
    rw [RFIFData.mem_domainInterval_iff, g.x_eq_add_mul_stepLen (g.l n),
      g.x_eq_add_mul_stepLen (g.r n)] at hxD
    have hstep := g.stepLen_pos
    have hlt_lr : (g.l n).1 < (g.r n).1 := g.hlr n
    let k := min (⌊(x - g.x 0) / g.stepLen⌋₊) ((g.r n).1 - 1)
    have hk_ge : (g.l n).1 ≤ k := by
      have h1 : ((g.l n).1 : ℝ) ≤ (x - g.x 0) / g.stepLen := by
        rw [le_div_iff₀ hstep]; linarith [hxD.1]
      exact le_min (Nat.le_floor h1) (by omega)
    have hk_lt : k < (g.r n).1 := by
      have hmin : k ≤ (g.r n).1 - 1 := min_le_right _ _
      omega
    have hkN : k < g.N := lt_of_lt_of_le hk_lt (Nat.le_of_lt_succ (g.r n).isLt)
    let j : Fin g.N := ⟨k, hkN⟩
    have hj_sub_D : g.subinterval j ⊆ g.domainInterval n := by
      intro y hy
      rw [RFIFData.mem_subinterval_iff, g.x_eq_add_mul_stepLen j.castSucc,
        g.x_eq_add_mul_stepLen j.succ, Fin.val_castSucc, Fin.val_succ] at hy
      rw [RFIFData.mem_domainInterval_iff, g.x_eq_add_mul_stepLen (g.l n),
        g.x_eq_add_mul_stepLen (g.r n)]
      have hj_val : (j.1 : ℝ) = k := rfl
      rw [hj_val, Nat.cast_add, Nat.cast_one] at hy
      have h1 : ((g.l n).1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
      have h2 : (k : ℝ) + 1 ≤ ((g.r n).1 : ℝ) := by exact_mod_cast hk_lt
      exact ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
    have hx_sub_j : x ∈ g.subinterval j := by
      rw [RFIFData.mem_subinterval_iff, g.x_eq_add_mul_stepLen j.castSucc,
        g.x_eq_add_mul_stepLen j.succ, Fin.val_castSucc, Fin.val_succ]
      have hj_val : (j.1 : ℝ) = k := rfl
      rw [Nat.cast_add, Nat.cast_one, hj_val]
      have hnn : 0 ≤ (x - g.x 0) / g.stepLen := by
        refine div_nonneg ?_ hstep.le
        have h0 : 0 ≤ ((g.l n).1 : ℝ) * g.stepLen := mul_nonneg (Nat.cast_nonneg _) hstep.le
        linarith [hxD.1, h0]
      rcases le_or_gt ((g.r n).1 - 1) ⌊(x - g.x 0) / g.stepLen⌋₊ with hge | hlt
      · have hk_eq : k = (g.r n).1 - 1 := min_eq_right hge
        have hfl : (((g.r n).1 - 1 : ℕ) : ℝ) ≤ (x - g.x 0) / g.stepLen :=
          le_trans (by exact_mod_cast hge) (Nat.floor_le hnn)
        have hlo := (le_div_iff₀ hstep).mp hfl
        have hge1 : 1 ≤ (g.r n).1 := by omega
        have hcast : (((g.r n).1 - 1 : ℕ) : ℝ) = ((g.r n).1 : ℝ) - 1 := by
          rw [Nat.cast_sub hge1, Nat.cast_one]
        rw [hcast] at hlo
        have hk1 : (k : ℝ) = ((g.r n).1 : ℝ) - 1 := by rw [hk_eq, hcast]
        rw [hk1]
        exact ⟨by linarith, by linarith [hxD.2]⟩
      · have hk_eq : k = ⌊(x - g.x 0) / g.stepLen⌋₊ := min_eq_left hlt.le
        rw [hk_eq]
        exact ⟨by nlinarith [(le_div_iff₀ hstep).mp (Nat.floor_le hnn)],
          by nlinarith [(div_lt_iff₀ hstep).mp (Nat.lt_floor_add_one ((x - g.x 0) / g.stepLen))]⟩
    exact hall j (hj_sub_D.trans (subset_biUnion_of_mem hn)) hx_sub_j

private lemma complGrid_nonempty_iff (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    (complGrid g r m).Nonempty ↔ g.basicSet r 0 ≠ g.basicSet r 1 := by
  constructor
  · rintro ⟨i', hi'⟩ heq
    rw [mem_complGrid_iff] at hi'
    have hTFAE := g.equivalent_cr_tfae r
    have h5 : ∀ k : ℕ, g.thetaSet r (k + 1) = g.thetaTilde r k := (hTFAE.out 1 5).mp (by
      rw [← g.basicSet_zero r, ← g.basicSet_one r, heq])
    have hall : ∀ k : ℕ, g.thetaSet r k = Finset.univ := fun k ↦ by
      induction k with
      | zero => exact g.thetaSet_zero r
      | succ k ih =>
        rw [h5 k]
        ext j
        simp only [Finset.mem_univ, iff_true, mem_thetaTilde_iff]
        obtain ⟨i, c, rfl⟩ := g.exists_gridChild_eq r k j
        exact ⟨i, ih ▸ Finset.mem_univ i, c, rfl⟩
    exact hi' ((hall (m + 1)) ▸ Finset.mem_univ i')
  · intro hne
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : g.thetaSet r (m + 1) = Finset.univ := by
      ext i'; simp only [Finset.mem_univ, iff_true]
      by_contra hnot
      have hmem : i' ∈ complGrid g r m := (mem_complGrid_iff g r m i').mpr hnot
      rw [hemp] at hmem
      exact Finset.notMem_empty i' hmem
    have hB1_sub : g.basicSet r 1 ⊆ g.basicSet r (m + 2) := by
      intro x hx
      rw [basicSet_one] at hx
      obtain ⟨n, hn, hxI⟩ := mem_iUnion₂.mp hx
      obtain ⟨t, rfl⟩ := g.exists_sccElem_eq_of_mem_scc r hn
      let i0 : Fin (g.gridCount r 0) := g.gridIndexEquiv r 0 (t, 0)
      have hxI0 : x ∈ g.gridInterval r 0 i0 := by
        rw [g.gridInterval_zero, g.gridOwner_gridIndexEquiv]; exact hxI
      have hstep : ∃ i' : Fin (g.gridCount r (m + 1)), x ∈ g.gridInterval r (m + 1) i' := by
        suffices ∀ k : ℕ, ∃ j : Fin (g.gridCount r k), x ∈ g.gridInterval r k j from this (m + 1)
        intro k
        induction k with
        | zero => exact ⟨i0, hxI0⟩
        | succ k ih =>
          obtain ⟨j, hj⟩ := ih
          rw [← g.iUnion_gridInterval_gridChild r k j] at hj
          obtain ⟨c, hc⟩ := mem_iUnion.mp hj
          exact ⟨g.gridChild r k j c, hc⟩
      obtain ⟨i', hi'⟩ := hstep
      exact (g.mem_thetaSet_iff_subset_basicSet r (m + 1) i').mp (hall ▸ Finset.mem_univ i') hi'
    have hB12 : g.basicSet r 1 = g.basicSet r 2 := Subset.antisymm
      (hB1_sub.trans (g.basicSet_antitone r (by omega : 2 ≤ m + 2))) (g.basicSet_succ_subset r 1)
    have hB01 := ((g.equivalent_cr_tfae r).out 2 1).mp hB12
    rw [← g.basicSet_zero r, ← g.basicSet_one r] at hB01
    exact hne hB01

/-- Lower bound `1 ≤ g.upperLambda r m`. -/
theorem one_le_upperLambda (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    1 ≤ g.upperLambda r m := by
  cases m with
  | zero =>
    rw [upperLambda_zero_def]
    split_ifs with hne
    · have ⟨i, hi⟩ := hne
      have h1 := (upperBoxDim_graph_Icc_bounds (g.x_castSucc_lt_succ i)
        (g.toRFIFData.continuousOn_rfifFun.mono (g.subinterval_subset_total i))).1
      exact h1.trans (Finset.le_sup'
        (fun j ↦ (Metric.upperBoxDim (graph g.toRFIFData.rfifFun (g.subinterval j))).toReal) hi)
    · exact le_rfl
  | succ m =>
    rw [upperLambda_succ_def]
    split_ifs with hne
    · have ⟨i', hi'⟩ := hne
      have hc : ContinuousOn g.toRFIFData.rfifFun
          (Icc (g.gridLeft r (m + 1) i') (g.gridRight r (m + 1) i')) :=
        g.toRFIFData.continuousOn_rfifFun.mono ((g.gridInterval_eq_Icc r (m + 1) i') ▸
          ((g.gridInterval_subset_subinterval r (m + 1) i').trans (g.subinterval_subset_total _)))
      have h1 : 1 ≤ (Metric.upperBoxDim
          (graph g.toRFIFData.rfifFun (g.gridInterval r (m + 1) i'))).toReal := by
        simpa only [← g.gridInterval_eq_Icc r (m + 1) i'] using
          (upperBoxDim_graph_Icc_bounds (g.gridLeft_lt_gridRight r (m + 1) i') hc).1
      exact h1.trans (Finset.le_sup' (fun j ↦ (Metric.upperBoxDim
        (graph g.toRFIFData.rfifFun (g.gridInterval r (m + 1) j))).toReal) hi')
    · exact le_rfl

/-- Upper bound `g.upperLambda r m ≤ 2`. -/
theorem upperLambda_le_two (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    g.upperLambda r m ≤ 2 := by
  cases m with
  | zero =>
    rw [upperLambda_zero_def]
    split_ifs with hne
    · refine Finset.sup'_le hne _ fun i _ ↦ ?_
      exact (upperBoxDim_graph_Icc_bounds (g.x_castSucc_lt_succ i)
        (g.toRFIFData.continuousOn_rfifFun.mono (g.subinterval_subset_total i))).2.1
    · norm_num
  | succ m =>
    rw [upperLambda_succ_def]
    split_ifs with hne
    · refine Finset.sup'_le hne _ fun i' _ ↦ ?_
      have hc : ContinuousOn g.toRFIFData.rfifFun
          (Icc (g.gridLeft r (m + 1) i') (g.gridRight r (m + 1) i')) :=
        g.toRFIFData.continuousOn_rfifFun.mono ((g.gridInterval_eq_Icc r (m + 1) i') ▸
          ((g.gridInterval_subset_subinterval r (m + 1) i').trans (g.subinterval_subset_total _)))
      simpa only [← g.gridInterval_eq_Icc r (m + 1) i'] using
        (upperBoxDim_graph_Icc_bounds (g.gridLeft_lt_gridRight r (m + 1) i') hc).2.1
    · norm_num

private lemma subinterval_subset_basicSet_zero_of_interior_inter_gridDomain (g : GenAffineRFIF)
    (r : Fin g.sccCount) {m : ℕ} {i' : Fin (g.gridCount r (m + 1))} {n_i : Fin g.N}
    (hsub : g.gridDomain r (m + 1) i' ⊆ g.subinterval n_i) :
    g.subinterval n_i ⊆ g.basicSet r 0 := by
  let a := g.gridDomainLeft r (m + 1) i'
  let b := g.gridDomainRight r (m + 1) i'
  have hab : a < b := g.gridDomainLeft_lt_gridDomainRight r (m + 1) i'
  let mid := (a + b) / 2
  have hmid_mem : mid ∈ g.gridDomain r (m + 1) i' := by
    rw [g.gridDomain_eq_Icc]; dsimp only [mid, a, b]; exact ⟨by linarith, by linarith⟩
  have hmid_I : mid ∈ interior (g.subinterval n_i) := by
    have ha_I := hsub (g.gridDomain_eq_Icc r (m + 1) i' ▸ left_mem_Icc.mpr hab.le)
    have hb_I := hsub (g.gridDomain_eq_Icc r (m + 1) i' ▸ right_mem_Icc.mpr hab.le)
    rw [RFIFData.subinterval_def, interior_Icc]
    rw [RFIFData.mem_subinterval_iff] at ha_I hb_I
    dsimp only [mid, a, b] at ha_I hb_I ⊢
    exact ⟨by linarith, by linarith⟩
  have hmid_D := g.gridDomain_subset_domainInterval r (m + 1) i' hmid_mem
  let own := g.gridOwner r (m + 1) i'
  rw [RFIFData.subinterval_def, interior_Icc, mem_Ioo] at hmid_I
  rw [RFIFData.mem_domainInterval_iff] at hmid_D
  have h_l : (g.l own).1 ≤ n_i.1 := by
    by_contra hlt
    have hle : n_i.succ ≤ g.l own := Fin.le_def.mpr (by simpa [Fin.val_succ] using lt_of_not_ge hlt)
    have hx := g.hx.monotone hle
    linarith [hmid_I.2, hmid_D.1]
  have h_r : n_i.1 + 1 ≤ (g.r own).1 := by
    by_contra hlt
    have hle : g.r own ≤ n_i.castSucc :=
      Fin.le_def.mpr (by simpa [Fin.val_castSucc] using lt_of_not_ge hlt)
    have hx := g.hx.monotone hle
    linarith [hmid_I.1, hmid_D.2]
  have hsub_D : g.subinterval n_i ⊆ g.domainInterval own := by
    intro y hy
    rw [RFIFData.mem_subinterval_iff] at hy
    rw [RFIFData.mem_domainInterval_iff]
    exact ⟨(g.hx.monotone (Fin.le_def.mpr h_l)).trans hy.1,
      hy.2.trans (g.hx.monotone (Fin.le_def.mpr h_r))⟩
  have hD_B0 : g.domainInterval own ⊆ g.basicSet r 0 := by
    rw [basicSet_zero]
    exact subset_biUnion_of_mem (g.gridOwner_mem_scc r (m + 1) i')
  exact hsub_D.trans hD_B0

private lemma not_subinterval_subset_basicSet_one_of_not_mem_scc (g : GenAffineRFIF)
    (r : Fin g.sccCount) {n_i : Fin g.N} (hn : n_i ∉ g.toRFIFData.scc r) :
    ¬ (g.subinterval n_i ⊆ g.basicSet r 1) := by
  intro hsub
  let mid := (g.x n_i.castSucc + g.x n_i.succ) / 2
  have hlt := g.x_castSucc_lt_succ n_i
  have hmid_B1 : mid ∈ g.basicSet r 1 :=
    hsub (by rw [RFIFData.mem_subinterval_iff]; dsimp only [mid]; exact ⟨by linarith, by linarith⟩)
  rw [basicSet_one] at hmid_B1
  obtain ⟨q, hq, hmid_q⟩ := mem_iUnion₂.mp hmid_B1
  have hne : n_i ≠ q := fun heq ↦ hn (heq ▸ hq)
  rw [RFIFData.mem_subinterval_iff] at hmid_q
  dsimp only [mid] at hmid_q
  rcases lt_or_gt_of_ne hne with h1 | h2
  · have := g.hx.monotone (Fin.succ_le_castSucc_iff.mpr h1); linarith
  · have := g.hx.monotone (Fin.succ_le_castSucc_iff.mpr h2); linarith

private lemma upperLambda_succ_succ_le (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    g.upperLambda r (m + 1) ≤ max (g.upperLambda r m) (g.upperLambda r 0) := by
  rw [upperLambda_succ_def]
  split_ifs with hne
  · refine Finset.sup'_le hne _ fun i' hi' ↦ ?_
    rw [mem_complGrid_iff] at hi'
    obtain ⟨n_i, p_i, hsub_cell⟩ := g.gridDomain_succ_eq_sub_cell r m i'
    have hD_sub_I : g.gridDomain r (m + 1) i' ⊆ g.subinterval n_i := by
      rw [hsub_cell, RFIFData.subinterval_def]
      intro y hy
      have hlen := g.gridLen_pos r m
      have hp_le : (p_i.1 : ℝ) + 1 ≤ (g.period r : ℝ) ^ m := by exact_mod_cast p_i.isLt
      have hstep : (g.period r : ℝ) ^ m * g.gridLen r m = g.stepLen :=
        (g.stepLen_eq_pow_mul_gridLen r m).symm
      refine ⟨by nlinarith [hy.1, Nat.cast_nonneg (α := ℝ) p_i.1], ?_⟩
      calc y ≤ g.x n_i.castSucc + ((p_i.1 : ℝ) + 1) * g.gridLen r m := hy.2
        _ ≤ g.x n_i.castSucc + (g.period r : ℝ) ^ m * g.gridLen r m := by nlinarith
        _ = g.x n_i.castSucc + g.stepLen := by rw [hstep]
        _ = g.x n_i.succ := by rw [← g.subinterval_len_eq n_i]; ring
    by_cases hn_scc : n_i ∈ g.toRFIFData.scc r
    · obtain ⟨t₀, ht₀⟩ := g.exists_sccElem_eq_of_mem_scc r hn_scc
      let j₀ : Fin (g.gridCount r m) := g.gridIndexEquiv r m (t₀, p_i)
      have hDj₀ : g.gridDomain r (m + 1) i' = g.gridInterval r m j₀ := by
        rw [hsub_cell, gridInterval_def, g.gridOwner_gridIndexEquiv, ht₀,
          g.gridOffset_gridIndexEquiv]
      obtain ⟨i₀, c, rfl⟩ := g.exists_gridChild_eq r m i'
      have hj₀_not : j₀ ∉ g.thetaSet r m := fun hj₀ ↦
        hi' (g.mem_thetaSet_succ_of_gridDomain_eq r m hj₀ hDj₀)
      cases m with
      | zero => exact absurd (g.thetaSet_zero r ▸ Finset.mem_univ j₀) hj₀_not
      | succ m' =>
        have hdim_I : (Metric.upperBoxDim (graph g.toRFIFData.rfifFun
              (g.gridInterval r (m' + 2) (g.gridChild r (m' + 1) i₀ c)))).toReal ≤
            (Metric.upperBoxDim (graph g.toRFIFData.rfifFun
              (g.gridInterval r (m' + 1) j₀))).toReal := by
          have h1 := g.upperBoxDim_graph_gridInterval_le_gridDomain r (m' + 2)
            (g.gridChild r (m' + 1) i₀ c)
          rw [hDj₀] at h1
          have h2 : Metric.upperBoxDim (graph g.toRFIFData.rfifFun
              (g.gridInterval r (m' + 1) j₀)) ≤ 2 := by
            rw [g.gridInterval_eq_Icc]
            exact upperBoxDim_graph_le_two (g.gridLeft_lt_gridRight r (m' + 1) j₀)
              (g.toRFIFData.continuousOn_rfifFun.mono ((g.gridInterval_eq_Icc r (m' + 1) j₀) ▸
                ((g.gridInterval_subset_subinterval r (m' + 1) j₀).trans
                  (g.subinterval_subset_total _))))
          exact ENNReal.toReal_mono (ne_top_of_le_ne_top (by simp) h2) h1
        have hj₀_mem : j₀ ∈ complGrid g r m' := (mem_complGrid_iff g r m' j₀).mpr hj₀_not
        have hle_lam : (Metric.upperBoxDim (graph g.toRFIFData.rfifFun
            (g.gridInterval r (m' + 1) j₀))).toReal ≤ g.upperLambda r (m' + 1) := by
          rw [upperLambda_succ_def, dite_eq_left_of_eq_true (eq_true ⟨j₀, hj₀_mem⟩)]
          exact Finset.le_sup' (fun j ↦ (Metric.upperBoxDim
            (graph g.toRFIFData.rfifFun (g.gridInterval r (m' + 1) j))).toReal) hj₀_mem
        exact (hdim_I.trans hle_lam).trans (le_max_left _ _)
    · have hsub_0 : g.subinterval n_i ⊆ g.basicSet r 0 :=
        g.subinterval_subset_basicSet_zero_of_interior_inter_gridDomain r hD_sub_I
      have hnsub_1 : ¬ (g.subinterval n_i ⊆ g.basicSet r 1) :=
        g.not_subinterval_subset_basicSet_one_of_not_mem_scc r hn_scc
      have hn_mem : n_i ∈ complSubintervals g r :=
        (mem_complSubintervals_iff g r n_i).mpr ⟨hsub_0, hnsub_1⟩
      have hle_lam0 : (Metric.upperBoxDim (graph g.toRFIFData.rfifFun
          (g.subinterval n_i))).toReal ≤ g.upperLambda r 0 := by
        rw [upperLambda_zero_def, dite_eq_left_of_eq_true (eq_true ⟨n_i, hn_mem⟩)]
        exact Finset.le_sup' (fun i ↦ (Metric.upperBoxDim
          (graph g.toRFIFData.rfifFun (g.subinterval i))).toReal) hn_mem
      have hdim_I : (Metric.upperBoxDim (graph g.toRFIFData.rfifFun
            (g.gridInterval r (m + 1) i'))).toReal ≤
          (Metric.upperBoxDim (graph g.toRFIFData.rfifFun (g.subinterval n_i))).toReal := by
        have h1 : Metric.upperBoxDim
              (graph g.toRFIFData.rfifFun (g.gridInterval r (m + 1) i')) ≤
            Metric.upperBoxDim (graph g.toRFIFData.rfifFun (g.subinterval n_i)) :=
          (g.upperBoxDim_graph_gridInterval_le_gridDomain r (m + 1) i').trans
            (Metric.upperBoxDim_mono fun (p : ℝ × ℝ) hp ↦ ⟨hD_sub_I hp.1, hp.2⟩)
        have h2 : Metric.upperBoxDim (graph g.toRFIFData.rfifFun (g.subinterval n_i)) ≤ 2 :=
          upperBoxDim_graph_le_two (g.x_castSucc_lt_succ n_i)
            (g.toRFIFData.continuousOn_rfifFun.mono (g.subinterval_subset_total n_i))
        exact ENNReal.toReal_mono (ne_top_of_le_ne_top (by simp) h2) h1
      exact (hdim_I.trans hle_lam0).trans (le_max_right _ _)
  · exact le_trans (g.one_le_upperLambda r 0) (le_max_right _ _)

/-- **Lemma `lem:box-up-eks`(1), numerical sequence** (`L1226`):
$\overline{\lambda}_{r, k} \le \overline{\lambda}_{r, 1}$ for all $k \ge 2$ (`m + 1` in 0-indexed
`upperLambda`). -/
theorem upperLambda_succ_le_zero (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    g.upperLambda r (m + 1) ≤ g.upperLambda r 0 := by
  induction m with
  | zero =>
    have h := g.upperLambda_succ_succ_le r 0
    rwa [max_self] at h
  | succ m ih =>
    exact (g.upperLambda_succ_succ_le r (m + 1)).trans (max_le ih le_rfl)

/-- **Lemma `lem:box-up-eks`(1)/(2) set identity** (`L1255`):
when $B_{r,0} \ne B_{r,1}$, for every $m : \mathbb{N}$ ($k = m + 2 \ge 2$),
$\overline{\dim}_B(\Gamma f|_{B_{r, 1} \setminus B_{r, m + 2}}) = \overline{\lambda}_{r, m + 2}$. -/
theorem upperBoxDim_graph_basicSet_one_sdiff_eq_upperLambda (g : GenAffineRFIF)
    (r : Fin g.sccCount) (hne : g.basicSet r 0 ≠ g.basicSet r 1) (m : ℕ) :
    Metric.upperBoxDim
        (graph g.toRFIFData.rfifFun (g.basicSet r 1 \ g.basicSet r (m + 2))) =
      ENNReal.ofReal (g.upperLambda r (m + 1)) := by
  let f := g.toRFIFData.rfifFun
  let S := complGrid g r m
  have hS_ne : S.Nonempty := (g.complGrid_nonempty_iff r m).mpr hne
  have hpt : ∀ i' : Fin (g.gridCount r (m + 1)),
      ENNReal.ofReal (Metric.upperBoxDim (graph f (g.gridInterval r (m + 1) i'))).toReal =
        Metric.upperBoxDim (graph f (g.gridInterval r (m + 1) i')) := fun i' ↦ by
    have hc : ContinuousOn f (Icc (g.gridLeft r (m + 1) i') (g.gridRight r (m + 1) i')) :=
      g.toRFIFData.continuousOn_rfifFun.mono ((g.gridInterval_eq_Icc r (m + 1) i') ▸
        ((g.gridInterval_subset_subinterval r (m + 1) i').trans (g.subinterval_subset_total _)))
    have heq := (upperBoxDim_graph_Icc_bounds (g.gridLeft_lt_gridRight r (m + 1) i') hc).2.2
    simpa only [← g.gridInterval_eq_Icc r (m + 1) i'] using heq
  have h_lam_eq : ENNReal.ofReal (g.upperLambda r (m + 1)) =
      S.sup' hS_ne fun i' ↦ Metric.upperBoxDim (graph f (g.gridInterval r (m + 1) i')) := by
    rw [upperLambda_succ_def, dite_eq_left_of_eq_true (eq_true hS_ne), ENNReal.ofReal_finset_sup']
    simp_rw [show ∀ i',
        ENNReal.ofReal (Metric.upperBoxDim (graph g.toRFIFData.rfifFun
          (g.gridInterval r (m + 1) i'))).toReal =
        Metric.upperBoxDim (graph f (g.gridInterval r (m + 1) i')) from hpt]
    rfl
  rw [h_lam_eq]
  refine le_antisymm ?_ ?_
  · have hcov : g.basicSet r 1 \ g.basicSet r (m + 2) ⊆
        ⋃ i' ∈ S, g.gridInterval r (m + 1) i' := by
      intro x ⟨hx1, hx2⟩
      rw [basicSet_one] at hx1
      obtain ⟨n, hn, hxI⟩ := mem_iUnion₂.mp hx1
      obtain ⟨t, rfl⟩ := g.exists_sccElem_eq_of_mem_scc r hn
      let i0 : Fin (g.gridCount r 0) := g.gridIndexEquiv r 0 (t, 0)
      have hxI0 : x ∈ g.gridInterval r 0 i0 := by
        rw [g.gridInterval_zero, g.gridOwner_gridIndexEquiv]; exact hxI
      have hex_grid : ∀ k : ℕ, ∃ j : Fin (g.gridCount r k), x ∈ g.gridInterval r k j := fun k ↦ by
        induction k with
        | zero => exact ⟨i0, hxI0⟩
        | succ k ih =>
          obtain ⟨j, hj⟩ := ih
          rw [← g.iUnion_gridInterval_gridChild r k j] at hj
          obtain ⟨c, hc⟩ := mem_iUnion.mp hj
          exact ⟨g.gridChild r k j c, hc⟩
      obtain ⟨i', hi'⟩ := hex_grid (m + 1)
      have hi'_not : i' ∉ g.thetaSet r (m + 1) := fun hmem ↦
        hx2 ((g.mem_thetaSet_iff_subset_basicSet r (m + 1) i').mp hmem hi')
      exact mem_iUnion₂.mpr ⟨i', (mem_complGrid_iff g r m i').mpr hi'_not, hi'⟩
    calc Metric.upperBoxDim (graph f (g.basicSet r 1 \ g.basicSet r (m + 2)))
        ≤ Metric.upperBoxDim (⋃ i' ∈ S, graph f (g.gridInterval r (m + 1) i')) :=
          Metric.upperBoxDim_mono (fun p ⟨hp1, hp2⟩ ↦ by
            obtain ⟨i', hi', hpi'⟩ := mem_iUnion₂.mp (hcov hp1)
            exact mem_iUnion₂.mpr ⟨i', hi', hpi', hp2⟩)
      _ ≤ S.sup fun i' ↦ Metric.upperBoxDim (graph f (g.gridInterval r (m + 1) i')) :=
          upperBoxDim_biUnion_finset S _
      _ ≤ S.sup' hS_ne fun i' ↦ Metric.upperBoxDim (graph f (g.gridInterval r (m + 1) i')) :=
          Finset.sup_le fun i' hi' ↦
            Finset.le_sup' (fun j ↦ Metric.upperBoxDim (graph f (g.gridInterval r (m + 1) j))) hi'
  · refine Finset.sup'_le hS_ne _ fun i' hi' ↦ ?_
    rw [mem_complGrid_iff] at hi'
    have hemp := g.interior_gridInterval_inter_basicSet_empty r (m + 1) hi'
    have hdense_I : g.gridInterval r (m + 1) i' ⊆
        closure (g.gridInterval r (m + 1) i' \ g.basicSet r (m + 2)) := by
      have hcl_int : closure (interior (g.gridInterval r (m + 1) i')) =
          g.gridInterval r (m + 1) i' := by
        rw [g.gridInterval_eq_Icc, interior_Icc,
          closure_Ioo (g.gridLeft_lt_gridRight r (m + 1) i').ne]
      have h_int_sub : interior (g.gridInterval r (m + 1) i') ⊆
          closure (g.gridInterval r (m + 1) i' \ g.basicSet r (m + 2)) := by
        intro z hz
        rw [_root_.mem_closure_iff]
        intro U hU hzU
        let W := U ∩ interior (g.gridInterval r (m + 1) i')
        have hW_open : IsOpen W := hU.inter isOpen_interior
        have hW_nonempty : (W \ g.basicSet r (m + 2)).Nonempty := by
          by_contra hnot
          rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hnot
          have hW_sub : W ⊆ g.gridInterval r (m + 1) i' ∩ g.basicSet r (m + 2) :=
            subset_inter (inter_subset_right.trans interior_subset) hnot
          have hW_int := interior_mono hW_sub
          rw [hW_open.interior_eq, hemp] at hW_int
          exact hW_int ⟨hzU, hz⟩
        obtain ⟨w, ⟨hwU, hwI⟩, hwB⟩ := hW_nonempty
        exact ⟨w, hwU, interior_subset hwI, hwB⟩
      calc g.gridInterval r (m + 1) i'
          = closure (interior (g.gridInterval r (m + 1) i')) := hcl_int.symm
        _ ⊆ closure (g.gridInterval r (m + 1) i' \ g.basicSet r (m + 2)) :=
            closure_minimal h_int_sub isClosed_closure
    have hsub_B1 : g.gridInterval r (m + 1) i' ⊆ g.basicSet r 1 :=
      (g.gridInterval_subset_subinterval r (m + 1) i').trans (by
        rw [basicSet_one]; exact subset_biUnion_of_mem (g.gridOwner_mem_scc r (m + 1) i'))
    have hgraph_sub : graph f (g.gridInterval r (m + 1) i') ⊆
        closure (graph f (g.basicSet r 1 \ g.basicSet r (m + 2))) := by
      rintro ⟨x, y⟩ ⟨hxI, hy_eq⟩
      dsimp only at hxI hy_eq
      subst hy_eq
      have hmem_cl : x ∈ closure (g.gridInterval r (m + 1) i' \ g.basicSet r (m + 2)) :=
        hdense_I hxI
      have htot_sub : g.gridInterval r (m + 1) i' ⊆ g.totalInterval :=
        (g.gridInterval_subset_subinterval r (m + 1) i').trans (g.subinterval_subset_total _)
      have hcont : ContinuousWithinAt (fun t ↦ (t, f t)) g.totalInterval x :=
        continuousAt_id.continuousWithinAt.prodMk
          (g.toRFIFData.continuousOn_rfifFun x (htot_sub hxI))
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨δ, hδ, hmap⟩ := Metric.continuousWithinAt_iff.mp hcont ε hε
      obtain ⟨w, hw, hwx⟩ := Metric.mem_closure_iff.mp hmem_cl δ hδ
      have hw_tot : w ∈ g.totalInterval := htot_sub hw.1
      refine ⟨(w, f w), ⟨⟨hsub_B1 hw.1, hw.2⟩, rfl⟩, ?_⟩
      rw [dist_comm] at hwx ⊢
      exact hmap hw_tot hwx
    calc Metric.upperBoxDim (graph f (g.gridInterval r (m + 1) i'))
        ≤ Metric.upperBoxDim (closure (graph f (g.basicSet r 1 \ g.basicSet r (m + 2)))) :=
          Metric.upperBoxDim_mono hgraph_sub
      _ = Metric.upperBoxDim (graph f (g.basicSet r 1 \ g.basicSet r (m + 2))) :=
          Metric.upperBoxDim_closure _

/-- **Lemma `lem:box-up-eks`(1)** (`L1228`):
for all $r$ and $k = m + 2 \ge 2$,
$\overline{\dim}_B(\Gamma f|_{B_{r, 1} \setminus B_{r, m + 2}}) \le \overline{\lambda}_{r, 1}$. -/
theorem upperBoxDim_graph_basicSet_one_sdiff_le (g : GenAffineRFIF) (r : Fin g.sccCount)
    (m : ℕ) :
    Metric.upperBoxDim
        (graph g.toRFIFData.rfifFun (g.basicSet r 1 \ g.basicSet r (m + 2))) ≤
      ENNReal.ofReal (g.upperLambda r 0) := by
  by_cases heq : g.basicSet r 0 = g.basicSet r 1
  · have h2 : g.basicSet r 1 = g.basicSet r (m + 2) := by
      have hTFAE := g.equivalent_cr_tfae r
      have h3 : ∀ k ≥ 1, g.basicSet r k = g.basicSet r (k + 1) :=
        (hTFAE.out 1 3).mp (by rw [← g.basicSet_zero r, ← g.basicSet_one r, heq])
      have hall : ∀ d : ℕ, g.basicSet r 1 = g.basicSet r (1 + d) := fun d ↦ by
        induction d with
        | zero => rfl
        | succ d ih => rw [ih, ← Nat.add_assoc]; exact h3 (1 + d) (by omega)
      simpa only [Nat.add_comm 1 (m + 1)] using hall (m + 1)
    have hemp : g.basicSet r 1 \ g.basicSet r (m + 2) = ∅ := by rw [h2, sdiff_self]
    rw [hemp, graph_empty, Metric.upperBoxDim_empty]
    exact bot_le
  · rw [g.upperBoxDim_graph_basicSet_one_sdiff_eq_upperLambda r heq m]
    exact ENNReal.ofReal_le_ofReal (g.upperLambda_succ_le_zero r m)

/-- **Lemma `lem:box-up-eks`(2)** (sharp nonvanishing form, `L1230`):
if $S_n(x) \ne 0$ on $D_n$ for all $n \in \Lambda_r$, then $\overline{\lambda}_{r, m} =
\overline{\lambda}_{r, 0}$ ($\overline{\lambda}_{r, k} = \overline{\lambda}_{r, 1}$) for all
$m \in \mathbb{N}$. -/
theorem upperLambda_eq_of_ne_zero (g : GenAffineRFIF) (r : Fin g.sccCount)
    (hS : ∀ n ∈ g.toRFIFData.scc r, ∀ x ∈ g.domainInterval n, g.S n x ≠ 0) :
    ∀ m : ℕ, g.upperLambda r m = g.upperLambda r 0 := by
  by_cases heq : g.basicSet r 0 = g.basicSet r 1
  · intro m
    cases m with
    | zero => rfl
    | succ m =>
      have hnot0 : ¬ (complSubintervals g r).Nonempty :=
        mt (g.complSubintervals_nonempty_iff r).mp (not_not.mpr heq)
      have hnotm : ¬ (complGrid g r m).Nonempty :=
        mt (g.complGrid_nonempty_iff r m).mp (not_not.mpr heq)
      have h0 : g.upperLambda r 0 = 1 := by
        rw [upperLambda_zero_def, dite_eq_right_of_eq_false (eq_false hnot0)]
      have hm : g.upperLambda r (m + 1) = 1 := by
        rw [upperLambda_succ_def, dite_eq_right_of_eq_false (eq_false hnotm)]
      rw [h0, hm]
  · have h01 : g.upperLambda r 0 ≤ g.upperLambda r 1 := by
      have hne0 := (g.complSubintervals_nonempty_iff r).mpr heq
      rw [upperLambda_zero_def, dite_eq_left_of_eq_true (eq_true hne0)]
      refine Finset.sup'_le hne0 _ fun t ht ↦ ?_
      rw [mem_complSubintervals_iff] at ht
      have ht_scc : t ∉ g.toRFIFData.scc r := fun hm ↦ ht.2 (by
        rw [basicSet_one]; exact subset_biUnion_of_mem hm)
      let mid := (g.x t.castSucc + g.x t.succ) / 2
      have hlt := g.x_castSucc_lt_succ t
      have hmid_B0 : mid ∈ g.basicSet r 0 :=
        ht.1 (by
          rw [RFIFData.mem_subinterval_iff]; dsimp only [mid]; exact ⟨by linarith, by linarith⟩)
      rw [basicSet_zero] at hmid_B0
      obtain ⟨n, hn_scc, hmid_D⟩ := mem_iUnion₂.mp hmid_B0
      have hlt_x : g.x t.castSucc < mid ∧ mid < g.x t.succ := by
        dsimp only [mid]; exact ⟨by linarith, by linarith⟩
      rw [RFIFData.mem_domainInterval_iff] at hmid_D
      have h_l : (g.l n).1 ≤ t.1 := by
        by_contra hlt_l
        have hle : t.succ ≤ g.l n :=
          Fin.le_def.mpr (by simpa [Fin.val_succ] using lt_of_not_ge hlt_l)
        have hx := g.hx.monotone hle
        linarith [hlt_x.2, hmid_D.1]
      have h_r : t.1 + 1 ≤ (g.r n).1 := by
        by_contra hlt_r
        have hle : g.r n ≤ t.castSucc :=
          Fin.le_def.mpr (by simpa [Fin.val_castSucc] using lt_of_not_ge hlt_r)
        have hx := g.hx.monotone hle
        linarith [hlt_x.1, hmid_D.2]
      have hcell_eq : Icc (g.x 0 + (t.1 : ℝ) * g.gridLen r 0)
          (g.x 0 + ((t.1 : ℝ) + 1) * g.gridLen r 0) = g.subinterval t := by
        rw [g.gridLen_zero, RFIFData.subinterval_def, g.x_eq_add_mul_stepLen t.castSucc,
          g.x_eq_add_mul_stepLen t.succ, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      have hlo : (g.l n).1 * g.period r ^ 0 ≤ t.1 := by simpa only [pow_zero, mul_one] using h_l
      have hi : t.1 + 1 ≤ (g.r n).1 * g.period r ^ 0 := by simpa only [pow_zero, mul_one] using h_r
      obtain ⟨j, hj_own, hj_im⟩ := g.image_L_gridCell r 0 hn_scc t.1 hlo hi
      rw [hcell_eq] at hj_im
      have hDt : g.subinterval t ⊆ g.domainInterval n := by
        intro y hy; rw [RFIFData.mem_subinterval_iff] at hy; rw [RFIFData.mem_domainInterval_iff]
        exact ⟨(g.hx.monotone (Fin.le_def.mpr h_l)).trans hy.1,
          hy.2.trans (g.hx.monotone (Fin.le_def.mpr h_r))⟩
      have hDj_eq : g.gridDomain r 1 j = g.subinterval t := by
        rw [gridDomain_def, hj_own, ← hj_im, g.image_domainMapInv_image_L n hDt]
      have hj_not : j ∉ g.thetaSet r 1 := fun hj ↦ by
        obtain ⟨_, _, j₀, _, hj₀_mem, _, hDj₀⟩ :=
          g.exists_mem_thetaSet_gridDomain_eq_of_mem_thetaSet_succ r 0 hj
        rw [hDj_eq, g.gridInterval_zero] at hDj₀
        have hsub_n₀ : g.subinterval t ⊆ g.basicSet r 1 := by
          rw [hDj₀, basicSet_one]
          exact subset_biUnion_of_mem (g.gridOwner_mem_scc r 0 j₀)
        exact ht.2 hsub_n₀
      have hS_eq := (g.boxDim_graph_gridInterval_eq_gridDomain_of_ne_zero r 1 j fun x hx ↦
        hS _ (g.gridOwner_mem_scc r 1 j) x (g.gridDomain_subset_domainInterval r 1 j hx)).1
      rw [hDj_eq] at hS_eq
      have hj_mem : j ∈ complGrid g r 0 := (mem_complGrid_iff g r 0 j).mpr hj_not
      rw [upperLambda_succ_def, dite_eq_left_of_eq_true (eq_true ⟨j, hj_mem⟩), ← hS_eq]
      exact Finset.le_sup' (fun j' ↦ (Metric.upperBoxDim
        (graph g.toRFIFData.rfifFun (g.gridInterval r (0 + 1) j'))).toReal) hj_mem
    have hmono : ∀ m : ℕ, g.upperLambda r (m + 1) ≤ g.upperLambda r (m + 2) := fun m ↦ by
      have hdim_le : Metric.upperBoxDim
            (graph g.toRFIFData.rfifFun (g.basicSet r 1 \ g.basicSet r (m + 2))) ≤
          Metric.upperBoxDim
            (graph g.toRFIFData.rfifFun (g.basicSet r 1 \ g.basicSet r (m + 3))) :=
        Metric.upperBoxDim_mono (fun _ ⟨⟨hx1, hx2⟩, hy⟩ ↦
          ⟨⟨hx1, fun hx3 ↦ hx2 (g.basicSet_succ_subset r (m + 2) hx3)⟩, hy⟩)
      rw [g.upperBoxDim_graph_basicSet_one_sdiff_eq_upperLambda r heq m,
        g.upperBoxDim_graph_basicSet_one_sdiff_eq_upperLambda r heq (m + 1)] at hdim_le
      exact (ENNReal.ofReal_le_ofReal_iff
        (le_trans zero_le_one (g.one_le_upperLambda r (m + 2)))).mp hdim_le
    intro m
    cases m with
    | zero => rfl
    | succ m =>
      have hge : g.upperLambda r 0 ≤ g.upperLambda r (m + 1) := by
        induction m with
        | zero => exact h01
        | succ m ih => exact ih.trans (hmono m)
      exact le_antisymm (g.upperLambda_succ_le_zero r m) hge

/-- **Lemma `lem:box-up-eks`(2)** (literal positivity corollary, `L1230`). -/
theorem upperLambda_eq_of_pos (g : GenAffineRFIF) (r : Fin g.sccCount)
    (hS : ∀ n ∈ g.toRFIFData.scc r, ∀ x ∈ g.domainInterval n, 0 < g.S n x) :
    ∀ m : ℕ, g.upperLambda r m = g.upperLambda r 0 :=
  g.upperLambda_eq_of_ne_zero r fun n hn x hx ↦ (hS n hn x hx).ne'

/-- If $B_{r, 0} = B_{r, 1}$, then $\overline{\lambda}_{r, 1} = 1$. -/
theorem upperLambda_zero_eq_one_of_basicSet_eq (g : GenAffineRFIF) (r : Fin g.sccCount)
    (heq : g.basicSet r 0 = g.basicSet r 1) : g.upperLambda r 0 = 1 := by
  have hnot0 : ¬ (complSubintervals g r).Nonempty :=
    mt (g.complSubintervals_nonempty_iff r).mp (not_not.mpr heq)
  rw [upperLambda_zero_def, dite_eq_right_of_eq_false (eq_false hnot0)]

/-- Upper bound on $\overline{\lambda}_{r, 1}$ from uniform bounds on complement subintervals
$I_i \subseteq B_{r, 0}$ with $I_i \not\subseteq B_{r, 1}$. -/
theorem upperLambda_zero_le_of_forall (g : GenAffineRFIF) (r : Fin g.sccCount) {D : ℝ}
    (hD : 1 ≤ D)
    (hle : ∀ i : Fin g.N,
      g.subinterval i ⊆ g.basicSet r 0 → ¬ (g.subinterval i ⊆ g.basicSet r 1) →
        Metric.upperBoxDim (graph g.toRFIFData.rfifFun (g.subinterval i)) ≤ ENNReal.ofReal D) :
    g.upperLambda r 0 ≤ D := by
  rw [upperLambda_zero_def]
  split_ifs with hne
  · refine Finset.sup'_le hne _ fun i hi ↦ ?_
    rw [mem_complSubintervals_iff] at hi
    exact ENNReal.toReal_le_of_le_ofReal (by linarith) (hle i hi.1 hi.2)
  · exact hD

end ComplementBoxDim

end GenAffineRFIF

end Papers.arxiv_2510_02754
