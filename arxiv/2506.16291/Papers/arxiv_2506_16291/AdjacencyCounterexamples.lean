module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lulu Fang, Carlos Gustavo Moreira, Zhichao
   Wang, Yiwei Zhang, "On fast Lyapunov spectra for Markov-Rényi maps", arXiv:2506.16291v1,
   https://arxiv.org/abs/2506.16291v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2506_16291.Defs

import PaperLib.MeasureTheory.Geometric.CantorGap
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Counterexamples Without the Adjacency Hypothesis (Examples 1.7 & 1.8)

Formalization of Examples 1.7 and 1.8 from Section 1.3 of `arXiv:2506.16291v1`, showing that
Hypothesis (1) (adjacency of consecutive branch intervals) in Definition 1.1 is essential for
Theorems A and B.

## Main declarations

* `PreMarkovRenyiMap`: piecewise $C^1$ countable-branch interval map satisfying Conditions (2)–(5)
  of Definition 1.1 without Condition (1), with its repeller and fast Lyapunov spectra.
* `base3Digits`: binary-to-ternary digit map into `{0, 2}`.
* `cantorCompL`, `cantorCompR`, `cantorCompFun`, `cantorCompMap`, `cantorCompMap_not_adjacent`,
  `example17_fastLyapunov_infty_ge`, `example17_refutes_theoremA_iii`: Example 1.7 ($\gamma =
  \log 3 / \log 2$, $C = 3$), $F_\psi(\infty) \ge \log 2 / \log 3$, refuting Theorem A(iii).
* `rtlCantorL`, `rtlCantorR`, `rtlCantorFun`, `rtlCantor_strictRightToLeft`, `rtlCantorMap`,
  `rtlCantorMap_not_adjacent`, `example18_fastLyapunov_ge`, `example18_refutes_theoremB`:
  Example 1.8 ($\gamma = 2\log 3 / \log 2$, $C = 9$), lower bound $\log 2 / (3\log 3)$ for
  $\psi(n) = 2^n$ and every $\alpha \in (0, \infty]$, refuting Theorem B(ii).
-/

@[expose] public section

namespace Papers.arxiv_2506_16291

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

/-! ## Section 1: Countable-branch interval maps without Hypothesis (1) -/

/-- A piecewise $C^1$ countable-branch interval map satisfying Conditions (2)–(5) of Definition 1.1,
omitting Hypothesis (1) (adjacency of consecutive branch intervals). -/
structure PreMarkovRenyiMap where
  /-- Left endpoint `l n` of the `n`-th branch interval `I_n = (l n, r n)`. -/
  l : ℕ+ → ℝ
  /-- Right endpoint `r n` of the `n`-th branch interval `I_n = (l n, r n)`. -/
  r : ℕ+ → ℝ
  hbounds : ∀ n : ℕ+, 0 ≤ l n ∧ l n < r n ∧ r n ≤ 1
  hdisj : Pairwise fun m n : ℕ+ ↦ Disjoint (Ioo (l m) (r m)) (Ioo (l n) (r n))
  /-- Underlying interval map `T : ℝ → ℝ`. -/
  toFun : ℝ → ℝ
  hmaps : MapsTo toFun (⋃ n : ℕ+, Icc (l n) (r n)) (Icc 0 1)
  /-- Local `C^1` diffeomorphic extension of the `n`-th branch `T|_{I_n}`. -/
  branchExt : ℕ+ → ℝ → ℝ
  /-- Open neighborhood of `[l n, r n]` on which `branchExt n` is a `C^1` diffeomorphism. -/
  branchNbhd : ℕ+ → Set ℝ
  hnbhd_open : ∀ n : ℕ+, IsOpen (branchNbhd n)
  hnbhd_sub : ∀ n : ℕ+, Icc (l n) (r n) ⊆ branchNbhd n
  hext_eq : ∀ n : ℕ+, EqOn toFun (branchExt n) (Ioo (l n) (r n))
  hext_c1 : ∀ n : ℕ+, ContDiffOn ℝ 1 (branchExt n) (branchNbhd n)
  hext_inj : ∀ n : ℕ+, InjOn (branchExt n) (branchNbhd n)
  hext_deriv_ne : ∀ n : ℕ+, ∀ x ∈ branchNbhd n, deriv (branchExt n) x ≠ 0
  hexp : ∃ (p : ℝ) (m : ℕ), 1 ≤ m ∧ p ∈ (⋃ n : ℕ+, Icc (l n) (r n)) ∧ toFun p = p ∧
    (∃ n : ℕ+, p ∈ Icc (l n) (r n) ∧ branchExt n p = p ∧ 1 ≤ |deriv (branchExt n) p|) ∧
    ∀ x : ℝ, (∀ k < m, (toFun^[k]) x ∈ ⋃ n : ℕ+, Ioo (l n) (r n)) →
      x ≠ p → 1 < |deriv (toFun^[m]) x|
  hfull : ∀ n : ℕ+, closure (toFun '' Ioo (l n) (r n)) = Icc 0 1
  /-- Derivative growth exponent `γ > 1` in Condition (5). -/
  γ : ℝ
  hγ : 1 < γ
  /-- Derivative comparison constant `C > 1` in Condition (5). -/
  C : ℝ
  hC : 1 < C
  hderiv : ∀ (n : ℕ+) (x : ℝ), x ∈ Icc (l n) (r n) →
    C⁻¹ * ((n : ℕ) : ℝ) ^ γ ≤ |deriv (branchExt n) x| ∧
    |deriv (branchExt n) x| ≤ C * ((n : ℕ) : ℝ) ^ γ

namespace PreMarkovRenyiMap

variable (M : PreMarkovRenyiMap)

/-- The `n`-th open branch interval `I_n = (l n, r n)`. -/
def interval (n : ℕ+) : Set ℝ := Ioo (M.l n) (M.r n)

/-- The union of all open branch intervals `⋃_{n ≥ 1} I_n`. -/
def openUnion : Set ℝ := ⋃ n : ℕ+, M.interval n

/-- The invariant repeller `Λ = ⋂_{k ≥ 0} T^{-k}(⋃_{n ≥ 1} I_n)`. -/
def repeller : Set ℝ := ⋂ k : ℕ, (M.toFun^[k]) ⁻¹' M.openUnion

/-- Fast Lyapunov level set `J_ψ(α)`. -/
def fastLyapunovLevelSet (ψ : ℕ → ℝ) (α : ℝ≥0∞) : Set ℝ :=
  {x ∈ M.repeller |
    Tendsto (fun n : ℕ ↦ ((Real.log |deriv (M.toFun^[n]) x| / ψ n : ℝ) : EReal))
      atTop (𝓝 (α : EReal))}

/-- Fast Lyapunov spectrum `F_ψ(α) = dim_H J_ψ(α)`. -/
noncomputable def fastLyapunovSpectrum (ψ : ℕ → ℝ) (α : ℝ≥0∞) : ℝ≥0∞ :=
  dimH (M.fastLyapunovLevelSet ψ α)

/-- Upper fast Lyapunov level set `overline{J}_ψ(α)`. -/
def upperFastLyapunovLevelSet (ψ : ℕ → ℝ) (α : ℝ≥0∞) : Set ℝ :=
  {x ∈ M.repeller |
    limsup (fun n : ℕ ↦ ((Real.log |deriv (M.toFun^[n]) x| / ψ n : ℝ) : EReal)) atTop =
      (α : EReal)}

/-- Lower fast Lyapunov level set `underline{J}_ψ(α)`. -/
def lowerFastLyapunovLevelSet (ψ : ℕ → ℝ) (α : ℝ≥0∞) : Set ℝ :=
  {x ∈ M.repeller |
    liminf (fun n : ℕ ↦ ((Real.log |deriv (M.toFun^[n]) x| / ψ n : ℝ) : EReal)) atTop =
      (α : EReal)}

/-- Upper fast Lyapunov spectrum `overline{F}_ψ(α) = dim_H overline{J}_ψ(α)`. -/
noncomputable def upperFastLyapunovSpectrum (ψ : ℕ → ℝ) (α : ℝ≥0∞) : ℝ≥0∞ :=
  dimH (M.upperFastLyapunovLevelSet ψ α)

/-- Lower fast Lyapunov spectrum `underline{F}_ψ(α) = dim_H underline{J}_ψ(α)`. -/
noncomputable def lowerFastLyapunovSpectrum (ψ : ℕ → ℝ) (α : ℝ≥0∞) : ℝ≥0∞ :=
  dimH (M.lowerFastLyapunovLevelSet ψ α)

lemma fastLyapunovSpectrum_le_upper (ψ : ℕ → ℝ) (α : ℝ≥0∞) :
    M.fastLyapunovSpectrum ψ α ≤ M.upperFastLyapunovSpectrum ψ α :=
  dimH_mono fun _ hx ↦ ⟨hx.1, hx.2.limsup_eq⟩

lemma fastLyapunovSpectrum_le_lower (ψ : ℕ → ℝ) (α : ℝ≥0∞) :
    M.fastLyapunovSpectrum ψ α ≤ M.lowerFastLyapunovSpectrum ψ α :=
  dimH_mono fun _ hx ↦ ⟨hx.1, hx.2.liminf_eq⟩

end PreMarkovRenyiMap

/-- Affine map sending `[a, b]` onto `[0, 1]` via `x ↦ (x - a) / (b - a)`. -/
noncomputable def affineBranch (a b x : ℝ) : ℝ := (x - a) / (b - a)

/-- Piecewise affine full-branch map sending each closed interval `[l n, r n]` affinely onto
`[0, 1]` with `l n ↦ 0`, `r n ↦ 1` (defaulting to `0` off `⋃ n, [l n, r n]`). -/
noncomputable def piecewiseAffineFun (l r : ℕ+ → ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ n : ℕ+, x ∈ Icc (l n) (r n) then affineBranch (l h.choose) (r h.choose) x else 0

lemma piecewiseAffineFun_eq_of_mem_Icc {l r : ℕ+ → ℝ}
    (hdisj : Pairwise fun m n : ℕ+ ↦ Disjoint (Icc (l m) (r m)) (Icc (l n) (r n)))
    {n : ℕ+} {x : ℝ} (hx : x ∈ Icc (l n) (r n)) :
    piecewiseAffineFun l r x = (x - l n) / (r n - l n) := by
  classical
  have hex : ∃ m : ℕ+, x ∈ Icc (l m) (r m) := ⟨n, hx⟩
  have hch : hex.choose = n := by
    by_contra hne; exact Set.disjoint_left.mp (hdisj hne) hex.choose_spec hx
  simp only [piecewiseAffineFun, affineBranch, hex, ↓reduceDIte, hch]

lemma hasDerivAt_affineBranch (a b x : ℝ) : HasDerivAt (affineBranch a b) (b - a)⁻¹ x := by
  change HasDerivAt (fun y : ℝ ↦ (y - a) / (b - a)) (b - a)⁻¹ x
  simpa only [one_div] using ((hasDerivAt_id' x).sub_const a).div_const (b - a)

lemma contDiffOn_affineBranch (a b : ℝ) : ContDiffOn ℝ 1 (affineBranch a b) Set.univ :=
  ((contDiffOn_id.sub (contDiffOn_const (c := a))).mul
    (contDiffOn_const (c := (b - a)⁻¹))).congr fun _ _ ↦ by simp [affineBranch, div_eq_mul_inv]

/-- Constructs a `PreMarkovRenyiMap` from pairwise disjoint closed subintervals `[l n, r n]`
of `[0, 1]` with slopes `(r n - l n)⁻¹ > 1` satisfying Conditions (3) and (5). -/
noncomputable def mkPiecewiseAffinePreMR {l r : ℕ+ → ℝ}
    (hbounds : ∀ n : ℕ+, 0 ≤ l n ∧ l n < r n ∧ r n ≤ 1)
    (hdisj : Pairwise fun m n : ℕ+ ↦ Disjoint (Icc (l m) (r m)) (Icc (l n) (r n)))
    (hslope : ∀ n : ℕ+, 1 < (r n - l n)⁻¹)
    (hfix : ∃ (p : ℝ) (n₀ : ℕ+), p ∈ Icc (l n₀) (r n₀) ∧ (p - l n₀) / (r n₀ - l n₀) = p)
    {γ C : ℝ} (hγ : 1 < γ) (hC : 1 < C)
    (hderiv : ∀ n : ℕ+,
      C⁻¹ * ((n : ℕ) : ℝ) ^ γ ≤ (r n - l n)⁻¹ ∧ (r n - l n)⁻¹ ≤ C * ((n : ℕ) : ℝ) ^ γ) :
    PreMarkovRenyiMap where
  l := l; r := r; hbounds := hbounds
  hdisj := fun _ _ hne ↦ (hdisj hne).mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  toFun := piecewiseAffineFun l r
  hmaps := fun _ hx ↦ by
    obtain ⟨n, hxn⟩ := mem_iUnion.mp hx; rw [piecewiseAffineFun_eq_of_mem_Icc hdisj hxn]
    have hpos : 0 < r n - l n := sub_pos.mpr (hbounds n).2.1
    exact ⟨div_nonneg (sub_nonneg.mpr hxn.1) hpos.le,
      (div_le_one hpos).mpr (sub_le_sub_right hxn.2 _)⟩
  branchExt := fun n ↦ affineBranch (l n) (r n)
  branchNbhd := fun _ ↦ Set.univ
  hnbhd_open := fun _ ↦ isOpen_univ
  hnbhd_sub := fun _ ↦ subset_univ _
  hext_eq := fun _ _ hx ↦ piecewiseAffineFun_eq_of_mem_Icc hdisj (Ioo_subset_Icc_self hx)
  hext_c1 := fun n ↦ contDiffOn_affineBranch (l n) (r n)
  hext_inj := fun n x _ y _ hxy ↦ by
    have := (div_left_inj₀ (sub_pos.mpr (hbounds n).2.1).ne').mp hxy; linarith
  hext_deriv_ne := fun n x _ ↦ by
    rw [(hasDerivAt_affineBranch (l n) (r n) x).deriv]
    exact inv_ne_zero (sub_pos.mpr (hbounds n).2.1).ne'
  hexp := by
    obtain ⟨p, n₀, hp_mem, hp_fix⟩ := hfix
    refine ⟨p, 1, le_rfl, mem_iUnion.mpr ⟨n₀, hp_mem⟩,
      (piecewiseAffineFun_eq_of_mem_Icc hdisj hp_mem).trans hp_fix, ⟨n₀, hp_mem, hp_fix, ?_⟩, ?_⟩
    · rw [(hasDerivAt_affineBranch (l n₀) (r n₀) p).deriv,
        abs_of_pos (inv_pos.mpr (sub_pos.mpr (hbounds n₀).2.1))]
      exact (hslope n₀).le
    · intro x hx _
      obtain ⟨n, hxn⟩ := mem_iUnion.mp (hx 0 Nat.zero_lt_one)
      have hev : piecewiseAffineFun l r =ᶠ[𝓝 x] affineBranch (l n) (r n) :=
        Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hxn) fun _ hy ↦
          piecewiseAffineFun_eq_of_mem_Icc hdisj (Ioo_subset_Icc_self hy)
      have hd := (hasDerivAt_affineBranch (l n) (r n) x).congr_of_eventuallyEq hev
      simpa only [Function.iterate_one, hd.deriv,
        abs_of_pos (inv_pos.mpr (sub_pos.mpr (hbounds n).2.1))] using hslope n
  hfull := fun n ↦ by
    have hpos : 0 < r n - l n := sub_pos.mpr (hbounds n).2.1
    have himg : piecewiseAffineFun l r '' Ioo (l n) (r n) = Ioo (0 : ℝ) 1 := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; rw [piecewiseAffineFun_eq_of_mem_Icc hdisj (Ioo_subset_Icc_self hx)]
        exact ⟨div_pos (sub_pos.mpr hx.1) hpos, (div_lt_one hpos).mpr (sub_lt_sub_right hx.2 _)⟩
      · intro hy; refine ⟨l n + (r n - l n) * y, ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩, ?_⟩
        rw [piecewiseAffineFun_eq_of_mem_Icc hdisj ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩]
        field_simp [hpos.ne']; ring
    rw [himg, closure_Ioo zero_ne_one]
  γ := γ; hγ := hγ; C := C; hC := hC
  hderiv := fun n x _ ↦ by
    rw [(hasDerivAt_affineBranch (l n) (r n) x).deriv,
      abs_of_pos (inv_pos.mpr (sub_pos.mpr (hbounds n).2.1))]
    exact hderiv n

private lemma not_adjacent_of_disj_Icc {l r : ℕ+ → ℝ} (hlt : ∀ n, l n < r n)
    (hdisj : Pairwise fun m n : ℕ+ ↦ Disjoint (Icc (l m) (r m)) (Icc (l n) (r n))) :
    ¬ ∀ n : ℕ+, ∃! x : ℝ,
      x ∈ frontier (Ioo (l n) (r n)) ∩ frontier (Ioo (l (n + 1)) (r (n + 1))) := by
  intro hadj; obtain ⟨x, ⟨hx1, hx2⟩, _⟩ := hadj 1
  rw [frontier_Ioo (hlt 1)] at hx1; rw [frontier_Ioo (hlt (1 + 1))] at hx2
  have hmem : ∀ {a b y : ℝ}, a < b → y ∈ ({a, b} : Set ℝ) → y ∈ Icc a b := fun h hy ↦ by
    rcases hy with rfl | rfl
    · exact left_mem_Icc.mpr h.le
    · exact right_mem_Icc.mpr h.le
  exact Set.disjoint_left.mp (hdisj (by decide : (1 : ℕ+) ≠ 1 + 1))
    (hmem (hlt 1) hx1) (hmem (hlt (1 + 1)) hx2)

private def cylEval (l r : ℕ+ → ℝ) (w : ℕ → ℕ+) : ℕ → ℝ → ℝ
  | 0, u => u
  | j + 1, u => cylEval l r w j (l (w j) + (r (w j) - l (w j)) * u)

private lemma cylEval_shift (l r : ℕ+ → ℝ) (w : ℕ → ℕ+) (j : ℕ) (u : ℝ) :
    cylEval l r w (j + 1) u =
      l (w 0) + (r (w 0) - l (w 0)) * cylEval l r (fun i ↦ w (i + 1)) j u := by
  induction j generalizing u with
  | zero => rfl
  | succ j ih =>
    change cylEval l r w (j + 1) (l (w (j + 1)) + (r (w (j + 1)) - l (w (j + 1))) * u) = _
    rw [ih]; rfl

private lemma iterate_mem_and_logDeriv_of_cylEval {l r : ℕ+ → ℝ}
    (hbounds : ∀ n : ℕ+, 0 ≤ l n ∧ l n < r n ∧ r n ≤ 1)
    (hdisj : Pairwise fun m n : ℕ+ ↦ Disjoint (Icc (l m) (r m)) (Icc (l n) (r n)))
    {w : ℕ → ℕ+} (hstrict : ∀ j : ℕ, 0 < l (w j) ∧ r (w j) < 1)
    {x : ℝ} (hx : ∀ j : ℕ, x ∈ Icc (cylEval l r w j 0) (cylEval l r w j 1)) :
    (∀ j : ℕ, ((piecewiseAffineFun l r)^[j]) x ∈ Ioo (l (w j)) (r (w j))) ∧
    (∀ n : ℕ, Real.log |deriv ((piecewiseAffineFun l r)^[n]) x| =
      ∑ j ∈ Finset.range n, Real.log (r (w j) - l (w j))⁻¹) := by
  have hstep : ∀ (w' : ℕ → ℕ+) (y : ℝ), (∀ j, 0 < l (w' j) ∧ r (w' j) < 1) →
      (∀ j, y ∈ Icc (cylEval l r w' j 0) (cylEval l r w' j 1)) →
      y ∈ Ioo (l (w' 0)) (r (w' 0)) ∧
        ∀ j, piecewiseAffineFun l r y ∈
          Icc (cylEval l r (fun i ↦ w' (i + 1)) j 0) (cylEval l r (fun i ↦ w' (i + 1)) j 1) := by
    intro w' y hst hy
    have hpos : 0 < r (w' 0) - l (w' 0) := sub_pos.mpr (hbounds (w' 0)).2.1
    have hy2 := hy 2; simp only [cylEval, mul_zero, add_zero, mul_one, add_sub_cancel] at hy2
    have hy_open : y ∈ Ioo (l (w' 0)) (r (w' 0)) :=
      ⟨by nlinarith [hy2.1, (hst 1).1], by nlinarith [hy2.2, (hst 1).2]⟩
    refine ⟨hy_open, fun j ↦ ?_⟩
    have hyj := hy (j + 1); rw [cylEval_shift, cylEval_shift] at hyj
    rw [piecewiseAffineFun_eq_of_mem_Icc hdisj (Ioo_subset_Icc_self hy_open)]
    exact ⟨(le_div_iff₀ hpos).mpr (by linarith [hyj.1]),
      (div_le_iff₀ hpos).mpr (by linarith [hyj.2])⟩
  have horb : ∀ j : ℕ, ∀ (w' : ℕ → ℕ+) (y : ℝ), (∀ i, 0 < l (w' i) ∧ r (w' i) < 1) →
      (∀ i, y ∈ Icc (cylEval l r w' i 0) (cylEval l r w' i 1)) →
      ((piecewiseAffineFun l r)^[j]) y ∈ Ioo (l (w' j)) (r (w' j)) := fun j ↦ by
    induction j with
    | zero => intro w' y hst hy; exact (hstep w' y hst hy).1
    | succ j ih =>
      intro w' y hst hy; rw [Function.iterate_succ_apply]
      exact ih (fun i ↦ w' (i + 1)) _ (fun i ↦ hst (i + 1)) (hstep w' y hst hy).2
  have hmem : ∀ j : ℕ, ((piecewiseAffineFun l r)^[j]) x ∈ Ioo (l (w j)) (r (w j)) :=
    fun j ↦ horb j w x hstrict hx
  have hderiv : ∀ n : ℕ, HasDerivAt ((piecewiseAffineFun l r)^[n])
      (∏ j ∈ Finset.range n, (r (w j) - l (w j))⁻¹) x := fun n ↦ by
    induction n with
    | zero => simpa using hasDerivAt_id x
    | succ n ih =>
      rw [Function.iterate_succ', Finset.prod_range_succ, mul_comm]
      have hev : piecewiseAffineFun l r =ᶠ[𝓝 (((piecewiseAffineFun l r)^[n]) x)]
          fun y ↦ (y - l (w n)) / (r (w n) - l (w n)) :=
        Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds (hmem n)) fun _ hy ↦
          piecewiseAffineFun_eq_of_mem_Icc hdisj (Ioo_subset_Icc_self hy)
      exact ((hasDerivAt_affineBranch (l (w n)) (r (w n)) _).congr_of_eventuallyEq hev).comp x ih
  refine ⟨hmem, fun n ↦ ?_⟩
  have hprod_pos : 0 < ∏ j ∈ Finset.range n, (r (w j) - l (w j))⁻¹ :=
    Finset.prod_pos fun j _ ↦ inv_pos.mpr (sub_pos.mpr (hbounds (w j)).2.1)
  rw [(hderiv n).deriv, abs_of_pos hprod_pos, Real.log_prod]
  exact fun j _ ↦ (inv_pos.mpr (sub_pos.mpr (hbounds (w j)).2.1)).ne'

/-! ## Section 2: Ternary digit encoding and unified binary affine Cantor tree -/

/-- Converts a natural number `m` from binary into a base-3 integer using only the digits `{0, 2}`.
For example, `0 ↦ 0`, `1 ↦ 2`, `2 ↦ 6`, `3 ↦ 8`. -/
def base3Digits : ℕ → ℕ
  | 0 => 0
  | m + 1 => 3 * base3Digits ((m + 1) / 2) + 2 * ((m + 1) % 2)

lemma base3Digits_eq (m : ℕ) : base3Digits m = 3 * base3Digits (m / 2) + 2 * (m % 2) := by
  cases m with
  | zero => simp [base3Digits]
  | succ m => rw [base3Digits]

lemma base3Digits_two_mul_add (m d : ℕ) (hd : d < 2) :
    base3Digits (2 * m + d) = 3 * base3Digits m + 2 * d := by
  rw [base3Digits_eq, show (2 * m + d) / 2 = m by omega, show (2 * m + d) % 2 = d by omega]

lemma base3Digits_lt_three_pow {k m : ℕ} (hm : m < 2 ^ k) : base3Digits m < 3 ^ k := by
  induction k generalizing m with
  | zero => obtain rfl : m = 0 := (by omega); simp [base3Digits]
  | succ k ih =>
    rw [base3Digits_eq, pow_succ']
    have := ih (m := m / 2) (by rw [pow_succ'] at hm; omega); omega

lemma base3Digits_add_two_le_succ (m : ℕ) : base3Digits m + 2 ≤ base3Digits (m + 1) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [base3Digits_eq m, base3Digits_eq (m + 1)]
    by_cases hpar : m % 2 = 0
    · rw [show (m + 1) / 2 = m / 2 by omega, show (m + 1) % 2 = 1 by omega, hpar]
    · have := ih (m / 2) (by omega)
      rw [show (m + 1) / 2 = m / 2 + 1 by omega, show (m + 1) % 2 = 0 by omega]; omega

lemma base3Digits_strictMono : StrictMono base3Digits :=
  strictMono_nat_of_lt_succ fun m ↦ by linarith [base3Digits_add_two_le_succ m]

private lemma base3Digits_bit_shift {d L m : ℕ} (hd : d < 2) (hm : m < 2 ^ L) :
    base3Digits (d * 2 ^ L + m) = 2 * d * 3 ^ L + base3Digits m := by
  induction L generalizing m with
  | zero => obtain rfl : m = 0 := (by omega); interval_cases d <;> simp [base3Digits]
  | succ L ih =>
    have hsplit : d * 2 ^ (L + 1) + m = 2 * (d * 2 ^ L + m / 2) + m % 2 := by
      have := Nat.div_add_mod m 2; rw [pow_succ']; linarith
    rw [hsplit, base3Digits_two_mul_add _ _ (Nat.mod_lt m (by norm_num)),
      ih (by rw [pow_succ'] at hm; omega), base3Digits_eq m, pow_succ']; ring

private lemma base3Digits_div_three_pow_mod_three_ne_one (m d : ℕ) :
    (base3Digits m / 3 ^ d) % 3 ≠ 1 := by
  induction d generalizing m with
  | zero => rw [pow_zero, Nat.div_one, base3Digits_eq]; omega
  | succ d ih =>
    have hdiv : base3Digits m / 3 ^ (d + 1) = base3Digits (m / 2) / 3 ^ d := by
      rw [pow_succ', ← Nat.div_div_eq_div_mul, base3Digits_eq m,
        show (3 * base3Digits (m / 2) + 2 * (m % 2)) / 3 = base3Digits (m / 2) by omega]
    rw [hdiv]; exact ih (m / 2)

private lemma two_pow_rpow_nat_mul_log3_div_log2 (a m : ℕ) :
    ((2 : ℝ) ^ m) ^ ((a : ℝ) * Real.log 3 / Real.log 2) = (3 : ℝ) ^ (a * m) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m), Real.log_pow]
  have hmul : (m : ℝ) * Real.log 2 * ((a : ℝ) * Real.log 3 / Real.log 2) =
      ((a * m : ℕ) : ℝ) * Real.log 3 := by
    push_cast; field_simp [hlog2]
  rw [hmul, Real.exp_nat_mul, Real.exp_log (by norm_num)]

private noncomputable def treeEval (c : ℕ → Fin 2 → ℝ) (e : ℕ → ℕ) :
    ℕ → (ℕ → Fin 2) → ℝ → ℝ
  | 0, _, u => u
  | N + 1, ω, u => treeEval c e N ω (c N (ω N) + ((1 : ℝ) / 3) ^ (e N) * u)

private def expSum (e : ℕ → ℕ) (N : ℕ) : ℕ := ∑ i ∈ Finset.range N, e i

private lemma treeEval_affine (c : ℕ → Fin 2 → ℝ) (e : ℕ → ℕ) (N : ℕ) (ω : ℕ → Fin 2) (u : ℝ) :
    treeEval c e N ω u = treeEval c e N ω 0 + ((1 : ℝ) / 3) ^ (expSum e N) * u := by
  induction N generalizing u with
  | zero => simp [treeEval, expSum]
  | succ N ih =>
    simp only [treeEval, mul_zero, add_zero]
    rw [ih (c N (ω N) + ((1 : ℝ) / 3) ^ (e N) * u), ih (c N (ω N))]
    simp only [expSum, Finset.sum_range_succ, pow_add]; ring

private lemma treeEval_congr (c : ℕ → Fin 2 → ℝ) (e : ℕ → ℕ) {N : ℕ} {ω ω' : ℕ → Fin 2}
    (h : ∀ j < N, ω j = ω' j) (u : ℝ) : treeEval c e N ω u = treeEval c e N ω' u := by
  induction N generalizing u with
  | zero => rfl
  | succ N ih =>
    simp only [treeEval, h N (Nat.lt_succ_self N)]
    exact ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)) _

private lemma treeEval_mono (c : ℕ → Fin 2 → ℝ) (e : ℕ → ℕ) (N : ℕ) (ω : ℕ → Fin 2)
    {u v : ℝ} (huv : u ≤ v) : treeEval c e N ω u ≤ treeEval c e N ω v := by
  rw [treeEval_affine c e N ω u, treeEval_affine c e N ω v]; gcongr

private def bitsVal (ω : ℕ → Fin 2) (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => 2 * bitsVal ω start t + (ω (start + t)).val

private lemma bitsVal_lt_two_pow (ω : ℕ → Fin 2) (start t : ℕ) : bitsVal ω start t < 2 ^ t := by
  induction t with
  | zero => simp [bitsVal]
  | succ t ih => have := (ω (start + t)).isLt; simp only [bitsVal, pow_succ']; omega

private lemma bitsVal_succ_shift (ω : ℕ → Fin 2) (start L : ℕ) :
    bitsVal ω start (L + 1) = (ω start).val * 2 ^ L + bitsVal ω (start + 1) L := by
  induction L with
  | zero => simp [bitsVal]
  | succ L ih =>
    rw [bitsVal, ih, bitsVal, pow_succ', show start + 1 + L = start + (L + 1) by omega]; ring

private lemma treeEval_ternary_run {c : ℕ → Fin 2 → ℝ} {e : ℕ → ℕ} (ω : ℕ → Fin 2)
    (start L : ℕ)
    (hstep : ∀ t < L,
      c (start + t) (ω (start + t)) = 2 * ((ω (start + t)).val : ℝ) / 3 ∧ e (start + t) = 1)
    (u : ℝ) :
    treeEval c e (start + L) ω u =
      treeEval c e start ω (((base3Digits (bitsVal ω start L) : ℝ) + u) / (3 : ℝ) ^ L) := by
  induction L generalizing u with
  | zero => simp [bitsVal, base3Digits]
  | succ L ih =>
    obtain ⟨hc, he⟩ := hstep L (Nat.lt_succ_self L)
    rw [← Nat.add_assoc, treeEval, hc, he, pow_one,
      ih (fun t ht ↦ hstep t (Nat.lt_succ_of_lt ht))]
    congr 1; rw [bitsVal, base3Digits_two_mul_add _ _ (ω _).isLt, pow_succ']
    push_cast; field_simp; ring

private lemma expSum_const_one_run {e : ℕ → ℕ} (start L : ℕ)
    (hstep : ∀ t < L, e (start + t) = 1) : expSum e (start + L) = expSum e start + L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [← Nat.add_assoc, expSum, Finset.sum_range_succ, ← expSum,
      ih (fun t ht ↦ hstep t (Nat.lt_succ_of_lt ht)), hstep L (Nat.lt_succ_self L)]
    omega

private lemma le_dimH_of_binaryAffineTree_ratio {c : ℕ → Fin 2 → ℝ} {e : ℕ → ℕ} {S : Set ℝ}
    {q : ℕ → ℝ} {Q : ℝ} (he : ∀ N, 1 ≤ e N)
    (hc0 : ∀ N i, 0 ≤ c N i)
    (hc1 : ∀ N i, c N i + ((1 : ℝ) / 3) ^ (e N) ≤ 1)
    (hsep : ∀ N, c N 0 + ((1 : ℝ) / 3) ^ (e N) + ((1 : ℝ) / 3) ^ (e N) ≤ c N 1)
    (hmem : ∀ ω x, (∀ N, x ∈ Icc (treeEval c e N ω 0) (treeEval c e N ω 1)) → x ∈ S)
    (hlower : ∀ᶠ N : ℕ in atTop, q N ≤ (N : ℝ) / (expSum e (N + 1) : ℝ))
    (hq : Tendsto q atTop (𝓝 Q)) :
    ENNReal.ofReal (Q * (Real.log 2 / Real.log 3)) ≤ dimH S := by
  have hcantor := MeasureTheory.liminf_le_dimH_of_cantor_tree_gaps
    (m := fun _ ↦ 2)
    (a := fun N ω ↦ treeEval c e N ω 0) (b := fun N ω ↦ treeEval c e N ω 1)
    (ε := fun N ↦ ((1 : ℝ) / 3) ^ (expSum e (N + 1)))
    (fun _ ↦ le_rfl) (fun N ω ↦ treeEval_mono c e N ω zero_le_one)
    (fun N ω ↦ by
      simp only [treeEval, mul_zero, add_zero]; exact treeEval_mono c e N ω (hc0 N (ω N)))
    (fun N ω ↦ by
      simp only [treeEval, mul_one]; exact treeEval_mono c e N ω (hc1 N (ω N)))
    (fun _ _ _ h ↦ treeEval_congr c e h 0) (fun _ _ _ h ↦ treeEval_congr c e h 1)
    (fun _ ↦ by positivity)
    (fun N ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by simp only [expSum, Finset.sum_range_succ]; omega))
    (fun N ω ω' hpre hne x hx y hy ↦ by
      simp only [treeEval, mul_zero, add_zero, mul_one] at hx hy
      rw [← treeEval_congr c e hpre (c N (ω' N)),
        ← treeEval_congr c e hpre (c N (ω' N) + ((1 : ℝ) / 3) ^ (e N))] at hy
      have hpow : ((1 : ℝ) / 3) ^ (expSum e (N + 1)) =
          ((1 : ℝ) / 3) ^ (expSum e N) * ((1 : ℝ) / 3) ^ (e N) := by
        simp only [expSum, Finset.sum_range_succ, pow_add]
      have hdiff : treeEval c e N ω (c N 1) - treeEval c e N ω (c N 0 + ((1 : ℝ) / 3) ^ (e N)) =
          ((1 : ℝ) / 3) ^ (expSum e N) * (c N 1 - (c N 0 + ((1 : ℝ) / 3) ^ (e N))) := by
        rw [treeEval_affine c e N ω (c N 1),
          treeEval_affine c e N ω (c N 0 + ((1 : ℝ) / 3) ^ (e N))]; ring
      have hpos : (0 : ℝ) < ((1 : ℝ) / 3) ^ (expSum e N) := by positivity
      have hgap := hsep N
      have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i ↦ by fin_cases i <;> simp
      rcases hfin2 (ω N) with h0 | h0 <;> rcases hfin2 (ω' N) with h1 | h1
      · exact absurd (h0.trans h1.symm) hne
      · rw [h0] at hx; rw [h1] at hy
        have hle : ((1 : ℝ) / 3) ^ (expSum e (N + 1)) ≤ y - x := by
          rw [hpow]; nlinarith [hx.2, hy.1]
        rw [abs_sub_comm, abs_of_nonneg ((by positivity : (0 : ℝ) < _).le.trans hle)]; exact hle
      · rw [h0] at hx; rw [h1] at hy
        have hle : ((1 : ℝ) / 3) ^ (expSum e (N + 1)) ≤ x - y := by
          rw [hpow]; nlinarith [hx.1, hy.2]
        rw [abs_of_nonneg ((by positivity : (0 : ℝ) < _).le.trans hle)]; exact hle
      · exact absurd (h0.trans h1.symm) hne)
    hmem
  have hfun : (fun N : ℕ ↦
      Real.log (∏ _j ∈ Finset.range N, ((2 : ℕ) : ℝ)) /
        (-Real.log (((2 : ℕ) : ℝ) * ((1 : ℝ) / 3) ^ (expSum e (N + 1))))) =
      (fun N : ℕ ↦
        (N : ℝ) * Real.log 2 / ((expSum e (N + 1) : ℝ) * Real.log 3 - Real.log 2)) := by
    ext N
    rw [show Real.log (∏ _j ∈ Finset.range N, ((2 : ℕ) : ℝ)) = (N : ℝ) * Real.log 2 by
        simp [Finset.prod_const, Real.log_pow],
      show -Real.log (((2 : ℕ) : ℝ) * ((1 : ℝ) / 3) ^ (expSum e (N + 1))) =
        (expSum e (N + 1) : ℝ) * Real.log 3 - Real.log 2 by
        rw [Nat.cast_ofNat, Real.log_mul (by norm_num) (by positivity), Real.log_pow,
          one_div, Real.log_inv]; ring]
  rw [hfun] at hcantor
  refine (ENNReal.ofReal_le_ofReal ?_).trans hcantor
  have hE_ge : ∀ N : ℕ, N + 1 ≤ expSum e (N + 1) := fun N ↦ by
    induction N with
    | zero => simpa [expSum] using he 0
    | succ N ih => have := he (N + 1); rw [expSum, Finset.sum_range_succ, ← expSum]; omega
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  have h23 := Real.log_lt_log (by norm_num) (by norm_num : (2 : ℝ) < 3)
  have hden_pos : ∀ N : ℕ, 0 < (expSum e (N + 1) : ℝ) * Real.log 3 - Real.log 2 := fun N ↦ by
    have : (N : ℝ) + 1 ≤ (expSum e (N + 1) : ℝ) := by exact_mod_cast hE_ge N
    nlinarith
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun N : ℕ ↦
      (N : ℝ) * Real.log 2 / ((expSum e (N + 1) : ℝ) * Real.log 3 - Real.log 2)) :=
    ⟨1, fun a ha ↦ by
      obtain ⟨N, hN⟩ := (Filter.eventually_map.mp ha).exists
      have : (N : ℝ) + 1 ≤ (expSum e (N + 1) : ℝ) := by exact_mod_cast hE_ge N
      exact hN.trans ((div_le_one (hden_pos N)).mpr (by nlinarith))⟩
  have hmul_low : ∀ᶠ N : ℕ in atTop,
      q N * (Real.log 2 / Real.log 3) ≤
        (N : ℝ) * Real.log 2 / ((expSum e (N + 1) : ℝ) * Real.log 3 - Real.log 2) := by
    filter_upwards [hlower] with N hqN
    calc q N * (Real.log 2 / Real.log 3)
        ≤ ((N : ℝ) / (expSum e (N + 1) : ℝ)) * (Real.log 2 / Real.log 3) :=
          mul_le_mul_of_nonneg_right hqN (div_pos hlog2 hlog3).le
      _ = (N : ℝ) * Real.log 2 / ((expSum e (N + 1) : ℝ) * Real.log 3) := by ring
      _ ≤ (N : ℝ) * Real.log 2 / ((expSum e (N + 1) : ℝ) * Real.log 3 - Real.log 2) :=
          div_le_div_of_nonneg_left (by positivity) (hden_pos N) (by linarith)
  have hg := hq.mul_const (Real.log 2 / Real.log 3)
  rw [← hg.liminf_eq]
  exact Filter.liminf_le_liminf hmul_low hg.isBoundedUnder_ge hcobdd

private def blockStart (k : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0 | j + 1 => blockStart k j + (k j - 1)
private lemma blockStart_strictMono {k : ℕ → ℕ} (hk : ∀ j, 2 ≤ k j) : StrictMono (blockStart k) :=
  strictMono_nat_of_lt_succ fun j ↦ by have := hk j; simp only [blockStart]; omega
private lemma self_le_blockStart {k : ℕ → ℕ} (hk : ∀ j, 2 ≤ k j) (j : ℕ) : j ≤ blockStart k j := by
  induction j with | zero => exact le_rfl | succ j ih => have := hk j; simp only [blockStart]; omega
private lemma blockStart_add_eq_sum {k : ℕ → ℕ} (hk : ∀ j, 2 ≤ k j) (j : ℕ) :
    blockStart k j + j = ∑ i ∈ Finset.range j, k i := by
  induction j with
  | zero => rfl
  | succ j ih => have := hk j; rw [blockStart, Finset.sum_range_succ]; omega
private lemma exists_lt_blockStart {k : ℕ → ℕ} (hk : ∀ j, 2 ≤ k j) (N : ℕ) :
    ∃ j : ℕ, N < blockStart k (j + 1) :=
  ⟨N, lt_of_lt_of_le (Nat.lt_succ_self N) (self_le_blockStart hk (N + 1))⟩
private noncomputable def blockIdx {k : ℕ → ℕ} (hk : ∀ j, 2 ≤ k j) (N : ℕ) : ℕ :=
  Nat.find (exists_lt_blockStart hk N)
private noncomputable def blockOff {k : ℕ → ℕ} (hk : ∀ j, 2 ≤ k j) (N : ℕ) : ℕ :=
  N - blockStart k (blockIdx hk N)
private lemma blockStart_le_self {k : ℕ → ℕ} (hk : ∀ j, 2 ≤ k j) (N : ℕ) :
    blockStart k (blockIdx hk N) ≤ N := by
  cases hj : blockIdx hk N with
  | zero => simp [blockStart]
  | succ j =>
    by_contra hlt
    exact Nat.find_min (exists_lt_blockStart hk N)
      (by change j < blockIdx hk N; omega) (Nat.lt_of_not_ge hlt)
private lemma lt_blockStart_succ {k : ℕ → ℕ} (hk : ∀ j, 2 ≤ k j) (N : ℕ) :
    N < blockStart k (blockIdx hk N + 1) := Nat.find_spec (exists_lt_blockStart hk N)
private lemma blockOff_lt {k : ℕ → ℕ} (hk : ∀ j, 2 ≤ k j) (N : ℕ) :
    blockOff hk N < k (blockIdx hk N) - 1 := by
  have := blockStart_le_self hk N; have := lt_blockStart_succ hk N
  rw [blockOff, blockStart] at *; omega
private lemma blockIdx_blockOff_add {k : ℕ → ℕ} (hk : ∀ j, 2 ≤ k j) {j t : ℕ} (ht : t < k j - 1) :
    blockIdx hk (blockStart k j + t) = j ∧ blockOff hk (blockStart k j + t) = t := by
  set N := blockStart k j + t
  have hle : blockIdx hk N ≤ j :=
    Nat.find_min' (exists_lt_blockStart hk N) (by rw [blockStart]; omega)
  have hbi : blockIdx hk N = j := by
    by_contra hne
    have := (blockStart_strictMono hk).monotone (by omega : blockIdx hk N + 1 ≤ j)
    have := lt_blockStart_succ hk N; omega
  exact ⟨hbi, by rw [blockOff, hbi]; omega⟩
private lemma tendsto_blockIdx_atTop {k : ℕ → ℕ} (hk : ∀ j, 2 ≤ k j) :
    Tendsto (blockIdx hk) atTop atTop :=
  tendsto_atTop_atTop.mpr fun J ↦ ⟨blockStart k J, fun N hN ↦ by
    by_contra hlt
    have := (blockStart_strictMono hk).monotone (by omega : blockIdx hk N + 1 ≤ J)
    have := lt_blockStart_succ hk N; omega⟩
private lemma sq_le_two_pow {n : ℕ} (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num | succ m hm ih => rw [pow_succ' 2 m]; nlinarith
private lemma tendsto_const_div_add_one (a : ℝ) :
    Tendsto (fun j : ℕ ↦ a / ((j : ℝ) + 1)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
    (tendsto_const_div_atTop_nhds_zero_nat a).comp (tendsto_add_atTop_nat 1)
private lemma tendsto_nat_div_two_pow_zero :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) ?_
    (tendsto_const_div_atTop_nhds_zero_nat 1)
  filter_upwards [eventually_ge_atTop 4] with n hn
  rw [Real.norm_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := by exact_mod_cast sq_le_two_pow hn
  nlinarith

private lemma tendsto_blockRatio_one_third {k : ℕ → ℕ} {scale : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hscale : ∀ j, 0 < scale j)
    (hS : Tendsto (fun j : ℕ ↦ (∑ i ∈ Finset.range j, (k i : ℝ)) / scale j) atTop (𝓝 c))
    (hk : Tendsto (fun j : ℕ ↦ (k j : ℝ) / scale j) atTop (𝓝 c))
    (hj : Tendsto (fun j : ℕ ↦ (j : ℝ) / scale j) atTop (𝓝 0))
    (h1 : Tendsto (fun j : ℕ ↦ (1 : ℝ) / scale j) atTop (𝓝 0)) :
    Tendsto (fun j : ℕ ↦
      ((∑ i ∈ Finset.range j, (k i : ℝ)) - (j : ℝ)) /
        (2 * (∑ i ∈ Finset.range j, (k i : ℝ)) - (j : ℝ) + (k j : ℝ) + 1))
      atTop (𝓝 ((1 : ℝ) / 3)) := by
  have hnum : Tendsto (fun j : ℕ ↦ ((∑ i ∈ Finset.range j, (k i : ℝ)) - (j : ℝ)) / scale j)
      atTop (𝓝 c) := by simpa only [sub_div, sub_zero] using hS.sub hj
  have hden : Tendsto (fun j : ℕ ↦
      (2 * (∑ i ∈ Finset.range j, (k i : ℝ)) - (j : ℝ) + (k j : ℝ) + 1) / scale j)
      atTop (𝓝 (3 * c)) := by
    simp_rw [show ∀ j : ℕ, (2 * (∑ i ∈ Finset.range j, (k i : ℝ)) - (j : ℝ) + (k j : ℝ) + 1) /
        scale j = 2 * ((∑ i ∈ Finset.range j, (k i : ℝ)) / scale j) -
          (j : ℝ) / scale j + (k j : ℝ) / scale j + (1 : ℝ) / scale j from fun j ↦ by ring]
    simpa only [sub_zero, add_zero, show 2 * c + c = 3 * c by ring] using
      (((hS.const_mul 2).sub hj).add hk).add h1
  have hdiv := hnum.div hden (by linarith)
  rw [show c / (3 * c) = 1 / 3 by field_simp [hc.ne']] at hdiv
  exact hdiv.congr fun j ↦ div_div_div_cancel_right₀ (hscale j).ne' _ _

/-! ## Section 3: Example 1.7 (Middle-third Cantor complement intervals) -/

/-- Dyadic level `k(n) = ⌊log₂ n⌋ + 1` of a branch index `n : ℕ+`, so `2^(k-1) ≤ n < 2^k`. -/
def dyadicLevel (n : ℕ+) : ℕ := Nat.log 2 (n : ℕ) + 1

lemma dyadicLevel_pos (n : ℕ+) : 1 ≤ dyadicLevel n := Nat.succ_le_succ (Nat.zero_le _)

lemma two_pow_le_val (n : ℕ+) : 2 ^ (dyadicLevel n - 1) ≤ (n : ℕ) := by
  simpa [dyadicLevel] using Nat.pow_log_le_self 2 n.ne_zero

lemma val_lt_two_pow (n : ℕ+) : (n : ℕ) < 2 ^ dyadicLevel n := by
  simpa [dyadicLevel] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n : ℕ)

private lemma dyadicLevel_two_pow_add {k m : ℕ} (hk : 1 ≤ k) (hm : m < 2 ^ (k - 1)) :
    dyadicLevel ⟨2 ^ (k - 1) + m, Nat.add_pos_left Nat.one_le_two_pow m⟩ = k := by
  have hlog : Nat.log 2 (2 ^ (k - 1) + m) = k - 1 :=
    Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_right _ _) (by rw [pow_succ']; omega)
  simp only [dyadicLevel, PNat.mk_coe, hlog]; omega

/-- Left endpoint of the `n`-th middle-third Cantor complement interval in Example 1.7. -/
noncomputable def cantorCompL (n : ℕ+) : ℝ :=
  (3 * base3Digits ((n : ℕ) - 2 ^ (dyadicLevel n - 1)) + 1 : ℝ) / (3 : ℝ) ^ dyadicLevel n

/-- Right endpoint of the `n`-th middle-third Cantor complement interval in Example 1.7. -/
noncomputable def cantorCompR (n : ℕ+) : ℝ :=
  (3 * base3Digits ((n : ℕ) - 2 ^ (dyadicLevel n - 1)) + 2 : ℝ) / (3 : ℝ) ^ dyadicLevel n

/-- Piecewise linear map `T` of Example 1.7. -/
noncomputable def cantorCompFun : ℝ → ℝ := piecewiseAffineFun cantorCompL cantorCompR

lemma cantorComp_sub_eq (n : ℕ+) :
    cantorCompR n - cantorCompL n = ((3 : ℝ) ^ dyadicLevel n)⁻¹ := by
  simp only [cantorCompL, cantorCompR]; rw [← sub_div]; ring

lemma cantorComp_bounds (n : ℕ+) :
    0 < cantorCompL n ∧ cantorCompL n < cantorCompR n ∧ cantorCompR n < 1 := by
  set k := dyadicLevel n with hk_def; set r := (n : ℕ) - 2 ^ (k - 1)
  have h1 : 2 ^ (k - 1) ≤ (n : ℕ) := two_pow_le_val n
  have h2 : (n : ℕ) < 2 ^ k := val_lt_two_pow n; have hk_pos : 1 ≤ k := dyadicLevel_pos n
  have hr : r < 2 ^ (k - 1) := by
    have : 2 ^ k = 2 * 2 ^ (k - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ']
    omega
  have hj' : (base3Digits r : ℝ) + 1 ≤ (3 : ℝ) ^ (k - 1) := by
    exact_mod_cast base3Digits_lt_three_pow hr
  have hk_pow : (3 : ℝ) ^ k = 3 * (3 : ℝ) ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ']
  have hpos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  refine ⟨div_pos (by positivity) hpos, ?_, ?_⟩
  · simp only [cantorCompL, cantorCompR, ← hk_def]
    exact div_lt_div_of_pos_right (by linarith) hpos
  · simp only [cantorCompR, ← hk_def]; rw [div_lt_one hpos, hk_pow]; linarith

private lemma cantorComp_disj_of_lt {m n : ℕ+} (hmn : m < n) :
    cantorCompR m < cantorCompL n ∨ cantorCompR n < cantorCompL m := by
  set k₁ := dyadicLevel m with hk₁_def; set k₂ := dyadicLevel n with hk₂_def
  set r₁ := (m : ℕ) - 2 ^ (k₁ - 1); set r₂ := (n : ℕ) - 2 ^ (k₂ - 1)
  have hk_le : k₁ ≤ k₂ := Nat.succ_le_succ (Nat.log_mono_right (le_of_lt hmn))
  rcases eq_or_lt_of_le hk_le with hkeq | hklt
  · left
    have h1 : 2 ^ (k₁ - 1) ≤ (m : ℕ) := two_pow_le_val m
    have h2 : 2 ^ (k₂ - 1) ≤ (n : ℕ) := two_pow_le_val n; have hmn' : (m : ℕ) < (n : ℕ) := hmn
    have hjlt : base3Digits r₁ < base3Digits r₂ :=
      base3Digits_strictMono (by dsimp [r₁, r₂]; rw [hkeq] at h1 ⊢; omega)
    have hnum : (3 * (base3Digits r₁ : ℝ) + 2) < 3 * (base3Digits r₂ : ℝ) + 1 := by
      exact_mod_cast (by omega : 3 * base3Digits r₁ + 2 < 3 * base3Digits r₂ + 1)
    dsimp [r₁, r₂] at hnum; rw [hkeq] at hnum
    simp only [cantorCompR, cantorCompL, ← hk₁_def, ← hk₂_def, hkeq]
    exact div_lt_div_of_pos_right hnum (by positivity)
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, k₂ = k₁ + (t + 1) := ⟨k₂ - k₁ - 1, by omega⟩
    set j₁ := base3Digits r₁; set j₂ := base3Digits r₂
    set q := j₂ / 3 ^ (t + 1); set rem := j₂ % 3 ^ (t + 1)
    have hdecomp : j₂ = 3 ^ (t + 1) * q + rem := (Nat.div_add_mod j₂ (3 ^ (t + 1))).symm
    have hrem_lt : rem < 3 ^ (t + 1) := Nat.mod_lt j₂ (by positivity)
    have htop_lt : rem / 3 ^ t < 3 := by
      rw [pow_succ] at hrem_lt; exact Nat.div_lt_of_lt_mul hrem_lt
    have htop_eq : rem / 3 ^ t = (j₂ / 3 ^ t) % 3 := by
      have h1 : j₂ = 3 ^ t * (3 * q + rem / 3 ^ t) + rem % 3 ^ t := by
        have := (Nat.div_add_mod rem (3 ^ t)).symm; rw [pow_succ] at hdecomp; nlinarith
      have hdiv : j₂ / 3 ^ t = 3 * q + rem / 3 ^ t := by
        rw [h1, Nat.mul_add_div (by positivity),
          Nat.div_eq_of_lt (Nat.mod_lt rem (by positivity)), add_zero]
      rw [hdiv, Nat.mul_add_mod, Nat.mod_eq_of_lt htop_lt]
    have htop_ne : rem / 3 ^ t ≠ 1 := htop_eq ▸ base3Digits_div_three_pow_mod_three_ne_one r₂ t
    have hpow_mul : (3 : ℝ) ^ k₂ = (3 : ℝ) ^ k₁ * (3 : ℝ) ^ (t + 1) := by rw [ht, pow_add]
    have hpos : (0 : ℝ) < (3 : ℝ) ^ k₂ := by positivity
    have hcases : (3 * j₁ + 2) * 3 ^ (t + 1) < 3 * j₂ + 1 ∨
        3 * j₂ + 2 < (3 * j₁ + 1) * 3 ^ (t + 1) := by
      set u := rem % 3 ^ t
      have h3t1 : 3 ^ (t + 1) = 3 * 3 ^ t := by rw [pow_succ']
      have hrem_dec : rem = 3 ^ t * (rem / 3 ^ t) + u := (Nat.div_add_mod rem (3 ^ t)).symm
      have hu_lt : u < 3 ^ t := Nat.mod_lt rem (by positivity)
      rcases (show rem / 3 ^ t = 0 ∨ rem / 3 ^ t = 2 by omega) with h0 | h2
      · have h3j : 3 * j₂ = (3 * q) * 3 ^ (t + 1) + 3 * u := by rw [hdecomp, hrem_dec, h0]; ring
        by_cases hqj : q ≤ j₁
        · have := Nat.mul_le_mul_right (3 ^ (t + 1)) (by omega : 3 * q + 1 ≤ 3 * j₁ + 1)
          right; nlinarith
        · have := Nat.mul_le_mul_right (3 ^ (t + 1)) (by omega : 3 * j₁ + 3 ≤ 3 * q)
          left; nlinarith
      · have h3j : 3 * j₂ = (3 * q + 2) * 3 ^ (t + 1) + 3 * u := by
          rw [hdecomp, hrem_dec, h2, h3t1]; ring
        by_cases hqj : j₁ ≤ q
        · have := Nat.mul_le_mul_right (3 ^ (t + 1)) (by omega : 3 * j₁ + 2 ≤ 3 * q + 2)
          left; omega
        · have := Nat.mul_le_mul_right (3 ^ (t + 1)) (by omega : 3 * q + 3 ≤ 3 * j₁)
          right; nlinarith
    rcases hcases with hlt | hlt
    · left
      rw [show cantorCompR m = ((3 * j₁ + 2) * 3 ^ (t + 1) : ℕ) / (3 : ℝ) ^ k₂ by
          change (3 * (j₁ : ℝ) + 2) / (3 : ℝ) ^ k₁ = _; rw [hpow_mul]; push_cast; field_simp,
        show cantorCompL n = ((3 * j₂ + 1 : ℕ) : ℝ) / (3 : ℝ) ^ k₂ by
          change (3 * (j₂ : ℝ) + 1) / (3 : ℝ) ^ k₂ = _; push_cast; rfl]
      exact div_lt_div_of_pos_right (by exact_mod_cast hlt) hpos
    · right
      rw [show cantorCompR n = ((3 * j₂ + 2 : ℕ) : ℝ) / (3 : ℝ) ^ k₂ by
          change (3 * (j₂ : ℝ) + 2) / (3 : ℝ) ^ k₂ = _; push_cast; rfl,
        show cantorCompL m = ((3 * j₁ + 1) * 3 ^ (t + 1) : ℕ) / (3 : ℝ) ^ k₂ by
          change (3 * (j₁ : ℝ) + 1) / (3 : ℝ) ^ k₁ = _; rw [hpow_mul]; push_cast; field_simp]
      exact div_lt_div_of_pos_right (by exact_mod_cast hlt) hpos

lemma cantorComp_disj_Icc :
    Pairwise fun m n : ℕ+ ↦ Disjoint (Icc (cantorCompL m) (cantorCompR m))
      (Icc (cantorCompL n) (cantorCompR n)) := by
  intro m n hne; rw [Set.disjoint_left]; intro x hxm hxn
  rcases lt_or_gt_of_ne hne with h | h <;>
    rcases cantorComp_disj_of_lt h with h' | h' <;> linarith [hxm.1, hxm.2, hxn.1, hxn.2]

private lemma dyadic_rpow_bounds (a : ℕ) (ha : 0 < a) (n : ℕ+) :
    (3 : ℝ) ^ (a * (dyadicLevel n - 1)) ≤ (n : ℝ) ^ ((a : ℝ) * Real.log 3 / Real.log 2) ∧
    (n : ℝ) ^ ((a : ℝ) * Real.log 3 / Real.log 2) ≤ (3 : ℝ) ^ (a * dyadicLevel n) := by
  have hγpos : 0 < (a : ℝ) * Real.log 3 / Real.log 2 := div_pos
    (mul_pos (by exact_mod_cast ha) (Real.log_pos (by norm_num))) (Real.log_pos (by norm_num))
  constructor
  · rw [← two_pow_rpow_nat_mul_log3_div_log2 a]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast two_pow_le_val n) hγpos.le
  · rw [← two_pow_rpow_nat_mul_log3_div_log2 a]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (val_lt_two_pow n).le) hγpos.le

/-- Example 1.7 as a `PreMarkovRenyiMap` satisfying Conditions (2)–(5) of Definition 1.1
with $\gamma = \log 3 / \log 2$ and $C = 3$. -/
noncomputable def cantorCompMap : PreMarkovRenyiMap :=
  mkPiecewiseAffinePreMR
    (fun n ↦ ⟨(cantorComp_bounds n).1.le, (cantorComp_bounds n).2.1, (cantorComp_bounds n).2.2.le⟩)
    cantorComp_disj_Icc
    (fun n ↦ by
      rw [cantorComp_sub_eq, inv_inv]
      exact one_lt_pow₀ (by norm_num) (by have := dyadicLevel_pos n; omega))
    ⟨(1 : ℝ) / 2, 1, by
      have hL : cantorCompL 1 = 1 / 3 := by simp [cantorCompL, dyadicLevel, base3Digits]
      have hR : cantorCompR 1 = 2 / 3 := by simp [cantorCompR, dyadicLevel, base3Digits]
      rw [hL, hR]; constructor <;> norm_num⟩
    (γ := Real.log 3 / Real.log 2) (C := 3)
    ((one_lt_div (Real.log_pos (by norm_num))).mpr (Real.log_lt_log (by norm_num) (by norm_num)))
    (by norm_num)
    (fun n ↦ by
      rw [cantorComp_sub_eq, inv_inv]
      obtain ⟨hr1, hr2⟩ := dyadic_rpow_bounds 1 one_pos n
      simp only [Nat.cast_one, one_mul] at hr1 hr2
      have hpow : (3 : ℝ) ^ dyadicLevel n = 3 * (3 : ℝ) ^ (dyadicLevel n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (dyadicLevel_pos n), pow_succ']
      exact ⟨by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) (dyadicLevel n)],
        by rw [hpow]; linarith⟩)

/-- Example 1.7 violates Hypothesis (1) of Definition 1.1: consecutive intervals share no
endpoints (for instance `I_1 = (1/3, 2/3)` and `I_2 = (1/9, 2/9)` are separated). -/
theorem cantorCompMap_not_adjacent :
    ¬ ∀ n : ℕ+, ∃! x : ℝ,
      x ∈ frontier (Ioo (cantorCompL n) (cantorCompR n)) ∩
        frontier (Ioo (cantorCompL (n + 1)) (cantorCompR (n + 1))) :=
  not_adjacent_of_disj_Icc (fun n ↦ (cantorComp_bounds n).2.1) cantorComp_disj_Icc

/-- Example 1.7 fast Lyapunov spectrum lower bound: for every scaling function `ψ`,
`log 2 / log 3 ≤ F_ψ(∞)`. -/
theorem example17_fastLyapunov_infty_ge {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ) :
    ENNReal.ofReal (Real.log 2 / Real.log 3) ≤ cantorCompMap.fastLyapunovSpectrum ψ ⊤ := by
  let k : ℕ → ℕ := fun j ↦ max (j + 2) (Nat.ceil (((j + 1 : ℝ) * ψ (j + 1)) / Real.log 3) + 1)
  have hk2 : ∀ j, 2 ≤ k j := fun j ↦ le_trans (by omega : 2 ≤ j + 2) (le_max_left _ _)
  let isLast : ℕ → Bool := fun N ↦ decide (blockOff hk2 N + 1 = k (blockIdx hk2 N) - 1)
  let c : ℕ → Fin 2 → ℝ := fun N i ↦
    if isLast N then (6 * (i.val : ℝ) + 1) / 9 else (2 * (i.val : ℝ)) / 3
  let e : ℕ → ℕ := fun N ↦ if isLast N then 2 else 1
  let w : (ℕ → Fin 2) → ℕ → ℕ+ := fun ω j ↦
    ⟨2 ^ (k j - 1) + bitsVal ω (blockStart k j) (k j - 1),
      Nat.add_pos_left Nat.one_le_two_pow _⟩
  have hw_level : ∀ ω j, dyadicLevel (w ω j) = k j := fun ω j ↦
    dyadicLevel_two_pow_add (by have := hk2 j; omega) (bitsVal_lt_two_pow ω _ _)
  have hnot_last : ∀ j t, t < k j - 2 → isLast (blockStart k j + t) = false := fun j t ht ↦ by
    obtain ⟨h1, h2⟩ := blockIdx_blockOff_add hk2 (j := j) (t := t) (by have := hk2 j; omega)
    simp only [isLast, h1, h2, decide_eq_false_iff_not]; omega
  have his_last : ∀ j, isLast (blockStart k j + (k j - 2)) = true := fun j ↦ by
    have hkj := hk2 j
    obtain ⟨h1, h2⟩ := blockIdx_blockOff_add hk2 (j := j) (t := k j - 2) (by omega)
    simp only [isLast, h1, h2, decide_eq_true_eq]; omega
  have hblock_eval : ∀ ω j u,
      treeEval c e (blockStart k j) ω u = cylEval cantorCompL cantorCompR (w ω) j u := fun ω j ↦ by
    induction j with
    | zero => intro u; rfl
    | succ j ih =>
      intro u; have hkj := hk2 j
      have hstep : c (blockStart k j + (k j - 2)) (ω (blockStart k j + (k j - 2))) +
          ((1 : ℝ) / 3) ^ (e (blockStart k j + (k j - 2))) * u =
          (2 * ((ω (blockStart k j + (k j - 2))).val : ℝ) + (1 + u) / 3) / 3 := by
        simp only [c, e, his_last j, ↓reduceIte]; ring
      rw [show blockStart k (j + 1) = (blockStart k j + (k j - 2)) + 1 by rw [blockStart]; omega,
        treeEval, hstep, treeEval_ternary_run ω (blockStart k j) (k j - 2)
          (fun t ht ↦ by simp [c, e, hnot_last j t ht]), ih]
      change cylEval cantorCompL cantorCompR (w ω) j _ = cylEval cantorCompL cantorCompR (w ω) j _
      congr 1
      have hbits : bitsVal ω (blockStart k j) (k j - 1) =
          2 * bitsVal ω (blockStart k j) (k j - 2) + (ω (blockStart k j + (k j - 2))).val := by
        rw [show k j - 1 = (k j - 2) + 1 by omega]; rfl
      have h3eq : (3 : ℝ) ^ (k j) = 9 * (3 : ℝ) ^ (k j - 2) := by
        conv_lhs => rw [show k j = (k j - 2) + 2 by omega, pow_add]
        norm_num; ring
      have hrem : (w ω j : ℕ) - 2 ^ (k j - 1) = bitsVal ω (blockStart k j) (k j - 1) := by simp [w]
      rw [cantorComp_sub_eq, cantorCompL, hw_level, hrem, hbits,
        base3Digits_two_mul_add _ _ (ω _).isLt, h3eq]
      push_cast; field_simp; ring
  have hexpSum_block : ∀ j, expSum e (blockStart k j) = ∑ i ∈ Finset.range j, k i := fun j ↦ by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hkj := hk2 j
      rw [show blockStart k (j + 1) = (blockStart k j + (k j - 2)) + 1 by rw [blockStart]; omega,
        expSum, Finset.sum_range_succ, ← expSum, expSum_const_one_run (blockStart k j) (k j - 2)
          (fun t ht ↦ by simp [e, hnot_last j t ht]), ih, Finset.sum_range_succ]
      simp only [e, his_last j, ↓reduceIte]; omega
  have hexpSum_le : ∀ N, expSum e (N + 1) ≤ N + blockIdx hk2 N + 2 := fun N ↦ by
    set j := blockIdx hk2 N; set t := blockOff hk2 N
    have hN : N = blockStart k j + t := (Nat.add_sub_of_le (blockStart_le_self hk2 N)).symm
    have ht : t < k j - 1 := blockOff_lt hk2 N; have hkj := hk2 j
    have hEN : expSum e N = expSum e (blockStart k j) + t := by
      rw [hN]; exact expSum_const_one_run (blockStart k j) t
        (fun s hs ↦ by simp [e, hnot_last j s (by omega)])
    have heN : e N ≤ 2 := by simp only [e]; split_ifs <;> omega
    have := blockStart_add_eq_sum hk2 j
    rw [expSum, Finset.sum_range_succ, ← expSum, hEN, hexpSum_block]; omega
  have hmem : ∀ ω x, (∀ N, x ∈ Icc (treeEval c e N ω 0) (treeEval c e N ω 1)) →
      x ∈ cantorCompMap.fastLyapunovLevelSet ψ ⊤ := fun ω x hx ↦ by
    have hcyl : ∀ j, x ∈ Icc (cylEval cantorCompL cantorCompR (w ω) j 0)
        (cylEval cantorCompL cantorCompR (w ω) j 1) := fun j ↦ by
      rw [← hblock_eval, ← hblock_eval]; exact hx (blockStart k j)
    obtain ⟨horb, hlog⟩ := iterate_mem_and_logDeriv_of_cylEval
      (fun n ↦ ⟨(cantorComp_bounds n).1.le, (cantorComp_bounds n).2.1,
        (cantorComp_bounds n).2.2.le⟩)
      cantorComp_disj_Icc (fun _ ↦ ⟨(cantorComp_bounds _).1, (cantorComp_bounds _).2.2⟩) hcyl
    refine ⟨mem_iInter.mpr fun j ↦ mem_iUnion.mpr ⟨w ω j, horb j⟩, ?_⟩
    change Tendsto (fun n : ℕ ↦ ((Real.log |deriv (cantorCompFun^[n]) x| / ψ n : ℝ) : EReal))
      atTop (𝓝 ⊤)
    rw [EReal.tendsto_coe_nhds_top_iff]
    refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hlogn : Real.log |deriv (cantorCompFun^[m + 1]) x| =
        (∑ j ∈ Finset.range (m + 1), (k j : ℝ)) * Real.log 3 := by
      rw [cantorCompFun, hlog (m + 1), Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [cantorComp_sub_eq, inv_inv, hw_level, Real.log_pow]
    rw [hlogn]
    have hceil_le : Nat.ceil (((m + 1 : ℝ) * ψ (m + 1)) / Real.log 3) ≤ k m :=
      (Nat.le_succ _).trans (le_max_right _ _)
    have hkm : ((m + 1 : ℝ) * ψ (m + 1)) / Real.log 3 ≤ (k m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hceil_le)
    have hsum_ge : (k m : ℝ) ≤ ∑ j ∈ Finset.range (m + 1), (k j : ℝ) := by
      rw [Finset.sum_range_succ]
      linarith [Finset.sum_nonneg (s := Finset.range m) fun j _ ↦ Nat.cast_nonneg (α := ℝ) (k j)]
    have hmul : ((m + 1 : ℕ) : ℝ) * ψ (m + 1) ≤
        (∑ j ∈ Finset.range (m + 1), (k j : ℝ)) * Real.log 3 := by
      simpa [Nat.cast_add, Nat.cast_one] using
        (div_le_iff₀ (Real.log_pos (by norm_num))).mp (hkm.trans hsum_ge)
    exact (le_div_iff₀ (hψ.1 (m + 1) (Nat.succ_pos m))).mpr hmul
  have hquad : ∀ j : ℕ, j * (j + 1) ≤ 2 * blockStart k j := fun j ↦ by
    induction j with
    | zero => simp [blockStart]
    | succ j ih =>
      have : j + 1 ≤ k j - 1 := by have := le_max_left (j + 2) (Nat.ceil
        (((j + 1 : ℝ) * ψ (j + 1)) / Real.log 3) + 1); dsimp [k]; omega
      rw [blockStart]; nlinarith
  have hlower : ∀ᶠ N : ℕ in atTop,
      1 - (2 : ℝ) / ((blockIdx hk2 N : ℝ) + 1) - (2 : ℝ) / (N : ℝ) ≤
        (N : ℝ) / (expSum e (N + 1) : ℝ) := by
    filter_upwards [(tendsto_blockIdx_atTop hk2).eventually (eventually_ge_atTop 2),
      eventually_ge_atTop 2] with N _ hN
    set j := blockIdx hk2 N
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hE_le : (expSum e (N + 1) : ℝ) ≤ (N : ℝ) + (j : ℝ) + 2 := by exact_mod_cast hexpSum_le N
    have hEpos : (0 : ℝ) < (expSum e (N + 1) : ℝ) := by
      have he0 : 1 ≤ e 0 := by simp only [e]; split_ifs <;> omega
      exact_mod_cast lt_of_lt_of_le (by omega : 0 < e 0)
        (Finset.single_le_sum (f := e) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega)))
    have hN_ge : ((j : ℝ) * ((j : ℝ) + 1)) ≤ 2 * (N : ℝ) := by
      exact_mod_cast (hquad j).trans (Nat.mul_le_mul_left 2 (blockStart_le_self hk2 N))
    have hj_div : (j : ℝ) / (N : ℝ) ≤ 2 / ((j : ℝ) + 1) := by
      rw [div_le_div_iff₀ hNpos (by positivity)]; linarith
    have h2 : 1 - ((j : ℝ) + 2) / (N : ℝ) ≤ (N : ℝ) / ((N : ℝ) + (j : ℝ) + 2) := by
      rw [← sub_nonneg, show (N : ℝ) / ((N : ℝ) + (j : ℝ) + 2) - (1 - ((j : ℝ) + 2) / (N : ℝ)) =
          ((j : ℝ) + 2) ^ 2 / ((N : ℝ) * ((N : ℝ) + (j : ℝ) + 2)) by
        field_simp [hNpos.ne', (by positivity : (N : ℝ) + (j : ℝ) + 2 ≠ 0)]; ring]
      positivity
    have h1 := div_le_div_of_nonneg_left hNpos.le hEpos hE_le; rw [add_div] at h2; linarith
  simpa only [one_mul, PreMarkovRenyiMap.fastLyapunovSpectrum] using
    le_dimH_of_binaryAffineTree_ratio (Q := 1)
      (fun N ↦ by simp only [e]; split_ifs <;> omega)
      (fun N i ↦ by simp only [c]; split_ifs <;> positivity)
      (fun N i ↦ by
        have hi : (i.val : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
        simp only [c, e]; split_ifs <;> norm_num <;> linarith)
      (fun N ↦ by simp only [c, e]; split_ifs <;> norm_num)
      hmem hlower (by
        simpa only [sub_zero, Function.comp_def] using
          (tendsto_const_nhds (x := (1 : ℝ)).sub
            ((tendsto_const_div_add_one 2).comp (tendsto_blockIdx_atTop hk2))).sub
            (tendsto_const_div_atTop_nhds_zero_nat 2))

/-- Concrete refutation of Theorem A(iii) without Hypothesis (1): for
`ψ(n) = 2^(2^(2^(2^n)))`, `B_ψ = ∞` so Theorem A(iii) predicts `0`, whereas
`F_ψ(∞) ≥ log 2 / log 3 > 0`. -/
theorem example17_refutes_theoremA_iii :
    let ψ : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (2 ^ (2 ^ (2 ^ n)))
    IsScalingFunction ψ ∧ bigBPsi ψ = ⊤ ∧
      spectrumVal (Real.log 3 / Real.log 2) (bigBPsi ψ) <
        cantorCompMap.fastLyapunovSpectrum ψ ⊤ := by
  intro ψ
  have htwo_mul : ∀ n : ℕ, 1 ≤ n → 2 * n ≤ 2 ^ n := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ m _ ih => rw [pow_succ']; omega
  have hM_ge : ∀ n : ℕ, 1 ≤ n → n ^ 2 ≤ 2 ^ (2 ^ (2 ^ n)) := fun n hn ↦
    (calc n ^ 2 ≤ (2 ^ n) ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) 2
      _ = 2 ^ (2 * n) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by norm_num) (htwo_mul n hn)).trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt Nat.lt_two_pow_self))
  have hψ_sc : IsScalingFunction ψ :=
    ⟨fun _ _ ↦ by positivity, tendsto_atTop_mono' atTop (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))]
      have h1 : (n : ℝ) ^ 2 ≤ ((2 ^ (2 ^ (2 ^ n)) : ℕ) : ℝ) := by exact_mod_cast hM_ge n hn
      have h2 : ((2 ^ (2 ^ (2 ^ n)) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 ^ (2 ^ (2 ^ n))) := by
        exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
      nlinarith) tendsto_natCast_atTop_atTop⟩
  have hB : bigBPsi ψ = ⊤ := by
    have htend : Tendsto (fun n : ℕ ↦ (ψ n) ^ ((n : ℝ)⁻¹)) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
      filter_upwards [eventually_ge_atTop 1] with n hn
      have h1 : (n : ℝ) ≤ ((2 ^ (2 ^ (2 ^ n)) : ℕ) : ℝ) / (n : ℝ) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))]
        have : (n : ℝ) ^ 2 ≤ ((2 ^ (2 ^ (2 ^ n)) : ℕ) : ℝ) := by exact_mod_cast hM_ge n hn
        nlinarith
      rw [show (ψ n) ^ ((n : ℝ)⁻¹) = (2 : ℝ) ^ (((2 ^ (2 ^ (2 ^ n)) : ℕ) : ℝ) / (n : ℝ)) by
        dsimp [ψ]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), div_eq_mul_inv]]
      have h3 : (n : ℝ) ≤ (2 : ℝ) ^ (n : ℝ) := by
        rw [Real.rpow_natCast]; exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
      exact h3.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) h1)
    exact (ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun M ↦ by
      filter_upwards [htend.eventually (Ioi_mem_atTop (M : ℝ))] with n hn
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt M.coe_nonneg hn)).mpr hn).limsup_eq
  refine ⟨hψ_sc, hB, ?_⟩
  rw [hB, spectrumVal_top ((one_lt_div (Real.log_pos (by norm_num))).mpr
    (Real.log_lt_log (by norm_num) (by norm_num)))]
  exact lt_of_lt_of_le
    (ENNReal.ofReal_pos.mpr (div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))))
    (example17_fastLyapunov_infty_ge hψ_sc)

/-! ## Section 4: Example 1.8 (Right-to-left non-adjacent Cantor intervals) -/

/-- Left endpoint of the `n`-th right-to-left non-adjacent Cantor interval in Example 1.8. -/
noncomputable def rtlCantorL (n : ℕ+) : ℝ :=
  let k := dyadicLevel n
  let m := 2 ^ (k - 1) - 1 - ((n : ℕ) - 2 ^ (k - 1))
  (2 * (3 : ℝ) ^ (k - 1) + (base3Digits m : ℝ)) / (3 : ℝ) ^ (2 * k - 1)

/-- Right endpoint of the `n`-th right-to-left non-adjacent Cantor interval in Example 1.8. -/
noncomputable def rtlCantorR (n : ℕ+) : ℝ :=
  let k := dyadicLevel n
  let m := 2 ^ (k - 1) - 1 - ((n : ℕ) - 2 ^ (k - 1))
  (2 * (3 : ℝ) ^ (k - 1) + (base3Digits m : ℝ) + 1) / (3 : ℝ) ^ (2 * k - 1)

/-- Piecewise linear map `T` of Example 1.8. -/
noncomputable def rtlCantorFun : ℝ → ℝ := piecewiseAffineFun rtlCantorL rtlCantorR

lemma rtlCantor_sub_eq (n : ℕ+) :
    rtlCantorR n - rtlCantorL n = ((3 : ℝ) ^ (2 * dyadicLevel n - 1))⁻¹ := by
  simp only [rtlCantorL, rtlCantorR]; rw [← sub_div]; ring

lemma rtlCantor_bounds (n : ℕ+) :
    0 < rtlCantorL n ∧ rtlCantorL n < rtlCantorR n ∧
      rtlCantorR n ≤ ((3 : ℝ) ^ (dyadicLevel n - 1))⁻¹ := by
  set k := dyadicLevel n with hk_def; set m := 2 ^ (k - 1) - 1 - ((n : ℕ) - 2 ^ (k - 1))
  have hk_pos : 1 ≤ k := dyadicLevel_pos n
  have hm : m < 2 ^ (k - 1) := by have : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow; omega
  have hj' : (base3Digits m : ℝ) + 1 ≤ (3 : ℝ) ^ (k - 1) := by
    exact_mod_cast base3Digits_lt_three_pow hm
  have hpos : (0 : ℝ) < (3 : ℝ) ^ (2 * k - 1) := by positivity
  have hpow_split : (3 : ℝ) ^ (2 * k - 1) = (3 : ℝ) ^ (k - 1) * (3 : ℝ) ^ k := by
    rw [← pow_add]; congr 1; omega
  have hpow_k : (3 : ℝ) ^ k = 3 * (3 : ℝ) ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ']
  refine ⟨div_pos (by positivity) hpos, ?_, ?_⟩
  · simp only [rtlCantorL, rtlCantorR, ← hk_def]; exact div_lt_div_of_pos_right (by linarith) hpos
  · simp only [rtlCantorR, ← hk_def]
    calc (2 * (3 : ℝ) ^ (k - 1) + (base3Digits m : ℝ) + 1) / (3 : ℝ) ^ (2 * k - 1)
        ≤ (3 * (3 : ℝ) ^ (k - 1)) / (3 : ℝ) ^ (2 * k - 1) :=
          div_le_div_of_nonneg_right (by linarith) hpos.le
      _ = ((3 : ℝ) ^ (k - 1))⁻¹ := by rw [hpow_split, hpow_k]; field_simp

/-- The intervals `I_n` of Example 1.8 are strictly ordered from right to left without sharing
endpoints: `rtlCantorR (n + 1) < rtlCantorL n` for every `n : ℕ+`. -/
theorem rtlCantor_strictRightToLeft (n : ℕ+) : rtlCantorR (n + 1) < rtlCantorL n := by
  set k := dyadicLevel n with hk_def
  have h1 : 2 ^ (k - 1) ≤ (n : ℕ) := two_pow_le_val n
  have h2 : (n : ℕ) < 2 ^ k := val_lt_two_pow n; have hk_pos : 1 ≤ k := dyadicLevel_pos n
  have hpow2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ']
  by_cases hlt : (n : ℕ) + 1 < 2 ^ k
  · have hk' : dyadicLevel (n + 1) = k := by
      have hlog : Nat.log 2 ((n + 1 : ℕ+) : ℕ) = k - 1 :=
        Nat.log_eq_of_pow_le_of_lt_pow (by change 2 ^ (k - 1) ≤ (n : ℕ) + 1; omega)
          (by change (n : ℕ) + 1 < 2 ^ (k - 1 + 1); rw [Nat.sub_add_cancel hk_pos]; exact hlt)
      simp only [dyadicLevel, hlog]; omega
    set m' := 2 ^ (k - 1) - 1 - (((n + 1 : ℕ+) : ℕ) - 2 ^ (k - 1))
    set m := 2 ^ (k - 1) - 1 - ((n : ℕ) - 2 ^ (k - 1))
    have hmeq : m = m' + 1 := by
      have : ((n + 1 : ℕ+) : ℕ) = (n : ℕ) + 1 := rfl; dsimp [m, m']; omega
    have hstep : (base3Digits m' : ℝ) + 1 < (base3Digits m : ℝ) := by
      exact_mod_cast (by rw [hmeq]; linarith [base3Digits_add_two_le_succ m'] :
        base3Digits m' + 1 < base3Digits m)
    simp only [rtlCantorR, rtlCantorL, hk', ← hk_def]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  · have heq : ((n + 1 : ℕ+) : ℕ) = 2 ^ k := by
      have : ((n + 1 : ℕ+) : ℕ) = (n : ℕ) + 1 := rfl; omega
    have hk' : dyadicLevel (n + 1) = k + 1 := by
      simp only [dyadicLevel, heq, Nat.log_pow (by norm_num : 1 < 2)]
    have hm0 : 2 ^ (k - 1) - 1 - ((n : ℕ) - 2 ^ (k - 1)) = 0 := by omega
    have hL : rtlCantorL n = 2 / (3 : ℝ) ^ k := by
      simp only [rtlCantorL, ← hk_def, hm0, base3Digits, Nat.cast_zero, add_zero]
      rw [show (3 : ℝ) ^ (2 * k - 1) = (3 : ℝ) ^ (k - 1) * (3 : ℝ) ^ k by
        rw [← pow_add]; congr 1; omega]; field_simp
    have hR : rtlCantorR (n + 1) ≤ 1 / (3 : ℝ) ^ k := by
      simpa only [hk', Nat.add_sub_cancel, inv_eq_one_div] using (rtlCantor_bounds (n + 1)).2.2
    rw [hL]; exact hR.trans_lt (div_lt_div_of_pos_right (by norm_num) (by positivity))

lemma rtlCantor_disj_Icc :
    Pairwise fun m n : ℕ+ ↦ Disjoint (Icc (rtlCantorL m) (rtlCantorR m))
      (Icc (rtlCantorL n) (rtlCantorR n)) := by
  have hanti : ∀ {m n : ℕ+}, m < n → rtlCantorR n < rtlCantorL m := by
    intro m n hmn
    obtain ⟨d, hd⟩ : ∃ d : ℕ, (n : ℕ) = (m : ℕ) + (d + 1) :=
      ⟨(n : ℕ) - (m : ℕ) - 1, by have : (m : ℕ) < (n : ℕ) := hmn; omega⟩
    induction d generalizing n with
    | zero => rw [(PNat.eq (by simpa using hd) : n = m + 1)]; exact rtlCantor_strictRightToLeft m
    | succ d ih =>
      let n' : ℕ+ := ⟨(m : ℕ) + (d + 1), Nat.add_pos_left m.pos _⟩
      rw [(PNat.eq (by change (n : ℕ) = ((m : ℕ) + (d + 1)) + 1; omega) : n = n' + 1)]
      exact ((rtlCantor_strictRightToLeft n').trans (rtlCantor_bounds n').2.1).trans
        (ih (by change (m : ℕ) < (m : ℕ) + (d + 1); omega) rfl)
  intro m n hne; rw [Set.disjoint_left]; intro x hxm hxn
  rcases lt_or_gt_of_ne hne with h | h <;> linarith [hanti h, hxm.1, hxm.2, hxn.1, hxn.2]

/-- Example 1.8 as a `PreMarkovRenyiMap` satisfying Conditions (2)–(5) of Definition 1.1
with $\gamma = 2 \log 3 / \log 2$ and $C = 9$. -/
noncomputable def rtlCantorMap : PreMarkovRenyiMap :=
  mkPiecewiseAffinePreMR
    (fun n ↦ ⟨(rtlCantor_bounds n).1.le, (rtlCantor_bounds n).2.1,
      (rtlCantor_bounds n).2.2.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))⟩)
    rtlCantor_disj_Icc
    (fun n ↦ by
      rw [rtlCantor_sub_eq, inv_inv]
      exact one_lt_pow₀ (by norm_num) (by have := dyadicLevel_pos n; omega))
    ⟨1, 1, by
      have hL : rtlCantorL 1 = 2 / 3 := by simp [rtlCantorL, dyadicLevel, base3Digits]
      have hR : rtlCantorR 1 = 1 := by simp [rtlCantorR, dyadicLevel, base3Digits]; norm_num
      rw [hL, hR]; constructor <;> norm_num⟩
    (γ := 2 * Real.log 3 / Real.log 2) (C := 9)
    ((one_lt_div (Real.log_pos (by norm_num))).mpr
      (by linarith [Real.log_lt_log (by norm_num) (by norm_num : (2 : ℝ) < 3),
        Real.log_pos (by norm_num : (1 : ℝ) < 3)]))
    (by norm_num)
    (fun n ↦ by
      rw [rtlCantor_sub_eq, inv_inv]
      obtain ⟨hr1, hr2⟩ := dyadic_rpow_bounds 2 (by omega) n
      simp only [Nat.cast_ofNat] at hr1 hr2
      have hk := dyadicLevel_pos n
      have hpow1 : (3 : ℝ) ^ (2 * dyadicLevel n) = 3 * (3 : ℝ) ^ (2 * dyadicLevel n - 1) := by
        conv_lhs => rw [show 2 * dyadicLevel n = (2 * dyadicLevel n - 1) + 1 by omega, pow_succ']
      have hpow2 : (3 : ℝ) ^ (2 * dyadicLevel n - 1) =
          3 * (3 : ℝ) ^ (2 * (dyadicLevel n - 1)) := by
        conv_lhs => rw [show 2 * dyadicLevel n - 1 = 2 * (dyadicLevel n - 1) + 1 by omega,
          pow_succ']
      have hpos1 := pow_pos (by norm_num : (0 : ℝ) < 3) (2 * dyadicLevel n - 1)
      have hpos2 := pow_pos (by norm_num : (0 : ℝ) < 3) (2 * (dyadicLevel n - 1))
      exact ⟨by rw [hpow1] at hr2; nlinarith, by rw [hpow2]; nlinarith⟩)

/-- Example 1.8 violates Hypothesis (1) of Definition 1.1: consecutive intervals share no
endpoints despite being strictly right-to-left ordered. -/
theorem rtlCantorMap_not_adjacent :
    ¬ ∀ n : ℕ+, ∃! x : ℝ,
      x ∈ frontier (Ioo (rtlCantorL n) (rtlCantorR n)) ∩
        frontier (Ioo (rtlCantorL (n + 1)) (rtlCantorR (n + 1))) :=
  not_adjacent_of_disj_Icc (fun n ↦ (rtlCantor_bounds n).2.1) rtlCantor_disj_Icc

private lemma rtlCantor_fastLyapunov_ge_of_blockSeq {k : ℕ → ℕ} {α : ℝ≥0∞}
    (hk2 : ∀ j, 2 ≤ k j)
    (hlyap : Tendsto (fun n : ℕ ↦
      (((∑ j ∈ Finset.range n, (2 * k j - 1 : ℝ)) * Real.log 3 / (2 : ℝ) ^ n : ℝ) : EReal))
      atTop (𝓝 (α : EReal)))
    (hratio : Tendsto (fun j : ℕ ↦
      ((∑ i ∈ Finset.range j, (k i : ℝ)) - (j : ℝ)) /
        (2 * (∑ i ∈ Finset.range j, (k i : ℝ)) - (j : ℝ) + (k j : ℝ) + 1))
      atTop (𝓝 ((1 : ℝ) / 3))) :
    ENNReal.ofReal (Real.log 2 / (3 * Real.log 3)) ≤
      rtlCantorMap.fastLyapunovSpectrum (fun n ↦ (2 : ℝ) ^ n) α := by
  let isFirst : ℕ → Bool := fun N ↦ decide (blockOff hk2 N = 0)
  let c : ℕ → Fin 2 → ℝ := fun N i ↦
    if isFirst N then (6 + 2 * (i.val : ℝ)) / (3 : ℝ) ^ (k (blockIdx hk2 N) + 1)
    else (2 * (i.val : ℝ)) / 3
  let e : ℕ → ℕ := fun N ↦ if isFirst N then k (blockIdx hk2 N) + 1 else 1
  let w : (ℕ → Fin 2) → ℕ → ℕ+ := fun ω j ↦
    ⟨2 ^ (k j - 1) + (2 ^ (k j - 1) - 1 - bitsVal ω (blockStart k j) (k j - 1)),
      Nat.add_pos_left Nat.one_le_two_pow _⟩
  have hw_level : ∀ ω j, dyadicLevel (w ω j) = k j := fun ω j ↦ by
    have : 1 ≤ 2 ^ (k j - 1) := Nat.one_le_two_pow
    exact dyadicLevel_two_pow_add (by have := hk2 j; omega) (by omega)
  have hbi_start : ∀ j, blockIdx hk2 (blockStart k j) = j := fun j ↦ by
    simpa using (blockIdx_blockOff_add hk2 (j := j) (t := 0) (by have := hk2 j; omega)).1
  have his_first : ∀ j, isFirst (blockStart k j) = true := fun j ↦ by
    simp only [isFirst, blockOff, hbi_start j, Nat.sub_self, decide_eq_true_eq]
  have hnot_first : ∀ j t, t < k j - 2 → isFirst ((blockStart k j + 1) + t) = false := by
    intro j t ht
    have h := (blockIdx_blockOff_add hk2 (j := j) (t := t + 1) (by have := hk2 j; omega)).2
    rw [show blockStart k j + (t + 1) = (blockStart k j + 1) + t by omega] at h
    simp only [isFirst, h, decide_eq_false_iff_not]; omega
  have hblock_eval : ∀ ω j u,
      treeEval c e (blockStart k j) ω u = cylEval rtlCantorL rtlCantorR (w ω) j u := fun ω j ↦ by
    induction j with
    | zero => intro u; rfl
    | succ j ih =>
      intro u; have hkj := hk2 j
      rw [show blockStart k (j + 1) = (blockStart k j + 1) + (k j - 2) by rw [blockStart]; omega,
        treeEval_ternary_run ω (blockStart k j + 1) (k j - 2)
          (fun t ht ↦ by simp [c, e, hnot_first j t ht]), treeEval, ih]
      change cylEval rtlCantorL rtlCantorR (w ω) j _ = cylEval rtlCantorL rtlCantorR (w ω) j _
      congr 1
      have hbits : bitsVal ω (blockStart k j) (k j - 1) =
          (ω (blockStart k j)).val * 2 ^ (k j - 2) + bitsVal ω (blockStart k j + 1) (k j - 2) := by
        conv_lhs => rw [show k j - 1 = (k j - 2) + 1 by omega]
        exact bitsVal_succ_shift ω (blockStart k j) (k j - 2)
      have hbase : base3Digits (bitsVal ω (blockStart k j) (k j - 1)) =
          2 * (ω (blockStart k j)).val * 3 ^ (k j - 2) +
            base3Digits (bitsVal ω (blockStart k j + 1) (k j - 2)) := by
        rw [hbits]; exact base3Digits_bit_shift (ω _).isLt (bitsVal_lt_two_pow ω _ _)
      have hm_eq : 2 ^ (k j - 1) - 1 - ((w ω j : ℕ) - 2 ^ (k j - 1)) =
          bitsVal ω (blockStart k j) (k j - 1) := by
        have := bitsVal_lt_two_pow ω (blockStart k j) (k j - 1)
        have : 1 ≤ 2 ^ (k j - 1) := Nat.one_le_two_pow; simp only [w, PNat.mk_coe]; omega
      have hpow1 : (3 : ℝ) ^ (k j - 1) = 3 * (3 : ℝ) ^ (k j - 2) := by
        conv_lhs => rw [show k j - 1 = (k j - 2) + 1 by omega, pow_succ']
      have hpow2 : (3 : ℝ) ^ (2 * k j - 1) = (3 : ℝ) ^ (k j + 1) * (3 : ℝ) ^ (k j - 2) := by
        rw [← pow_add]; congr 1; omega
      simp only [c, e, his_first j, hbi_start j, ↓reduceIte]
      rw [rtlCantor_sub_eq, rtlCantorL, hw_level, hm_eq, hbase, hpow1, hpow2, one_div, inv_pow]
      push_cast; field_simp; ring
  have hexpSum_step : ∀ j s, s ≤ k j - 2 →
      expSum e ((blockStart k j + 1) + s) = expSum e (blockStart k j) + k j + 1 + s := by
    intro j s hs
    rw [expSum_const_one_run (blockStart k j + 1) s
      (fun t ht ↦ by simp [e, hnot_first j t (by omega)]),
      expSum, Finset.sum_range_succ, ← expSum]
    simp only [e, his_first j, hbi_start j, ↓reduceIte]; omega
  have hexpSum_block : ∀ j,
      expSum e (blockStart k j) = ∑ i ∈ Finset.range j, (2 * k i - 1) := fun j ↦ by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hkj := hk2 j
      rw [show blockStart k (j + 1) = (blockStart k j + 1) + (k j - 2) by rw [blockStart]; omega,
        hexpSum_step j (k j - 2) le_rfl, ih, Finset.sum_range_succ]; omega
  have hmem : ∀ ω x, (∀ N, x ∈ Icc (treeEval c e N ω 0) (treeEval c e N ω 1)) →
      x ∈ rtlCantorMap.fastLyapunovLevelSet (fun n ↦ (2 : ℝ) ^ n) α := fun ω x hx ↦ by
    have hcyl : ∀ j, x ∈ Icc (cylEval rtlCantorL rtlCantorR (w ω) j 0)
        (cylEval rtlCantorL rtlCantorR (w ω) j 1) := fun j ↦ by
      rw [← hblock_eval, ← hblock_eval]; exact hx (blockStart k j)
    have hstrict : ∀ j, 0 < rtlCantorL (w ω j) ∧ rtlCantorR (w ω j) < 1 := fun j ↦
      ⟨(rtlCantor_bounds _).1, (rtlCantor_bounds _).2.2.trans_lt (by
        rw [hw_level]
        exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (by have := hk2 j; omega)))⟩
    obtain ⟨horb, hlog⟩ := iterate_mem_and_logDeriv_of_cylEval
      (fun n ↦ ⟨(rtlCantor_bounds n).1.le, (rtlCantor_bounds n).2.1,
        (rtlCantor_bounds n).2.2.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))⟩)
      rtlCantor_disj_Icc hstrict hcyl
    refine ⟨mem_iInter.mpr fun j ↦ mem_iUnion.mpr ⟨w ω j, horb j⟩, ?_⟩
    have hlog_eq : ∀ n : ℕ, Real.log |deriv ((piecewiseAffineFun rtlCantorL rtlCantorR)^[n]) x| =
        (∑ j ∈ Finset.range n, (2 * k j - 1 : ℝ)) * Real.log 3 := fun n ↦ by
      rw [hlog n, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_; have hkj := hk2 j
      rw [rtlCantor_sub_eq, inv_inv, hw_level, Real.log_pow, Nat.cast_sub (by omega),
        Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    simpa only [rtlCantorMap, mkPiecewiseAffinePreMR, hlog_eq] using hlyap
  let A : ℕ → ℝ := fun j ↦ (∑ i ∈ Finset.range j, (k i : ℝ)) - (j : ℝ)
  let D : ℕ → ℝ := fun j ↦ 2 * (∑ i ∈ Finset.range j, (k i : ℝ)) - (j : ℝ) + (k j : ℝ) + 1
  have hlower : ∀ᶠ N : ℕ in atTop,
      A (blockIdx hk2 N) / D (blockIdx hk2 N) ≤ (N : ℝ) / (expSum e (N + 1) : ℝ) := by
    filter_upwards [(tendsto_blockIdx_atTop hk2).eventually (eventually_ge_atTop 1)] with N hj
    set j := blockIdx hk2 N; set t := blockOff hk2 N
    have hBS : (blockStart k j : ℝ) = A j := by
      have : (blockStart k j : ℝ) + (j : ℝ) = ∑ i ∈ Finset.range j, (k i : ℝ) := by
        exact_mod_cast blockStart_add_eq_sum hk2 j
      dsimp [A]; linarith
    have hN_eq : (N : ℝ) = A j + (t : ℝ) := by
      have : (N : ℝ) = (blockStart k j : ℝ) + (t : ℝ) := by
        exact_mod_cast (Nat.add_sub_of_le (blockStart_le_self hk2 N)).symm
      linarith
    have hsum2 : ((∑ i ∈ Finset.range j, (2 * k i - 1) : ℕ) : ℝ) =
        2 * (∑ i ∈ Finset.range j, (k i : ℝ)) - (j : ℝ) := by
      have hnat : (∑ i ∈ Finset.range j, (2 * k i - 1)) + j = 2 * ∑ i ∈ Finset.range j, k i := by
        induction j with
        | zero => simp
        | succ m ihm => have := hk2 m; rw [Finset.sum_range_succ, Finset.sum_range_succ]; omega
      have : ((∑ i ∈ Finset.range j, (2 * k i - 1) : ℕ) : ℝ) + (j : ℝ) =
          2 * ∑ i ∈ Finset.range j, (k i : ℝ) := by exact_mod_cast hnat
      linarith
    have hE_eq : (expSum e (N + 1) : ℝ) = D j + (t : ℝ) := by
      have hN : N = blockStart k j + t := (Nat.add_sub_of_le (blockStart_le_self hk2 N)).symm
      have ht_lt : t < k j - 1 := blockOff_lt hk2 N; have hkj := hk2 j
      have : (expSum e (N + 1) : ℝ) =
          ((∑ i ∈ Finset.range j, (2 * k i - 1) : ℕ) : ℝ) + (k j : ℝ) + 1 + (t : ℝ) := by
        exact_mod_cast (show expSum e (N + 1) = (∑ i ∈ Finset.range j, (2 * k i - 1)) + k j + 1 + t
          by rw [show N + 1 = (blockStart k j + 1) + t by omega, hexpSum_step j t (by omega),
            hexpSum_block])
      dsimp [D]; linarith
    have hA_pos : 0 < A j := by
      rw [← hBS]; exact_mod_cast lt_of_lt_of_le (by omega : 0 < j) (self_le_blockStart hk2 j)
    have hAD : A j ≤ D j := by
      dsimp [A, D]
      linarith [Finset.sum_nonneg (s := Finset.range j) fun i _ ↦ Nat.cast_nonneg (α := ℝ) (k i),
        Nat.cast_nonneg (α := ℝ) (k j)]
    rw [hN_eq, hE_eq, div_le_div_iff₀ (lt_of_lt_of_le hA_pos hAD)
      (by linarith [Nat.cast_nonneg (α := ℝ) t])]
    nlinarith [Nat.cast_nonneg (α := ℝ) t]
  simpa only [show (1 : ℝ) / 3 * (Real.log 2 / Real.log 3) = Real.log 2 / (3 * Real.log 3) by ring,
    PreMarkovRenyiMap.fastLyapunovSpectrum] using le_dimH_of_binaryAffineTree_ratio
      (fun N ↦ by simp only [e]; split_ifs <;> omega)
      (fun N i ↦ by simp only [c]; split_ifs <;> positivity)
      (fun N i ↦ by
        have hi : (i.val : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
        simp only [c, e]; split_ifs
        · have hpow : (9 : ℝ) ≤ (3 : ℝ) ^ (k (blockIdx hk2 N) + 1) := by
            have hk := hk2 (blockIdx hk2 N)
            exact le_trans (by norm_num : (9 : ℝ) = (3 : ℝ) ^ 2).le
              (pow_le_pow_right₀ (by norm_num) (by omega))
          rw [one_div, inv_pow, inv_eq_one_div, ← add_div, div_le_one (by positivity)]; linarith
        · norm_num; linarith)
      (fun N ↦ by
        simp only [c, e]; split_ifs
        · simp only [Fin.val_zero, Fin.val_one, one_div, inv_pow]; ring_nf; exact le_rfl
        · norm_num)
      hmem hlower (hratio.comp (tendsto_blockIdx_atTop hk2))

/-- Example 1.8 fast Lyapunov spectrum lower bounds: for `ψ(n) = 2^n` and every `α ∈ (0, ∞]`,
`log 2 / (3 log 3)` is a lower bound for `F_ψ(α)`, `overline{F}_ψ(α)`, and `underline{F}_ψ(α)`. -/
theorem example18_fastLyapunov_ge {α : ℝ≥0∞} (hα : 0 < α) :
    ENNReal.ofReal (Real.log 2 / (3 * Real.log 3)) ≤
        rtlCantorMap.fastLyapunovSpectrum (fun n ↦ (2 : ℝ) ^ n) α ∧
    ENNReal.ofReal (Real.log 2 / (3 * Real.log 3)) ≤
        rtlCantorMap.upperFastLyapunovSpectrum (fun n ↦ (2 : ℝ) ^ n) α ∧
    ENNReal.ofReal (Real.log 2 / (3 * Real.log 3)) ≤
        rtlCantorMap.lowerFastLyapunovSpectrum (fun n ↦ (2 : ℝ) ^ n) α := by
  suffices hmain : ENNReal.ofReal (Real.log 2 / (3 * Real.log 3)) ≤
      rtlCantorMap.fastLyapunovSpectrum (fun n ↦ (2 : ℝ) ^ n) α by
    exact ⟨hmain, hmain.trans (rtlCantorMap.fastLyapunovSpectrum_le_upper _ _),
      hmain.trans (rtlCantorMap.fastLyapunovSpectrum_le_lower _ _)⟩
  have hinv2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [one_div, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)
  by_cases htop : α = ⊤
  · subst htop
    let k : ℕ → ℕ := fun j ↦ (j + 1) * 2 ^ (j + 1)
    have hk2 : ∀ j, 2 ≤ k j := fun j ↦ by
      have : 2 ≤ 2 ^ (j + 1) := by
        rw [pow_succ']; exact Nat.le_mul_of_pos_right 2 Nat.one_le_two_pow
      dsimp [k]; nlinarith
    have hsum_real : ∀ j : ℕ,
        (∑ i ∈ Finset.range j, (k i : ℝ)) = ((j : ℝ) - 1) * (2 : ℝ) ^ (j + 1) + 2 := fun j ↦ by
      have hnat : (∑ i ∈ Finset.range j, (i + 1) * 2 ^ (i + 1)) + 2 ^ (j + 1) =
          j * 2 ^ (j + 1) + 2 := by
        induction j with
        | zero => simp
        | succ j ih => rw [Finset.sum_range_succ, pow_succ (2 : ℕ) (j + 1)]; linarith
      have : (∑ i ∈ Finset.range j, (k i : ℝ)) + (2 : ℝ) ^ (j + 1) =
          (j : ℝ) * (2 : ℝ) ^ (j + 1) + 2 := by exact_mod_cast hnat
      linarith
    have hlyap : Tendsto (fun n : ℕ ↦
        (((∑ j ∈ Finset.range n, (2 * k j - 1 : ℝ)) * Real.log 3 / (2 : ℝ) ^ n : ℝ) : EReal))
        atTop (𝓝 ((⊤ : ℝ≥0∞) : EReal)) := by
      change Tendsto _ atTop (𝓝 ⊤); rw [EReal.tendsto_coe_nhds_top_iff]
      simp_rw [show ∀ n : ℕ,
          (∑ j ∈ Finset.range n, (2 * (k j : ℝ) - 1)) * Real.log 3 / (2 : ℝ) ^ n =
          (4 * ((n : ℝ) - 1) + (4 * ((1 : ℝ) / (2 : ℝ) ^ n) - (n : ℝ) / (2 : ℝ) ^ n)) *
            Real.log 3 from fun n ↦ by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_one, hsum_real, pow_succ]
        field_simp [show (2 : ℝ) ^ n ≠ 0 by positivity]; ring]
      exact (((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
        (by norm_num : (0 : ℝ) < 4)).atTop_add (by
          simpa only [mul_zero, sub_self] using
            (hinv2.const_mul 4).sub tendsto_nat_div_two_pow_zero)).atTop_mul_const
        (Real.log_pos (by norm_num))
    have hS : Tendsto (fun j : ℕ ↦
        (∑ i ∈ Finset.range j, (k i : ℝ)) / (((j : ℝ) + 1) * (2 : ℝ) ^ (j + 1))) atTop (𝓝 1) := by
      simp_rw [show ∀ j : ℕ,
          (∑ i ∈ Finset.range j, (k i : ℝ)) / (((j : ℝ) + 1) * (2 : ℝ) ^ (j + 1)) =
            1 - 2 / ((j : ℝ) + 1) + 2 / (((j : ℝ) + 1) * (2 : ℝ) ^ (j + 1)) from fun j ↦ by
        rw [hsum_real]
        field_simp [show (j : ℝ) + 1 ≠ 0 by positivity, show (2 : ℝ) ^ (j + 1) ≠ 0 by positivity]
        ring]
      simpa only [sub_zero, add_zero] using
        (tendsto_const_nhds (x := (1 : ℝ)).sub (tendsto_const_div_add_one 2)).add
          (squeeze_zero (fun _ ↦ by positivity) (fun j ↦ div_le_div_of_nonneg_left (by norm_num)
            (by positivity) (by nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j + 1)]))
            (tendsto_const_div_add_one 2))
    exact rtlCantor_fastLyapunov_ge_of_blockSeq hk2 hlyap
      (tendsto_blockRatio_one_third (scale := fun j ↦ ((j : ℝ) + 1) * (2 : ℝ) ^ (j + 1))
        zero_lt_one (fun _ ↦ by positivity) hS
        (by
          simp_rw [show ∀ j : ℕ, (k j : ℝ) / (((j : ℝ) + 1) * (2 : ℝ) ^ (j + 1)) = 1 from
            fun j ↦ by dsimp [k]; push_cast; exact div_self (by positivity)]
          exact tendsto_const_nhds)
        (squeeze_zero (fun _ ↦ by positivity) (fun j ↦ div_le_div_of_nonneg_left (Nat.cast_nonneg _)
          (by positivity) (by rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) j]))
          tendsto_nat_div_two_pow_zero)
        (squeeze_zero (fun _ ↦ by positivity) (fun j ↦ div_le_div_of_nonneg_left (by norm_num)
          (by positivity) (by nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j + 1)]))
          (tendsto_const_div_add_one 1)))
  · set c : ℝ := α.toReal / (4 * Real.log 3)
    have hc_pos : 0 < c :=
      div_pos (ENNReal.toReal_pos hα.ne' htop) (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
    let k : ℕ → ℕ := fun j ↦ max 2 ⌊c * (2 : ℝ) ^ (j + 1)⌋₊
    have hk2 : ∀ j, 2 ≤ k j := fun _ ↦ le_max_left _ _
    obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp ((((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1 : ℝ) < 2)).comp (tendsto_add_atTop_nat 1)).const_mul_atTop
      hc_pos).eventually (Ici_mem_atTop (2 : ℝ)))
    have hk_approx : ∀ j ≥ J₀, |(k j : ℝ) - c * (2 : ℝ) ^ (j + 1)| ≤ 1 := fun j hj ↦ by
      rw [show k j = ⌊c * (2 : ℝ) ^ (j + 1)⌋₊ from max_eq_right (Nat.le_floor (hJ₀ j hj))]
      exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one (c * (2 : ℝ) ^ (j + 1))],
        by linarith [Nat.floor_le (by positivity : 0 ≤ c * (2 : ℝ) ^ (j + 1))]⟩
    let C₀ : ℝ := ∑ i ∈ Finset.range J₀, |(k i : ℝ) - c * (2 : ℝ) ^ (i + 1)|
    have hsum_approx : ∀ n ≥ J₀,
        |(∑ i ∈ Finset.range n, (k i : ℝ)) - c * ((2 : ℝ) ^ (n + 1) - 2)| ≤ C₀ + (n : ℝ) := by
      intro n hn
      have hgeom : ∑ i ∈ Finset.range n, (2 : ℝ) ^ (i + 1) = (2 : ℝ) ^ (n + 1) - 2 := by
        clear hn
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
      rw [show (∑ i ∈ Finset.range n, (k i : ℝ)) - c * ((2 : ℝ) ^ (n + 1) - 2) =
          ∑ i ∈ Finset.range n, ((k i : ℝ) - c * (2 : ℝ) ^ (i + 1)) by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hgeom]]
      calc |∑ i ∈ Finset.range n, ((k i : ℝ) - c * (2 : ℝ) ^ (i + 1))|
          ≤ ∑ i ∈ Finset.range n, |(k i : ℝ) - c * (2 : ℝ) ^ (i + 1)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = C₀ + ∑ i ∈ Finset.Ico J₀ n, |(k i : ℝ) - c * (2 : ℝ) ^ (i + 1)| := by
            rw [← Finset.sum_range_add_sum_Ico _ hn]
        _ ≤ C₀ + ∑ _i ∈ Finset.Ico J₀ n, (1 : ℝ) := by
            gcongr with i hi; exact hk_approx i (Finset.mem_Ico.mp hi).1
        _ ≤ C₀ + (n : ℝ) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
            linarith [show ((n - J₀ : ℕ) : ℝ) ≤ (n : ℝ) by exact_mod_cast Nat.sub_le n J₀]
    have hS_div : Tendsto (fun j : ℕ ↦
        (∑ i ∈ Finset.range j, (k i : ℝ)) / (2 : ℝ) ^ (j + 1)) atTop (𝓝 c) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero_norm' (a := fun j : ℕ ↦ (C₀ + (j : ℝ) + 2 * c) / (2 : ℝ) ^ (j + 1)) ?_ (by
        simp_rw [show ∀ j : ℕ, (C₀ + (j : ℝ) + 2 * c) / (2 : ℝ) ^ (j + 1) =
            ((C₀ + 2 * c) / 2) * ((1 : ℝ) / (2 : ℝ) ^ j) +
              (1 / 2 : ℝ) * ((j : ℝ) / (2 : ℝ) ^ j) from fun j ↦ by rw [pow_succ]; ring]
        simpa only [mul_zero, add_zero] using
          (hinv2.const_mul ((C₀ + 2 * c) / 2)).add (tendsto_nat_div_two_pow_zero.const_mul (1 / 2)))
      filter_upwards [eventually_ge_atTop J₀] with j hj
      have hp : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
      simp only [Real.norm_eq_abs, abs_abs]
      rw [show (∑ i ∈ Finset.range j, (k i : ℝ)) / (2 : ℝ) ^ (j + 1) - c =
          ((∑ i ∈ Finset.range j, (k i : ℝ)) - c * ((2 : ℝ) ^ (j + 1) - 2) - 2 * c) /
            (2 : ℝ) ^ (j + 1) by field_simp; ring, abs_div, abs_of_pos hp]
      refine div_le_div_of_nonneg_right ?_ hp.le
      have htri := abs_sub ((∑ i ∈ Finset.range j, (k i : ℝ)) - c * ((2 : ℝ) ^ (j + 1) - 2)) (2 * c)
      rw [abs_of_pos (by linarith : 0 < 2 * c)] at htri; linarith [hsum_approx j hj]
    have hk_div : Tendsto (fun j : ℕ ↦ (k j : ℝ) / (2 : ℝ) ^ (j + 1)) atTop (𝓝 c) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero_norm' (a := fun j : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (j + 1)) ?_
        (hinv2.comp (tendsto_add_atTop_nat 1))
      filter_upwards [eventually_ge_atTop J₀] with j hj
      have hp : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
      simp only [Real.norm_eq_abs, abs_abs]
      rw [show (k j : ℝ) / (2 : ℝ) ^ (j + 1) - c =
          ((k j : ℝ) - c * (2 : ℝ) ^ (j + 1)) / (2 : ℝ) ^ (j + 1) by field_simp,
        abs_div, abs_of_pos hp]
      exact div_le_div_of_nonneg_right (hk_approx j hj) hp.le
    have hlyap : Tendsto (fun n : ℕ ↦
        (((∑ j ∈ Finset.range n, (2 * k j - 1 : ℝ)) * Real.log 3 / (2 : ℝ) ^ n : ℝ) : EReal))
        atTop (𝓝 (α : EReal)) := by
      rw [show (α : EReal) = ((α.toReal : ℝ) : EReal) by lift α to ℝ≥0 using htop; rfl,
        EReal.tendsto_coe]
      simp_rw [show ∀ n : ℕ,
          (∑ j ∈ Finset.range n, (2 * (k j : ℝ) - 1)) * Real.log 3 / (2 : ℝ) ^ n =
          (4 * ((∑ j ∈ Finset.range n, (k j : ℝ)) / (2 : ℝ) ^ (n + 1)) -
            (n : ℝ) / (2 : ℝ) ^ n) * Real.log 3 from fun n ↦ by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_one, pow_succ]
        field_simp [show (2 : ℝ) ^ n ≠ 0 by positivity]; ring]
      have hlim := ((hS_div.const_mul 4).sub tendsto_nat_div_two_pow_zero).mul_const (Real.log 3)
      rwa [show (4 * c - 0) * Real.log 3 = α.toReal by
        dsimp [c]; field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne']; ring] at hlim
    exact rtlCantor_fastLyapunov_ge_of_blockSeq hk2 hlyap
      (tendsto_blockRatio_one_third (scale := fun j ↦ (2 : ℝ) ^ (j + 1))
        hc_pos (fun _ ↦ by positivity) hS_div hk_div
        (by simp_rw [show ∀ j : ℕ, (j : ℝ) / (2 : ℝ) ^ (j + 1) =
              (1 / 2 : ℝ) * ((j : ℝ) / (2 : ℝ) ^ j) from fun j ↦ by rw [pow_succ]; ring]
            simpa only [mul_zero] using tendsto_nat_div_two_pow_zero.const_mul (1 / 2))
        (hinv2.comp (tendsto_add_atTop_nat 1)))

/-- Concrete refutation of Theorem B(ii) without Hypothesis (1): for `ψ(n) = 2^n`,
`b_ψ = B_ψ = 2` so Theorem B(ii) predicts `log 2 / (4 log 3 - log 2)`, which is strictly smaller
than `log 2 / (3 log 3) ≤ overline{F}_ψ(α), underline{F}_ψ(α)` for every `α ∈ (0, ∞]`. -/
theorem example18_refutes_theoremB {α : ℝ≥0∞} (hα : 0 < α) :
    let ψ : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n
    IsScalingFunction ψ ∧ smallBPsi ψ = 2 ∧ bigBPsi ψ = 2 ∧
      spectrumVal (2 * Real.log 3 / Real.log 2) (smallBPsi ψ) =
        ENNReal.ofReal (Real.log 2 / (4 * Real.log 3 - Real.log 2)) ∧
      spectrumVal (2 * Real.log 3 / Real.log 2) (smallBPsi ψ) <
        rtlCantorMap.upperFastLyapunovSpectrum ψ α ∧
      spectrumVal (2 * Real.log 3 / Real.log 2) (bigBPsi ψ) <
        rtlCantorMap.lowerFastLyapunovSpectrum ψ α := by
  intro ψ
  have hψ_sc : IsScalingFunction ψ :=
    ⟨fun _ _ ↦ by positivity, tendsto_atTop_mono' atTop (by
      filter_upwards [eventually_ge_atTop 4] with n hn
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))]
      have : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := by exact_mod_cast sq_le_two_pow hn
      nlinarith) tendsto_natCast_atTop_atTop⟩
  have hroot : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((ψ n) ^ ((n : ℝ)⁻¹))) atTop (𝓝 2) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hpow : ((2 : ℝ) ^ n) ^ ((n : ℝ)⁻¹) = 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
      change (2 : ℝ≥0∞) = ENNReal.ofReal (((2 : ℝ) ^ n) ^ ((n : ℝ)⁻¹))
      rw [hpow, ENNReal.ofReal_ofNat])
  have hb : smallBPsi ψ = 2 := hroot.liminf_eq; have hB : bigBPsi ψ = 2 := hroot.limsup_eq
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  have h23 := Real.log_lt_log (by norm_num) (by norm_num : (2 : ℝ) < 3)
  have hspec : spectrumVal (2 * Real.log 3 / Real.log 2) 2 =
      ENNReal.ofReal (Real.log 2 / (4 * Real.log 3 - Real.log 2)) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      spectrumVal_ofReal ((one_lt_div hlog2).mpr (by linarith)) (by norm_num)]
    congr 1; field_simp [hlog2.ne', (by linarith : 4 * Real.log 3 - Real.log 2 ≠ 0)]; ring
  have hlt : ENNReal.ofReal (Real.log 2 / (4 * Real.log 3 - Real.log 2)) <
      ENNReal.ofReal (Real.log 2 / (3 * Real.log 3)) :=
    (ENNReal.ofReal_lt_ofReal_iff (div_pos hlog2 (by linarith))).mpr
      (div_lt_div_of_pos_left hlog2 (by linarith) (by linarith))
  obtain ⟨_, hup, hlo⟩ := example18_fastLyapunov_ge hα
  exact ⟨hψ_sc, hb, hB, by rw [hb, hspec], by rw [hb, hspec]; exact hlt.trans_le hup,
    by rw [hB, hspec]; exact hlt.trans_le hlo⟩

end Papers.arxiv_2506_16291
