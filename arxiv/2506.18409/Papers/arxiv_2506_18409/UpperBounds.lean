module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Assalé Adjé, "On the Maximization of Real
   Sequences", arXiv:2506.18409 (v2), https://arxiv.org/abs/2506.18409v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2506_18409.OmegaUnit
public import Papers.arxiv_2506_18409.Preliminaries

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Upper Bound Sequences and the Upper Bound Functional

This module formalizes the upper bound definitions of Subsection 2.2, Subsections 3.1–3.2, and
the lattice/order properties of `gammaFSet`, `gammaSSet`, and `fuFun` from Subsection 3.3.1 of
Assalé Adjé, *On the Maximization of Real Sequences* (`arXiv:2506.18409v2`).

## Main declarations

* `Papers.arxiv_2506_18409.UnitOpen` — the open unit interval `(0, 1) ⊂ ℝ` with power bounds.
* `Papers.arxiv_2506_18409.gammaSet`, `gammaFSet`, `gammaSSet` — upper bound sequences
  `(h, β)` satisfying `u k ≤ (h k) ⟨(β k).1 ^ k, ...⟩`, and their functional/scalar projections.
* `Papers.arxiv_2506_18409.gammaEvCst`, `gammaZeroCst`, `cstIndex` — eventually constant and
  constant upper bound pairs and the stabilization index.
* `Papers.arxiv_2506_18409.gammaFEvDec`, `gammaEvDec`, `gammaFZeroDec`, `gammaZeroDec`,
  `monFIndex`, `monIndex` — eventually decreasing and decreasing upper bound sequences and their
  monotonicity indices.
* `Papers.arxiv_2506_18409.resSet`, `IsUsefulF`, `IsUseful`, `IsUsefullyDecF`,
  `IsUsefullyDec`, `fuFun` — residual sets, usefulness predicates, and the upper bound functional.
* Existence, reduction, and lattice/monotonicity theorems covering `mongtomon0`, `nonemptyfun`,
  `nonuppbound`, `funatt`, `maincoro`, `simpleproperty`, `mainthmon`, `existence`, `monfun`,
  `factlattice`, `secfunprop`, `simplefactFu`, and `coroinc`.

## Source correspondence

* Upper bound functional and usefulness (`upperboundfun`, `useful`) — `fuFun`, `resSet`,
  `IsUsefulF`, `IsUseful`, `IsUsefullyDecF`, `IsUsefullyDec`.
* `mongtomon0` — `gammaEvDec_nonempty_iff_gammaZeroDec_nonempty`,
  `exists_usefullyDec_iff_exists_useful_zeroDec`.
* `nonemptyfun` (1–3) — `gammaSet_nonempty`, `mem_lambdaSet_iff_exists_bddAbove_atOne`,
  `seqSup_eq_zero_of_zeroDec_atOne`.
* `nonuppbound` — `mem_lambdaSet_iff_gammaFEvDec_nonempty`.
* `funatt`, `maincoro` — `exists_useful_optimal_affine`, `exists_optimal_gammaEvDec`.
* `simpleproperty`, `mainthmon` — `pow_unitOpen_tendsto_zero_strictAnti`,
  `seqLimsup_le_atZero_of_usefullyDec`, `rStrictSet_nonempty_iff_exists_usefullyDec`.
* `existence`, `monfun` — `useful_zeroDec_of_affine`, `exists_nonconstant_useful_zeroDec`.
* `factlattice` — `gammaFSet_upward_closed`, `gammaSSet_upward_closed`.
* `secfunprop` — `supFamily_unitOpen_mem_inter_gammaSSet`, `infFamily_seq_mem_gammaFSet`,
  `gammaSSet_infFamily_seq_eq_iInter`, `monFIndex_infFamily_seq_le`,
  `monFIndex_supFamily_seq_le`.
* `simplefactFu`, `coroinc` — `fuFun_infFamily_unitOpen_le`, `fuFun_infFamily_seq_le`,
  `fuFun_le_of_le`.

## Formalization notes

* In `nonemptyfun` (1) (and Example `faussexam`), the source defines
  `h_k(x) = ((|u_k| + 1) / (|u_k| + 0.5)) ^ k * |u_k| * x`, which degenerates to the zero map
  (not strictly increasing) when `u_k = 0`; `gammaSet_nonempty` uses the positive factor
  `|u_k| + 1`.
* In `existence` and `monfun`, the condition `α_k(0) = 0` is omitted in the source
  (and `monfun` uses `α_k(x) = x / (k + 1) + a`); both `useful_zeroDec_of_affine` and
  `exists_nonconstant_useful_zeroDec` include `α_k(0) = 0` via `α_k(x) = x / (k + 1) + a * x`.
-/

@[expose] public section

namespace Papers.arxiv_2506_18409

noncomputable section

open Filter Set

/-! ### Unit-open scalars and `OmegaUnit` affine/translate constructors -/

/-- The open unit interval `(0, 1)` in `ℝ`. -/
abbrev UnitOpen := Set.Ioo (0 : ℝ) 1

/-- Powers of an element of `UnitOpen` belong to `[0, 1]`. -/
theorem unitOpen_pow_mem_Icc (β : UnitOpen) (k : ℕ) : (β.1 : ℝ) ^ k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨pow_nonneg β.2.1.le k, pow_le_one₀ β.2.1.le β.2.2.le⟩

/-- Positive powers of an element of `UnitOpen` are strictly less than `1`. -/
theorem unitOpen_pow_lt_one (β : UnitOpen) {k : ℕ} (hk : 0 < k) : (β.1 : ℝ) ^ k < 1 :=
  pow_lt_one₀ β.2.1.le β.2.2 hk.ne'

/-- Powers of an element of `UnitOpen` are strictly positive. -/
theorem unitOpen_pow_pos (β : UnitOpen) (k : ℕ) : 0 < (β.1 : ℝ) ^ k :=
  pow_pos β.2.1 k

/-- Affine map `x ↦ a * x + c` in `Ω([0, 1])` for `0 < a`. -/
def OmegaUnit.affine {a : ℝ} (ha : 0 < a) (c : ℝ) : OmegaUnit :=
  OmegaUnit.ofRealFun (fun x ↦ a * x + c)
    (fun _ _ _ _ hxy ↦ by nlinarith)
    ((continuousOn_const.mul continuousOn_id).add continuousOn_const)

/-- Evaluation of `OmegaUnit.affine`. -/
@[simp, grind =]
theorem OmegaUnit.affine_apply {a : ℝ} (ha : 0 < a) (c : ℝ) (x : Set.Icc (0 : ℝ) 1) :
    OmegaUnit.affine ha c x = a * x.1 + c :=
  OmegaUnit.ofRealFun_apply _ _ _ x

/-- Value of `OmegaUnit.affine` at `0`. -/
@[simp]
theorem OmegaUnit.affine_atZero {a : ℝ} (ha : 0 < a) (c : ℝ) :
    (OmegaUnit.affine ha c).atZero = c := by
  rw [OmegaUnit.atZero_def, OmegaUnit.affine_apply]
  simp

/-- Value of `OmegaUnit.affine` at `1`. -/
@[simp]
theorem OmegaUnit.affine_atOne {a : ℝ} (ha : 0 < a) (c : ℝ) :
    (OmegaUnit.affine ha c).atOne = a + c := by
  rw [OmegaUnit.atOne_def, OmegaUnit.affine_apply]
  simp

/-- Vertical translate `x ↦ f x + c` of `f ∈ Ω([0, 1])`. -/
def OmegaUnit.addConst (f : OmegaUnit) (c : ℝ) : OmegaUnit where
  toFun x := f x + c
  strictMono _ _ hxy := by linarith [f.strictMono hxy]
  continuous := f.continuous.add continuous_const

/-- Evaluation of `OmegaUnit.addConst`. -/
@[simp, grind =]
theorem OmegaUnit.addConst_apply (f : OmegaUnit) (c : ℝ) (x : Set.Icc (0 : ℝ) 1) :
    f.addConst c x = f x + c :=
  rfl

/-- Value of `OmegaUnit.addConst` at `0`. -/
@[simp]
theorem OmegaUnit.addConst_atZero (f : OmegaUnit) (c : ℝ) :
    (f.addConst c).atZero = f.atZero + c := by
  simp [OmegaUnit.atZero_def]

/-- Value of `OmegaUnit.addConst` at `1`. -/
@[simp]
theorem OmegaUnit.addConst_atOne (f : OmegaUnit) (c : ℝ) :
    (f.addConst c).atOne = f.atOne + c := by
  simp [OmegaUnit.atOne_def]

/-! ### Upper bound sets and constant/decreasing subclasses -/

/-- The set `Γ(u)` of upper bound pairs `(h, β)` satisfying `u k ≤ (h k) ((β k)^k)`. -/
def gammaSet (u : ℕ → ℝ) : Set ((ℕ → OmegaUnit) × (ℕ → UnitOpen)) :=
  {p | ∀ k : ℕ, u k ≤ (p.1 k) ⟨(p.2 k).1 ^ k, unitOpen_pow_mem_Icc (p.2 k) k⟩}

/-- Definition lemma for `gammaSet`. -/
theorem gammaSet_def (u : ℕ → ℝ) :
    gammaSet u =
      {p | ∀ k : ℕ, u k ≤ (p.1 k) ⟨(p.2 k).1 ^ k, unitOpen_pow_mem_Icc (p.2 k) k⟩} :=
  rfl

/-- Membership characterization for `gammaSet`. -/
@[simp, grind =]
theorem mem_gammaSet_iff {u : ℕ → ℝ} {p : (ℕ → OmegaUnit) × (ℕ → UnitOpen)} :
    p ∈ gammaSet u ↔
      ∀ k : ℕ, u k ≤ (p.1 k) ⟨(p.2 k).1 ^ k, unitOpen_pow_mem_Icc (p.2 k) k⟩ :=
  Iff.rfl

/-- The set `Γ_f(u)` of functional upper bound sequences `h` admitting a companion `β`. -/
def gammaFSet (u : ℕ → ℝ) : Set (ℕ → OmegaUnit) :=
  {h | ∃ β : ℕ → UnitOpen, (h, β) ∈ gammaSet u}

/-- Definition lemma for `gammaFSet`. -/
theorem gammaFSet_def (u : ℕ → ℝ) :
    gammaFSet u = {h | ∃ β : ℕ → UnitOpen, (h, β) ∈ gammaSet u} :=
  rfl

/-- Membership characterization for `gammaFSet`. -/
@[simp, grind =]
theorem mem_gammaFSet_iff {u : ℕ → ℝ} {h : ℕ → OmegaUnit} :
    h ∈ gammaFSet u ↔ ∃ β : ℕ → UnitOpen, (h, β) ∈ gammaSet u :=
  Iff.rfl

/-- The set `Γ_s(u, h)` of scalar sequences `β` pairing with `h` in `Γ(u)`. -/
def gammaSSet (u : ℕ → ℝ) (h : ℕ → OmegaUnit) : Set (ℕ → UnitOpen) :=
  {β | (h, β) ∈ gammaSet u}

/-- Definition lemma for `gammaSSet`. -/
theorem gammaSSet_def (u : ℕ → ℝ) (h : ℕ → OmegaUnit) :
    gammaSSet u h = {β | (h, β) ∈ gammaSet u} :=
  rfl

/-- Membership characterization for `gammaSSet`. -/
@[simp, grind =]
theorem mem_gammaSSet_iff {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen} :
    β ∈ gammaSSet u h ↔ (h, β) ∈ gammaSet u :=
  Iff.rfl

/-- Endpoint bound at `k = 0`: `u 0 ≤ (h 0).atOne` for `(h, β) ∈ gammaSet u`. -/
theorem le_atOne_zero_of_mem_gammaSet {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hmem : (h, β) ∈ gammaSet u) : u 0 ≤ (h 0).atOne := by
  have h0 := (mem_gammaSet_iff.mp hmem) 0
  have hsub : (⟨(β 0).1 ^ 0, unitOpen_pow_mem_Icc (β 0) 0⟩ : Set.Icc (0 : ℝ) 1) =
      ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by
    ext
    simp
  rw [hsub, ← OmegaUnit.atOne_def] at h0
  exact h0

/-- Strict endpoint bound for positive indices: `u k < (h k).atOne` for `k > 0`. -/
theorem lt_atOne_of_mem_gammaSet_of_pos {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hmem : (h, β) ∈ gammaSet u) {k : ℕ} (hk : 0 < k) : u k < (h k).atOne := by
  have hk_le := (mem_gammaSet_iff.mp hmem) k
  have hlt : (⟨(β k).1 ^ k, unitOpen_pow_mem_Icc (β k) k⟩ : Set.Icc (0 : ℝ) 1) <
      ⟨1, right_mem_Icc.mpr zero_le_one⟩ :=
    Subtype.mk_lt_mk.mpr (unitOpen_pow_lt_one (β k) hk)
  have hmono := (h k).strictMono hlt
  rw [← OmegaUnit.atOne_def] at hmono
  exact hk_le.trans_lt hmono

/-- Endpoint bound at `k = 0` for `h ∈ gammaFSet u`. -/
theorem le_atOne_zero_of_mem_gammaFSet {u : ℕ → ℝ} {h : ℕ → OmegaUnit}
    (hh : h ∈ gammaFSet u) : u 0 ≤ (h 0).atOne := by
  obtain ⟨β, hβ⟩ := hh
  exact le_atOne_zero_of_mem_gammaSet hβ

/-- Strict endpoint bound for positive indices for `h ∈ gammaFSet u`. -/
theorem lt_atOne_of_mem_gammaFSet_of_pos {u : ℕ → ℝ} {h : ℕ → OmegaUnit}
    (hh : h ∈ gammaFSet u) {k : ℕ} (hk : 0 < k) : u k < (h k).atOne := by
  obtain ⟨β, hβ⟩ := hh
  exact lt_atOne_of_mem_gammaSet_of_pos hβ hk

/-- General endpoint bound `u k ≤ (h k).atOne` for all `k` when `h ∈ gammaFSet u`. -/
theorem le_atOne_of_mem_gammaFSet {u : ℕ → ℝ} {h : ℕ → OmegaUnit}
    (hh : h ∈ gammaFSet u) (k : ℕ) : u k ≤ (h k).atOne := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact le_atOne_zero_of_mem_gammaFSet hh
  · exact (lt_atOne_of_mem_gammaFSet_of_pos hh hk).le

/-- The set `Γ_ev^cst(u)` of eventually constant pairs in `Γ(u)`. -/
def gammaEvCst (u : ℕ → ℝ) : Set ((ℕ → OmegaUnit) × (ℕ → UnitOpen)) :=
  {p | p ∈ gammaSet u ∧
    ∃ (g : OmegaUnit) (γ : UnitOpen) (N : ℕ), ∀ n ≥ N, p.1 n = g ∧ p.2 n = γ}

/-- Definition lemma for `gammaEvCst`. -/
theorem gammaEvCst_def (u : ℕ → ℝ) :
    gammaEvCst u =
      {p | p ∈ gammaSet u ∧
        ∃ (g : OmegaUnit) (γ : UnitOpen) (N : ℕ), ∀ n ≥ N, p.1 n = g ∧ p.2 n = γ} :=
  rfl

/-- Membership characterization for `gammaEvCst`. -/
@[simp, grind =]
theorem mem_gammaEvCst_iff {u : ℕ → ℝ} {p : (ℕ → OmegaUnit) × (ℕ → UnitOpen)} :
    p ∈ gammaEvCst u ↔
      p ∈ gammaSet u ∧
        ∃ (g : OmegaUnit) (γ : UnitOpen) (N : ℕ), ∀ n ≥ N, p.1 n = g ∧ p.2 n = γ :=
  Iff.rfl

/-- The set `Γ_0^cst(u)` of constant pairs in `Γ(u)`. -/
def gammaZeroCst (u : ℕ → ℝ) : Set ((ℕ → OmegaUnit) × (ℕ → UnitOpen)) :=
  {p | p ∈ gammaSet u ∧ ∃ (g : OmegaUnit) (γ : UnitOpen), ∀ n : ℕ, p.1 n = g ∧ p.2 n = γ}

/-- Definition lemma for `gammaZeroCst`. -/
theorem gammaZeroCst_def (u : ℕ → ℝ) :
    gammaZeroCst u =
      {p | p ∈ gammaSet u ∧ ∃ (g : OmegaUnit) (γ : UnitOpen), ∀ n : ℕ, p.1 n = g ∧ p.2 n = γ} :=
  rfl

/-- Membership characterization for `gammaZeroCst`. -/
@[simp, grind =]
theorem mem_gammaZeroCst_iff {u : ℕ → ℝ} {p : (ℕ → OmegaUnit) × (ℕ → UnitOpen)} :
    p ∈ gammaZeroCst u ↔
      p ∈ gammaSet u ∧ ∃ (g : OmegaUnit) (γ : UnitOpen), ∀ n : ℕ, p.1 n = g ∧ p.2 n = γ :=
  Iff.rfl

/-- The least index `c(h, β)` from which `(h, β)` is constant (`0` if not eventually constant). -/
def cstIndex (h : ℕ → OmegaUnit) (β : ℕ → UnitOpen) : ℕ :=
  sInf {N : ℕ | ∀ n ≥ N, h n = h N ∧ β n = β N}

/-- Definition lemma for `cstIndex`. -/
theorem cstIndex_def (h : ℕ → OmegaUnit) (β : ℕ → UnitOpen) :
    cstIndex h β = sInf {N : ℕ | ∀ n ≥ N, h n = h N ∧ β n = β N} :=
  rfl

/-- Constancy specification of `cstIndex` for eventually constant pairs. -/
theorem cstIndex_spec {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hcst : (h, β) ∈ gammaEvCst u) :
    ∀ n ≥ cstIndex h β, h n = h (cstIndex h β) ∧ β n = β (cstIndex h β) := by
  obtain ⟨_, g, γ, N, hN⟩ := hcst
  have hN_mem : N ∈ {M : ℕ | ∀ n ≥ M, h n = h M ∧ β n = β M} := by
    intro n hn
    have hN0 := hN N le_rfl
    have hn0 := hN n hn
    exact ⟨hn0.1.trans hN0.1.symm, hn0.2.trans hN0.2.symm⟩
  exact Nat.sInf_mem ⟨N, hN_mem⟩

/-- Minimality of `cstIndex` relative to any index from which `(h, β)` stabilizes. -/
theorem cstIndex_le {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    {g : OmegaUnit} {γ : UnitOpen} {N : ℕ} (hN : ∀ n ≥ N, h n = g ∧ β n = γ) :
    cstIndex h β ≤ N := by
  apply Nat.sInf_le
  intro n hn
  have hN0 := hN N le_rfl
  have hn0 := hN n hn
  exact ⟨hn0.1.trans hN0.1.symm, hn0.2.trans hN0.2.symm⟩

/-- Constant pairs have `cstIndex h β = 0`. -/
theorem cstIndex_eq_zero {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hcst : (h, β) ∈ gammaZeroCst u) : cstIndex h β = 0 := by
  obtain ⟨_, g, γ, hconst⟩ := hcst
  exact Nat.eq_zero_of_le_zero (cstIndex_le fun n _ ↦ hconst n)

/-- The set `Γ_{f,ev}^{dec}(u)` of eventually decreasing functional upper bound sequences. -/
def gammaFEvDec (u : ℕ → ℝ) : Set (ℕ → OmegaUnit) :=
  {h | h ∈ gammaFSet u ∧ ∃ N : ℕ, ∀ n ≥ N, h (n + 1) ≤ h n}

/-- Definition lemma for `gammaFEvDec`. -/
theorem gammaFEvDec_def (u : ℕ → ℝ) :
    gammaFEvDec u = {h | h ∈ gammaFSet u ∧ ∃ N : ℕ, ∀ n ≥ N, h (n + 1) ≤ h n} :=
  rfl

/-- Membership characterization for `gammaFEvDec`. -/
@[simp, grind =]
theorem mem_gammaFEvDec_iff {u : ℕ → ℝ} {h : ℕ → OmegaUnit} :
    h ∈ gammaFEvDec u ↔ h ∈ gammaFSet u ∧ ∃ N : ℕ, ∀ n ≥ N, h (n + 1) ≤ h n :=
  Iff.rfl

/-- The set `Γ_{ev}^{dec}(u)` of eventually decreasing upper bound pairs. -/
def gammaEvDec (u : ℕ → ℝ) : Set ((ℕ → OmegaUnit) × (ℕ → UnitOpen)) :=
  {p | p ∈ gammaSet u ∧ ∃ N : ℕ, ∀ n ≥ N, p.1 (n + 1) ≤ p.1 n ∧ p.2 (n + 1) ≤ p.2 n}

/-- Definition lemma for `gammaEvDec`. -/
theorem gammaEvDec_def (u : ℕ → ℝ) :
    gammaEvDec u =
      {p | p ∈ gammaSet u ∧ ∃ N : ℕ, ∀ n ≥ N, p.1 (n + 1) ≤ p.1 n ∧ p.2 (n + 1) ≤ p.2 n} :=
  rfl

/-- Membership characterization for `gammaEvDec`. -/
@[simp, grind =]
theorem mem_gammaEvDec_iff {u : ℕ → ℝ} {p : (ℕ → OmegaUnit) × (ℕ → UnitOpen)} :
    p ∈ gammaEvDec u ↔
      p ∈ gammaSet u ∧ ∃ N : ℕ, ∀ n ≥ N, p.1 (n + 1) ≤ p.1 n ∧ p.2 (n + 1) ≤ p.2 n :=
  Iff.rfl

/-- The set `Γ_{f,0}^{dec}(u)` of decreasing functional upper bound sequences. -/
def gammaFZeroDec (u : ℕ → ℝ) : Set (ℕ → OmegaUnit) :=
  {h | h ∈ gammaFSet u ∧ ∀ n : ℕ, h (n + 1) ≤ h n}

/-- Definition lemma for `gammaFZeroDec`. -/
theorem gammaFZeroDec_def (u : ℕ → ℝ) :
    gammaFZeroDec u = {h | h ∈ gammaFSet u ∧ ∀ n : ℕ, h (n + 1) ≤ h n} :=
  rfl

/-- Membership characterization for `gammaFZeroDec`. -/
@[simp, grind =]
theorem mem_gammaFZeroDec_iff {u : ℕ → ℝ} {h : ℕ → OmegaUnit} :
    h ∈ gammaFZeroDec u ↔ h ∈ gammaFSet u ∧ ∀ n : ℕ, h (n + 1) ≤ h n :=
  Iff.rfl

/-- The set `Γ_0^{dec}(u)` of decreasing upper bound pairs. -/
def gammaZeroDec (u : ℕ → ℝ) : Set ((ℕ → OmegaUnit) × (ℕ → UnitOpen)) :=
  {p | p ∈ gammaSet u ∧ ∀ n : ℕ, p.1 (n + 1) ≤ p.1 n ∧ p.2 (n + 1) ≤ p.2 n}

/-- Definition lemma for `gammaZeroDec`. -/
theorem gammaZeroDec_def (u : ℕ → ℝ) :
    gammaZeroDec u = {p | p ∈ gammaSet u ∧ ∀ n : ℕ, p.1 (n + 1) ≤ p.1 n ∧ p.2 (n + 1) ≤ p.2 n} :=
  rfl

/-- Membership characterization for `gammaZeroDec`. -/
@[simp, grind =]
theorem mem_gammaZeroDec_iff {u : ℕ → ℝ} {p : (ℕ → OmegaUnit) × (ℕ → UnitOpen)} :
    p ∈ gammaZeroDec u ↔ p ∈ gammaSet u ∧ ∀ n : ℕ, p.1 (n + 1) ≤ p.1 n ∧ p.2 (n + 1) ≤ p.2 n :=
  Iff.rfl

/-- The least index `m(h)` from which `h` is decreasing (`0` if not eventually decreasing). -/
def monFIndex (h : ℕ → OmegaUnit) : ℕ :=
  sInf {N : ℕ | ∀ n ≥ N, h (n + 1) ≤ h n}

/-- Definition lemma for `monFIndex`. -/
theorem monFIndex_def (h : ℕ → OmegaUnit) :
    monFIndex h = sInf {N : ℕ | ∀ n ≥ N, h (n + 1) ≤ h n} :=
  rfl

/-- The least index `m(h, β)` from which both `h` and `β` are decreasing. -/
def monIndex (h : ℕ → OmegaUnit) (β : ℕ → UnitOpen) : ℕ :=
  sInf {N : ℕ | ∀ n ≥ N, h (n + 1) ≤ h n ∧ β (n + 1) ≤ β n}

/-- Definition lemma for `monIndex`. -/
theorem monIndex_def (h : ℕ → OmegaUnit) (β : ℕ → UnitOpen) :
    monIndex h β = sInf {N : ℕ | ∀ n ≥ N, h (n + 1) ≤ h n ∧ β (n + 1) ≤ β n} :=
  rfl

/-- Step-wise monotonicity from `monFIndex` when `h` is eventually decreasing. -/
theorem monFIndex_spec {h : ℕ → OmegaUnit} (hdec : ∃ N : ℕ, ∀ n ≥ N, h (n + 1) ≤ h n) :
    ∀ n ≥ monFIndex h, h (n + 1) ≤ h n :=
  let ⟨N, hN⟩ := hdec
  Nat.sInf_mem (s := {M : ℕ | ∀ n ≥ M, h (n + 1) ≤ h n}) ⟨N, hN⟩

/-- Minimality of `monFIndex`. -/
theorem monFIndex_le {h : ℕ → OmegaUnit} {N : ℕ} (hN : ∀ n ≥ N, h (n + 1) ≤ h n) :
    monFIndex h ≤ N :=
  Nat.sInf_le hN

/-- Antitonicity of `h` from `monFIndex h` onward. -/
theorem antitone_from_monFIndex {u : ℕ → ℝ} {h : ℕ → OmegaUnit} (hh : h ∈ gammaFEvDec u)
    {m n : ℕ} (hm : monFIndex h ≤ m) (hmn : m ≤ n) : h n ≤ h m := by
  have hstep := monFIndex_spec hh.2
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have h1 : h (m + k + 1) ≤ h (m + k) := hstep (m + k) (hm.trans (Nat.le_add_right m k))
    exact h1.trans (ih (Nat.le_add_right m k))

/-- If `h` is decreasing from `0`, then `monFIndex h = 0`. -/
theorem monFIndex_eq_zero {h : ℕ → OmegaUnit} (hdec : ∀ n : ℕ, h (n + 1) ≤ h n) :
    monFIndex h = 0 :=
  Nat.eq_zero_of_le_zero (monFIndex_le fun n _ ↦ hdec n)

/-- Elements of `gammaFZeroDec u` have `monFIndex h = 0`. -/
theorem monFIndex_eq_zero_of_mem {u : ℕ → ℝ} {h : ℕ → OmegaUnit} (hh : h ∈ gammaFZeroDec u) :
    monFIndex h = 0 :=
  monFIndex_eq_zero hh.2

/-- Step-wise monotonicity from `monIndex` when `(h, β)` is eventually decreasing. -/
theorem monIndex_spec {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hdec : ∃ N : ℕ, ∀ n ≥ N, h (n + 1) ≤ h n ∧ β (n + 1) ≤ β n) :
    ∀ n ≥ monIndex h β, h (n + 1) ≤ h n ∧ β (n + 1) ≤ β n :=
  let ⟨N, hN⟩ := hdec
  Nat.sInf_mem (s := {M : ℕ | ∀ n ≥ M, h (n + 1) ≤ h n ∧ β (n + 1) ≤ β n}) ⟨N, hN⟩

/-- Minimality of `monIndex`. -/
theorem monIndex_le {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen} {N : ℕ}
    (hN : ∀ n ≥ N, h (n + 1) ≤ h n ∧ β (n + 1) ≤ β n) :
    monIndex h β ≤ N :=
  Nat.sInf_le hN

/-- Antitonicity of `(h, β)` from `monIndex h β` onward. -/
theorem antitone_from_monIndex {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hmem : (h, β) ∈ gammaEvDec u) {m n : ℕ} (hm : monIndex h β ≤ m) (hmn : m ≤ n) :
    h n ≤ h m ∧ β n ≤ β m := by
  have hstep := monIndex_spec hmem.2
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    have h1 := hstep (m + k) (hm.trans (Nat.le_add_right m k))
    have h2 := ih (Nat.le_add_right m k)
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- If `(h, β)` is decreasing from `0`, then `monIndex h β = 0`. -/
theorem monIndex_eq_zero {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hdec : ∀ n : ℕ, h (n + 1) ≤ h n ∧ β (n + 1) ≤ β n) : monIndex h β = 0 :=
  Nat.eq_zero_of_le_zero (monIndex_le fun n _ ↦ hdec n)

/-- Elements of `gammaZeroDec u` have `monIndex h β = 0`. -/
theorem monIndex_eq_zero_of_mem {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hmem : (h, β) ∈ gammaZeroDec u) : monIndex h β = 0 :=
  monIndex_eq_zero hmem.2

/-- If `(h, β) ∈ gammaEvDec u`, then `h ∈ gammaFEvDec u`. -/
theorem gammaEvDec_fst_mem_gammaFEvDec {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hmem : (h, β) ∈ gammaEvDec u) : h ∈ gammaFEvDec u :=
  ⟨⟨β, hmem.1⟩, let ⟨N, hN⟩ := hmem.2; ⟨N, fun n hn ↦ (hN n hn).1⟩⟩

/-- For `(h, β) ∈ gammaEvDec u`, `monFIndex h ≤ monIndex h β`. -/
theorem monFIndex_le_monIndex {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hmem : (h, β) ∈ gammaEvDec u) : monFIndex h ≤ monIndex h β :=
  monFIndex_le fun n hn ↦ (monIndex_spec hmem.2 n hn).1

/-- For `(h, β) ∈ gammaEvCst u`, `(h, β) ∈ gammaEvDec u` and `monIndex h β ≤ cstIndex h β`. -/
theorem monIndex_le_cstIndex {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hcst : (h, β) ∈ gammaEvCst u) : monIndex h β ≤ cstIndex h β := by
  apply monIndex_le
  intro n hn
  have hspec := cstIndex_spec hcst
  have hn0 := hspec n hn
  have hn1 := hspec (n + 1) (hn.trans (Nat.le_succ n))
  exact ⟨(hn1.1.trans hn0.1.symm).le, (hn1.2.trans hn0.2.symm).le⟩

/-- `gammaZeroCst u` is a subset of `gammaEvCst u`. -/
theorem gammaZeroCst_subset_gammaEvCst (u : ℕ → ℝ) : gammaZeroCst u ⊆ gammaEvCst u := by
  rintro ⟨h, β⟩ ⟨hmem, g, γ, hconst⟩
  exact ⟨hmem, g, γ, 0, fun n _ ↦ hconst n⟩

/-- `gammaEvCst u` is a subset of `gammaEvDec u`. -/
theorem gammaEvCst_subset_gammaEvDec (u : ℕ → ℝ) : gammaEvCst u ⊆ gammaEvDec u := by
  rintro ⟨h, β⟩ ⟨hmem, g, γ, N, hN⟩
  refine ⟨hmem, N, fun n hn ↦ ?_⟩
  have h0 := hN n hn
  have h1 := hN (n + 1) (hn.trans (Nat.le_succ n))
  exact ⟨(h1.1.trans h0.1.symm).le, (h1.2.trans h0.2.symm).le⟩

/-- `gammaZeroCst u` is a subset of `gammaZeroDec u`. -/
theorem gammaZeroCst_subset_gammaZeroDec (u : ℕ → ℝ) : gammaZeroCst u ⊆ gammaZeroDec u := by
  rintro ⟨h, β⟩ ⟨hmem, g, γ, hconst⟩
  refine ⟨hmem, fun n ↦ ?_⟩
  have h0 := hconst n
  have h1 := hconst (n + 1)
  exact ⟨(h1.1.trans h0.1.symm).le, (h1.2.trans h0.2.symm).le⟩

/-- `gammaZeroDec u` is a subset of `gammaEvDec u`. -/
theorem gammaZeroDec_subset_gammaEvDec (u : ℕ → ℝ) : gammaZeroDec u ⊆ gammaEvDec u :=
  fun _ ⟨hmem, hdec⟩ ↦ ⟨hmem, 0, fun n _ ↦ hdec n⟩

/-- `gammaFZeroDec u` is a subset of `gammaFEvDec u`. -/
theorem gammaFZeroDec_subset_gammaFEvDec (u : ℕ → ℝ) : gammaFZeroDec u ⊆ gammaFEvDec u :=
  fun _ ⟨hmem, hdec⟩ ↦ ⟨hmem, 0, fun n _ ↦ hdec n⟩

/-! ### Residual sets, usefulness, and the upper bound functional -/

/-- The residual index set `S(u, h) = {k | (h k).atZero < u k}`. -/
def resSet (u : ℕ → ℝ) (h : ℕ → OmegaUnit) : Set ℕ :=
  {k | (h k).atZero < u k}

/-- Definition lemma for `resSet`. -/
theorem resSet_def (u : ℕ → ℝ) (h : ℕ → OmegaUnit) :
    resSet u h = {k | (h k).atZero < u k} :=
  rfl

/-- Membership characterization for `resSet`. -/
@[simp, grind =]
theorem mem_resSet_iff {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {k : ℕ} :
    k ∈ resSet u h ↔ (h k).atZero < u k :=
  Iff.rfl

/-- A functional sequence `h` is useful for `u` if `h ∈ Γ_f(u)` and `S(u, h)` is nonempty. -/
def IsUsefulF (u : ℕ → ℝ) (h : ℕ → OmegaUnit) : Prop :=
  h ∈ gammaFSet u ∧ (resSet u h).Nonempty

/-- Characterization lemma for `IsUsefulF`. -/
@[simp, grind =]
theorem isUsefulF_iff {u : ℕ → ℝ} {h : ℕ → OmegaUnit} :
    IsUsefulF u h ↔ h ∈ gammaFSet u ∧ (resSet u h).Nonempty :=
  Iff.rfl

/-- A pair `(h, β)` is useful for `u` if `(h, β) ∈ Γ(u)` and `S(u, h)` is nonempty. -/
def IsUseful (u : ℕ → ℝ) (h : ℕ → OmegaUnit) (β : ℕ → UnitOpen) : Prop :=
  (h, β) ∈ gammaSet u ∧ (resSet u h).Nonempty

/-- Characterization lemma for `IsUseful`. -/
@[simp, grind =]
theorem isUseful_iff {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen} :
    IsUseful u h β ↔ (h, β) ∈ gammaSet u ∧ (resSet u h).Nonempty :=
  Iff.rfl

/-- If `(h, β)` is useful for `u`, then `h` is useful for `u`. -/
theorem IsUseful.to_isUsefulF {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hu : IsUseful u h β) : IsUsefulF u h :=
  ⟨⟨β, hu.1⟩, hu.2⟩

/-- A functional sequence `h` is usefully decreasing if `h ∈ Γ_{f,ev}^{dec}(u)` and some
`k ∈ S(u, h)` satisfies `monFIndex h ≤ k`. -/
def IsUsefullyDecF (u : ℕ → ℝ) (h : ℕ → OmegaUnit) : Prop :=
  h ∈ gammaFEvDec u ∧ ∃ k ∈ resSet u h, monFIndex h ≤ k

/-- Characterization lemma for `IsUsefullyDecF`. -/
@[simp, grind =]
theorem isUsefullyDecF_iff {u : ℕ → ℝ} {h : ℕ → OmegaUnit} :
    IsUsefullyDecF u h ↔ h ∈ gammaFEvDec u ∧ ∃ k ∈ resSet u h, monFIndex h ≤ k :=
  Iff.rfl

/-- A pair `(h, β)` is usefully decreasing if `(h, β) ∈ Γ_{ev}^{dec}(u)` and some `k ∈ S(u, h)`
satisfies `monIndex h β ≤ k`. -/
def IsUsefullyDec (u : ℕ → ℝ) (h : ℕ → OmegaUnit) (β : ℕ → UnitOpen) : Prop :=
  (h, β) ∈ gammaEvDec u ∧ ∃ k ∈ resSet u h, monIndex h β ≤ k

/-- Characterization lemma for `IsUsefullyDec`. -/
@[simp, grind =]
theorem isUsefullyDec_iff {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen} :
    IsUsefullyDec u h β ↔ (h, β) ∈ gammaEvDec u ∧ ∃ k ∈ resSet u h, monIndex h β ≤ k :=
  Iff.rfl

/-- A usefully decreasing pair `(h, β)` is useful. -/
theorem IsUsefullyDec.to_isUseful {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hu : IsUsefullyDec u h β) : IsUseful u h β :=
  ⟨hu.1.1, let ⟨k, hk, _⟩ := hu.2; ⟨k, hk⟩⟩

/-- If `(h, β)` is usefully decreasing, then `h` is usefully decreasing. -/
theorem IsUsefullyDec.to_isUsefullyDecF {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hu : IsUsefullyDec u h β) : IsUsefullyDecF u h :=
  ⟨gammaEvDec_fst_mem_gammaFEvDec hu.1,
    let ⟨k, hk, hle⟩ := hu.2
    ⟨k, hk, (monFIndex_le_monIndex hu.1).trans hle⟩⟩

/-- Any useful pair in `gammaZeroDec u` is usefully decreasing. -/
theorem isUsefullyDec_of_zeroDec {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (h0 : (h, β) ∈ gammaZeroDec u) (hu : IsUseful u h β) : IsUsefullyDec u h β := by
  refine ⟨gammaZeroDec_subset_gammaEvDec u h0, ?_⟩
  obtain ⟨k, hk⟩ := hu.2
  exact ⟨k, hk, (monIndex_eq_zero_of_mem h0).le.trans (Nat.zero_le k)⟩

/-- The upper bound functional `F_u(k, h, β)` valued in `EReal`. -/
def fuFun (u : ℕ → ℝ) (k : ℕ) (h : ℕ → OmegaUnit) (β : ℕ → UnitOpen) : EReal :=
  @ite EReal ((h, β) ∈ gammaSet u ∧ k ∈ resSet u h) (Classical.propDecidable _)
    (((Real.log ((h k).invFun (u k)) / Real.log (β k).1 : ℝ)) : EReal) ⊤

/-- Evaluation of `fuFun` when `(h, β) ∈ gammaSet u` and `k ∈ resSet u h`. -/
theorem fuFun_of_mem {u : ℕ → ℝ} {k : ℕ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hmem : (h, β) ∈ gammaSet u) (hk : k ∈ resSet u h) :
    fuFun u k h β =
      (((Real.log ((h k).invFun (u k)) / Real.log (β k).1 : ℝ)) : EReal) := by
  dsimp [fuFun]
  exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hmem, hk⟩)

/-- Evaluation of `fuFun` outside `(h, β) ∈ gammaSet u ∧ k ∈ resSet u h`. -/
theorem fuFun_of_not_mem {u : ℕ → ℝ} {k : ℕ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hnot : ¬ ((h, β) ∈ gammaSet u ∧ k ∈ resSet u h)) : fuFun u k h β = ⊤ := by
  dsimp [fuFun]
  exact ite_eq_right_of_eq_false _ _ (eq_false hnot)

/-- The upper bound functional `fuFun` is always nonnegative. -/
theorem fuFun_nonneg (u : ℕ → ℝ) (k : ℕ) (h : ℕ → OmegaUnit) (β : ℕ → UnitOpen) :
    0 ≤ fuFun u k h β := by
  by_cases hcond : (h, β) ∈ gammaSet u ∧ k ∈ resSet u h
  · rw [fuFun_of_mem hcond.1 hcond.2, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    have h1 : u k ≤ (h k).atOne := le_atOne_of_mem_gammaFSet ⟨β, hcond.1⟩ k
    have hpos : 0 < (h k).invFun (u k) := (h k).invFun_pos_of_gt hcond.2 h1
    have hle_pow : (h k).invFun (u k) ≤ (β k).1 ^ k := by
      have hy : u k ∈ Set.Icc (h k).atZero (h k).atOne := ⟨hcond.2.le, h1⟩
      exact ((h k).invFun_le_iff_le hy).mpr (hcond.1 k)
    have hle1 : (h k).invFun (u k) ≤ 1 := hle_pow.trans (unitOpen_pow_mem_Icc (β k) k).2
    have hnum : Real.log ((h k).invFun (u k)) ≤ 0 := Real.log_nonpos hpos.le hle1
    have hden : Real.log (β k).1 < 0 := Real.log_neg (β k).2.1 (β k).2.2
    exact div_nonneg_of_nonpos hnum hden.le
  · rw [fuFun_of_not_mem hcond]
    exact le_top

/-- `fuFun u k h β < ⊤` iff `(h, β) ∈ gammaSet u` and `k ∈ resSet u h`. -/
@[simp, grind =]
theorem fuFun_lt_top_iff {u : ℕ → ℝ} {k : ℕ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen} :
    fuFun u k h β < ⊤ ↔ (h, β) ∈ gammaSet u ∧ k ∈ resSet u h := by
  by_cases hcond : (h, β) ∈ gammaSet u ∧ k ∈ resSet u h
  · rw [fuFun_of_mem hcond.1 hcond.2]
    exact iff_of_true (EReal.coe_lt_top _) hcond
  · rw [fuFun_of_not_mem hcond]
    exact iff_of_false (lt_irrefl ⊤) hcond

/-- `fuFun` is never `⊥`. -/
@[simp]
theorem fuFun_ne_bot (u : ℕ → ℝ) (k : ℕ) (h : ℕ → OmegaUnit) (β : ℕ → UnitOpen) :
    fuFun u k h β ≠ ⊥ := by
  intro hbot
  have h0 := fuFun_nonneg u k h β
  rw [hbot] at h0
  exact absurd h0 (by decide)

/-! ### Reduction from eventually decreasing to decreasing (`mongtomon0`) -/

/-- Helper construction clamping an eventually decreasing pair `(g, γ)` into `gammaZeroDec u`. -/
private def clampEvDec (g : ℕ → OmegaUnit) (γ : ℕ → UnitOpen) (N : ℕ) :
    (ℕ → OmegaUnit) × (ℕ → UnitOpen) :=
  (fun n ↦ if n < N then supFamily (fun i : Fin (N + 1) ↦ g i.1) else g n,
   fun n ↦ if n < N then Finset.univ.sup' Finset.univ_nonempty fun i : Fin (N + 1) ↦ γ i.1 else γ n)

private theorem clampEvDec_mem_gammaZeroDec {u : ℕ → ℝ} {g : ℕ → OmegaUnit} {γ : ℕ → UnitOpen}
    (hg : (g, γ) ∈ gammaEvDec u) :
    clampEvDec g γ (monIndex g γ) ∈ gammaZeroDec u ∧
      ∀ n ≥ monIndex g γ,
        (clampEvDec g γ (monIndex g γ)).1 n = g n ∧
        (clampEvDec g γ (monIndex g γ)).2 n = γ n := by
  set N := monIndex g γ
  set h := (clampEvDec g γ N).1
  set β := (clampEvDec g γ N).2
  have hTailEq : ∀ n ≥ N, h n = g n ∧ β n = γ n := by
    intro n hn
    have hnot : ¬ n < N := not_lt_of_ge hn
    simp [h, β, clampEvDec, hnot]
  have hgam : (h, β) ∈ gammaSet u := by
    intro k
    by_cases hk : k < N
    · have hg_le : g k ≤ h k := by
        simp only [h, clampEvDec, hk, ↓reduceIte]
        exact le_supFamily (fun i : Fin (N + 1) ↦ g i.1) ⟨k, Nat.lt_succ_of_lt hk⟩
      have hγ_le : γ k ≤ β k := by
        simp only [β, clampEvDec, hk, ↓reduceIte]
        exact Finset.le_sup' (fun i : Fin (N + 1) ↦ γ i.1)
          (Finset.mem_univ ⟨k, Nat.lt_succ_of_lt hk⟩)
      have hpow : (⟨(γ k).1 ^ k, unitOpen_pow_mem_Icc (γ k) k⟩ : Set.Icc (0 : ℝ) 1) ≤
          ⟨(β k).1 ^ k, unitOpen_pow_mem_Icc (β k) k⟩ :=
        Subtype.mk_le_mk.mpr (pow_le_pow_left₀ (γ k).2.1.le hγ_le k)
      exact (hg.1 k).trans (((g k).strictMono.monotone hpow).trans (hg_le _))
    · obtain ⟨h1, h2⟩ := hTailEq k (not_lt.mp hk)
      have hsub : (⟨(β k).1 ^ k, unitOpen_pow_mem_Icc (β k) k⟩ : Set.Icc (0 : ℝ) 1) =
          ⟨(γ k).1 ^ k, unitOpen_pow_mem_Icc (γ k) k⟩ :=
        Subtype.ext (congrArg (fun b : UnitOpen ↦ (b.1 : ℝ) ^ k) h2)
      dsimp only [mem_gammaSet_iff]
      rw [h1, hsub]
      exact hg.1 k
  have hdec : ∀ n : ℕ, h (n + 1) ≤ h n ∧ β (n + 1) ≤ β n := by
    intro n
    rcases lt_trichotomy (n + 1) N with hlt | heq | hgt
    · have hn : n < N := (Nat.lt_succ_self n).trans hlt
      simp [h, β, clampEvDec, hlt, hn]
    · have hn : n < N := heq ▸ Nat.lt_succ_self n
      have hn1 : ¬ n + 1 < N := by omega
      simp only [h, β, clampEvDec, hn, hn1, ↓reduceIte]
      have hgN : g (n + 1) ≤ supFamily (fun i : Fin (N + 1) ↦ g i.1) := by
        rw [heq]
        exact le_supFamily (fun i : Fin (N + 1) ↦ g i.1) ⟨N, Nat.lt_succ_self N⟩
      have hγN : γ (n + 1) ≤ Finset.univ.sup' Finset.univ_nonempty
          fun i : Fin (N + 1) ↦ γ i.1 := by
        rw [heq]
        exact Finset.le_sup' (fun i : Fin (N + 1) ↦ γ i.1)
          (Finset.mem_univ ⟨N, Nat.lt_succ_self N⟩)
      exact ⟨hgN, hγN⟩
    · have hn : N ≤ n := Nat.le_of_lt_succ hgt
      have hnot1 : ¬ n + 1 < N := by omega
      have hnot0 : ¬ n < N := by omega
      simp only [h, β, clampEvDec, hnot1, hnot0, ↓reduceIte]
      exact monIndex_spec hg.2 n hn
  exact ⟨⟨hgam, hdec⟩, hTailEq⟩

/-- Proposition (`mongtomon0`, part 1): `gammaEvDec u` is nonempty iff `gammaZeroDec u` is
nonempty. -/
theorem gammaEvDec_nonempty_iff_gammaZeroDec_nonempty (u : ℕ → ℝ) :
    (gammaEvDec u).Nonempty ↔ (gammaZeroDec u).Nonempty := by
  constructor
  · rintro ⟨⟨g, γ⟩, hg⟩
    exact ⟨clampEvDec g γ (monIndex g γ), (clampEvDec_mem_gammaZeroDec hg).1⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, gammaZeroDec_subset_gammaEvDec u hp⟩

/-- Proposition (`mongtomon0`, part 2): there exists a usefully decreasing pair in `gammaEvDec u`
iff there exists a useful decreasing pair in `gammaZeroDec u`. -/
theorem exists_usefullyDec_iff_exists_useful_zeroDec (u : ℕ → ℝ) :
    (∃ h β, IsUsefullyDec u h β) ↔ ∃ g γ, (g, γ) ∈ gammaZeroDec u ∧ IsUseful u g γ := by
  constructor
  · rintro ⟨h, β, hdec, k, hk_res, hk_mon⟩
    obtain ⟨hmem, htail⟩ := clampEvDec_mem_gammaZeroDec hdec
    refine ⟨(clampEvDec h β (monIndex h β)).1, (clampEvDec h β (monIndex h β)).2, hmem,
      hmem.1, ⟨k, ?_⟩⟩
    rw [mem_resSet_iff, (htail k hk_mon).1]
    exact hk_res
  · rintro ⟨g, γ, h0, huse⟩
    exact ⟨g, γ, isUsefullyDec_of_zeroDec h0 huse⟩

/-! ### Existence of upper bound sequences (Subsection 3.2) -/

/-- Proposition (`nonemptyfun`, 1): `gammaSet u` is nonempty for every `u : ℕ → ℝ`, using the
positive-slope scaling `((|u k| + 1) / (|u k| + 0.5)) ^ k * (|u k| + 1) * x`. -/
theorem gammaSet_nonempty (u : ℕ → ℝ) : (gammaSet u).Nonempty := by
  let β : ℕ → UnitOpen := fun k ↦
    ⟨(|u k| + 1 / 2) / (|u k| + 1), by
      have hpos : 0 < |u k| + 1 / 2 := by positivity
      have hden : 0 < |u k| + 1 := by positivity
      refine ⟨div_pos hpos hden, (div_lt_one hden).mpr ?_⟩
      linarith⟩
  let c : ℕ → ℝ := fun k ↦ ((|u k| + 1) / (|u k| + 1 / 2)) ^ k * (|u k| + 1)
  have hc_pos : ∀ k, 0 < c k := fun k ↦ by positivity
  let h : ℕ → OmegaUnit := fun k ↦ OmegaUnit.affine (hc_pos k) 0
  refine ⟨(h, β), fun k ↦ ?_⟩
  simp only [h, OmegaUnit.affine_apply, add_zero]
  have h1 : |u k| + 1 ≠ 0 := by positivity
  have h2 : |u k| + 1 / 2 ≠ 0 := by positivity
  have hdiv : (|u k| + 1) / (|u k| + 1 / 2) * ((|u k| + 1 / 2) / (|u k| + 1)) = 1 := by
    field_simp [h1, h2]
  have hmul : c k * (β k).1 ^ k = |u k| + 1 := by
    dsimp [c, β]
    rw [mul_right_comm, ← mul_pow, hdiv, one_pow, one_mul]
  rw [hmul]
  exact (le_abs_self (u k)).trans (by linarith)

/-- Proposition (`nonemptyfun`, 2): `u ∈ LambdaSet` iff there exists `h ∈ gammaFSet u` whose
sequence of upper endpoints `(h k).atOne` is bounded above. -/
theorem mem_lambdaSet_iff_exists_bddAbove_atOne (u : ℕ → ℝ) :
    u ∈ LambdaSet ↔ ∃ h ∈ gammaFSet u, BddAbove (Set.range fun k ↦ (h k).atOne) := by
  constructor
  · intro hu
    let g : OmegaUnit := OmegaUnit.affine one_pos (seqSupReal u)
    let β : ℕ → UnitOpen := fun _ ↦ ⟨1 / 2, by norm_num⟩
    have hmem : (fun _ ↦ g, β) ∈ gammaSet u := by
      intro k
      simp only [g, OmegaUnit.affine_apply, one_mul]
      have hk : u k ≤ seqSupReal u := le_seqSupReal hu k
      have hpow : 0 ≤ (β k).1 ^ k := (unitOpen_pow_mem_Icc (β k) k).1
      linarith
    refine ⟨fun _ ↦ g, ⟨β, hmem⟩, ⟨g.atOne, ?_⟩⟩
    rintro _ ⟨k, rfl⟩
    exact le_rfl
  · rintro ⟨h, hh, ⟨M, hM⟩⟩
    rw [mem_lambdaSet_iff_bddAbove]
    refine ⟨M, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (le_atOne_of_mem_gammaFSet hh k).trans (hM ⟨k, rfl⟩)

/-- Proposition (`nonemptyfun`, 3) and Remark (`zeroisopt`): if `h ∈ gammaFZeroDec u` satisfies
`u 0 = (h 0).atOne`, then `u ∈ LambdaSet`, `seqSupReal u = u 0`, `argmaxSet u = {0}`, and
`u k < u 0` for all `0 < k`. -/
theorem seqSup_eq_zero_of_zeroDec_atOne {u : ℕ → ℝ}
    (hex : ∃ h ∈ gammaFZeroDec u, u 0 = (h 0).atOne) :
    u ∈ LambdaSet ∧ seqSupReal u = u 0 ∧ argmaxSet u = {0} ∧ ∀ k, 0 < k → u k < u 0 := by
  obtain ⟨h, hh, hu0⟩ := hex
  have hanti : ∀ k : ℕ, h k ≤ h 0 := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (hh.2 k).trans ih
  have hlt : ∀ k : ℕ, 0 < k → u k < u 0 := by
    intro k hk
    have h1 := lt_atOne_of_mem_gammaFSet_of_pos hh.1 hk
    have h2 : (h k).atOne ≤ (h 0).atOne := OmegaUnit.atOne_le_of_le (hanti k)
    linarith
  have hle_all : ∀ k : ℕ, u k ≤ u 0 := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact le_rfl
    · exact (hlt k hk).le
  have hu : u ∈ LambdaSet := mem_lambdaSet_iff_bddAbove.mpr ⟨u 0, Set.forall_mem_range.mpr hle_all⟩
  have h0_arg : (0 : ℕ) ∈ argmaxSet u := mem_argmaxSet_iff_forall_le.mpr hle_all
  have harg_eq : argmaxSet u = {0} := by
    ext k
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hk
      by_contra hne
      have hk_pos : 0 < k := Nat.pos_of_ne_zero hne
      have h0_le : u 0 ≤ u k := mem_argmaxSet_iff_forall_le.mp hk 0
      exact (lt_of_lt_of_le (hlt k hk_pos) h0_le).false
    · rintro rfl
      exact h0_arg
  have hsup : seqSupReal u = u 0 := by
    have hE : (seqSupReal u : EReal) = (u 0 : EReal) := by
      rw [coe_seqSupReal hu]
      exact (mem_argmaxSet_iff.mp h0_arg).symm
    exact EReal.coe_eq_coe_iff.mp hE
  exact ⟨hu, hsup, harg_eq, hlt⟩

/-- Proposition (`nonuppbound`): `u ∈ LambdaSet` iff `gammaFEvDec u` is nonempty. -/
theorem mem_lambdaSet_iff_gammaFEvDec_nonempty (u : ℕ → ℝ) :
    u ∈ LambdaSet ↔ (gammaFEvDec u).Nonempty := by
  constructor
  · intro hu
    let g : OmegaUnit := OmegaUnit.affine one_pos (seqSupReal u)
    let β : ℕ → UnitOpen := fun _ ↦ ⟨1 / 2, by norm_num⟩
    have hmem : (fun _ ↦ g, β) ∈ gammaSet u := by
      intro k
      simp only [g, OmegaUnit.affine_apply, one_mul]
      have hk : u k ≤ seqSupReal u := le_seqSupReal hu k
      have hpow : 0 ≤ (β k).1 ^ k := (unitOpen_pow_mem_Icc (β k) k).1
      linarith
    exact ⟨fun _ ↦ g, ⟨β, hmem⟩, 0, fun _ _ ↦ le_rfl⟩
  · rintro ⟨h, hh⟩
    let N := monFIndex h
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin (N + 1) ↦ (h i.1).atOne
    refine (mem_lambdaSet_iff_exists_bddAbove_atOne u).mpr ⟨h, hh.1, ⟨M, ?_⟩⟩
    rintro _ ⟨k, rfl⟩
    rcases le_or_gt k N with hkN | hNk
    · exact Finset.le_sup' (fun i : Fin (N + 1) ↦ (h i.1).atOne)
        (Finset.mem_univ ⟨k, Nat.lt_succ_of_le hkN⟩)
    · have hle : h k ≤ h N := antitone_from_monFIndex hh (le_rfl) hNk.le
      have h1 : (h k).atOne ≤ (h N).atOne := OmegaUnit.atOne_le_of_le hle
      have h2 : (h N).atOne ≤ M := Finset.le_sup' (fun i : Fin (N + 1) ↦ (h i.1).atOne)
        (Finset.mem_univ ⟨N, Nat.lt_succ_self N⟩)
      exact h1.trans h2

/-- Theorem (`funatt`): if `u ∈ LambdaSet` and `rStrictSet u` is nonempty, there exists an
optimal useful affine upper bound `a * b ^ k + c` attaining `u (ksNat u)` at `ksNat u`. -/
theorem exists_useful_optimal_affine {u : ℕ → ℝ} (hu : u ∈ LambdaSet)
    (hr : (rStrictSet u).Nonempty) :
    ∃ a > 0, ∃ b ∈ Set.Ioo (0 : ℝ) 1, ∃ c : ℝ,
      (∃ k, c < u k) ∧ (∀ k, u k ≤ a * b ^ k + c) ∧ u (ksNat u) = a * b ^ (ksNat u) + c := by
  have hdelta : (deltaStrictSet u).Nonempty :=
    (deltaStrictSet_nonempty_iff_rStrictSet_nonempty hu).mpr hr
  obtain ⟨hK_arg, hK_max, _, _⟩ := ksInf_eq_greatest_argmaxSet hu hdelta
  set K := ksNat u
  have hK_le : ∀ m : ℕ, u m ≤ u K := mem_argmaxSet_iff_forall_le.mp hK_arg
  have hK_strict : ∀ k : ℕ, K < k → u k < u K := by
    intro k hk
    refine lt_of_le_of_ne (hK_le k) fun heq ↦ ?_
    have hk_arg : k ∈ argmaxSet u := by
      rw [mem_argmaxSet_iff, heq]
      exact mem_argmaxSet_iff.mp hK_arg
    exact (not_le_of_gt hk) (hK_max k hk_arg)
  obtain ⟨k0, hk0⟩ := hr
  have hlim_lt_K : seqLimsup u < (u K : EReal) :=
    lt_of_lt_of_le hk0 (EReal.coe_le_coe_iff.mpr (hK_le k0))
  have hlim_ne_top : seqLimsup u ≠ ⊤ :=
    ne_of_lt (lt_of_lt_of_le hlim_lt_K le_top)
  obtain ⟨c, hlim_lt_c, hc_lt_K⟩ : ∃ c : ℝ, seqLimsup u < (c : EReal) ∧ c < u K := by
    by_cases hbot : seqLimsup u = ⊥
    · refine ⟨u K - 1, ?_, by linarith⟩
      rw [hbot]
      exact EReal.bot_lt_coe (u K - 1)
    · set ℓ : ℝ := (seqLimsup u).toReal
      have hcoe : seqLimsup u = (ℓ : EReal) :=
        (EReal.coe_toReal hlim_ne_top hbot).symm
      have hreal : ℓ < u K := by
        rw [hcoe, EReal.coe_lt_coe_iff] at hlim_lt_K
        exact hlim_lt_K
      refine ⟨(ℓ + u K) / 2, ?_, by linarith⟩
      rw [hcoe, EReal.coe_lt_coe_iff]
      linarith
  have hev : ∀ᶠ k : ℕ in Filter.atTop, (u k : EReal) < (c : EReal) :=
    Filter.eventually_lt_of_limsup_lt hlim_lt_c
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let Nc := max N (K + 1)
  have hKNc : K < Nc := Nat.lt_of_lt_of_le (Nat.lt_succ_self K) (le_max_right N (K + 1))
  have htail : ∀ k ≥ Nc, u k ≤ c := by
    intro k hk
    have hlt := hN k ((le_max_left N (K + 1)).trans hk)
    rw [EReal.coe_lt_coe_iff] at hlt
    exact hlt.le
  let S : Finset ℕ := Finset.Ioc K Nc
  have hSne : S.Nonempty := ⟨K + 1, Finset.mem_Ioc.mpr ⟨Nat.lt_succ_self K, hKNc⟩⟩
  let γ : ℝ := S.sup' hSne fun k ↦ (u K - u k) / ((K : ℝ) - k)
  have hγ_neg : γ < 0 := by
    obtain ⟨m, hm, hm_eq⟩ := Finset.exists_mem_eq_sup' hSne fun k ↦ (u K - u k) / ((K : ℝ) - k)
    rw [Finset.mem_Ioc] at hm
    dsimp [γ]
    rw [hm_eq]
    have hnum : 0 < u K - u m := sub_pos.mpr (hK_strict m hm.1)
    have hden : (K : ℝ) - m < 0 := sub_neg.mpr (Nat.cast_lt.mpr hm.1)
    exact div_neg_of_pos_of_neg hnum hden
  have hγ_bound : ∀ k ∈ S, u k ≤ u K + ((k : ℝ) - K) * γ := by
    intro k hk
    have hk_mem := Finset.mem_Ioc.mp hk
    have hden : (K : ℝ) - k < 0 := sub_neg.mpr (Nat.cast_lt.mpr hk_mem.1)
    have hdiv : (u K - u k) / ((K : ℝ) - k) ≤ γ :=
      Finset.le_sup' (fun j ↦ (u K - u j) / ((K : ℝ) - j)) hk
    have hmul : γ * ((K : ℝ) - k) ≤ u K - u k := (div_le_iff_of_neg hden).mp hdiv
    linarith
  let d : ℝ := u K - c
  have hd_pos : 0 < d := sub_pos.mpr hc_lt_K
  let b : ℝ := Real.exp (γ / d)
  let a : ℝ := d * Real.exp (-((K : ℝ) * γ / d))
  have ha_pos : 0 < a := mul_pos hd_pos (Real.exp_pos _)
  have hb_mem : b ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
    exact div_neg_of_neg_of_pos hγ_neg hd_pos
  have hab_eq : ∀ k : ℕ, a * b ^ k = d * Real.exp (((k : ℝ) - K) * γ / d) := by
    intro k
    dsimp [a, b]
    rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 2
    ring
  have hK_eq : u K = a * b ^ K + c := by
    rw [hab_eq K]
    simp only [sub_self, zero_mul, zero_div, Real.exp_zero, mul_one]
    dsimp [d]
    ring
  refine ⟨a, ha_pos, b, hb_mem, c, ⟨K, hc_lt_K⟩, ?_, hK_eq⟩
  intro k
  rcases le_or_gt k K with hkK | hKk
  · have hpow : b ^ K ≤ b ^ k := pow_le_pow_of_le_one hb_mem.1.le hb_mem.2.le hkK
    have hle1 : u k ≤ u K := hK_le k
    have hle2 : a * b ^ K + c ≤ a * b ^ k + c := by nlinarith
    linarith
  · rcases le_or_gt k Nc with hkNc | hNck
    · have hkS : k ∈ S := Finset.mem_Ioc.mpr ⟨hKk, hkNc⟩
      have hexp : ((k : ℝ) - K) * γ / d + 1 ≤ Real.exp (((k : ℝ) - K) * γ / d) :=
        Real.add_one_le_exp _
      have hd_mul : d * (((k : ℝ) - K) * γ / d + 1) ≤ d * Real.exp (((k : ℝ) - K) * γ / d) :=
        mul_le_mul_of_nonneg_left hexp hd_pos.le
      have hsimp : d * (((k : ℝ) - K) * γ / d + 1) + c = u K + ((k : ℝ) - K) * γ := by
        have hd_ne : d ≠ 0 := hd_pos.ne'
        field_simp [hd_ne]
        dsimp [d]
        ring
      rw [hab_eq k]
      linarith [hγ_bound k hkS]
    · have hpow_nonneg : 0 ≤ a * b ^ k := mul_nonneg ha_pos.le (pow_nonneg hb_mem.1.le k)
      linarith [htail k hNck.le]

/-- Corollary (`maincoro`): if `u ∈ LambdaSet` and `rStrictSet u` is nonempty, there exists a
constant useful pair `(h, β) ∈ gammaZeroCst u` (hence in `gammaEvDec u`) attaining `u (ksNat u)`
at `ksNat u`. -/
theorem exists_optimal_gammaEvDec {u : ℕ → ℝ} (hu : u ∈ LambdaSet)
    (hr : (rStrictSet u).Nonempty) :
    ∃ h β, (h, β) ∈ gammaZeroCst u ∧ IsUseful u h β ∧
      u (ksNat u) = (h (ksNat u))
        ⟨(β (ksNat u)).1 ^ ksNat u, unitOpen_pow_mem_Icc (β (ksNat u)) (ksNat u)⟩ := by
  obtain ⟨a, ha, b, hb, c, ⟨k, hk⟩, hub, heq⟩ := exists_useful_optimal_affine hu hr
  let g : OmegaUnit := OmegaUnit.affine ha c
  let γ : UnitOpen := ⟨b, hb⟩
  let h : ℕ → OmegaUnit := fun _ ↦ g
  let β : ℕ → UnitOpen := fun _ ↦ γ
  have hmem : (h, β) ∈ gammaSet u := by
    intro n
    simp only [h, β, g, γ, OmegaUnit.affine_apply]
    exact hub n
  refine ⟨h, β, ⟨hmem, g, γ, fun _ ↦ ⟨rfl, rfl⟩⟩, ⟨hmem, ⟨k, ?_⟩⟩, ?_⟩
  · simp [h, g, hk]
  · simp [h, β, g, γ, heq]

/-- Lemma (`simpleproperty`, 1): for `(h, β) ∈ gammaEvDec u`, the sequence `(β k).1 ^ k`
converges to `0` and is strictly decreasing from `monIndex h β`. -/
theorem pow_unitOpen_tendsto_zero_strictAnti {u : ℕ → ℝ} {h : ℕ → OmegaUnit}
    {β : ℕ → UnitOpen} (hdec : (h, β) ∈ gammaEvDec u) :
    Filter.Tendsto (fun k : ℕ ↦ (β k).1 ^ k) Filter.atTop (nhds 0) ∧
      ∀ ⦃m n : ℕ⦄, monIndex h β ≤ m → m < n → (β n).1 ^ n < (β m).1 ^ m := by
  set N := monIndex h β
  have hstep : ∀ n : ℕ, N ≤ n → (β (n + 1)).1 ^ (n + 1) < (β n).1 ^ n := by
    intro n hn
    have hβ_le : (β (n + 1)).1 ≤ (β n).1 := (antitone_from_monIndex hdec hn (Nat.le_succ n)).2
    have hlt1 : (β (n + 1)).1 ^ (n + 1) < (β (n + 1)).1 ^ n := by
      rw [pow_succ]
      exact mul_lt_of_lt_one_right (unitOpen_pow_pos (β (n + 1)) n) (β (n + 1)).2.2
    have hle2 : (β (n + 1)).1 ^ n ≤ (β n).1 ^ n :=
      pow_le_pow_left₀ (β (n + 1)).2.1.le hβ_le n
    exact hlt1.trans_le hle2
  have hstrict : ∀ ⦃m n : ℕ⦄, N ≤ m → m < n → (β n).1 ^ n < (β m).1 ^ m := by
    intro m n hm hmn
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hmn
    rw [hk]
    clear hk hmn n
    induction k with
    | zero => exact hstep m hm
    | succ k ih =>
      have hk1 : (β (m + k + 1 + 1)).1 ^ (m + k + 1 + 1) < (β (m + k + 1)).1 ^ (m + k + 1) :=
        hstep (m + k + 1) (hm.trans (by omega))
      exact hk1.trans ih
  have htend_N : Filter.Tendsto (fun k : ℕ ↦ (β N).1 ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (β N).2.1.le (β N).2.2
  have htend : Filter.Tendsto (fun k : ℕ ↦ (β k).1 ^ k) Filter.atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun k ↦ (unitOpen_pow_pos (β k) k).le) ?_ htend_N
    rw [Filter.eventually_atTop]
    refine ⟨N, fun k hk ↦ ?_⟩
    exact pow_le_pow_left₀ (β k).2.1.le (antitone_from_monIndex hdec le_rfl hk).2 k
  exact ⟨htend, hstrict⟩

/-- Helper for `simpleproperty` (2) assuming `(h, β) ∈ gammaEvDec u`. -/
theorem seqLimsup_le_atZero_of_evDec {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hdec : (h, β) ∈ gammaEvDec u) {n : ℕ} (hn : monIndex h β ≤ n) :
    seqLimsup u ≤ ((h n).atZero : EReal) := by
  have htend : Filter.Tendsto (fun k : ℕ ↦ (β k).1 ^ k) Filter.atTop (nhds 0) :=
    (pow_unitOpen_tendsto_zero_strictAnti hdec).1
  let x : ℕ → Set.Icc (0 : ℝ) 1 := fun k ↦ ⟨(β k).1 ^ k, unitOpen_pow_mem_Icc (β k) k⟩
  have hx_tend : Filter.Tendsto x Filter.atTop (nhds ⟨0, left_mem_Icc.mpr zero_le_one⟩) :=
    tendsto_subtype_rng.mpr htend
  have hfn_tend : Filter.Tendsto (fun k ↦ (h n) (x k)) Filter.atTop (nhds (h n).atZero) := by
    rw [OmegaUnit.atZero_def]
    exact ((h n).continuous.continuousAt.tendsto).comp hx_tend
  have hbound : ∀ ε > (0 : ℝ), seqLimsup u ≤ (((h n).atZero + ε : ℝ) : EReal) := by
    intro ε hε
    have hev_fn : ∀ᶠ k : ℕ in Filter.atTop, (h n) (x k) < (h n).atZero + ε :=
      hfn_tend.eventually (Iio_mem_nhds (by linarith))
    have hev_hle : ∀ᶠ k : ℕ in Filter.atTop, u k ≤ (h n) (x k) := by
      rw [Filter.eventually_atTop]
      exact ⟨n, fun k hk ↦ (hdec.1 k).trans ((antitone_from_monIndex hdec hn hk).1 (x k))⟩
    have hev_u : ∀ᶠ k : ℕ in Filter.atTop,
        (u k : EReal) ≤ (((h n).atZero + ε : ℝ) : EReal) :=
      (hev_hle.and hev_fn).mono fun k ⟨hle, hlt⟩ ↦ EReal.coe_le_coe_iff.mpr (hle.trans hlt.le)
    rw [seqLimsup_def]
    exact Filter.limsup_le_of_le (by isBoundedDefault) hev_u
  by_cases hbot : seqLimsup u = ⊥
  · rw [hbot]
    exact bot_le
  · have hntop : seqLimsup u ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (hbound 1 one_pos) (EReal.coe_lt_top _))
    have hcoe : seqLimsup u = ((seqLimsup u).toReal : EReal) :=
      (EReal.coe_toReal hntop hbot).symm
    rw [hcoe, EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hε' := hbound ε hε
    rwa [hcoe, EReal.coe_le_coe_iff] at hε'

/-- Lemma (`simpleproperty`, 2): for a usefully decreasing pair `(h, β)` and `n ≥ monIndex h β`,
`seqLimsup u ≤ (h n).atZero`. -/
theorem seqLimsup_le_atZero_of_usefullyDec {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (huse : IsUsefullyDec u h β) {n : ℕ} (hn : monIndex h β ≤ n) :
    seqLimsup u ≤ ((h n).atZero : EReal) :=
  seqLimsup_le_atZero_of_evDec huse.1 hn

/-- Theorem (`mainthmon`): for `u ∈ LambdaSet`, `rStrictSet u` is nonempty iff there exists a
usefully decreasing pair `(h, β)`. -/
theorem rStrictSet_nonempty_iff_exists_usefullyDec {u : ℕ → ℝ} (hu : u ∈ LambdaSet) :
    (rStrictSet u).Nonempty ↔ ∃ h β, IsUsefullyDec u h β := by
  constructor
  · intro hr
    obtain ⟨h, β, hcst, huse, _⟩ := exists_optimal_gammaEvDec hu hr
    exact ⟨h, β, isUsefullyDec_of_zeroDec (gammaZeroCst_subset_gammaZeroDec u hcst) huse⟩
  · rintro ⟨h, β, huse⟩
    obtain ⟨n, hn_res, hn_mon⟩ := huse.2
    have hlim := seqLimsup_le_atZero_of_usefullyDec huse hn_mon
    exact ⟨n, lt_of_le_of_lt hlim (EReal.coe_lt_coe_iff.mpr hn_res)⟩

/-- Lemma (`existence`, repaired with `α k atZero = 0`): given an optimal-affine bound
`u k ≤ a * b ^ k + c`, sequences `γ` in `(c, seqSupReal u)`, `β` in `[b, 1)`, and `α` decreasing
in `Ω([0, 1])` with `(α k).atZero = 0` and `(α k) x / x ≥ a` for `0 < x`, the sequence
`h k := (α k).addConst (γ k)` gives a useful decreasing pair `(h, β) ∈ gammaZeroDec u`. -/
theorem useful_zeroDec_of_affine {u : ℕ → ℝ} (hu : u ∈ LambdaSet)
    (hr : (rStrictSet u).Nonempty) {a : ℝ} (ha : 0 < a) {b : ℝ} (hb : b ∈ Set.Ioo (0 : ℝ) 1)
    {c : ℝ} (hub : ∀ k, u k ≤ a * b ^ k + c)
    {γ : ℕ → ℝ} (hγ_dec : Antitone γ) (hγ_mem : ∀ k, γ k ∈ Set.Ioo c (seqSupReal u))
    {β : ℕ → UnitOpen} (hβ_dec : Antitone β) (hβ_ge : ∀ k, b ≤ (β k).1)
    {α : ℕ → OmegaUnit} (hα_dec : Antitone α) (hα_zero : ∀ k, (α k).atZero = 0)
    (hα_lb : ∀ k, ∀ x : Set.Icc (0 : ℝ) 1, 0 < x.1 → a ≤ (α k) x / x.1) :
    let h : ℕ → OmegaUnit := fun k ↦ (α k).addConst (γ k)
    (h, β) ∈ gammaZeroDec u ∧ IsUseful u h β := by
  intro h
  have hmem : (h, β) ∈ gammaSet u := by
    intro k
    have hx_pos : 0 < (β k).1 ^ k := unitOpen_pow_pos (β k) k
    have hx_lb : a ≤ (α k) ⟨(β k).1 ^ k, unitOpen_pow_mem_Icc (β k) k⟩ / (β k).1 ^ k :=
      hα_lb k ⟨(β k).1 ^ k, unitOpen_pow_mem_Icc (β k) k⟩ hx_pos
    have hα_pow : a * (β k).1 ^ k ≤ (α k) ⟨(β k).1 ^ k, unitOpen_pow_mem_Icc (β k) k⟩ :=
      (le_div_iff₀ hx_pos).mp hx_lb
    have hpow_ge : b ^ k ≤ (β k).1 ^ k := pow_le_pow_left₀ hb.1.le (hβ_ge k) k
    have hab_le : a * b ^ k ≤ a * (β k).1 ^ k := mul_le_mul_of_nonneg_left hpow_ge ha.le
    have hγ_gt : c < γ k := (hγ_mem k).1
    have hval : (h k) ⟨(β k).1 ^ k, unitOpen_pow_mem_Icc (β k) k⟩ =
        (α k) ⟨(β k).1 ^ k, unitOpen_pow_mem_Icc (β k) k⟩ + γ k := rfl
    rw [hval]
    linarith [hub k]
  have hdec : ∀ n : ℕ, h (n + 1) ≤ h n ∧ β (n + 1) ≤ β n := by
    intro n
    refine ⟨fun x ↦ ?_, hβ_dec (Nat.le_succ n)⟩
    exact add_le_add (hα_dec (Nat.le_succ n) x) (hγ_dec (Nat.le_succ n))
  have hdelta : (deltaStrictSet u).Nonempty :=
    (deltaStrictSet_nonempty_iff_rStrictSet_nonempty hu).mpr hr
  obtain ⟨hK_arg, _, _, _⟩ := ksInf_eq_greatest_argmaxSet hu hdelta
  have hK_eq : u (ksNat u) = seqSupReal u := by
    have hE : (u (ksNat u) : EReal) = (seqSupReal u : EReal) :=
      (mem_argmaxSet_iff.mp hK_arg).trans (coe_seqSupReal hu).symm
    exact EReal.coe_eq_coe_iff.mp hE
  have hK_res : ksNat u ∈ resSet u h := by
    rw [mem_resSet_iff]
    have h0 : (h (ksNat u)).atZero = γ (ksNat u) := by
      simp [h, hα_zero]
    rw [h0, hK_eq]
    exact (hγ_mem (ksNat u)).2
  exact ⟨⟨hmem, hdec⟩, ⟨hmem, ⟨ksNat u, hK_res⟩⟩⟩

/-- Proposition (`monfun`, repaired with `α k x = x / (k + 1) + a * x`): when `u ∈ LambdaSet` and
`rStrictSet u` is nonempty, there exists a useful decreasing pair `(h, β) ∈ gammaZeroDec u`
where neither `h` nor `β` is a constant sequence. -/
theorem exists_nonconstant_useful_zeroDec {u : ℕ → ℝ} (hu : u ∈ LambdaSet)
    (hr : (rStrictSet u).Nonempty) :
    ∃ h β, IsUseful u h β ∧ (h, β) ∈ gammaZeroDec u ∧
      ¬ (∃ g, ∀ k, h k = g) ∧ ¬ (∃ γ, ∀ k, β k = γ) := by
  obtain ⟨a, ha, b, hb, c, ⟨k0, hk0⟩, hub, _⟩ := exists_useful_optimal_affine hu hr
  have hc_lt_sup : c < seqSupReal u := hk0.trans_le (le_seqSupReal hu k0)
  let γ : ℕ → ℝ := fun k ↦ min (c + 1 / ((k : ℝ) + 1)) ((seqSupReal u + c) / 2)
  have hγ_dec : Antitone γ := by
    intro m n hmn
    refine min_le_min ?_ le_rfl
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hmn1 : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hmn
    exact add_le_add_right (one_div_le_one_div_of_le hm1 hmn1) c
  have hγ_mem : ∀ k, γ k ∈ Set.Ioo c (seqSupReal u) := by
    intro k
    have hk1 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact ⟨lt_min (by linarith) (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
  have hβ_mem : ∀ k : ℕ, min (b + 1 / ((k : ℝ) + 1)) ((b + 1) / 2) ∈ Set.Ioo (0 : ℝ) 1 := by
    intro k
    have hk1 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact ⟨lt_min (by linarith [hb.1]) (by linarith [hb.1, hb.2]),
      (min_le_right _ _).trans_lt (by linarith [hb.2])⟩
  let β : ℕ → UnitOpen := fun k ↦ ⟨min (b + 1 / ((k : ℝ) + 1)) ((b + 1) / 2), hβ_mem k⟩
  have hβ_dec : Antitone β := by
    intro m n hmn
    change (β n).1 ≤ (β m).1
    refine min_le_min ?_ le_rfl
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hmn1 : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hmn
    exact add_le_add_right (one_div_le_one_div_of_le hm1 hmn1) b
  have hβ_ge : ∀ k, b ≤ (β k).1 := by
    intro k
    have hk1 : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
    exact le_min (by linarith) (by linarith [hb.2])
  have hslope_pos : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) + a := fun k ↦ by positivity
  let α : ℕ → OmegaUnit := fun k ↦ OmegaUnit.affine (hslope_pos k) 0
  have hα_dec : Antitone α := by
    intro m n hmn x
    simp only [α, OmegaUnit.affine_apply, add_zero]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hmn1 : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hmn
    have hinv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := one_div_le_one_div_of_le hm1 hmn1
    exact mul_le_mul_of_nonneg_right (add_le_add_left hinv a) x.2.1
  have hα_zero : ∀ k, (α k).atZero = 0 := fun k ↦ by simp [α]
  have hα_lb : ∀ k, ∀ x : Set.Icc (0 : ℝ) 1, 0 < x.1 → a ≤ (α k) x / x.1 := by
    intro k x hx
    simp only [α, OmegaUnit.affine_apply, add_zero]
    have hx_ne : x.1 ≠ 0 := hx.ne'
    rw [mul_div_cancel_right₀ _ hx_ne]
    linarith [show (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) by positivity]
  obtain ⟨hzero, huse⟩ := useful_zeroDec_of_affine hu hr ha hb hub hγ_dec hγ_mem hβ_dec hβ_ge
    hα_dec hα_zero hα_lb
  let h : ℕ → OmegaUnit := fun k ↦ (α k).addConst (γ k)
  refine ⟨h, β, huse, hzero, ?_, ?_⟩
  · rintro ⟨g, hg⟩
    have h01 : h 0 = h 1 := (hg 0).trans (hg 1).symm
    have hdiff := congrArg (fun f : OmegaUnit ↦ f.atOne - f.atZero) h01
    simp [h, α] at hdiff
  · rintro ⟨γ0, hγ0⟩
    have hgap : 0 < (1 - b) / 2 := by linarith [hb.2]
    obtain ⟨K, hKlt⟩ := exists_nat_one_div_lt hgap
    have hKeq : (β K).1 = b + 1 / ((K : ℝ) + 1) := by
      dsimp [β]
      exact min_eq_left (by linarith)
    have hK1lt : 1 / (((K + 1 : ℕ) : ℝ) + 1) < (1 - b) / 2 := by
      have h1 : (1 : ℝ) / (((K + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        norm_cast
        omega
      exact h1.trans_lt hKlt
    have hK1eq : (β (K + 1)).1 = b + 1 / (((K + 1 : ℕ) : ℝ) + 1) := by
      dsimp [β]
      exact min_eq_left (by linarith)
    have hneq : (β K).1 = (β (K + 1)).1 :=
      congrArg Subtype.val ((hγ0 K).trans (hγ0 (K + 1)).symm)
    rw [hKeq, hK1eq] at hneq
    have hinv_eq : (1 : ℝ) / ((K : ℝ) + 1) = 1 / (((K + 1 : ℕ) : ℝ) + 1) := by linarith
    have hlt : (1 : ℝ) / (((K + 1 : ℕ) : ℝ) + 1) < 1 / ((K : ℝ) + 1) := by
      apply one_div_lt_one_div_of_lt (by positivity)
      norm_cast
      omega
    exact (hinv_eq ▸ hlt).false

/-! ### Lattice, upward-closure, and monotonicity properties (Subsection 3.3.1) -/

/-- Sequence-level pointwise infimum `h̲_I` of a finite nonempty family in `Ω([0, 1]) ^ ℕ`. -/
def infFamilySeq {ι : Type*} [Fintype ι] [Nonempty ι] (h : ι → ℕ → OmegaUnit) :
    ℕ → OmegaUnit :=
  fun k ↦ infFamily fun i ↦ h i k

/-- Evaluation of `infFamilySeq`. -/
@[simp, grind =]
theorem infFamilySeq_apply {ι : Type*} [Fintype ι] [Nonempty ι] (h : ι → ℕ → OmegaUnit)
    (k : ℕ) : infFamilySeq h k = infFamily fun i ↦ h i k :=
  rfl

/-- Sequence-level pointwise supremum `h̅_I` of a finite nonempty family in `Ω([0, 1]) ^ ℕ`. -/
def supFamilySeq {ι : Type*} [Fintype ι] [Nonempty ι] (h : ι → ℕ → OmegaUnit) :
    ℕ → OmegaUnit :=
  fun k ↦ supFamily fun i ↦ h i k

/-- Evaluation of `supFamilySeq`. -/
@[simp, grind =]
theorem supFamilySeq_apply {ι : Type*} [Fintype ι] [Nonempty ι] (h : ι → ℕ → OmegaUnit)
    (k : ℕ) : supFamilySeq h k = supFamily fun i ↦ h i k :=
  rfl

/-- Sequence-level pointwise infimum `β̲_I` of a finite nonempty family in `UnitOpen ^ ℕ`. -/
def infFamilyUnitOpen {ι : Type*} [Fintype ι] [Nonempty ι] (β : ι → ℕ → UnitOpen) :
    ℕ → UnitOpen :=
  fun k ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ β i k

/-- Evaluation of `infFamilyUnitOpen`. -/
@[simp, grind =]
theorem infFamilyUnitOpen_apply {ι : Type*} [Fintype ι] [Nonempty ι] (β : ι → ℕ → UnitOpen)
    (k : ℕ) : infFamilyUnitOpen β k = Finset.univ.inf' Finset.univ_nonempty fun i ↦ β i k :=
  rfl

/-- Sequence-level pointwise supremum `β̅_I` of a finite nonempty family in `UnitOpen ^ ℕ`. -/
def supFamilyUnitOpen {ι : Type*} [Fintype ι] [Nonempty ι] (β : ι → ℕ → UnitOpen) :
    ℕ → UnitOpen :=
  fun k ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ β i k

/-- Evaluation of `supFamilyUnitOpen`. -/
@[simp, grind =]
theorem supFamilyUnitOpen_apply {ι : Type*} [Fintype ι] [Nonempty ι] (β : ι → ℕ → UnitOpen)
    (k : ℕ) : supFamilyUnitOpen β k = Finset.univ.sup' Finset.univ_nonempty fun i ↦ β i k :=
  rfl

/-- Order-preservation of `gammaSSet u` in the functional argument `h`. -/
theorem gammaSSet_subset_of_le {u : ℕ → ℝ} {g h : ℕ → OmegaUnit} (hgh : g ≤ h) :
    gammaSSet u g ⊆ gammaSSet u h := by
  intro β hβ k
  exact (hβ k).trans (hgh k _)

/-- Lemma (`factlattice`, 1): `gammaFSet u` is upward closed and `h ↦ gammaSSet u h` is
order-preserving. -/
theorem gammaFSet_upward_closed {u : ℕ → ℝ} {g h : ℕ → OmegaUnit}
    (hg : g ∈ gammaFSet u) (hgh : g ≤ h) :
    h ∈ gammaFSet u ∧ gammaSSet u g ⊆ gammaSSet u h := by
  obtain ⟨β, hβ⟩ := hg
  have hsub := gammaSSet_subset_of_le (u := u) hgh
  exact ⟨⟨β, hsub hβ⟩, hsub⟩

/-- Lemma (`factlattice`, 2): `gammaSSet u h` is upward closed in `β`. -/
theorem gammaSSet_upward_closed {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β β' : ℕ → UnitOpen}
    (hβ : β ∈ gammaSSet u h) (hbb' : β ≤ β') : β' ∈ gammaSSet u h := by
  intro k
  have hpow : (⟨(β k).1 ^ k, unitOpen_pow_mem_Icc (β k) k⟩ : Set.Icc (0 : ℝ) 1) ≤
      ⟨(β' k).1 ^ k, unitOpen_pow_mem_Icc (β' k) k⟩ :=
    Subtype.mk_le_mk.mpr (pow_le_pow_left₀ (β k).2.1.le (hbb' k) k)
  exact (hβ k).trans ((h k).strictMono.monotone hpow)

/-- Proposition (`secfunprop`, 1): for a finite nonempty family `(h i, β i) ∈ gammaSet u`, the
pointwise supremum `supFamilyUnitOpen β` lies in `⋂ i, gammaSSet u (h i)`. -/
theorem supFamily_unitOpen_mem_inter_gammaSSet {ι : Type*} [Fintype ι] [Nonempty ι]
    {u : ℕ → ℝ} {h : ι → ℕ → OmegaUnit} {β : ι → ℕ → UnitOpen}
    (hmem : ∀ i, (h i, β i) ∈ gammaSet u) :
    supFamilyUnitOpen β ∈ ⋂ i, gammaSSet u (h i) := by
  rw [Set.mem_iInter]
  intro i
  refine gammaSSet_upward_closed (hmem i) fun k ↦ ?_
  exact Finset.le_sup' (fun j ↦ β j k) (Finset.mem_univ i)

/-- Proposition (`secfunprop`, 2b): `gammaSSet u (infFamilySeq h) = ⋂ i, gammaSSet u (h i)`. -/
theorem gammaSSet_infFamily_seq_eq_iInter {ι : Type*} [Fintype ι] [Nonempty ι]
    (u : ℕ → ℝ) (h : ι → ℕ → OmegaUnit) :
    gammaSSet u (infFamilySeq h) = ⋂ i, gammaSSet u (h i) := by
  ext β
  simp only [mem_gammaSSet_iff, mem_gammaSet_iff, Set.mem_iInter, infFamilySeq_apply,
    infFamily_apply]
  constructor
  · intro hinf i k
    exact (hinf k).trans (Finset.inf'_le (fun j ↦ (h j k) _) (Finset.mem_univ i))
  · intro hall k
    exact Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ hall i k

/-- Inclusion into `gammaSSet u (supFamilySeq h)` from the intersection. -/
theorem iInter_gammaSSet_subset_supFamilySeq {ι : Type*} [Fintype ι] [Nonempty ι]
    (u : ℕ → ℝ) (h : ι → ℕ → OmegaUnit) :
    (⋂ i, gammaSSet u (h i)) ⊆ gammaSSet u (supFamilySeq h) := by
  intro β hβ
  have i0 : ι := Classical.arbitrary ι
  have hle : h i0 ≤ supFamilySeq h := fun k ↦ le_supFamily (fun j ↦ h j k) i0
  exact gammaSSet_subset_of_le hle (Set.mem_iInter.mp hβ i0)

/-- Proposition (`secfunprop`, 2a): if `∀ i, h i ∈ gammaFSet u`, then `infFamilySeq h ∈ gammaFSet u`
and `supFamilySeq h ∈ gammaFSet u`. -/
theorem infFamily_seq_mem_gammaFSet {ι : Type*} [Fintype ι] [Nonempty ι]
    {u : ℕ → ℝ} {h : ι → ℕ → OmegaUnit} (hh : ∀ i, h i ∈ gammaFSet u) :
    infFamilySeq h ∈ gammaFSet u ∧ supFamilySeq h ∈ gammaFSet u := by
  choose β hβ using hh
  have hsup_β := supFamily_unitOpen_mem_inter_gammaSSet hβ
  have hinf_mem : supFamilyUnitOpen β ∈ gammaSSet u (infFamilySeq h) := by
    rw [gammaSSet_infFamily_seq_eq_iInter]
    exact hsup_β
  have hsup_mem : supFamilyUnitOpen β ∈ gammaSSet u (supFamilySeq h) :=
    iInter_gammaSSet_subset_supFamilySeq u h hsup_β
  exact ⟨⟨supFamilyUnitOpen β, hinf_mem⟩, ⟨supFamilyUnitOpen β, hsup_mem⟩⟩

/-- Proposition (`secfunprop`, 2c): for a finite nonempty family in `gammaFEvDec u`,
`infFamilySeq h ∈ gammaFEvDec u` with `monFIndex (infFamilySeq h) ≤ max_i monFIndex (h i)`. -/
theorem monFIndex_infFamily_seq_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {u : ℕ → ℝ} {h : ι → ℕ → OmegaUnit} (hh : ∀ i, h i ∈ gammaFEvDec u) :
    infFamilySeq h ∈ gammaFEvDec u ∧
      monFIndex (infFamilySeq h) ≤
        Finset.univ.sup' Finset.univ_nonempty fun i ↦ monFIndex (h i) := by
  set M := Finset.univ.sup' Finset.univ_nonempty fun i ↦ monFIndex (h i)
  have hgamma : infFamilySeq h ∈ gammaFSet u :=
    (infFamily_seq_mem_gammaFSet fun i ↦ (hh i).1).1
  have hdec : ∀ n ≥ M, infFamilySeq h (n + 1) ≤ infFamilySeq h n := by
    intro n hn x
    simp only [infFamilySeq_apply, infFamily_apply]
    refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
    have hmi : monFIndex (h i) ≤ n :=
      (Finset.le_sup' (fun j ↦ monFIndex (h j)) (Finset.mem_univ i)).trans hn
    have hstep := antitone_from_monFIndex (hh i) hmi (Nat.le_succ n)
    exact (Finset.inf'_le (fun j ↦ h j (n + 1) x) (Finset.mem_univ i)).trans (hstep x)
  exact ⟨⟨hgamma, M, hdec⟩, monFIndex_le hdec⟩

/-- Proposition (`secfunprop`, 2d): for a finite nonempty family in `gammaFEvDec u`,
`supFamilySeq h ∈ gammaFEvDec u` with `monFIndex (supFamilySeq h) ≤ max_i monFIndex (h i)`. -/
theorem monFIndex_supFamily_seq_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {u : ℕ → ℝ} {h : ι → ℕ → OmegaUnit} (hh : ∀ i, h i ∈ gammaFEvDec u) :
    supFamilySeq h ∈ gammaFEvDec u ∧
      monFIndex (supFamilySeq h) ≤
        Finset.univ.sup' Finset.univ_nonempty fun i ↦ monFIndex (h i) := by
  set M := Finset.univ.sup' Finset.univ_nonempty fun i ↦ monFIndex (h i)
  have hgamma : supFamilySeq h ∈ gammaFSet u :=
    (infFamily_seq_mem_gammaFSet fun i ↦ (hh i).1).2
  have hdec : ∀ n ≥ M, supFamilySeq h (n + 1) ≤ supFamilySeq h n := by
    intro n hn x
    simp only [supFamilySeq_apply, supFamily_apply]
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    have hmi : monFIndex (h i) ≤ n :=
      (Finset.le_sup' (fun j ↦ monFIndex (h j)) (Finset.mem_univ i)).trans hn
    have hstep := antitone_from_monFIndex (hh i) hmi (Nat.le_succ n)
    exact (hstep x).trans (Finset.le_sup' (fun j ↦ h j n x) (Finset.mem_univ i))
  exact ⟨⟨hgamma, M, hdec⟩, monFIndex_le hdec⟩

/-- The pointwise infimum `infFamilyUnitOpen β` remains in `gammaSSet u h`. -/
theorem infFamily_unitOpen_mem_gammaSSet {ι : Type*} [Fintype ι] [Nonempty ι]
    {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ι → ℕ → UnitOpen}
    (hβ : ∀ i, β i ∈ gammaSSet u h) : infFamilyUnitOpen β ∈ gammaSSet u h := by
  intro k
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i ↦ β i k
  have hsub : (⟨(infFamilyUnitOpen β k).1 ^ k,
      unitOpen_pow_mem_Icc (infFamilyUnitOpen β k) k⟩ : Set.Icc (0 : ℝ) 1) =
      ⟨(β j k).1 ^ k, unitOpen_pow_mem_Icc (β j k) k⟩ :=
    Subtype.ext (congrArg (fun b : UnitOpen ↦ (b.1 : ℝ) ^ k) hj)
  dsimp only [mem_gammaSSet_iff, mem_gammaSet_iff]
  rw [hsub]
  exact hβ j k

/-- Proposition (`simplefactFu`, 1): `fuFun` is monotone in `β`, so evaluating at
`infFamilyUnitOpen β` yields at most the minimum over `i`. -/
theorem fuFun_infFamily_unitOpen_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {k : ℕ} (hk : k ∈ resSet u h)
    {β : ι → ℕ → UnitOpen} (hβ : ∀ i, β i ∈ gammaSSet u h) :
    fuFun u k h (infFamilyUnitOpen β) ≤
      Finset.univ.inf' Finset.univ_nonempty fun i ↦ fuFun u k h (β i) := by
  have hinf_mem : infFamilyUnitOpen β ∈ gammaSSet u h := infFamily_unitOpen_mem_gammaSSet hβ
  refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
  rw [fuFun_of_mem hinf_mem hk, fuFun_of_mem (hβ i) hk, EReal.coe_le_coe_iff]
  have h1 : u k ≤ (h k).atOne := le_atOne_of_mem_gammaFSet ⟨β i, hβ i⟩ k
  have hpos : 0 < (h k).invFun (u k) := (h k).invFun_pos_of_gt hk h1
  have hle_pow : (h k).invFun (u k) ≤ (infFamilyUnitOpen β k).1 ^ k :=
    ((h k).invFun_le_iff_le ⟨hk.le, h1⟩).mpr (hinf_mem k)
  have hle1 : (h k).invFun (u k) ≤ 1 := hle_pow.trans (unitOpen_pow_mem_Icc _ k).2
  have hnum_nonpos : Real.log ((h k).invFun (u k)) ≤ 0 := Real.log_nonpos hpos.le hle1
  have hβ_le : (infFamilyUnitOpen β k).1 ≤ (β i k).1 :=
    Finset.inf'_le (fun j ↦ β j k) (Finset.mem_univ i)
  have hlog_le : Real.log (infFamilyUnitOpen β k).1 ≤ Real.log (β i k).1 :=
    Real.log_le_log (infFamilyUnitOpen β k).2.1 hβ_le
  have hden_i : Real.log (β i k).1 < 0 := Real.log_neg (β i k).2.1 (β i k).2.2
  have hneg_num : 0 ≤ -Real.log ((h k).invFun (u k)) := neg_nonneg.mpr hnum_nonpos
  have hneg_den_i : 0 < -Real.log (β i k).1 := neg_pos.mpr hden_i
  have hneg_den_le : -Real.log (β i k).1 ≤ -Real.log (infFamilyUnitOpen β k).1 :=
    neg_le_neg hlog_le
  have hdiv := div_le_div_of_nonneg_left hneg_num hneg_den_i hneg_den_le
  simpa [neg_div_neg_eq] using hdiv

/-- Corollary (`coroinc`): `fuFun` is monotone in `h` (`g ≤ h`). -/
theorem fuFun_le_of_le {u : ℕ → ℝ} {g h : ℕ → OmegaUnit} (hgh : g ≤ h)
    {k : ℕ} (hk : k ∈ resSet u g) {β : ℕ → UnitOpen} (hβ : β ∈ gammaSSet u g) :
    fuFun u k g β ≤ fuFun u k h β := by
  have hβh : β ∈ gammaSSet u h := gammaSSet_subset_of_le hgh hβ
  by_cases hkh : k ∈ resSet u h
  · rw [fuFun_of_mem hβ hk, fuFun_of_mem hβh hkh, EReal.coe_le_coe_iff]
    have hg1 : u k ≤ (g k).atOne := le_atOne_of_mem_gammaFSet ⟨β, hβ⟩ k
    have hh1 : u k ≤ (h k).atOne := le_atOne_of_mem_gammaFSet ⟨β, hβh⟩ k
    have hypair : u k ∈ imfPair (g k) (h k) := ⟨⟨hk.le, hg1⟩, ⟨hkh.le, hh1⟩⟩
    have hinv_le : (h k).invFun (u k) ≤ (g k).invFun (u k) :=
      (le_iff_invFun_le_of_imfPair_nonempty ⟨u k, hypair⟩).mp (hgh k) (u k) hypair
    have hpos : 0 < (h k).invFun (u k) := (h k).invFun_pos_of_gt hkh hh1
    have hlog_le : Real.log ((h k).invFun (u k)) ≤ Real.log ((g k).invFun (u k)) :=
      Real.log_le_log hpos hinv_le
    have hden_neg : Real.log (β k).1 < 0 := Real.log_neg (β k).2.1 (β k).2.2
    have hneg_le : -Real.log ((g k).invFun (u k)) ≤ -Real.log ((h k).invFun (u k)) :=
      neg_le_neg hlog_le
    have hdiv := div_le_div_of_nonneg_right hneg_le (neg_pos.mpr hden_neg).le
    simpa [neg_div_neg_eq] using hdiv
  · have hnot : ¬ ((h, β) ∈ gammaSet u ∧ k ∈ resSet u h) := fun hc ↦ hkh hc.2
    rw [fuFun_of_not_mem hnot]
    exact le_top

/-- Proposition (`simplefactFu`, 2): `fuFun` evaluated at `infFamilySeq h` is at most the
minimum of `fuFun u k (h i) β` over `i`. -/
theorem fuFun_infFamily_seq_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {u : ℕ → ℝ} {h : ι → ℕ → OmegaUnit} {k : ℕ} (hk : ∃ i, k ∈ resSet u (h i))
    {β : ℕ → UnitOpen} (hβ : β ∈ gammaSSet u (infFamilySeq h)) :
    fuFun u k (infFamilySeq h) β ≤
      Finset.univ.inf' Finset.univ_nonempty fun i ↦ fuFun u k (h i) β := by
  obtain ⟨j, hj⟩ := hk
  have hle_j : infFamilySeq h k ≤ h j k := infFamily_le (fun l ↦ h l k) j
  have hk_inf : k ∈ resSet u (infFamilySeq h) :=
    (OmegaUnit.atZero_le_of_le hle_j).trans_lt hj
  refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
  have hle_i : infFamilySeq h ≤ h i := fun m ↦ infFamily_le (fun l ↦ h l m) i
  exact fuFun_le_of_le hle_i hk_inf hβ

end

end Papers.arxiv_2506_18409
