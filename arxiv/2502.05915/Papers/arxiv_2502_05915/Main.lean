module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rikuya Hamai, Hiroto Fujimaru, Shunsuke
   Inenaga, "Constant sensitivity on the CDAWGs", arXiv:2502.05915,
   https://arxiv.org/abs/2502.05915. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.EditDistance.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2502_05915.SectionFour
public import Papers.arxiv_2502_05915.SectionFive
public import Papers.arxiv_2502_05915.SectionSix
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Main Theorem: Constant Multiplicative Sensitivity of CDAWGs

This module assembles Sections 4–6 of Rikuya Hamai, Hiroto Fujimaru, and Shunsuke Inenaga,
*Constant sensitivity on the CDAWGs* (`arXiv:2502.05915`, `main.tex`), establishing
Theorem~\ref{theo:CDAWG_sensitivity}.

## Main definitions

* `editBall`: $\mathcal{K}(T, \ell) = \{S \mid \mathsf{ed}(S, T) = \ell\}$, using
  `Cslib.Algorithms.Lean.EditDistance.editDist Costs.unit`.
* `msIns`, `msDel`, `msSub`: worst-case multiplicative sensitivities
  $\mathsf{MS}_{\mathrm{Ins}}(\mathsf{e}, n)$, $\mathsf{MS}_{\mathrm{Del}}(\mathsf{e}, n)$, and
  $\mathsf{MS}_{\mathrm{Sub}}(\mathsf{e}, n)$ of CDAWG size.
* `minCdawgSize`: $\min_{T \in \Sigma^n} \mathsf{e}(T)$.

## Main results

* `cdawgSize_tgt_le`: $\mathsf{e}(T') \le 8\mathsf{e}(T) + 4$ for every single-character edit.
* `cdawgSize_le_of_editDist_eq_one`: $\mathsf{e}(T') \le 8\mathsf{e}(T) + 4$ whenever
  $\mathsf{ed}(T', T) = 1$.
* `theorem_cdawg_sensitivity_pointwise`: for every nonempty string $T$ and
  $T' \in \mathcal{K}(T, 1)$,
  $\mathsf{e}(T') / \mathsf{e}(T) \le (8\mathsf{e}(T) + 4) / \mathsf{e}(T)$.
* `theorem_cdawg_sensitivity`: worst-case bounds on $\mathsf{MS}_{\mathrm{Ins}}(\mathsf{e}, n)$,
  $\mathsf{MS}_{\mathrm{Del}}(\mathsf{e}, n)$, and $\mathsf{MS}_{\mathrm{Sub}}(\mathsf{e}, n)$
  in terms of `minCdawgSize` (and the unconditional constant bound `12`), corresponding to
  Theorem~\ref{theo:CDAWG_sensitivity}.
-/

public section

namespace Papers.arxiv_2502_05915

open Cslib.Algorithms.Lean.EditDistance

section EditBall

variable {α : Type*} [DecidableEq α]

/-! ### Edit ball and multiplicative sensitivity definitions (Section 2) -/

/-- $\mathcal{K}(T, \ell) = \{S \mid \mathsf{ed}(S, T) = \ell\}$, where $\mathsf{ed}$ is unit-cost
Levenshtein edit distance (`Cslib.Algorithms.Lean.EditDistance.editDist Costs.unit`). -/
def editBall (T : List α) (ℓ : ℕ) : Set (List α) :=
  {S | editDist Costs.unit S T = ℓ}

/-- Membership characterization for `editBall`. -/
theorem mem_editBall {T S : List α} {ℓ : ℕ} :
    S ∈ editBall T ℓ ↔ editDist Costs.unit S T = ℓ := Iff.rfl

/-- Unit-cost edit distance `1` is symmetric. -/
theorem editDist_unit_eq_one_comm {T T' : List α} :
    editDist Costs.unit T' T = 1 ↔ editDist Costs.unit T T' = 1 := by
  rw [editDist_unit_eq_one_iff, editDist_unit_eq_one_iff]
  constructor
  · rintro ⟨E, hsrc, htgt⟩
    exact ⟨E.symm, by rw [E.symm_src, htgt], by rw [E.symm_tgt, hsrc]⟩
  · rintro ⟨E, hsrc, htgt⟩
    exact ⟨E.symm, by rw [E.symm_src, htgt], by rw [E.symm_tgt, hsrc]⟩

end EditBall

/-- Worst-case multiplicative sensitivity $\mathsf{MS}_{\mathrm{Ins}}(\mathsf{e}, n)$ of CDAWG
size under single-character insertion. -/
noncomputable def msIns (α : Type*) [DecidableEq α] (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ T T' : List α, T.length = n ∧ T' ∈ editBall T 1 ∧ T'.length = n + 1 ∧
    r = (cdawgSize T' : ℝ) / (cdawgSize T : ℝ)}

/-- Worst-case multiplicative sensitivity $\mathsf{MS}_{\mathrm{Del}}(\mathsf{e}, n)$ of CDAWG
size under single-character deletion. -/
noncomputable def msDel (α : Type*) [DecidableEq α] (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ T T' : List α, T.length = n ∧ T' ∈ editBall T 1 ∧ T'.length = n - 1 ∧
    r = (cdawgSize T' : ℝ) / (cdawgSize T : ℝ)}

/-- Worst-case multiplicative sensitivity $\mathsf{MS}_{\mathrm{Sub}}(\mathsf{e}, n)$ of CDAWG
size under single-character substitution. -/
noncomputable def msSub (α : Type*) [DecidableEq α] (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ T T' : List α, T.length = n ∧ T' ∈ editBall T 1 ∧ T'.length = n ∧
    r = (cdawgSize T' : ℝ) / (cdawgSize T : ℝ)}

/-- The minimum CDAWG size $\min_{T \in \Sigma^n} \mathsf{e}(T)$ over strings of length `n`. -/
noncomputable def minCdawgSize (α : Type*) [DecidableEq α] (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ T : List α, T.length = n ∧ cdawgSize T = k}

variable {α : Type*} [DecidableEq α]

/-! ### Theorem 1 (`theo:CDAWG_sensitivity`) -/

/-- Exact edge-count bound for any single-character edit:
$\mathsf{e}(T') \le 8\mathsf{e}(T) + 4$. -/
theorem cdawgSize_tgt_le (E : SingleEdit α) :
    cdawgSize E.tgt ≤ 8 * cdawgSize E.src + 4 := by
  have hpart := cdawgSize_tgt_eq_sum_three_parts E
  have h1 := lemma_dt1 E
  have h2 := lemma_dt2 E
  have h3 := lemma_dt3 E
  omega

/-- Exact edge-count bound for unit-cost edit distance `1`:
$\mathsf{e}(T') \le 8\mathsf{e}(T) + 4$ whenever $T' \in \mathcal{K}(T, 1)$. -/
theorem cdawgSize_le_of_editDist_eq_one {T T' : List α} (h : T' ∈ editBall T 1) :
    cdawgSize T' ≤ 8 * cdawgSize T + 4 := by
  rw [mem_editBall, editDist_unit_eq_one_comm, editDist_unit_eq_one_iff] at h
  obtain ⟨E, rfl, rfl⟩ := h
  exact cdawgSize_tgt_le E

/-- **Theorem 1 (`theo:CDAWG_sensitivity`, pointwise ratio form)**:
For any nonempty string $T$ and any $T' \in \mathcal{K}(T, 1)$ (insertion, deletion, or
substitution),
$\mathsf{e}(T') / \mathsf{e}(T) \le (8\mathsf{e}(T) + 4) / \mathsf{e}(T)$. -/
theorem theorem_cdawg_sensitivity_pointwise {T T' : List α} (hT : T ≠ [])
    (h : T' ∈ editBall T 1) :
    (cdawgSize T' : ℝ) / (cdawgSize T : ℝ) ≤
      (8 * (cdawgSize T : ℝ) + 4) / (cdawgSize T : ℝ) := by
  have hle_nat : cdawgSize T' ≤ 8 * cdawgSize T + 4 := cdawgSize_le_of_editDist_eq_one h
  have hpos : (0 : ℝ) < (cdawgSize T : ℝ) := by
    exact_mod_cast (show 0 < cdawgSize T from one_le_cdawgSize_of_ne_nil hT)
  have hle_real : (cdawgSize T' : ℝ) ≤ 8 * (cdawgSize T : ℝ) + 4 := by
    exact_mod_cast hle_nat
  exact div_le_div_of_nonneg_right hle_real hpos.le

private theorem ratio_le_of_le_cdawgSize {eMin e e' : ℕ} (heMin : 1 ≤ eMin) (hle : eMin ≤ e)
    (hbound : e' ≤ 8 * e + 4) :
    (e' : ℝ) / (e : ℝ) ≤ (8 * (eMin : ℝ) + 4) / (eMin : ℝ) := by
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (show 0 < e by omega)
  have heMin_pos : (0 : ℝ) < (eMin : ℝ) := by exact_mod_cast (show 0 < eMin by omega)
  have hle_r : (eMin : ℝ) ≤ (e : ℝ) := by exact_mod_cast hle
  have hb_r : (e' : ℝ) ≤ 8 * (e : ℝ) + 4 := by exact_mod_cast hbound
  have h1 : (e' : ℝ) / (e : ℝ) ≤ (8 * (e : ℝ) + 4) / (e : ℝ) :=
    div_le_div_of_nonneg_right hb_r he_pos.le
  have h2 : (8 * (e : ℝ) + 4) / (e : ℝ) = 8 + 4 / (e : ℝ) := by
    rw [add_div, mul_div_cancel_right₀ _ he_pos.ne']
  have h3 : (8 * (eMin : ℝ) + 4) / (eMin : ℝ) = 8 + 4 / (eMin : ℝ) := by
    rw [add_div, mul_div_cancel_right₀ _ heMin_pos.ne']
  have h4 : (4 : ℝ) / (e : ℝ) ≤ 4 / (eMin : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) heMin_pos hle_r
  rw [h2] at h1
  rw [h3]
  linarith

private theorem sSup_ratio_le {P : List α → List α → Prop} {n eMin : ℕ}
    (heMin : 1 ≤ eMin)
    (hmin : ∀ T : List α, T.length = n → eMin ≤ cdawgSize T) :
    sSup {r : ℝ | ∃ T T' : List α, T.length = n ∧ T' ∈ editBall T 1 ∧ P T T' ∧
      r = (cdawgSize T' : ℝ) / (cdawgSize T : ℝ)} ≤
      (8 * (eMin : ℝ) + 4) / (eMin : ℝ) := by
  have hrhs_nonneg : (0 : ℝ) ≤ (8 * (eMin : ℝ) + 4) / (eMin : ℝ) :=
    div_nonneg (by positivity) (Nat.cast_nonneg _)
  apply Real.sSup_le
  · rintro r ⟨T, T', hlen, hed, _, rfl⟩
    exact ratio_le_of_le_cdawgSize heMin (hmin T hlen) (cdawgSize_le_of_editDist_eq_one hed)
  · exact hrhs_nonneg

/-- Every length-`n` string (`n ≥ 1`) over a nonempty alphabet has CDAWG size at least `1`,
so `minCdawgSize α n ≥ 1`. -/
theorem one_le_minCdawgSize [Nonempty α] {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ minCdawgSize α n := by
  obtain ⟨a⟩ := ‹Nonempty α›
  have hne : {k : ℕ | ∃ T : List α, T.length = n ∧ cdawgSize T = k}.Nonempty :=
    ⟨cdawgSize (List.replicate n a), List.replicate n a, List.length_replicate, rfl⟩
  obtain ⟨T, hlen, heq⟩ := Nat.sInf_mem hne
  have hT_ne : T ≠ [] := fun h0 ↦ by simp [h0] at hlen; omega
  have h1 := one_le_cdawgSize_of_ne_nil hT_ne
  change 1 ≤ sInf _
  omega

/-- `minCdawgSize α n` lower-bounds `cdawgSize T` for every string `T` of length `n`. -/
theorem minCdawgSize_le {T : List α} {n : ℕ} (h : T.length = n) :
    minCdawgSize α n ≤ cdawgSize T :=
  Nat.sInf_le ⟨T, h, rfl⟩

/-- **Theorem 1 (`theo:CDAWG_sensitivity`, worst-case multiplicative sensitivity form)**:
For any nonempty alphabet `α` and any length `n ≥ 1`, letting `e = minCdawgSize α n`
($\min_{T \in \Sigma^n} \mathsf{e}(T) \ge 1$), the worst-case multiplicative sensitivities of the
CDAWG under insertion, deletion, and substitution satisfy
$\mathsf{MS}_{\mathrm{Ins}}(\mathsf{e}, n) \le (8e + 4)/e$,
$\mathsf{MS}_{\mathrm{Del}}(\mathsf{e}, n) \le (8e + 4)/e$, and
$\mathsf{MS}_{\mathrm{Sub}}(\mathsf{e}, n) \le (8e + 4)/e$. -/
theorem theorem_cdawg_sensitivity [Nonempty α] {n : ℕ} (hn : 1 ≤ n) :
    msIns α n ≤ (8 * (minCdawgSize α n : ℝ) + 4) / (minCdawgSize α n : ℝ) ∧
    msDel α n ≤ (8 * (minCdawgSize α n : ℝ) + 4) / (minCdawgSize α n : ℝ) ∧
    msSub α n ≤ (8 * (minCdawgSize α n : ℝ) + 4) / (minCdawgSize α n : ℝ) := by
  have h1 := one_le_minCdawgSize (α := α) hn
  refine ⟨?_, ?_, ?_⟩
  · exact sSup_ratio_le (P := fun _ T' ↦ T'.length = n + 1) h1 (fun _ h ↦ minCdawgSize_le h)
  · exact sSup_ratio_le (P := fun _ T' ↦ T'.length = n - 1) h1 (fun _ h ↦ minCdawgSize_le h)
  · exact sSup_ratio_le (P := fun _ T' ↦ T'.length = n) h1 (fun _ h ↦ minCdawgSize_le h)

/-- Constant $O(1)$ sensitivity corollary: for every alphabet `α` and every `n ≥ 1`,
all three multiplicative sensitivities of CDAWGs are bounded above by `12`. -/
theorem theorem_cdawg_sensitivity_const {n : ℕ} (hn : 1 ≤ n) :
    msIns α n ≤ 12 ∧ msDel α n ≤ 12 ∧ msSub α n ≤ 12 := by
  have hmin : ∀ T : List α, T.length = n → 1 ≤ cdawgSize T := fun T hlen ↦
    one_le_cdawgSize_of_ne_nil (fun h0 ↦ by simp [h0] at hlen; omega)
  have h12 : (8 * ((1 : ℕ) : ℝ) + 4) / ((1 : ℕ) : ℝ) = 12 := by norm_num
  rw [← h12]
  refine ⟨?_, ?_, ?_⟩
  · exact sSup_ratio_le (P := fun _ T' ↦ T'.length = n + 1) le_rfl hmin
  · exact sSup_ratio_le (P := fun _ T' ↦ T'.length = n - 1) le_rfl hmin
  · exact sSup_ratio_le (P := fun _ T' ↦ T'.length = n) le_rfl hmin

end Papers.arxiv_2502_05915
