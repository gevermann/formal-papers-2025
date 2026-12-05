module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Algorithms for Dynamic
   Computational Geometry with Applications", arXiv:2509.21681,
   https://arxiv.org/abs/2509.21681. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2509_21681.Piecewise
public import Papers.arxiv_2509_21681.PolyPartition

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.IntermediateValue

/-!
# Pieces of the Absolute Value of a Polynomial (Section 5.1)

This module formalizes the single-variable absolute-value results from Section 5.1 of
Laurence Boxer, *"Algorithms for Dynamic Computational Geometry with Applications"*
(`arXiv:2509.21681`):

- **Lemma 5.1** (`signOfFunction`, `main.tex:461-484`): determining the sign of `|f|` on a
  zero-free open subinterval `(u, v)` in `Θ(1)` time by evaluating `f` at the midpoint.
- **Corollary 5.2** (`switchPtIs0`, `main.tex:488-493`): every switchpoint `τ` of `|f|` based on
  `{f, -f}` satisfies `f(τ) = 0`.
- **Example 5.3** (`notAllPtsOfEquality`, `main.tex:495-503`): `f(t) = (t - 1)²` on `[0, 2]`
  vanishes at `t = 1` yet has `(f, [0, 2])` as its unique piece and no switchpoints.
- **Lemma 5.4** (`absValueLem`, `main.tex:505-522`) & **Algorithm 5.5** (`absValueAlg`,
  `main.tex:539-581`): exact piece characterization for constant and non-constant polynomials,
  explicit `TimeM ℕ` algorithm computing the compressed pieces from sorted roots in `Θ(s) = Θ(1)`
  time for bounded degree `s`, and the `≤ s` switchpoint and `≤ r + 1` piece bounds.

All theorems are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_21681

open Set Cslib.Algorithms.Lean

/-! ### Lemma 5.1 (`signOfFunction`) -/

/-- Helper: if a continuous function on `[0, M]` has no zeros on `(u, v)` and is positive at
one point of `(u, v)`, then it is nonnegative on all of `[u, v]`. -/
private theorem nonneg_on_Icc_of_ne_zero_Ioo {M u v t₀ : ℝ} {f : Set.Icc (0 : ℝ) M → ℝ}
    (hf : Continuous f) (hu : 0 ≤ u) (hv : v ≤ M)
    (hno : ∀ t : Set.Icc (0 : ℝ) M, t.1 ∈ Set.Ioo u v → f t ≠ 0)
    (ht₀_mem : t₀ ∈ Set.Ioo u v)
    (ht₀_pos : 0 < f ⟨t₀, hu.trans ht₀_mem.1.le, ht₀_mem.2.le.trans hv⟩) :
    ∀ t : Set.Icc (0 : ℝ) M, t.1 ∈ Set.Icc u v → 0 ≤ f t := by
  intro t ht
  by_contra hneg; push Not at hneg
  have hM : 0 ≤ M := hu.trans (ht₀_mem.1.le.trans (ht₀_mem.2.le.trans hv))
  let clamp : ℝ → Set.Icc (0 : ℝ) M := fun x =>
    ⟨max 0 (min x M), le_max_left _ _, max_le hM (min_le_right _ _)⟩
  let g : ℝ → ℝ := fun x => f (clamp x)
  have hg_cont : Continuous g :=
    hf.comp (Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _)
  have hg_eq : ∀ x (hx : x ∈ Set.Icc (0 : ℝ) M), g x = f ⟨x, hx⟩ := by
    intro x hx
    change f (clamp x) = f ⟨x, hx⟩
    congr 1
    ext
    simp [clamp, min_eq_left hx.2, max_eq_right hx.1]
  have hgt : g t.1 = f t := hg_eq t.1 t.2
  have ht₀M : t₀ ∈ Set.Icc (0 : ℝ) M := ⟨hu.trans ht₀_mem.1.le, ht₀_mem.2.le.trans hv⟩
  have hgt₀ : g t₀ = f ⟨t₀, ht₀M⟩ := hg_eq t₀ ht₀M
  have h0_between : (0 : ℝ) ∈ Set.Icc (f t) (f ⟨t₀, ht₀M⟩) := ⟨hneg.le, ht₀_pos.le⟩
  obtain ⟨c, hc, hgc⟩ : ∃ c ∈ Set.Icc (min t.1 t₀) (max t.1 t₀), g c = 0 := by
    rcases le_total t.1 t₀ with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
      have hivt := intermediate_value_Icc hle hg_cont.continuousOn
      rw [hgt, hgt₀] at hivt
      exact hivt h0_between
    · rw [min_eq_right hle, max_eq_left hle]
      have hivt := intermediate_value_Icc' hle hg_cont.continuousOn
      rw [hgt, hgt₀] at hivt
      exact hivt h0_between
  have hcM : c ∈ Set.Icc (0 : ℝ) M :=
    ⟨(le_min t.2.1 ht₀M.1).trans hc.1, hc.2.trans (max_le t.2.2 ht₀M.2)⟩
  have hfc : f ⟨c, hcM⟩ = 0 := by rwa [hg_eq c hcM] at hgc
  have hmem_Ioo : c = t.1 ∨ c = t₀ ∨ c ∈ Set.Ioo u v := by
    rcases le_total t.1 t₀ with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at hc
      rcases eq_or_lt_of_le hc.1 with rfl | h1
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨lt_of_le_of_lt ht.1 h1, lt_of_le_of_lt hc.2 ht₀_mem.2⟩)
    · rw [min_eq_right hle, max_eq_left hle] at hc
      rcases eq_or_lt_of_le hc.2 with rfl | h2
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨lt_of_lt_of_le ht₀_mem.1 hc.1, lt_of_lt_of_le h2 ht.2⟩)
  rcases hmem_Ioo with hct | hct₀ | hcIoo
  · have : (⟨c, hcM⟩ : Set.Icc (0 : ℝ) M) = t := Subtype.ext hct
    rw [this] at hfc; linarith
  · have : (⟨c, hcM⟩ : Set.Icc (0 : ℝ) M) = ⟨t₀, ht₀M⟩ := Subtype.ext hct₀
    rw [this] at hfc; linarith
  · exact hno ⟨c, hcM⟩ hcIoo hfc

/-- **Lemma 5.1 (mathematical dichotomy)** (`signOfFunction`, `main.tex:461-484`):
If `f : [0, M] → ℝ` is continuous and `f(t) ≠ 0` for all `t ∈ (u, v)` (`[u, v] ⊆ [0, M]`, `u ≤ v`),
then the sign of `f` at the midpoint `(u + v) / 2` determines whether `|f| = f` identically on
`[u, v]` or `|f| = -f` identically on `[u, v]`. -/
theorem abs_eq_on_Icc_of_ne_zero_Ioo {M u v : ℝ} {f : Set.Icc (0 : ℝ) M → ℝ}
    (hf : Continuous f) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ M)
    (hno : ∀ t : Set.Icc (0 : ℝ) M, t.1 ∈ Set.Ioo u v → f t ≠ 0) :
    (0 ≤ f ⟨(u + v) / 2, by linarith, by linarith⟩ →
      EqOnSubinterval M (fun t => |f t|) f u v) ∧
    (f ⟨(u + v) / 2, by linarith, by linarith⟩ < 0 →
      EqOnSubinterval M (fun t => |f t|) (-f) u v) := by
  have hmidM : (u + v) / 2 ∈ Set.Icc (0 : ℝ) M := ⟨by linarith, by linarith⟩
  rcases eq_or_lt_of_le huv with rfl | hlt
  · constructor
    · intro hge
      rw [eqOnSubinterval_iff]
      intro t ht
      have htu : t = ⟨u, hu, hv⟩ := Subtype.ext (le_antisymm ht.2 ht.1)
      rw [htu]
      have hge' : 0 ≤ f ⟨u, hu, hv⟩ := by convert hge using 2; ext; ring
      exact abs_of_nonneg hge'
    · intro hneg
      rw [eqOnSubinterval_iff]
      intro t ht
      have htu : t = ⟨u, hu, hv⟩ := Subtype.ext (le_antisymm ht.2 ht.1)
      rw [htu]
      have hneg' : f ⟨u, hu, hv⟩ < 0 := by convert hneg using 2; ext; ring
      exact abs_of_neg hneg'
  · have hmidIoo : (u + v) / 2 ∈ Set.Ioo u v := ⟨by linarith, by linarith⟩
    have hmidNe : f ⟨(u + v) / 2, hmidM⟩ ≠ 0 := hno ⟨(u + v) / 2, hmidM⟩ hmidIoo
    constructor
    · intro hge
      have hpos : 0 < f ⟨(u + v) / 2, hmidM⟩ := lt_of_le_of_ne hge (Ne.symm hmidNe)
      rw [eqOnSubinterval_iff]
      intro t ht
      exact abs_of_nonneg (nonneg_on_Icc_of_ne_zero_Ioo hf hu hv hno hmidIoo hpos t ht)
    · intro hneg
      have hpos_neg : 0 < (-f) ⟨(u + v) / 2, hmidM⟩ := by simp [hneg]
      have hno_neg : ∀ t : Set.Icc (0 : ℝ) M, t.1 ∈ Set.Ioo u v → (-f) t ≠ 0 :=
        fun t ht => neg_ne_zero.mpr (hno t ht)
      rw [eqOnSubinterval_iff]
      intro t ht
      have hnn := nonneg_on_Icc_of_ne_zero_Ioo hf.neg hu hv hno_neg hmidIoo hpos_neg t ht
      have hle : f t ≤ 0 := by simpa using hnn
      exact abs_of_nonpos hle

/-- **Lemma 5.1 (algorithm)** (`signOfFunction`, `main.tex:461-484`):
In `Θ(1)` time (1 oracle evaluation step in `TimeM ℕ`), evaluate `f` at the midpoint
`(u + v) / 2` and return `true` if `0 ≤ f((u + v) / 2)` (meaning `|f| = f`) or `false`
(meaning `|f| = -f`). -/
noncomputable def signOfFunctionAlg {M : ℝ} (f : Set.Icc (0 : ℝ) M → ℝ)
    (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ M) : TimeM ℕ Bool := by
  classical
  exact ⟨if 0 ≤ f ⟨(u + v) / 2, by linarith, by linarith⟩ then true else false, 1⟩

/-- `signOfFunctionAlg` runs in constant `1` step (`Θ(1)` sequential time). -/
@[simp]
theorem signOfFunctionAlg_time {M : ℝ} (f : Set.Icc (0 : ℝ) M → ℝ)
    (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ M) :
    (signOfFunctionAlg f u v hu huv hv).time = 1 := by
  unfold signOfFunctionAlg
  rfl

/-- Correctness of `signOfFunctionAlg` (Lemma 5.1, `main.tex:461-484`). -/
theorem signOfFunctionAlg_correct {M u v : ℝ} {f : Set.Icc (0 : ℝ) M → ℝ}
    (hf : Continuous f) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ M)
    (hno : ∀ t : Set.Icc (0 : ℝ) M, t.1 ∈ Set.Ioo u v → f t ≠ 0) :
    ((signOfFunctionAlg f u v hu huv hv).ret = true →
      EqOnSubinterval M (fun t => |f t|) f u v) ∧
    ((signOfFunctionAlg f u v hu huv hv).ret = false →
      EqOnSubinterval M (fun t => |f t|) (-f) u v) := by
  have hdic := abs_eq_on_Icc_of_ne_zero_Ioo hf hu huv hv hno
  unfold signOfFunctionAlg
  dsimp only
  split_ifs with hge
  · exact ⟨fun _ => hdic.1 hge, fun hf' => by simp at hf'⟩
  · exact ⟨fun ht => by simp at ht, fun _ => hdic.2 (lt_of_not_ge hge)⟩

/-! ### Corollary 5.2 (`switchPtIs0`) and Example 5.3 (`notAllPtsOfEquality`) -/

/-- **Corollary 5.2** (`switchPtIs0`, `main.tex:488-493`):
Let `f : [0, M] → ℝ` be continuous. If `τ` is a switchpoint of `|f|` based on `{f, -f}`,
then `f(τ) = 0`. -/
theorem switchpoint_abs_eq_zero {M τ : ℝ} {f : Set.Icc (0 : ℝ) M → ℝ}
    (_hf : Continuous f)
    (hτ : IsSwitchpoint M (fun t => |f t|) {f, -f} τ) :
    ∃ hmem : τ ∈ Set.Icc (0 : ℝ) M, f ⟨τ, hmem⟩ = 0 := by
  have hIoo := switchpoint_mem_Ioo hτ
  have hmem : τ ∈ Set.Icc (0 : ℝ) M := ⟨hIoo.1.le, hIoo.2.le⟩
  refine ⟨hmem, ?_⟩
  obtain ⟨p₁, p₂, hp₁, hp₂, hr₁, hl₂, hne⟩ := isSwitchpoint_iff.mp hτ
  have h1 : |f ⟨τ, hmem⟩| = p₁.func ⟨τ, hmem⟩ :=
    hp₁.eqOn.apply ⟨by linarith [hp₁.left_lt_right, hr₁], by linarith [hr₁]⟩
  have h2 : |f ⟨τ, hmem⟩| = p₂.func ⟨τ, hmem⟩ :=
    hp₂.eqOn.apply ⟨by linarith [hl₂], by linarith [hp₂.left_lt_right, hl₂]⟩
  rcases hp₁.func_mem with hf1 | hf1 <;> rcases hp₂.func_mem with hf2 | hf2
  · exact (hne (hf1.trans hf2.symm)).elim
  · rw [hf1] at h1; rw [hf2] at h2; simp only [Pi.neg_apply] at h2; linarith
  · rw [hf1] at h1; rw [hf2] at h2; simp only [Pi.neg_apply] at h1; linarith
  · exact (hne (hf1.trans hf2.symm)).elim

/-- **Example 5.3** (`notAllPtsOfEquality`, `main.tex:495-503`):
For `f(t) = (t - 1)²` on `[0, 2]`, `f(1) = 0`, yet `(f, [0, 2])` is the unique piece of `|f|`
based on `{f, -f}` and `1` is not a switchpoint. -/
theorem example_notAllPtsOfEquality :
    let f : Set.Icc (0 : ℝ) 2 → ℝ := fun t => (t.1 - 1) ^ 2
    f ⟨1, by norm_num, by norm_num⟩ = 0 ∧
    pieces 2 (fun t => |f t|) {f, -f} = {⟨f, 0, 2⟩} ∧
    ¬IsSwitchpoint 2 (fun t => |f t|) {f, -f} 1 := by
  dsimp only
  let p : Polynomial ℝ := (Polynomial.X - 1) ^ 2
  let f : Set.Icc (0 : ℝ) 2 → ℝ := fun t => (t.1 - 1) ^ 2
  have hf_poly : f = polyOn 2 p := by
    ext t; simp [f, p, polyOn_apply]
  have hf1 : f ⟨1, by norm_num, by norm_num⟩ = 0 := by norm_num [f]
  have hL_part : IsPolyPartition 2 (fun t => |f t|) [⟨p, 0, 2⟩] := by
    rw [isPolyPartition_iff]
    refine ⟨List.cons_ne_nil _ _, rfl, rfl, List.isChain_singleton _, ?_⟩
    intro pp hpp
    simp only [List.mem_singleton] at hpp
    subst hpp
    refine ⟨by norm_num, ?_⟩
    rw [eqOnSubinterval_iff]
    intro t _
    rw [← hf_poly]
    exact abs_of_nonneg (sq_nonneg _)
  have hcomp : IsCompressed [⟨p, 0, 2⟩] := isCompressed_singleton _
  have hS : ∀ pp ∈ ([⟨p, 0, 2⟩] : List PolyPiece), pp.poly ∈ ({p, -p} : Set (Polynomial ℝ)) := by
    intro pp hpp; simp only [List.mem_singleton] at hpp; subst hpp; simp
  have himg : polyOn 2 '' ({p, -p} : Set (Polynomial ℝ)) = {f, -f} := by
    ext g
    simp only [mem_image, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨q, rfl | rfl, rfl⟩
      · exact Or.inl hf_poly.symm
      · exact Or.inr (by rw [map_neg, ← hf_poly])
    · rintro (rfl | rfl)
      · exact ⟨p, Or.inl rfl, hf_poly.symm⟩
      · exact ⟨-p, Or.inr rfl, by rw [map_neg, ← hf_poly]⟩
  have hres := pieces_and_switchpoints_of_compressed hL_part hcomp hS
  have hpieces : pieces 2 (fun t => |f t|) {f, -f} = {⟨f, 0, 2⟩} := by
    rw [← himg, hres.2.1]
    ext q
    simp only [mem_image, mem_ofPred_eq, List.mem_singleton, mem_singleton_iff]
    constructor
    · rintro ⟨pp, rfl, rfl⟩
      ext <;> simp [hf_poly]
    · rintro rfl
      exact ⟨⟨p, 0, 2⟩, rfl, by ext <;> simp [hf_poly]⟩
  have hnosw : ¬IsSwitchpoint 2 (fun t => |f t|) {f, -f} 1 := by
    intro hsw
    obtain ⟨p₁, p₂, hp₁, hp₂, _, _, hne⟩ := isSwitchpoint_iff.mp hsw
    have hm₁ : p₁ ∈ pieces 2 (fun t => |f t|) {f, -f} := mem_pieces_iff.mpr hp₁
    have hm₂ : p₂ ∈ pieces 2 (fun t => |f t|) {f, -f} := mem_pieces_iff.mpr hp₂
    rw [hpieces, mem_singleton_iff] at hm₁ hm₂
    rw [hm₁, hm₂] at hne
    exact hne rfl
  exact ⟨hf1, hpieces, hnosw⟩

/-! ### Algorithm 5.5 (`absValueAlg`) -/

/-- Prepend `0` to `roots` if `roots` does not already begin with `0`. -/
private noncomputable def padLeftEndpoint (roots : List ℝ) : List ℝ := by
  classical
  exact match roots with
    | [] => [0]
    | r :: rs => if r = 0 then r :: rs else 0 :: r :: rs

/-- Pad a sorted list of roots in `[0, M]` with `0` at the front (if not starting with `0`)
and `M` at the back (if not ending with `M`), matching `absValueAlg` (`main.tex:550-553`). -/
noncomputable def padIntervalEndpoints (M : ℝ) (roots : List ℝ) : TimeM ℕ (List ℝ) := by
  classical
  let withLeft := padLeftEndpoint roots
  let withBoth : List ℝ :=
    if withLeft.getLast? = some M then withLeft else withLeft ++ [M]
  exact ⟨withBoth, 2⟩

/-- Build the signed `PolyPiece` list across consecutive pairs of sorted endpoints using
`signOfFunctionAlg` (`main.tex:554-576`), charging `1` tick per subinterval. -/
noncomputable def buildAbsPiecesM (p : Polynomial ℝ) : List ℝ → TimeM ℕ (List PolyPiece)
  | [] => ⟨[], 1⟩
  | [_] => ⟨[], 1⟩
  | a :: b :: rest => by
      classical
      exact do
        TimeM.tick 1
        let tail ← buildAbsPiecesM p (b :: rest)
        let q := if 0 ≤ p.eval ((a + b) / 2) then p else -p
        pure (⟨q, a, b⟩ :: tail)

/-- **Algorithm 5.5** (`absValueAlg`, `main.tex:539-581`):
Given `[0, M]` (`0 < M`), a polynomial `p`, and the sorted list `roots` of distinct roots of `p`
in `[0, M]` (supplied by the bounded-degree root-finding oracle of Section 2.1 in `Θ(1)` time),
compute the compressed list of pieces of `|p|` based on `{p, -p}` on `[0, M]`. -/
noncomputable def absValueAlg (M : ℝ) (p : Polynomial ℝ) (roots : List ℝ) :
    TimeM ℕ (List PolyPiece) := do
  let pts ← padIntervalEndpoints M roots
  let raw ← buildAbsPiecesM p pts
  compressPolyPiecesM raw

/-- Length of `buildAbsPiecesM` output is `pts.length - 1`. -/
private theorem buildAbsPiecesM_length (p : Polynomial ℝ) (pts : List ℝ) :
    (buildAbsPiecesM p pts).ret.length = pts.length - 1 := by
  induction pts with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest' =>
      simp only [buildAbsPiecesM, TimeM.ret_bind, TimeM.ret_pure, List.length_cons, ih]
      omega

/-- Exact time cost of `buildAbsPiecesM`. -/
private theorem buildAbsPiecesM_time (p : Polynomial ℝ) (pts : List ℝ) :
    (buildAbsPiecesM p pts).time = max 1 pts.length := by
  induction pts with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest' =>
      simp only [buildAbsPiecesM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, ih,
        List.length_cons]
      omega

/-- Running time bound for **Algorithm 5.5** (`absValueAlg`, `main.tex:583-584`):
linear in `roots.length` (hence `Θ(s) = Θ(1)` for bounded degree `s`). -/
theorem absValueAlg_time_le (M : ℝ) (p : Polynomial ℝ) (roots : List ℝ) :
    1 ≤ (absValueAlg M p roots).time ∧
    (absValueAlg M p roots).time ≤ 2 * roots.length + 7 := by
  have hpad_len : (padIntervalEndpoints M roots).ret.length ≤ roots.length + 2 := by
    have hwl : (padLeftEndpoint roots).length ≤ roots.length + 1 := by
      unfold padLeftEndpoint
      cases roots with
      | nil => simp
      | cons r rs => dsimp only; split_ifs <;> simp
    unfold padIntervalEndpoints
    dsimp only
    split_ifs <;> simp [List.length_append] <;> omega
  simp only [absValueAlg, TimeM.time_bind, buildAbsPiecesM_time,
    compressPolyPiecesM_time, buildAbsPiecesM_length]
  have hpad_time : (padIntervalEndpoints M roots).time = 2 := by
    unfold padIntervalEndpoints; rfl
  omega

/-- Helper: `buildAbsPiecesM` produces a valid `IsPolyPartition` for `|polyOn M p|` whenever
`pts` is strictly increasing from `0` to `M` and contains all roots of `p` in `(0, M)`. -/
private theorem buildAbsPiecesM_isPolyPartition {M : ℝ} (p : Polynomial ℝ)
    {pts : List ℝ} (h2 : 2 ≤ pts.length)
    (hsorted : pts.Pairwise (· < ·))
    (hhead : pts[0]'(by omega) = 0)
    (hlast : pts[pts.length - 1]'(by omega) = M)
    (hroots : ∀ x ∈ Set.Ioo (0 : ℝ) M, p.eval x = 0 → x ∈ pts) :
    IsPolyPartition M (fun t => |polyOn M p t|) (buildAbsPiecesM p pts).ret ∧
    ∀ pp ∈ (buildAbsPiecesM p pts).ret, pp.poly ∈ ({p, -p} : Set (Polynomial ℝ)) := by
  have hbounds_pts : ∀ x ∈ pts, 0 ≤ x ∧ x ≤ M := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    constructor
    · rcases Nat.eq_zero_or_pos i with rfl | hip
      · rw [hhead]
      · rw [← hhead]
        exact (List.pairwise_iff_getElem.mp hsorted 0 i (by omega) hi hip).le
    · rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hi) with hilt | rfl
      · rw [← hlast]
        exact (List.pairwise_iff_getElem.mp hsorted i (pts.length - 1) hi (by omega) hilt).le
      · rw [hlast]
  have hrec : ∀ (l : List ℝ) (hl2 : 2 ≤ l.length),
      l.Pairwise (· < ·) →
      (∀ x ∈ l, 0 ≤ x ∧ x ≤ M) →
      (∀ (i : ℕ) (hi : i + 1 < l.length) (x : ℝ),
        x ∈ Set.Ioo (l[i]'(by omega)) (l[i + 1]'hi) → p.eval x ≠ 0) →
      ∃ hne : (buildAbsPiecesM p l).ret ≠ [],
        ((buildAbsPiecesM p l).ret.head hne).left = l[0]'(by omega) ∧
        ((buildAbsPiecesM p l).ret.getLast hne).right = l[l.length - 1]'(by omega) ∧
        (buildAbsPiecesM p l).ret.IsChain (fun a b => a.right = b.left) ∧
        (∀ pp ∈ (buildAbsPiecesM p l).ret,
          pp.left < pp.right ∧
          EqOnSubinterval M (fun t => |polyOn M p t|) (polyOn M pp.poly) pp.left pp.right ∧
          pp.poly ∈ ({p, -p} : Set (Polynomial ℝ))) := by
    intro l
    induction l with
    | nil => intro hl2; simp at hl2
    | cons a rest ih =>
      intro hl2 hpw hb hnozero
      cases rest with
      | nil => simp at hl2
      | cons b rest' =>
        have hab : a < b := (List.pairwise_cons.mp hpw).1 b (List.mem_cons_self ..)
        have ha0 : 0 ≤ a := (hb a (List.mem_cons_self ..)).1
        have hbM : b ≤ M := (hb b (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2
        have hno_ab : ∀ t : Set.Icc (0 : ℝ) M, t.1 ∈ Set.Ioo a b → polyOn M p t ≠ 0 := by
          intro t ht
          exact hnozero 0 (by simp) t.1 ht
        have hdic := abs_eq_on_Icc_of_ne_zero_Ioo (continuous_polyOn M p) ha0 hab.le hbM hno_ab
        classical
        set q := if 0 ≤ p.eval ((a + b) / 2) then p else -p with hq_def
        have hq_mem : q ∈ ({p, -p} : Set (Polynomial ℝ)) := by
          rw [hq_def]; split_ifs <;> simp
        have hq_eq : EqOnSubinterval M (fun t => |polyOn M p t|) (polyOn M q) a b := by
          rw [hq_def]
          split_ifs with hge
          · exact hdic.1 hge
          · have hlt : p.eval ((a + b) / 2) < 0 := lt_of_not_ge hge
            rw [map_neg]
            exact hdic.2 hlt
        cases rest' with
        | nil =>
          have hret : (buildAbsPiecesM p [a, b]).ret = [⟨q, a, b⟩] := by
            simp [buildAbsPiecesM, q]
          rw [hret]
          refine ⟨List.cons_ne_nil _ _, rfl, rfl, List.isChain_singleton _, ?_⟩
          intro pp hpp
          simp only [List.mem_singleton] at hpp
          subst hpp
          exact ⟨hab, hq_eq, hq_mem⟩
        | cons c rest'' =>
          have hpw_tail : (b :: c :: rest'').Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
          have hb_tail : ∀ x ∈ b :: c :: rest'', 0 ≤ x ∧ x ≤ M :=
            fun x hx => hb x (List.mem_cons_of_mem _ hx)
          have hno_tail : ∀ (i : ℕ) (hi : i + 1 < (b :: c :: rest'').length) (x : ℝ),
              x ∈ Set.Ioo ((b :: c :: rest'')[i]'(by omega)) ((b :: c :: rest'')[i + 1]'hi) →
              p.eval x ≠ 0 := by
            intro i hi x hx
            exact hnozero (i + 1) (by simp at hi ⊢; omega) x hx
          obtain ⟨hne_t, hhead_t, hlast_t, hch_t, hall_t⟩ :=
            ih (by simp) hpw_tail hb_tail hno_tail
          have hret : (buildAbsPiecesM p (a :: b :: c :: rest'')).ret =
              ⟨q, a, b⟩ :: (buildAbsPiecesM p (b :: c :: rest'')).ret := by
            simp [buildAbsPiecesM, q]
          rw [hret]
          refine ⟨List.cons_ne_nil _ _, rfl, ?_, ?_, ?_⟩
          · rw [List.getLast_cons hne_t]
            simpa using hlast_t
          · cases hEq : (buildAbsPiecesM p (b :: c :: rest'')).ret with
            | nil => exact (hne_t hEq).elim
            | cons r rs =>
              have hr_left : r.left = b := by
                have := hhead_t
                simp only [hEq, List.head_cons, List.getElem_cons_zero] at this
                exact this
              rw [hEq] at hch_t
              exact List.isChain_cons_cons.mpr ⟨hr_left.symm, hch_t⟩
          · intro pp hpp
            rcases List.mem_cons.mp hpp with rfl | hmem
            · exact ⟨hab, hq_eq, hq_mem⟩
            · exact hall_t pp hmem
  have hnozero : ∀ (i : ℕ) (hi : i + 1 < pts.length) (x : ℝ),
      x ∈ Set.Ioo (pts[i]'(by omega)) (pts[i + 1]'hi) → p.eval x ≠ 0 := by
    intro i hi x hx hxz
    have hx0 : 0 < x := lt_of_le_of_lt (hbounds_pts _ (List.getElem_mem (by omega))).1 hx.1
    have hxM : x < M := lt_of_lt_of_le hx.2 (hbounds_pts _ (List.getElem_mem hi)).2
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hroots x ⟨hx0, hxM⟩ hxz)
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · linarith [List.pairwise_iff_getElem.mp hsorted j i hj (by omega) hlt, hx.1]
    · linarith [hx.1]
    · have hjge : i + 1 ≤ j := hgt
      rcases eq_or_lt_of_le hjge with rfl | hgt'
      · linarith [hx.2]
      · linarith [List.pairwise_iff_getElem.mp hsorted (i + 1) j hi hj hgt', hx.2]
  obtain ⟨hne, hhd, hlt, hch, hall⟩ := hrec pts h2 hsorted hbounds_pts hnozero
  rw [isPolyPartition_iff]
  exact ⟨⟨hne, hhd.trans hhead, hlt.trans hlast, hch,
      fun pp hpp => ⟨(hall pp hpp).1, (hall pp hpp).2.1⟩⟩,
    fun pp hpp => (hall pp hpp).2.2⟩

/-- Helper: `padIntervalEndpoints M roots` produces a strictly increasing list from `0` to `M`
containing all elements of `roots` when `roots` is strictly increasing inside `[0, M]`. -/
private theorem padIntervalEndpoints_spec {M : ℝ} (hM : 0 < M) {roots : List ℝ}
    (hsorted : roots.Pairwise (· < ·)) (hmem : ∀ r ∈ roots, r ∈ Set.Icc (0 : ℝ) M) :
    let pts := (padIntervalEndpoints M roots).ret
    2 ≤ pts.length ∧
    pts.Pairwise (· < ·) ∧
    (∀ h0 : 0 < pts.length, pts[0]'h0 = 0) ∧
    (∀ hl : pts.length - 1 < pts.length, pts[pts.length - 1]'hl = M) ∧
    (∀ r ∈ roots, r ∈ pts) := by
  classical
  unfold padIntervalEndpoints
  dsimp only
  have hwl_ne : padLeftEndpoint roots ≠ [] := by
    unfold padLeftEndpoint
    cases roots with
    | nil => simp
    | cons r rs => dsimp only; split_ifs <;> simp
  have hwl_head : (padLeftEndpoint roots)[0]'(List.length_pos_iff.mpr hwl_ne) = 0 := by
    unfold padLeftEndpoint
    cases roots with
    | nil => rfl
    | cons r rs =>
      dsimp only
      split_ifs with hr
      · simpa using hr
      · rfl
  have hwl_sorted : (padLeftEndpoint roots).Pairwise (· < ·) := by
    unfold padLeftEndpoint
    cases roots with
    | nil => simp
    | cons r rs =>
      dsimp only
      split_ifs with hr
      · exact hsorted
      · rw [List.pairwise_cons]
        refine ⟨?_, hsorted⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact lt_of_le_of_ne (hmem y (List.mem_cons_self ..)).1 (Ne.symm hr)
        · exact lt_of_le_of_lt (hmem r (List.mem_cons_self ..)).1
            ((List.pairwise_cons.mp hsorted).1 y hy')
  have hwl_leM : ∀ x ∈ padLeftEndpoint roots, x ≤ M := by
    unfold padLeftEndpoint
    cases roots with
    | nil => intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hM.le
    | cons r rs =>
      dsimp only
      split_ifs with hr
      · intro x hx; exact (hmem x hx).2
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hM.le
        · exact (hmem x hx').2
  have hwl_sub : ∀ r ∈ roots, r ∈ padLeftEndpoint roots := by
    unfold padLeftEndpoint
    cases roots with
    | nil => intro r hr; cases hr
    | cons r rs =>
      dsimp only
      split_ifs with hr <;> intro x hx
      · exact hx
      · exact List.mem_cons_of_mem _ hx
  split_ifs with hlastM
  · have hlast_eq : (padLeftEndpoint roots)[(padLeftEndpoint roots).length - 1]'(Nat.sub_lt
        (List.length_pos_iff.mpr hwl_ne) Nat.one_pos) = M := by
      have := List.getLast?_eq_some_getLast hwl_ne
      rw [hlastM, Option.some.injEq] at this
      rw [← List.getLast_eq_getElem hwl_ne, ← this]
    have hlen2 : 2 ≤ (padLeftEndpoint roots).length := by
      by_contra hlt; push Not at hlt
      have hlen1 : (padLeftEndpoint roots).length = 1 := by
        have := List.length_pos_iff.mpr hwl_ne; omega
      have : (0 : ℝ) = M := by
        have h1 := hwl_head
        have h2 := hlast_eq
        simp only [hlen1, Nat.sub_self] at h2
        exact h1.symm.trans h2
      linarith
    exact ⟨hlen2, hwl_sorted, fun _ => hwl_head, fun _ => hlast_eq, hwl_sub⟩
  · have hlen1 : 1 ≤ (padLeftEndpoint roots).length := List.length_pos_iff.mpr hwl_ne
    have hltM : ∀ x ∈ padLeftEndpoint roots, x < M := by
      intro x hx
      apply lt_of_le_of_ne (hwl_leM x hx)
      intro hxM
      have hlast_eq : (padLeftEndpoint roots).getLast hwl_ne = M := by
        apply le_antisymm (hwl_leM _ (List.getLast_mem hwl_ne))
        rw [← hxM]
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        rw [List.getLast_eq_getElem hwl_ne]
        rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hi) with hlt | heq
        · exact (List.pairwise_iff_getElem.mp hwl_sorted i ((padLeftEndpoint roots).length - 1)
            hi (by omega) hlt).le
        · simp [heq]
      exact hlastM ((List.getLast?_eq_some_getLast hwl_ne).trans (congrArg some hlast_eq))
    refine ⟨by simp; omega, ?_, ?_, ?_, ?_⟩
    · rw [List.pairwise_append]
      exact ⟨hwl_sorted, List.pairwise_singleton _ _, fun x hx y hy => by
        simp only [List.mem_singleton] at hy; subst hy; exact hltM x hx⟩
    · intro h0
      rw [List.getElem_append_left (by omega)]
      exact hwl_head
    · intro hl
      have hidx : (padLeftEndpoint roots ++ [M]).length - 1 = (padLeftEndpoint roots).length := by
        simp
      simp only [hidx, List.getElem_append_right (le_rfl : (padLeftEndpoint roots).length ≤
        (padLeftEndpoint roots).length), Nat.sub_self, List.getElem_cons_zero]
    · intro r hr
      exact List.mem_append_left _ (hwl_sub r hr)

/-- **Correctness of Algorithm 5.5** (`absValueAlg`, `main.tex:539-581`):
For `0 < M` and any polynomial `p`, given the sorted list `roots` of distinct roots of `p`
in `[0, M]`, `(absValueAlg M p roots).ret` is a compressed `IsPolyPartition` of `|polyOn M p|`
determining its exact pieces and switchpoints over `{polyOn M p, -(polyOn M p)}`, with at most
`roots.length + 1` pieces and at most `roots.length` switchpoints. -/
theorem absValueAlg_correct {M : ℝ} (hM : 0 < M) (p : Polynomial ℝ) {roots : List ℝ}
    (hsorted : roots.Pairwise (· < ·))
    (hmem : ∀ r ∈ roots, r ∈ Set.Icc (0 : ℝ) M)
    (hcomplete : ∀ x ∈ Set.Ioo (0 : ℝ) M, p.eval x = 0 → x ∈ roots) :
    let L := (absValueAlg M p roots).ret
    IsPolyPartition M (fun t => |polyOn M p t|) L ∧
    IsCompressed L ∧
    (∀ pp ∈ L, pp.poly ∈ ({p, -p} : Set (Polynomial ℝ))) ∧
    pieces M (fun t => |polyOn M p t|) {polyOn M p, -(polyOn M p)} =
      (fun pp => pp.toPiece M) '' {pp | pp ∈ L} ∧
    (switchpoints M (fun t => |polyOn M p t|) {polyOn M p, -(polyOn M p)}).Finite ∧
    (switchpoints M (fun t => |polyOn M p t|) {polyOn M p, -(polyOn M p)}).ncard =
      L.length - 1 := by
  have hpad := padIntervalEndpoints_spec hM hsorted hmem
  have hbuild := buildAbsPiecesM_isPolyPartition p hpad.1 hpad.2.1 (hpad.2.2.1 (by omega))
    (hpad.2.2.2.1 (by omega)) (fun x hx hxz => hpad.2.2.2.2 x (hcomplete x hx hxz))
  have hret : (absValueAlg M p roots).ret =
      compressPolyPieces (buildAbsPiecesM p (padIntervalEndpoints M roots).ret).ret := by
    simp [absValueAlg]
  obtain ⟨hPC, hcompC, _, hmemC⟩ := compressPolyPieces_spec hbuild.1
  have hSC : ∀ pp ∈ compressPolyPieces (buildAbsPiecesM p (padIntervalEndpoints M roots).ret).ret,
      pp.poly ∈ ({p, -p} : Set (Polynomial ℝ)) := by
    intro pp hpp
    obtain ⟨q, hq, hqp⟩ := hmemC pp hpp
    rw [hqp]
    exact hbuild.2 q hq
  have hres := pieces_and_switchpoints_of_compressed hPC hcompC hSC
  have himg : polyOn M '' ({p, -p} : Set (Polynomial ℝ)) = {polyOn M p, -(polyOn M p)} := by
    ext g
    simp only [mem_image, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨q, rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (map_neg _ _)
    · rintro (rfl | rfl)
      · exact ⟨p, Or.inl rfl, rfl⟩
      · exact ⟨-p, Or.inr rfl, map_neg _ _⟩
  rw [himg] at hres
  dsimp only
  rw [hret]
  exact ⟨hPC, hcompC, hSC, hres.2.1, hres.2.2.2.2.1, hres.2.2.2.2.2⟩

/-! ### Lemma 5.4 (`absValueLem`) -/

/-- **Lemma 5.4, bullet 1** (`absValueLem`, `main.tex:509-511`):
If `f` is a constant polynomial with value `c ≥ 0` on `[0, M]` (`0 < M`), then
`(f, [0, M])` is the unique piece of `|f|` based on `{f, -f}`. -/
theorem absValueLem_const_nonneg {M c : ℝ} (hM : 0 < M) (hc : 0 ≤ c) :
    let f := polyOn M (Polynomial.C c)
    pieces M (fun t => |f t|) {f, -f} = {⟨f, 0, M⟩} := by
  dsimp only
  have hpart : IsPolyPartition M (fun t => |polyOn M (Polynomial.C c) t|)
      [⟨Polynomial.C c, 0, M⟩] := by
    rw [isPolyPartition_iff]
    refine ⟨List.cons_ne_nil _ _, rfl, rfl, List.isChain_singleton _, ?_⟩
    intro pp hpp
    simp only [List.mem_singleton] at hpp; subst hpp
    refine ⟨hM, ?_⟩
    rw [eqOnSubinterval_iff]
    intro t _
    simp [abs_of_nonneg hc]
  have hres := pieces_and_switchpoints_of_compressed hpart (isCompressed_singleton _)
    (S := {Polynomial.C c, -Polynomial.C c})
    (by intro pp hpp; simp only [List.mem_singleton] at hpp; subst hpp; simp)
  have himg : polyOn M '' ({Polynomial.C c, -Polynomial.C c} : Set (Polynomial ℝ)) =
      {polyOn M (Polynomial.C c), -(polyOn M (Polynomial.C c))} := by
    ext g; simp only [mem_image, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨q, rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (map_neg _ _)
    · rintro (rfl | rfl)
      · exact ⟨Polynomial.C c, Or.inl rfl, rfl⟩
      · exact ⟨-Polynomial.C c, Or.inr rfl, map_neg _ _⟩
  rw [himg] at hres
  rw [hres.2.1]
  ext q
  simp only [mem_image, mem_ofPred_eq, List.mem_singleton, mem_singleton_iff]
  constructor
  · rintro ⟨pp, rfl, rfl⟩
    ext <;> simp
  · rintro rfl
    exact ⟨⟨Polynomial.C c, 0, M⟩, rfl, by ext <;> simp⟩

/-- **Lemma 5.4, bullet 2** (`absValueLem`, `main.tex:512-514`):
If `f` is a constant polynomial with value `c < 0` on `[0, M]` (`0 < M`), then
`(-f, [0, M])` is the unique piece of `|f|` based on `{f, -f}`. -/
theorem absValueLem_const_neg {M c : ℝ} (hM : 0 < M) (hc : c < 0) :
    let f := polyOn M (Polynomial.C c)
    pieces M (fun t => |f t|) {f, -f} = {⟨-f, 0, M⟩} := by
  dsimp only
  have hpart : IsPolyPartition M (fun t => |polyOn M (Polynomial.C c) t|)
      [⟨-Polynomial.C c, 0, M⟩] := by
    rw [isPolyPartition_iff]
    refine ⟨List.cons_ne_nil _ _, rfl, rfl, List.isChain_singleton _, ?_⟩
    intro pp hpp
    simp only [List.mem_singleton] at hpp; subst hpp
    refine ⟨hM, ?_⟩
    rw [eqOnSubinterval_iff]
    intro t _
    simp [abs_of_neg hc]
  have hres := pieces_and_switchpoints_of_compressed hpart (isCompressed_singleton _)
    (S := {Polynomial.C c, -Polynomial.C c})
    (by intro pp hpp; simp only [List.mem_singleton] at hpp; subst hpp; simp)
  have himg : polyOn M '' ({Polynomial.C c, -Polynomial.C c} : Set (Polynomial ℝ)) =
      {polyOn M (Polynomial.C c), -(polyOn M (Polynomial.C c))} := by
    ext g; simp only [mem_image, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨q, rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (map_neg _ _)
    · rintro (rfl | rfl)
      · exact ⟨Polynomial.C c, Or.inl rfl, rfl⟩
      · exact ⟨-Polynomial.C c, Or.inr rfl, map_neg _ _⟩
  rw [himg] at hres
  rw [hres.2.1]
  ext q
  simp only [mem_image, mem_ofPred_eq, List.mem_singleton, mem_singleton_iff]
  constructor
  · rintro ⟨pp, rfl, rfl⟩
    ext <;> simp
  · rintro rfl
    exact ⟨⟨-Polynomial.C c, 0, M⟩, rfl, by ext <;> simp⟩

/-- **Lemma 5.4 (unified polynomial absolute-value partition)** (`absValueLem`, `main.tex:505-522`):
For `0 < M` and ANY polynomial `p : Polynomial ℝ` (constant or non-constant) of degree at most `s`,
`|polyOn M p|` is piecewise polynomial based on `{polyOn M p, -(polyOn M p)}` with a compressed
partition `L`, at most `p.natDegree` (`≤ s`) switchpoints, and exactly
`switchpoints.ncard + 1` pieces (computed by `absValueAlg` in `≤ 2 * s + 7` steps). -/
theorem absValueLem_poly {M : ℝ} (hM : 0 < M) (p : Polynomial ℝ) :
    let f := polyOn M p
    IsPiecewiseBasedOn M (fun t => |f t|) {f, -f} ∧
    (switchpoints M (fun t => |f t|) {f, -f}).Finite ∧
    (switchpoints M (fun t => |f t|) {f, -f}).ncard ≤ p.natDegree ∧
    (pieces M (fun t => |f t|) {f, -f}).Finite ∧
    (pieces M (fun t => |f t|) {f, -f}).ncard =
      (switchpoints M (fun t => |f t|) {f, -f}).ncard + 1 ∧
    ∃ L : List PolyPiece,
      IsPolyPartition M (fun t => |f t|) L ∧ IsCompressed L ∧
      (∀ pp ∈ L, pp.poly ∈ ({p, -p} : Set (Polynomial ℝ))) ∧
      L.length = (switchpoints M (fun t => |f t|) {f, -f}).ncard + 1 := by
  classical
  dsimp only
  by_cases hp0 : p = 0
  · subst hp0
    have hpart : IsPolyPartition M (fun t => |polyOn M (0 : Polynomial ℝ) t|) [⟨0, 0, M⟩] := by
      rw [isPolyPartition_iff]
      refine ⟨List.cons_ne_nil _ _, rfl, rfl, List.isChain_singleton _, ?_⟩
      intro pp hpp; simp only [List.mem_singleton] at hpp; subst hpp
      refine ⟨hM, ?_⟩
      rw [eqOnSubinterval_iff]; intro t _; simp
    have hres := pieces_and_switchpoints_of_compressed hpart (isCompressed_singleton _)
      (S := {(0 : Polynomial ℝ), -(0 : Polynomial ℝ)})
      (by intro pp hpp; simp only [List.mem_singleton] at hpp; subst hpp; simp)
    have himg : polyOn M '' ({(0 : Polynomial ℝ), -(0 : Polynomial ℝ)} : Set (Polynomial ℝ)) =
        {polyOn M 0, -(polyOn M 0)} := by
      ext g; simp
    rw [himg] at hres
    have hsw0 : (switchpoints M (fun t => |polyOn M 0 t|) {polyOn M 0, -(polyOn M 0)}).ncard = 0 :=
      hres.2.2.2.2.2
    have hp1 : (pieces M (fun t => |polyOn M 0 t|) {polyOn M 0, -(polyOn M 0)}).ncard = 1 :=
      hres.2.2.2.1
    refine ⟨hres.1, hres.2.2.2.2.1, by omega, hres.2.2.1, by omega,
      [⟨0, 0, M⟩], hpart, isCompressed_singleton _,
      by intro pp hpp; simp only [List.mem_singleton] at hpp; subst hpp; simp,
      by rw [hsw0]; rfl⟩
  · let rootSet : Finset ℝ := p.roots.toFinset.filter (fun x => x ∈ Set.Icc (0 : ℝ) M)
    let roots : List ℝ := rootSet.sort (· ≤ ·)
    have hnodup : roots.Nodup := Finset.sort_nodup ..
    have hsorted : roots.Pairwise (· < ·) := by
      have hle := Finset.pairwise_sort rootSet (· ≤ ·)
      exact List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
        lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij) (fun heq => by
          have := (List.nodup_iff_injective_getElem.mp hnodup)
            (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
          simp at this; omega)
    have hmem : ∀ r ∈ roots, r ∈ Set.Icc (0 : ℝ) M := by
      intro r hr
      have : r ∈ rootSet := (Finset.mem_sort (· ≤ ·)).mp hr
      exact (Finset.mem_filter.mp this).2
    have hcomp : ∀ x ∈ Set.Ioo (0 : ℝ) M, p.eval x = 0 → x ∈ roots := by
      intro x hx hxz
      rw [Finset.mem_sort]
      refine Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hp0).mpr hxz), hx.1.le, hx.2.le⟩
    have halg := absValueAlg_correct hM p hsorted hmem hcomp
    set L := (absValueAlg M p roots).ret
    have hsw_sub : switchpoints M (fun t => |polyOn M p t|) {polyOn M p, -(polyOn M p)} ⊆
        (p.roots.toFinset : Set ℝ) := by
      intro τ hτ
      obtain ⟨hτM, hτz⟩ := switchpoint_abs_eq_zero (continuous_polyOn M p)
        (mem_switchpoints_iff.mp hτ)
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def]
      simpa [polyOn_apply] using hτz
    have hsw_le : (switchpoints M (fun t => |polyOn M p t|)
        {polyOn M p, -(polyOn M p)}).ncard ≤ p.natDegree := by
      calc (switchpoints M (fun t => |polyOn M p t|) {polyOn M p, -(polyOn M p)}).ncard
          ≤ (p.roots.toFinset : Set ℝ).ncard :=
            Set.ncard_le_ncard hsw_sub (Finset.finite_toSet _)
        _ = p.roots.toFinset.card := Set.ncard_coe_finset _
        _ ≤ p.roots.card := Multiset.toFinset_card_le _
        _ ≤ p.natDegree := Polynomial.card_roots' p
    have hL_res := pieces_and_switchpoints_of_compressed halg.1 halg.2.1 halg.2.2.1
    have himg : polyOn M '' ({p, -p} : Set (Polynomial ℝ)) = {polyOn M p, -(polyOn M p)} := by
      ext g; simp only [mem_image, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨q, rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (map_neg _ _)
      · rintro (rfl | rfl)
        · exact ⟨p, Or.inl rfl, rfl⟩
        · exact ⟨-p, Or.inr rfl, map_neg _ _⟩
    rw [himg] at hL_res
    have hLpos : 0 < L.length := List.length_pos_iff.mpr (isPolyPartition_iff.mp halg.1).1
    exact ⟨hL_res.1, halg.2.2.2.2.1, hsw_le, hL_res.2.2.1,
      by rw [hL_res.2.2.2.1, halg.2.2.2.2.2]; omega,
      L, halg.1, halg.2.1, halg.2.2.1, by rw [halg.2.2.2.2.2]; omega⟩

/-- **Lemma 5.4, bullet 3** (`absValueLem`, `main.tex:515-521`):
For a polynomial `p` of degree `s > 0` on `[0, M]` (`0 < M`), `|p|` has at most `s` switchpoints
and, if `r` is its number of switchpoints, at most `r + 1` (in fact exactly `r + 1`) pieces based
on `{p, -p}`, computable by `absValueAlg` in `≤ 2 * s + 7` steps (`Θ(1)` for bounded `s`). -/
theorem absValueLem_nonconst {M : ℝ} (hM : 0 < M) (p : Polynomial ℝ) {s : ℕ}
    (hs : 0 < s) (hdeg : p.natDegree = s) :
    let f := polyOn M p
    (switchpoints M (fun t => |f t|) {f, -f}).Finite ∧
    (switchpoints M (fun t => |f t|) {f, -f}).ncard ≤ s ∧
    (pieces M (fun t => |f t|) {f, -f}).Finite ∧
    (pieces M (fun t => |f t|) {f, -f}).ncard ≤
      (switchpoints M (fun t => |f t|) {f, -f}).ncard + 1 ∧
    ∃ roots : List ℝ,
      roots.length ≤ s ∧
      pieces M (fun t => |f t|) {f, -f} =
        (fun pp => pp.toPiece M) '' {pp | pp ∈ (absValueAlg M p roots).ret} ∧
      (absValueAlg M p roots).time ≤ 2 * s + 7 := by
  classical
  have h := absValueLem_poly hM p
  have hp0 : p ≠ 0 := by intro hz; subst hz; simp at hdeg; omega
  let rootSet : Finset ℝ := p.roots.toFinset.filter (fun x => x ∈ Set.Icc (0 : ℝ) M)
  let roots : List ℝ := rootSet.sort (· ≤ ·)
  have hnodup : roots.Nodup := Finset.sort_nodup ..
  have hsorted : roots.Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort rootSet (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij) (fun heq => by
        have := (List.nodup_iff_injective_getElem.mp hnodup)
          (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
        simp at this; omega)
  have hmem : ∀ r ∈ roots, r ∈ Set.Icc (0 : ℝ) M := fun r hr =>
    (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hr)).2
  have hcomp : ∀ x ∈ Set.Ioo (0 : ℝ) M, p.eval x = 0 → x ∈ roots := fun x hx hxz => by
    rw [Finset.mem_sort]
    exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hp0).mpr hxz), hx.1.le, hx.2.le⟩
  have hlen : roots.length ≤ s := by
    calc roots.length = rootSet.card := Finset.length_sort ..
      _ ≤ p.roots.toFinset.card := Finset.card_filter_le ..
      _ ≤ p.roots.card := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := Polynomial.card_roots' p
      _ = s := hdeg
  have halg := absValueAlg_correct hM p hsorted hmem hcomp
  have htime := (absValueAlg_time_le M p roots).2
  exact ⟨h.2.1, hdeg ▸ h.2.2.1, h.2.2.2.1, le_of_eq h.2.2.2.2.1,
    roots, hlen, halg.2.2.2.1, by omega⟩

end Papers.arxiv_2509_21681

end
