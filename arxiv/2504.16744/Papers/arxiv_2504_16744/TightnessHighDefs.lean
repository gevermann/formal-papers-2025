module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Chimani, Max Ilsen,
   "Traffic-Oblivious Multi-Commodity Flow Network Design", arXiv:2504.16744,
   https://arxiv.org/abs/2504.16744, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2025.32. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16744.TightnessLow
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Network.Excess

/-!
# Construction and Primal–Dual Feasibility for Lemma 3 (`α > 1 / 2`)

Constructs the `(5k + 1)`-vertex simple DAG `tightHighGraph` of Lemma 3
(`th:mcfs_approx_tightness_high`, `main.tex:1418-1490`) for `α ∈ (1/2, 1)` and `k ≥ 1`, proves the
existence of an optimal integral MMCFS solution `O` with `0 < |O| ≤ k^2 + 7k`, and builds the
matching LP primal solution `(x₀, f₀)` and potential-based LP dual certificate `(lam, φ)` with
equal primal and dual objective values across both regimes `α / (1 - α) ≤ 2` and `α / (1 - α) > 2`.
-/

public section

namespace Papers.arxiv_2504_16744

open scoped BigOperators
open TauCeti

/-- The `5k + 1` vertices `X, Y, Z, U, W, {v}` of Lemma 3 (`main.tex:1433-1436`). -/
inductive TightHighVertex (k : ℕ) : Type
  /-- Source vertices `x_i` (`i : Fin k`). -/
  | vx (i : Fin k)
  /-- Intermediate vertices `y_i` (`i : Fin k`). -/
  | vy (i : Fin k)
  /-- Sink vertices `z_i` (`i : Fin k`). -/
  | vz (i : Fin k)
  /-- Bypass-left vertices `u_i` (`i : Fin k`). -/
  | vu (i : Fin k)
  /-- Bypass-right vertices `w_i` (`i : Fin k`). -/
  | vw (i : Fin k)
  /-- Central hub vertex `v`. -/
  | vv
  deriving DecidableEq

/-- Equivalence between `TightHighVertex k` and a 6-fold sum type. -/
@[expose] def tightHighVertexEquiv (k : ℕ) :
    TightHighVertex k ≃ Fin k ⊕ Fin k ⊕ Fin k ⊕ Fin k ⊕ Fin k ⊕ Unit where
  toFun
    | .vx i => Sum.inl i
    | .vy i => Sum.inr (Sum.inl i)
    | .vz i => Sum.inr (Sum.inr (Sum.inl i))
    | .vu i => Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))
    | .vw i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
    | .vv => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
  invFun
    | Sum.inl i => .vx i
    | Sum.inr (Sum.inl i) => .vy i
    | Sum.inr (Sum.inr (Sum.inl i)) => .vz i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => .vu i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => .vw i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) => .vv
  left_inv v := by cases v <;> rfl
  right_inv v := by
    rcases v with _ | _ | _ | _ | _ | u
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · cases u; rfl

/-- Finiteness of `TightHighVertex k`. -/
instance instFintypeTightHighVertex (k : ℕ) : Fintype (TightHighVertex k) :=
  Fintype.ofEquiv _ (tightHighVertexEquiv k).symm

/-- Edge adjacency predicate of the Lemma 3 DAG (`E = E_1 ∪ E_B ∪ E_v ∪ E_XZ`). -/
abbrev tightHighAdj (k : ℕ) : TightHighVertex k → TightHighVertex k → Prop
  | .vx _, .vy _ => True
  | .vx i, .vu j => i = j
  | .vu _, .vv => True
  | .vv, .vw _ => True
  | .vw i, .vz j => i = j
  | .vy i, .vz j => i = j
  | .vx _, .vv => True
  | .vv, .vz _ => True
  | .vx _, .vz _ => True
  | _, _ => False

/-- Decidability of `tightHighAdj k`. -/
instance instDecidableTightHighAdj (k : ℕ) (a b : TightHighVertex k) :
    Decidable (tightHighAdj k a b) := by
  cases a <;> cases b <;> dsimp only [tightHighAdj] <;> infer_instance

/-- Topological layer function `{0, 1, 2, 3, 4}` certifying acyclicity of `tightHighGraph`. -/
@[expose] def tightHighLayer {k : ℕ} : TightHighVertex k → ℕ
  | .vx _ => 0
  | .vy _ => 1
  | .vu _ => 1
  | .vv => 2
  | .vw _ => 3
  | .vz _ => 4

/-- Every edge of `tightHighAdj` strictly increases `tightHighLayer`. -/
theorem tightHighLayer_lt {k : ℕ} {a b : TightHighVertex k} (h : tightHighAdj k a b) :
    tightHighLayer a < tightHighLayer b := by
  cases a <;> cases b <;> simp [tightHighAdj, tightHighLayer] at h ⊢

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Parameter `ε = (1 - α)(2α - 1) / (4k)` for Lemma 3. -/
@[expose] def tightHighEps (α : K) (k : ℕ) : K :=
  (1 - α) * (2 * α - 1) / (4 * (k : K))

/-- Parameter `B = k + 2 / (2α - 1)` for Lemma 3. -/
@[expose] def tightHighB (α : K) (k : ℕ) : K :=
  (k : K) + 2 / (2 * α - 1)

/-- Dual cost `c_v = α / (1 - α)` of edges in `E_v`. -/
@[expose] def tightHighCv (α : K) : K := α / (1 - α)

/-- Dual cost `c_xz = α / (1 - α + ε)` of edges in `E_XZ`. -/
@[expose] def tightHighCxz (α : K) (k : ℕ) : K := α / (1 - α + tightHighEps α k)

/-- Congestion multiplier `L_xy = c_xz - (1 + B⁻¹) > 0` on `X × Y` edges. -/
@[expose] def tightHighLxy (α : K) (k : ℕ) : K :=
  tightHighCxz α k - (1 + (tightHighB α k)⁻¹)

/-- Congestion multiplier `L_uw = max 0 ((c_v - 2) / 2)` on `{x_i u_i, u_i v, v w_j, w_j z_j}`. -/
@[expose] def tightHighLuw (α : K) : K :=
  max 0 ((tightHighCv α - 2) / 2)

/-- Parameter inequalities for `tightHighEps`, `tightHighB`, `tightHighLxy`, and `tightHighLuw`. -/
theorem tightHighParams_spec {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1)
    {k : ℕ} (hk : 0 < k) :
    0 < α ∧ 0 < 1 - α ∧ 0 < tightHighEps α k ∧ 0 < tightHighB α k ∧
    (k : K) ≤ tightHighB α k ∧
    (k : K) * tightHighEps α k < (1 - α) / α ∧
    0 < 1 - α + tightHighEps α k ∧ 1 - α + tightHighEps α k < 1 ∧
    tightHighCxz α k < tightHighCv α ∧
    0 < tightHighLxy α k ∧ 0 ≤ tightHighLuw α ∧
    tightHighCv α ≤ 2 * (1 + tightHighLuw α) := by
  have hα0 : 0 < α := by linarith
  have h1α : 0 < 1 - α := sub_pos.2 hα1
  have hδ : 0 < 2 * α - 1 := by linarith
  have hk_pos : (0 : K) < (k : K) := by exact_mod_cast hk
  have hk_ge1 : (1 : K) ≤ (k : K) := by exact_mod_cast hk
  have hε0 : 0 < tightHighEps α k := by dsimp only [tightHighEps]; positivity
  have hB0 : 0 < tightHighB α k := by dsimp only [tightHighB]; positivity
  have hB_ge_k : (k : K) ≤ tightHighB α k := by
    dsimp only [tightHighB]
    have : 0 < 2 / (2 * α - 1) := by positivity
    linarith
  have hkε_lt : (k : K) * tightHighEps α k < (1 - α) / α := by
    have hmul : (k : K) * tightHighEps α k = (1 - α) * (2 * α - 1) / 4 := by
      dsimp only [tightHighEps]; field_simp [hk_pos.ne']
    rw [hmul, lt_div_iff₀ hα0]
    have h1 : α * (2 * α - 1) < 4 := by nlinarith
    nlinarith
  have hε_le : tightHighEps α k ≤ (2 * α - 1) / 4 := by
    dsimp only [tightHighEps]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hdenom_pos : 0 < 1 - α + tightHighEps α k := by linarith
  have hdenom_lt1 : 1 - α + tightHighEps α k < 1 := by linarith
  have hcxz_lt_cv : tightHighCxz α k < tightHighCv α :=
    div_lt_div_of_pos_left hα0 h1α (by linarith)
  have hLxy0 : 0 < tightHighLxy α k := by
    dsimp only [tightHighLxy]
    have hB_gt : 2 / (2 * α - 1) < tightHighB α k := by dsimp only [tightHighB]; linarith
    have hinv_lt : (tightHighB α k)⁻¹ < (2 * α - 1) / 2 := by
      have h1 : (tightHighB α k)⁻¹ < (2 / (2 * α - 1))⁻¹ :=
        (inv_lt_inv₀ hB0 (by positivity)).2 hB_gt
      rwa [inv_div] at h1
    have hcxz_sub : (3 * (2 * α - 1)) / 4 < tightHighCxz α k - 1 := by
      have heq : tightHighCxz α k - 1 = (2 * α - 1 - tightHighEps α k) /
          (1 - α + tightHighEps α k) := by
        dsimp only [tightHighCxz]; field_simp [hdenom_pos.ne']; ring
      rw [heq, lt_div_iff₀ hdenom_pos]; nlinarith
    linarith
  have hLuw_nn : 0 ≤ tightHighLuw α := le_max_left _ _
  have hcv_le : tightHighCv α ≤ 2 * (1 + tightHighLuw α) := by
    have h := le_max_right (0 : K) ((tightHighCv α - 2) / 2)
    dsimp only [tightHighLuw]; linarith
  exact ⟨hα0, h1α, hε0, hB0, hB_ge_k, hkε_lt, hdenom_pos, hdenom_lt1, hcxz_lt_cv,
    hLxy0, hLuw_nn, hcv_le⟩

/-- The Lemma 3 capacitated DAG for `α ∈ (1/2, 1)` and `k ≥ 1` (`main.tex:1433-1451`). -/
@[expose] def tightHighGraph {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1)
    {k : ℕ} (hk : 0 < k) : CapacitatedDigraph K (TightHighVertex k) where
  Hom a b := PLift (tightHighAdj k a b)
  loopless a := ⟨fun h ↦ lt_irrefl _ (tightHighLayer_lt h.down)⟩
  cap {a b} _ :=
    match a, b with
    | .vy _, .vz _ => tightHighB α k
    | .vx _, .vv => (1 - α) / α
    | .vv, .vz _ => (1 - α) / α
    | .vx _, .vz _ => (1 - α + tightHighEps α k) / α
    | _, _ => 1
  cap_pos {a b} _ := by
    obtain ⟨hα0, h1α, hε0, hB0, _⟩ := tightHighParams_spec hα_half hα1 hk
    cases a <;> cases b <;> dsimp only <;> first | exact zero_lt_one | exact hB0 | positivity

/-- Finiteness of the edge-hom type of `tightHighGraph`. -/
instance instFintypeTightHighHom {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1)
    {k : ℕ} (hk : 0 < k) (a b : TightHighVertex k) :
    Fintype ((tightHighGraph hα_half hα1 hk).Hom a b) := by
  dsimp only [tightHighGraph]; infer_instance

/-- Decidable equality on the edge-hom type of `tightHighGraph`. -/
instance instDecidableEqTightHighHom {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1)
    {k : ℕ} (hk : 0 < k) (a b : TightHighVertex k) :
    DecidableEq ((tightHighGraph hα_half hα1 hk).Hom a b) :=
  fun x y ↦ isTrue (by cases x; cases y; rfl)

/-- Named edge `x_i → y_j` (`E_1`). -/
@[expose] def thXY {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (i j : Fin k) : (tightHighGraph hα_half hα1 hk).Edge := ⟨.vx i, .vy j, ⟨trivial⟩⟩

/-- Named edge `x_i → u_i` (`E_1`). -/
@[expose] def thXU {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (i : Fin k) : (tightHighGraph hα_half hα1 hk).Edge := ⟨.vx i, .vu i, ⟨rfl⟩⟩

/-- Named edge `u_i → v` (`E_1`). -/
@[expose] def thUV {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (i : Fin k) : (tightHighGraph hα_half hα1 hk).Edge := ⟨.vu i, .vv, ⟨trivial⟩⟩

/-- Named edge `v → w_j` (`E_1`). -/
@[expose] def thVW {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (j : Fin k) : (tightHighGraph hα_half hα1 hk).Edge := ⟨.vv, .vw j, ⟨trivial⟩⟩

/-- Named edge `w_j → z_j` (`E_1`). -/
@[expose] def thWZ {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (j : Fin k) : (tightHighGraph hα_half hα1 hk).Edge := ⟨.vw j, .vz j, ⟨rfl⟩⟩

/-- Named edge `y_j → z_j` (`E_B`). -/
@[expose] def thYZ {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (j : Fin k) : (tightHighGraph hα_half hα1 hk).Edge := ⟨.vy j, .vz j, ⟨rfl⟩⟩

/-- Named edge `x_i → v` (`E_v`). -/
@[expose] def thXV {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (i : Fin k) : (tightHighGraph hα_half hα1 hk).Edge := ⟨.vx i, .vv, ⟨trivial⟩⟩

/-- Named edge `v → z_j` (`E_v`). -/
@[expose] def thVZ {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (j : Fin k) : (tightHighGraph hα_half hα1 hk).Edge := ⟨.vv, .vz j, ⟨trivial⟩⟩

/-- Named edge `x_i → z_j` (`E_XZ`). -/
@[expose] def thXZ {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (i j : Fin k) : (tightHighGraph hα_half hα1 hk).Edge := ⟨.vx i, .vz j, ⟨trivial⟩⟩

@[simp] theorem thXY_fst {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (i j : Fin k) : (thXY hα_half hα1 hk i j).1 = .vx i := rfl
@[simp] theorem thXY_snd_fst {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ}
    (hk : 0 < k) (i j : Fin k) : (thXY hα_half hα1 hk i j).2.1 = .vy j := rfl
@[simp] theorem thXU_fst {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (i : Fin k) : (thXU hα_half hα1 hk i).1 = .vx i := rfl
@[simp] theorem thXU_snd_fst {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ}
    (hk : 0 < k) (i : Fin k) : (thXU hα_half hα1 hk i).2.1 = .vu i := rfl
@[simp] theorem thUV_fst {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (i : Fin k) : (thUV hα_half hα1 hk i).1 = .vu i := rfl
@[simp] theorem thUV_snd_fst {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ}
    (hk : 0 < k) (i : Fin k) : (thUV hα_half hα1 hk i).2.1 = .vv := rfl
@[simp] theorem thVW_fst {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (j : Fin k) : (thVW hα_half hα1 hk j).1 = .vv := rfl
@[simp] theorem thVW_snd_fst {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ}
    (hk : 0 < k) (j : Fin k) : (thVW hα_half hα1 hk j).2.1 = .vw j := rfl
@[simp] theorem thWZ_fst {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (j : Fin k) : (thWZ hα_half hα1 hk j).1 = .vw j := rfl
@[simp] theorem thWZ_snd_fst {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ}
    (hk : 0 < k) (j : Fin k) : (thWZ hα_half hα1 hk j).2.1 = .vz j := rfl
@[simp] theorem thYZ_fst {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (j : Fin k) : (thYZ hα_half hα1 hk j).1 = .vy j := rfl
@[simp] theorem thYZ_snd_fst {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ}
    (hk : 0 < k) (j : Fin k) : (thYZ hα_half hα1 hk j).2.1 = .vz j := rfl
@[simp] theorem thXV_fst {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (i : Fin k) : (thXV hα_half hα1 hk i).1 = .vx i := rfl
@[simp] theorem thXV_snd_fst {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ}
    (hk : 0 < k) (i : Fin k) : (thXV hα_half hα1 hk i).2.1 = .vv := rfl
@[simp] theorem thVZ_fst {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (j : Fin k) : (thVZ hα_half hα1 hk j).1 = .vv := rfl
@[simp] theorem thVZ_snd_fst {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ}
    (hk : 0 < k) (j : Fin k) : (thVZ hα_half hα1 hk j).2.1 = .vz j := rfl
@[simp] theorem thXZ_fst {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (i j : Fin k) : (thXZ hα_half hα1 hk i j).1 = .vx i := rfl
@[simp] theorem thXZ_snd_fst {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ}
    (hk : 0 < k) (i j : Fin k) : (thXZ hα_half hα1 hk i j).2.1 = .vz j := rfl

/-- `tightHighGraph` is simple. -/
theorem tightHigh_isSimple {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1)
    {k : ℕ} (hk : 0 < k) : (tightHighGraph hα_half hα1 hk).IsSimple :=
  fun _ _ ↦ ⟨fun a b ↦ by cases a; cases b; rfl⟩

/-- Extensionality for parallel edge witnesses in `tightHighGraph`. -/
theorem tightHigh_edge_ext {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1)
    {k : ℕ} (hk : 0 < k) {a b : TightHighVertex k}
    (h₁ h₂ : (tightHighGraph hα_half hα1 hk).Hom a b) :
    (⟨a, b, h₁⟩ : (tightHighGraph hα_half hα1 hk).Edge) = ⟨a, b, h₂⟩ :=
  congrArg (fun h ↦ (⟨_, _, h⟩ : (tightHighGraph hα_half hα1 hk).Edge))
    ((tightHigh_isSimple hα_half hα1 hk _ _).elim h₁ h₂)

/-- Case-split eliminator over the 9 valid edge families of `tightHighGraph`. -/
private theorem tightHigh_edge_cases {α : K} {hα_half : (1 : K) / 2 < α} {hα1 : α < 1}
    {k : ℕ} {hk : 0 < k} {P : (tightHighGraph hα_half hα1 hk).Edge → Prop}
    (hxy : ∀ i j, P (thXY hα_half hα1 hk i j))
    (hxz : ∀ i j, P (thXZ hα_half hα1 hk i j))
    (hxu : ∀ i, P (thXU hα_half hα1 hk i))
    (hxv : ∀ i, P (thXV hα_half hα1 hk i))
    (hyz : ∀ j, P (thYZ hα_half hα1 hk j))
    (huv : ∀ i, P (thUV hα_half hα1 hk i))
    (hwz : ∀ j, P (thWZ hα_half hα1 hk j))
    (hvz : ∀ j, P (thVZ hα_half hα1 hk j))
    (hvw : ∀ j, P (thVW hα_half hα1 hk j))
    (e : (tightHighGraph hα_half hα1 hk).Edge) : P e := by
  rcases e with ⟨u, v, ⟨h⟩⟩
  match u, v, h with
  | .vx i, .vy j, _ => exact hxy i j
  | .vx i, .vz j, _ => exact hxz i j
  | .vx i, .vu _, rfl => exact hxu i
  | .vx i, .vv, _ => exact hxv i
  | .vy j, .vz _, rfl => exact hyz j
  | .vu i, .vv, _ => exact huv i
  | .vw j, .vz _, rfl => exact hwz j
  | .vv, .vz j, _ => exact hvz j
  | .vv, .vw j, _ => exact hvw j

/-- Edge equality in `tightHighGraph` reduces to equality of endpoints. -/
private theorem tightHigh_edge_eq_iff {α : K} {hα_half : (1 : K) / 2 < α} {hα1 : α < 1}
    {k : ℕ} {hk : 0 < k} (a b : (tightHighGraph hα_half hα1 hk).Edge) :
    a = b ↔ a.1 = b.1 ∧ a.2.1 = b.2.1 := by
  refine ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩, ?_⟩
  rcases a with ⟨u₁, v₁, h₁⟩; rcases b with ⟨u₂, v₂, h₂⟩
  rintro ⟨rfl, rfl⟩
  exact tightHigh_edge_ext hα_half hα1 hk h₁ h₂

/-- `tightHighGraph` is a DAG. -/
theorem tightHigh_isDAG {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1)
    {k : ℕ} (hk : 0 < k) : (tightHighGraph hα_half hα1 hk).IsDAG := by
  intro v hv
  have hlt : ∀ {a b : TightHighVertex k},
      (tightHighGraph hα_half hα1 hk).StrictReachableIn Set.univ a b →
        tightHighLayer a < tightHighLayer b := by
    intro a b hab
    induction hab with
    | single h => rcases h with ⟨e, -⟩; exact tightHighLayer_lt e.down
    | tail _ h ih => rcases h with ⟨e, -⟩; exact lt_trans ih (tightHighLayer_lt e.down)
  exact lt_irrefl _ (hlt hv)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Vertex sum expansion over the `5k + 1` vertices of `TightHighVertex k`. -/
theorem tightHigh_sum_vertex {k : ℕ} (F : TightHighVertex k → K) :
    ∑ v : TightHighVertex k, F v =
      (∑ i : Fin k, F (.vx i)) + (∑ i : Fin k, F (.vy i)) + (∑ i : Fin k, F (.vz i)) +
      (∑ i : Fin k, F (.vu i)) + (∑ i : Fin k, F (.vw i)) + F .vv := by
  rw [Fintype.sum_equiv (tightHighVertexEquiv k) F
    (fun s ↦ F ((tightHighVertexEquiv k).symm s)) (fun _ ↦ by simp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, tightHighVertexEquiv,
    Equiv.coe_fn_symm_mk]
  ring

/-- Edge sum expansion over the 9 edge classes of `tightHighGraph`. -/
theorem tightHigh_sum_edge {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1)
    {k : ℕ} (hk : 0 < k) (g : (tightHighGraph hα_half hα1 hk).Edge → K) :
    ∑ e : (tightHighGraph hα_half hα1 hk).Edge, g e =
      (∑ i : Fin k, ∑ j : Fin k, g (thXY hα_half hα1 hk i j)) +
      (∑ i : Fin k, g (thXU hα_half hα1 hk i)) +
      (∑ i : Fin k, g (thUV hα_half hα1 hk i)) +
      (∑ j : Fin k, g (thVW hα_half hα1 hk j)) +
      (∑ j : Fin k, g (thWZ hα_half hα1 hk j)) +
      (∑ j : Fin k, g (thYZ hα_half hα1 hk j)) +
      (∑ i : Fin k, g (thXV hα_half hα1 hk i)) +
      (∑ j : Fin k, g (thVZ hα_half hα1 hk j)) +
      (∑ i : Fin k, ∑ j : Fin k, g (thXZ hα_half hα1 hk i j)) := by
  have hsimp := tightHigh_isSimple hα_half hα1 hk
  have hhom : ∀ (a b : TightHighVertex k) (p : tightHighAdj k a b),
      ∑ h : (tightHighGraph hα_half hα1 hk).Hom a b, g ⟨a, b, h⟩ = g ⟨a, b, ⟨p⟩⟩ := fun a b p ↦
    Finset.sum_eq_single ⟨p⟩
      (fun h _ hne ↦ absurd ((hsimp _ _).elim h ⟨p⟩) hne)
      (fun hm ↦ absurd (Finset.mem_univ _) hm)
  have hhom0 : ∀ (a b : TightHighVertex k), ¬ tightHighAdj k a b →
      ∑ h : (tightHighGraph hα_half hα1 hk).Hom a b, g ⟨a, b, h⟩ = 0 := fun a b hnot ↦
    Finset.sum_eq_zero fun h _ ↦ absurd h.down hnot
  rw [Fintype.sum_sigma, tightHigh_sum_vertex]
  have hvx : ∀ i : Fin k, ∑ r : Σ b, (tightHighGraph hα_half hα1 hk).Hom (.vx i) b, g ⟨.vx i, r⟩ =
      (∑ j, g (thXY hα_half hα1 hk i j)) + (∑ j, g (thXZ hα_half hα1 hk i j)) +
      g (thXU hα_half hα1 hk i) + g (thXV hα_half hα1 hk i) := fun i ↦ by
    rw [Fintype.sum_sigma, tightHigh_sum_vertex]
    simp only [hhom0 (.vx i) (.vx _) (by simp [tightHighAdj]),
      hhom0 (.vx i) (.vw _) (by simp [tightHighAdj]),
      hhom (.vx i) (.vy _) trivial, hhom (.vx i) (.vz _) trivial, hhom (.vx i) .vv trivial,
      Finset.sum_const_zero]
    have hu : ∑ j : Fin k, ∑ h : (tightHighGraph hα_half hα1 hk).Hom (.vx i) (.vu j),
        g ⟨.vx i, .vu j, h⟩ = g (thXU hα_half hα1 hk i) := by
      rw [Finset.sum_eq_single i]
      · exact hhom _ _ rfl
      · intro j _ hne; exact hhom0 _ _ (fun h ↦ hne h.symm)
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hu]; dsimp only [thXY, thXU, thXV, thXZ]; ring
  have hvy : ∀ i : Fin k, ∑ r : Σ b, (tightHighGraph hα_half hα1 hk).Hom (.vy i) b, g ⟨.vy i, r⟩ =
      g (thYZ hα_half hα1 hk i) := fun i ↦ by
    rw [Fintype.sum_sigma, tightHigh_sum_vertex]
    simp only [hhom0 (.vy i) (.vx _) (by simp [tightHighAdj]),
      hhom0 (.vy i) (.vy _) (by simp [tightHighAdj]),
      hhom0 (.vy i) (.vu _) (by simp [tightHighAdj]),
      hhom0 (.vy i) (.vw _) (by simp [tightHighAdj]),
      hhom0 (.vy i) .vv (by simp [tightHighAdj]), Finset.sum_const_zero]
    have hz : ∑ j : Fin k, ∑ h : (tightHighGraph hα_half hα1 hk).Hom (.vy i) (.vz j),
        g ⟨.vy i, .vz j, h⟩ = g (thYZ hα_half hα1 hk i) := by
      rw [Finset.sum_eq_single i]
      · exact hhom _ _ rfl
      · intro j _ hne; exact hhom0 _ _ (fun h ↦ hne h.symm)
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hz]; ring
  have hvz : ∀ i : Fin k, ∑ r : Σ b, (tightHighGraph hα_half hα1 hk).Hom (.vz i) b, g ⟨.vz i, r⟩ =
      0 := fun i ↦ by
    rw [Fintype.sum_sigma]
    exact Finset.sum_eq_zero fun b _ ↦ hhom0 _ _ (by cases b <;> simp [tightHighAdj])
  have hvu : ∀ i : Fin k, ∑ r : Σ b, (tightHighGraph hα_half hα1 hk).Hom (.vu i) b, g ⟨.vu i, r⟩ =
      g (thUV hα_half hα1 hk i) := fun i ↦ by
    rw [Fintype.sum_sigma, tightHigh_sum_vertex]
    simp only [hhom0 (.vu i) (.vx _) (by simp [tightHighAdj]),
      hhom0 (.vu i) (.vy _) (by simp [tightHighAdj]),
      hhom0 (.vu i) (.vz _) (by simp [tightHighAdj]),
      hhom0 (.vu i) (.vu _) (by simp [tightHighAdj]),
      hhom0 (.vu i) (.vw _) (by simp [tightHighAdj]),
      hhom (.vu i) .vv trivial, Finset.sum_const_zero]
    dsimp only [thUV]; ring
  have hvw : ∀ i : Fin k, ∑ r : Σ b, (tightHighGraph hα_half hα1 hk).Hom (.vw i) b, g ⟨.vw i, r⟩ =
      g (thWZ hα_half hα1 hk i) := fun i ↦ by
    rw [Fintype.sum_sigma, tightHigh_sum_vertex]
    simp only [hhom0 (.vw i) (.vx _) (by simp [tightHighAdj]),
      hhom0 (.vw i) (.vy _) (by simp [tightHighAdj]),
      hhom0 (.vw i) (.vu _) (by simp [tightHighAdj]),
      hhom0 (.vw i) (.vw _) (by simp [tightHighAdj]),
      hhom0 (.vw i) .vv (by simp [tightHighAdj]), Finset.sum_const_zero]
    have hz : ∑ j : Fin k, ∑ h : (tightHighGraph hα_half hα1 hk).Hom (.vw i) (.vz j),
        g ⟨.vw i, .vz j, h⟩ = g (thWZ hα_half hα1 hk i) := by
      rw [Finset.sum_eq_single i]
      · exact hhom _ _ rfl
      · intro j _ hne; exact hhom0 _ _ (fun h ↦ hne h.symm)
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hz]; ring
  have hvv : ∑ r : Σ b, (tightHighGraph hα_half hα1 hk).Hom .vv b, g ⟨.vv, r⟩ =
      (∑ j, g (thVZ hα_half hα1 hk j)) + (∑ j, g (thVW hα_half hα1 hk j)) := by
    rw [Fintype.sum_sigma, tightHigh_sum_vertex]
    simp only [hhom0 .vv (.vx _) (by simp [tightHighAdj]),
      hhom0 .vv (.vy _) (by simp [tightHighAdj]),
      hhom0 .vv (.vu _) (by simp [tightHighAdj]),
      hhom0 .vv .vv (by simp [tightHighAdj]),
      hhom .vv (.vz _) trivial, hhom .vv (.vw _) trivial, Finset.sum_const_zero]
    dsimp only [thVZ, thVW]; ring
  simp only [hvx, hvy, hvz, hvu, hvw, hvv, Finset.sum_add_distrib, Finset.sum_const_zero]
  ring

/-- Two-hop path flow conservation helper on `tightHighGraph`. -/
private theorem tightHigh_twoHop_cons {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1)
    {k : ℕ} (hk : 0 < k) (e₁ e₂ : (tightHighGraph hα_half hα1 hk).Edge) (d : K)
    (hmid : e₁.2.1 = e₂.1) :
    (tightHighGraph hα_half hα1 hk).FlowConserves e₁.1 e₂.2.1 d
      (fun a ↦ CapacitatedDigraph.singleEdgeFlow e₁ d a +
        CapacitatedDigraph.singleEdgeFlow e₂ d a) := by
  let G := tightHighGraph hα_half hα1 hk
  rcases e₁ with ⟨u₁, v₁, h₁⟩; rcases e₂ with ⟨u₂, v₂, h₂⟩
  dsimp only at hmid ⊢
  subst hmid
  intro v
  have h1 := G.flowConserves_singleEdgeFlow ⟨u₁, v₁, h₁⟩ d v
  have h2 := G.flowConserves_singleEdgeFlow ⟨v₁, v₂, h₂⟩ d v
  rw [excessAt_def] at h1 h2 ⊢
  simp only [CapacitatedDigraph.toAssignment_apply] at h1 h2
  change (∑ w, ∑ h : G.Hom w v, (_ + _)) - (∑ w, ∑ h : G.Hom v w, (_ + _)) = _
  simp_rw [Finset.sum_add_distrib]
  have hne1 : u₁ ≠ v₁ := G.src_ne_tgt ⟨u₁, v₁, h₁⟩
  have hne2 : v₁ ≠ v₂ := G.src_ne_tgt ⟨v₁, v₂, h₂⟩
  have hne12 : u₁ ≠ v₂ := fun heq ↦
    lt_irrefl _ (lt_trans (tightHighLayer_lt h₁.down) (heq ▸ tightHighLayer_lt h₂.down))
  by_cases hv1 : v = u₁
  · subst hv1; simp only [hne1, hne12, ↓reduceIte] at h1 h2 ⊢; linarith
  · by_cases hvm : v = v₁
    · subst hvm; simp only [hne1.symm, hne2, ↓reduceIte] at h1 h2 ⊢; linarith
    · by_cases hv2 : v = v₂
      · subst hv2; simp only [hv1, hvm, ↓reduceIte] at h1 h2 ⊢; linarith
      · simp only [hv1, hvm, hv2, ↓reduceIte] at h1 h2 ⊢; linarith

/-- Part 1 of Lemma 3: `tightHighGraph` admits an optimal integral MMCFS solution `O` with
`0 < |O| ≤ k^2 + 7k` (certified by the feasible solution `E_1 ∪ E_B ∪ E_v`). -/
theorem tightHigh_exists_opt_integral {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1)
    {k : ℕ} (hk : 0 < k) :
    ∃ O : Finset (tightHighGraph hα_half hα1 hk).Edge,
      (tightHighGraph hα_half hα1 hk).IsMMCFSOptimal (by linarith : 0 ≤ α) O ∧
      0 < O.card ∧ O.card ≤ k * k + 7 * k := by
  classical
  obtain ⟨hα0, h1α, hε0, hB0, hB_ge_k, hkε_lt, _⟩ := tightHighParams_spec hα_half hα1 hk
  let G := tightHighGraph hα_half hα1 hk
  have hEdge_ext := @tightHigh_edge_ext K _ _ _ α hα_half hα1 k hk
  let E_feas : Finset G.Edge := Finset.univ.filter fun e : G.Edge ↦
    match e.1, e.2.1 with
    | .vx _, .vz _ => False
    | _, _ => True
  have hEfeas_card : E_feas.card ≤ k * k + 7 * k := by
    have hsum1 : (E_feas.card : K) = ∑ e : G.Edge, if e ∈ E_feas then (1 : K) else 0 := by simp
    rw [tightHigh_sum_edge] at hsum1
    have hval : (E_feas.card : K) = (k : K) * (k : K) + 7 * (k : K) := by
      simp only [E_feas, Finset.mem_filter, Finset.mem_univ, true_and, thXY, thXU, thUV, thVW,
        thWZ, thYZ, thXV, thVZ, thXZ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum1
      linarith
    have hnat : (E_feas.card : K) = ((k * k + 7 * k : ℕ) : K) := by push_cast; exact hval
    exact le_of_eq (Nat.cast_injective hnat)
  have hsf_nn : ∀ (e : G.Edge) {d : K}, 0 ≤ d → ∀ a,
      0 ≤ CapacitatedDigraph.singleEdgeFlow e d a := fun _ _ hd a ↦
    CapacitatedDigraph.singleEdgeFlow_nonneg hd a
  have hsum_eq1 : ∀ (i : Fin k) (val : K),
      ∑ r : Fin k, (if i = r then val else 0) = val := fun i val ↦ by
    simp
  have hsum_eq2 : ∀ (i j : Fin k) (val : K),
      ∑ i' : Fin k, ∑ j' : Fin k, (if i = i' ∧ j = j' then val else 0) = val := fun i j val ↦ by
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hne; exact Finset.sum_eq_zero fun j' _ ↦ by
        have : ¬ (i = i' ∧ j = j') := fun h ↦ hne h.1.symm
        simp [this]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  have hEfeas_feas : G.IsMMCFSFeasible hα0.le (E_feas : Set G.Edge) := by
    rw [G.isMMCFSFeasible_iff_isEdgeRoutableIn hα0.le (E_feas : Set G.Edge)]
    let fI : G.Edge → G.Edge → K := fun c a ↦
      match c.1, c.2.1 with
      | .vx i, .vv =>
          CapacitatedDigraph.singleEdgeFlow (thXU hα_half hα1 hk i) (1 - α) a +
          CapacitatedDigraph.singleEdgeFlow (thUV hα_half hα1 hk i) (1 - α) a
      | .vv, .vz j =>
          CapacitatedDigraph.singleEdgeFlow (thVW hα_half hα1 hk j) (1 - α) a +
          CapacitatedDigraph.singleEdgeFlow (thWZ hα_half hα1 hk j) (1 - α) a
      | .vx i, .vz j =>
          (CapacitatedDigraph.singleEdgeFlow (thXY hα_half hα1 hk i j) (1 - α) a +
            CapacitatedDigraph.singleEdgeFlow (thYZ hα_half hα1 hk j) (1 - α) a) +
          (CapacitatedDigraph.singleEdgeFlow (thXV hα_half hα1 hk i) (tightHighEps α k) a +
            CapacitatedDigraph.singleEdgeFlow (thVZ hα_half hα1 hk j) (tightHighEps α k) a)
      | _, _ => CapacitatedDigraph.singleEdgeFlow c (α * G.ecap c) a
    refine ⟨fI,
      fun c a ↦ tightHigh_edge_cases (P := fun c ↦ 0 ≤ fI c a)
        (fun i j ↦ hsf_nn _ (mul_nonneg hα0.le (G.ecap_pos _).le) a)
        (fun i j ↦ add_nonneg (add_nonneg (hsf_nn _ h1α.le a) (hsf_nn _ h1α.le a))
          (add_nonneg (hsf_nn _ hε0.le a) (hsf_nn _ hε0.le a)))
        (fun i ↦ hsf_nn _ (mul_nonneg hα0.le (G.ecap_pos _).le) a)
        (fun i ↦ add_nonneg (hsf_nn _ h1α.le a) (hsf_nn _ h1α.le a))
        (fun j ↦ hsf_nn _ (mul_nonneg hα0.le (G.ecap_pos _).le) a)
        (fun i ↦ hsf_nn _ (mul_nonneg hα0.le (G.ecap_pos _).le) a)
        (fun j ↦ hsf_nn _ (mul_nonneg hα0.le (G.ecap_pos _).le) a)
        (fun j ↦ add_nonneg (hsf_nn _ h1α.le a) (hsf_nn _ h1α.le a))
        (fun j ↦ hsf_nn _ (mul_nonneg hα0.le (G.ecap_pos _).le) a) c,
      fun c ↦ ?_, fun a ↦ ?_, fun a ha c ↦ ?_⟩
    · refine tightHigh_edge_cases
        (P := fun c ↦ G.FlowConserves c.1 c.2.1 (α * G.ecap c) (fI c))
        (fun _ _ ↦ G.flowConserves_singleEdgeFlow _ _)
        (fun i j ↦ ?_)
        (fun _ ↦ G.flowConserves_singleEdgeFlow _ _)
        (fun i ↦ ?_)
        (fun _ ↦ G.flowConserves_singleEdgeFlow _ _)
        (fun _ ↦ G.flowConserves_singleEdgeFlow _ _)
        (fun _ ↦ G.flowConserves_singleEdgeFlow _ _)
        (fun j ↦ ?_)
        (fun _ ↦ G.flowConserves_singleEdgeFlow _ _) c
      · have hcap_xz : α * G.ecap (thXZ hα_half hα1 hk i j) = (1 - α) + tightHighEps α k := by
          change α * ((1 - α + tightHighEps α k) / α) = _; field_simp [hα0.ne']
        rw [hcap_xz]
        intro w
        have h1 := tightHigh_twoHop_cons hα_half hα1 hk (thXY hα_half hα1 hk i j)
          (thYZ hα_half hα1 hk j) (1 - α) rfl w
        have h2 := tightHigh_twoHop_cons hα_half hα1 hk (thXV hα_half hα1 hk i)
          (thVZ hα_half hα1 hk j) (tightHighEps α k) rfl w
        rw [excessAt_def] at h1 h2 ⊢
        simp only [CapacitatedDigraph.toAssignment_apply] at h1 h2
        change (∑ y, ∑ e : G.Hom y w, (_ + _)) - (∑ y, ∑ e : G.Hom w y, (_ + _)) = _
        simp_rw [Finset.sum_add_distrib] at h1 h2 ⊢
        by_cases hw1 : w = .vx i
        · subst hw1
          simp only [thXY, thYZ, thXV, thVZ, thXZ, ↓reduceIte, reduceCtorEq] at h1 h2 ⊢; linarith
        · by_cases hw2 : w = .vz j
          · subst hw2
            simp only [thXY, thYZ, thXV, thVZ, thXZ, hw1, ↓reduceIte] at h1 h2 ⊢; linarith
          · simp only [thXY, thYZ, thXV, thVZ, thXZ, hw1, hw2, ↓reduceIte] at h1 h2 ⊢; linarith
      · have hcap_xv : α * G.ecap (thXV hα_half hα1 hk i) = 1 - α := by
          change α * ((1 - α) / α) = _; field_simp [hα0.ne']
        rw [hcap_xv]; exact tightHigh_twoHop_cons hα_half hα1 hk _ _ (1 - α) rfl
      · have hcap_vz : α * G.ecap (thVZ hα_half hα1 hk j) = 1 - α := by
          change α * ((1 - α) / α) = _; field_simp [hα0.ne']
        rw [hcap_vz]; exact tightHigh_twoHop_cons hα_half hα1 hk _ _ (1 - α) rfl
    · refine tightHigh_edge_cases (P := fun a ↦ ∑ c, fI c a ≤ G.ecap a)
        (fun i j ↦ ?_) (fun i j ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) (fun j ↦ ?_)
        (fun i ↦ ?_) (fun j ↦ ?_) (fun j ↦ ?_) (fun j ↦ ?_) a
      · rw [tightHigh_sum_edge]
        simp only [fI, CapacitatedDigraph.singleEdgeFlow_eq_ite, tightHigh_edge_eq_iff, thXY, thXU,
          thUV, thVW, thWZ, thYZ, thXV, thVZ, thXZ, TightHighVertex.vx.injEq,
          TightHighVertex.vy.injEq, reduceCtorEq, and_false, ↓reduceIte, add_zero,
          Finset.sum_const_zero]
        simp only [G, tightHighGraph, CapacitatedDigraph.ecap_mk, mul_one, hsum_eq2]; linarith
      · rw [tightHigh_sum_edge]
        simp only [fI, CapacitatedDigraph.singleEdgeFlow_eq_ite, tightHigh_edge_eq_iff, thXY, thXU,
          thUV, thVW, thWZ, thYZ, thXV, thVZ, thXZ, reduceCtorEq, false_and, and_false, ↓reduceIte,
          add_zero, Finset.sum_const_zero]
        exact (G.ecap_pos _).le
      · rw [tightHigh_sum_edge]
        simp only [fI, CapacitatedDigraph.singleEdgeFlow_eq_ite, tightHigh_edge_eq_iff, thXY, thXU,
          thUV, thVW, thWZ, thYZ, thXV, thVZ, thXZ, TightHighVertex.vx.injEq,
          TightHighVertex.vu.injEq, and_self, reduceCtorEq, and_false, ↓reduceIte, add_zero,
          zero_add, Finset.sum_const_zero]
        simp only [G, tightHighGraph, CapacitatedDigraph.ecap_mk, mul_one, hsum_eq1]; linarith
      · rw [tightHigh_sum_edge]
        simp only [fI, CapacitatedDigraph.singleEdgeFlow_eq_ite, tightHigh_edge_eq_iff, thXY, thXU,
          thUV, thVW, thWZ, thYZ, thXV, thVZ, thXZ, TightHighVertex.vx.injEq, and_true,
          reduceCtorEq, and_false, ↓reduceIte, add_zero, zero_add, Finset.sum_const_zero]
        have h1 : (∑ i' : Fin k, ∑ _j' : Fin k, if i = i' then tightHighEps α k else 0) =
            (k : K) * tightHighEps α k := by
          rw [Finset.sum_eq_single i]
          · simp [Finset.sum_const, nsmul_eq_mul]
          · intro i' _ hne; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hne.symm]
          · intro hm; exact absurd (Finset.mem_univ i) hm
        rw [h1]; exact hkε_lt.le
      · rw [tightHigh_sum_edge]
        simp only [fI, CapacitatedDigraph.singleEdgeFlow_eq_ite, tightHigh_edge_eq_iff, thXY, thXU,
          thUV, thVW, thWZ, thYZ, thXV, thVZ, thXZ, TightHighVertex.vy.injEq,
          TightHighVertex.vz.injEq, and_self, reduceCtorEq, false_and, ↓reduceIte, add_zero,
          zero_add, Finset.sum_const_zero]
        simp only [G, tightHighGraph, CapacitatedDigraph.ecap_mk, hsum_eq1, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        nlinarith
      · rw [tightHigh_sum_edge]
        simp only [fI, CapacitatedDigraph.singleEdgeFlow_eq_ite, tightHigh_edge_eq_iff, thXY, thXU,
          thUV, thVW, thWZ, thYZ, thXV, thVZ, thXZ, TightHighVertex.vu.injEq, and_true,
          reduceCtorEq, false_and, ↓reduceIte, add_zero, zero_add, Finset.sum_const_zero]
        simp only [G, tightHighGraph, CapacitatedDigraph.ecap_mk, mul_one, hsum_eq1]; linarith
      · rw [tightHigh_sum_edge]
        simp only [fI, CapacitatedDigraph.singleEdgeFlow_eq_ite, tightHigh_edge_eq_iff, thXY, thXU,
          thUV, thVW, thWZ, thYZ, thXV, thVZ, thXZ, TightHighVertex.vw.injEq,
          TightHighVertex.vz.injEq, and_self, reduceCtorEq, false_and, ↓reduceIte, add_zero,
          zero_add, Finset.sum_const_zero]
        simp only [G, tightHighGraph, CapacitatedDigraph.ecap_mk, mul_one, hsum_eq1]; linarith
      · rw [tightHigh_sum_edge]
        simp only [fI, CapacitatedDigraph.singleEdgeFlow_eq_ite, tightHigh_edge_eq_iff, thXY, thXU,
          thUV, thVW, thWZ, thYZ, thXV, thVZ, thXZ, TightHighVertex.vz.injEq, true_and,
          reduceCtorEq, false_and, and_false, ↓reduceIte, add_zero, zero_add, Finset.sum_const_zero,
          hsum_eq1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact hkε_lt.le
      · rw [tightHigh_sum_edge]
        simp only [fI, CapacitatedDigraph.singleEdgeFlow_eq_ite, tightHigh_edge_eq_iff, thXY, thXU,
          thUV, thVW, thWZ, thYZ, thXV, thVZ, thXZ, TightHighVertex.vw.injEq, true_and,
          reduceCtorEq, and_false, ↓reduceIte, add_zero, zero_add, Finset.sum_const_zero]
        simp only [G, tightHighGraph, CapacitatedDigraph.ecap_mk, mul_one, hsum_eq1]; linarith
    · rcases a with ⟨ua, va, ha'⟩
      have hxz : ∃ i j, ua = .vx i ∧ va = .vz j := by
        cases ua <;> cases va <;>
          simp only [Finset.mem_coe, E_feas, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        all_goals try exact absurd trivial ha
        exact ⟨_, _, rfl, rfl⟩
      rcases hxz with ⟨i, j, rfl, rfl⟩
      refine tightHigh_edge_cases (P := fun c ↦ fI c ⟨.vx i, .vz j, ha'⟩ = 0)
        (fun _ _ ↦ ?_) (fun _ _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_)
        (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_) c
      all_goals simp only [fI, CapacitatedDigraph.singleEdgeFlow_eq_ite, tightHigh_edge_eq_iff,
        thXY, thXU, thUV, thVW, thWZ, thYZ, thXV, thVZ, thXZ, reduceCtorEq, false_and, and_false,
        ↓reduceIte, add_zero]
  let FeasSet : Finset (Finset G.Edge) :=
    Finset.univ.filter fun A ↦ G.IsMMCFSFeasible hα0.le (A : Set G.Edge)
  have hFeas_ne : FeasSet.Nonempty := ⟨E_feas, Finset.mem_filter.2 ⟨Finset.mem_univ _, hEfeas_feas⟩⟩
  obtain ⟨O, hO_mem, hO_min⟩ := Finset.exists_min_image FeasSet Finset.card hFeas_ne
  have hO_feas : G.IsMMCFSFeasible hα0.le (O : Set G.Edge) := (Finset.mem_filter.1 hO_mem).2
  have hO_opt : G.IsMMCFSOptimal hα0.le O :=
    ⟨hO_feas, fun A hA ↦ hO_min A (Finset.mem_filter.2 ⟨Finset.mem_univ _, hA⟩)⟩
  have hO_le : O.card ≤ k * k + 7 * k :=
    (hO_min E_feas (Finset.mem_filter.2 ⟨Finset.mem_univ _, hEfeas_feas⟩)).trans hEfeas_card
  have hO_pos : 0 < O.card := by
    by_contra h0
    have hO_emp : O = ∅ := Finset.card_eq_zero.1 (by omega)
    rw [hO_emp, Finset.coe_empty, G.isMMCFSFeasible_iff_isEdgeRoutableIn hα0.le ∅] at hO_feas
    obtain ⟨fA, hfA_nn, hfA_cons, _, hfA_supp⟩ := hO_feas
    let c0 := thXY hα_half hα1 hk ⟨0, hk⟩ ⟨0, hk⟩
    have hreach := G.reachableIn_of_flowConserves_pos (mul_pos hα0 (G.ecap_pos c0))
      (hfA_nn c0) (hfA_cons c0) (fun a ha ↦ hfA_supp a ha c0)
    rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨_, ⟨_, hmem⟩, _⟩
    · exact G.src_ne_tgt c0 heq
    · exact hmem
  exact ⟨O, hO_opt, hO_pos, hO_le⟩

/-- Unified dual edge-congestion multiplier `lam` for Lemma 3. -/
@[expose] def tightHighLam {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1)
    {k : ℕ} (hk : 0 < k) (e : (tightHighGraph hα_half hα1 hk).Edge) : K :=
  match e.1, e.2.1 with
  | .vx _, .vy _ => tightHighLxy α k
  | .vx _, .vu _ => tightHighLuw α
  | .vu _, .vv => tightHighLuw α
  | .vv, .vw _ => tightHighLuw α
  | .vw _, .vz _ => tightHighLuw α
  | _, _ => 0

theorem tightHighLam_xy {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (i j : Fin k) : tightHighLam hα_half hα1 hk (thXY hα_half hα1 hk i j) = tightHighLxy α k := rfl
theorem tightHighLam_yz {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (j : Fin k) : tightHighLam hα_half hα1 hk (thYZ hα_half hα1 hk j) = 0 := rfl
theorem tightHighLam_xz {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (i j : Fin k) : tightHighLam hα_half hα1 hk (thXZ hα_half hα1 hk i j) = 0 := rfl
theorem tightHighLam_xv {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (i : Fin k) : tightHighLam hα_half hα1 hk (thXV hα_half hα1 hk i) = 0 := rfl
theorem tightHighLam_vz {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (j : Fin k) : tightHighLam hα_half hα1 hk (thVZ hα_half hα1 hk j) = 0 := rfl
theorem tightHighLam_wz {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (j : Fin k) : tightHighLam hα_half hα1 hk (thWZ hα_half hα1 hk j) = tightHighLuw α := rfl

theorem tightHighLxy_add_inv_B (α : K) (k : ℕ) :
    1 + tightHighLxy α k + (tightHighB α k)⁻¹ = tightHighCxz α k := by
  dsimp only [tightHighLxy]; ring

/-- Per-commodity vertex potentials `φ` certifying the Lemma 3 LP dual lower bound. -/
@[expose] def tightHighPhi {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1)
    {k : ℕ} (hk : 0 < k) (c : (tightHighGraph hα_half hα1 hk).Edge) : TightHighVertex k → K :=
  match c.1, c.2.1 with
  | .vu _, .vv => fun v ↦ match v with | .vu _ => -(1 + tightHighLuw α) | _ => 0
  | .vw _, .vz _ => fun v ↦ match v with | .vw _ => -(1 + tightHighLuw α) | _ => 0
  | .vv, .vz _ => fun v ↦
      match v with
      | .vv => 0
      | .vw _ => 1 + tightHighLuw α
      | _ => tightHighCv α
  | _, _ => fun v ↦
      match v with
      | .vx _ => 0
      | .vy _ => 1 + tightHighLxy α k
      | .vu _ => 1 + tightHighLuw α
      | .vv => tightHighCv α
      | .vw _ => tightHighCv α + (1 + tightHighLuw α)
      | .vz _ => tightHighCxz α k

theorem tightHighPhi_xz_vv {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (i j : Fin k) : tightHighPhi hα_half hα1 hk (thXZ hα_half hα1 hk i j) .vv =
    tightHighCv α := rfl
theorem tightHighPhi_xz_vw {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (i j r : Fin k) : tightHighPhi hα_half hα1 hk (thXZ hα_half hα1 hk i j) (.vw r) =
    tightHighCv α + (1 + tightHighLuw α) := rfl
theorem tightHighPhi_xz_vz {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (i j r : Fin k) : tightHighPhi hα_half hα1 hk (thXZ hα_half hα1 hk i j) (.vz r) =
    tightHighCxz α k := rfl

/-- Primal LP edge weights `x₀` for Lemma 3 (matching `tightHighLam`/`tightHighPhi` in both
regimes `c_v ≤ 2` and `2 < c_v`). -/
@[expose] noncomputable def tightHighPrimalX {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1)
    {k : ℕ} (hk : 0 < k) (e : (tightHighGraph hα_half hα1 hk).Edge) : K :=
  match e.1, e.2.1 with
  | .vx _, .vy _ => 1
  | .vy _, .vz _ => α + (k : K) * (1 - α) / tightHighB α k
  | .vx _, .vz _ => α * tightHighEps α k / (1 - α + tightHighEps α k)
  | .vx _, .vu _ => if tightHighCv α ≤ 2 then α else 1
  | .vu _, .vv => if tightHighCv α ≤ 2 then α else 1
  | .vv, .vw _ => if tightHighCv α ≤ 2 then α else 1
  | .vw _, .vz _ => if tightHighCv α ≤ 2 then α else 1
  | .vx _, .vv => if tightHighCv α ≤ 2 then α else 0
  | .vv, .vz _ => if tightHighCv α ≤ 2 then α else 0
  | _, _ => 0

theorem tightHighPrimalX_xy {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (i j : Fin k) : tightHighPrimalX hα_half hα1 hk (thXY hα_half hα1 hk i j) = 1 := rfl
theorem tightHighPrimalX_yz {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (j : Fin k) : tightHighPrimalX hα_half hα1 hk (thYZ hα_half hα1 hk j) =
    α + (k : K) * (1 - α) / tightHighB α k := rfl
theorem tightHighPrimalX_xu {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (i : Fin k) : tightHighPrimalX hα_half hα1 hk (thXU hα_half hα1 hk i) =
    if tightHighCv α ≤ 2 then α else 1 := rfl
theorem tightHighPrimalX_uv {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (i : Fin k) : tightHighPrimalX hα_half hα1 hk (thUV hα_half hα1 hk i) =
    if tightHighCv α ≤ 2 then α else 1 := rfl
theorem tightHighPrimalX_vw {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (j : Fin k) : tightHighPrimalX hα_half hα1 hk (thVW hα_half hα1 hk j) =
    if tightHighCv α ≤ 2 then α else 1 := rfl
theorem tightHighPrimalX_wz {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (j : Fin k) : tightHighPrimalX hα_half hα1 hk (thWZ hα_half hα1 hk j) =
    if tightHighCv α ≤ 2 then α else 1 := rfl
theorem tightHighPrimalX_xv {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (i : Fin k) : tightHighPrimalX hα_half hα1 hk (thXV hα_half hα1 hk i) =
    if tightHighCv α ≤ 2 then α else 0 := rfl
theorem tightHighPrimalX_vz {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (j : Fin k) : tightHighPrimalX hα_half hα1 hk (thVZ hα_half hα1 hk j) =
    if tightHighCv α ≤ 2 then α else 0 := rfl

/-- Primal LP flow `f₀` accompanying `tightHighPrimalX`. -/
@[expose] noncomputable def tightHighPrimalF {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1)
    {k : ℕ} (hk : 0 < k) (c a : (tightHighGraph hα_half hα1 hk).Edge) : K :=
  match c.1, c.2.1 with
  | .vx i, .vz j =>
      (CapacitatedDigraph.singleEdgeFlow (thXY hα_half hα1 hk i j) (1 - α) a +
        CapacitatedDigraph.singleEdgeFlow (thYZ hα_half hα1 hk j) (1 - α) a) +
      CapacitatedDigraph.singleEdgeFlow (thXZ hα_half hα1 hk i j) (tightHighEps α k) a
  | .vx i, .vv =>
      if tightHighCv α ≤ 2 then
        CapacitatedDigraph.singleEdgeFlow (thXV hα_half hα1 hk i) (1 - α) a
      else
        CapacitatedDigraph.singleEdgeFlow (thXU hα_half hα1 hk i) (1 - α) a +
        CapacitatedDigraph.singleEdgeFlow (thUV hα_half hα1 hk i) (1 - α) a
  | .vv, .vz j =>
      if tightHighCv α ≤ 2 then
        CapacitatedDigraph.singleEdgeFlow (thVZ hα_half hα1 hk j) (1 - α) a
      else
        CapacitatedDigraph.singleEdgeFlow (thVW hα_half hα1 hk j) (1 - α) a +
        CapacitatedDigraph.singleEdgeFlow (thWZ hα_half hα1 hk j) (1 - α) a
  | _, _ =>
      CapacitatedDigraph.singleEdgeFlow c (α * (tightHighGraph hα_half hα1 hk).ecap c) a

theorem tightHighPrimalF_xy {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (i j : Fin k) (a : (tightHighGraph hα_half hα1 hk).Edge) :
    tightHighPrimalF hα_half hα1 hk (thXY hα_half hα1 hk i j) a =
      CapacitatedDigraph.singleEdgeFlow (thXY hα_half hα1 hk i j)
        (α * (tightHighGraph hα_half hα1 hk).ecap (thXY hα_half hα1 hk i j)) a := rfl
theorem tightHighPrimalF_xu {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (i : Fin k) (a : (tightHighGraph hα_half hα1 hk).Edge) :
    tightHighPrimalF hα_half hα1 hk (thXU hα_half hα1 hk i) a =
      CapacitatedDigraph.singleEdgeFlow (thXU hα_half hα1 hk i)
        (α * (tightHighGraph hα_half hα1 hk).ecap (thXU hα_half hα1 hk i)) a := rfl
theorem tightHighPrimalF_uv {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (i : Fin k) (a : (tightHighGraph hα_half hα1 hk).Edge) :
    tightHighPrimalF hα_half hα1 hk (thUV hα_half hα1 hk i) a =
      CapacitatedDigraph.singleEdgeFlow (thUV hα_half hα1 hk i)
        (α * (tightHighGraph hα_half hα1 hk).ecap (thUV hα_half hα1 hk i)) a := rfl
theorem tightHighPrimalF_vw {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (j : Fin k) (a : (tightHighGraph hα_half hα1 hk).Edge) :
    tightHighPrimalF hα_half hα1 hk (thVW hα_half hα1 hk j) a =
      CapacitatedDigraph.singleEdgeFlow (thVW hα_half hα1 hk j)
        (α * (tightHighGraph hα_half hα1 hk).ecap (thVW hα_half hα1 hk j)) a := rfl
theorem tightHighPrimalF_wz {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (j : Fin k) (a : (tightHighGraph hα_half hα1 hk).Edge) :
    tightHighPrimalF hα_half hα1 hk (thWZ hα_half hα1 hk j) a =
      CapacitatedDigraph.singleEdgeFlow (thWZ hα_half hα1 hk j)
        (α * (tightHighGraph hα_half hα1 hk).ecap (thWZ hα_half hα1 hk j)) a := rfl
theorem tightHighPrimalF_yz {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (j : Fin k) (a : (tightHighGraph hα_half hα1 hk).Edge) :
    tightHighPrimalF hα_half hα1 hk (thYZ hα_half hα1 hk j) a =
      CapacitatedDigraph.singleEdgeFlow (thYZ hα_half hα1 hk j)
        (α * (tightHighGraph hα_half hα1 hk).ecap (thYZ hα_half hα1 hk j)) a := rfl
theorem tightHighPrimalF_xz {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (i j : Fin k) (a : (tightHighGraph hα_half hα1 hk).Edge) :
    tightHighPrimalF hα_half hα1 hk (thXZ hα_half hα1 hk i j) a =
      (CapacitatedDigraph.singleEdgeFlow (thXY hα_half hα1 hk i j) (1 - α) a +
        CapacitatedDigraph.singleEdgeFlow (thYZ hα_half hα1 hk j) (1 - α) a) +
      CapacitatedDigraph.singleEdgeFlow (thXZ hα_half hα1 hk i j) (tightHighEps α k) a := rfl
theorem tightHighPrimalF_xv {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (i : Fin k) (a : (tightHighGraph hα_half hα1 hk).Edge) :
    tightHighPrimalF hα_half hα1 hk (thXV hα_half hα1 hk i) a =
      if tightHighCv α ≤ 2 then
        CapacitatedDigraph.singleEdgeFlow (thXV hα_half hα1 hk i) (1 - α) a
      else
        CapacitatedDigraph.singleEdgeFlow (thXU hα_half hα1 hk i) (1 - α) a +
        CapacitatedDigraph.singleEdgeFlow (thUV hα_half hα1 hk i) (1 - α) a := rfl
theorem tightHighPrimalF_vz {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {k : ℕ} (hk : 0 < k)
    (j : Fin k) (a : (tightHighGraph hα_half hα1 hk).Edge) :
    tightHighPrimalF hα_half hα1 hk (thVZ hα_half hα1 hk j) a =
      if tightHighCv α ≤ 2 then
        CapacitatedDigraph.singleEdgeFlow (thVZ hα_half hα1 hk j) (1 - α) a
      else
        CapacitatedDigraph.singleEdgeFlow (thVW hα_half hα1 hk j) (1 - α) a +
        CapacitatedDigraph.singleEdgeFlow (thWZ hα_half hα1 hk j) (1 - α) a := rfl

/-- Inverse edge capacity table for `tightHighGraph`. -/
theorem tightHigh_cap_inv {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1)
    {k : ℕ} (hk : 0 < k) (e : (tightHighGraph hα_half hα1 hk).Edge) :
    ((tightHighGraph hα_half hα1 hk).ecap e)⁻¹ =
      match e.1, e.2.1 with
      | .vy _, .vz _ => (tightHighB α k)⁻¹
      | .vx _, .vv => tightHighCv α
      | .vv, .vz _ => tightHighCv α
      | .vx _, .vz _ => tightHighCxz α k
      | _, _ => 1 := by
  rcases e with ⟨u, v, _⟩
  rw [CapacitatedDigraph.ecap_mk]
  cases u <;> cases v <;>
    simp only [tightHighGraph, tightHighCv, tightHighCxz, inv_one, inv_div]

/-- Part 2 of Lemma 3: `(tightHighPrimalX, tightHighPrimalF)` is LP-feasible and matches the exact
dual value of `(tightHighLam, tightHighPhi)`, certifying optimality for every `α ∈ (1/2, 1)`. -/
theorem tightHigh_primal_dual {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1)
    {k : ℕ} (hk : 0 < k) :
    let G := tightHighGraph hα_half hα1 hk
    let lam := tightHighLam hα_half hα1 hk
    let φ := tightHighPhi hα_half hα1 hk
    let x₀ := tightHighPrimalX hα_half hα1 hk
    let f₀ := tightHighPrimalF hα_half hα1 hk
    (∀ e, 0 ≤ lam e) ∧
    (∀ c a, φ c a.2.1 - φ c a.1 ≤ (G.ecap a)⁻¹ + lam a) ∧
    (∀ c, φ c c.2.1 - φ c c.1 = (G.ecap c)⁻¹ + lam c) ∧
    G.LPFeasible α (x₀, f₀) ∧
    G.lpObj x₀ =
      ∑ c : G.Edge, (α * G.ecap c) * (φ c c.2.1 - φ c c.1) - ∑ e : G.Edge, lam e * G.ecap e := by
  obtain ⟨hα0, h1α, hε0, hB0, hB_ge_k, _, hdenom_pos, _, hcxz_lt_cv, hLxy0, hLuw_nn, hcv_le⟩ :=
    tightHighParams_spec hα_half hα1 hk
  let G := tightHighGraph hα_half hα1 hk
  let lam := tightHighLam hα_half hα1 hk
  let φ := tightHighPhi hα_half hα1 hk
  let x₀ := tightHighPrimalX hα_half hα1 hk
  let f₀ := tightHighPrimalF hα_half hα1 hk
  have hEdge_ext := @tightHigh_edge_ext K _ _ _ α hα_half hα1 k hk
  have hlam_nn : ∀ e : G.Edge, 0 ≤ lam e := fun e ↦ by
    rcases e with ⟨u, v, _⟩
    cases u <;> cases v <;> dsimp only [lam, tightHighLam] <;>
      first | exact le_rfl | exact hLxy0.le | exact hLuw_nn
  have hpot : ∀ c a : G.Edge, φ c a.2.1 - φ c a.1 ≤ (G.ecap a)⁻¹ + lam a := by
    intro c a
    have hBinv0 : 0 ≤ (tightHighB α k)⁻¹ := inv_nonneg.2 hB0.le
    have hcv0 : 0 ≤ tightHighCv α := div_nonneg hα0.le h1α.le
    have hcxz0 : 0 ≤ tightHighCxz α k := div_nonneg hα0.le hdenom_pos.le
    have hLxy0' : 0 < tightHighCxz α k - (1 + (tightHighB α k)⁻¹) := hLxy0
    refine tightHigh_edge_cases
      (P := fun c ↦ φ c a.2.1 - φ c a.1 ≤ (G.ecap a)⁻¹ + lam a)
      (fun _ _ ↦ ?_) (fun _ _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_)
      (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_) c
    all_goals
      refine tightHigh_edge_cases
        (P := fun a ↦ φ _ a.2.1 - φ _ a.1 ≤ (G.ecap a)⁻¹ + lam a)
        (fun _ _ ↦ ?_) (fun _ _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_)
        (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_) a <;>
      (rw [tightHigh_cap_inv]
       dsimp only [φ, tightHighPhi, lam, tightHighLam, tightHighLxy, thXY, thXU, thUV, thVW, thWZ,
         thYZ, thXV, thVZ, thXZ]; linarith)
  have hφ_diag : ∀ c : G.Edge, φ c c.2.1 - φ c c.1 = (G.ecap c)⁻¹ + lam c := fun c ↦ by
    refine tightHigh_edge_cases
      (P := fun c ↦ φ c c.2.1 - φ c c.1 = (G.ecap c)⁻¹ + lam c)
      (fun _ _ ↦ ?_) (fun _ _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_)
      (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_) c
    all_goals
      rw [tightHigh_cap_inv]
      dsimp only [φ, tightHighPhi, lam, tightHighLam, tightHighLxy, thXY, thXU, thUV, thVW, thWZ,
        thYZ, thXV, thVZ, thXZ]; ring
  have hsf_nn : ∀ (e : G.Edge) {d : K}, 0 ≤ d → ∀ a,
      0 ≤ CapacitatedDigraph.singleEdgeFlow e d a := fun _ _ hd a ↦
    CapacitatedDigraph.singleEdgeFlow_nonneg hd a
  have hsum_eq1 : ∀ (i : Fin k) (val : K),
      ∑ r : Fin k, (if i = r then val else 0) = val := fun i val ↦ by
    simp
  have hsum_eq2 : ∀ (i j : Fin k) (val : K),
      ∑ i' : Fin k, ∑ j' : Fin k, (if i = i' ∧ j = j' then val else 0) = val := fun i j val ↦ by
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hne; exact Finset.sum_eq_zero fun j' _ ↦ by
        have : ¬ (i = i' ∧ j = j') := fun h ↦ hne h.1.symm
        simp [this]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  have hx₀_feas : G.LPFeasible α (x₀, f₀) := by
    refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun c a ↦ ?_, fun c ↦ ?_, fun a ↦ ?_⟩
    · rcases e with ⟨u, v, _⟩
      cases u <;> cases v <;> dsimp only [x₀, tightHighPrimalX]
      all_goals try split_ifs
      all_goals first | exact le_rfl | exact zero_le_one | exact hα0.le | positivity
    · rcases e with ⟨u, v, _⟩
      cases u <;> cases v <;> dsimp only [x₀, tightHighPrimalX]
      all_goals try split_ifs
      all_goals try exact le_rfl
      all_goals try exact zero_le_one
      all_goals try exact hα1.le
      · rw [div_le_one hdenom_pos]; nlinarith
      · have : (k : K) * (1 - α) / tightHighB α k ≤ 1 - α := by
          rw [div_le_iff₀ hB0]; nlinarith
        linarith
    · refine tightHigh_edge_cases (P := fun c ↦ 0 ≤ f₀ c a)
        (fun _ _ ↦ hsf_nn _ (mul_nonneg hα0.le (G.ecap_pos _).le) a)
        (fun _ _ ↦ add_nonneg (add_nonneg (hsf_nn _ h1α.le a) (hsf_nn _ h1α.le a))
          (hsf_nn _ hε0.le a))
        (fun _ ↦ hsf_nn _ (mul_nonneg hα0.le (G.ecap_pos _).le) a)
        (fun _ ↦ by
          dsimp only [f₀, tightHighPrimalF, thXV]
          split_ifs
          · exact hsf_nn _ h1α.le a
          · exact add_nonneg (hsf_nn _ h1α.le a) (hsf_nn _ h1α.le a))
        (fun _ ↦ hsf_nn _ (mul_nonneg hα0.le (G.ecap_pos _).le) a)
        (fun _ ↦ hsf_nn _ (mul_nonneg hα0.le (G.ecap_pos _).le) a)
        (fun _ ↦ hsf_nn _ (mul_nonneg hα0.le (G.ecap_pos _).le) a)
        (fun _ ↦ by
          dsimp only [f₀, tightHighPrimalF, thVZ]
          split_ifs
          · exact hsf_nn _ h1α.le a
          · exact add_nonneg (hsf_nn _ h1α.le a) (hsf_nn _ h1α.le a))
        (fun _ ↦ hsf_nn _ (mul_nonneg hα0.le (G.ecap_pos _).le) a) c
    · refine tightHigh_edge_cases
        (P := fun c ↦ G.FlowConserves c.1 c.2.1 (α * G.ecap c) (f₀ c))
        (fun _ _ ↦ G.flowConserves_singleEdgeFlow _ _)
        (fun i j ↦ ?_)
        (fun _ ↦ G.flowConserves_singleEdgeFlow _ _)
        (fun i ↦ ?_)
        (fun _ ↦ G.flowConserves_singleEdgeFlow _ _)
        (fun _ ↦ G.flowConserves_singleEdgeFlow _ _)
        (fun _ ↦ G.flowConserves_singleEdgeFlow _ _)
        (fun j ↦ ?_)
        (fun _ ↦ G.flowConserves_singleEdgeFlow _ _) c
      · have hcap_xz : α * G.ecap (thXZ hα_half hα1 hk i j) = (1 - α) + tightHighEps α k := by
          change α * ((1 - α + tightHighEps α k) / α) = _; field_simp [hα0.ne']
        rw [hcap_xz]
        intro w
        have h1 := tightHigh_twoHop_cons hα_half hα1 hk (thXY hα_half hα1 hk i j)
          (thYZ hα_half hα1 hk j) (1 - α) rfl w
        have h2 := G.flowConserves_singleEdgeFlow (thXZ hα_half hα1 hk i j) (tightHighEps α k) w
        rw [excessAt_def] at h1 h2 ⊢
        simp only [CapacitatedDigraph.toAssignment_apply] at h1 h2
        change (∑ y, ∑ e : G.Hom y w, (_ + _)) - (∑ y, ∑ e : G.Hom w y, (_ + _)) = _
        simp_rw [Finset.sum_add_distrib] at h1 h2 ⊢
        by_cases hw1 : w = .vx i
        · subst hw1
          simp only [thXY, thYZ, thXZ, ↓reduceIte, reduceCtorEq] at h1 h2 ⊢; linarith
        · by_cases hw2 : w = .vz j
          · subst hw2
            simp only [thXY, thYZ, thXZ, hw1, ↓reduceIte] at h1 h2 ⊢; linarith
          · simp only [thXY, thYZ, thXZ, hw1, hw2, ↓reduceIte] at h1 h2 ⊢; linarith
      · have hcap_xv : α * G.ecap (thXV hα_half hα1 hk i) = 1 - α := by
          change α * ((1 - α) / α) = _; field_simp [hα0.ne']
        rw [hcap_xv]
        by_cases hle : tightHighCv α ≤ 2
        · have hf_eq : f₀ (thXV hα_half hα1 hk i) =
              CapacitatedDigraph.singleEdgeFlow (thXV hα_half hα1 hk i) (1 - α) := by
            ext b; simp [f₀, tightHighPrimalF, thXV, hle]
          rw [hf_eq]; exact G.flowConserves_singleEdgeFlow _ (1 - α)
        · have hf_eq : f₀ (thXV hα_half hα1 hk i) = fun b ↦
              CapacitatedDigraph.singleEdgeFlow (thXU hα_half hα1 hk i) (1 - α) b +
              CapacitatedDigraph.singleEdgeFlow (thUV hα_half hα1 hk i) (1 - α) b := by
            ext b; simp [f₀, tightHighPrimalF, thXV, hle]
          rw [hf_eq]; exact tightHigh_twoHop_cons hα_half hα1 hk _ _ (1 - α) rfl
      · have hcap_vz : α * G.ecap (thVZ hα_half hα1 hk j) = 1 - α := by
          change α * ((1 - α) / α) = _; field_simp [hα0.ne']
        rw [hcap_vz]
        by_cases hle : tightHighCv α ≤ 2
        · have hf_eq : f₀ (thVZ hα_half hα1 hk j) =
              CapacitatedDigraph.singleEdgeFlow (thVZ hα_half hα1 hk j) (1 - α) := by
            ext b; simp [f₀, tightHighPrimalF, thVZ, hle]
          rw [hf_eq]; exact G.flowConserves_singleEdgeFlow _ (1 - α)
        · have hf_eq : f₀ (thVZ hα_half hα1 hk j) = fun b ↦
              CapacitatedDigraph.singleEdgeFlow (thVW hα_half hα1 hk j) (1 - α) b +
              CapacitatedDigraph.singleEdgeFlow (thWZ hα_half hα1 hk j) (1 - α) b := by
            ext b; simp [f₀, tightHighPrimalF, thVZ, hle]
          rw [hf_eq]; exact tightHigh_twoHop_cons hα_half hα1 hk _ _ (1 - α) rfl
    · refine tightHigh_edge_cases (P := fun a ↦ ∑ c, f₀ c a ≤ x₀ a * G.ecap a)
        (fun i j ↦ ?_) (fun i j ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) (fun j ↦ ?_)
        (fun i ↦ ?_) (fun j ↦ ?_) (fun j ↦ ?_) (fun j ↦ ?_) a
      · rw [tightHigh_sum_edge]
        simp only [f₀, tightHighPrimalF, CapacitatedDigraph.singleEdgeFlow_eq_ite,
          tightHigh_edge_eq_iff, thXY, thXU, thUV, thVW, thWZ, thYZ, thXV, thVZ, thXZ,
          TightHighVertex.vx.injEq, TightHighVertex.vy.injEq, reduceCtorEq, and_false, ↓reduceIte,
          add_zero, Finset.sum_const_zero, ite_self]
        simp only [G, tightHighGraph, CapacitatedDigraph.ecap_mk, x₀, tightHighPrimalX, mul_one,
          hsum_eq2]
        linarith
      · rw [tightHigh_sum_edge]
        simp only [f₀, tightHighPrimalF, CapacitatedDigraph.singleEdgeFlow_eq_ite,
          tightHigh_edge_eq_iff, thXY, thXU, thUV, thVW, thWZ, thYZ, thXV, thVZ, thXZ,
          TightHighVertex.vx.injEq, TightHighVertex.vz.injEq, reduceCtorEq, false_and, and_false,
          ↓reduceIte, add_zero, zero_add, Finset.sum_const_zero, ite_self, hsum_eq2]
        simp only [G, tightHighGraph, CapacitatedDigraph.ecap_mk, x₀, tightHighPrimalX]
        field_simp [hα0.ne', hdenom_pos.ne']; exact le_rfl
      · rw [tightHigh_sum_edge]
        simp only [f₀, tightHighPrimalF, CapacitatedDigraph.singleEdgeFlow_eq_ite,
          tightHigh_edge_eq_iff, thXY, thXU, thUV, thVW, thWZ, thYZ, thXV, thVZ, thXZ,
          TightHighVertex.vx.injEq, TightHighVertex.vu.injEq, and_self, reduceCtorEq, and_false,
          ↓reduceIte, add_zero, zero_add, Finset.sum_const_zero, ite_self]
        simp only [G, tightHighGraph, CapacitatedDigraph.ecap_mk, x₀, tightHighPrimalX, mul_one,
          hsum_eq1]
        by_cases hle : tightHighCv α ≤ 2
        · simp only [hle, ↓reduceIte, Finset.sum_const_zero, add_zero]; exact le_rfl
        · simp only [hle, ↓reduceIte, hsum_eq1]; linarith
      · rw [tightHigh_sum_edge]
        simp only [f₀, tightHighPrimalF, CapacitatedDigraph.singleEdgeFlow_eq_ite,
          tightHigh_edge_eq_iff, thXY, thXU, thUV, thVW, thWZ, thYZ, thXV, thVZ, thXZ,
          TightHighVertex.vx.injEq, and_true, reduceCtorEq, and_false, ↓reduceIte, add_zero,
          zero_add, Finset.sum_const_zero, ite_self]
        simp only [G, tightHighGraph, CapacitatedDigraph.ecap_mk, x₀, tightHighPrimalX]
        by_cases hle : tightHighCv α ≤ 2
        · simp only [hle, ↓reduceIte, hsum_eq1]; field_simp [hα0.ne']; exact le_rfl
        · simp [hle]
      · rw [tightHigh_sum_edge]
        simp only [f₀, tightHighPrimalF, CapacitatedDigraph.singleEdgeFlow_eq_ite,
          tightHigh_edge_eq_iff, thXY, thXU, thUV, thVW, thWZ, thYZ, thXV, thVZ, thXZ,
          TightHighVertex.vy.injEq, TightHighVertex.vz.injEq, and_self, reduceCtorEq, false_and,
          ↓reduceIte, add_zero, zero_add, Finset.sum_const_zero, ite_self]
        simp only [G, tightHighGraph, CapacitatedDigraph.ecap_mk, x₀, tightHighPrimalX, hsum_eq1,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hB0.ne']; exact le_rfl
      · rw [tightHigh_sum_edge]
        simp only [f₀, tightHighPrimalF, CapacitatedDigraph.singleEdgeFlow_eq_ite,
          tightHigh_edge_eq_iff, thXY, thXU, thUV, thVW, thWZ, thYZ, thXV, thVZ, thXZ,
          TightHighVertex.vu.injEq, and_true, reduceCtorEq, and_false, ↓reduceIte, add_zero,
          zero_add, Finset.sum_const_zero, ite_self]
        simp only [G, tightHighGraph, CapacitatedDigraph.ecap_mk, x₀, tightHighPrimalX, mul_one,
          hsum_eq1]
        by_cases hle : tightHighCv α ≤ 2
        · simp only [hle, ↓reduceIte, Finset.sum_const_zero, add_zero]; exact le_rfl
        · simp only [hle, ↓reduceIte, hsum_eq1]; linarith
      · rw [tightHigh_sum_edge]
        simp only [f₀, tightHighPrimalF, CapacitatedDigraph.singleEdgeFlow_eq_ite,
          tightHigh_edge_eq_iff, thXY, thXU, thUV, thVW, thWZ, thYZ, thXV, thVZ, thXZ,
          TightHighVertex.vw.injEq, TightHighVertex.vz.injEq, and_self, reduceCtorEq, false_and,
          ↓reduceIte, add_zero, zero_add, Finset.sum_const_zero, ite_self]
        simp only [G, tightHighGraph, CapacitatedDigraph.ecap_mk, x₀, tightHighPrimalX, mul_one,
          hsum_eq1]
        by_cases hle : tightHighCv α ≤ 2
        · simp only [hle, ↓reduceIte, Finset.sum_const_zero, add_zero]; exact le_rfl
        · simp only [hle, ↓reduceIte, hsum_eq1]; linarith
      · rw [tightHigh_sum_edge]
        simp only [f₀, tightHighPrimalF, CapacitatedDigraph.singleEdgeFlow_eq_ite,
          tightHigh_edge_eq_iff, thXY, thXU, thUV, thVW, thWZ, thYZ, thXV, thVZ, thXZ,
          TightHighVertex.vz.injEq, true_and, reduceCtorEq, false_and, and_false, ↓reduceIte,
          add_zero, zero_add, Finset.sum_const_zero, ite_self]
        simp only [G, tightHighGraph, CapacitatedDigraph.ecap_mk, x₀, tightHighPrimalX]
        by_cases hle : tightHighCv α ≤ 2
        · simp only [hle, ↓reduceIte, hsum_eq1]; field_simp [hα0.ne']; exact le_rfl
        · simp [hle]
      · rw [tightHigh_sum_edge]
        simp only [f₀, tightHighPrimalF, CapacitatedDigraph.singleEdgeFlow_eq_ite,
          tightHigh_edge_eq_iff, thXY, thXU, thUV, thVW, thWZ, thYZ, thXV, thVZ, thXZ,
          TightHighVertex.vw.injEq, true_and, reduceCtorEq, and_false, ↓reduceIte, add_zero,
          zero_add, Finset.sum_const_zero, ite_self]
        simp only [G, tightHighGraph, CapacitatedDigraph.ecap_mk, x₀, tightHighPrimalX, mul_one,
          hsum_eq1]
        by_cases hle : tightHighCv α ≤ 2
        · simp only [hle, ↓reduceIte, Finset.sum_const_zero, add_zero]; exact le_rfl
        · simp only [hle, ↓reduceIte, hsum_eq1]; linarith
  have hobj_eq : G.lpObj x₀ =
      ∑ c : G.Edge, (α * G.ecap c) * (φ c c.2.1 - φ c c.1) - ∑ e : G.Edge, lam e * G.ecap e := by
    have hD : ∑ c : G.Edge, (α * G.ecap c) * (φ c c.2.1 - φ c c.1) -
        ∑ e : G.Edge, lam e * G.ecap e =
        (k : K) * (k : K) * (2 * α - (1 - α) * tightHighLxy α k) + (k : K) * α +
        (k : K) * (6 * α - 4 * (1 - α) * tightHighLuw α) := by
      have hcomb : ∑ c : G.Edge, (α * G.ecap c) * (φ c c.2.1 - φ c c.1) -
          ∑ e : G.Edge, lam e * G.ecap e = ∑ e : G.Edge, (α - (1 - α) * lam e * G.ecap e) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [hφ_diag e]
        have hne : G.ecap e ≠ 0 := (G.ecap_pos e).ne'
        field_simp [hne]; ring
      rw [hcomb, tightHigh_sum_edge]
      simp only [lam, tightHighLam, thXY, thXU, thUV, thVW, thWZ, thYZ, thXV, thVZ, thXZ, G,
        tightHighGraph, CapacitatedDigraph.ecap_mk, mul_one, mul_zero, zero_mul, sub_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hD, G.lpObj_eq_sum, tightHigh_sum_edge]
    simp only [x₀, tightHighPrimalX, thXY, thXU, thUV, thVW, thWZ, thYZ, thXV, thVZ, thXZ,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hpart1 : 1 + (1 - α) / tightHighB α k +
        α * tightHighEps α k / (1 - α + tightHighEps α k) =
        2 * α - (1 - α) * tightHighLxy α k := by
      dsimp only [tightHighLxy, tightHighCxz]; field_simp [hdenom_pos.ne', hB0.ne']; ring
    by_cases hle : tightHighCv α ≤ 2
    · have hL0 : tightHighLuw α = 0 := max_eq_left (by linarith)
      simp only [hle, ↓reduceIte, hL0, mul_zero, sub_zero]
      have hsub := congrArg (fun z ↦ (k : K) * (k : K) * z) hpart1
      have hmul : (k : K) * (α + (k : K) * (1 - α) / tightHighB α k) =
          (k : K) * α + (k : K) * (k : K) * ((1 - α) / tightHighB α k) := by ring
      linarith
    · have hLpos : tightHighLuw α = (tightHighCv α - 2) / 2 := max_eq_right (by linarith)
      have hpart2 : 4 = 6 * α - 4 * (1 - α) * tightHighLuw α := by
        rw [hLpos]; dsimp only [tightHighCv]; field_simp [h1α.ne']; ring
      simp only [hle, ↓reduceIte, mul_zero, add_zero]
      have hsub1 := congrArg (fun z ↦ (k : K) * (k : K) * z) hpart1
      have hsub2 := congrArg (fun z ↦ (k : K) * z) hpart2
      have hmul : (k : K) * (α + (k : K) * (1 - α) / tightHighB α k) =
          (k : K) * α + (k : K) * (k : K) * ((1 - α) / tightHighB α k) := by ring
      linarith
  exact ⟨hlam_nn, hpot, hφ_diag, hx₀_feas, hobj_eq⟩

/-- Flow conservation vanishing on all edges leaving a non-terminal source vertex `x_r`. -/
theorem th_out_zero_vx {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1)
    {k : ℕ} (hk : 0 < k) {s t : TightHighVertex k} {d : K}
    {f : (tightHighGraph hα_half hα1 hk).Edge → K}
    (hf_nn : ∀ a, 0 ≤ f a) (hf_cons : (tightHighGraph hα_half hα1 hk).FlowConserves s t d f)
    (r : Fin k) (hns : .vx r ≠ s) (hnt : .vx r ≠ t)
    (w : TightHighVertex k) (h : (tightHighGraph hα_half hα1 hk).Hom (.vx r) w) :
    f ⟨.vx r, w, h⟩ = 0 := by
  let G := tightHighGraph hα_half hα1 hk
  have hc := hf_cons (.vx r)
  rw [excessAt_def] at hc
  simp only [hns, hnt, ↓reduceIte, sub_self] at hc
  have hin0 : ∑ y : TightHighVertex k, ∑ a : G.Hom y (.vx r), f ⟨y, .vx r, a⟩ = 0 :=
    Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun a _ ↦
      by cases y <;> exact a.down.elim
  have hout0 : ∑ y : TightHighVertex k, ∑ a : G.Hom (.vx r) y, f ⟨.vx r, y, a⟩ = 0 := by
    change (∑ y, ∑ a : G.Hom y (.vx r), f ⟨y, .vx r, a⟩) -
        (∑ y, ∑ a : G.Hom (.vx r) y, f ⟨.vx r, y, a⟩) = 0 at hc
    linarith
  have hw0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
    Finset.sum_nonneg fun a _ ↦ hf_nn ⟨.vx r, y, a⟩).1 hout0 w (Finset.mem_univ w)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hf_nn ⟨.vx r, w, a⟩).1 hw0 h (Finset.mem_univ h)

/-- Flow conservation vanishing on all edges entering a non-terminal sink vertex `z_r`. -/
theorem th_in_zero_vz {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1)
    {k : ℕ} (hk : 0 < k) {s t : TightHighVertex k} {d : K}
    {f : (tightHighGraph hα_half hα1 hk).Edge → K}
    (hf_nn : ∀ a, 0 ≤ f a) (hf_cons : (tightHighGraph hα_half hα1 hk).FlowConserves s t d f)
    (r : Fin k) (hns : .vz r ≠ s) (hnt : .vz r ≠ t)
    (w : TightHighVertex k) (h : (tightHighGraph hα_half hα1 hk).Hom w (.vz r)) :
    f ⟨w, .vz r, h⟩ = 0 := by
  let G := tightHighGraph hα_half hα1 hk
  have hc := hf_cons (.vz r)
  rw [excessAt_def] at hc
  simp only [hns, hnt, ↓reduceIte, sub_self] at hc
  have hout0 : ∑ y : TightHighVertex k, ∑ a : G.Hom (.vz r) y, f ⟨.vz r, y, a⟩ = 0 :=
    Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun a _ ↦
      by cases y <;> exact a.down.elim
  have hin0 : ∑ y : TightHighVertex k, ∑ a : G.Hom y (.vz r), f ⟨y, .vz r, a⟩ = 0 := by
    change (∑ y, ∑ a : G.Hom y (.vz r), f ⟨y, .vz r, a⟩) -
        (∑ y, ∑ a : G.Hom (.vz r) y, f ⟨.vz r, y, a⟩) = 0 at hc
    linarith
  have hw0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
    Finset.sum_nonneg fun a _ ↦ hf_nn ⟨y, .vz r, a⟩).1 hin0 w (Finset.mem_univ w)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hf_nn ⟨w, .vz r, a⟩).1 hw0 h (Finset.mem_univ h)

/-- Helper: sum over `G.Hom a b` reduces to a single term when `p : tightHighAdj k a b`. -/
theorem th_sum_hom_single {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1)
    {k : ℕ} (hk : 0 < k) {a b : TightHighVertex k} (p : tightHighAdj k a b)
    (g : (tightHighGraph hα_half hα1 hk).Hom a b → K) :
    ∑ h : (tightHighGraph hα_half hα1 hk).Hom a b, g h = g ⟨p⟩ := by
  let e : (tightHighGraph hα_half hα1 hk).Hom a b := ⟨p⟩
  rw [Finset.sum_eq_single e]
  · intro h _ hne; exact absurd ((tightHigh_isSimple hα_half hα1 hk _ _).elim h e) hne
  · intro hm; exact absurd (Finset.mem_univ e) hm

/-- Extensional equality criterion for edges of `tightHighGraph`. -/
theorem th_edge_eq_iff {α : K} {hα_half : (1 : K) / 2 < α} {hα1 : α < 1}
    {k : ℕ} {hk : 0 < k} (a b : (tightHighGraph hα_half hα1 hk).Edge) :
    a = b ↔ a.1 = b.1 ∧ a.2.1 = b.2.1 := by
  refine ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩, ?_⟩
  rcases a with ⟨u₁, v₁, h₁⟩; rcases b with ⟨u₂, v₂, h₂⟩
  rintro ⟨rfl, rfl⟩
  exact tightHigh_edge_ext hα_half hα1 hk h₁ h₂

end Papers.arxiv_2504_16744
