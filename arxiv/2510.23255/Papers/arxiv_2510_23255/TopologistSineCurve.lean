module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Nakajima, Takayuki Watanabe, "On the
   topology of the limit sets of non-autonomous iterated function systems", arXiv:2510.23255,
   https://arxiv.org/abs/2510.23255v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.UniversalCover.WarsawCircle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Instances.CantorSet
public import Papers.arxiv_2510_23255.Basic

import Mathlib.Topology.Connected.PathConnected

/-!
# Non-Autonomous IFS Realizing the Topologist's Sine Curve

Complete construction and topological analysis of the non-autonomous iterated function system on
the Euclidean unit square $[0, 1]^2$ whose limit set is homeomorphic to the closed topologist's
sine curve for `arXiv:2510.23255v2` (*On the topology of the limit sets of non-autonomous iterated
function systems* by Yuto Nakajima and Takayuki Watanabe), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_23255.unitSquare2D`, `cantorCylinder`: the Euclidean unit square
  $[0, 1]^2 \subseteq \mathbb{R}^2$ in the $L^2$ metric and the Cantor cylinder
  $C \times [0, 1] \subseteq [0, 1]^2$.
- `Papers.arxiv_2510_23255.topSineGamma`, `topSineSegment`, `topSineZigzag`: the piecewise-linear
  oscillating segments $S_n = \mathrm{Im}\,\gamma_n$ and zigzag model
  $T = (\{0\} \times [0, 1]) \cup \bigcup_{n \ge 0} S_n$.
- `Papers.arxiv_2510_23255.topSineH`, `topSineStageZeroMap`, `topSineTailMap`, `topSineNIFS`:
  the Lipschitz interpolation map $h : [0, 1]^2 \to [0, 1]^2$ ($\mathrm{Lip}(h) \le \sqrt{77}/3$),
  stage-$0$ contraction $g(z) = h(z)/3$ ($\mathrm{Lip}(g) \le \sqrt{77}/9 < 1$), four-map affine
  tail stages, and combined non-autonomous IFS.
- `Papers.arxiv_2510_23255.shiftedLimitSet_topSineNIFS_succ`, `image_topSineH_cantorCylinder`,
  `limitSet_topSineNIFS_eq`: exact shifted limit sets $J_j = C \times [0, 1]$ ($j \ge 1$),
  surjection $h(C \times [0, 1]) = T$, and limit set $J = T / 3$.

## Source correspondence

- `arXivVer2.tex` (`arXiv:2510.23255v2`):
  - `\label{rem:ConnectedButNotPathConnected}` (Remark 1.6) & `\label{prop:TopSineCurve}`
    (Proposition 4.10, `L1000–1263`).
-/

public section

namespace Papers.arxiv_2510_23255

open Filter Set Topology
open scoped NNReal

/-! ### 1. Euclidean unit square `[0, 1]²` and coordinate helpers -/

/-- The unit square $[0, 1]^2$ in the two-dimensional Euclidean $L^2$ space. -/
def unitSquare2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1}

/-- Defining formula for `unitSquare2D`. -/
theorem unitSquare2D_def :
    unitSquare2D = {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1} := by rfl

/-- Membership characterization for `unitSquare2D`. -/
@[simp] theorem mem_unitSquare2D_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSquare2D ↔ ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1 := by rfl

private lemma euclid2_ext {z w : EuclideanSpace ℝ (Fin 2)} (h0 : z 0 = w 0) (h1 : z 1 = w 1) :
    z = w := by
  ext i; fin_cases i
  · exact h0
  · exact h1

private lemma sq_pt_ext {z w : ↥unitSquare2D}
    (h0 : (z : EuclideanSpace ℝ (Fin 2)) 0 = (w : EuclideanSpace ℝ (Fin 2)) 0)
    (h1 : (z : EuclideanSpace ℝ (Fin 2)) 1 = (w : EuclideanSpace ℝ (Fin 2)) 1) : z = w :=
  Subtype.ext (euclid2_ext h0 h1)

private def mkSq (x y : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ↥unitSquare2D :=
  ⟨!₂[x, y], fun i ↦ by
    fin_cases i
    · exact hx
    · exact hy⟩

@[simp] private lemma mkSq_coe_zero (x y : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ((mkSq x y hx hy : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 0 = x := by rfl

@[simp] private lemma mkSq_coe_one (x y : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ((mkSq x y hx hy : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 1 = y := by rfl

private lemma dist_sq_euclid2 (z w : EuclideanSpace ℝ (Fin 2)) :
    dist z w ^ 2 = (z 0 - w 0) ^ 2 + (z 1 - w 1) ^ 2 := by
  rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma dist_le_of_sq_le_sq {z w a b : ↥unitSquare2D} {c : ℝ} (hc : 0 ≤ c)
    (h : (((a : EuclideanSpace ℝ (Fin 2)) 0 - (b : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 +
      ((a : EuclideanSpace ℝ (Fin 2)) 1 - (b : EuclideanSpace ℝ (Fin 2)) 1) ^ 2) ≤
      c ^ 2 * (((z : EuclideanSpace ℝ (Fin 2)) 0 - (w : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 +
        ((z : EuclideanSpace ℝ (Fin 2)) 1 - (w : EuclideanSpace ℝ (Fin 2)) 1) ^ 2)) :
    dist a b ≤ c * dist z w := by
  have hsq : dist a b ^ 2 ≤ (c * dist z w) ^ 2 := by
    rw [Subtype.dist_eq, Subtype.dist_eq, mul_pow, dist_sq_euclid2, dist_sq_euclid2]
    exact h
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hc dist_nonneg)).2

/-- Closedness of `unitSquare2D` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_unitSquare2D : IsClosed unitSquare2D := by
  have heq : unitSquare2D = ⋂ i : Fin 2, (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) ⁻¹'
      Set.Icc (0 : ℝ) 1 := by
    ext x; simp [unitSquare2D]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)

/-- Compactness of `unitSquare2D` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_unitSquare2D : IsCompact unitSquare2D := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_unitSquare2D ?_
  refine Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2) |>.subset ?_
  intro x hx
  rw [Metric.mem_closedBall]
  have hx0 := hx 0
  have hx1 := hx 1
  have hsq : dist x 0 ^ 2 ≤ 2 ^ 2 := by
    rw [dist_sq_euclid2]
    have h0 : (x 0 - (0 : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 ≤ 1 := by
      change (x 0 - 0) ^ 2 ≤ 1; nlinarith [hx0.1, hx0.2]
    have h1 : (x 1 - (0 : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 ≤ 1 := by
      change (x 1 - 0) ^ 2 ≤ 1; nlinarith [hx1.1, hx1.2]
    linarith
  exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2

/-- Compact-space instance on `↥unitSquare2D`. -/
instance instCompactSpaceUnitSquare2D : CompactSpace ↥unitSquare2D :=
  isCompact_iff_compactSpace.mp isCompact_unitSquare2D

/-- Nonemptiness instance on `↥unitSquare2D`. -/
instance instNonemptyUnitSquare2D : Nonempty ↥unitSquare2D :=
  ⟨mkSq 0 0 ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩⟩

/-! ### 2. Piecewise-linear zigzag `T` and Lipschitz interpolation map `h` -/

/-- Horizontal coordinate $\gamma_{n,1}(t)$ of the $n$-th oscillating segment on $[0, 1]^2$. -/
noncomputable def topSineGammaX (n : ℕ) (t : ℝ) : ℝ :=
  if n % 2 = 0 then (1 - t) * (3 : ℝ)⁻¹ ^ n + t * (3 : ℝ)⁻¹ ^ (n + 1)
  else t * (3 : ℝ)⁻¹ ^ n + (1 - t) * (3 : ℝ)⁻¹ ^ (n + 1)

/-- Defining formula for `topSineGammaX`. -/
theorem topSineGammaX_def (n : ℕ) (t : ℝ) :
    topSineGammaX n t =
      if n % 2 = 0 then (1 - t) * (3 : ℝ)⁻¹ ^ n + t * (3 : ℝ)⁻¹ ^ (n + 1)
      else t * (3 : ℝ)⁻¹ ^ n + (1 - t) * (3 : ℝ)⁻¹ ^ (n + 1) := by rfl

private lemma inv_three_pow_pos (n : ℕ) : (0 : ℝ) < (3 : ℝ)⁻¹ ^ n := by positivity

private lemma inv_three_pow_succ (n : ℕ) :
    (3 : ℝ)⁻¹ ^ (n + 1) = (3 : ℝ)⁻¹ ^ n / 3 := by rw [pow_succ]; ring

private lemma inv_three_pow_le_one (n : ℕ) : (3 : ℝ)⁻¹ ^ n ≤ 1 :=
  pow_le_one₀ (by positivity) (by norm_num)

private lemma topSineGammaX_bounds (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (3 : ℝ)⁻¹ ^ (n + 1) ≤ topSineGammaX n t ∧ topSineGammaX n t ≤ (3 : ℝ)⁻¹ ^ n := by
  have hr : (3 : ℝ)⁻¹ ^ (n + 1) = (3 : ℝ)⁻¹ ^ n / 3 := inv_three_pow_succ n
  have hpos : (0 : ℝ) < (3 : ℝ)⁻¹ ^ n := inv_three_pow_pos n
  dsimp only [topSineGammaX]
  split_ifs <;> constructor <;> nlinarith [ht.1, ht.2]

private lemma topSineGammaX_mem_Icc (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    topSineGammaX n t ∈ Set.Icc (0 : ℝ) 1 := by
  have hb := topSineGammaX_bounds n ht
  exact ⟨(inv_three_pow_pos (n + 1)).le.trans hb.1, hb.2.trans (inv_three_pow_le_one n)⟩

/-- The $n$-th affine segment $\gamma_n : [0, 1] \to [0, 1]^2$ of the piecewise-linear zigzag. -/
noncomputable def topSineGamma (n : ℕ) (t : Set.Icc (0 : ℝ) 1) : ↥unitSquare2D :=
  mkSq (topSineGammaX n t.1) t.1 (topSineGammaX_mem_Icc n t.2) t.2

@[simp] theorem topSineGamma_coe_zero (n : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    ((topSineGamma n t : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 0 = topSineGammaX n t.1 := by
  rfl

@[simp] theorem topSineGamma_coe_one (n : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    ((topSineGamma n t : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 1 = t.1 := by rfl

/-- The $n$-th line segment $S_n = \mathrm{Im}\,\gamma_n \subseteq [0, 1]^2$. -/
noncomputable def topSineSegment (n : ℕ) : Set ↥unitSquare2D :=
  Set.range (topSineGamma n)

/-- Defining formula for `topSineSegment`. -/
theorem topSineSegment_def (n : ℕ) : topSineSegment n = Set.range (topSineGamma n) := by rfl

/-- Membership characterization for `topSineSegment`. -/
@[simp] theorem mem_topSineSegment_iff {n : ℕ} {z : ↥unitSquare2D} :
    z ∈ topSineSegment n ↔ ∃ t : Set.Icc (0 : ℝ) 1, topSineGamma n t = z := by rfl

/-- The piecewise-linear topologist's sine curve model
$T = (\{0\} \times [0, 1]) \cup \bigcup_{n \ge 0} S_n$ inside `unitSquare2D`. -/
noncomputable def topSineZigzag : Set ↥unitSquare2D :=
  {z : ↥unitSquare2D | (z : EuclideanSpace ℝ (Fin 2)) 0 = 0} ∪ ⋃ n : ℕ, topSineSegment n

/-- Defining formula for `topSineZigzag`. -/
theorem topSineZigzag_def :
    topSineZigzag =
      {z : ↥unitSquare2D | (z : EuclideanSpace ℝ (Fin 2)) 0 = 0} ∪ ⋃ n : ℕ, topSineSegment n := by
  rfl

/-- Membership characterization for `topSineZigzag`. -/
@[simp] theorem mem_topSineZigzag_iff {z : ↥unitSquare2D} :
    z ∈ topSineZigzag ↔
      (z : EuclideanSpace ℝ (Fin 2)) 0 = 0 ∨ ∃ n : ℕ, z ∈ topSineSegment n := by
  simp [topSineZigzag]

private noncomputable def topSinePieceX (n : ℕ) (x t : ℝ) : ℝ :=
  if 2 * (3 : ℝ)⁻¹ ^ (n + 1) ≤ x then
    topSineGammaX n t
  else
    ((2 * (3 : ℝ)⁻¹ ^ (n + 1) - x) / (3 : ℝ)⁻¹ ^ (n + 1)) * topSineGammaX (n + 1) t +
      ((x - (3 : ℝ)⁻¹ ^ (n + 1)) / (3 : ℝ)⁻¹ ^ (n + 1)) * topSineGammaX n t

/-- Horizontal coordinate $h_1(x, t)$ of the piecewise-affine interpolation map on $[0, 1]^2$. -/
noncomputable def topSineHX (x t : ℝ) : ℝ :=
  @dite _ (∃ n : ℕ, x ∈ Set.Ioc ((3 : ℝ)⁻¹ ^ (n + 1)) ((3 : ℝ)⁻¹ ^ n)) (Classical.dec _)
    (fun hx ↦ topSinePieceX (@Nat.find _ (fun _ ↦ Classical.dec _) hx) x t) (fun _ ↦ 0)

private lemma exists_mem_Ioc_inv_three {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ n : ℕ, x ∈ Set.Ioc ((3 : ℝ)⁻¹ ^ (n + 1)) ((3 : ℝ)⁻¹ ^ n) := by
  classical
  have hpow0 : Tendsto (fun n : ℕ ↦ (3 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 3⁻¹) (by norm_num)
  have htend : Tendsto (fun n : ℕ ↦ (3 : ℝ)⁻¹ ^ (n + 1)) atTop (𝓝 0) := by
    simpa [pow_succ] using hpow0.mul_const (3 : ℝ)⁻¹
  have hex : ∃ n : ℕ, (3 : ℝ)⁻¹ ^ (n + 1) < x :=
    (htend.eventually (gt_mem_nhds hx.1)).exists
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases h : Nat.find hex with
  | zero => simpa using hx.2
  | succ k =>
    have hnot : ¬ (3 : ℝ)⁻¹ ^ (k + 1) < x := Nat.find_min hex (by omega)
    linarith

private lemma ioc_inv_three_unique {m n : ℕ} {x : ℝ}
    (hm : x ∈ Set.Ioc ((3 : ℝ)⁻¹ ^ (m + 1)) ((3 : ℝ)⁻¹ ^ m))
    (hn : x ∈ Set.Ioc ((3 : ℝ)⁻¹ ^ (n + 1)) ((3 : ℝ)⁻¹ ^ n)) : m = n := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (3 : ℝ)⁻¹ ^ n ≤ (3 : ℝ)⁻¹ ^ (m + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    linarith [hm.1, hn.2]
  · have hle : (3 : ℝ)⁻¹ ^ m ≤ (3 : ℝ)⁻¹ ^ (n + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    linarith [hn.1, hm.2]

private lemma topSineHX_of_mem_Ioc {n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ioc ((3 : ℝ)⁻¹ ^ (n + 1)) ((3 : ℝ)⁻¹ ^ n)) (t : ℝ) :
    topSineHX x t = topSinePieceX n x t := by
  dsimp only [topSineHX]
  split_ifs with hex
  · rw [ioc_inv_three_unique (@Nat.find_spec _ (fun _ ↦ Classical.dec _) hex) hx]
  · exact False.elim (hex ⟨n, hx⟩)

private lemma topSinePieceX_left_endpoint (n : ℕ) (t : ℝ) :
    topSinePieceX n ((3 : ℝ)⁻¹ ^ (n + 1)) t = topSineGammaX (n + 1) t := by
  have hpos : (0 : ℝ) < (3 : ℝ)⁻¹ ^ (n + 1) := inv_three_pow_pos (n + 1)
  dsimp only [topSinePieceX]
  split_ifs with hle
  · linarith
  · field_simp [hpos.ne']; ring

private lemma topSinePieceX_Gn {n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc ((3 : ℝ)⁻¹ ^ (n + 1)) (2 * (3 : ℝ)⁻¹ ^ (n + 1))) (t : ℝ) :
    topSinePieceX n x t =
      ((2 * (3 : ℝ)⁻¹ ^ (n + 1) - x) / (3 : ℝ)⁻¹ ^ (n + 1)) * topSineGammaX (n + 1) t +
        ((x - (3 : ℝ)⁻¹ ^ (n + 1)) / (3 : ℝ)⁻¹ ^ (n + 1)) * topSineGammaX n t := by
  have hpos : (0 : ℝ) < (3 : ℝ)⁻¹ ^ (n + 1) := inv_three_pow_pos (n + 1)
  dsimp only [topSinePieceX]
  split_ifs with hle
  · have heq : x = 2 * (3 : ℝ)⁻¹ ^ (n + 1) := le_antisymm hx.2 hle
    subst heq; field_simp [hpos.ne']; ring
  · rfl

private lemma topSineHX_of_mem_Icc {n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc ((3 : ℝ)⁻¹ ^ (n + 1)) ((3 : ℝ)⁻¹ ^ n)) (t : ℝ) :
    topSineHX x t = topSinePieceX n x t := by
  rcases eq_or_lt_of_le hx.1 with rfl | hlt
  · have hx' : (3 : ℝ)⁻¹ ^ (n + 1) ∈ Set.Ioc ((3 : ℝ)⁻¹ ^ (n + 2)) ((3 : ℝ)⁻¹ ^ (n + 1)) := by
      refine ⟨?_, le_rfl⟩
      rw [inv_three_pow_succ (n + 1)]
      linarith [inv_three_pow_pos (n + 1)]
    rw [topSineHX_of_mem_Ioc hx', topSinePieceX_left_endpoint]
    dsimp only [topSinePieceX]
    split_ifs with hle
    · rfl
    · linarith [inv_three_pow_succ (n + 1), inv_three_pow_pos (n + 1)]
  · exact topSineHX_of_mem_Ioc ⟨hlt, hx.2⟩ t

/-- At $x = 0$, `topSineHX` evaluates to $0$. -/
@[simp] theorem topSineHX_zero (t : ℝ) : topSineHX 0 t = 0 := by
  dsimp only [topSineHX]
  split_ifs with hex
  · rcases hex with ⟨n, hn⟩
    linarith [hn.1, inv_three_pow_pos (n + 1)]
  · rfl

/-- On $I_n = [2 \cdot 3^{-(n+1)}, 3^{-n}]$, `topSineHX x t` equals `topSineGammaX n t`. -/
theorem topSineHX_of_mem_In {n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc (2 * (3 : ℝ)⁻¹ ^ (n + 1)) ((3 : ℝ)⁻¹ ^ n)) (t : ℝ) :
    topSineHX x t = topSineGammaX n t := by
  have hx' : x ∈ Set.Icc ((3 : ℝ)⁻¹ ^ (n + 1)) ((3 : ℝ)⁻¹ ^ n) :=
    ⟨by linarith [hx.1, inv_three_pow_pos (n + 1)], hx.2⟩
  rw [topSineHX_of_mem_Icc hx']
  dsimp only [topSinePieceX]
  split_ifs with hle
  · rfl
  · linarith [hx.1]

/-- On $G_n = [3^{-(n+1)}, 2 \cdot 3^{-(n+1)}]$, `topSineHX x t` linearly interpolates between
`topSineGammaX (n + 1) t` and `topSineGammaX n t`. -/
theorem topSineHX_of_mem_Gn {n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc ((3 : ℝ)⁻¹ ^ (n + 1)) (2 * (3 : ℝ)⁻¹ ^ (n + 1))) (t : ℝ) :
    topSineHX x t =
      ((2 * (3 : ℝ)⁻¹ ^ (n + 1) - x) / (3 : ℝ)⁻¹ ^ (n + 1)) * topSineGammaX (n + 1) t +
        ((x - (3 : ℝ)⁻¹ ^ (n + 1)) / (3 : ℝ)⁻¹ ^ (n + 1)) * topSineGammaX n t := by
  have hx' : x ∈ Set.Icc ((3 : ℝ)⁻¹ ^ (n + 1)) ((3 : ℝ)⁻¹ ^ n) :=
    ⟨hx.1, by linarith [hx.2, inv_three_pow_succ n, inv_three_pow_pos n]⟩
  rw [topSineHX_of_mem_Icc hx', topSinePieceX_Gn hx]

private lemma topSineHX_bounds {x t : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ topSineHX x t ∧ topSineHX x t ≤ 2 * x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hxpos
  · simp
  · rcases exists_mem_Ioc_inv_three ⟨hxpos, hx.2⟩ with ⟨n, hn⟩
    have hbn := topSineGammaX_bounds n ht
    have hbn1 := topSineGammaX_bounds (n + 1) ht
    have hrn : (3 : ℝ)⁻¹ ^ n = 3 * (3 : ℝ)⁻¹ ^ (n + 1) := by
      rw [inv_three_pow_succ n]; ring
    by_cases hmid : 2 * (3 : ℝ)⁻¹ ^ (n + 1) ≤ x
    · rw [topSineHX_of_mem_In ⟨hmid, hn.2⟩]
      exact ⟨(inv_three_pow_pos (n + 1)).le.trans hbn.1, by linarith⟩
    · push Not at hmid
      rw [topSineHX_of_mem_Gn ⟨hn.1.le, hmid.le⟩]
      have hpos : (0 : ℝ) < (3 : ℝ)⁻¹ ^ (n + 1) := inv_three_pow_pos (n + 1)
      have ha : 0 ≤ (2 * (3 : ℝ)⁻¹ ^ (n + 1) - x) / (3 : ℝ)⁻¹ ^ (n + 1) :=
        div_nonneg (by linarith) hpos.le
      have hb : 0 ≤ (x - (3 : ℝ)⁻¹ ^ (n + 1)) / (3 : ℝ)⁻¹ ^ (n + 1) :=
        div_nonneg (by linarith [hn.1]) hpos.le
      constructor
      · exact add_nonneg (mul_nonneg ha ((inv_three_pow_pos (n + 2)).le.trans hbn1.1))
          (mul_nonneg hb ((inv_three_pow_pos (n + 1)).le.trans hbn.1))
      · have h1 : ((2 * (3 : ℝ)⁻¹ ^ (n + 1) - x) / (3 : ℝ)⁻¹ ^ (n + 1)) *
            topSineGammaX (n + 1) t ≤ 2 * (3 : ℝ)⁻¹ ^ (n + 1) - x := by
          have := mul_le_mul_of_nonneg_left hbn1.2 ha
          rwa [div_mul_cancel₀ _ hpos.ne'] at this
        have h2 : ((x - (3 : ℝ)⁻¹ ^ (n + 1)) / (3 : ℝ)⁻¹ ^ (n + 1)) *
            topSineGammaX n t ≤ 3 * (x - (3 : ℝ)⁻¹ ^ (n + 1)) := by
          have := mul_le_mul_of_nonneg_left hbn.2 hb
          rw [hrn] at this
          calc ((x - (3 : ℝ)⁻¹ ^ (n + 1)) / (3 : ℝ)⁻¹ ^ (n + 1)) * topSineGammaX n t
              ≤ ((x - (3 : ℝ)⁻¹ ^ (n + 1)) / (3 : ℝ)⁻¹ ^ (n + 1)) *
                (3 * (3 : ℝ)⁻¹ ^ (n + 1)) := this
            _ = 3 * (x - (3 : ℝ)⁻¹ ^ (n + 1)) := by field_simp [hpos.ne']
        linarith

private lemma topSineHX_mem_Icc {x t : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : topSineHX x t ∈ Set.Icc (0 : ℝ) 1 := by
  rcases eq_or_lt_of_le hx.1 with rfl | hxpos
  · simp
  · rcases exists_mem_Ioc_inv_three ⟨hxpos, hx.2⟩ with ⟨n, hn⟩
    have hbn := topSineGammaX_mem_Icc n ht
    have hbn1 := topSineGammaX_mem_Icc (n + 1) ht
    by_cases hmid : 2 * (3 : ℝ)⁻¹ ^ (n + 1) ≤ x
    · rw [topSineHX_of_mem_In ⟨hmid, hn.2⟩]; exact hbn
    · push Not at hmid
      rw [topSineHX_of_mem_Gn ⟨hn.1.le, hmid.le⟩]
      have hpos : (0 : ℝ) < (3 : ℝ)⁻¹ ^ (n + 1) := inv_three_pow_pos (n + 1)
      set α := (2 * (3 : ℝ)⁻¹ ^ (n + 1) - x) / (3 : ℝ)⁻¹ ^ (n + 1)
      set β := (x - (3 : ℝ)⁻¹ ^ (n + 1)) / (3 : ℝ)⁻¹ ^ (n + 1)
      have hα : 0 ≤ α := div_nonneg (by linarith) hpos.le
      have hβ : 0 ≤ β := div_nonneg (by linarith [hn.1]) hpos.le
      have hsum : α + β = 1 := by dsimp only [α, β]; field_simp [hpos.ne']; ring
      exact ⟨add_nonneg (mul_nonneg hα hbn1.1) (mul_nonneg hβ hbn.1),
        by nlinarith [hbn1.2, hbn.2]⟩

private lemma topSineHX_diff_single_block {n : ℕ} {x y t : ℝ}
    (hy : (3 : ℝ)⁻¹ ^ (n + 1) ≤ y) (hyx : y ≤ x) (hx : x ≤ (3 : ℝ)⁻¹ ^ n)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ topSineHX x t - topSineHX y t ∧ topSineHX x t - topSineHX y t ≤ (8 / 3 : ℝ) * (x - y) := by
  have hbn := topSineGammaX_bounds n ht
  have hbn1 := topSineGammaX_bounds (n + 1) ht
  have hrn : (3 : ℝ)⁻¹ ^ n = 3 * (3 : ℝ)⁻¹ ^ (n + 1) := by rw [inv_three_pow_succ n]; ring
  have hrn1 : (3 : ℝ)⁻¹ ^ (n + 2) = (3 : ℝ)⁻¹ ^ (n + 1) / 3 := inv_three_pow_succ (n + 1)
  have hdiff_nonneg : 0 ≤ topSineGammaX n t - topSineGammaX (n + 1) t := by linarith [hbn.1, hbn1.2]
  have hdiff_le : topSineGammaX n t - topSineGammaX (n + 1) t ≤
      (8 / 3 : ℝ) * (3 : ℝ)⁻¹ ^ (n + 1) := by linarith [hbn.2, hbn1.1]
  have hpos : (0 : ℝ) < (3 : ℝ)⁻¹ ^ (n + 1) := inv_three_pow_pos (n + 1)
  have hGn_step : ∀ {u v : ℝ},
      u ∈ Set.Icc ((3 : ℝ)⁻¹ ^ (n + 1)) (2 * (3 : ℝ)⁻¹ ^ (n + 1)) →
      v ∈ Set.Icc ((3 : ℝ)⁻¹ ^ (n + 1)) (2 * (3 : ℝ)⁻¹ ^ (n + 1)) → v ≤ u →
      0 ≤ topSineHX u t - topSineHX v t ∧
        topSineHX u t - topSineHX v t ≤ (8 / 3 : ℝ) * (u - v) := by
    intro u v hu hv hvu
    rw [topSineHX_of_mem_Gn hu, topSineHX_of_mem_Gn hv]
    have hlin :
        (((2 * (3 : ℝ)⁻¹ ^ (n + 1) - u) / (3 : ℝ)⁻¹ ^ (n + 1)) * topSineGammaX (n + 1) t +
          ((u - (3 : ℝ)⁻¹ ^ (n + 1)) / (3 : ℝ)⁻¹ ^ (n + 1)) * topSineGammaX n t) -
        (((2 * (3 : ℝ)⁻¹ ^ (n + 1) - v) / (3 : ℝ)⁻¹ ^ (n + 1)) * topSineGammaX (n + 1) t +
          ((v - (3 : ℝ)⁻¹ ^ (n + 1)) / (3 : ℝ)⁻¹ ^ (n + 1)) * topSineGammaX n t) =
        ((u - v) / (3 : ℝ)⁻¹ ^ (n + 1)) * (topSineGammaX n t - topSineGammaX (n + 1) t) := by
      field_simp [hpos.ne']; ring
    rw [hlin]
    have hq : 0 ≤ (u - v) / (3 : ℝ)⁻¹ ^ (n + 1) := div_nonneg (by linarith) hpos.le
    refine ⟨mul_nonneg hq hdiff_nonneg, ?_⟩
    have hm := mul_le_mul_of_nonneg_left hdiff_le hq
    calc ((u - v) / (3 : ℝ)⁻¹ ^ (n + 1)) * (topSineGammaX n t - topSineGammaX (n + 1) t)
        ≤ ((u - v) / (3 : ℝ)⁻¹ ^ (n + 1)) * ((8 / 3 : ℝ) * (3 : ℝ)⁻¹ ^ (n + 1)) := hm
      _ = (8 / 3 : ℝ) * (u - v) := by field_simp [hpos.ne']
  by_cases hy_mid : 2 * (3 : ℝ)⁻¹ ^ (n + 1) ≤ y
  · rw [topSineHX_of_mem_In ⟨hy_mid.trans hyx, hx⟩, topSineHX_of_mem_In ⟨hy_mid, hyx.trans hx⟩]
    exact ⟨by linarith, by nlinarith⟩
  · push Not at hy_mid
    by_cases hx_mid : 2 * (3 : ℝ)⁻¹ ^ (n + 1) ≤ x
    · have hmid_mem : 2 * (3 : ℝ)⁻¹ ^ (n + 1) ∈
          Set.Icc ((3 : ℝ)⁻¹ ^ (n + 1)) (2 * (3 : ℝ)⁻¹ ^ (n + 1)) :=
        ⟨by linarith, le_rfl⟩
      have h1 := hGn_step hmid_mem ⟨hy, hy_mid.le⟩ hy_mid.le
      have h2 : topSineHX x t = topSineHX (2 * (3 : ℝ)⁻¹ ^ (n + 1)) t := by
        rw [topSineHX_of_mem_In ⟨hx_mid, hx⟩, topSineHX_of_mem_In ⟨le_rfl, by linarith⟩]
      rw [h2]
      exact ⟨h1.1, h1.2.trans (by nlinarith)⟩
    · push Not at hx_mid
      exact hGn_step ⟨hy.trans hyx, hx_mid.le⟩ ⟨hy, hy_mid.le⟩ hyx

private lemma topSineHX_lipschitz_x_aux :
    ∀ (d nx : ℕ) {x y t : ℝ},
      x ∈ Set.Icc ((3 : ℝ)⁻¹ ^ (nx + 1)) ((3 : ℝ)⁻¹ ^ nx) →
      y ∈ Set.Icc ((3 : ℝ)⁻¹ ^ (nx + d + 1)) ((3 : ℝ)⁻¹ ^ (nx + d)) →
      y ≤ x → t ∈ Set.Icc (0 : ℝ) 1 →
      0 ≤ topSineHX x t - topSineHX y t ∧ topSineHX x t - topSineHX y t ≤ (8 / 3 : ℝ) * (x - y)
  | 0, nx, x, y, t, hx, hy, hyx, ht =>
    topSineHX_diff_single_block (by simpa using hy.1) hyx hx.2 ht
  | d + 1, nx, x, y, t, hx, hy, _, ht => by
    set z := (3 : ℝ)⁻¹ ^ (nx + d + 1)
    have hyz : y ≤ z := by simpa [z, Nat.add_assoc] using hy.2
    have hzx : z ≤ x := (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)).trans hx.1
    have hz_mem : z ∈ Set.Icc ((3 : ℝ)⁻¹ ^ (nx + d + 1)) ((3 : ℝ)⁻¹ ^ (nx + d)) :=
      ⟨le_rfl, pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)⟩
    have h1 := topSineHX_lipschitz_x_aux d nx hx hz_mem hzx ht
    have h2 := topSineHX_diff_single_block (n := nx + d + 1)
      (by simpa [Nat.add_assoc] using hy.1) hyz le_rfl ht
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

private lemma abs_topSineHX_sub_le_x {x y t : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |topSineHX x t - topSineHX y t| ≤ (8 / 3 : ℝ) * |x - y| := by
  have hle : ∀ {u v : ℝ}, u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 → v ≤ u →
      |topSineHX u t - topSineHX v t| ≤ (8 / 3 : ℝ) * |u - v| := by
    intro u v hu hv hvu
    rcases eq_or_lt_of_le hv.1 with rfl | hvpos
    · have hb := topSineHX_bounds hu ht
      rw [topSineHX_zero, sub_zero, sub_zero, abs_of_nonneg hb.1, abs_of_nonneg hu.1]
      linarith [hb.2, hu.1]
    · rcases exists_mem_Ioc_inv_three ⟨hvpos, hv.2⟩ with ⟨nv, hnv⟩
      rcases exists_mem_Ioc_inv_three ⟨hvpos.trans_le hvu, hu.2⟩ with ⟨nu, hnu⟩
      have hnu_le : nu ≤ nv := by
        by_contra hlt; push Not at hlt
        have hpow : (3 : ℝ)⁻¹ ^ nu ≤ (3 : ℝ)⁻¹ ^ (nv + 1) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        linarith [hnu.2, hnv.1]
      have hstep := topSineHX_lipschitz_x_aux (nv - nu) nu ⟨hnu.1.le, hnu.2⟩
        ⟨by simpa [Nat.add_sub_of_le hnu_le] using hnv.1.le,
         by simpa [Nat.add_sub_of_le hnu_le] using hnv.2⟩ hvu ht
      rw [abs_of_nonneg hstep.1, abs_of_nonneg (sub_nonneg.mpr hvu)]
      exact hstep.2
  rcases le_total y x with hyx | hxy
  · exact hle hx hy hyx
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact hle hy hx hxy

private lemma abs_topSineGammaX_sub_le (n : ℕ) (t s : ℝ) :
    |topSineGammaX n t - topSineGammaX n s| ≤ (2 / 3 : ℝ) * |t - s| := by
  have hr : (3 : ℝ)⁻¹ ^ n - (3 : ℝ)⁻¹ ^ (n + 1) = (2 / 3 : ℝ) * (3 : ℝ)⁻¹ ^ n := by
    rw [inv_three_pow_succ n]; ring
  have hle1 : (3 : ℝ)⁻¹ ^ n ≤ 1 := inv_three_pow_le_one n
  have hpos : (0 : ℝ) ≤ (2 / 3 : ℝ) * (3 : ℝ)⁻¹ ^ n := by positivity
  dsimp only [topSineGammaX]
  split_ifs
  · have heq : ((1 - t) * (3 : ℝ)⁻¹ ^ n + t * (3 : ℝ)⁻¹ ^ (n + 1)) -
        ((1 - s) * (3 : ℝ)⁻¹ ^ n + s * (3 : ℝ)⁻¹ ^ (n + 1)) =
        -((2 / 3 : ℝ) * (3 : ℝ)⁻¹ ^ n * (t - s)) := by linear_combination -(t - s) * hr
    rw [heq, abs_neg, abs_mul, abs_of_nonneg hpos]
    nlinarith [abs_nonneg (t - s)]
  · have heq : (t * (3 : ℝ)⁻¹ ^ n + (1 - t) * (3 : ℝ)⁻¹ ^ (n + 1)) -
        (s * (3 : ℝ)⁻¹ ^ n + (1 - s) * (3 : ℝ)⁻¹ ^ (n + 1)) =
        (2 / 3 : ℝ) * (3 : ℝ)⁻¹ ^ n * (t - s) := by linear_combination (t - s) * hr
    rw [heq, abs_mul, abs_of_nonneg hpos]
    nlinarith [abs_nonneg (t - s)]

private lemma abs_topSineHX_sub_le_t {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (t s : ℝ) :
    |topSineHX x t - topSineHX x s| ≤ (2 / 3 : ℝ) * |t - s| := by
  rcases eq_or_lt_of_le hx.1 with rfl | hxpos
  · simp [abs_nonneg]
  · rcases exists_mem_Ioc_inv_three ⟨hxpos, hx.2⟩ with ⟨n, hn⟩
    by_cases hmid : 2 * (3 : ℝ)⁻¹ ^ (n + 1) ≤ x
    · rw [topSineHX_of_mem_In ⟨hmid, hn.2⟩, topSineHX_of_mem_In ⟨hmid, hn.2⟩]
      exact abs_topSineGammaX_sub_le n t s
    · push Not at hmid
      rw [topSineHX_of_mem_Gn ⟨hn.1.le, hmid.le⟩, topSineHX_of_mem_Gn ⟨hn.1.le, hmid.le⟩]
      have hpos : (0 : ℝ) < (3 : ℝ)⁻¹ ^ (n + 1) := inv_three_pow_pos (n + 1)
      set α := (2 * (3 : ℝ)⁻¹ ^ (n + 1) - x) / (3 : ℝ)⁻¹ ^ (n + 1)
      set β := (x - (3 : ℝ)⁻¹ ^ (n + 1)) / (3 : ℝ)⁻¹ ^ (n + 1)
      have hα : 0 ≤ α := div_nonneg (by linarith) hpos.le
      have hβ : 0 ≤ β := div_nonneg (by linarith [hn.1]) hpos.le
      have hsum : α + β = 1 := by dsimp only [α, β]; field_simp [hpos.ne']; ring
      have hsplit : (α * topSineGammaX (n + 1) t + β * topSineGammaX n t) -
          (α * topSineGammaX (n + 1) s + β * topSineGammaX n s) =
          α * (topSineGammaX (n + 1) t - topSineGammaX (n + 1) s) +
            β * (topSineGammaX n t - topSineGammaX n s) := by ring
      rw [hsplit]
      calc |α * (topSineGammaX (n + 1) t - topSineGammaX (n + 1) s) +
              β * (topSineGammaX n t - topSineGammaX n s)|
          ≤ |α * (topSineGammaX (n + 1) t - topSineGammaX (n + 1) s)| +
              |β * (topSineGammaX n t - topSineGammaX n s)| := abs_add_le _ _
        _ = α * |topSineGammaX (n + 1) t - topSineGammaX (n + 1) s| +
              β * |topSineGammaX n t - topSineGammaX n s| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
        _ ≤ α * ((2 / 3 : ℝ) * |t - s|) + β * ((2 / 3 : ℝ) * |t - s|) :=
          add_le_add (mul_le_mul_of_nonneg_left (abs_topSineGammaX_sub_le (n + 1) t s) hα)
            (mul_le_mul_of_nonneg_left (abs_topSineGammaX_sub_le n t s) hβ)
        _ = (2 / 3 : ℝ) * |t - s| := by linear_combination ((2 / 3 : ℝ) * |t - s|) * hsum

/-- The piecewise-affine interpolation map $h : [0, 1]^2 \to [0, 1]^2$ sending $C \times [0, 1]$
onto the zigzag $T$. -/
noncomputable def topSineH (z : ↥unitSquare2D) : ↥unitSquare2D :=
  mkSq (topSineHX ((z : EuclideanSpace ℝ (Fin 2)) 0) ((z : EuclideanSpace ℝ (Fin 2)) 1))
    ((z : EuclideanSpace ℝ (Fin 2)) 1) (topSineHX_mem_Icc (z.2 0) (z.2 1)) (z.2 1)

@[simp] theorem topSineH_coe_zero (z : ↥unitSquare2D) :
    ((topSineH z : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 0 =
      topSineHX ((z : EuclideanSpace ℝ (Fin 2)) 0) ((z : EuclideanSpace ℝ (Fin 2)) 1) := by rfl

@[simp] theorem topSineH_coe_one (z : ↥unitSquare2D) :
    ((topSineH z : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 1 =
      (z : EuclideanSpace ℝ (Fin 2)) 1 := by rfl

/-- Euclidean Lipschitz bound $\mathrm{Lip}(h) \le \sqrt{77} / 3$ for `topSineH`. -/
theorem lipschitzWith_topSineH :
    LipschitzWith (Real.toNNReal (Real.sqrt 77 / 3)) topSineH := by
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  have hc_pos : 0 ≤ Real.sqrt 77 / 3 := by positivity
  rw [Real.coe_toNNReal _ hc_pos]
  refine dist_le_of_sq_le_sq hc_pos ?_
  set a := |(z : EuclideanSpace ℝ (Fin 2)) 0 - (w : EuclideanSpace ℝ (Fin 2)) 0|
  set b := |(z : EuclideanSpace ℝ (Fin 2)) 1 - (w : EuclideanSpace ℝ (Fin 2)) 1|
  have ha : 0 ≤ a := abs_nonneg _
  have hb : 0 ≤ b := abs_nonneg _
  have h1 : |((topSineH z : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 0 -
      ((topSineH w : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 0| ≤
      (8 / 3 : ℝ) * a + (2 / 3 : ℝ) * b := by
    simp only [topSineH_coe_zero]
    calc |topSineHX ((z : EuclideanSpace ℝ (Fin 2)) 0) ((z : EuclideanSpace ℝ (Fin 2)) 1) -
            topSineHX ((w : EuclideanSpace ℝ (Fin 2)) 0) ((w : EuclideanSpace ℝ (Fin 2)) 1)|
        ≤ |topSineHX ((z : EuclideanSpace ℝ (Fin 2)) 0) ((z : EuclideanSpace ℝ (Fin 2)) 1) -
            topSineHX ((w : EuclideanSpace ℝ (Fin 2)) 0) ((z : EuclideanSpace ℝ (Fin 2)) 1)| +
          |topSineHX ((w : EuclideanSpace ℝ (Fin 2)) 0) ((z : EuclideanSpace ℝ (Fin 2)) 1) -
            topSineHX ((w : EuclideanSpace ℝ (Fin 2)) 0) ((w : EuclideanSpace ℝ (Fin 2)) 1)| :=
          abs_sub_le _ _ _
      _ ≤ (8 / 3 : ℝ) * a + (2 / 3 : ℝ) * b :=
          add_le_add (abs_topSineHX_sub_le_x (z.2 0) (w.2 0) (z.2 1))
            (abs_topSineHX_sub_le_t (w.2 0) _ _)
  have hsq1 : (((topSineH z : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 0 -
      ((topSineH w : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 ≤
      ((8 / 3 : ℝ) * a + (2 / 3 : ℝ) * b) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hsq2 : (((topSineH z : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 1 -
      ((topSineH w : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 = b ^ 2 := by
    simp only [topSineH_coe_one, b, sq_abs]
  have hc_sq : (Real.sqrt 77 / 3) ^ 2 = (77 / 9 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hab_sq : (((z : EuclideanSpace ℝ (Fin 2)) 0 - (w : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 +
      ((z : EuclideanSpace ℝ (Fin 2)) 1 - (w : EuclideanSpace ℝ (Fin 2)) 1) ^ 2) =
      a ^ 2 + b ^ 2 := by simp [a, b, sq_abs]
  rw [hsq2, hc_sq, hab_sq]
  have hquad : 0 ≤ (9 * a ^ 2 + (2 * a - 8 * b) ^ 2) / 9 := by positivity
  nlinarith

/-! ### 3. Stage-0 map `g = h / 3`, four-contraction tail stages, and `topSineNIFS` -/

/-- The stage-$0$ contraction $g(z) = h(z) / 3$ on `unitSquare2D`. -/
noncomputable def topSineStageZeroMap (z : ↥unitSquare2D) : ↥unitSquare2D :=
  mkSq (((topSineH z : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 0 / 3)
    (((topSineH z : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 1 / 3)
    ⟨by linarith [((topSineH z).2 0).1], by linarith [((topSineH z).2 0).2]⟩
    ⟨by linarith [((topSineH z).2 1).1], by linarith [((topSineH z).2 1).2]⟩

@[simp] theorem topSineStageZeroMap_coe_zero (z : ↥unitSquare2D) :
    ((topSineStageZeroMap z : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 0 =
      ((topSineH z : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 0 / 3 := by rfl

@[simp] theorem topSineStageZeroMap_coe_one (z : ↥unitSquare2D) :
    ((topSineStageZeroMap z : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 1 =
      ((topSineH z : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 1 / 3 := by rfl

/-- In ambient coordinates, `topSineStageZeroMap z` equals `(1 / 3) • topSineH z`. -/
theorem coe_topSineStageZeroMap (z : ↥unitSquare2D) :
    (topSineStageZeroMap z : EuclideanSpace ℝ (Fin 2)) =
      (1 / 3 : ℝ) • (topSineH z : EuclideanSpace ℝ (Fin 2)) := by
  apply euclid2_ext <;> simp [PiLp.smul_apply, div_eq_inv_mul]

/-- Euclidean Lipschitz contraction bound $\mathrm{Lip}(g) \le \sqrt{77} / 9$ for
`topSineStageZeroMap`. -/
theorem lipschitzWith_topSineStageZeroMap :
    LipschitzWith (Real.toNNReal (Real.sqrt 77 / 9)) topSineStageZeroMap := by
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  have hc_pos : 0 ≤ Real.sqrt 77 / 9 := by positivity
  rw [Real.coe_toNNReal _ hc_pos]
  have hd : dist (topSineStageZeroMap z) (topSineStageZeroMap w) =
      (1 / 3 : ℝ) * dist (topSineH z) (topSineH w) := by
    have hsq : dist (topSineStageZeroMap z) (topSineStageZeroMap w) ^ 2 =
        ((1 / 3 : ℝ) * dist (topSineH z) (topSineH w)) ^ 2 := by
      rw [Subtype.dist_eq, Subtype.dist_eq, mul_pow, dist_sq_euclid2, dist_sq_euclid2,
        topSineStageZeroMap_coe_zero, topSineStageZeroMap_coe_zero,
        topSineStageZeroMap_coe_one, topSineStageZeroMap_coe_one]
      ring
    exact sq_eq_sq₀ dist_nonneg (by positivity) |>.mp hsq
  have hH := lipschitzWith_topSineH.dist_le_mul z w
  rw [Real.coe_toNNReal _ (by positivity)] at hH
  rw [hd]
  linarith

/-- Strict contraction inequality $\sqrt{77} / 9 < 1$. -/
theorem sqrt_seventySeven_div_nine_lt_one : Real.sqrt 77 / 9 < 1 := by
  have hlt : Real.sqrt 77 < Real.sqrt 81 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h81 : Real.sqrt 81 = 9 := by
    rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

private lemma tail_coord0_mem_Icc (a : Fin 2) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (x + 2 * (a.1 : ℝ)) / 3 ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases a
  · exact ⟨by norm_num; linarith [hx.1], by norm_num; linarith [hx.2]⟩
  · exact ⟨by norm_num; linarith [hx.1], by norm_num; linarith [hx.2]⟩

private lemma tail_coord1_mem_Icc (b : Fin 2) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (y + (b.1 : ℝ)) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases b
  · exact ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩
  · exact ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩

/-- The four affine contractions $(x/3, y/2)$, $((x+2)/3, y/2)$, $(x/3, (y+1)/2)$, and
$((x+2)/3, (y+1)/2)$ on `unitSquare2D` used at every stage $j \ge 1$. -/
noncomputable def topSineTailMap (p : Fin 2 × Fin 2) (z : ↥unitSquare2D) : ↥unitSquare2D :=
  mkSq (((z : EuclideanSpace ℝ (Fin 2)) 0 + 2 * (p.1.1 : ℝ)) / 3)
    (((z : EuclideanSpace ℝ (Fin 2)) 1 + (p.2.1 : ℝ)) / 2)
    (tail_coord0_mem_Icc p.1 (z.2 0)) (tail_coord1_mem_Icc p.2 (z.2 1))

@[simp] theorem topSineTailMap_coe_zero (p : Fin 2 × Fin 2) (z : ↥unitSquare2D) :
    ((topSineTailMap p z : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 0 =
      ((z : EuclideanSpace ℝ (Fin 2)) 0 + 2 * (p.1.1 : ℝ)) / 3 := by rfl

@[simp] theorem topSineTailMap_coe_one (p : Fin 2 × Fin 2) (z : ↥unitSquare2D) :
    ((topSineTailMap p z : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 1 =
      ((z : EuclideanSpace ℝ (Fin 2)) 1 + (p.2.1 : ℝ)) / 2 := by rfl

/-- Each tail map `topSineTailMap p` is Lipschitz with constant `1 / 2` in the Euclidean metric. -/
theorem lipschitzWith_topSineTailMap (p : Fin 2 × Fin 2) :
    LipschitzWith (1 / 2) (topSineTailMap p) := by
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  change dist (topSineTailMap p z) (topSineTailMap p w) ≤ (1 / 2 : ℝ) * dist z w
  refine dist_le_of_sq_le_sq (by norm_num) ?_
  simp only [topSineTailMap_coe_zero, topSineTailMap_coe_one]
  have h0 : 0 ≤ ((z : EuclideanSpace ℝ (Fin 2)) 0 - (w : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 :=
    sq_nonneg _
  nlinarith

private lemma half_le_sqrt77_div_nine :
    (1 / 2 : ℝ≥0) ≤ Real.toNNReal (Real.sqrt 77 / 9) := by
  rw [← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    Real.coe_toNNReal _ (by positivity)]
  have hlt : (9 / 2 : ℝ) ≤ Real.sqrt 77 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  linarith

/-- Zero-based stage index sets: `Unit` at stage `0` and `Fin 2 × Fin 2` at stages `j + 1`. -/
@[expose]
def topSineIndex : ℕ → Type
  | 0 => Unit
  | _ + 1 => Fin 2 × Fin 2

/-- Decidable equality on `topSineIndex j`. -/
instance instDecidableEqTopSineIndex : ∀ j : ℕ, DecidableEq (topSineIndex j)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | _ + 1 => inferInstanceAs (DecidableEq (Fin 2 × Fin 2))

/-- `Fintype` structure on `topSineIndex j`. -/
instance instFintypeTopSineIndex : ∀ j : ℕ, Fintype (topSineIndex j)
  | 0 => inferInstanceAs (Fintype Unit)
  | _ + 1 => inferInstanceAs (Fintype (Fin 2 × Fin 2))

/-- Finiteness of `topSineIndex j`. -/
instance instFiniteTopSineIndex (j : ℕ) : Finite (topSineIndex j) := Fintype.finite inferInstance

/-- Nonemptiness of `topSineIndex j`. -/
instance instNonemptyTopSineIndex : ∀ j : ℕ, Nonempty (topSineIndex j)
  | 0 => ⟨()⟩
  | _ + 1 => ⟨(0, 0)⟩

/-- Stage maps of `topSineNIFS`: `topSineStageZeroMap` at stage `0` and `topSineTailMap` at stages
`j + 1`. -/
noncomputable def topSineStageMap : (j : ℕ) → topSineIndex j → ↥unitSquare2D → ↥unitSquare2D
  | 0, _ => topSineStageZeroMap
  | _ + 1, p => topSineTailMap p

@[simp] theorem topSineStageMap_zero (u : Unit) :
    topSineStageMap 0 u = topSineStageZeroMap := by rfl

@[simp] theorem topSineStageMap_succ (m : ℕ) (p : Fin 2 × Fin 2) :
    topSineStageMap (m + 1) p = topSineTailMap p := by rfl

/-- The non-autonomous IFS on `unitSquare2D` with uniform contraction factor $\sqrt{77} / 9 < 1$
whose limit set is homeomorphic to the closed topologist's sine curve. -/
noncomputable def topSineNIFS : NonautonomousIFS ↥unitSquare2D topSineIndex where
  contractionFactor := Real.toNNReal (Real.sqrt 77 / 9)
  contractionFactor_lt_one := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one, Real.coe_toNNReal _ (by positivity)]
    exact sqrt_seventySeven_div_nine_lt_one
  map := topSineStageMap
  lipschitz
    | 0, _ => lipschitzWith_topSineStageZeroMap
    | _ + 1, p => (lipschitzWith_topSineTailMap p).weaken half_le_sqrt77_div_nine

@[simp] theorem topSineNIFS_contractionFactor :
    topSineNIFS.contractionFactor = Real.toNNReal (Real.sqrt 77 / 9) := by rfl

@[simp] theorem topSineNIFS_map_zero (u : Unit) :
    topSineNIFS.map 0 u = topSineStageZeroMap := by rfl

@[simp] theorem topSineNIFS_map_succ (m : ℕ) (p : Fin 2 × Fin 2) :
    topSineNIFS.map (m + 1) p = topSineTailMap p := by rfl

/-! ### 4. Cantor cylinder $J_j = C \times [0, 1]$ ($j \ge 1$) and limit set $J = T / 3$ -/

/-- The Cantor cylinder $C \times [0, 1]$ inside `unitSquare2D`. -/
def cantorCylinder : Set ↥unitSquare2D :=
  {z : ↥unitSquare2D | (z : EuclideanSpace ℝ (Fin 2)) 0 ∈ cantorSet ∧
    (z : EuclideanSpace ℝ (Fin 2)) 1 ∈ Set.Icc (0 : ℝ) 1}

/-- Defining formula for `cantorCylinder`. -/
theorem cantorCylinder_def :
    cantorCylinder =
      {z : ↥unitSquare2D | (z : EuclideanSpace ℝ (Fin 2)) 0 ∈ cantorSet ∧
        (z : EuclideanSpace ℝ (Fin 2)) 1 ∈ Set.Icc (0 : ℝ) 1} := by rfl

/-- Membership characterization for `cantorCylinder`. -/
@[simp] theorem mem_cantorCylinder_iff {z : ↥unitSquare2D} :
    z ∈ cantorCylinder ↔ (z : EuclideanSpace ℝ (Fin 2)) 0 ∈ cantorSet := by
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, z.2 1⟩⟩

private lemma isCompact_cantorCylinder : IsCompact cantorCylinder := by
  have hcl : IsClosed cantorCylinder := by
    have heq : cantorCylinder =
        (fun z : ↥unitSquare2D ↦ (z : EuclideanSpace ℝ (Fin 2)) 0) ⁻¹' cantorSet := by
      ext z; simp
    rw [heq]
    exact isClosed_cantorSet.preimage
      ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
  exact hcl.isCompact

private lemma cantorCylinder_nonempty : cantorCylinder.Nonempty :=
  ⟨mkSq 0 0 (Set.left_mem_Icc.mpr zero_le_one) (Set.left_mem_Icc.mpr zero_le_one),
    by rw [mem_cantorCylinder_iff, mkSq_coe_zero]; exact zero_mem_cantorSet⟩

private lemma isHyperbolicIFSWith_topSineTailMap :
    Dynamics.IsHyperbolicIFSWith (Real.toNNReal (Real.sqrt 77 / 9)) topSineTailMap := by
  rw [Dynamics.isHyperbolicIFSWith_iff]
  refine ⟨?_, fun p ↦ (lipschitzWith_topSineTailMap p).weaken half_le_sqrt77_div_nine⟩
  rw [← NNReal.coe_lt_coe, NNReal.coe_one, Real.coe_toNNReal _ (by positivity)]
  exact sqrt_seventySeven_div_nine_lt_one

private lemma iUnion_topSineTailMap_cantorCylinder :
    (⋃ p : Fin 2 × Fin 2, topSineTailMap p '' cantorCylinder) = cantorCylinder := by
  ext z
  simp only [Set.mem_iUnion, Set.mem_image, mem_cantorCylinder_iff]
  constructor
  · rintro ⟨⟨a, b⟩, w, hw, rfl⟩
    rw [cantorSet_eq_union_halves]
    fin_cases a
    · exact Or.inl ⟨(w : EuclideanSpace ℝ (Fin 2)) 0, hw, by simp⟩
    · exact Or.inr ⟨(w : EuclideanSpace ℝ (Fin 2)) 0, hw, by simp [add_comm]⟩
  · intro hz
    rw [cantorSet_eq_union_halves] at hz
    have hy : (z : EuclideanSpace ℝ (Fin 2)) 1 ∈ Set.Icc (0 : ℝ) 1 := z.2 1
    obtain ⟨b : Fin 2, y : ℝ, hy_mem : y ∈ Set.Icc (0 : ℝ) 1, hy_eq⟩ :
        ∃ (b : Fin 2) (y : ℝ), y ∈ Set.Icc (0 : ℝ) 1 ∧
          (y + (b.1 : ℝ)) / 2 = (z : EuclideanSpace ℝ (Fin 2)) 1 := by
      by_cases hhalf : (z : EuclideanSpace ℝ (Fin 2)) 1 ≤ 1 / 2
      · exact ⟨0, 2 * (z : EuclideanSpace ℝ (Fin 2)) 1,
          ⟨by linarith [hy.1], by linarith⟩, by simp⟩
      · refine ⟨1, 2 * (z : EuclideanSpace ℝ (Fin 2)) 1 - 1,
          ⟨by linarith, by linarith [hy.2]⟩, by simp⟩
    rcases hz with ⟨x, hx, hx_eq⟩ | ⟨x, hx, hx_eq⟩
    · refine ⟨(0, b), mkSq x y (cantorSet_subset_unitInterval hx) hy_mem, hx, ?_⟩
      apply sq_pt_ext
      · simpa using hx_eq
      · simpa using hy_eq
    · refine ⟨(1, b), mkSq x y (cantorSet_subset_unitInterval hx) hy_mem, hx, ?_⟩
      apply sq_pt_ext
      · simpa [add_comm] using hx_eq
      · simpa using hy_eq

private lemma topSineIndex_eq {j : ℕ} (hj : j ≠ 0) : topSineIndex j = (Fin 2 × Fin 2) := by
  cases j with
  | zero => contradiction
  | succ _ => rfl

private lemma topSineNIFS_map_cast {j : ℕ} (hj : j ≠ 0) (i : topSineIndex j) :
    topSineNIFS.map j i = topSineTailMap (cast (topSineIndex_eq hj) i) := by
  cases j with
  | zero => contradiction
  | succ _ => rfl

/-- For every positive shift $j \ge 1$, the shifted limit set $J_j$ of `topSineNIFS` equals the
Cantor cylinder $C \times [0, 1]$. -/
theorem shiftedLimitSet_topSineNIFS_succ (m : ℕ) :
    topSineNIFS.shiftedLimitSet (m + 1) = cantorCylinder := by
  let ΦA := NonautonomousIFS.ofAutonomous isHyperbolicIFSWith_topSineTailMap
  have hne : ∀ n : ℕ, m + 1 + n ≠ 0 := fun _ ↦ by omega
  let e : (∀ n : ℕ, topSineIndex (m + 1 + n)) ≃ (ℕ → Fin 2 × Fin 2) :=
    { toFun := fun ω n ↦ cast (topSineIndex_eq (hne n)) (ω n)
      invFun := fun τ n ↦ cast (topSineIndex_eq (hne n)).symm (τ n)
      left_inv := fun ω ↦ funext fun _ ↦ by simp
      right_inv := fun τ ↦ funext fun _ ↦ by simp }
  have hstage : ∀ (ω : ∀ n : ℕ, topSineIndex (m + 1 + n)) (k : ℕ),
      (topSineNIFS.shift (m + 1)).stageMap (prefixWord ω k) =
        ΦA.stageMap (prefixWord (e ω) k) := by
    intro ω k
    induction k with
    | zero => rw [NonautonomousIFS.stageMap_zero, NonautonomousIFS.stageMap_zero]
    | succ k ih =>
      rw [NonautonomousIFS.stageMap_succ_right _ (Nat.zero_le k),
        NonautonomousIFS.stageMap_succ_right _ (Nat.zero_le k),
        phiVertex_prefixWord, phiVertex_prefixWord,
        lastCoord_prefixWord, lastCoord_prefixWord, ih]
      congr 1
      rw [NonautonomousIFS.shift_map, NonautonomousIFS.ofAutonomous_map]
      exact topSineNIFS_map_cast (hne k) (ω k)
  have hcode : ∀ ω, (topSineNIFS.shift (m + 1)).codingMap ω = ΦA.codingMap (e ω) := fun ω ↦ by
    symm
    rw [NonautonomousIFS.eq_codingMap_iff]
    intro k
    rw [hstage ω k]
    exact ΦA.codingMap_mem_stageMap_univ (e ω) k
  have hlim : topSineNIFS.shiftedLimitSet (m + 1) = ΦA.limitSet := by
    rw [NonautonomousIFS.shiftedLimitSet_def]
    ext z
    simp only [NonautonomousIFS.mem_limitSet_iff]
    exact ⟨fun ⟨ω, hω⟩ ↦ ⟨e ω, (hcode ω).symm.trans hω⟩,
      fun ⟨τ, hτ⟩ ↦ ⟨e.symm τ, (hcode _).trans ((congrArg _ (e.apply_symm_apply τ)).trans hτ)⟩⟩
  rw [hlim, NonautonomousIFS.limitSet_ofAutonomous isHyperbolicIFSWith_topSineTailMap,
    isHyperbolicIFSWith_topSineTailMap.attractor_eq]
  let B : TopologicalSpace.NonemptyCompacts ↥unitSquare2D :=
    ⟨⟨cantorCylinder, isCompact_cantorCylinder⟩, cantorCylinder_nonempty⟩
  exact (congrArg SetLike.coe (Dynamics.eq_attractor_of_iUnion_image_eq
    isHyperbolicIFSWith_topSineTailMap.isHyperbolicIFS
    (show (⋃ p : Fin 2 × Fin 2, topSineTailMap p '' (B : Set ↥unitSquare2D)) = B from
      iUnion_topSineTailMap_cantorCylinder))).symm

private lemma one_mem_cantorSet : (1 : ℝ) ∈ cantorSet := by
  rw [cantorSet, Set.mem_iInter]
  intro n
  induction n with
  | zero => exact ⟨zero_le_one, le_rfl⟩
  | succ n ih => exact Or.inr ⟨1, ih, by norm_num⟩

private lemma inv_three_pow_mem_cantorSet (n : ℕ) : (3 : ℝ)⁻¹ ^ n ∈ cantorSet := by
  induction n with
  | zero => simpa using one_mem_cantorSet
  | succ n ih =>
    rw [cantorSet_eq_union_halves, inv_three_pow_succ]
    exact Or.inl ⟨(3 : ℝ)⁻¹ ^ n, ih, rfl⟩

private lemma cantorSet_not_mem_open_gap :
    ∀ (n : ℕ) {x : ℝ}, x ∈ cantorSet →
      ¬ ((3 : ℝ)⁻¹ ^ (n + 1) < x ∧ x < 2 * (3 : ℝ)⁻¹ ^ (n + 1))
  | 0, x, hx, hgap => by
    rw [cantorSet_eq_union_halves] at hx
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · linarith [(cantorSet_subset_unitInterval hy).2, hgap.1]
    · linarith [(cantorSet_subset_unitInterval hy).1, hgap.2]
  | n + 1, x, hx, hgap => by
    rw [cantorSet_eq_union_halves] at hx
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · exact cantorSet_not_mem_open_gap n hy
        ⟨by rw [inv_three_pow_succ (n + 1)] at hgap; linarith [hgap.1],
         by rw [inv_three_pow_succ (n + 1)] at hgap; linarith [hgap.2]⟩
    · have hle : (3 : ℝ)⁻¹ ^ (n + 2) ≤ (1 / 9 : ℝ) := by
        calc (3 : ℝ)⁻¹ ^ (n + 2) ≤ (3 : ℝ)⁻¹ ^ 2 :=
              pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
          _ = 1 / 9 := by norm_num
      linarith [(cantorSet_subset_unitInterval hy).1, hgap.2]

/-- Decomposition $C \setminus \{0\} = \bigcup_{n \ge 0} (C \cap I_n)$ of the middle-thirds
Cantor set. -/
theorem cantorSet_diff_zero_eq_iUnion :
    cantorSet \ {0} =
      ⋃ n : ℕ, cantorSet ∩ Set.Icc (2 * (3 : ℝ)⁻¹ ^ (n + 1)) ((3 : ℝ)⁻¹ ^ n) := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Icc]
  constructor
  · rintro ⟨hx, hx0⟩
    have hxIcc := cantorSet_subset_unitInterval hx
    have hxpos : 0 < x := lt_of_le_of_ne hxIcc.1 (Ne.symm hx0)
    rcases exists_mem_Ioc_inv_three ⟨hxpos, hxIcc.2⟩ with ⟨n, hn⟩
    refine ⟨n, hx, ?_, hn.2⟩
    by_contra hlt; push Not at hlt
    exact cantorSet_not_mem_open_gap n hx ⟨hn.1, hlt⟩
  · rintro ⟨n, hx, hlo, _⟩
    exact ⟨hx, by linarith [inv_three_pow_pos (n + 1)]⟩

/-- The interpolation map `topSineH` maps $C \times [0, 1]$ surjectively onto the zigzag $T$. -/
theorem image_topSineH_cantorCylinder :
    topSineH '' cantorCylinder = topSineZigzag := by
  ext w
  simp only [Set.mem_image, mem_cantorCylinder_iff, mem_topSineZigzag_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hzIcc := cantorSet_subset_unitInterval hz
    rcases eq_or_lt_of_le hzIcc.1 with hz0 | hzpos
    · left; simp [← hz0]
    · right
      have hmem : (z : EuclideanSpace ℝ (Fin 2)) 0 ∈ cantorSet \ {0} := ⟨hz, hzpos.ne'⟩
      rw [cantorSet_diff_zero_eq_iUnion, Set.mem_iUnion] at hmem
      rcases hmem with ⟨n, _, hIn⟩
      refine ⟨n, ⟨(z : EuclideanSpace ℝ (Fin 2)) 1, z.2 1⟩, ?_⟩
      apply sq_pt_ext
      · rw [topSineGamma_coe_zero, topSineH_coe_zero, topSineHX_of_mem_In hIn]
      · rfl
  · rintro (hw0 | ⟨n, ⟨t, ht⟩, rfl⟩)
    · refine ⟨mkSq 0 ((w : EuclideanSpace ℝ (Fin 2)) 1)
          (Set.left_mem_Icc.mpr zero_le_one) (w.2 1),
        by rw [mkSq_coe_zero]; exact zero_mem_cantorSet, ?_⟩
      apply sq_pt_ext
      · rw [topSineH_coe_zero, mkSq_coe_zero, topSineHX_zero, hw0]
      · rfl
    · have hrn_In : (3 : ℝ)⁻¹ ^ n ∈ Set.Icc (2 * (3 : ℝ)⁻¹ ^ (n + 1)) ((3 : ℝ)⁻¹ ^ n) :=
        ⟨by rw [inv_three_pow_succ]; linarith [inv_three_pow_pos n], le_rfl⟩
      refine ⟨mkSq ((3 : ℝ)⁻¹ ^ n) t (cantorSet_subset_unitInterval (inv_three_pow_mem_cantorSet n))
        ht, by rw [mkSq_coe_zero]; exact inv_three_pow_mem_cantorSet n, ?_⟩
      apply sq_pt_ext
      · rw [topSineH_coe_zero, mkSq_coe_zero, mkSq_coe_one, topSineGamma_coe_zero,
          topSineHX_of_mem_In hrn_In]
      · rfl

/-- Contraction rescaling $(x, y) \mapsto (x / 3, y / 3)$ on `unitSquare2D`. -/
noncomputable def scaleOneThirdSq (z : ↥unitSquare2D) : ↥unitSquare2D :=
  mkSq (((z : EuclideanSpace ℝ (Fin 2)) 0) / 3) (((z : EuclideanSpace ℝ (Fin 2)) 1) / 3)
    ⟨by linarith [(z.2 0).1], by linarith [(z.2 0).2]⟩
    ⟨by linarith [(z.2 1).1], by linarith [(z.2 1).2]⟩

@[simp] theorem scaleOneThirdSq_coe_zero (z : ↥unitSquare2D) :
    ((scaleOneThirdSq z : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 0 =
      ((z : EuclideanSpace ℝ (Fin 2)) 0) / 3 := by rfl

@[simp] theorem scaleOneThirdSq_coe_one (z : ↥unitSquare2D) :
    ((scaleOneThirdSq z : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 1 =
      ((z : EuclideanSpace ℝ (Fin 2)) 1) / 3 := by rfl

/-- Factorization `topSineStageZeroMap = scaleOneThirdSq ∘ topSineH`. -/
theorem topSineStageZeroMap_eq_comp :
    topSineStageZeroMap = scaleOneThirdSq ∘ topSineH := by rfl

/-- Exact characterization of the limit set $J = g(J_1) = T / 3$ of `topSineNIFS`. -/
theorem limitSet_topSineNIFS_eq :
    topSineNIFS.limitSet = scaleOneThirdSq '' topSineZigzag := by
  rw [← topSineNIFS.shiftedLimitSet_zero, topSineNIFS.shiftedLimitSet_eq_iUnion_succ 0,
    shiftedLimitSet_topSineNIFS_succ 0]
  have hunion : (⋃ u : topSineIndex 0, topSineNIFS.map 0 u '' cantorCylinder) =
      topSineStageZeroMap '' cantorCylinder := by
    dsimp only [topSineIndex]
    ext z
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨u, hz⟩ ↦ by rwa [topSineNIFS_map_zero] at hz,
      fun hz ↦ ⟨(), by rwa [topSineNIFS_map_zero]⟩⟩
  rw [hunion, topSineStageZeroMap_eq_comp, Set.image_comp, image_topSineH_cantorCylinder]

end Papers.arxiv_2510_23255
