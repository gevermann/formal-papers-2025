module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge M. Martínez-Montejano, Héctor Méndez,
   Yajaida N. Velázquez-Inzunza, "The hyperspace {\omega}(f) when f is a transitive dendrite
   mapping", arXiv:2502.02778, https://arxiv.org/abs/2502.02778v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.Connected.TopologicalArc
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2502_02778.ExampleDyadic

/-!
# Planar Orthonormal Frames, Straight Beams, and Protective Sectors

This module develops the 2-dimensional Euclidean frame and inductive `Beam` construction used to
build the finite-stage dendrites $D_n$ and Wazewski's universal dendrite $D_\infty$ in Section~4
of `arXiv:2502.02778` (`main.tex:397-468`):

- `Papers.arxiv_2502_02778.Plane`: `EuclideanSpace ℝ (Fin 2)` with `vec2`, `perp2`, and
  orthonormal expansion identities (`orth_expansion`, `norm_sq_orth_comb`).
- `Papers.arxiv_2502_02778.Beam`: straight planar segments `Beam.segment` with protective closed
  angular sectors `Beam.cone`.
- `Papers.arxiv_2502_02778.Beam.childSector`, `Papers.arxiv_2502_02778.Beam.childBeam`:
  dyadically indexed child sectors and grandchild beams with exponential diameter decay and
  pairwise disjoint protective sectors.

## Source correspondence

- Source file: `main.tex` (`arXiv:2502.02778v1`)
- Section 4 star and beam inductive attachment (`main.tex:399-468`):
  `Papers.arxiv_2502_02778.Plane`, `Papers.arxiv_2502_02778.Beam`,
  `Papers.arxiv_2502_02778.Beam.childSector`, `Papers.arxiv_2502_02778.Beam.childBeam`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_02778

open Set Function Topology TopologicalSpace Filter

section PlanarFrame

/-- The Euclidean plane $\mathbb{R}^2$. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Planar vector constructor from Cartesian coordinates `(x, y)`. -/
def vec2 (x y : ℝ) : Plane := !₂[x, y]

lemma vec2_def (x y : ℝ) : vec2 x y = !₂[x, y] := by
  unfold vec2; rfl

@[simp, grind =]
lemma vec2_zero (x y : ℝ) : vec2 x y 0 = x := by
  unfold vec2; rfl

@[simp, grind =]
lemma vec2_one (x y : ℝ) : vec2 x y 1 = y := by
  unfold vec2; rfl

lemma vec2_ext {u v : Plane} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

@[simp, grind =]
lemma vec2_add (x₁ y₁ x₂ y₂ : ℝ) : vec2 x₁ y₁ + vec2 x₂ y₂ = vec2 (x₁ + x₂) (y₁ + y₂) := by
  apply vec2_ext <;> simp

@[simp, grind =]
lemma vec2_sub (x₁ y₁ x₂ y₂ : ℝ) : vec2 x₁ y₁ - vec2 x₂ y₂ = vec2 (x₁ - x₂) (y₁ - y₂) := by
  apply vec2_ext <;> simp

@[simp, grind =]
lemma vec2_smul (c x y : ℝ) : c • vec2 x y = vec2 (c * x) (c * y) := by
  apply vec2_ext <;> simp

/-- Counterclockwise $90^\circ$ rotation `perp2 (x, y) = (-y, x)`. -/
def perp2 (u : Plane) : Plane := vec2 (-u 1) (u 0)

lemma perp2_def (u : Plane) : perp2 u = vec2 (-u 1) (u 0) := by
  unfold perp2; rfl

@[simp, grind =]
lemma perp2_zero (u : Plane) : perp2 u 0 = -u 1 := by
  unfold perp2; simp

@[simp, grind =]
lemma perp2_one (u : Plane) : perp2 u 1 = u 0 := by
  unfold perp2; simp

@[simp, grind =]
lemma perp2_perp2 (u : Plane) : perp2 (perp2 u) = -u := by
  apply vec2_ext <;> simp [perp2]

lemma plane_inner_eq (u v : Plane) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply, mul_comm]

lemma plane_norm_sq (u : Plane) : ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

lemma plane_norm_eq_sqrt (u : Plane) : ‖u‖ = Real.sqrt ((u 0) ^ 2 + (u 1) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg u), plane_norm_sq]

@[simp, grind =]
lemma norm_perp2 (u : Plane) : ‖perp2 u‖ = ‖u‖ := by
  rw [plane_norm_eq_sqrt, plane_norm_eq_sqrt]
  simp [add_comm]

lemma inner_self_perp2 (u : Plane) : inner ℝ u (perp2 u) = 0 := by
  rw [plane_inner_eq]
  simp only [perp2_zero, perp2_one]
  ring

lemma inner_perp2_left (u v : Plane) : inner ℝ (perp2 u) v = -u 1 * v 0 + u 0 * v 1 := by
  rw [plane_inner_eq]
  simp only [perp2_zero, perp2_one]

lemma orth_expansion (u : Plane) (hu : ‖u‖ = 1) (v : Plane) :
    v = inner ℝ v u • u + inner ℝ v (perp2 u) • perp2 u := by
  have hu2 : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
    have := plane_norm_sq u
    rw [hu, one_pow] at this
    exact this.symm
  rw [plane_inner_eq, plane_inner_eq]
  apply vec2_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, perp2_zero,
    perp2_one]
  · have hring : (v 0 * u 0 + v 1 * u 1) * u 0 + (v 0 * -u 1 + v 1 * u 0) * -u 1 =
        v 0 * ((u 0) ^ 2 + (u 1) ^ 2) := by ring
    rw [hring, hu2, mul_one]
  · have hring : (v 0 * u 0 + v 1 * u 1) * u 1 + (v 0 * -u 1 + v 1 * u 0) * u 0 =
        v 1 * ((u 0) ^ 2 + (u 1) ^ 2) := by ring
    rw [hring, hu2, mul_one]

lemma norm_sq_orth_comb (u : Plane) (hu : ‖u‖ = 1) (a b : ℝ) :
    ‖a • u + b • perp2 u‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have hu2 : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
    have := plane_norm_sq u
    rw [hu, one_pow] at this
    exact this.symm
  rw [plane_norm_sq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, perp2_zero, perp2_one]
  have hring : (a * u 0 + b * -u 1) ^ 2 + (a * u 1 + b * u 0) ^ 2 =
      (a ^ 2 + b ^ 2) * ((u 0) ^ 2 + (u 1) ^ 2) := by ring
  rw [hring, hu2, mul_one]

lemma inner_orth_comb_fst (u : Plane) (hu : ‖u‖ = 1) (a b : ℝ) :
    inner ℝ (a • u + b • perp2 u) u = a := by
  have hu2 : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
    have := plane_norm_sq u; rw [hu, one_pow] at this; exact this.symm
  rw [plane_inner_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, perp2_zero, perp2_one]
  have hring : (a * u 0 + b * -u 1) * u 0 + (a * u 1 + b * u 0) * u 1 =
      a * ((u 0) ^ 2 + (u 1) ^ 2) := by ring
  rw [hring, hu2, mul_one]

lemma inner_orth_comb_snd (u : Plane) (hu : ‖u‖ = 1) (a b : ℝ) :
    inner ℝ (a • u + b • perp2 u) (perp2 u) = b := by
  have hu2 : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
    have := plane_norm_sq u; rw [hu, one_pow] at this; exact this.symm
  rw [plane_inner_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, perp2_zero, perp2_one]
  have hring : (a * u 0 + b * -u 1) * -u 1 + (a * u 1 + b * u 0) * u 0 =
      b * ((u 0) ^ 2 + (u 1) ^ 2) := by ring
  rw [hring, hu2, mul_one]

end PlanarFrame

section BeamStructure

/-- A straight planar beam with anchor `base`, unit direction `dir`, positive length `len`, and
protective sector half-slope `slope ∈ (0, 1 / 2]`. -/
structure Beam where
  /-- Base anchor point of the beam in `ℝ²`. -/
  base : Plane
  /-- Unit direction vector of the beam in `ℝ²`. -/
  dir : Plane
  dir_unit : ‖dir‖ = 1
  /-- Positive Euclidean length of the beam. -/
  len : ℝ
  len_pos : 0 < len
  /-- Half-slope of the protective angular sector around the beam (`0 < slope ≤ 1 / 2`). -/
  slope : ℝ
  slope_pos : 0 < slope
  slope_le : slope ≤ 1 / 2

namespace Beam

/-- Point at relative coordinate `t` (`0 ≤ t ≤ 1`) along `b`. -/
def point (b : Beam) (t : ℝ) : Plane := b.base + (t * b.len) • b.dir

/-- The convex line segment `[b.point 0, b.point 1]` in `ℝ²`. -/
def segment (b : Beam) : Set Plane := b.point '' Set.Icc (0 : ℝ) 1

/-- The closed angular sector around `b` of length `b.len` and half-slope `b.slope`. -/
def cone (b : Beam) : Set Plane :=
  {p : Plane | 0 ≤ inner ℝ (p - b.base) b.dir ∧ inner ℝ (p - b.base) b.dir ≤ b.len ∧
    |inner ℝ (p - b.base) (perp2 b.dir)| ≤ b.slope * inner ℝ (p - b.base) b.dir}

lemma point_def (b : Beam) (t : ℝ) : b.point t = b.base + (t * b.len) • b.dir := by
  unfold point; rfl

lemma segment_def (b : Beam) : b.segment = b.point '' Set.Icc (0 : ℝ) 1 := by
  unfold segment; rfl

lemma cone_def (b : Beam) :
    b.cone = {p : Plane | 0 ≤ inner ℝ (p - b.base) b.dir ∧ inner ℝ (p - b.base) b.dir ≤ b.len ∧
      |inner ℝ (p - b.base) (perp2 b.dir)| ≤ b.slope * inner ℝ (p - b.base) b.dir} := by
  unfold cone; rfl

lemma mem_cone_iff (b : Beam) {p : Plane} :
    p ∈ b.cone ↔ 0 ≤ inner ℝ (p - b.base) b.dir ∧ inner ℝ (p - b.base) b.dir ≤ b.len ∧
      |inner ℝ (p - b.base) (perp2 b.dir)| ≤ b.slope * inner ℝ (p - b.base) b.dir :=
  Iff.rfl

lemma mem_segment_iff_exists (b : Beam) {p : Plane} :
    p ∈ b.segment ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1, b.point t = p := by
  rw [segment_def, Set.mem_image]

lemma point_zero (b : Beam) : b.point 0 = b.base := by
  simp [point]

lemma base_mem_segment (b : Beam) : b.base ∈ b.segment :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, b.point_zero⟩

lemma point_mem_segment (b : Beam) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    b.point t ∈ b.segment :=
  ⟨t, ht, rfl⟩

lemma point_one_mem_segment (b : Beam) : b.point 1 ∈ b.segment :=
  b.point_mem_segment ⟨zero_le_one, le_rfl⟩

lemma continuous_point (b : Beam) : Continuous b.point := by
  change Continuous fun t : ℝ ↦ b.base + (t * b.len) • b.dir
  fun_prop

lemma point_injective (b : Beam) : Function.Injective b.point := fun s t hst ↦ by
  have hs := b.len_pos.ne'
  have h1 := congrArg (fun p : Plane ↦ inner ℝ (p - b.base) b.dir) hst
  simp only [point, add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    b.dir_unit, one_pow, mul_one] at h1
  exact mul_right_cancel₀ hs h1

lemma dist_point_point (b : Beam) (s t : ℝ) : dist (b.point s) (b.point t) = |s - t| * b.len := by
  rw [point, point, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, ← sub_mul, norm_smul,
    b.dir_unit, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos b.len_pos]

lemma dist_point_base (b : Beam) {t : ℝ} (ht : 0 ≤ t) :
    dist (b.point t) b.base = t * b.len := by
  rw [point, dist_eq_norm, add_sub_cancel_left, norm_smul, b.dir_unit, mul_one,
    Real.norm_of_nonneg (mul_nonneg ht b.len_pos.le)]

lemma isCompact_segment (b : Beam) : IsCompact b.segment :=
  isCompact_Icc.image b.continuous_point

lemma isClosed_segment (b : Beam) : IsClosed b.segment :=
  b.isCompact_segment.isClosed

lemma mem_segment_iff (b : Beam) {p : Plane} :
    p ∈ b.segment ↔ 0 ≤ inner ℝ (p - b.base) b.dir ∧
      inner ℝ (p - b.base) b.dir ≤ b.len ∧
      inner ℝ (p - b.base) (perp2 b.dir) = 0 := by
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hdiff : b.point t - b.base = (t * b.len) • b.dir + (0 : ℝ) • perp2 b.dir := by
      simp [point]
    rw [hdiff, inner_orth_comb_fst b.dir b.dir_unit, inner_orth_comb_snd b.dir b.dir_unit]
    exact ⟨mul_nonneg ht0 b.len_pos.le, by nlinarith [b.len_pos], rfl⟩
  · rintro ⟨ha0, ha_len, hb0⟩
    refine ⟨inner ℝ (p - b.base) b.dir / b.len,
      ⟨div_nonneg ha0 b.len_pos.le, (div_le_one b.len_pos).mpr ha_len⟩, ?_⟩
    rw [point, div_mul_cancel₀ _ b.len_pos.ne']
    have hexp := orth_expansion b.dir b.dir_unit (p - b.base)
    rw [hb0, zero_smul, add_zero] at hexp
    rw [← hexp, add_sub_cancel]

lemma segment_subset_cone (b : Beam) : b.segment ⊆ b.cone := fun p hp ↦ by
  rw [b.mem_segment_iff] at hp
  refine ⟨hp.1, hp.2.1, ?_⟩
  rw [hp.2.2, abs_zero]
  exact mul_nonneg b.slope_pos.le hp.1

lemma isClosed_cone (b : Beam) : IsClosed b.cone := by
  have h1 : IsClosed {p : Plane | 0 ≤ inner ℝ (p - b.base) b.dir} :=
    isClosed_le continuous_const ((continuous_id.sub continuous_const).inner continuous_const)
  have h2 : IsClosed {p : Plane | inner ℝ (p - b.base) b.dir ≤ b.len} :=
    isClosed_le ((continuous_id.sub continuous_const).inner continuous_const) continuous_const
  have h3 : IsClosed
      {p : Plane | |inner ℝ (p - b.base) (perp2 b.dir)| ≤
        b.slope * inner ℝ (p - b.base) b.dir} :=
    isClosed_le
      (((continuous_id.sub continuous_const).inner continuous_const).abs)
      (continuous_const.mul ((continuous_id.sub continuous_const).inner continuous_const))
  convert (h1.inter h2).inter h3
  ext p
  simp [cone, and_assoc]

lemma cone_subset_closedBall (b : Beam) : b.cone ⊆ Metric.closedBall b.base (2 * b.len) := by
  intro p ⟨ha0, ha_len, hb_le⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  set a := inner ℝ (p - b.base) b.dir
  set c := inner ℝ (p - b.base) (perp2 b.dir)
  have hp_eq : p - b.base = a • b.dir + c • perp2 b.dir :=
    orth_expansion b.dir b.dir_unit (p - b.base)
  have hbl := b.len_pos
  have hsq : ‖p - b.base‖ ^ 2 ≤ (2 * b.len) ^ 2 := by
    rw [hp_eq, norm_sq_orth_comb b.dir b.dir_unit]
    have hsl : b.slope * a ≤ a := by nlinarith [b.slope_le]
    have hc_le : |c| ≤ a := hb_le.trans hsl
    have hc_bd := abs_le.mp hc_le
    have hc_sq : c ^ 2 ≤ a ^ 2 := by nlinarith [hc_bd.1, hc_bd.2]
    have ha_sq : a ^ 2 ≤ b.len ^ 2 := by nlinarith
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

lemma isCompact_cone (b : Beam) : IsCompact b.cone :=
  (isCompact_closedBall b.base (2 * b.len)).of_isClosed_subset b.isClosed_cone
    b.cone_subset_closedBall

lemma diam_cone_le (b : Beam) : Metric.diam b.cone ≤ 4 * b.len := by
  have hbl := b.len_pos
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
  have hx' : dist x b.base ≤ 2 * b.len := Metric.mem_closedBall.mp (b.cone_subset_closedBall hx)
  have hy' : dist y b.base ≤ 2 * b.len := Metric.mem_closedBall.mp (b.cone_subset_closedBall hy)
  calc dist x y ≤ dist x b.base + dist b.base y := dist_triangle x b.base y
    _ = dist x b.base + dist y b.base := by rw [dist_comm b.base y]
    _ ≤ 2 * b.len + 2 * b.len := add_le_add hx' hy'
    _ = 4 * b.len := by ring

lemma isArcBetween_segment (b : Beam) :
    IsArcBetween b.segment (b.point 0) (b.point 1) := by
  let f : unitInterval → Plane := fun t ↦ b.point (t : ℝ)
  have hf_cont : Continuous f := by
    change Continuous fun t : unitInterval ↦ b.base + ((t : ℝ) * b.len) • b.dir
    fun_prop
  have hf_inj : Injective f := fun s t hst ↦ by
    have hs : (s : ℝ) * b.len = (t : ℝ) * b.len := by
      have h1 := congrArg (fun p : Plane ↦ inner ℝ (p - b.base) b.dir) hst
      have hs' : f s - b.base = ((s : ℝ) * b.len) • b.dir + (0 : ℝ) • perp2 b.dir := by
        simp [f, point]
      have ht' : f t - b.base = ((t : ℝ) * b.len) • b.dir + (0 : ℝ) • perp2 b.dir := by
        simp [f, point]
      rwa [hs', ht', inner_orth_comb_fst b.dir b.dir_unit,
        inner_orth_comb_fst b.dir b.dir_unit] at h1
    exact Subtype.ext (mul_right_cancel₀ b.len_pos.ne' hs)
  have hf_emb : Topology.IsEmbedding f := (hf_cont.isClosedEmbedding hf_inj).isEmbedding
  have hrng : range f = b.segment := by
    ext p
    simp only [f, segment, mem_range, mem_image, mem_Icc, Subtype.exists]
    exact ⟨fun ⟨t, ht, hp⟩ ↦ ⟨t, ht, hp⟩, fun ⟨t, ht, hp⟩ ↦ ⟨t, ht, hp⟩⟩
  exact ⟨f, hf_emb, hrng, rfl, rfl⟩

/-- Anchor point `(0, a_i)` along beam `b`. -/
noncomputable def childCenter (b : Beam) (i : ℕ) : Plane := b.point (dyadicSeq i)

/-- Height / radius of the protective child sector at dyadic index `i` on `b`. -/
noncomputable def childRad (b : Beam) (i : ℕ) : ℝ :=
  (1 / 4 : ℝ) * b.slope * b.len * (1 / 2 : ℝ) ^ (dyadicExp i + i)

lemma childRad_pos (b : Beam) (i : ℕ) : 0 < b.childRad i := by
  have hs := b.slope_pos
  have hl := b.len_pos
  unfold childRad
  positivity

lemma childCenter_def (b : Beam) (i : ℕ) : b.childCenter i = b.point (dyadicSeq i) := by
  unfold childCenter; rfl

@[simp]
lemma childCenter_mem_segment (b : Beam) (i : ℕ) : b.childCenter i ∈ b.segment :=
  b.point_mem_segment ⟨(dyadicSeq_pos i).le, (dyadicSeq_lt_one i).le⟩

lemma childRad_def (b : Beam) (i : ℕ) :
    b.childRad i = (1 / 4 : ℝ) * b.slope * b.len * (1 / 2 : ℝ) ^ (dyadicExp i + i) := by
  unfold childRad; rfl

private lemma one_div_pow_le_dyadicSeq (i : ℕ) :
    (1 : ℝ) / (2 : ℝ) ^ dyadicExp i ≤ dyadicSeq i := by
  rw [dyadicSeq_def, div_le_div_iff_of_pos_right (by positivity)]
  exact_mod_cast one_le_dyadicOddNum i

private lemma one_div_pow_le_one_sub_dyadicSeq (i : ℕ) :
    (1 : ℝ) / (2 : ℝ) ^ dyadicExp i ≤ 1 - dyadicSeq i := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ dyadicExp i := by positivity
  rw [dyadicSeq_def, le_sub_iff_add_le, ← add_div, div_le_one hpow]
  have hlt : 1 + dyadicOddNum i ≤ 2 ^ dyadicExp i := by
    have := dyadicOddNum_lt i
    omega
  exact_mod_cast hlt

private lemma one_div_pow_le_abs_dyadicSeq_sub {k i : ℕ} (hki : k < i) :
    (1 : ℝ) / (2 : ℝ) ^ dyadicExp i ≤ |dyadicSeq i - dyadicSeq k| := by
  have hexp : dyadicExp k ≤ dyadicExp i := by
    rw [dyadicExp_def, dyadicExp_def]
    exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hexp
  have h2i : (0 : ℝ) < (2 : ℝ) ^ dyadicExp i := by positivity
  have hdiff : dyadicSeq i - dyadicSeq k =
      ((dyadicOddNum i : ℤ) - (dyadicOddNum k : ℤ) * (2 : ℤ) ^ d : ℤ) /
        (2 : ℝ) ^ dyadicExp i := by
    rw [dyadicSeq_def, dyadicSeq_def, hd, pow_add]
    push_cast
    have h2k : (0 : ℝ) < (2 : ℝ) ^ dyadicExp k := by positivity
    have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    field_simp [h2k.ne', h2d.ne']
  have hne : ((dyadicOddNum i : ℤ) - (dyadicOddNum k : ℤ) * (2 : ℤ) ^ d) ≠ 0 := by
    intro hzero
    have h0 : ((dyadicOddNum i : ℤ) - (dyadicOddNum k : ℤ) * (2 : ℤ) ^ d : ℤ) = 0 := by omega
    have hseq : dyadicSeq i = dyadicSeq k := by
      rw [← sub_eq_zero, hdiff, h0, Int.cast_zero, zero_div]
    exact hki.ne' (dyadicSeq_injective hseq)
  have habs_int : (1 : ℤ) ≤ |((dyadicOddNum i : ℤ) - (dyadicOddNum k : ℤ) * (2 : ℤ) ^ d : ℤ)| :=
    Int.one_le_abs hne
  have habs_ge : (1 : ℝ) ≤ |((dyadicOddNum i : ℝ) - (dyadicOddNum k : ℝ) * (2 : ℝ) ^ d)| := by
    exact_mod_cast habs_int
  rw [hdiff, abs_div, abs_of_pos h2i]
  push_cast
  exact div_le_div_of_nonneg_right habs_ge h2i.le

lemma childRad_le_slope_mul (b : Beam) (i : ℕ) :
    b.childRad i ≤ (1 / 4 : ℝ) * b.slope * b.len * min (dyadicSeq i) (1 - dyadicSeq i) := by
  have hpow : (1 / 2 : ℝ) ^ (dyadicExp i + i) ≤ (1 : ℝ) / (2 : ℝ) ^ dyadicExp i := by
    have h1 : (1 / 2 : ℝ) ^ (dyadicExp i + i) ≤ (1 / 2 : ℝ) ^ dyadicExp i :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right _ _)
    simpa [one_div, inv_pow] using h1
  have hmin : (1 : ℝ) / (2 : ℝ) ^ dyadicExp i ≤ min (dyadicSeq i) (1 - dyadicSeq i) :=
    le_min (one_div_pow_le_dyadicSeq i) (one_div_pow_le_one_sub_dyadicSeq i)
  have hc : 0 ≤ (1 / 4 : ℝ) * b.slope * b.len := by
    have := b.slope_pos; have := b.len_pos; positivity
  exact mul_le_mul_of_nonneg_left (hpow.trans hmin) hc

lemma childRad_lt_dyadic_gap (b : Beam) {k i : ℕ} (hki : k < i) :
    b.childRad i ≤ (1 / 8 : ℝ) * |dyadicSeq i - dyadicSeq k| * b.len := by
  have hpow : (1 / 2 : ℝ) ^ (dyadicExp i + i) ≤ (1 : ℝ) / (2 : ℝ) ^ dyadicExp i := by
    have h1 : (1 / 2 : ℝ) ^ (dyadicExp i + i) ≤ (1 / 2 : ℝ) ^ dyadicExp i :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right _ _)
    simpa [one_div, inv_pow] using h1
  have hgap : (1 / 2 : ℝ) ^ (dyadicExp i + i) ≤ |dyadicSeq i - dyadicSeq k| :=
    hpow.trans (one_div_pow_le_abs_dyadicSeq_sub hki)
  have h1 : b.childRad i ≤ (1 / 4 : ℝ) * b.slope * b.len * |dyadicSeq i - dyadicSeq k| := by
    have hc : 0 ≤ (1 / 4 : ℝ) * b.slope * b.len := by
      have := b.slope_pos; have := b.len_pos; positivity
    exact mul_le_mul_of_nonneg_left hgap hc
  have h2 : (1 / 4 : ℝ) * b.slope ≤ 1 / 8 := by linarith [b.slope_le]
  have h3 : 0 ≤ b.len * |dyadicSeq i - dyadicSeq k| := mul_nonneg b.len_pos.le (abs_nonneg _)
  calc b.childRad i ≤ ((1 / 4 : ℝ) * b.slope) * (b.len * |dyadicSeq i - dyadicSeq k|) := by
        linarith
    _ ≤ (1 / 8 : ℝ) * (b.len * |dyadicSeq i - dyadicSeq k|) := mul_le_mul_of_nonneg_right h2 h3
    _ = (1 / 8 : ℝ) * |dyadicSeq i - dyadicSeq k| * b.len := by ring

lemma childRad_le_half_pow (b : Beam) (i : ℕ) :
    b.childRad i ≤ (1 / 8 : ℝ) * b.len * (1 / 2 : ℝ) ^ i := by
  have hbl := b.len_pos
  have hpow : (1 / 2 : ℝ) ^ (dyadicExp i + i) ≤ (1 / 2 : ℝ) ^ i :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left i _)
  have h1 : (1 / 4 : ℝ) * b.slope * b.len ≤ (1 / 8 : ℝ) * b.len := by
    nlinarith [b.slope_le]
  calc b.childRad i = ((1 / 4 : ℝ) * b.slope * b.len) * (1 / 2 : ℝ) ^ (dyadicExp i + i) := rfl
    _ ≤ ((1 / 8 : ℝ) * b.len) * (1 / 2 : ℝ) ^ i :=
      mul_le_mul h1 hpow (by positivity) (by positivity)

/-- Protective orthogonal cone sector for the child star at `(0, a_i)` on beam `b`. -/
noncomputable def childSector (b : Beam) (i : ℕ) : Beam where
  base := b.childCenter i
  dir := perp2 b.dir
  dir_unit := by rw [norm_perp2, b.dir_unit]
  len := b.childRad i
  len_pos := b.childRad_pos i
  slope := 1 / 2
  slope_pos := by norm_num
  slope_le := le_rfl

lemma childSector_base (b : Beam) (i : ℕ) : (b.childSector i).base = b.childCenter i := by
  unfold childSector; rfl

lemma childSector_dir (b : Beam) (i : ℕ) : (b.childSector i).dir = perp2 b.dir := by
  unfold childSector; rfl

lemma childSector_len (b : Beam) (i : ℕ) : (b.childSector i).len = b.childRad i := by
  unfold childSector; rfl

lemma childSector_cone_subset_cone (b : Beam) (i : ℕ) : (b.childSector i).cone ⊆ b.cone := by
  intro p ⟨hw0, hw_le, hu_diff_le⟩
  dsimp only [childSector] at hw0 hw_le hu_diff_le
  set u₀ := dyadicSeq i * b.len
  have hbase : b.childCenter i - b.base = u₀ • b.dir := by
    simp [childCenter, point, u₀]
  have hp_diff : p - b.base = (p - b.childCenter i) + u₀ • b.dir := by
    rw [← hbase]; abel
  have hperp2 : perp2 (perp2 b.dir) = -b.dir := perp2_perp2 b.dir
  rw [hperp2, inner_neg_right, abs_neg] at hu_diff_le
  have hinner_u : inner ℝ (p - b.base) b.dir = inner ℝ (p - b.childCenter i) b.dir + u₀ := by
    rw [hp_diff, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, b.dir_unit,
      one_pow, mul_one]
  have hinner_w : inner ℝ (p - b.base) (perp2 b.dir) =
      inner ℝ (p - b.childCenter i) (perp2 b.dir) := by
    rw [hp_diff, inner_add_left, real_inner_smul_left, inner_self_perp2, mul_zero, add_zero]
  have hrad := b.childRad_le_slope_mul i
  have hhalf_rad : (1 / 2 : ℝ) * b.childRad i ≤
      (1 / 8 : ℝ) * b.slope * b.len * min (dyadicSeq i) (1 - dyadicSeq i) := by linarith
  have ha_abs : |inner ℝ (p - b.childCenter i) b.dir| ≤ (1 / 2 : ℝ) * b.childRad i :=
    hu_diff_le.trans (mul_le_mul_of_nonneg_left hw_le (by norm_num))
  have hbd := abs_le.mp ha_abs
  have hm : b.slope * b.len ≤ (1 / 2 : ℝ) * b.len :=
    mul_le_mul_of_nonneg_right b.slope_le b.len_pos.le
  have hmin_nonneg : 0 ≤ min (dyadicSeq i) (1 - dyadicSeq i) :=
    le_min (dyadicSeq_pos i).le (sub_nonneg.mpr (dyadicSeq_lt_one i).le)
  have hu_lo : (1 / 2 : ℝ) * u₀ ≤ inner ℝ (p - b.base) b.dir := by
    have hmin1 : min (dyadicSeq i) (1 - dyadicSeq i) ≤ dyadicSeq i := min_le_left _ _
    have hprod : (b.slope * b.len) * min (dyadicSeq i) (1 - dyadicSeq i) ≤
        ((1 / 2 : ℝ) * b.len) * dyadicSeq i :=
      mul_le_mul hm hmin1 hmin_nonneg (by have := b.len_pos; positivity)
    have h1 : (1 / 2 : ℝ) * b.childRad i ≤ (1 / 16 : ℝ) * u₀ := by
      dsimp [u₀]; linarith
    linarith [hbd.1]
  have hu_hi : inner ℝ (p - b.base) b.dir ≤ b.len := by
    have hmin2 : min (dyadicSeq i) (1 - dyadicSeq i) ≤ 1 - dyadicSeq i := min_le_right _ _
    have hprod : (b.slope * b.len) * min (dyadicSeq i) (1 - dyadicSeq i) ≤
        ((1 / 2 : ℝ) * b.len) * (1 - dyadicSeq i) :=
      mul_le_mul hm hmin2 hmin_nonneg (by have := b.len_pos; positivity)
    have h1 : (1 / 2 : ℝ) * b.childRad i ≤ (1 / 16 : ℝ) * (1 - dyadicSeq i) * b.len := by
      linarith
    have hu0_le : u₀ + (1 - dyadicSeq i) * b.len = b.len := by dsimp [u₀]; ring
    have hlen_sub : 0 ≤ (1 - dyadicSeq i) * b.len :=
      mul_nonneg (sub_nonneg.mpr (dyadicSeq_lt_one i).le) b.len_pos.le
    linarith [hbd.2]
  have hslope_bound : |inner ℝ (p - b.base) (perp2 b.dir)| ≤
      b.slope * inner ℝ (p - b.base) b.dir := by
    rw [hinner_w, abs_of_nonneg hw0]
    have hmin1 : min (dyadicSeq i) (1 - dyadicSeq i) ≤ dyadicSeq i := min_le_left _ _
    have h1 : b.childRad i ≤ (1 / 4 : ℝ) * b.slope * u₀ := by
      have hc : 0 ≤ (1 / 4 : ℝ) * b.slope * b.len := by
        have := b.slope_pos; have := b.len_pos; positivity
      have hmul := mul_le_mul_of_nonneg_left hmin1 hc
      dsimp [u₀]; linarith
    have h2 : (1 / 4 : ℝ) * b.slope * u₀ ≤ b.slope * ((1 / 2 : ℝ) * u₀) := by
      nlinarith [b.slope_pos, b.len_pos, dyadicSeq_pos i]
    have h3 : b.slope * ((1 / 2 : ℝ) * u₀) ≤ b.slope * inner ℝ (p - b.base) b.dir :=
      mul_le_mul_of_nonneg_left hu_lo b.slope_pos.le
    exact hw_le.trans (h1.trans (h2.trans h3))
  refine ⟨?_, hu_hi, hslope_bound⟩
  nlinarith [b.len_pos, dyadicSeq_pos i]

lemma childSector_cone_inter_segment (b : Beam) (i : ℕ) :
    (b.childSector i).cone ∩ b.segment = {b.childCenter i} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr
    ⟨(b.childSector i).base_mem_segment |> (b.childSector i).segment_subset_cone,
      b.point_mem_segment ⟨(dyadicSeq_pos i).le, (dyadicSeq_lt_one i).le⟩⟩)
  rintro p ⟨⟨hw0, _, hu_le⟩, hp_seg⟩
  dsimp only [childSector] at hw0 hu_le
  rw [b.mem_segment_iff] at hp_seg
  have hperp2 : perp2 (perp2 b.dir) = -b.dir := perp2_perp2 b.dir
  rw [hperp2, inner_neg_right, abs_neg] at hu_le
  have hbase : b.childCenter i - b.base = (dyadicSeq i * b.len) • b.dir := by
    simp [childCenter, point]
  have hp_diff : p - b.childCenter i = (p - b.base) - (dyadicSeq i * b.len) • b.dir := by
    rw [← hbase]; abel
  have hw_zero : inner ℝ (p - b.childCenter i) (perp2 b.dir) = 0 := by
    rw [hp_diff, inner_sub_left, hp_seg.2.2, real_inner_smul_left, inner_self_perp2, mul_zero,
      sub_zero]
  rw [hw_zero, mul_zero, abs_le, neg_zero] at hu_le
  have hu_zero : inner ℝ (p - b.childCenter i) b.dir = 0 := le_antisymm hu_le.2 hu_le.1
  have hexp := orth_expansion b.dir b.dir_unit (p - b.childCenter i)
  rw [hu_zero, hw_zero, zero_smul, zero_smul, add_zero] at hexp
  exact sub_eq_zero.mp hexp

lemma childSector_cone_disjoint (b : Beam) {i k : ℕ} (hik : i ≠ k) :
    Disjoint (b.childSector i).cone (b.childSector k).cone := by
  wlog hki : k < i generalizing i k
  · exact (this hik.symm (lt_of_le_of_ne (not_lt.mp hki) hik)).symm
  rw [disjoint_left]
  rintro p ⟨hwi0, hwi_le, hui⟩ ⟨hwk0, hwk_le, huk⟩
  dsimp only [childSector] at hwi0 hwi_le hui hwk0 hwk_le huk
  have hperp2 : perp2 (perp2 b.dir) = -b.dir := perp2_perp2 b.dir
  rw [hperp2, inner_neg_right, abs_neg] at hui huk
  have hbi : b.childCenter i - b.base = (dyadicSeq i * b.len) • b.dir := by
    simp [childCenter, point]
  have hbk : b.childCenter k - b.base = (dyadicSeq k * b.len) • b.dir := by
    simp [childCenter, point]
  have hpi : p - b.childCenter i = (p - b.base) - (dyadicSeq i * b.len) • b.dir := by
    rw [← hbi]; abel
  have hpk : p - b.childCenter k = (p - b.base) - (dyadicSeq k * b.len) • b.dir := by
    rw [← hbk]; abel
  have hwi_eq : inner ℝ (p - b.childCenter i) (perp2 b.dir) =
      inner ℝ (p - b.base) (perp2 b.dir) := by
    rw [hpi, inner_sub_left, real_inner_smul_left, inner_self_perp2, mul_zero, sub_zero]
  have hui_eq : inner ℝ (p - b.childCenter i) b.dir =
      inner ℝ (p - b.base) b.dir - dyadicSeq i * b.len := by
    rw [hpi, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, b.dir_unit,
      one_pow, mul_one]
  have huk_eq : inner ℝ (p - b.childCenter k) b.dir =
      inner ℝ (p - b.base) b.dir - dyadicSeq k * b.len := by
    rw [hpk, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, b.dir_unit,
      one_pow, mul_one]
  have hgap_tri : |dyadicSeq i - dyadicSeq k| * b.len ≤
      |inner ℝ (p - b.childCenter i) b.dir| + |inner ℝ (p - b.childCenter k) b.dir| := by
    rw [hui_eq, huk_eq]
    have hdiff : (dyadicSeq i - dyadicSeq k) * b.len =
        (inner ℝ (p - b.base) b.dir - dyadicSeq k * b.len) -
          (inner ℝ (p - b.base) b.dir - dyadicSeq i * b.len) := by ring
    calc |dyadicSeq i - dyadicSeq k| * b.len
        = |(dyadicSeq i - dyadicSeq k) * b.len| := by
          rw [abs_mul, abs_of_pos b.len_pos]
      _ = |(inner ℝ (p - b.base) b.dir - dyadicSeq k * b.len) -
            (inner ℝ (p - b.base) b.dir - dyadicSeq i * b.len)| := by rw [hdiff]
      _ ≤ |inner ℝ (p - b.base) b.dir - dyadicSeq i * b.len| +
            |inner ℝ (p - b.base) b.dir - dyadicSeq k * b.len| := by
          rw [abs_sub_comm]; exact abs_sub _ _
  have hw_le : inner ℝ (p - b.base) (perp2 b.dir) ≤ b.childRad i := by
    rwa [← hwi_eq]
  have h1 : |inner ℝ (p - b.childCenter i) b.dir| + |inner ℝ (p - b.childCenter k) b.dir| ≤
      inner ℝ (p - b.base) (perp2 b.dir) := by
    have hwk_eq : inner ℝ (p - b.childCenter k) (perp2 b.dir) =
        inner ℝ (p - b.base) (perp2 b.dir) := by
      rw [hpk, inner_sub_left, real_inner_smul_left, inner_self_perp2, mul_zero, sub_zero]
    linarith
  have hgap_rad := b.childRad_lt_dyadic_gap hki
  have hgap_pos : 0 < |dyadicSeq i - dyadicSeq k| :=
    abs_pos.mpr (sub_ne_zero.mpr (dyadicSeq_injective.ne hki.ne'))
  nlinarith [b.len_pos]

/-- Direction vector of the grandchild beam `m` relative to an orthonormal pair `(e₁, e₂)`. -/
noncomputable def childDirVec (e₁ e₂ : Plane) (m : ℕ) : Plane :=
  e₁ + (1 / (m + 3 : ℝ)) • e₂

lemma childDirVec_def (e₁ e₂ : Plane) (m : ℕ) :
    childDirVec e₁ e₂ m = e₁ + (1 / (m + 3 : ℝ)) • e₂ := by
  unfold childDirVec; rfl

lemma norm_childDirVec_ge_one (e₁ : Plane) (he₁ : ‖e₁‖ = 1) (m : ℕ) :
    1 ≤ ‖childDirVec e₁ (perp2 e₁) m‖ := by
  have hsq : ‖childDirVec e₁ (perp2 e₁) m‖ ^ 2 = 1 + (1 / (m + 3 : ℝ)) ^ 2 := by
    rw [childDirVec]
    nth_rw 1 [← one_smul ℝ e₁]
    rw [norm_sq_orth_comb e₁ he₁, one_pow]
  have hle : 1 ≤ ‖childDirVec e₁ (perp2 e₁) m‖ ^ 2 := by
    rw [hsq]; linarith [sq_nonneg (1 / (m + 3 : ℝ))]
  nlinarith [norm_nonneg (childDirVec e₁ (perp2 e₁) m)]

lemma norm_childDirVec_le_two (e₁ : Plane) (he₁ : ‖e₁‖ = 1) (m : ℕ) :
    ‖childDirVec e₁ (perp2 e₁) m‖ ≤ 2 := by
  have hsq : ‖childDirVec e₁ (perp2 e₁) m‖ ^ 2 = 1 + (1 / (m + 3 : ℝ)) ^ 2 := by
    rw [childDirVec]
    nth_rw 1 [← one_smul ℝ e₁]
    rw [norm_sq_orth_comb e₁ he₁, one_pow]
  have hc : (1 / (m + 3 : ℝ)) ≤ 1 := by
    have : (1 : ℝ) ≤ m + 3 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    exact div_le_one_of_le₀ this (by linarith)
  have hsq_le : ‖childDirVec e₁ (perp2 e₁) m‖ ^ 2 ≤ 4 := by
    rw [hsq]; nlinarith [hc, show (0 : ℝ) ≤ 1 / (m + 3 : ℝ) by positivity]
  nlinarith [norm_nonneg (childDirVec e₁ (perp2 e₁) m)]

/-- Grandchild beam `m` emanating from `(0, a_i)` on parent beam `b`. -/
noncomputable def childBeam (b : Beam) (i m : ℕ) : Beam where
  base := b.childCenter i
  dir := (1 / ‖childDirVec (perp2 b.dir) (perp2 (perp2 b.dir)) m‖) •
    childDirVec (perp2 b.dir) (perp2 (perp2 b.dir)) m
  dir_unit := by
    have hnorm : 1 ≤ ‖childDirVec (perp2 b.dir) (perp2 (perp2 b.dir)) m‖ :=
      norm_childDirVec_ge_one (perp2 b.dir) (by rw [norm_perp2, b.dir_unit]) m
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_cancel₀ (by linarith)]
  len := (1 / 4 : ℝ) * b.childRad i * (1 / 2 : ℝ) ^ m
  len_pos := by have := b.childRad_pos i; positivity
  slope := 1 / (8 * (m + 3 : ℝ) * (m + 4 : ℝ))
  slope_pos := by positivity
  slope_le := by
    have hm3 : (3 : ℝ) ≤ m + 3 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hm4 : (4 : ℝ) ≤ m + 4 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hden : (2 : ℝ) ≤ 8 * (m + 3 : ℝ) * (m + 4 : ℝ) := by nlinarith
    exact one_div_le_one_div_of_le (by norm_num) hden

lemma childBeam_base (b : Beam) (i m : ℕ) : (b.childBeam i m).base = b.childCenter i := by
  unfold childBeam; rfl

lemma childBeam_dir (b : Beam) (i m : ℕ) :
    (b.childBeam i m).dir =
      (1 / ‖childDirVec (perp2 b.dir) (perp2 (perp2 b.dir)) m‖) •
        childDirVec (perp2 b.dir) (perp2 (perp2 b.dir)) m := by
  unfold childBeam; rfl

lemma childBeam_len (b : Beam) (i m : ℕ) :
    (b.childBeam i m).len = (1 / 4 : ℝ) * b.childRad i * (1 / 2 : ℝ) ^ m := by
  unfold childBeam; rfl

lemma childBeam_slope (b : Beam) (i m : ℕ) :
    (b.childBeam i m).slope = 1 / (8 * (m + 3 : ℝ) * (m + 4 : ℝ)) := by
  unfold childBeam; rfl

lemma childBeam_len_le (b : Beam) (i m : ℕ) :
    (b.childBeam i m).len ≤ (1 / 32 : ℝ) * b.len * (1 / 2 : ℝ) ^ (m + i) := by
  have hr := b.childRad_le_half_pow i
  dsimp only [childBeam]
  have hpow : (1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ m = (1 / 2 : ℝ) ^ (m + i) := by
    rw [← pow_add, add_comm]
  calc (1 / 4 : ℝ) * b.childRad i * (1 / 2 : ℝ) ^ m
      ≤ (1 / 4 : ℝ) * ((1 / 8 : ℝ) * b.len * (1 / 2 : ℝ) ^ i) * (1 / 2 : ℝ) ^ m := by
        gcongr
    _ = (1 / 32 : ℝ) * b.len * ((1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ m) := by ring
    _ = (1 / 32 : ℝ) * b.len * (1 / 2 : ℝ) ^ (m + i) := by rw [hpow]

lemma sector_cone_bounds {e₁ : Plane} (he₁ : ‖e₁‖ = 1) {p base : Plane} {len : ℝ}
    (hlen : 0 < len) (m : ℕ)
    (hp : p ∈ ({
      base := base
      dir := (1 / ‖childDirVec e₁ (perp2 e₁) m‖) • childDirVec e₁ (perp2 e₁) m
      dir_unit := by
        have hn := norm_childDirVec_ge_one e₁ he₁ m
        rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_cancel₀ (by linarith)]
      len := len
      len_pos := hlen
      slope := 1 / (8 * (m + 3 : ℝ) * (m + 4 : ℝ))
      slope_pos := by positivity
      slope_le := one_div_le_one_div_of_le (by norm_num)
        (by nlinarith [Nat.cast_nonneg (α := ℝ) m]) } : Beam).cone) :
    0 ≤ inner ℝ (p - base) e₁ ∧
      inner ℝ (p - base) e₁ ≤ 2 * len ∧
      (1 / (m + 3 : ℝ) - 1 / (3 * (m + 3 : ℝ) * (m + 4 : ℝ))) * inner ℝ (p - base) e₁ ≤
        inner ℝ (p - base) (perp2 e₁) ∧
      inner ℝ (p - base) (perp2 e₁) ≤
        (1 / (m + 3 : ℝ) + 1 / (3 * (m + 3 : ℝ) * (m + 4 : ℝ))) * inner ℝ (p - base) e₁ := by
  set v := childDirVec e₁ (perp2 e₁) m
  set nv := ‖v‖
  set d := (1 / nv) • v
  have hnv1 : 1 ≤ nv := norm_childDirVec_ge_one e₁ he₁ m
  have hnv2 : nv ≤ 2 := norm_childDirVec_le_two e₁ he₁ m
  have hd_unit : ‖d‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_cancel₀ (by linarith)]
  obtain ⟨hu0, hu_le, hw_le⟩ := hp
  dsimp only at hu0 hu_le hw_le
  set u := inner ℝ (p - base) d
  set w := inner ℝ (p - base) (perp2 d)
  have hp_exp : p - base = u • d + w • perp2 d := orth_expansion d hd_unit (p - base)
  set c := (1 : ℝ) / (m + 3 : ℝ)
  have hc0 : 0 < c := by positivity
  have hc3 : c ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hnv_sq : nv ^ 2 = 1 + c ^ 2 := by
    dsimp [nv, v, childDirVec, c]
    nth_rw 1 [← one_smul ℝ e₁]
    rw [norm_sq_orth_comb e₁ he₁, one_pow]
  have hd_eq : d = (1 / nv) • e₁ + (c / nv) • perp2 e₁ := by
    dsimp [d, v, childDirVec, c]
    rw [smul_add, smul_smul, mul_comm (1 / nv), mul_one_div]
  have hperp_d_eq : perp2 d = (-(c / nv)) • e₁ + (1 / nv) • perp2 e₁ := by
    apply vec2_ext <;> simp only [perp2_zero, perp2_one, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    · have h0 := congrArg (fun z : Plane ↦ z 0) hd_eq
      have h1 := congrArg (fun z : Plane ↦ z 1) hd_eq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, perp2_zero, perp2_one] at h0 h1
      linarith
    · have h0 := congrArg (fun z : Plane ↦ z 0) hd_eq
      have h1 := congrArg (fun z : Plane ↦ z 1) hd_eq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, perp2_zero, perp2_one] at h0 h1
      linarith
  have hpe : inner ℝ (perp2 e₁) e₁ = 0 := by rw [real_inner_comm, inner_self_perp2]
  have ha_eq : inner ℝ (p - base) e₁ = (u - c * w) / nv := by
    rw [hp_exp, hperp_d_eq, hd_eq]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_add_left,
      inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, he₁, one_pow, hpe]
    ring
  have hb_eq : inner ℝ (p - base) (perp2 e₁) = (c * u + w) / nv := by
    rw [hp_exp, hperp_d_eq, hd_eq]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_add_left,
      inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, inner_self_perp2, real_inner_self_eq_norm_sq, norm_perp2, he₁,
      one_pow]
    ring
  have hw_abs : |w| ≤ (1 / 96 : ℝ) * u := by
    have hs : (1 : ℝ) / (8 * (m + 3 : ℝ) * (m + 4 : ℝ)) ≤ 1 / 96 := by
      have hm3 : (3 : ℝ) ≤ m + 3 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hm4 : (4 : ℝ) ≤ m + 4 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    exact hw_le.trans (mul_le_mul_of_nonneg_right hs hu0)
  have hcw : |c * w| ≤ (1 / 288 : ℝ) * u := by
    rw [abs_mul, abs_of_pos hc0]
    nlinarith [hw_abs, hc3]
  have hcw_bd := abs_le.mp hcw
  have ha0 : 0 ≤ inner ℝ (p - base) e₁ := by
    rw [ha_eq]
    exact div_nonneg (by linarith [hcw_bd.2]) (by linarith)
  have ha_lo : u / (2 * nv) ≤ inner ℝ (p - base) e₁ := by
    rw [ha_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hcw_bd.2, hu0]
  have ha_hi : inner ℝ (p - base) e₁ ≤ 2 * len := by
    rw [ha_eq]
    have h1 : u - c * w ≤ 2 * u := by linarith [hcw_bd.1]
    have h2 : (u - c * w) / nv ≤ 2 * u / 1 :=
      div_le_div₀ (by linarith) h1 zero_lt_one hnv1
    linarith [hu_le]
  have hdiff_eq : inner ℝ (p - base) (perp2 e₁) - c * inner ℝ (p - base) e₁ = nv * w := by
    rw [hb_eq, ha_eq]
    have hnv_ne : nv ≠ 0 := by linarith
    have heq1 : (c * u + w) / nv - c * ((u - c * w) / nv) = (1 + c ^ 2) * w / nv := by
      field_simp [hnv_ne]; ring
    rw [heq1, ← hnv_sq]
    field_simp [hnv_ne]
  have hnv_w_le : nv * |w| ≤ (1 / (3 * (m + 3 : ℝ) * (m + 4 : ℝ))) * inner ℝ (p - base) e₁ := by
    have h_u_le : u ≤ 2 * nv * inner ℝ (p - base) e₁ := by
      have := mul_le_mul_of_nonneg_left ha_lo (by linarith : 0 ≤ 2 * nv)
      have hnv_ne : nv ≠ 0 := by linarith
      calc u = (2 * nv) * (u / (2 * nv)) := by field_simp [hnv_ne]
        _ ≤ (2 * nv) * inner ℝ (p - base) e₁ := this
    have hsl : 2 * nv ^ 2 * (1 / (8 * (m + 3 : ℝ) * (m + 4 : ℝ))) ≤
        1 / (3 * (m + 3 : ℝ) * (m + 4 : ℝ)) := by
      have hnv_sq_le : nv ^ 2 ≤ 10 / 9 := by rw [hnv_sq]; nlinarith [hc3, hc0]
      have hden_pos : (0 : ℝ) < (m + 3 : ℝ) * (m + 4 : ℝ) := by positivity
      calc 2 * nv ^ 2 * (1 / (8 * (m + 3 : ℝ) * (m + 4 : ℝ)))
          ≤ 2 * (10 / 9 : ℝ) * (1 / (8 * (m + 3 : ℝ) * (m + 4 : ℝ))) := by gcongr
        _ ≤ 1 / (3 * (m + 3 : ℝ) * (m + 4 : ℝ)) := by
            rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
    have hw_mul : nv * |w| ≤
        2 * nv ^ 2 * (1 / (8 * (m + 3 : ℝ) * (m + 4 : ℝ))) * inner ℝ (p - base) e₁ := by
      calc nv * |w| ≤ nv * ((1 / (8 * (m + 3 : ℝ) * (m + 4 : ℝ))) * u) :=
            mul_le_mul_of_nonneg_left hw_le (by linarith)
        _ ≤ nv * ((1 / (8 * (m + 3 : ℝ) * (m + 4 : ℝ))) * (2 * nv * inner ℝ (p - base) e₁)) := by
          gcongr
        _ = 2 * nv ^ 2 * (1 / (8 * (m + 3 : ℝ) * (m + 4 : ℝ))) * inner ℝ (p - base) e₁ := by ring
    exact hw_mul.trans (mul_le_mul_of_nonneg_right hsl ha0)
  have hdiff_abs := abs_le.mp (show |inner ℝ (p - base) (perp2 e₁) - c * inner ℝ (p - base) e₁| ≤
      (1 / (3 * (m + 3 : ℝ) * (m + 4 : ℝ))) * inner ℝ (p - base) e₁ by
    rw [hdiff_eq, abs_mul, abs_of_pos (by linarith)]
    exact hnv_w_le)
  exact ⟨ha0, ha_hi, by linarith [hdiff_abs.1], by linarith [hdiff_abs.2]⟩

lemma slope_interval_disjoint {m₁ m₂ : ℕ} (hlt : m₁ < m₂) :
    (1 : ℝ) / (m₂ + 3 : ℝ) + 1 / (3 * (m₂ + 3 : ℝ) * (m₂ + 4 : ℝ)) <
      1 / (m₁ + 3 : ℝ) - 1 / (3 * (m₁ + 3 : ℝ) * (m₁ + 4 : ℝ)) := by
  have hm1_le : (m₁ : ℝ) + 1 ≤ m₂ := by exact_mod_cast hlt
  have ha0 : (0 : ℝ) < m₁ + 3 := by positivity
  have ha1 : (0 : ℝ) < m₁ + 4 := by positivity
  have hb0 : (0 : ℝ) < m₂ + 3 := by positivity
  have hb1 : (0 : ℝ) < m₂ + 4 := by positivity
  have hstep1 : 1 / (m₁ + 3 : ℝ) - 1 / (m₁ + 4 : ℝ) = 1 / ((m₁ + 3 : ℝ) * (m₁ + 4 : ℝ)) := by
    field_simp; ring
  have hmono : 1 / (m₂ + 3 : ℝ) ≤ 1 / (m₁ + 4 : ℝ) :=
    one_div_le_one_div_of_le ha1 (by linarith)
  have hmono2 : 1 / (3 * (m₂ + 3 : ℝ) * (m₂ + 4 : ℝ)) <
      1 / (3 * (m₁ + 3 : ℝ) * (m₁ + 4 : ℝ)) :=
    one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  have htwo_thirds : 1 / (3 * (m₁ + 3 : ℝ) * (m₁ + 4 : ℝ)) +
      1 / (3 * (m₁ + 3 : ℝ) * (m₁ + 4 : ℝ)) < 1 / ((m₁ + 3 : ℝ) * (m₁ + 4 : ℝ)) := by
    rw [← add_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

lemma childBeam_cone_subset (b : Beam) (i m : ℕ) :
    (b.childBeam i m).cone ⊆ (b.childSector i).cone := by
  intro p hp
  have he1 : ‖perp2 b.dir‖ = 1 := by rw [norm_perp2, b.dir_unit]
  have hsec := sector_cone_bounds he1 (by
    change 0 < (1 / 4 : ℝ) * b.childRad i * (1 / 2 : ℝ) ^ m
    have := b.childRad_pos i; positivity) m hp
  obtain ⟨ha0, ha_hi, hlo, hhi⟩ := hsec
  have hpow : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have ha_rad : inner ℝ (p - b.childCenter i) (perp2 b.dir) ≤ b.childRad i :=
    ha_hi.trans (by nlinarith [b.childRad_pos i])
  have hm3 : (3 : ℝ) ≤ m + 3 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hm4 : (4 : ℝ) ≤ m + 4 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hlo_0 : 0 ≤ (1 / (m + 3 : ℝ) - 1 / (3 * (m + 3 : ℝ) * (m + 4 : ℝ))) := by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hhi_half : 1 / (m + 3 : ℝ) + 1 / (3 * (m + 3 : ℝ) * (m + 4 : ℝ)) ≤ 1 / 2 := by
    have h1 : 1 / (m + 3 : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hm3
    have h2 : 1 / (3 * (m + 3 : ℝ) * (m + 4 : ℝ)) ≤ 1 / 36 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    linarith
  refine ⟨ha0, ha_rad, ?_⟩
  dsimp only [childSector]
  rw [perp2_perp2, inner_neg_right] at hlo hhi
  rw [perp2_perp2, inner_neg_right, abs_neg, abs_le]
  have hlo_mul : 0 ≤ (1 / (m + 3 : ℝ) - 1 / (3 * (m + 3 : ℝ) * (m + 4 : ℝ))) *
      inner ℝ (p - b.childCenter i) (perp2 b.dir) := mul_nonneg hlo_0 ha0
  have hhi_mul : (1 / (m + 3 : ℝ) + 1 / (3 * (m + 3 : ℝ) * (m + 4 : ℝ))) *
      inner ℝ (p - b.childCenter i) (perp2 b.dir) ≤
      (1 / 2 : ℝ) * inner ℝ (p - b.childCenter i) (perp2 b.dir) :=
    mul_le_mul_of_nonneg_right hhi_half ha0
  exact ⟨by linarith, by linarith⟩

lemma childBeam_cone_inter (b : Beam) (i : ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≠ m₂) :
    (b.childBeam i m₁).cone ∩ (b.childBeam i m₂).cone = {b.childCenter i} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr
    ⟨(b.childBeam i m₁).segment_subset_cone (b.childBeam i m₁).base_mem_segment,
      (b.childBeam i m₂).segment_subset_cone (b.childBeam i m₂).base_mem_segment⟩)
  wlog hlt : m₁ < m₂ generalizing m₁ m₂
  · rw [inter_comm]
    exact this hm.symm (lt_of_le_of_ne (not_lt.mp hlt) hm.symm)
  rintro p ⟨hp1, hp2⟩
  have he1 : ‖perp2 b.dir‖ = 1 := by rw [norm_perp2, b.dir_unit]
  have hlen_pos : ∀ k : ℕ, 0 < (1 / 4 : ℝ) * b.childRad i * (1 / 2 : ℝ) ^ k := fun k ↦ by
    have := b.childRad_pos i; positivity
  obtain ⟨ha0, _, hlo1, _⟩ := sector_cone_bounds he1 (hlen_pos m₁) m₁ hp1
  obtain ⟨_, _, _, hhi2⟩ := sector_cone_bounds he1 (hlen_pos m₂) m₂ hp2
  have hgap := slope_interval_disjoint hlt
  have ha_zero : inner ℝ (p - b.childCenter i) (perp2 b.dir) = 0 := by
    by_contra hne
    have hap : 0 < inner ℝ (p - b.childCenter i) (perp2 b.dir) :=
      lt_of_le_of_ne ha0 (Ne.symm hne)
    nlinarith
  have hb_zero : inner ℝ (p - b.childCenter i) (perp2 (perp2 b.dir)) = 0 := by
    rw [ha_zero, mul_zero] at hlo1 hhi2
    exact le_antisymm hhi2 hlo1
  have hexp := orth_expansion (perp2 b.dir) he1 (p - b.childCenter i)
  rw [ha_zero, hb_zero, zero_smul, zero_smul, add_zero] at hexp
  exact sub_eq_zero.mp hexp

end Beam

end BeamStructure

end Papers.arxiv_2502_02778
