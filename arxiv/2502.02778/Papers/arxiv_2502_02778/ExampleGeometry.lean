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

public import Papers.arxiv_2502_02778.ExampleFrame

/-!
# Root Star, Prefix Beam Addressing, and Cone Disjointness for $D_\infty$

This module constructs the level-1 planar star `rootBeam` and recursive prefix-addressed beams
`beamAt`, star centers `starCenter`, and protective cones `starCone` for Section~4 of
`arXiv:2502.02778` (`main.tex:397-468`):

- `Papers.arxiv_2502_02778.rootBeam`: $B_0 = [-1, 0] \times \{0\}$, $B_1 = \{0\} \times [0, 1]$,
  and $B_{j+2} \subset \{x \ge 0, y \ge 0\}$ with strictly decreasing slopes `rootBeamSlope`.
- `Papers.arxiv_2502_02778.beamAt`, `Papers.arxiv_2502_02778.starCenter`,
  `Papers.arxiv_2502_02778.starCone`: recursive beam addressing and exponential diameter decay
  `starCone_diam_le`.
- Pairwise disjointness of incomparable `starCone`s (`starCone_disjoint_of_incomparable`) and
  exact intersection of child cones with parent beams.

## Source correspondence

- Source file: `main.tex` (`arXiv:2502.02778v1`)
- Step 1 planar star $D_1$ (`main.tex:399-413`): `Papers.arxiv_2502_02778.rootBeam`,
  `Papers.arxiv_2502_02778.rootBeam_zero_segment`,
  `Papers.arxiv_2502_02778.rootBeam_one_segment`,
  `Papers.arxiv_2502_02778.rootBeam_ge_two_mem_quadrant`,
  `Papers.arxiv_2502_02778.rootBeamSlope`,
  `Papers.arxiv_2502_02778.rootBeamSlope_strictAnti`.
- Steps 2–4 prefix addressing and disjointness (`main.tex:421-468`):
  `Papers.arxiv_2502_02778.beamAt`, `Papers.arxiv_2502_02778.starCenter`,
  `Papers.arxiv_2502_02778.starCone`, `Papers.arxiv_2502_02778.starCone_diam_le`,
  `Papers.arxiv_2502_02778.starCone_disjoint_of_incomparable`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_02778

open Set Function Topology TopologicalSpace Filter

section RootBeamsAndAddressing

/-- Level-1 beams $B_n$ of $D_1$ anchored at $\mathbf{0} = (0, 0)$:
$B_0 = [-1, 0] \times \{0\}$, $B_1 = \{0\} \times [0, 1]$, and $B_{j+2}$ in $\{x \ge 0, y \ge 0\}$
with slope $1 / (j + 3)$ and length $(1/2)^{j+2}$. -/
noncomputable def rootBeam : ℕ → Beam
  | 0 =>
    { base := 0
      dir := vec2 (-1) 0
      dir_unit := by rw [plane_norm_eq_sqrt]; norm_num
      len := 1
      len_pos := zero_lt_one
      slope := 1 / 4
      slope_pos := by norm_num
      slope_le := by norm_num }
  | 1 =>
    { base := 0
      dir := vec2 0 1
      dir_unit := by rw [plane_norm_eq_sqrt]; norm_num
      len := 1
      len_pos := zero_lt_one
      slope := 1 / 4
      slope_pos := by norm_num
      slope_le := by norm_num }
  | j + 2 =>
    { base := 0
      dir := (1 / ‖Beam.childDirVec (vec2 1 0) (perp2 (vec2 1 0)) j‖) •
        Beam.childDirVec (vec2 1 0) (perp2 (vec2 1 0)) j
      dir_unit := by
        have he1 : ‖vec2 1 0‖ = 1 := by rw [plane_norm_eq_sqrt]; norm_num
        have hn := Beam.norm_childDirVec_ge_one (vec2 1 0) he1 j
        rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_cancel₀ (by linarith)]
      len := (1 / 2 : ℝ) ^ (j + 2)
      len_pos := by positivity
      slope := 1 / (8 * (j + 3 : ℝ) * (j + 4 : ℝ))
      slope_pos := by positivity
      slope_le := by
        have hj3 : (3 : ℝ) ≤ j + 3 := by linarith [Nat.cast_nonneg (α := ℝ) j]
        have hj4 : (4 : ℝ) ≤ j + 4 := by linarith [Nat.cast_nonneg (α := ℝ) j]
        exact one_div_le_one_div_of_le (by norm_num) (by nlinarith) }

lemma rootBeam_base (n : ℕ) : (rootBeam n).base = 0 := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

lemma rootBeam_zero_len : (rootBeam 0).len = 1 := by simp [rootBeam]

lemma rootBeam_one_len : (rootBeam 1).len = 1 := by simp [rootBeam]

lemma rootBeam_len_le_one (n : ℕ) : (rootBeam n).len ≤ 1 := by
  rcases n with _ | _ | j
  · simp [rootBeam]
  · simp [rootBeam]
  · dsimp only [rootBeam]
    exact pow_le_one₀ (by norm_num) (by norm_num)

lemma rootBeam_zero_point (t : ℝ) : (rootBeam 0).point t = vec2 (-t) 0 := by
  rw [Beam.point_def]
  simp [rootBeam]

lemma rootBeam_one_point (t : ℝ) : (rootBeam 1).point t = vec2 0 t := by
  rw [Beam.point_def]
  simp [rootBeam]

lemma rootBeam_zero_segment :
    (rootBeam 0).segment = {p : Plane | p 0 ∈ Set.Icc (-1 : ℝ) 0 ∧ p 1 = 0} := by
  ext p
  rw [Beam.mem_segment_iff_exists, mem_ofPred_eq]
  simp only [rootBeam_zero_point]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact ⟨⟨by simp; linarith, by simp; linarith⟩, by simp⟩
  · rintro ⟨⟨hp0, hp1⟩, hp_y⟩
    refine ⟨-p 0, ⟨by linarith, by linarith⟩, ?_⟩
    apply vec2_ext <;> simp [hp_y]

lemma rootBeam_one_segment :
    (rootBeam 1).segment = {p : Plane | p 0 = 0 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1} := by
  ext p
  rw [Beam.mem_segment_iff_exists, mem_ofPred_eq]
  simp only [rootBeam_one_point]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact ⟨by simp, by simp [ht0], by simp [ht1]⟩
  · rintro ⟨hp_x, hp0, hp1⟩
    refine ⟨p 1, ⟨hp0, hp1⟩, ?_⟩
    apply vec2_ext <;> simp [hp_x]

lemma rootBeam_ge_two_mem_quadrant (j : ℕ) {p : Plane} (hp : p ∈ (rootBeam (j + 2)).segment) :
    0 ≤ p 0 ∧ 0 ≤ p 1 := by
  obtain ⟨t, ⟨ht0, _⟩, rfl⟩ := (rootBeam (j + 2)).mem_segment_iff_exists.mp hp
  rw [Beam.point_def]
  simp only [rootBeam, zero_add, smul_smul, Beam.childDirVec_def, perp2_def, vec2_zero,
    vec2_one, neg_zero, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, mul_one, mul_zero,
    add_zero, zero_add]
  exact ⟨by positivity, by positivity⟩

/-- Slope $m_j = 1 / (j + 1)$ of the beam `rootBeam j` for $j \ge 2$ (`j = k + 2`). -/
noncomputable def rootBeamSlope (j : ℕ) : ℝ := 1 / (j + 1 : ℝ)

lemma rootBeam_ge_two_slope (j : ℕ) {p : Plane} (hp : p ∈ (rootBeam (j + 2)).segment) :
    p 1 = rootBeamSlope (j + 2) * p 0 := by
  obtain ⟨t, -, rfl⟩ := (rootBeam (j + 2)).mem_segment_iff_exists.mp hp
  rw [Beam.point_def, rootBeamSlope]
  simp only [rootBeam, zero_add, smul_smul, Beam.childDirVec_def, perp2_def, vec2_zero,
    vec2_one, neg_zero, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, mul_one, mul_zero,
    add_zero, zero_add]
  push_cast
  ring

lemma rootBeamSlope_pos (j : ℕ) : 0 < rootBeamSlope j := by
  unfold rootBeamSlope; positivity

lemma rootBeamSlope_strictAnti : StrictAnti rootBeamSlope := fun a b hab ↦ by
  unfold rootBeamSlope
  exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.add_lt_add_right hab 1)

lemma rootBeamSlope_tendsto_zero : Tendsto rootBeamSlope atTop (nhds 0) := by
  unfold rootBeamSlope
  exact (tendsto_inv_atTop_zero.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))).congr
    fun j ↦ by simp [one_div]

lemma rootBeam_len_le (n : ℕ) : (rootBeam n).len ≤ 2 * (1 / 2 : ℝ) ^ n := by
  rcases n with _ | _ | j
  · simp [rootBeam]
  · norm_num [rootBeam]
  · dsimp only [rootBeam]; linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 2) by positivity]

private lemma rootBeam_zero_cone_coords {p : Plane} (hp : p ∈ (rootBeam 0).cone) :
    p 0 ≤ 0 ∧ |p 1| ≤ -(1 / 4 : ℝ) * p 0 := by
  obtain ⟨ha0, _, hb_le⟩ := (rootBeam 0).mem_cone_iff.mp hp
  dsimp only [rootBeam] at ha0 hb_le
  rw [sub_zero] at ha0 hb_le
  rw [plane_inner_eq] at ha0
  rw [plane_inner_eq, plane_inner_eq] at hb_le
  simp only [vec2_zero, vec2_one, perp2_zero, perp2_one, mul_neg, mul_one, mul_zero,
    add_zero, zero_add, neg_zero] at ha0 hb_le
  rw [abs_neg] at hb_le
  exact ⟨by linarith, by linarith⟩

private lemma rootBeam_one_cone_coords {p : Plane} (hp : p ∈ (rootBeam 1).cone) :
    0 ≤ p 1 ∧ |p 0| ≤ (1 / 4 : ℝ) * p 1 := by
  obtain ⟨ha0, _, hb_le⟩ := (rootBeam 1).mem_cone_iff.mp hp
  dsimp only [rootBeam] at ha0 hb_le
  rw [sub_zero] at ha0 hb_le
  rw [plane_inner_eq] at ha0
  rw [plane_inner_eq, plane_inner_eq] at hb_le
  simp only [vec2_zero, vec2_one, perp2_zero, perp2_one, mul_neg, mul_one, mul_zero,
    add_zero, zero_add] at ha0 hb_le
  rw [abs_neg] at hb_le
  exact ⟨ha0, hb_le⟩

private lemma rootBeam_ge_two_cone_coords (j : ℕ) {p : Plane} (hp : p ∈ (rootBeam (j + 2)).cone) :
    0 ≤ p 0 ∧
      (1 / (j + 3 : ℝ) - 1 / (3 * (j + 3 : ℝ) * (j + 4 : ℝ))) * p 0 ≤ p 1 ∧
      p 1 ≤ (1 / (j + 3 : ℝ) + 1 / (3 * (j + 3 : ℝ) * (j + 4 : ℝ))) * p 0 := by
  have he1 : ‖vec2 1 0‖ = 1 := by rw [plane_norm_eq_sqrt]; norm_num
  have hsec := Beam.sector_cone_bounds he1 (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 2)) j hp
  rw [sub_zero] at hsec
  have h0 : inner ℝ p (vec2 1 0) = p 0 := by
    rw [plane_inner_eq]; simp
  have h1 : inner ℝ p (perp2 (vec2 1 0)) = p 1 := by
    rw [plane_inner_eq]; simp [perp2_def]
  rw [h0, h1] at hsec
  exact ⟨hsec.1, hsec.2.2.1, hsec.2.2.2⟩

lemma rootBeam_cone_inter {n₁ n₂ : ℕ} (hn : n₁ ≠ n₂) :
    (rootBeam n₁).cone ∩ (rootBeam n₂).cone = {0} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr
    ⟨rootBeam_base n₁ ▸ (rootBeam n₁).segment_subset_cone (rootBeam n₁).base_mem_segment,
      rootBeam_base n₂ ▸ (rootBeam n₂).segment_subset_cone (rootBeam n₂).base_mem_segment⟩)
  wlog hlt : n₁ < n₂ generalizing n₁ n₂
  · rw [inter_comm]
    exact this hn.symm (lt_of_le_of_ne (not_lt.mp hlt) hn.symm)
  rintro p ⟨hp1, hp2⟩
  rcases n₁ with _ | _ | j
  · rcases n₂ with _ | _ | k
    · exact absurd hlt (lt_irrefl 0)
    · obtain ⟨hx0, hy⟩ := rootBeam_zero_cone_coords hp1
      obtain ⟨hy0, hx⟩ := rootBeam_one_cone_coords hp2
      have hxy := (abs_le.mp hy).2
      have hyx := (abs_le.mp hx).1
      have px0 : p 0 = 0 := by linarith
      have py0 : p 1 = 0 := by rw [px0, mul_zero, abs_nonpos_iff] at hy; exact hy
      exact vec2_ext px0 py0
    · obtain ⟨hx0, hy⟩ := rootBeam_zero_cone_coords hp1
      obtain ⟨hx0', _, _⟩ := rootBeam_ge_two_cone_coords k hp2
      have px0 : p 0 = 0 := le_antisymm hx0 hx0'
      have py0 : p 1 = 0 := by rw [px0, mul_zero, abs_nonpos_iff] at hy; exact hy
      exact vec2_ext px0 py0
  · rcases n₂ with _ | _ | k
    · omega
    · omega
    · obtain ⟨hy0, hx⟩ := rootBeam_one_cone_coords hp1
      obtain ⟨hx0, _, hhi⟩ := rootBeam_ge_two_cone_coords k hp2
      have hk3 : (3 : ℝ) ≤ k + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hk4 : (4 : ℝ) ≤ k + 4 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hslope_le : 1 / (k + 3 : ℝ) + 1 / (3 * (k + 3 : ℝ) * (k + 4 : ℝ)) ≤ 1 / 2 := by
        have h1 : 1 / (k + 3 : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hk3
        have h2 : 1 / (3 * (k + 3 : ℝ) * (k + 4 : ℝ)) ≤ 1 / 36 :=
          one_div_le_one_div_of_le (by norm_num) (by nlinarith)
        linarith
      have hx_le := (abs_le.mp hx).2
      have hpy : p 1 ≤ (1 / 2 : ℝ) * p 0 := hhi.trans (mul_le_mul_of_nonneg_right hslope_le hx0)
      have px0 : p 0 = 0 := by linarith
      have py0 : p 1 = 0 := by linarith
      exact vec2_ext px0 py0
  · rcases n₂ with _ | _ | k
    · omega
    · omega
    · have hjk : j < k := by omega
      obtain ⟨hx0, hlo, _⟩ := rootBeam_ge_two_cone_coords j hp1
      obtain ⟨_, _, hhi⟩ := rootBeam_ge_two_cone_coords k hp2
      have hgap := Beam.slope_interval_disjoint hjk
      have px0 : p 0 = 0 := by
        by_contra hne
        have hp0 : 0 < p 0 := lt_of_le_of_ne hx0 (Ne.symm hne)
        nlinarith
      have hlo_0 : 0 ≤ 1 / (k + 3 : ℝ) + 1 / (3 * (k + 3 : ℝ) * (k + 4 : ℝ)) := by positivity
      rw [px0, mul_zero] at hlo hhi
      exact vec2_ext px0 (le_antisymm hhi hlo)

/-- Follow `(n', i')` pairs starting from a beam `cur` and dyadic index `i`. -/
noncomputable def beamFollow (cur : Beam) (i : ℕ) : List (ℕ × ℕ) → ℕ → Beam
  | [], n => cur.childBeam i n
  | (n', i') :: rest, n => beamFollow (cur.childBeam i n') i' rest n

/-- Beam indexed by finite prefix `p : List (ℕ × ℕ)` and final beam index `n : ℕ`. -/
noncomputable def beamAt : List (ℕ × ℕ) → ℕ → Beam
  | [], n => rootBeam n
  | (n₀, i₀) :: rest, n => beamFollow (rootBeam n₀) i₀ rest n

/-- Star center at prefix `p : List (ℕ × ℕ)` (`0` at `p = []`). -/
noncomputable def starCenter : List (ℕ × ℕ) → Plane
  | [] => 0
  | (n₀, i₀) :: rest => (beamAt ((n₀, i₀) :: rest) 0).base

/-- Sum of all coordinates in a prefix `p : List (ℕ × ℕ)`. -/
def coordSum : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (n, i) :: rest => n + i + coordSum rest

/-- Geometric cone of a star prefix `p` (`closedBall 0 2` when `p = []`). -/
noncomputable def starConeFollow (cur : Beam) (i : ℕ) : List (ℕ × ℕ) → Set Plane
  | [] => (cur.childSector i).cone
  | (n', i') :: rest => starConeFollow (cur.childBeam i n') i' rest

/-- Geometric protective cone enclosing the entire subtended star at prefix `p`. -/
noncomputable def starCone : List (ℕ × ℕ) → Set Plane
  | [] => Metric.closedBall 0 2
  | (n₀, i₀) :: rest => starConeFollow (rootBeam n₀) i₀ rest

lemma beamAt_nil (n : ℕ) : beamAt [] n = rootBeam n := by
  unfold beamAt; rfl

lemma beamAt_cons (n i : ℕ) (rest : List (ℕ × ℕ)) (m : ℕ) :
    beamAt ((n, i) :: rest) m = beamFollow (rootBeam n) i rest m := by
  unfold beamAt; rfl

lemma starCenter_nil : starCenter [] = 0 := by
  unfold starCenter; rfl

lemma coordSum_nil : coordSum [] = 0 := by
  unfold coordSum; rfl

lemma coordSum_cons (n i : ℕ) (rest : List (ℕ × ℕ)) :
    coordSum ((n, i) :: rest) = n + i + coordSum rest := by
  simp [coordSum]

lemma coordSum_append (p q : List (ℕ × ℕ)) :
    coordSum (p ++ q) = coordSum p + coordSum q := by
  induction p with
  | nil => simp [coordSum]
  | cons hd tl ih => simp [coordSum, ih]; omega

lemma starCone_nil : starCone [] = Metric.closedBall 0 2 := by
  unfold starCone; rfl

lemma beamFollow_base_eq (cur : Beam) (i : ℕ) (rest : List (ℕ × ℕ)) (n₁ n₂ : ℕ) :
    (beamFollow cur i rest n₁).base = (beamFollow cur i rest n₂).base := by
  induction rest generalizing cur i with
  | nil => rw [beamFollow, beamFollow, Beam.childBeam_base, Beam.childBeam_base]
  | cons hd tl ih => exact ih (cur.childBeam i hd.1) hd.2

lemma beamAt_base_eq_starCenter (p : List (ℕ × ℕ)) (n : ℕ) :
    (beamAt p n).base = starCenter p := by
  cases p with
  | nil => exact rootBeam_base n
  | cons hd rest => exact beamFollow_base_eq (rootBeam hd.1) hd.2 rest n 0

lemma beamAt_append_singleton (p : List (ℕ × ℕ)) (n i m : ℕ) :
    beamAt (p ++ [(n, i)]) m = (beamAt p n).childBeam i m := by
  cases p with
  | nil => rfl
  | cons hd rest =>
    suffices h : ∀ (cur : Beam) (j : ℕ) (r : List (ℕ × ℕ)),
        beamFollow cur j (r ++ [(n, i)]) m = (beamFollow cur j r n).childBeam i m from
      h (rootBeam hd.1) hd.2 rest
    intro cur j r
    induction r generalizing cur j with
    | nil => rfl
    | cons a r' ihr => exact ihr (cur.childBeam j a.1) a.2

lemma starCenter_append_singleton (p : List (ℕ × ℕ)) (n i : ℕ) :
    starCenter (p ++ [(n, i)]) = (beamAt p n).childCenter i := by
  rw [← beamAt_base_eq_starCenter (p ++ [(n, i)]) 0, beamAt_append_singleton,
    Beam.childBeam_base]

lemma starCone_append_singleton (p : List (ℕ × ℕ)) (n i : ℕ) :
    starCone (p ++ [(n, i)]) = ((beamAt p n).childSector i).cone := by
  cases p with
  | nil => rfl
  | cons hd rest =>
    suffices h : ∀ (cur : Beam) (j : ℕ) (r : List (ℕ × ℕ)),
        starConeFollow cur j (r ++ [(n, i)]) = ((beamFollow cur j r n).childSector i).cone from
      h (rootBeam hd.1) hd.2 rest
    intro cur j r
    induction r generalizing cur j with
    | nil => rfl
    | cons a r' ihr => exact ihr (cur.childBeam j a.1) a.2

lemma beamFollow_len_le (cur : Beam) (i : ℕ) (rest : List (ℕ × ℕ)) (n : ℕ) :
    (beamFollow cur i rest n).len ≤
      cur.len * (1 / 2 : ℝ) ^ (5 * (rest.length + 1) + i + coordSum rest + n) := by
  induction rest generalizing cur i with
  | nil =>
    have h1 := cur.childBeam_len_le i n
    have hpow : (1 / 32 : ℝ) * (1 / 2 : ℝ) ^ (n + i) =
        (1 / 2 : ℝ) ^ (5 * (0 + 1) + i + 0 + n) := by
      have h5 : (1 / 32 : ℝ) = (1 / 2 : ℝ) ^ 5 := by norm_num
      rw [h5, ← pow_add]
      congr 1
      omega
    calc (beamFollow cur i [] n).len = (cur.childBeam i n).len := rfl
      _ ≤ (1 / 32 : ℝ) * cur.len * (1 / 2 : ℝ) ^ (n + i) := h1
      _ = cur.len * ((1 / 32 : ℝ) * (1 / 2 : ℝ) ^ (n + i)) := by ring
      _ = cur.len * (1 / 2 : ℝ) ^ (5 * (0 + 1) + i + coordSum [] + n) := by
        simpa [coordSum] using congrArg (cur.len * ·) hpow
  | cons hd tl ih =>
    have hstep := ih (cur.childBeam i hd.1) hd.2
    have hcur := cur.childBeam_len_le i hd.1
    have hpow5 : (1 / 32 : ℝ) = (1 / 2 : ℝ) ^ 5 := by norm_num
    calc (beamFollow cur i (hd :: tl) n).len
        = (beamFollow (cur.childBeam i hd.1) hd.2 tl n).len := rfl
      _ ≤ (cur.childBeam i hd.1).len *
            (1 / 2 : ℝ) ^ (5 * (tl.length + 1) + hd.2 + coordSum tl + n) := hstep
      _ ≤ ((1 / 32 : ℝ) * cur.len * (1 / 2 : ℝ) ^ (hd.1 + i)) *
            (1 / 2 : ℝ) ^ (5 * (tl.length + 1) + hd.2 + coordSum tl + n) := by
          gcongr
      _ = cur.len * (1 / 2 : ℝ) ^ (5 * ((hd :: tl).length + 1) + i +
            coordSum (hd :: tl) + n) := by
          rw [hpow5]
          simp only [List.length_cons, coordSum]
          have heq : 5 + (hd.1 + i) + (5 * (tl.length + 1) + hd.2 + coordSum tl + n) =
              5 * (tl.length + 1 + 1) + i + (hd.1 + hd.2 + coordSum tl) + n := by omega
          rw [← heq, pow_add, pow_add]
          ring

lemma beamAt_len_le (p : List (ℕ × ℕ)) (n : ℕ) :
    (beamAt p n).len ≤ 2 * (1 / 2 : ℝ) ^ (5 * p.length + coordSum p + n) := by
  cases p with
  | nil =>
    change (rootBeam n).len ≤ 2 * (1 / 2 : ℝ) ^ (5 * [].length + coordSum [] + n)
    simpa [coordSum] using rootBeam_len_le n
  | cons hd rest =>
    have hf := beamFollow_len_le (rootBeam hd.1) hd.2 rest n
    have hr := rootBeam_len_le hd.1
    have h1 : (beamAt (hd :: rest) n).len ≤
        (2 * (1 / 2 : ℝ) ^ hd.1) * (1 / 2 : ℝ) ^ (5 * (rest.length + 1) + hd.2 +
          coordSum rest + n) :=
      hf.trans (mul_le_mul_of_nonneg_right hr (by positivity))
    calc (beamAt (hd :: rest) n).len
        ≤ (2 * (1 / 2 : ℝ) ^ hd.1) *
            (1 / 2 : ℝ) ^ (5 * (rest.length + 1) + hd.2 + coordSum rest + n) := h1
      _ = 2 * (1 / 2 : ℝ) ^ (5 * (hd :: rest).length + coordSum (hd :: rest) + n) := by
        simp only [List.length_cons, coordSum]
        have heq : hd.1 + (5 * (rest.length + 1) + hd.2 + coordSum rest + n) =
            5 * (rest.length + 1) + (hd.1 + hd.2 + coordSum rest) + n := by omega
        rw [← heq, pow_add]
        ring

lemma starConeFollow_subset_childSector (cur : Beam) (i : ℕ) (rest : List (ℕ × ℕ)) :
    starConeFollow cur i rest ⊆ (cur.childSector i).cone := by
  induction rest generalizing cur i with
  | nil => exact Subset.rfl
  | cons hd tl ih =>
    exact (ih (cur.childBeam i hd.1) hd.2).trans
      (((cur.childBeam i hd.1).childSector_cone_subset_cone hd.2).trans
        (cur.childBeam_cone_subset i hd.1))

lemma starCone_cons_subset_cone (p : List (ℕ × ℕ)) (n i : ℕ) :
    starCone (p ++ [(n, i)]) ⊆ (beamAt p n).cone := by
  rw [starCone_append_singleton]
  exact (beamAt p n).childSector_cone_subset_cone i

lemma starCone_append_subset (p q : List (ℕ × ℕ)) :
    starCone (p ++ q) ⊆ starCone p := by
  cases p with
  | nil =>
    cases q with
    | nil => exact Subset.rfl
    | cons hd tl =>
      intro z hz
      have hsub : starCone (hd :: tl) ⊆ (rootBeam hd.1).cone :=
        (starConeFollow_subset_childSector (rootBeam hd.1) hd.2 tl).trans
          ((rootBeam hd.1).childSector_cone_subset_cone hd.2)
      have hb := (rootBeam hd.1).cone_subset_closedBall (hsub hz)
      rw [rootBeam_base] at hb
      refine Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hb).trans ?_)
      rcases hd.1 with _ | _ | k
      · simp [rootBeam]
      · simp [rootBeam]
      · simp only [rootBeam]
        have : (1 / 2 : ℝ) ^ (k + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
  | cons hd tl =>
    change starConeFollow (rootBeam hd.1) hd.2 (tl ++ q) ⊆
      starConeFollow (rootBeam hd.1) hd.2 tl
    suffices h : ∀ (cur : Beam) (i : ℕ) (r : List (ℕ × ℕ)),
        starConeFollow cur i (r ++ q) ⊆ starConeFollow cur i r from h (rootBeam hd.1) hd.2 tl
    intro cur i r
    induction r generalizing cur i with
    | nil => exact starConeFollow_subset_childSector cur i q
    | cons a r' ihr => exact ihr (cur.childBeam i a.1) a.2

lemma starCenter_mem_starCone (p : List (ℕ × ℕ)) : starCenter p ∈ starCone p := by
  cases p with
  | nil => simp [starCenter, starCone]
  | cons hd rest =>
    suffices h : ∀ (cur : Beam) (i : ℕ) (r : List (ℕ × ℕ)),
        (beamFollow cur i r 0).base ∈ starConeFollow cur i r from
      h (rootBeam hd.1) hd.2 rest
    intro cur i r
    induction r generalizing cur i with
    | nil =>
      change (cur.childBeam i 0).base ∈ (cur.childSector i).cone
      rw [Beam.childBeam_base, ← Beam.childSector_base cur i]
      exact (cur.childSector i).segment_subset_cone (cur.childSector i).base_mem_segment
    | cons a r' ihr => exact ihr (cur.childBeam i a.1) a.2

lemma beamAt_cone_subset_starCone (p : List (ℕ × ℕ)) (n : ℕ) :
    (beamAt p n).cone ⊆ starCone p := by
  cases p with
  | nil =>
    intro z hz
    have hb := (rootBeam n).cone_subset_closedBall hz
    rw [rootBeam_base] at hb
    refine Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hb).trans ?_)
    rcases n with _ | _ | k
    · simp [rootBeam]
    · simp [rootBeam]
    · simp only [rootBeam]
      have : (1 / 2 : ℝ) ^ (k + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
  | cons hd rest =>
    suffices h : ∀ (cur : Beam) (i : ℕ) (r : List (ℕ × ℕ)),
        (beamFollow cur i r n).cone ⊆ starConeFollow cur i r from h (rootBeam hd.1) hd.2 rest
    intro cur i r
    induction r generalizing cur i with
    | nil => exact cur.childBeam_cone_subset i n
    | cons a r' ihr => exact ihr (cur.childBeam i a.1) a.2

lemma starCone_isClosed (p : List (ℕ × ℕ)) : IsClosed (starCone p) := by
  cases p with
  | nil => exact Metric.isClosed_closedBall
  | cons hd rest =>
    suffices h : ∀ (cur : Beam) (i : ℕ) (r : List (ℕ × ℕ)),
        IsClosed (starConeFollow cur i r) from h (rootBeam hd.1) hd.2 rest
    intro cur i r
    induction r generalizing cur i with
    | nil => exact (cur.childSector i).isClosed_cone
    | cons a r' ihr => exact ihr (cur.childBeam i a.1) a.2

lemma starCone_isCompact (p : List (ℕ × ℕ)) : IsCompact (starCone p) := by
  cases p with
  | nil => exact isCompact_closedBall 0 2
  | cons hd rest =>
    have hsub : starCone (hd :: rest) ⊆ ((rootBeam hd.1).childSector hd.2).cone :=
      starConeFollow_subset_childSector (rootBeam hd.1) hd.2 rest
    exact ((rootBeam hd.1).childSector hd.2).isCompact_cone.of_isClosed_subset
      (starCone_isClosed (hd :: rest)) hsub

lemma starCone_diam_le (p : List (ℕ × ℕ)) (hp : p ≠ []) :
    Metric.diam (starCone p) ≤ (1 / 2 : ℝ) ^ (5 * p.length + coordSum p - 5) := by
  cases p with
  | nil => exact absurd rfl hp
  | cons hd rest =>
    have hrec : ∀ (cur : Beam) (i : ℕ) (r : List (ℕ × ℕ)),
        Metric.diam (starConeFollow cur i r) ≤
          (1 / 2 : ℝ) * cur.len * (1 / 2 : ℝ) ^ (5 * r.length + i + coordSum r) := by
      intro cur i r
      induction r generalizing cur i with
      | nil =>
        have hlen := (cur.childSector i).diam_cone_le
        have hrad := cur.childRad_le_half_pow i
        have hsec_len : (cur.childSector i).len = cur.childRad i := cur.childSector_len i
        have hle : Metric.diam (starConeFollow cur i []) ≤
            (1 / 2 : ℝ) * cur.len * (1 / 2 : ℝ) ^ i := by
          change Metric.diam (cur.childSector i).cone ≤ _
          linarith
        simpa [coordSum] using hle
      | cons a r' ihr =>
        have ih1 := ihr (cur.childBeam i a.1) a.2
        have hcb := cur.childBeam_len_le i a.1
        have h5 : (1 / 32 : ℝ) = (1 / 2 : ℝ) ^ 5 := by norm_num
        have hmul : (1 / 2 : ℝ) * (cur.childBeam i a.1).len *
              (1 / 2 : ℝ) ^ (5 * r'.length + a.2 + coordSum r') ≤
            (1 / 2 : ℝ) * ((1 / 32 : ℝ) * cur.len * (1 / 2 : ℝ) ^ (a.1 + i)) *
              (1 / 2 : ℝ) ^ (5 * r'.length + a.2 + coordSum r') := by
          gcongr
        have heq : 5 + (a.1 + i) + (5 * r'.length + a.2 + coordSum r') =
            5 * (a :: r').length + i + coordSum (a :: r') := by
          simp only [List.length_cons, coordSum]; omega
        calc Metric.diam (starConeFollow cur i (a :: r'))
            = Metric.diam (starConeFollow (cur.childBeam i a.1) a.2 r') := rfl
          _ ≤ (1 / 2 : ℝ) * ((1 / 32 : ℝ) * cur.len * (1 / 2 : ℝ) ^ (a.1 + i)) *
                (1 / 2 : ℝ) ^ (5 * r'.length + a.2 + coordSum r') := ih1.trans hmul
          _ = (1 / 2 : ℝ) * cur.len *
                ((1 / 2 : ℝ) ^ 5 * (1 / 2 : ℝ) ^ (a.1 + i) *
                  (1 / 2 : ℝ) ^ (5 * r'.length + a.2 + coordSum r')) := by
              rw [h5]; ring
          _ = (1 / 2 : ℝ) * cur.len *
                (1 / 2 : ℝ) ^ (5 * (a :: r').length + i + coordSum (a :: r')) := by
              rw [← pow_add, ← pow_add, heq]
    have hfollow := hrec (rootBeam hd.1) hd.2 rest
    have hroot := rootBeam_len_le hd.1
    have hmul : (1 / 2 : ℝ) * (rootBeam hd.1).len *
          (1 / 2 : ℝ) ^ (5 * rest.length + hd.2 + coordSum rest) ≤
        (1 / 2 : ℝ) * (2 * (1 / 2 : ℝ) ^ hd.1) *
          (1 / 2 : ℝ) ^ (5 * rest.length + hd.2 + coordSum rest) := by
      gcongr
    have heq : hd.1 + (5 * rest.length + hd.2 + coordSum rest) =
        5 * (hd :: rest).length + coordSum (hd :: rest) - 5 := by
      simp only [List.length_cons, coordSum]; omega
    calc Metric.diam (starCone (hd :: rest))
        = Metric.diam (starConeFollow (rootBeam hd.1) hd.2 rest) := rfl
      _ ≤ (1 / 2 : ℝ) * (2 * (1 / 2 : ℝ) ^ hd.1) *
            (1 / 2 : ℝ) ^ (5 * rest.length + hd.2 + coordSum rest) := hfollow.trans hmul
      _ = (1 / 2 : ℝ) ^ hd.1 * (1 / 2 : ℝ) ^ (5 * rest.length + hd.2 + coordSum rest) := by ring
      _ = (1 / 2 : ℝ) ^ (5 * (hd :: rest).length + coordSum (hd :: rest) - 5) := by
          rw [← pow_add, heq]

lemma beam_base_ne_childCenter (b : Beam) (i : ℕ) : b.base ≠ b.childCenter i := by
  intro h
  have hd : dist (b.childCenter i) b.base = dyadicSeq i * b.len := by
    rw [Beam.childCenter_def]
    exact b.dist_point_base (dyadicSeq_pos i).le
  rw [← h, dist_self] at hd
  have hpos : 0 < dyadicSeq i * b.len := mul_pos (dyadicSeq_pos i) b.len_pos
  linarith

lemma starCenter_notMem_starCone_append (p : List (ℕ × ℕ)) (hd : ℕ × ℕ) (tl : List (ℕ × ℕ)) :
    starCenter p ∉ starCone (p ++ hd :: tl) := by
  have heq : p ++ hd :: tl = (p ++ [hd]) ++ tl := by simp [List.append_assoc]
  intro hmem
  have hsub1 : starCenter p ∈ starCone (p ++ [hd]) :=
    starCone_append_subset (p ++ [hd]) tl (heq ▸ hmem)
  have hmem2 : starCenter p ∈ ((beamAt p hd.1).childSector hd.2).cone := by
    rw [← starCone_append_singleton]; exact hsub1
  have hseg : starCenter p ∈ (beamAt p hd.1).segment := by
    rw [← beamAt_base_eq_starCenter p hd.1]
    exact (beamAt p hd.1).base_mem_segment
  have hinter := (beamAt p hd.1).childSector_cone_inter_segment hd.2
  have hpt : starCenter p ∈ ({(beamAt p hd.1).childCenter hd.2} : Set Plane) := by
    rw [← hinter]; exact ⟨hmem2, hseg⟩
  rw [← beamAt_base_eq_starCenter p hd.1] at hpt
  exact beam_base_ne_childCenter (beamAt p hd.1) hd.2 (mem_singleton_iff.mp hpt)

lemma beamAt_cone_inter (p : List (ℕ × ℕ)) {n m : ℕ} (hnm : n ≠ m) :
    (beamAt p n).cone ∩ (beamAt p m).cone = {starCenter p} := by
  cases p with
  | nil =>
    change (rootBeam n).cone ∩ (rootBeam m).cone = {0}
    exact rootBeam_cone_inter hnm
  | cons hd rest =>
    suffices h : ∀ (cur : Beam) (i : ℕ) (r : List (ℕ × ℕ)),
        (beamFollow cur i r n).cone ∩ (beamFollow cur i r m).cone =
          {(beamFollow cur i r 0).base} from
      h (rootBeam hd.1) hd.2 rest
    intro cur i r
    induction r generalizing cur i with
    | nil =>
      rw [beamFollow, beamFollow, beamFollow, Beam.childBeam_base]
      exact cur.childBeam_cone_inter i hnm
    | cons a r' ihr => exact ihr (cur.childBeam i a.1) a.2

lemma beamAt_segment_inter (p : List (ℕ × ℕ)) {n m : ℕ} (hnm : n ≠ m) :
    (beamAt p n).segment ∩ (beamAt p m).segment = {starCenter p} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨?_, ?_⟩)
  · intro x ⟨hx1, hx2⟩
    have := beamAt_cone_inter p hnm
    rw [← this]
    exact ⟨(beamAt p n).segment_subset_cone hx1, (beamAt p m).segment_subset_cone hx2⟩
  · rw [← beamAt_base_eq_starCenter p n]; exact (beamAt p n).base_mem_segment
  · rw [← beamAt_base_eq_starCenter p m]; exact (beamAt p m).base_mem_segment

private lemma starConeFollow_disjoint_of_incomparable :
    ∀ {p' q' : List (ℕ × ℕ)} (cur : Beam) (i : ℕ),
      ¬ p' <+: q' → ¬ q' <+: p' →
      Disjoint (starConeFollow cur i p') (starConeFollow cur i q')
  | [], _, _, _, hpq, _ => absurd (List.nil_prefix) hpq
  | _, [], _, _, _, hqp => absurd (List.nil_prefix) hqp
  | a :: p', b :: q', cur, i, hpq, hqp => by
    by_cases hab : a = b
    · subst hab
      have hpq' : ¬ p' <+: q' := fun h ↦ hpq (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
      have hqp' : ¬ q' <+: p' := fun h ↦ hqp (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
      exact starConeFollow_disjoint_of_incomparable (cur.childBeam i a.1) a.2 hpq' hqp'
    · have hsub1 : starConeFollow cur i (a :: p') ⊆
          ((cur.childBeam i a.1).childSector a.2).cone :=
        starConeFollow_subset_childSector (cur.childBeam i a.1) a.2 p'
      have hsub2 : starConeFollow cur i (b :: q') ⊆
          ((cur.childBeam i b.1).childSector b.2).cone :=
        starConeFollow_subset_childSector (cur.childBeam i b.1) b.2 q'
      refine Disjoint.mono hsub1 hsub2 ?_
      by_cases h1 : a.1 = b.1
      · have h2 : a.2 ≠ b.2 := fun h2 ↦ hab (Prod.ext h1 h2)
        rw [h1]
        exact (cur.childBeam i b.1).childSector_cone_disjoint h2
      · rw [disjoint_left]
        intro z hz1 hz2
        have hzc1 : z ∈ (cur.childBeam i a.1).cone :=
          (cur.childBeam i a.1).childSector_cone_subset_cone a.2 hz1
        have hzc2 : z ∈ (cur.childBeam i b.1).cone :=
          (cur.childBeam i b.1).childSector_cone_subset_cone b.2 hz2
        have hz_ctr : z = cur.childCenter i := by
          have hinter := cur.childBeam_cone_inter i h1
          exact mem_singleton_iff.mp (hinter ▸ ⟨hzc1, hzc2⟩)
        have hseg : cur.childCenter i ∈ (cur.childBeam i a.1).segment := by
          rw [← cur.childBeam_base i a.1]; exact (cur.childBeam i a.1).base_mem_segment
        have hinter2 := (cur.childBeam i a.1).childSector_cone_inter_segment a.2
        have hpt : cur.childCenter i ∈ ({(cur.childBeam i a.1).childCenter a.2} : Set Plane) := by
          rw [← hinter2]; exact ⟨hz_ctr ▸ hz1, hseg⟩
        have h_eq : cur.childCenter i = (cur.childBeam i a.1).childCenter a.2 :=
          mem_singleton_iff.mp hpt
        rw [← cur.childBeam_base i a.1] at h_eq
        exact beam_base_ne_childCenter (cur.childBeam i a.1) a.2 h_eq

lemma starCone_disjoint_of_incomparable {p q : List (ℕ × ℕ)} (hpq : ¬ p <+: q) (hqp : ¬ q <+: p) :
    Disjoint (starCone p) (starCone q) := by
  cases p with
  | nil => exact absurd (List.nil_prefix) hpq
  | cons a p' =>
    cases q with
    | nil => exact absurd (List.nil_prefix) hqp
    | cons b q' =>
      by_cases hab : a = b
      · subst hab
        have hpq' : ¬ p' <+: q' := fun h ↦ hpq (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        have hqp' : ¬ q' <+: p' := fun h ↦ hqp (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        exact starConeFollow_disjoint_of_incomparable (rootBeam a.1) a.2 hpq' hqp'
      · have hsub1 : starCone (a :: p') ⊆ ((rootBeam a.1).childSector a.2).cone :=
          starConeFollow_subset_childSector (rootBeam a.1) a.2 p'
        have hsub2 : starCone (b :: q') ⊆ ((rootBeam b.1).childSector b.2).cone :=
          starConeFollow_subset_childSector (rootBeam b.1) b.2 q'
        refine Disjoint.mono hsub1 hsub2 ?_
        by_cases h1 : a.1 = b.1
        · have h2 : a.2 ≠ b.2 := fun h2 ↦ hab (Prod.ext h1 h2)
          rw [h1]
          exact (rootBeam b.1).childSector_cone_disjoint h2
        · rw [disjoint_left]
          intro z hz1 hz2
          have hzc1 : z ∈ (rootBeam a.1).cone :=
            (rootBeam a.1).childSector_cone_subset_cone a.2 hz1
          have hzc2 : z ∈ (rootBeam b.1).cone :=
            (rootBeam b.1).childSector_cone_subset_cone b.2 hz2
          have hz_ctr : z = 0 :=
            mem_singleton_iff.mp (rootBeam_cone_inter h1 ▸ ⟨hzc1, hzc2⟩)
          have hseg : (0 : Plane) ∈ (rootBeam a.1).segment :=
            rootBeam_base a.1 ▸ (rootBeam a.1).base_mem_segment
          have hinter2 := (rootBeam a.1).childSector_cone_inter_segment a.2
          have hpt : (0 : Plane) ∈ ({(rootBeam a.1).childCenter a.2} : Set Plane) := by
            rw [← hinter2]; exact ⟨hz_ctr ▸ hz1, hseg⟩
          have h_eq : (0 : Plane) = (rootBeam a.1).childCenter a.2 := mem_singleton_iff.mp hpt
          rw [← rootBeam_base a.1] at h_eq
          exact beam_base_ne_childCenter (rootBeam a.1) a.2 h_eq

lemma starCone_inter_beamAt_segment_eq_singleton (p : List (ℕ × ℕ)) (n i : ℕ) :
    starCone (p ++ [(n, i)]) ∩ (beamAt p n).segment = {starCenter (p ++ [(n, i)])} := by
  rw [starCone_append_singleton, starCenter_append_singleton]
  exact (beamAt p n).childSector_cone_inter_segment i

lemma starCone_disjoint_beamAt_segment_of (p : List (ℕ × ℕ)) (n : ℕ) {hd : ℕ × ℕ}
    {tl : List (ℕ × ℕ)} (h : hd.1 ≠ n ∨ tl ≠ []) :
    Disjoint (starCone (p ++ hd :: tl)) (beamAt p n).segment := by
  rw [disjoint_left]
  intro z hz_cone hz_seg
  have heq : p ++ hd :: tl = (p ++ [hd]) ++ tl := by simp [List.append_assoc]
  have hz1 : z ∈ starCone (p ++ [hd]) := starCone_append_subset (p ++ [hd]) tl (heq ▸ hz_cone)
  by_cases h1 : hd.1 = n
  · have htl : tl ≠ [] := h.resolve_left (not_not.mpr h1)
    rcases List.exists_cons_of_ne_nil htl with ⟨a, tl', rfl⟩
    have hz_eq : z = starCenter (p ++ [hd]) := by
      have hinter := starCone_inter_beamAt_segment_eq_singleton p hd.1 hd.2
      have hhd_eq : hd = (hd.1, hd.2) := Prod.eta hd
      rw [← hhd_eq] at hinter
      exact mem_singleton_iff.mp (hinter ▸ ⟨hz1, h1 ▸ hz_seg⟩)
    rw [heq, hz_eq] at hz_cone
    exact starCenter_notMem_starCone_append (p ++ [hd]) a tl' hz_cone
  · rw [starCone_append_singleton] at hz1
    have hzc1 : z ∈ (beamAt p hd.1).cone :=
      (beamAt p hd.1).childSector_cone_subset_cone hd.2 hz1
    have hzc2 : z ∈ (beamAt p n).cone := (beamAt p n).segment_subset_cone hz_seg
    have hz_ctr : z = starCenter p :=
      mem_singleton_iff.mp (beamAt_cone_inter p h1 ▸ ⟨hzc1, hzc2⟩)
    rw [hz_ctr] at hz_cone
    exact starCenter_notMem_starCone_append p hd tl hz_cone

lemma beamAt_cone_disjoint_starCone_append (p : List (ℕ × ℕ)) {n : ℕ} {hd : ℕ × ℕ}
    {tl : List (ℕ × ℕ)} (hn : n ≠ hd.1) :
    Disjoint (beamAt p n).cone (starCone (p ++ hd :: tl)) := by
  rw [disjoint_left]
  intro z hz_cone hz_sc
  have heq : p ++ hd :: tl = (p ++ [hd]) ++ tl := by simp [List.append_assoc]
  have hz1 : z ∈ starCone (p ++ [hd]) := starCone_append_subset (p ++ [hd]) tl (heq ▸ hz_sc)
  rw [starCone_append_singleton] at hz1
  have hzc : z ∈ (beamAt p hd.1).cone := (beamAt p hd.1).childSector_cone_subset_cone hd.2 hz1
  have hz_ctr : z = starCenter p :=
    mem_singleton_iff.mp (beamAt_cone_inter p hn ▸ ⟨hz_cone, hzc⟩)
  rw [hz_ctr] at hz_sc
  exact starCenter_notMem_starCone_append p hd tl hz_sc

lemma starCenter_mem_beamAt_segment (p : List (ℕ × ℕ)) (n : ℕ) :
    starCenter p ∈ (beamAt p n).segment := by
  rw [← beamAt_base_eq_starCenter p n]
  exact (beamAt p n).base_mem_segment

lemma beamAt_segment_subset_starCone (p : List (ℕ × ℕ)) (n : ℕ) :
    (beamAt p n).segment ⊆ starCone p :=
  ((beamAt p n).segment_subset_cone).trans (beamAt_cone_subset_starCone p n)

lemma beamAt_cone_diam_le (p : List (ℕ × ℕ)) (n : ℕ) :
    Metric.diam (beamAt p n).cone ≤ 8 * (1 / 2 : ℝ) ^ (5 * p.length + coordSum p + n) := by
  have h1 := (beamAt p n).diam_cone_le
  have h2 := beamAt_len_le p n
  linarith

end RootBeamsAndAddressing

end Papers.arxiv_2502_02778
