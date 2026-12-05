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

public import PaperLib.AlgebraicTopology.SimplicialComplex.OrientedCohomology
public import Papers.arxiv_2510_23255.TopologistSineCurve

/-!
# Homeomorphism to the Closed Topologist's Sine Curve and Topological Consequences

Explicit homeomorphism between `topSineNIFS.limitSet` and `TauCeti.warsawClosedPart`, together
with connectedness, non-path-connectedness, local and global failure of local connectedness,
disconnectedness of shifted nerves $\mathcal{N}_{k, k+1}$ ($k \ge 1$), and non-injectivity of the
stage-$0$ map `topSineStageZeroMap` for `arXiv:2510.23255v2` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_23255.topSineZigzag_homeomorph_limitSet_topSineNIFS`: explicit
  homeomorphism `↥topSineZigzag ≃ₜ ↥topSineNIFS.limitSet`.
- `Papers.arxiv_2510_23255.topSineZigzag_homeomorph_warsawClosedPart`: explicit homeomorphism
  `↥topSineZigzag ≃ₜ ↥TauCeti.warsawClosedPart`.
- `Papers.arxiv_2510_23255.limitSet_topSineNIFS_homeomorph_warsawClosedPart`: explicit
  homeomorphism `↥topSineNIFS.limitSet ≃ₜ ↥TauCeti.warsawClosedPart` (`prop:TopSineCurve`).
- `Papers.arxiv_2510_23255.isConnected_limitSet_topSineNIFS`,
  `Papers.arxiv_2510_23255.not_pathConnectedSpace_limitSet_topSineNIFS`,
  `Papers.arxiv_2510_23255.not_locallyConnected_at_limitSet_topSineNIFS`,
  `Papers.arxiv_2510_23255.not_locallyConnectedSpace_limitSet_topSineNIFS`: connectedness,
  non-path-connectedness, and local/global failure of local connectedness (`prop:TopSineCurve`,
  `rem:ConnectedButNotPathConnected`).
- `Papers.arxiv_2510_23255.not_isConnectedComplex_nerveComplex_topSineNIFS`,
  `Papers.arxiv_2510_23255.not_injective_topSineStageZeroMap`: disconnectedness of
  $\mathcal{N}_{k, k+1}$ ($k \ge 1$) and non-injectivity of $g$.

## Source correspondence

- `arXivVer2.tex` (`arXiv:2510.23255v2`):
  - `\label{rem:ConnectedButNotPathConnected}` (Remark 1.6, `L315–317`).
  - `\label{prop:TopSineCurve}` (Proposition 4.10 & following remarks, `L1000–1263`).
-/

public section

namespace Papers.arxiv_2510_23255

open Filter Set Topology

/-! ### 1. Coordinate, power-of-3, and compactness helpers -/

private def mkSq' (x y : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ↥unitSquare2D :=
  ⟨!₂[x, y], mem_unitSquare2D_iff.mpr fun i ↦ by
    fin_cases i
    · exact hx
    · exact hy⟩

@[simp] private lemma mkSq'_coe_zero (x y : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ((mkSq' x y hx hy : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 0 = x := by rfl

@[simp] private lemma mkSq'_coe_one (x y : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ((mkSq' x y hx hy : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 1 = y := by rfl

private lemma sq_mem0 (z : ↥unitSquare2D) :
    (z : EuclideanSpace ℝ (Fin 2)) 0 ∈ Set.Icc (0 : ℝ) 1 :=
  mem_unitSquare2D_iff.mp z.2 0

private lemma sq_mem1 (z : ↥unitSquare2D) :
    (z : EuclideanSpace ℝ (Fin 2)) 1 ∈ Set.Icc (0 : ℝ) 1 :=
  mem_unitSquare2D_iff.mp z.2 1

private lemma sq_pt_ext' {z w : ↥unitSquare2D}
    (h0 : (z : EuclideanSpace ℝ (Fin 2)) 0 = (w : EuclideanSpace ℝ (Fin 2)) 0)
    (h1 : (z : EuclideanSpace ℝ (Fin 2)) 1 = (w : EuclideanSpace ℝ (Fin 2)) 1) : z = w := by
  apply Subtype.ext; ext i; fin_cases i <;> assumption

private lemma inv_three_pow_pos' (n : ℕ) : (0 : ℝ) < (3 : ℝ)⁻¹ ^ n := by positivity

private lemma inv_three_pow_succ' (n : ℕ) :
    (3 : ℝ)⁻¹ ^ (n + 1) = (3 : ℝ)⁻¹ ^ n / 3 := by rw [pow_succ]; ring

private lemma exists_mem_Ioc_inv_three' {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ n : ℕ, x ∈ Set.Ioc ((3 : ℝ)⁻¹ ^ (n + 1)) ((3 : ℝ)⁻¹ ^ n) := by
  classical
  have hpow0 : Tendsto (fun n : ℕ ↦ (3 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 3⁻¹) (by norm_num)
  have htend : Tendsto (fun n : ℕ ↦ (3 : ℝ)⁻¹ ^ (n + 1)) atTop (𝓝 0) := by
    simpa [pow_succ] using hpow0.mul_const (3 : ℝ)⁻¹
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hx.1)).exists
  have hex : ∃ n : ℕ, (3 : ℝ)⁻¹ ^ (n + 1) < x := ⟨N, hN⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases h : Nat.find hex with
  | zero => simpa using hx.2
  | succ k => have := Nat.find_min hex (by omega : k < Nat.find hex); linarith

private lemma ioc_inv_three_unique' {m n : ℕ} {x : ℝ}
    (hm : x ∈ Set.Ioc ((3 : ℝ)⁻¹ ^ (m + 1)) ((3 : ℝ)⁻¹ ^ m))
    (hn : x ∈ Set.Ioc ((3 : ℝ)⁻¹ ^ (n + 1)) ((3 : ℝ)⁻¹ ^ n)) : m = n := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (3 : ℝ)⁻¹ ^ n ≤ (3 : ℝ)⁻¹ ^ (m + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    linarith [hm.1, hn.2]
  · have : (3 : ℝ)⁻¹ ^ m ≤ (3 : ℝ)⁻¹ ^ (n + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    linarith [hn.1, hm.2]

private lemma topSineGammaX_bounds' (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (3 : ℝ)⁻¹ ^ (n + 1) ≤ topSineGammaX n t ∧ topSineGammaX n t ≤ (3 : ℝ)⁻¹ ^ n := by
  have hr := inv_three_pow_succ' n
  have hpos := inv_three_pow_pos' n
  rw [topSineGammaX_def]; split_ifs <;> constructor <;> nlinarith [ht.1, ht.2]

private lemma isCompact_topSineZigzag : IsCompact topSineZigzag := by
  have hcl : IsClosed cantorCylinder := by
    have heq : cantorCylinder =
        (fun z : ↥unitSquare2D ↦ (z : EuclideanSpace ℝ (Fin 2)) 0) ⁻¹' cantorSet := by
      ext z; simp
    rw [heq]
    exact isClosed_cantorSet.preimage ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
  rw [← image_topSineH_cantorCylinder]
  exact hcl.isCompact.image lipschitzWith_topSineH.continuous

private instance instCompactSpaceTopSineZigzag : CompactSpace ↥topSineZigzag :=
  isCompact_iff_compactSpace.mp isCompact_topSineZigzag

/-! ### 2. Homeomorphism `topSineZigzag ≃ₜ limitSet` via `scaleOneThirdSq` -/

private lemma continuous_scaleOneThirdSq : Continuous scaleOneThirdSq := by
  have hcont : Continuous fun z : ↥unitSquare2D ↦
      (1 / 3 : ℝ) • (z : EuclideanSpace ℝ (Fin 2)) :=
    continuous_subtype_val.const_smul (1 / 3 : ℝ)
  have hcoe : (fun z : ↥unitSquare2D ↦ (scaleOneThirdSq z : EuclideanSpace ℝ (Fin 2))) =
      fun z : ↥unitSquare2D ↦ (1 / 3 : ℝ) • (z : EuclideanSpace ℝ (Fin 2)) := by
    ext z i; fin_cases i <;> simp [PiLp.smul_apply, div_eq_inv_mul]
  exact Continuous.subtype_mk (by rwa [hcoe]) _

private lemma scaleOneThirdSq_injective : Function.Injective scaleOneThirdSq := by
  intro z w hzw
  have h0 := congrArg (fun u : ↥unitSquare2D ↦ (u : EuclideanSpace ℝ (Fin 2)) 0) hzw
  have h1 := congrArg (fun u : ↥unitSquare2D ↦ (u : EuclideanSpace ℝ (Fin 2)) 1) hzw
  simp only [scaleOneThirdSq_coe_zero, scaleOneThirdSq_coe_one] at h0 h1
  exact sq_pt_ext' (by linarith) (by linarith)

private noncomputable def zigzagToLimitSetEquiv : ↥topSineZigzag ≃ ↥topSineNIFS.limitSet :=
  Equiv.ofBijective
    (fun z ↦ ⟨scaleOneThirdSq z.1, limitSet_topSineNIFS_eq ▸ Set.mem_image_of_mem _ z.2⟩)
    ⟨fun _ _ h ↦ Subtype.ext (scaleOneThirdSq_injective (congrArg Subtype.val h)),
     fun w ↦ by
       have hw : w.1 ∈ scaleOneThirdSq '' topSineZigzag := by
         rw [← limitSet_topSineNIFS_eq]; exact w.2
       rcases hw with ⟨z, hz, hzw⟩
       exact ⟨⟨z, hz⟩, Subtype.ext hzw⟩⟩

/-- Explicit homeomorphism $T \simeq_t J$ induced by scaling `scaleOneThirdSq`. -/
noncomputable def topSineZigzag_homeomorph_limitSet_topSineNIFS :
    ↥topSineZigzag ≃ₜ ↥topSineNIFS.limitSet :=
  Continuous.homeoOfEquivCompactToT2 (f := zigzagToLimitSetEquiv)
    (continuous_scaleOneThirdSq.comp continuous_subtype_val |>.subtype_mk _)

@[simp] theorem coe_topSineZigzag_homeomorph_limitSet_topSineNIFS (z : ↥topSineZigzag) :
    ((topSineZigzag_homeomorph_limitSet_topSineNIFS z : ↥topSineNIFS.limitSet) :
      ↥unitSquare2D) = scaleOneThirdSq (z : ↥unitSquare2D) := by rfl

/-! ### 3. Reparametrization `s` and homeomorphism `topSineZigzag ≃ₜ warsawClosedPart` -/

private noncomputable def topSineAnglePiece (n : ℕ) (x : ℝ) : ℝ :=
  if n = 0 then (13 - 9 * x) / 4
  else (n : ℝ) + 3 - (3 : ℝ) ^ (n + 1) * x / 2

private noncomputable def topSineScaleDenom (x : ℝ) : ℝ :=
  @dite _ (∃ n : ℕ, x ∈ Set.Ioc ((3 : ℝ)⁻¹ ^ (n + 1)) ((3 : ℝ)⁻¹ ^ n)) (Classical.dec _)
    (fun hx ↦ topSineAnglePiece (@Nat.find _ (fun _ ↦ Classical.dec _) hx) x) (fun _ ↦ 0)

private noncomputable def topSineScale (x : ℝ) : ℝ :=
  if 0 < x then 1 / topSineScaleDenom x else 0

private lemma topSineScale_zero : topSineScale 0 = 0 := by simp [topSineScale]

private lemma topSineAnglePiece_at_left (n : ℕ) :
    topSineAnglePiece n ((3 : ℝ)⁻¹ ^ (n + 1)) = (n : ℝ) + 5 / 2 := by
  have hpow : (3 : ℝ) ^ (n + 1) * (3 : ℝ)⁻¹ ^ (n + 1) = 1 := by
    rw [inv_pow, mul_inv_cancel₀ (by positivity)]
  dsimp only [topSineAnglePiece]; split_ifs with hn
  · subst hn; norm_num
  · rw [hpow]; ring

private lemma topSineAnglePiece_at_right {n : ℕ} (hn : n ≠ 0) :
    topSineAnglePiece n ((3 : ℝ)⁻¹ ^ n) = (n : ℝ) + 3 / 2 := by
  have hpow : (3 : ℝ) ^ (n + 1) * (3 : ℝ)⁻¹ ^ n = 3 := by
    rw [pow_succ', inv_pow, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  simp only [topSineAnglePiece, hn, ↓reduceIte, hpow]; ring

private lemma topSineScaleDenom_of_mem_Icc {n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc ((3 : ℝ)⁻¹ ^ (n + 1)) ((3 : ℝ)⁻¹ ^ n)) :
    topSineScaleDenom x = topSineAnglePiece n x := by
  have ofIoc : ∀ {m : ℕ} {y : ℝ}, y ∈ Set.Ioc ((3 : ℝ)⁻¹ ^ (m + 1)) ((3 : ℝ)⁻¹ ^ m) →
      topSineScaleDenom y = topSineAnglePiece m y := fun {m y} hy ↦ by
    dsimp only [topSineScaleDenom]
    split_ifs with hex
    · rw [ioc_inv_three_unique' (@Nat.find_spec _ (fun _ ↦ Classical.dec _) hex) hy]
    · exact False.elim (hex ⟨m, hy⟩)
  rcases eq_or_lt_of_le hx.1 with rfl | hlt
  · have hx' : (3 : ℝ)⁻¹ ^ (n + 1) ∈ Set.Ioc ((3 : ℝ)⁻¹ ^ (n + 2)) ((3 : ℝ)⁻¹ ^ (n + 1)) :=
      ⟨by rw [inv_three_pow_succ' (n + 1)]; linarith [inv_three_pow_pos' (n + 1)], le_rfl⟩
    rw [ofIoc hx', topSineAnglePiece_at_right (Nat.succ_ne_zero n), topSineAnglePiece_at_left]
    push_cast; ring
  · exact ofIoc ⟨hlt, hx.2⟩

private lemma one_le_topSineAnglePiece {n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc ((3 : ℝ)⁻¹ ^ (n + 1)) ((3 : ℝ)⁻¹ ^ n)) :
    1 ≤ topSineAnglePiece n x := by
  dsimp only [topSineAnglePiece]; split_ifs with hn
  · subst hn
    have hx1 : x ≤ 1 := by simpa using hx.2
    linarith
  · have hmul : (3 : ℝ) ^ (n + 1) * x ≤ 3 :=
      (mul_le_mul_of_nonneg_left hx.2 (by positivity)).trans_eq
        (by rw [pow_succ', inv_pow, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one])
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    linarith

private lemma topSineScale_of_mem_Icc {n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc ((3 : ℝ)⁻¹ ^ (n + 1)) ((3 : ℝ)⁻¹ ^ n)) :
    topSineScale x = 1 / topSineAnglePiece n x := by
  rw [topSineScale, ite_eq_left_iff.mpr (fun h ↦
      False.elim (h ((inv_three_pow_pos' (n + 1)).trans_le hx.1))),
    topSineScaleDenom_of_mem_Icc hx]

private lemma topSineScale_one : topSineScale 1 = 1 := by
  rw [topSineScale_of_mem_Icc (n := 0) (by norm_num)]
  norm_num [topSineAnglePiece]

private lemma topSineScale_one_third : topSineScale (1 / 3) = 2 / 5 := by
  rw [topSineScale_of_mem_Icc (n := 1) (by norm_num)]
  norm_num [topSineAnglePiece]

private lemma topSineScale_mem_Ioc {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    topSineScale x ∈ Set.Ioc (0 : ℝ) 1 := by
  rcases exists_mem_Ioc_inv_three' hx with ⟨n, hn⟩
  have hIcc : x ∈ Set.Icc ((3 : ℝ)⁻¹ ^ (n + 1)) ((3 : ℝ)⁻¹ ^ n) := ⟨hn.1.le, hn.2⟩
  rw [topSineScale_of_mem_Icc hIcc]
  have hge := one_le_topSineAnglePiece hIcc
  exact ⟨one_div_pos.mpr (by linarith), (div_le_one (by linarith)).mpr hge⟩

private lemma two_fifths_le_topSineScale {x : ℝ} (hx1 : 1 / 3 ≤ x) (hx2 : x ≤ 1) :
    2 / 5 ≤ topSineScale x := by
  rw [topSineScale_of_mem_Icc (n := 0) ⟨by norm_num; linarith, by norm_num; linarith⟩]
  simp only [topSineAnglePiece, ↓reduceIte]
  rw [show (2 / 5 : ℝ) = 1 / (5 / 2) by norm_num]
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

private lemma continuous_topSineAnglePiece (n : ℕ) : Continuous (topSineAnglePiece n) := by
  change Continuous fun x ↦ if n = 0 then (13 - 9 * x) / 4
    else (n : ℝ) + 3 - (3 : ℝ) ^ (n + 1) * x / 2
  split_ifs <;> fun_prop

private lemma continuousWithinAt_topSineScale_zero :
    ContinuousWithinAt topSineScale (Set.Icc (0 : ℝ) 1) 0 := by
  rw [ContinuousWithinAt, topSineScale_zero, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨(3 : ℝ)⁻¹ ^ (N + 1), inv_three_pow_pos' (N + 1), fun y hy hdist ↦ ?_⟩
  rcases eq_or_lt_of_le hy.1 with rfl | hypos
  · simpa [topSineScale_zero]
  · rcases exists_mem_Ioc_inv_three' ⟨hypos, hy.2⟩ with ⟨n, hn⟩
    have hy_lt : y < (3 : ℝ)⁻¹ ^ (N + 1) := by simpa [Real.dist_eq, abs_of_pos hypos] using hdist
    have hN_le : N + 1 ≤ n := by
      by_contra hlt; push Not at hlt
      have : (3 : ℝ)⁻¹ ^ (N + 1) ≤ (3 : ℝ)⁻¹ ^ (n + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      linarith [hn.1]
    have hIcc : y ∈ Set.Icc ((3 : ℝ)⁻¹ ^ (n + 1)) ((3 : ℝ)⁻¹ ^ n) := ⟨hn.1.le, hn.2⟩
    have hge_N : (N : ℝ) + 1 < topSineAnglePiece n y := by
      have hmul : (3 : ℝ) ^ (n + 1) * y ≤ 3 :=
        (mul_le_mul_of_nonneg_left hn.2 (by positivity)).trans_eq
          (by rw [pow_succ', inv_pow, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one])
      have hcast : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hN_le
      simp only [topSineAnglePiece, show n ≠ 0 by omega, ↓reduceIte]; linarith
    have hval := topSineScale_of_mem_Icc hIcc
    have hpos_val : 0 < topSineScale y := by rw [hval]; exact one_div_pos.mpr (by linarith)
    have hlt_eps : topSineScale y < ε :=
      hval ▸ lt_trans (one_div_lt_one_div_of_lt (by positivity) hge_N) hN
    simpa [Real.dist_eq, abs_of_pos hpos_val]

private lemma continuousOn_topSineScale : ContinuousOn topSineScale (Set.Icc (0 : ℝ) 1) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hxpos
  · exact continuousWithinAt_topSineScale_zero
  · rcases exists_mem_Ioc_inv_three' ⟨hxpos, hx.2⟩ with ⟨n, hn⟩
    have hcontOn : ∀ m : ℕ, ContinuousOn topSineScale
        (Set.Icc ((3 : ℝ)⁻¹ ^ (m + 1)) ((3 : ℝ)⁻¹ ^ m)) := fun m ↦
      ((continuousOn_const (c := (1 : ℝ))).div (continuous_topSineAnglePiece m).continuousOn
        fun y hy ↦ by linarith [one_le_topSineAnglePiece hy]).congr
        fun y hy ↦ topSineScale_of_mem_Icc hy
    rcases lt_or_eq_of_le hn.2 with hlt | rfl
    · exact ((hcontOn n).continuousWithinAt ⟨hn.1.le, hn.2⟩).continuousAt
        (Icc_mem_nhds hn.1 hlt) |>.continuousWithinAt
    · cases n with
      | zero =>
        refine ((hcontOn 0) 1 ⟨by norm_num, by norm_num⟩).mono_of_mem_nhdsWithin ?_
        exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
          ⟨Set.Ioi ((3 : ℝ)⁻¹ ^ 1), isOpen_Ioi.mem_nhds (by norm_num),
            fun y hy ↦ ⟨hy.1.le, hy.2.2⟩⟩
      | succ m =>
        have hU := (hcontOn (m + 1)).union_of_isClosed (hcontOn m) isClosed_Icc isClosed_Icc
        have hpow_le : (3 : ℝ)⁻¹ ^ (m + 1) ≤ (3 : ℝ)⁻¹ ^ m :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        have hpow_le' : (3 : ℝ)⁻¹ ^ (m + 2) ≤ (3 : ℝ)⁻¹ ^ (m + 1) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        have hcov : Set.Icc ((3 : ℝ)⁻¹ ^ (m + 2)) ((3 : ℝ)⁻¹ ^ (m + 1)) ∪
            Set.Icc ((3 : ℝ)⁻¹ ^ (m + 1)) ((3 : ℝ)⁻¹ ^ m) =
            Set.Icc ((3 : ℝ)⁻¹ ^ (m + 2)) ((3 : ℝ)⁻¹ ^ m) := by
          ext y; simp only [Set.mem_union, Set.mem_Icc]
          exact ⟨fun h ↦ h.elim (fun a ↦ ⟨a.1, a.2.trans hpow_le⟩)
              (fun b ↦ ⟨hpow_le'.trans b.1, b.2⟩),
            fun ⟨a, b⟩ ↦ (le_total y ((3 : ℝ)⁻¹ ^ (m + 1))).imp (fun h ↦ ⟨a, h⟩) (fun h ↦ ⟨h, b⟩)⟩
        have hnhds : Set.Icc ((3 : ℝ)⁻¹ ^ (m + 2)) ((3 : ℝ)⁻¹ ^ m) ∈ 𝓝 ((3 : ℝ)⁻¹ ^ (m + 1)) :=
          Icc_mem_nhds (by rw [inv_three_pow_succ' (m + 1)]; linarith [inv_three_pow_pos' (m + 1)])
            (by rw [inv_three_pow_succ' m]; linarith [inv_three_pow_pos' m])
        have hU' : ContinuousOn topSineScale (Set.Icc ((3 : ℝ)⁻¹ ^ (m + 2)) ((3 : ℝ)⁻¹ ^ m)) := by
          simpa only [show m + 1 + 1 = m + 2 from rfl, hcov] using hU
        exact (hU' ((3 : ℝ)⁻¹ ^ (m + 1)) (mem_of_mem_nhds hnhds)
          |>.continuousAt hnhds).continuousWithinAt

private lemma strictAntiOn_topSineAnglePiece (n : ℕ) :
    StrictAntiOn (topSineAnglePiece n) (Set.Icc ((3 : ℝ)⁻¹ ^ (n + 1)) ((3 : ℝ)⁻¹ ^ n)) := by
  intro x _ y _ hxy; dsimp only [topSineAnglePiece]; split_ifs
  · linarith
  · have hpos : (0 : ℝ) < (3 : ℝ) ^ (n + 1) := by positivity
    nlinarith

private lemma strictMonoOn_topSineScale : StrictMonoOn topSineScale (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx.1 with rfl | hxpos
  · rw [topSineScale_zero]; exact (topSineScale_mem_Ioc ⟨hxy, hy.2⟩).1
  · rcases exists_mem_Ioc_inv_three' ⟨hxpos, hx.2⟩ with ⟨nx, hnx⟩
    rcases exists_mem_Ioc_inv_three' ⟨hxpos.trans hxy, hy.2⟩ with ⟨ny, hny⟩
    have hIcc_x : x ∈ Set.Icc ((3 : ℝ)⁻¹ ^ (nx + 1)) ((3 : ℝ)⁻¹ ^ nx) := ⟨hnx.1.le, hnx.2⟩
    have hIcc_y : y ∈ Set.Icc ((3 : ℝ)⁻¹ ^ (ny + 1)) ((3 : ℝ)⁻¹ ^ ny) := ⟨hny.1.le, hny.2⟩
    rw [topSineScale_of_mem_Icc hIcc_x, topSineScale_of_mem_Icc hIcc_y]
    have hny_le_nx : ny ≤ nx := by
      by_contra hlt; push Not at hlt
      have : (3 : ℝ)⁻¹ ^ ny ≤ (3 : ℝ)⁻¹ ^ (nx + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      linarith [hnx.1, hny.2]
    have hden_lt : topSineAnglePiece ny y < topSineAnglePiece nx x := by
      rcases eq_or_lt_of_le hny_le_nx with rfl | hlt
      · exact strictAntiOn_topSineAnglePiece ny hIcc_x hIcc_y hxy
      · have h1 : topSineAnglePiece ny y < topSineAnglePiece ny ((3 : ℝ)⁻¹ ^ (ny + 1)) :=
          strictAntiOn_topSineAnglePiece ny
            ⟨le_rfl, pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)⟩ hIcc_y hny.1
        have h2 : topSineAnglePiece nx ((3 : ℝ)⁻¹ ^ nx) ≤ topSineAnglePiece nx x :=
          (strictAntiOn_topSineAnglePiece nx).antitoneOn hIcc_x
            ⟨pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega), le_rfl⟩ hnx.2
        rw [topSineAnglePiece_at_left] at h1
        rw [topSineAnglePiece_at_right (by omega)] at h2
        have hcast : (ny : ℝ) + 1 ≤ (nx : ℝ) := by exact_mod_cast hlt
        linarith
    exact one_div_lt_one_div_of_lt (by linarith [one_le_topSineAnglePiece hIcc_y]) hden_lt

private lemma surjOn_topSineScale :
    Set.SurjOn topSineScale (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) := by
  intro u hu
  have hiv := intermediate_value_Icc zero_le_one continuousOn_topSineScale
  rw [topSineScale_zero, topSineScale_one] at hiv
  exact hiv hu

private lemma sin_pi_div_topSineScale_of_topSineGammaX {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Real.sin (Real.pi / topSineScale (topSineGammaX n t)) = -Real.cos (Real.pi * t) := by
  have hb := topSineGammaX_bounds' n ht
  rw [topSineScale_of_mem_Icc hb, one_div, div_inv_eq_mul]
  dsimp only [topSineAnglePiece]
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)), topSineGammaX_def]
  have hpow0 : (3 : ℝ) ^ (n + 1) * (3 : ℝ)⁻¹ ^ n = 3 := by
    rw [pow_succ', inv_pow, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have hpow1 : (3 : ℝ) ^ (n + 1) * (3 : ℝ)⁻¹ ^ (n + 1) = 1 := by
    rw [inv_pow, mul_inv_cancel₀ (by positivity)]
  split_ifs with hev
  · obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hev
    have hmul : (3 : ℝ) ^ (n + 1) * ((1 - t) * (3 : ℝ)⁻¹ ^ n + t * (3 : ℝ)⁻¹ ^ (n + 1)) =
        3 - 2 * t := by linear_combination (1 - t) * hpow0 + t * hpow1
    have harg : Real.pi * ((n : ℝ) + 3 - (3 - 2 * t) / 2) =
        ((Real.pi * t + Real.pi / 2) + Real.pi) + (k : ℝ) * (2 * Real.pi) := by
      have : (n : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hk
      rw [this]; ring
    rw [hmul, harg, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_add_pi_div_two]
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n + 1 = 2 * k := ⟨(n + 1) / 2, by omega⟩
    have hmul : (3 : ℝ) ^ (n + 1) * (t * (3 : ℝ)⁻¹ ^ n + (1 - t) * (3 : ℝ)⁻¹ ^ (n + 1)) =
        1 + 2 * t := by linear_combination t * hpow0 + (1 - t) * hpow1
    have harg : Real.pi * ((n : ℝ) + 3 - (1 + 2 * t) / 2) =
        ((Real.pi / 2 - Real.pi * t) + Real.pi) + (k : ℝ) * (2 * Real.pi) := by
      have : (n : ℝ) + 1 = 2 * (k : ℝ) := by exact_mod_cast hk
      linear_combination Real.pi * this
    rw [hmul, harg, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two_sub]

private lemma topSineZigzag_coe_one_of_coe_zero_eq_one_third {z : ↥unitSquare2D}
    (hz : z ∈ topSineZigzag) (hx : (z : EuclideanSpace ℝ (Fin 2)) 0 = 1 / 3) :
    (z : EuclideanSpace ℝ (Fin 2)) 1 = 1 := by
  simp only [mem_topSineZigzag_iff, mem_topSineSegment_iff] at hz
  rcases hz with hz0 | ⟨n, ⟨t, ht⟩, rfl⟩
  · linarith
  · simp only [topSineGamma_coe_zero, topSineGamma_coe_one] at hx ⊢
    rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hngt
    · have : n = 0 := by omega
      subst this; rw [topSineGammaX_def] at hx; norm_num at hx; linarith
    · rw [topSineGammaX_def] at hx; norm_num at hx; linarith
    · have hle : (3 : ℝ)⁻¹ ^ n ≤ (3 : ℝ)⁻¹ ^ 2 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      norm_num at hle
      linarith [(topSineGammaX_bounds' n ht).2]

private lemma topSineZigzag_eq_of_fst_eq_of_pos {z₁ z₂ : ↥unitSquare2D}
    (hz₁ : z₁ ∈ topSineZigzag) (hz₂ : z₂ ∈ topSineZigzag)
    (hx : (z₁ : EuclideanSpace ℝ (Fin 2)) 0 = (z₂ : EuclideanSpace ℝ (Fin 2)) 0)
    (hpos : 0 < (z₁ : EuclideanSpace ℝ (Fin 2)) 0) : z₁ = z₂ := by
  simp only [mem_topSineZigzag_iff, mem_topSineSegment_iff] at hz₁ hz₂
  rcases hz₁ with h0 | ⟨n₁, ⟨t₁, ht₁⟩, rfl⟩; · linarith
  rcases hz₂ with h0 | ⟨n₂, ⟨t₂, ht₂⟩, rfl⟩; · linarith
  simp only [topSineGamma_coe_zero] at hx hpos
  have hsolve : ∀ {n : ℕ} {a b : ℝ}, topSineGammaX n a = topSineGammaX n b → a = b := by
    intro n a b h
    have hr : (3 : ℝ)⁻¹ ^ n - (3 : ℝ)⁻¹ ^ (n + 1) ≠ 0 := by
      rw [inv_three_pow_succ' n]; linarith [inv_three_pow_pos' n]
    rw [topSineGammaX_def, topSineGammaX_def] at h
    split_ifs at h
    · exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -h)).resolve_right hr)
    · exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h)).resolve_right hr)
  have hbd : ∀ {m : ℕ} {a b : ℝ}, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      topSineGammaX m a = topSineGammaX (m + 1) b → a = b := fun {m a b} ha hb h ↦ by
    have hm1 : topSineGammaX m a = (3 : ℝ)⁻¹ ^ (m + 1) :=
      le_antisymm (h ▸ (topSineGammaX_bounds' (m + 1) hb).2) (topSineGammaX_bounds' m ha).1
    have h1 : (3 : ℝ)⁻¹ ^ m - (3 : ℝ)⁻¹ ^ (m + 1) ≠ 0 := by
      rw [inv_three_pow_succ' m]; linarith [inv_three_pow_pos' m]
    have h2 : (3 : ℝ)⁻¹ ^ (m + 1) - (3 : ℝ)⁻¹ ^ (m + 2) ≠ 0 := by
      rw [inv_three_pow_succ' (m + 1)]; linarith [inv_three_pow_pos' (m + 1)]
    have hm2 : topSineGammaX (m + 1) b = (3 : ℝ)⁻¹ ^ (m + 1) := h ▸ hm1
    rw [topSineGammaX_def] at hm1 hm2
    split_ifs at hm1 hm2
    · omega
    · have ha' := (mul_eq_zero.mp (by linear_combination -hm1 : (a - 1) * _ = 0)).resolve_right h1
      have hb' := (mul_eq_zero.mp (by linear_combination hm2 : (b - 1) * _ = 0)).resolve_right h2
      linarith
    · have ha' := (mul_eq_zero.mp (by linear_combination hm1 : a * _ = 0)).resolve_right h1
      have hb' := (mul_eq_zero.mp (by linear_combination -hm2 : b * _ = 0)).resolve_right h2
      linarith
    · omega
  have ht_eq : t₁ = t₂ := by
    rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
    · by_cases hstep : n₂ = n₁ + 1
      · subst hstep; exact hbd ht₁ ht₂ hx
      · exfalso
        have : (3 : ℝ)⁻¹ ^ n₂ < (3 : ℝ)⁻¹ ^ (n₁ + 1) :=
          (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega : n₁ + 2 ≤ n₂)).trans_lt
            (by rw [inv_three_pow_succ' (n₁ + 1)]; linarith [inv_three_pow_pos' (n₁ + 1)])
        linarith [(topSineGammaX_bounds' n₁ ht₁).1, (topSineGammaX_bounds' n₂ ht₂).2]
    · exact hsolve hx
    · by_cases hstep : n₁ = n₂ + 1
      · subst hstep; exact (hbd ht₂ ht₁ hx.symm).symm
      · exfalso
        have : (3 : ℝ)⁻¹ ^ n₁ < (3 : ℝ)⁻¹ ^ (n₂ + 1) :=
          (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega : n₂ + 2 ≤ n₁)).trans_lt
            (by rw [inv_three_pow_succ' (n₂ + 1)]; linarith [inv_three_pow_pos' (n₂ + 1)])
        linarith [(topSineGammaX_bounds' n₂ ht₂).1, (topSineGammaX_bounds' n₁ ht₁).2]
  apply sq_pt_ext'
  · simpa using hx
  · simpa using ht_eq

private noncomputable def topSineZigzagToProd (z : ↥topSineZigzag) : ℝ × ℝ :=
  let x := ((z : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 0
  let t := ((z : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 1
  (topSineScale x,
    if x ≤ 1 / 3 then -Real.cos (Real.pi * t) else Real.sin (Real.pi / topSineScale x))

private lemma sin_pi_div_topSineScale_one_third :
    Real.sin (Real.pi / topSineScale (1 / 3)) = 1 := by
  rw [topSineScale_one_third,
    show Real.pi / (2 / 5 : ℝ) = Real.pi / 2 + (1 : ℕ) * (2 * Real.pi) by ring,
    Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]

private lemma topSineZigzagToProd_mem_closedPart (z : ↥topSineZigzag) :
    topSineZigzagToProd z ∈ TauCeti.warsawSineCurve ∪ TauCeti.warsawLimitSegment := by
  let x := ((z : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 0
  let t := ((z : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 1
  have hxIcc := sq_mem0 z.1
  rcases eq_or_lt_of_le hxIcc.1 with hx0 | hxpos
  · right
    have hle : x ≤ 1 / 3 := by linarith
    refine ⟨by simp [topSineZigzagToProd, ← hx0, topSineScale_zero], ?_⟩
    change (if x ≤ 1 / 3 then -Real.cos (Real.pi * t)
      else Real.sin (Real.pi / topSineScale x)) ∈ Set.Icc (-1 : ℝ) 1
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle))]
    exact ⟨by linarith [Real.cos_le_one (Real.pi * t)],
      by linarith [Real.neg_one_le_cos (Real.pi * t)]⟩
  · left
    refine ⟨by simpa [topSineZigzagToProd] using topSineScale_mem_Ioc ⟨hxpos, hxIcc.2⟩, ?_⟩
    dsimp only [topSineZigzagToProd]
    split_ifs with hle
    · have hz := z.2
      simp only [mem_topSineZigzag_iff, mem_topSineSegment_iff] at hz
      rcases hz with hz0 | ⟨n, ⟨u, hu⟩, huz⟩
      · exact False.elim (hxpos.ne' hz0)
      · have hxu : x = topSineGammaX n u := by
          have h0 := congrArg (fun w : ↥unitSquare2D ↦ (w : EuclideanSpace ℝ (Fin 2)) 0) huz
          simpa [x] using h0.symm
        have htu : t = u := by
          have h1 := congrArg (fun w : ↥unitSquare2D ↦ (w : EuclideanSpace ℝ (Fin 2)) 1) huz
          simpa [t] using h1.symm
        change -Real.cos (Real.pi * t) = Real.sin (Real.pi / topSineScale x)
        by_cases hn0 : n = 0
        · subst hn0
          have hx13 : x = 1 / 3 := by
            have := (topSineGammaX_bounds' 0 hu).1; norm_num at this; linarith
          have ht1 : t = 1 := topSineZigzag_coe_one_of_coe_zero_eq_one_third z.2 hx13
          rw [hx13, ht1, mul_one, Real.cos_pi, sin_pi_div_topSineScale_one_third]; norm_num
        · rw [hxu, htu, sin_pi_div_topSineScale_of_topSineGammaX (Nat.pos_of_ne_zero hn0) hu]
    · rfl

private noncomputable def topSineZigzagToWarsawFun (z : ↥topSineZigzag) :
    ↥TauCeti.warsawClosedPart :=
  ⟨⟨topSineZigzagToProd z, Or.inl (topSineZigzagToProd_mem_closedPart z)⟩,
    topSineZigzagToProd_mem_closedPart z⟩

private lemma continuous_topSineZigzagToWarsawFun : Continuous topSineZigzagToWarsawFun := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  let c0 : ↥topSineZigzag → ℝ := fun z ↦ ((z : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 0
  let c1 : ↥topSineZigzag → ℝ := fun z ↦ ((z : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 1
  have hc0 : Continuous c0 :=
    ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).comp continuous_subtype_val
  have hc1 : Continuous c1 :=
    ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).comp continuous_subtype_val
  let A : Set ↥topSineZigzag := {z | c0 z ≤ 1 / 3}
  let B : Set ↥topSineZigzag := {z | 1 / 3 ≤ c0 z}
  have hAB : A ∪ B = Set.univ := by
    ext z; simp only [Set.mem_union, Set.mem_ofPred, Set.mem_univ, iff_true, A, B]
    exact le_total _ _
  have hscale : Continuous (fun z : ↥topSineZigzag ↦ topSineScale (c0 z)) :=
    continuousOn_topSineScale.comp_continuous hc0 fun z ↦ sq_mem0 z.1
  have hOnA : ContinuousOn topSineZigzagToProd A :=
    (hscale.prodMk (Real.continuous_cos.comp (continuous_const.mul hc1)).neg).continuousOn.congr
      fun z hz ↦ by
        have hzc : c0 z ≤ 1 / 3 := hz
        dsimp only [topSineZigzagToProd]
        change (topSineScale (c0 z), if c0 z ≤ 1 / 3 then -Real.cos (Real.pi * c1 z) else _) =
          (topSineScale (c0 z), -Real.cos (Real.pi * c1 z))
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hzc)]
  have hOnB : ContinuousOn topSineZigzagToProd B := by
    have hsin : ContinuousOn (fun z : ↥topSineZigzag ↦
        (topSineScale (c0 z), Real.sin (Real.pi / topSineScale (c0 z)))) B :=
      hscale.continuousOn.prodMk (Real.continuous_sin.comp_continuousOn
        (continuousOn_const.div hscale.continuousOn fun z hz ↦ by
          linarith [two_fifths_le_topSineScale hz (sq_mem0 z.1).2]))
    refine hsin.congr fun z hz ↦ ?_
    dsimp only [topSineZigzagToProd]
    change (topSineScale (c0 z), if c0 z ≤ 1 / 3 then -Real.cos (Real.pi * c1 z)
      else Real.sin (Real.pi / topSineScale (c0 z))) =
      (topSineScale (c0 z), Real.sin (Real.pi / topSineScale (c0 z)))
    split_ifs with hle
    · have hx13 : c0 z = 1 / 3 := le_antisymm hle hz
      have ht1 : c1 z = 1 := topSineZigzag_coe_one_of_coe_zero_eq_one_third z.2 hx13
      rw [hx13, ht1, mul_one, Real.cos_pi, sin_pi_div_topSineScale_one_third]; norm_num
    · rfl
  rw [← continuousOn_univ, ← hAB]
  exact hOnA.union_of_isClosed hOnB (isClosed_Iic.preimage hc0) (isClosed_Ici.preimage hc0)

private lemma bijective_topSineZigzagToWarsawFun :
    Function.Bijective topSineZigzagToWarsawFun := by
  constructor
  · intro z₁ z₂ hzw
    have hprod : topSineZigzagToProd z₁ = topSineZigzagToProd z₂ :=
      congrArg (fun w : ↥TauCeti.warsawClosedPart ↦ w.1.1) hzw
    have hx_eq : ((z₁ : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 0 =
        ((z₂ : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 0 :=
      strictMonoOn_topSineScale.injOn (sq_mem0 z₁.1) (sq_mem0 z₂.1) (congrArg Prod.fst hprod)
    rcases eq_or_lt_of_le (sq_mem0 z₁.1).1 with hx0 | hxpos
    · have hsnd := congrArg Prod.snd hprod
      have hle1 : ((z₁ : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 0 ≤ 1 / 3 := by linarith
      have hle2 : ((z₂ : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 0 ≤ 1 / 3 := by linarith
      dsimp only [topSineZigzagToProd] at hsnd
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle1)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle2))] at hsnd
      have hmul := Real.injOn_cos
        ⟨mul_nonneg Real.pi_pos.le (sq_mem1 z₁.1).1,
          mul_le_of_le_one_right Real.pi_pos.le (sq_mem1 z₁.1).2⟩
        ⟨mul_nonneg Real.pi_pos.le (sq_mem1 z₂.1).1,
          mul_le_of_le_one_right Real.pi_pos.le (sq_mem1 z₂.1).2⟩
        (by linarith : Real.cos (Real.pi * _) = Real.cos (Real.pi * _))
      exact Subtype.ext (sq_pt_ext' hx_eq (mul_left_cancel₀ Real.pi_ne_zero hmul))
    · exact Subtype.ext (topSineZigzag_eq_of_fst_eq_of_pos z₁.2 z₂.2 hx_eq hxpos)
  · intro w
    rcases w.2 with ⟨⟨hu0, hu1⟩, hv⟩ | ⟨hu0, hv⟩
    · rcases surjOn_topSineScale ⟨hu0.le, hu1⟩ with ⟨x, hxIcc, hxs⟩
      have hxpos : 0 < x := lt_of_le_of_ne hxIcc.1 fun h ↦ by
        rw [← h, topSineScale_zero] at hxs; linarith
      rcases exists_mem_Ioc_inv_three' ⟨hxpos, hxIcc.2⟩ with ⟨n, hn⟩
      have hpos_den : 0 < 2 * (3 : ℝ)⁻¹ ^ (n + 1) := by positivity
      have hlen : (3 : ℝ)⁻¹ ^ n - (3 : ℝ)⁻¹ ^ (n + 1) = 2 * (3 : ℝ)⁻¹ ^ (n + 1) := by
        rw [inv_three_pow_succ' n]; ring
      let t : ℝ := if n % 2 = 0 then ((3 : ℝ)⁻¹ ^ n - x) / (2 * (3 : ℝ)⁻¹ ^ (n + 1))
        else (x - (3 : ℝ)⁻¹ ^ (n + 1)) / (2 * (3 : ℝ)⁻¹ ^ (n + 1))
      have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp only [t]; split_ifs
        · exact ⟨div_nonneg (by linarith [hn.2]) hpos_den.le,
            (div_le_one hpos_den).mpr (by linarith [hn.1])⟩
        · exact ⟨div_nonneg (by linarith [hn.1]) hpos_den.le,
            (div_le_one hpos_den).mpr (by linarith [hn.2])⟩
      have hgamma : topSineGammaX n t = x := by
        rw [topSineGammaX_def]; dsimp only [t]; split_ifs
        · field_simp [hpos_den.ne', hlen]; linear_combination -hlen * x
        · field_simp [hpos_den.ne', hlen]; linear_combination hlen * x
      have hz_mem : topSineGamma n ⟨t, htIcc⟩ ∈ topSineZigzag :=
        mem_topSineZigzag_iff.mpr (Or.inr ⟨n, mem_topSineSegment_iff.mpr ⟨⟨t, htIcc⟩, rfl⟩⟩)
      refine ⟨⟨topSineGamma n ⟨t, htIcc⟩, hz_mem⟩, Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))⟩
      · simpa [topSineZigzagToWarsawFun, topSineZigzagToProd, hgamma] using hxs
      · simp only [topSineZigzagToWarsawFun, topSineZigzagToProd, topSineGamma_coe_zero,
          topSineGamma_coe_one, hgamma]
        split_ifs with hle
        · have hn1 : 1 ≤ n := by
            by_contra h0; have : n = 0 := by omega
            subst this; have : (1 / 3 : ℝ) < x := by simpa using hn.1
            linarith
          rw [← sin_pi_div_topSineScale_of_topSineGammaX hn1 htIcc, hgamma, hxs, ← hv]
        · rw [hxs, ← hv]
    · have htIcc : Real.arccos (-w.1.1.2) / Real.pi ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
          (div_le_one Real.pi_pos).mpr (Real.arccos_le_pi _)⟩
      let z₀ : ↥unitSquare2D := mkSq' 0 (Real.arccos (-w.1.1.2) / Real.pi)
        (Set.left_mem_Icc.mpr zero_le_one) htIcc
      refine ⟨⟨z₀, mem_topSineZigzag_iff.mpr (Or.inl rfl)⟩,
        Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))⟩
      · simpa [topSineZigzagToWarsawFun, topSineZigzagToProd, z₀, topSineScale_zero] using hu0.symm
      · simp only [topSineZigzagToWarsawFun, topSineZigzagToProd, z₀, mkSq'_coe_zero,
          mkSq'_coe_one]
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by norm_num))),
          mul_div_cancel₀ _ Real.pi_ne_zero,
          Real.cos_arccos (by linarith [hv.2]) (by linarith [hv.1])]
        ring

/-- Explicit homeomorphism $T \simeq_t \overline{S}$ between `topSineZigzag` and the closed
topologist's sine curve `TauCeti.warsawClosedPart`. -/
noncomputable def topSineZigzag_homeomorph_warsawClosedPart :
    ↥topSineZigzag ≃ₜ ↥TauCeti.warsawClosedPart :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective topSineZigzagToWarsawFun bijective_topSineZigzagToWarsawFun)
    continuous_topSineZigzagToWarsawFun

theorem coe_topSineZigzag_homeomorph_warsawClosedPart_of_fst_zero {z : ↥topSineZigzag}
    (hz : ((z : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 0 = 0) :
    ((topSineZigzag_homeomorph_warsawClosedPart z : ↥TauCeti.warsawClosedPart) :
      TauCeti.WarsawCircle).1 =
      (0, -Real.cos (Real.pi * ((z : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 1)) := by
  change topSineZigzagToProd z = _
  dsimp only [topSineZigzagToProd]
  rw [hz, topSineScale_zero, ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by norm_num)))]

/-- Explicit homeomorphism $J \simeq_t \overline{S}$ between the limit set `topSineNIFS.limitSet`
and the closed topologist's sine curve `TauCeti.warsawClosedPart` (`prop:TopSineCurve`). -/
noncomputable def limitSet_topSineNIFS_homeomorph_warsawClosedPart :
    ↥topSineNIFS.limitSet ≃ₜ ↥TauCeti.warsawClosedPart :=
  topSineZigzag_homeomorph_limitSet_topSineNIFS.symm.trans
    topSineZigzag_homeomorph_warsawClosedPart

theorem limitSet_topSineNIFS_homeomorph_warsawClosedPart_def :
    limitSet_topSineNIFS_homeomorph_warsawClosedPart =
      topSineZigzag_homeomorph_limitSet_topSineNIFS.symm.trans
        topSineZigzag_homeomorph_warsawClosedPart := by rfl

theorem coe_limitSet_topSineNIFS_homeomorph_warsawClosedPart_of_fst_zero
    {z : ↥topSineNIFS.limitSet}
    (hz : ((z : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 0 = 0) :
    ((limitSet_topSineNIFS_homeomorph_warsawClosedPart z : ↥TauCeti.warsawClosedPart) :
      TauCeti.WarsawCircle).1 =
      (0, -Real.cos (Real.pi * (3 * ((z : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 1))) := by
  let w := topSineZigzag_homeomorph_limitSet_topSineNIFS.symm z
  have hwz := topSineZigzag_homeomorph_limitSet_topSineNIFS.apply_symm_apply z
  have h0 : ((w : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 0 = 0 := by
    have := congrArg (fun u : ↥topSineNIFS.limitSet ↦
      ((u : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 0) hwz
    simp only [coe_topSineZigzag_homeomorph_limitSet_topSineNIFS, scaleOneThirdSq_coe_zero] at this
    linarith
  have h1 : ((w : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 1 =
      3 * ((z : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 1 := by
    have := congrArg (fun u : ↥topSineNIFS.limitSet ↦
      ((u : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 1) hwz
    simp only [coe_topSineZigzag_homeomorph_limitSet_topSineNIFS, scaleOneThirdSq_coe_one] at this
    linarith
  rw [limitSet_topSineNIFS_homeomorph_warsawClosedPart_def, Homeomorph.trans_apply]
  change ((topSineZigzag_homeomorph_warsawClosedPart w : ↥TauCeti.warsawClosedPart) :
    TauCeti.WarsawCircle).1 = _
  rw [coe_topSineZigzag_homeomorph_warsawClosedPart_of_fst_zero h0, h1]

/-! ### 4. Connectedness, non-path-connectedness, and non-local connectedness -/

/-- The limit set `topSineNIFS.limitSet` is connected (`prop:TopSineCurve`). -/
theorem connectedSpace_limitSet_topSineNIFS : ConnectedSpace ↥topSineNIFS.limitSet :=
  limitSet_topSineNIFS_homeomorph_warsawClosedPart.connectedSpace_iff.mpr
    (isConnected_iff_connectedSpace.mp TauCeti.isConnected_warsawClosedPart)

/-- Set-level connectedness `IsConnected topSineNIFS.limitSet` (`prop:TopSineCurve`). -/
theorem isConnected_limitSet_topSineNIFS : IsConnected topSineNIFS.limitSet :=
  isConnected_iff_connectedSpace.mpr connectedSpace_limitSet_topSineNIFS

private lemma sin_pi_div_recip_half (N : ℕ) :
    Real.sin (Real.pi / (1 / (2 * ((N : ℝ) + 1) + 1 / 2))) = 1 ∧
      Real.sin (Real.pi / (1 / (2 * ((N : ℝ) + 1) + 3 / 2))) = -1 := by
  have h1 : Real.pi / (1 / (2 * ((N : ℝ) + 1) + 1 / 2)) =
      Real.pi / 2 + ((N + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
    rw [div_eq_mul_inv, one_div, inv_inv]; push_cast; ring
  have h2 : Real.pi / (1 / (2 * ((N : ℝ) + 1) + 3 / 2)) =
      (Real.pi / 2 + Real.pi) + ((N + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
    rw [div_eq_mul_inv, one_div, inv_inv]; push_cast; ring
  exact ⟨by rw [h1, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two],
    by rw [h2, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]⟩

/-- The closed topologist's sine curve `TauCeti.warsawClosedPart` is not path-connected. -/
theorem not_pathConnectedSpace_warsawClosedPart :
    ¬ PathConnectedSpace ↥TauCeti.warsawClosedPart := by
  intro hpc
  let p0 : ↥TauCeti.warsawClosedPart :=
    ⟨⟨(0, 0), Or.inl (Or.inr ⟨rfl, by norm_num, by norm_num⟩)⟩,
      Or.inr ⟨rfl, by norm_num, by norm_num⟩⟩
  let p1 : ↥TauCeti.warsawClosedPart :=
    ⟨⟨(1, 0), Or.inl (Or.inl ⟨⟨by norm_num, le_rfl⟩, by simp [Real.sin_pi]⟩)⟩,
      Or.inl ⟨⟨by norm_num, le_rfl⟩, by simp [Real.sin_pi]⟩⟩
  let γ := hpc.somePath p0 p1
  let fx : ℝ → ℝ := fun r ↦ (γ (Set.projIcc 0 1 zero_le_one r)).1.1.1
  let fy : ℝ → ℝ := fun r ↦ (γ (Set.projIcc 0 1 zero_le_one r)).1.1.2
  have hγ_proj : Continuous (fun r : ℝ ↦ γ (Set.projIcc 0 1 zero_le_one r)) :=
    γ.continuous.comp continuous_projIcc
  have hfx_cont : Continuous fx :=
    continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp hγ_proj))
  have hfy_cont : Continuous fy :=
    continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp hγ_proj))
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | fx t = 0}
  have hS_compact : IsCompact S :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter (isClosed_singleton.preimage hfx_cont))
      fun _ ht ↦ ht.1
  have h0S : (0 : ℝ) ∈ S := ⟨Set.left_mem_Icc.mpr zero_le_one, by simp [fx, Set.projIcc_left, p0]⟩
  let t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_compact.sSup_mem ⟨0, h0S⟩
  have ht₀_lt_one : t₀ < 1 := lt_of_le_of_ne ht₀_mem.1.2 fun h ↦ by
    have hval : fx 1 = 1 := by simp [fx, Set.projIcc_right, p1]
    linarith [h ▸ ht₀_mem.2]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hfy_cont.continuousAt (1 / 2) (by norm_num)
  let t₁ : ℝ := min 1 (t₀ + δ / 2)
  have ht₀_lt_t₁ : t₀ < t₁ := lt_min ht₀_lt_one (by linarith)
  have ht₁_pos : 0 < fx t₁ := by
    have ht_Icc : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₀_mem.1.1.trans ht₀_lt_t₁.le, min_le_left _ _⟩
    have hne : fx t₁ ≠ 0 := fun h0 ↦
      not_lt_of_ge (le_csSup hS_compact.bddAbove ⟨ht_Icc, h0⟩) ht₀_lt_t₁
    rcases (γ (Set.projIcc 0 1 zero_le_one t₁)).2 with ⟨⟨hx0, _⟩, _⟩ | ⟨hx0, _⟩
    · exact hx0
    · exact False.elim (hne hx0)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt ht₁_pos
  let a : ℝ := 1 / (2 * ((N : ℝ) + 1) + 1 / 2)
  let b : ℝ := 1 / (2 * ((N : ℝ) + 1) + 3 / 2)
  have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have ha_lt : a < fx t₁ := lt_of_le_of_lt
    (one_div_le_one_div_of_le hN_pos (by linarith)) hN
  have hb_lt : b < fx t₁ := lt_of_le_of_lt
    (one_div_le_one_div_of_le (by positivity) (by linarith)) ha_lt
  have hiv := intermediate_value_Icc ht₀_lt_t₁.le hfx_cont.continuousOn
  have ht₀_fx : fx t₀ = 0 := ht₀_mem.2
  obtain ⟨sa, hsa_mem, hsa_eq⟩ := hiv ⟨by rw [ht₀_fx]; exact ha_pos.le, ha_lt.le⟩
  obtain ⟨sb, hsb_mem, hsb_eq⟩ := hiv ⟨by rw [ht₀_fx]; exact hb_pos.le, hb_lt.le⟩
  have hfy_of_pos : ∀ s : ℝ, 0 < fx s → fy s = Real.sin (Real.pi / fx s) := fun s hs ↦ by
    rcases (γ (Set.projIcc 0 1 zero_le_one s)).2 with ⟨_, hsin⟩ | ⟨hx0, _⟩
    · exact hsin
    · exact False.elim (hs.ne' hx0)
  have hfya : fy sa = 1 := by
    rw [hfy_of_pos sa (hsa_eq.symm ▸ ha_pos), hsa_eq]
    exact (sin_pi_div_recip_half N).1
  have hfyb : fy sb = -1 := by
    rw [hfy_of_pos sb (hsb_eq.symm ▸ hb_pos), hsb_eq]
    exact (sin_pi_div_recip_half N).2
  have ht₁_sub : t₁ - t₀ ≤ δ / 2 := by
    have hle : t₁ ≤ t₀ + δ / 2 := min_le_right _ _
    linarith
  have hsa_dist : dist sa t₀ < δ := by
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hsa_mem.1])]
    linarith [hsa_mem.2, ht₁_sub]
  have hsb_dist : dist sb t₀ < δ := by
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hsb_mem.1])]
    linarith [hsb_mem.2, ht₁_sub]
  have hda : |fy sa - fy t₀| < 1 / 2 := by simpa [Real.dist_eq] using hδ hsa_dist
  have hdb : |fy sb - fy t₀| < 1 / 2 := by simpa [Real.dist_eq] using hδ hsb_dist
  rw [hfya] at hda
  rw [hfyb] at hdb
  rw [abs_lt] at hda hdb
  linarith

/-- The limit set `topSineNIFS.limitSet` is not path-connected (`prop:TopSineCurve`,
`rem:ConnectedButNotPathConnected`). -/
theorem not_pathConnectedSpace_limitSet_topSineNIFS :
    ¬ PathConnectedSpace ↥topSineNIFS.limitSet := by
  intro hpc
  let e := limitSet_topSineNIFS_homeomorph_warsawClosedPart
  exact not_pathConnectedSpace_warsawClosedPart
    { nonempty := ⟨e hpc.nonempty.some⟩
      joined := fun x y ↦
        ⟨{ toFun := e ∘ hpc.somePath (e.symm x) (e.symm y)
           continuous_toFun := e.continuous.comp (Path.continuous _)
           source' := by simp
           target' := by simp }⟩ }

/-- Existential statement of Proposition 4.10 (`prop:TopSineCurve`): there exists a non-autonomous
IFS on `[0, 1]²` whose limit set is homeomorphic to the closed topologist's sine curve (hence
connected but not path-connected). -/
theorem exists_nonautonomousIFS_limitSet_homeomorph_warsawClosedPart :
    ∃ Φ : NonautonomousIFS ↥unitSquare2D topSineIndex,
      Nonempty (↥Φ.limitSet ≃ₜ ↥TauCeti.warsawClosedPart) ∧
        IsConnected Φ.limitSet ∧ ¬ PathConnectedSpace ↥Φ.limitSet :=
  ⟨topSineNIFS, ⟨limitSet_topSineNIFS_homeomorph_warsawClosedPart⟩,
    isConnected_limitSet_topSineNIFS, not_pathConnectedSpace_limitSet_topSineNIFS⟩

private lemma topSineZigzag_coe_one_of_coe_zero_eq_pow {m : ℕ} {q : ↥unitSquare2D}
    (hq : q ∈ topSineZigzag)
    (hx : (q : EuclideanSpace ℝ (Fin 2)) 0 = (3 : ℝ)⁻¹ ^ (m + 1)) :
    (q : EuclideanSpace ℝ (Fin 2)) 1 = if (m + 1) % 2 = 0 then 0 else 1 := by
  have hxpos : (0 : ℝ) < (3 : ℝ)⁻¹ ^ (m + 1) := inv_three_pow_pos' (m + 1)
  let t0 : ℝ := if (m + 1) % 2 = 0 then 0 else 1
  have ht0_mem : t0 ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [t0]; split_ifs <;> norm_num
  have hgx : topSineGammaX (m + 1) t0 = (3 : ℝ)⁻¹ ^ (m + 1) := by
    rw [topSineGammaX_def]; dsimp only [t0]
    split_ifs <;> ring
  have hg_mem : topSineGamma (m + 1) ⟨t0, ht0_mem⟩ ∈ topSineZigzag :=
    mem_topSineZigzag_iff.mpr (Or.inr ⟨m + 1, mem_topSineSegment_iff.mpr ⟨⟨t0, ht0_mem⟩, rfl⟩⟩)
  have heq := topSineZigzag_eq_of_fst_eq_of_pos hq hg_mem
    (hx.trans (by simp [hgx])) (hx.symm ▸ hxpos)
  simpa [t0] using congrArg (fun w : ↥unitSquare2D ↦ (w : EuclideanSpace ℝ (Fin 2)) 1) heq

/-- At every point `z = (0, t) ∈ J` on the vertical limit segment, `topSineNIFS.limitSet` is not
locally connected (`arXivVer2.tex`, `L1258`). -/
theorem not_locallyConnected_at_limitSet_topSineNIFS (z : ↥topSineNIFS.limitSet)
    (hz0 : ((z : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 0 = 0) :
    ¬ (𝓝 z).HasBasis (fun s : Set ↥topSineNIFS.limitSet ↦ s ∈ 𝓝 z ∧ IsConnected s) id := by
  intro hbasis
  let c0 : ↥topSineNIFS.limitSet → ℝ := fun u ↦ ((u : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 0
  let c1 : ↥topSineNIFS.limitSet → ℝ := fun u ↦ ((u : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 1
  have hc0 : Continuous c0 :=
    ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).comp continuous_subtype_val
  have hc1 : Continuous c1 :=
    ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).comp continuous_subtype_val
  have hz_lim : (z : ↥unitSquare2D) ∈ scaleOneThirdSq '' topSineZigzag := by
    rw [← limitSet_topSineNIFS_eq]; exact z.2
  rcases hz_lim with ⟨qz, _, hqz⟩
  have htz_le : c1 z ≤ 1 / 3 := by
    have h1 := congrArg (fun w : ↥unitSquare2D ↦ (w : EuclideanSpace ℝ (Fin 2)) 1) hqz
    simp only [scaleOneThirdSq_coe_one] at h1
    change ((z : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 1 ≤ 1 / 3
    linarith [(sq_mem1 qz).2]
  have htz_nn : 0 ≤ c1 z := (sq_mem1 z.1).1
  let U : Set ↥topSineNIFS.limitSet := {u | |c1 u - c1 z| < 1 / 9}
  have hU_nhds : U ∈ 𝓝 z := by
    have hopen : IsOpen U := isOpen_lt ((hc1.sub continuous_const).abs) continuous_const
    exact hopen.mem_nhds (by simp [U])
  obtain ⟨V, ⟨hV_nhds, hV_conn⟩, hVU⟩ := hbasis.mem_iff.mp hU_nhds
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hV_nhds
  have hpow0 : Tendsto (fun k : ℕ ↦ (3 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  obtain ⟨K, hK⟩ := (hpow0.eventually (gt_mem_nhds hδ_pos)).exists
  let s : ℝ := 3 * c1 z
  have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  let m : ℕ := if c1 z < 1 / 6 then 2 * (K + 1) else 2 * (K + 1) + 1
  have hm_ge : K ≤ m := by dsimp only [m]; split_ifs <;> omega
  have hpow_lt : (3 : ℝ)⁻¹ ^ m < δ := lt_of_le_of_lt
    (pow_le_pow_of_le_one (by positivity) (by norm_num) hm_ge) hK
  let w_sq : ↥unitSquare2D := scaleOneThirdSq (topSineGamma m ⟨s, hs_mem⟩)
  have hw_mem : w_sq ∈ topSineNIFS.limitSet := by
    rw [limitSet_topSineNIFS_eq]
    exact ⟨topSineGamma m ⟨s, hs_mem⟩,
      mem_topSineZigzag_iff.mpr (Or.inr ⟨m, mem_topSineSegment_iff.mpr ⟨⟨s, hs_mem⟩, rfl⟩⟩), rfl⟩
  let w : ↥topSineNIFS.limitSet := ⟨w_sq, hw_mem⟩
  have hw1 : c1 w = c1 z := by
    dsimp only [c1, w, w_sq, s]
    rw [scaleOneThirdSq_coe_one, topSineGamma_coe_one]
    ring
  have hw0_pos : 0 ≤ c0 w := (sq_mem0 w.1).1
  have hw0_le : c0 w ≤ (3 : ℝ)⁻¹ ^ m / 3 := by
    dsimp only [c0, w, w_sq]
    rw [scaleOneThirdSq_coe_zero, topSineGamma_coe_zero]
    linarith [(topSineGammaX_bounds' m hs_mem).2]
  have hw_dist : dist w z < δ := by
    have hd : dist w z = |c0 w - c0 z| := by
      change dist (w : EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2)) = _
      have hsq : dist (w : EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2)) ^ 2 =
          |c0 w - c0 z| ^ 2 := by
        rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        have h1 : ((w : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 1 =
            ((z : ↥unitSquare2D) : EuclideanSpace ℝ (Fin 2)) 1 := hw1
        rw [h1, sub_self]
        change (c0 w - c0 z) ^ 2 + 0 ^ 2 = (c0 w - c0 z) ^ 2
        ring
      exact (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp hsq
    rw [hd]
    have hz0' : c0 z = 0 := hz0
    rw [hz0', sub_zero, abs_of_nonneg hw0_pos]
    linarith [inv_three_pow_pos' m]
  have hw_V : w ∈ V := hball hw_dist
  have hz_V : z ∈ V := mem_of_mem_nhds hV_nhds
  have hgt_cut : (3 : ℝ)⁻¹ ^ (m + 1) / 3 < c0 w := by
    dsimp only [c0, w, w_sq]
    rw [scaleOneThirdSq_coe_zero, topSineGamma_coe_zero]
    have hstep := inv_three_pow_succ' m
    have hpm := inv_three_pow_pos' m
    by_cases hlt : c1 z < 1 / 6
    · have hs_lt : s < 1 / 2 := by dsimp only [s]; linarith
      have hm_eq : m = 2 * (K + 1) := ite_eq_left_iff.mpr fun h ↦ False.elim (h hlt)
      have hev : m % 2 = 0 := by rw [hm_eq]; omega
      rw [topSineGammaX_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hev)]
      change (3 : ℝ)⁻¹ ^ (m + 1) / 3 < ((1 - s) * (3 : ℝ)⁻¹ ^ m + s * (3 : ℝ)⁻¹ ^ (m + 1)) / 3
      nlinarith
    · have hs_ge : 1 / 2 ≤ s := by dsimp only [s]; linarith
      have hm_eq : m = 2 * (K + 1) + 1 := ite_eq_right_iff.mpr fun h ↦ False.elim (hlt h)
      have hodd : ¬ m % 2 = 0 := by rw [hm_eq]; omega
      rw [topSineGammaX_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hodd h)]
      change (3 : ℝ)⁻¹ ^ (m + 1) / 3 < (s * (3 : ℝ)⁻¹ ^ m + (1 - s) * (3 : ℝ)⁻¹ ^ (m + 1)) / 3
      nlinarith
  have hcut_mem : (3 : ℝ)⁻¹ ^ (m + 1) / 3 ∈ c0 '' V := by
    refine (hV_conn.isPreconnected.image c0 hc0.continuousOn).ordConnected.out
      ⟨z, hz_V, rfl⟩ ⟨w, hw_V, rfl⟩ ⟨?_, hgt_cut.le⟩
    have hz0' : c0 z = 0 := hz0
    rw [hz0']; positivity
  rcases hcut_mem with ⟨u, huV, hu0⟩
  have hu_lim : (u : ↥unitSquare2D) ∈ scaleOneThirdSq '' topSineZigzag := by
    rw [← limitSet_topSineNIFS_eq]; exact u.2
  rcases hu_lim with ⟨qu, hqu_zig, hqu_eq⟩
  have hqu0 : (qu : EuclideanSpace ℝ (Fin 2)) 0 = (3 : ℝ)⁻¹ ^ (m + 1) := by
    have h0 := congrArg (fun p : ↥unitSquare2D ↦ (p : EuclideanSpace ℝ (Fin 2)) 0) hqu_eq
    simp only [scaleOneThirdSq_coe_zero] at h0
    change c0 u = (3 : ℝ)⁻¹ ^ (m + 1) / 3 at hu0
    linarith
  have hqu1 := topSineZigzag_coe_one_of_coe_zero_eq_pow hqu_zig hqu0
  have hu1 : c1 u = (if (m + 1) % 2 = 0 then 0 else 1) / 3 := by
    have h1 := congrArg (fun p : ↥unitSquare2D ↦ (p : EuclideanSpace ℝ (Fin 2)) 1) hqu_eq
    simp only [scaleOneThirdSq_coe_one, hqu1] at h1
    exact h1.symm
  have huU : |c1 u - c1 z| < 1 / 9 := hVU huV
  rw [hu1] at huU
  rw [abs_lt] at huU
  by_cases hlt : c1 z < 1 / 6
  · have hm_eq : m = 2 * (K + 1) := ite_eq_left_iff.mpr fun h ↦ False.elim (h hlt)
    have hodd : ¬ (m + 1) % 2 = 0 := by rw [hm_eq]; omega
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hodd h)] at huU
    linarith
  · have hm_eq : m = 2 * (K + 1) + 1 := ite_eq_right_iff.mpr fun h ↦ False.elim (hlt h)
    have heven : (m + 1) % 2 = 0 := by rw [hm_eq]; omega
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h heven), zero_div] at huU
    linarith

/-- Global failure of local connectedness for `topSineNIFS.limitSet` (`prop:TopSineCurve`,
`rem:ConnectedButNotPathConnected`). -/
theorem not_locallyConnectedSpace_limitSet_topSineNIFS :
    ¬ LocallyConnectedSpace ↥topSineNIFS.limitSet := by
  intro hloc
  have hz_mem : scaleOneThirdSq (mkSq' 0 0 (Set.left_mem_Icc.mpr zero_le_one)
      (Set.left_mem_Icc.mpr zero_le_one)) ∈ topSineNIFS.limitSet := by
    rw [limitSet_topSineNIFS_eq]
    exact ⟨_, mem_topSineZigzag_iff.mpr (Or.inl rfl), rfl⟩
  let z₀ : ↥topSineNIFS.limitSet := ⟨_, hz_mem⟩
  exact not_locallyConnected_at_limitSet_topSineNIFS z₀ (by simp [z₀])
    ⟨fun s ↦ ⟨fun hs ↦
      let ⟨V, hVs, hVo, hzV, hVc⟩ :=
        locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp hloc z₀ s hs
      ⟨V, ⟨hVo.mem_nhds hzV, hVc⟩, hVs⟩,
      fun ⟨V, ⟨hVn, _⟩, hVs⟩ ↦ mem_of_superset hVn hVs⟩⟩

/-! ### 5. Disconnected nerves $\mathcal{N}_{k, k+1}$ ($k \ge 1$) and non-injectivity of $g$ -/

private lemma stagePiece_topSineNIFS_succ (m : ℕ)
    (v : StageWord topSineIndex (m + 1) (m + 2)) :
    topSineNIFS.stagePiece (m + 1) (m + 2) v =
      topSineTailMap (stageWordOneEquiv topSineIndex (m + 1) v) '' cantorCylinder := by
  rw [NonautonomousIFS.stagePiece_def, shiftedLimitSet_topSineNIFS_succ (m + 1)]
  let p : Fin 2 × Fin 2 := stageWordOneEquiv topSineIndex (m + 1) v
  have hv : v = stageWordSingle (m + 1) p := by
    rw [← stageWordOneEquiv_symm_apply]
    exact ((stageWordOneEquiv topSineIndex (m + 1)).symm_apply_apply v).symm
  change topSineNIFS.stageMap v '' cantorCylinder = topSineTailMap p '' cantorCylinder
  rw [hv, topSineNIFS.stageMap_stageWordSingle, topSineNIFS_map_succ m p]

private lemma pair_mem_nerveComplex_topSineNIFS_succ_iff (m : ℕ)
    (u v : StageWord topSineIndex (m + 1) (m + 2)) :
    ({u, v} : Finset (StageWord topSineIndex (m + 1) (m + 2))) ∈
        topSineNIFS.nerveComplex (m + 1) (m + 2) ↔
      ((stageWordOneEquiv topSineIndex (m + 1) u : Fin 2 × Fin 2)).1 =
        ((stageWordOneEquiv topSineIndex (m + 1) v : Fin 2 × Fin 2)).1 := by
  rw [topSineNIFS.pair_mem_nerveComplex_iff, stagePiece_topSineNIFS_succ,
    stagePiece_topSineNIFS_succ]
  set p : Fin 2 × Fin 2 := stageWordOneEquiv topSineIndex (m + 1) u
  set q : Fin 2 × Fin 2 := stageWordOneEquiv topSineIndex (m + 1) v
  constructor
  · rintro ⟨w, ⟨z₁, _, rfl⟩, ⟨z₂, _, hzq⟩⟩
    have h0 := congrArg (fun r : ↥unitSquare2D ↦ (r : EuclideanSpace ℝ (Fin 2)) 0) hzq
    rw [topSineTailMap_coe_zero q z₂, topSineTailMap_coe_zero p z₁] at h0
    have hz₁0 := sq_mem0 z₁
    have hz₂0 := sq_mem0 z₂
    rcases p with ⟨a₁, b₁⟩; rcases q with ⟨a₂, b₂⟩
    fin_cases a₁ <;> fin_cases a₂
    · rfl
    · exfalso; simp at h0; linarith [hz₁0.2, hz₂0.1]
    · exfalso; simp at h0; linarith [hz₁0.1, hz₂0.2]
    · rfl
  · intro heq
    rcases p with ⟨a, b₁⟩; rcases q with ⟨a₂, b₂⟩
    dsimp only at heq; subst heq
    let z₁ : ↥unitSquare2D := mkSq' 0 (if b₁ = 0 then 1 else 0)
      (Set.left_mem_Icc.mpr zero_le_one) (by split_ifs <;> norm_num)
    let z₂ : ↥unitSquare2D := mkSq' 0 (if b₂ = 0 then 1 else 0)
      (Set.left_mem_Icc.mpr zero_le_one) (by split_ifs <;> norm_num)
    have hz₁_mem : z₁ ∈ cantorCylinder := by
      rw [mem_cantorCylinder_iff, mkSq'_coe_zero]; exact zero_mem_cantorSet
    have hz₂_mem : z₂ ∈ cantorCylinder := by
      rw [mem_cantorCylinder_iff, mkSq'_coe_zero]; exact zero_mem_cantorSet
    refine ⟨topSineTailMap (a, b₁) z₁, ⟨z₁, hz₁_mem, rfl⟩, ⟨z₂, hz₂_mem, ?_⟩⟩
    apply sq_pt_ext'
    · simp [z₁, z₂]
    · fin_cases b₁ <;> fin_cases b₂ <;> simp [z₁, z₂]

/-- For every $k \ge 1$ (`k = m + 1`), the shifted nerve $\mathcal{N}_{k, k+1}$ of `topSineNIFS` is
disconnected (`arXivVer2.tex`, `L1259–1261`). -/
theorem not_isConnectedComplex_nerveComplex_topSineNIFS (m : ℕ) :
    ¬ PreAbstractSimplicialComplex.IsConnectedComplex
      (topSineNIFS.nerveComplex (m + 1) (m + 2)).toPreAbstractSimplicialComplex := by
  rw [PreAbstractSimplicialComplex.isConnectedComplex_iff_isConnected _]
  intro hconn
  let e : StageWord topSineIndex (m + 1) (m + 2) ≃ Fin 2 × Fin 2 :=
    stageWordOneEquiv topSineIndex (m + 1)
  let u₀ : StageWord topSineIndex (m + 1) (m + 2) := e.symm (0, 0)
  let u₁ : StageWord topSineIndex (m + 1) (m + 2) := e.symm (1, 0)
  have hu₀ : u₀ ∈ (topSineNIFS.nerveComplex (m + 1) (m + 2)).vertices :=
    (topSineNIFS.nerveComplex (m + 1) (m + 2)).singleton_mem u₀
  have hu₁ : u₁ ∈ (topSineNIFS.nerveComplex (m + 1) (m + 2)).vertices :=
    (topSineNIFS.nerveComplex (m + 1) (m + 2)).singleton_mem u₁
  have hrel := hconn.2 u₀ hu₀ u₁ hu₁
  have hinv : ∀ w, Relation.ReflTransGen
      (topSineNIFS.nerveComplex (m + 1) (m + 2)).Adj u₀ w →
      (e w).1 = (e u₀).1 := by
    intro w hw
    induction hw with
    | refl => rfl
    | @tail b c _ hbc ih =>
      have hpair : ({b, c} : Finset _) ∈ topSineNIFS.nerveComplex (m + 1) (m + 2) := hbc
      have hbc1 : (e b).1 = (e c).1 :=
        (pair_mem_nerveComplex_topSineNIFS_succ_iff m b c).mp hpair
      exact hbc1.symm.trans ih
  have heq := hinv u₁ hrel
  have he₀ : (e u₀).1 = 0 := congrArg Prod.fst (e.apply_symm_apply (0, 0))
  have he₁ : (e u₁).1 = 1 := congrArg Prod.fst (e.apply_symm_apply (1, 0))
  rw [he₀, he₁] at heq
  exact absurd heq (by decide)

/-- For every $k \ge 1$ (`k = m + 1`), $\mathcal{N}_{k, k+1}$ contains at most $1$-dimensional
simplices and has exactly two $1$-simplices (`arXivVer2.tex`, `L1260–1261`). -/
theorem card_one_simplices_nerveComplex_topSineNIFS (m : ℕ) :
    (∀ σ ∈ topSineNIFS.nerveComplex (m + 1) (m + 2), σ.card ≤ 2) ∧
      Nat.card {σ : Finset (StageWord topSineIndex (m + 1) (m + 2)) //
        σ ∈ topSineNIFS.nerveComplex (m + 1) (m + 2) ∧ σ.card = 2} = 2 := by
  let e : StageWord topSineIndex (m + 1) (m + 2) ≃ Fin 2 × Fin 2 :=
    stageWordOneEquiv topSineIndex (m + 1)
  have hfst_eq : ∀ {σ} (hσ : σ ∈ topSineNIFS.nerveComplex (m + 1) (m + 2)) {u v},
      u ∈ σ → v ∈ σ → (e u).1 = (e v).1 := by
    intro σ hσ u v hu hv
    have hpair : ({u, v} : Finset _) ∈ topSineNIFS.nerveComplex (m + 1) (m + 2) :=
      ((topSineNIFS.nerveComplex (m + 1) (m + 2)).isRelLowerSet_faces hσ).2
        (fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hu
          · rw [Finset.mem_singleton.mp hx']; exact hv)
        ⟨u, Finset.mem_insert_self u {v}⟩
    exact (pair_mem_nerveComplex_topSineNIFS_succ_iff m u v).mp hpair
  have hdim : ∀ σ ∈ topSineNIFS.nerveComplex (m + 1) (m + 2), σ.card ≤ 2 := by
    intro σ hσ
    rcases (topSineNIFS.mem_nerveComplex_iff.mp hσ).1 with ⟨u₀, hu₀⟩
    have hinj : Set.InjOn (fun u ↦ (e u).2) ↑σ := fun u hu v hv h2 ↦
      e.injective (Prod.ext ((hfst_eq hσ hu hu₀).trans (hfst_eq hσ hv hu₀).symm) h2)
    calc σ.card = (σ.image fun u ↦ (e u).2).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 2 := by simp
  refine ⟨hdim, ?_⟩
  let edgeOf : Fin 2 → Finset (StageWord topSineIndex (m + 1) (m + 2)) :=
    fun a ↦ {e.symm (a, 0), e.symm (a, 1)}
  have hedge_mem : ∀ a : Fin 2,
      edgeOf a ∈ topSineNIFS.nerveComplex (m + 1) (m + 2) ∧ (edgeOf a).card = 2 := fun a ↦ by
    refine ⟨(pair_mem_nerveComplex_topSineNIFS_succ_iff m _ _).mpr ?_, ?_⟩
    · change (e (e.symm (a, 0))).1 = (e (e.symm (a, 1))).1
      rw [e.apply_symm_apply, e.apply_symm_apply]
    · refine Finset.card_pair fun h ↦ ?_
      have h2 := congrArg (fun u ↦ (e u).2) h
      change (e (e.symm (a, 0))).2 = (e (e.symm (a, 1))).2 at h2
      rw [e.apply_symm_apply, e.apply_symm_apply] at h2
      exact Fin.zero_ne_one h2
  let φ : Fin 2 → {σ : Finset (StageWord topSineIndex (m + 1) (m + 2)) //
      σ ∈ topSineNIFS.nerveComplex (m + 1) (m + 2) ∧ σ.card = 2} :=
    fun a ↦ ⟨edgeOf a, hedge_mem a⟩
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro a₁ a₂ h
      have hedge_eq : edgeOf a₁ = edgeOf a₂ := congrArg Subtype.val h
      have hmem : e.symm (a₁, 0) ∈ edgeOf a₂ := by
        rw [← hedge_eq]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hmem with h0 | h1
      · exact (Prod.mk.inj (e.symm.injective h0)).1
      · exact (Prod.mk.inj (e.symm.injective (Finset.mem_singleton.mp h1))).1
    · rintro ⟨σ, hσ, hcard⟩
      rcases (topSineNIFS.mem_nerveComplex_iff.mp hσ).1 with ⟨u₀, hu₀⟩
      refine ⟨(e u₀).1, Subtype.ext ?_⟩
      symm
      refine Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_) (by rw [hcard, (hedge_mem _).2])
      have h1 := hfst_eq hσ hu hu₀
      have h2 : (e u).2 = 0 ∨ (e u).2 = 1 := by
        rcases h : (e u).2 with ⟨bval, hb_lt⟩
        interval_cases bval
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases h2 with hb0 | hb1
      · have hu_eq : u = e.symm ((e u₀).1, 0) :=
          e.injective (by rw [e.apply_symm_apply]; exact Prod.ext h1 hb0)
        rw [hu_eq]; exact Finset.mem_insert_self _ _
      · have hu_eq : u = e.symm ((e u₀).1, 1) :=
          e.injective (by rw [e.apply_symm_apply]; exact Prod.ext h1 hb1)
        rw [hu_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rw [Nat.card_congr (Equiv.ofBijective φ hφ_bij).symm, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The stage-$0$ contraction `topSineStageZeroMap` ($g$) is not injective (`arXivVer2.tex`,
`L1262`). -/
theorem not_injective_topSineStageZeroMap : ¬ Function.Injective topSineStageZeroMap := by
  intro hinj
  let z₁ : ↥unitSquare2D := mkSq' (2 / 3) 0 (by norm_num) (by norm_num)
  let z₂ : ↥unitSquare2D := mkSq' 1 0 (by norm_num) (by norm_num)
  have hI0_1 : (2 / 3 : ℝ) ∈ Set.Icc (2 * (3 : ℝ)⁻¹ ^ (0 + 1)) ((3 : ℝ)⁻¹ ^ 0) := by norm_num
  have hI0_2 : (1 : ℝ) ∈ Set.Icc (2 * (3 : ℝ)⁻¹ ^ (0 + 1)) ((3 : ℝ)⁻¹ ^ 0) := by norm_num
  have hH : topSineH z₁ = topSineH z₂ := by
    apply sq_pt_ext'
    · simp only [topSineH_coe_zero, z₁, z₂, mkSq'_coe_zero, mkSq'_coe_one]
      rw [topSineHX_of_mem_In hI0_1, topSineHX_of_mem_In hI0_2]
    · simp [z₁, z₂]
  have hg : topSineStageZeroMap z₁ = topSineStageZeroMap z₂ := by
    rw [topSineStageZeroMap_eq_comp, Function.comp_apply, Function.comp_apply, hH]
  have hne : z₁ ≠ z₂ := fun h ↦ by
    have h0 := congrArg (fun w : ↥unitSquare2D ↦ (w : EuclideanSpace ℝ (Fin 2)) 0) h
    norm_num [z₁, z₂] at h0
  exact hne (hinj hg)

end Papers.arxiv_2510_23255
