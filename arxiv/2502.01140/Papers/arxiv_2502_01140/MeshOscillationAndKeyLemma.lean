module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lai Jiang, "Assouad dimension of the Takagi
   function", arXiv:2502.01140, https://arxiv.org/abs/2502.01140. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01140.CoveringDimensions
public import Papers.arxiv_2502_01140.TakagiPartialSums


/-!
# Oscillation Covering Lemma and Key Covering Estimate

This module formalizes function oscillation, the mesh covering oscillation lemma (`lem:osci`) and
its unaligned counterexample, and the key strip-covering estimate (`lem:tkey-new`) of Lai Jiang's
*Assouad dimension of the Takagi function* (`arXiv:2502.01140`), proved in Lean with standard
axioms.

## Main declarations

* `osc`: oscillation `sSup {|g x - g x'| : x, x' ∈ E}` of a function `g : ℝ → ℝ` on `E : Set ℝ`,
  with monotonicity, subadditivity, supremum-infimum bound, and Lipschitz diameter bound.
* `meshCoverNumber_funcGraph_aligned_le`, `meshCoverNumber_funcGraph_Icc_le`: repaired versions of
  `lem:osci` on mesh-aligned and general intervals `[d, d + r]`.
* `counterexample_lem_osci_unaligned`: explicit counterexample showing the unaligned literal bound
  `osc / r + 2` can fail (`4 < 6`).
* `sum_osc_partialSum_inter_le`, `meshCoverNumber_stripSet_inter_le`: repaired `lem:tkey-new`
  using the global supremum constant `etaSup`.
* `counterexample_lem_key_etaLimsup`: counterexample showing the literal `lem:tkey-new` bound with
  `etaLimsup` fails (`608 < 1024`).

## Source correspondence

Read against `Takagi-Assouad-0314.tex`:
* Section 2 oscillation definition: `osc`.
* `lem:osci` (repaired): `meshCoverNumber_funcGraph_aligned_le`, `meshCoverNumber_funcGraph_Icc_le`.
* `lem:tkey-new` (repaired with `etaSup`, generalized to all `i : ℤ`):
  `sum_osc_partialSum_inter_le`, `meshCoverNumber_stripSet_inter_le`.

## Formalization Notes

* In `Takagi-Assouad-0314.tex` (`arXiv:2502.01140`), `lem:osci` asserts
  `N_r(G g) ≤ O(g, [d, d + r]) / r + 2` for an arbitrary interval `[d, d + r]`. When `[d, d + r]`
  is not aligned to the `r`-mesh, it intersects two vertical mesh strips and can require up to
  `2 * (O(g, [d, d + r]) / r + 2)` mesh squares. `counterexample_lem_osci_unaligned` exhibits a
  continuous function on `[1 / 2, 3 / 2]` with `r = 1` and `O = 2` where the literal RHS is `4`
  while the `1`-mesh covering number is at least `6`.
* In `lem:tkey-new`, using `etaLimsup` fails when an early coefficient exceeds `etaLimsup`;
  `counterexample_lem_key_etaLimsup` exhibits a witness with `etaLimsup = 1` where the literal RHS
  is `608` while the mesh covering number is at least `1024`. Replacing `etaLimsup` with `etaSup`
  yields the valid bound `meshCoverNumber_stripSet_inter_le`.
-/

@[expose] public section

open Set
open scoped ENNReal

namespace Papers.arxiv_2502_01140

noncomputable section

/-! ### Function Oscillation -/

section Oscillation

/-- The oscillation of `g : ℝ → ℝ` on `E : Set ℝ`: `sup_{x, x' ∈ E} |g x - g x'|`, with
`osc g ∅ = 0` by real `sSup` convention. -/
def osc (g : ℝ → ℝ) (E : Set ℝ) : ℝ :=
  sSup (Set.image (fun p : ℝ × ℝ ↦ |g p.1 - g p.2|) (E ×ˢ E))

/-- Definitional unfolding lemma for `osc`. -/
theorem osc_def (g : ℝ → ℝ) (E : Set ℝ) :
    osc g E = sSup (Set.image (fun p : ℝ × ℝ ↦ |g p.1 - g p.2|) (E ×ˢ E)) :=
  rfl

/-- Oscillation on the empty set is zero. -/
@[simp]
theorem osc_empty (g : ℝ → ℝ) : osc g ∅ = 0 := by
  simp [osc_def]

/-- Oscillation is always nonnegative. -/
theorem osc_nonneg (g : ℝ → ℝ) (E : Set ℝ) : 0 ≤ osc g E := by
  rw [osc_def]
  exact Real.sSup_nonneg fun y ⟨p, _, hp⟩ ↦ hp ▸ abs_nonneg _

/-- Boundedness of `|g|` on `E` implies the pairwise difference set defining `osc g E` is bounded
above. -/
theorem osc_bddAbove_of_bounded {g : ℝ → ℝ} {E : Set ℝ} (hM : ∃ M : ℝ, ∀ x ∈ E, |g x| ≤ M) :
    BddAbove (Set.image (fun p : ℝ × ℝ ↦ |g p.1 - g p.2|) (E ×ˢ E)) := by
  rcases hM with ⟨M, hM⟩
  refine ⟨2 * M, ?_⟩
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  calc
    |g x - g y| ≤ |g x| + |g y| := abs_sub _ _
    _ ≤ M + M := add_le_add (hM x hx) (hM y hy)
    _ = 2 * M := by ring

/-- Continuity of `g` on a compact set `E` implies the pairwise difference set defining `osc g E`
is bounded above. -/
theorem osc_bddAbove_of_compact_continuousOn {g : ℝ → ℝ} {E : Set ℝ} (hE : IsCompact E)
    (hg : ContinuousOn g E) :
    BddAbove (Set.image (fun p : ℝ × ℝ ↦ |g p.1 - g p.2|) (E ×ˢ E)) := by
  rcases (hE.image_of_continuousOn hg).isBounded.subset_closedBall_lt 0 0 with ⟨R, _, hR⟩
  refine osc_bddAbove_of_bounded ⟨R, fun x hx ↦ ?_⟩
  have hx' : g x ∈ Metric.closedBall (0 : ℝ) R := hR ⟨x, hx, rfl⟩
  simpa [Metric.mem_closedBall, Real.dist_eq] using hx'

/-- Upper bound for `osc g E` from a uniform pairwise bound `0 ≤ M`. -/
theorem osc_le {g : ℝ → ℝ} {E : Set ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x ∈ E, ∀ x' ∈ E, |g x - g x'| ≤ M) : osc g E ≤ M := by
  rcases E.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simpa using hM
  · rw [osc_def]
    refine csSup_le (Set.Nonempty.image _ ⟨(x₀, x₀), hx₀, hx₀⟩) ?_
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact h x hx y hy

/-- Any two points in `E` satisfy `|g x - g x'| ≤ osc g E` when the difference set is bounded
above. -/
theorem abs_sub_le_osc {g : ℝ → ℝ} {E : Set ℝ}
    (hbdd : BddAbove (Set.image (fun p : ℝ × ℝ ↦ |g p.1 - g p.2|) (E ×ˢ E)))
    {x x' : ℝ} (hx : x ∈ E) (hx' : x' ∈ E) : |g x - g x'| ≤ osc g E := by
  rw [osc_def]
  exact le_csSup hbdd ⟨(x, x'), ⟨hx, hx'⟩, rfl⟩

/-- Monotonicity of oscillation under subset inclusion when the larger set has bounded
oscillation. -/
theorem osc_mono {g : ℝ → ℝ} {E₁ E₂ : Set ℝ} (hE : E₁ ⊆ E₂)
    (hbdd : BddAbove (Set.image (fun p : ℝ × ℝ ↦ |g p.1 - g p.2|) (E₂ ×ˢ E₂))) :
    osc g E₁ ≤ osc g E₂ := by
  rcases E₁.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp [osc_nonneg]
  · rw [osc_def, osc_def]
    exact csSup_le_csSup hbdd (Set.Nonempty.image _ ⟨(x₀, x₀), hx₀, hx₀⟩)
      (Set.image_mono (Set.prod_mono hE hE))

/-- Subadditivity of oscillation under pointwise addition. -/
theorem osc_add_le {g₁ g₂ : ℝ → ℝ} {E : Set ℝ}
    (hbdd₁ : BddAbove (Set.image (fun p : ℝ × ℝ ↦ |g₁ p.1 - g₁ p.2|) (E ×ˢ E)))
    (hbdd₂ : BddAbove (Set.image (fun p : ℝ × ℝ ↦ |g₂ p.1 - g₂ p.2|) (E ×ˢ E))) :
    osc (fun x ↦ g₁ x + g₂ x) E ≤ osc g₁ E + osc g₂ E := by
  refine osc_le (add_nonneg (osc_nonneg g₁ E) (osc_nonneg g₂ E)) fun x hx y hy ↦ ?_
  calc
    |(g₁ x + g₂ x) - (g₁ y + g₂ y)| = |(g₁ x - g₁ y) + (g₂ x - g₂ y)| := by ring_nf
    _ ≤ |g₁ x - g₁ y| + |g₂ x - g₂ y| := abs_add_le _ _
    _ ≤ osc g₁ E + osc g₂ E :=
        add_le_add (abs_sub_le_osc hbdd₁ hx hy) (abs_sub_le_osc hbdd₂ hx hy)

/-- Negation invariance of oscillation. -/
theorem osc_neg (g : ℝ → ℝ) (E : Set ℝ) : osc (fun x ↦ -g x) E = osc g E := by
  simp only [osc_def]
  congr 1
  ext z
  simp only [Set.mem_image]
  constructor <;> rintro ⟨p, hp, rfl⟩ <;> refine ⟨p, hp, ?_⟩
  · rw [show -g p.1 - -g p.2 = -(g p.1 - g p.2) by ring, abs_neg]
  · rw [show -g p.1 - -g p.2 = -(g p.1 - g p.2) by ring, abs_neg]

/-- The range diameter `sSup (g '' E) - sInf (g '' E)` is bounded above by `osc g E` for a
nonempty bounded image `g '' E`. -/
theorem sSup_sub_sInf_le_osc {g : ℝ → ℝ} {E : Set ℝ} (hE : E.Nonempty)
    (hup : BddAbove (g '' E)) (hlo : BddBelow (g '' E)) :
    sSup (g '' E) - sInf (g '' E) ≤ osc g E := by
  rcases hup with ⟨M₁, hM₁⟩
  rcases hlo with ⟨M₀, hM₀⟩
  have hbdd : BddAbove (Set.image (fun p : ℝ × ℝ ↦ |g p.1 - g p.2|) (E ×ˢ E)) := by
    refine osc_bddAbove_of_bounded ⟨max |M₀| |M₁|, fun x hx ↦ abs_le.mpr ⟨?_, ?_⟩⟩
    · have h1 : M₀ ≤ g x := hM₀ ⟨x, hx, rfl⟩
      linarith [neg_abs_le M₀, le_max_left |M₀| |M₁|]
    · have h2 : g x ≤ M₁ := hM₁ ⟨x, hx, rfl⟩
      linarith [le_abs_self M₁, le_max_right |M₀| |M₁|]
  have hle_y : ∀ y ∈ E, sSup (g '' E) - osc g E ≤ g y := by
    intro y hy
    have hsup : sSup (g '' E) ≤ g y + osc g E := by
      refine csSup_le (hE.image g) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hxy : g x - g y ≤ osc g E := (le_abs_self _).trans (abs_sub_le_osc hbdd hx hy)
      linarith
    linarith
  have hinf : sSup (g '' E) - osc g E ≤ sInf (g '' E) := by
    refine le_csInf (hE.image g) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hle_y y hy
  linarith

/-- Oscillation bound for a Lipschitz function on an interval `[a, b]`. -/
theorem osc_le_mul_diam_of_lipschitz {g : ℝ → ℝ} {E : Set ℝ} {a b L : ℝ}
    (hab : a ≤ b) (hE : E ⊆ Set.Icc a b) (hL : 0 ≤ L)
    (hg : ∀ x ∈ Set.Icc a b, ∀ x' ∈ Set.Icc a b, |g x - g x'| ≤ L * |x - x'|) :
    osc g E ≤ L * (b - a) := by
  refine osc_le (mul_nonneg hL (sub_nonneg.mpr hab)) fun x hx x' hx' ↦ ?_
  have hxI := hE hx
  have hx'I := hE hx'
  have hdiff : |x - x'| ≤ b - a := abs_sub_le_iff.mpr ⟨by linarith [hxI.2, hx'I.1],
    by linarith [hxI.1, hx'I.2]⟩
  exact (hg x hxI x' hx'I).trans (mul_le_mul_of_nonneg_left hdiff hL)

end Oscillation

/-! ### Mesh Covering Oscillation Lemma (`lem:osci`) and Unaligned Counterexample -/

section LemOsci

/-- Repaired oscillation covering bound on a mesh-aligned interval `[k * r, (k + 1) * r]` assuming
`g` is bounded on `E`. -/
theorem meshCoverNumber_funcGraph_aligned_le_of_bdd (k : ℤ) {r : ℝ} (hr : 0 < r) (g : ℝ → ℝ)
    {E : Set ℝ} (hE : E ⊆ Set.Icc ((k : ℝ) * r) (((k : ℝ) + 1) * r))
    (hbdd : ∃ a' b' : ℝ, ∀ x ∈ E, a' ≤ g x ∧ g x ≤ b') :
    (meshCoverNumber r (funcGraph g E) : ℝ≥0∞) ≤ ENNReal.ofReal (osc g E / r + 2) := by
  rcases E.eq_empty_or_nonempty with rfl | hE_ne
  · have hgraph : funcGraph g (∅ : Set ℝ) = ∅ := by
      ext p
      simp [mem_funcGraph_iff]
    rw [hgraph, meshCoverNumber_empty]
    simp
  · rcases hbdd with ⟨a₀, b₀, hbdd⟩
    let a : ℝ := sInf (g '' E)
    let b' : ℝ := sSup (g '' E)
    have hne_img : (g '' E).Nonempty := hE_ne.image g
    have hup : BddAbove (g '' E) := ⟨b₀, by rintro _ ⟨x, hx, rfl⟩; exact (hbdd x hx).2⟩
    have hlo : BddBelow (g '' E) := ⟨a₀, by rintro _ ⟨x, hx, rfl⟩; exact (hbdd x hx).1⟩
    have hab : a ≤ b' := by
      rcases hE_ne with ⟨x₀, hx₀⟩
      exact (csInf_le hlo ⟨x₀, hx₀, rfl⟩).trans (le_csSup hup ⟨x₀, hx₀, rfl⟩)
    have hsub : funcGraph g E ⊆ {p : EuclideanSpace ℝ (Fin 2) |
        (k : ℝ) * r ≤ p 0 ∧ p 0 ≤ ((k : ℝ) + 1) * r ∧ a ≤ p 1 ∧ p 1 ≤ b'} := by
      intro p hp
      rw [mem_funcGraph_iff] at hp
      have hp0 := hE hp.1
      have hp1 : g (p 0) ∈ g '' E := ⟨p 0, hp.1, rfl⟩
      refine ⟨hp0.1, hp0.2, ?_, ?_⟩
      · rw [hp.2]
        exact csInf_le hlo hp1
      · rw [hp.2]
        exact le_csSup hup hp1
    have hcov_strip := meshCoverNumber_aligned_strip_le hr k hab
    have hcov_mono : (meshCoverNumber r (funcGraph g E) : ℝ≥0∞) ≤
        ENNReal.ofReal ((b' - a) / r + 2) :=
      (ENat.toENNReal_mono (meshCoverNumber_mono hsub)).trans hcov_strip
    have hosc_ge : b' - a ≤ osc g E := sSup_sub_sInf_le_osc hE_ne hup hlo
    have hdiv_le : (b' - a) / r + 2 ≤ osc g E / r + 2 :=
      add_le_add (div_le_div_of_nonneg_right hosc_ge hr.le) le_rfl
    exact hcov_mono.trans (ENNReal.ofReal_le_ofReal hdiv_le)

/-- Repaired oscillation covering bound on a mesh-aligned interval `[k * r, (k + 1) * r]` assuming
continuity of `g` on the aligned interval. -/
theorem meshCoverNumber_funcGraph_aligned_le (k : ℤ) {r : ℝ} (hr : 0 < r) (g : ℝ → ℝ)
    {E : Set ℝ} (hE : E ⊆ Set.Icc ((k : ℝ) * r) (((k : ℝ) + 1) * r))
    (hg : ContinuousOn g (Set.Icc ((k : ℝ) * r) (((k : ℝ) + 1) * r))) :
    (meshCoverNumber r (funcGraph g E) : ℝ≥0∞) ≤ ENNReal.ofReal (osc g E / r + 2) := by
  rcases (isCompact_Icc.image_of_continuousOn hg).isBounded.subset_closedBall_lt 0 0 with
    ⟨R, _, hR⟩
  refine meshCoverNumber_funcGraph_aligned_le_of_bdd k hr g hE ⟨-R, R, fun x hx ↦ ?_⟩
  have hx' : g x ∈ Metric.closedBall (0 : ℝ) R := hR ⟨x, hE hx, rfl⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx'
  exact abs_le.mp hx'

/-- Repaired general oscillation covering bound on `[d, d + r]`: covering the graph over an
unaligned interval of length `r` requires at most `2 * (osc g [d, d + r] / r + 2)` mesh squares. -/
theorem meshCoverNumber_funcGraph_Icc_le (d : ℝ) {r : ℝ} (hr : 0 < r) (g : ℝ → ℝ)
    (hg : ContinuousOn g (Set.Icc d (d + r))) :
    (meshCoverNumber r (funcGraph g (Set.Icc d (d + r))) : ℝ≥0∞) ≤
      ENNReal.ofReal (2 * (osc g (Set.Icc d (d + r)) / r + 2)) := by
  let k : ℤ := ⌊d / r⌋
  let E : Set ℝ := Set.Icc d (d + r)
  let I₁ : Set ℝ := Set.Icc ((k : ℝ) * r) (((k : ℝ) + 1) * r)
  let I₂ : Set ℝ := Set.Icc (((k + 1 : ℤ) : ℝ) * r) ((((k + 1 : ℤ) : ℝ) + 1) * r)
  let E₁ : Set ℝ := E ∩ I₁
  let E₂ : Set ℝ := E ∩ I₂
  have hk_le : (k : ℝ) * r ≤ d := (le_div_iff₀ hr).mp (Int.floor_le (d / r))
  have hk_lt : d + r < ((k : ℝ) + 2) * r := by
    have hlt : d / r < (k : ℝ) + 1 := Int.lt_floor_add_one (d / r)
    have hlt' : d < ((k : ℝ) + 1) * r := (div_lt_iff₀ hr).mp hlt
    linarith
  have hsub_graph : funcGraph g E ⊆ funcGraph g E₁ ∪ funcGraph g E₂ := by
    intro p hp
    rw [mem_funcGraph_iff] at hp
    rcases le_or_gt (p 0) (((k : ℝ) + 1) * r) with hle | hgt
    · left
      rw [mem_funcGraph_iff]
      exact ⟨⟨hp.1, hk_le.trans hp.1.1, hle⟩, hp.2⟩
    · right
      rw [mem_funcGraph_iff]
      refine ⟨⟨hp.1, ?_, ?_⟩, hp.2⟩
      · push_cast
        exact hgt.le
      · push_cast
        linarith [hp.1.2, hk_lt]
  rcases (isCompact_Icc.image_of_continuousOn hg).isBounded.subset_closedBall_lt 0 0 with
    ⟨R, _, hR⟩
  have hbdd_E : ∀ x ∈ E, -R ≤ g x ∧ g x ≤ R := fun x hx ↦ by
    have hx' : g x ∈ Metric.closedBall (0 : ℝ) R := hR ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx'
    exact abs_le.mp hx'
  have hcov₁ : (meshCoverNumber r (funcGraph g E₁) : ℝ≥0∞) ≤
      ENNReal.ofReal (osc g E₁ / r + 2) :=
    meshCoverNumber_funcGraph_aligned_le_of_bdd k hr g Set.inter_subset_right
      ⟨-R, R, fun x hx ↦ hbdd_E x hx.1⟩
  have hcov₂ : (meshCoverNumber r (funcGraph g E₂) : ℝ≥0∞) ≤
      ENNReal.ofReal (osc g E₂ / r + 2) :=
    meshCoverNumber_funcGraph_aligned_le_of_bdd (k + 1) hr g Set.inter_subset_right
      ⟨-R, R, fun x hx ↦ hbdd_E x hx.1⟩
  have hosc_bdd : BddAbove (Set.image (fun p : ℝ × ℝ ↦ |g p.1 - g p.2|) (E ×ˢ E)) :=
    osc_bddAbove_of_compact_continuousOn isCompact_Icc hg
  have hosc₁ : osc g E₁ ≤ osc g E := osc_mono Set.inter_subset_left hosc_bdd
  have hosc₂ : osc g E₂ ≤ osc g E := osc_mono Set.inter_subset_left hosc_bdd
  have hnonneg : 0 ≤ osc g E / r + 2 := by
    have h0 := osc_nonneg g E
    positivity
  calc
    (meshCoverNumber r (funcGraph g E) : ℝ≥0∞)
      ≤ (meshCoverNumber r (funcGraph g E₁ ∪ funcGraph g E₂) : ℝ≥0∞) :=
          ENat.toENNReal_mono (meshCoverNumber_mono hsub_graph)
    _ ≤ (meshCoverNumber r (funcGraph g E₁) + meshCoverNumber r (funcGraph g E₂) : ℕ∞) :=
          ENat.toENNReal_mono (meshCoverNumber_union_le r _ _)
    _ = (meshCoverNumber r (funcGraph g E₁) : ℝ≥0∞) +
          (meshCoverNumber r (funcGraph g E₂) : ℝ≥0∞) := by push_cast; rfl
    _ ≤ ENNReal.ofReal (osc g E₁ / r + 2) + ENNReal.ofReal (osc g E₂ / r + 2) :=
          add_le_add hcov₁ hcov₂
    _ ≤ ENNReal.ofReal (osc g E / r + 2) + ENNReal.ofReal (osc g E / r + 2) :=
          add_le_add
            (ENNReal.ofReal_le_ofReal (add_le_add (div_le_div_of_nonneg_right hosc₁ hr.le) le_rfl))
            (ENNReal.ofReal_le_ofReal (add_le_add (div_le_div_of_nonneg_right hosc₂ hr.le) le_rfl))
    _ = ENNReal.ofReal ((osc g E / r + 2) + (osc g E / r + 2)) :=
          (ENNReal.ofReal_add hnonneg hnonneg).symm
    _ = ENNReal.ofReal (2 * (osc g E / r + 2)) := by ring_nf

/-- Counterexample showing that the literal oscillation covering bound `osc g [d, d + r] / r + 2`
fails when `[d, d + r]` is not aligned to the `r`-mesh: for `d = 1 / 2`, `r = 1`, and a tent
function of oscillation `2`, the RHS is `4` while the `1`-mesh covering number is at least `6`. -/
theorem counterexample_lem_osci_unaligned :
    ∃ (d r : ℝ) (g : ℝ → ℝ),
      0 < r ∧ ContinuousOn g (Set.Icc d (d + r)) ∧
      ENNReal.ofReal (osc g (Set.Icc d (d + r)) / r + 2) <
        (meshCoverNumber r (funcGraph g (Set.Icc d (d + r))) : ℝ≥0∞) := by
  let d : ℝ := 1 / 2
  let r : ℝ := 1
  let g : ℝ → ℝ := fun x ↦ 1 / 2 + 2 * (1 - |2 * x - 2|)
  refine ⟨d, r, g, by norm_num, ?_, ?_⟩
  · have hcont : Continuous g := by
      refine continuous_const.add (continuous_const.mul (continuous_const.sub ?_))
      exact continuous_abs.comp ((continuous_const.mul continuous_id).sub continuous_const)
    exact hcont.continuousOn
  · have hosc_le : osc g (Set.Icc d (d + r)) ≤ 2 := by
      refine osc_le (by norm_num) fun x hx x' hx' ↦ ?_
      have hx1 : 1 / 2 ≤ x ∧ x ≤ 3 / 2 := by
        dsimp [d, r] at hx
        exact ⟨hx.1, by linarith [hx.2]⟩
      have hx'1 : 1 / 2 ≤ x' ∧ x' ≤ 3 / 2 := by
        dsimp [d, r] at hx'
        exact ⟨hx'.1, by linarith [hx'.2]⟩
      have hx_rng : 1 / 2 ≤ g x ∧ g x ≤ 5 / 2 := by
        have habs : |2 * x - 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hnn : 0 ≤ |2 * x - 2| := abs_nonneg _
        exact ⟨by dsimp [g]; linarith, by dsimp [g]; linarith⟩
      have hx'_rng : 1 / 2 ≤ g x' ∧ g x' ≤ 5 / 2 := by
        have habs : |2 * x' - 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hnn : 0 ≤ |2 * x' - 2| := abs_nonneg _
        exact ⟨by dsimp [g]; linarith, by dsimp [g]; linarith⟩
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hrhs_le : ENNReal.ofReal (osc g (Set.Icc d (d + r)) / r + 2) ≤ 4 := by
      have h1 : osc g (Set.Icc d (d + r)) / r + 2 ≤ 4 := by
        have hr_eq : r = 1 := rfl
        rw [hr_eq, div_one]
        linarith
      exact (ENNReal.ofReal_le_ofReal h1).trans_eq (by norm_num)
    let pts : Fin 6 → EuclideanSpace ℝ (Fin 2) := ![
      euclideanPair (9 / 16) (3 / 4),
      euclideanPair (3 / 4) (3 / 2),
      euclideanPair (15 / 16) (9 / 4),
      euclideanPair (23 / 16) (3 / 4),
      euclideanPair (5 / 4) (3 / 2),
      euclideanPair (17 / 16) (9 / 4)
    ]
    let idx : Fin 6 → (Fin 2 → ℤ) := ![
      ![0, 0], ![0, 1], ![0, 2], ![1, 0], ![1, 1], ![1, 2]
    ]
    have hpts : ∀ i : Fin 6, pts i ∈ funcGraph g (Set.Icc d (d + r)) := by
      intro i
      rw [mem_funcGraph_iff]
      fin_cases i <;>
        refine ⟨⟨by simp [pts, d]; norm_num, by simp [pts, d, r]; norm_num⟩, ?_⟩ <;>
        simp [pts, g] <;> norm_num
    have hint : ∀ i : Fin 6, ∀ k : Fin 2,
        (idx i k : ℝ) * r < pts i k ∧ pts i k < ((idx i k : ℝ) + 1) * r := by
      intro i k
      fin_cases i <;> fin_cases k <;> simp [pts, idx, r] <;> norm_num
    have hinj : Function.Injective idx := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [idx] at hij ⊢
    have h6_le : (6 : ℝ≥0∞) ≤ (meshCoverNumber r (funcGraph g (Set.Icc d (d + r))) : ℝ≥0∞) := by
      simpa using ENat.toENNReal_mono
        (card_le_meshCoverNumber_of_open_squares (by norm_num : (0 : ℝ) < r) pts idx hpts hint hinj)
    exact lt_of_le_of_lt hrhs_le (lt_of_lt_of_le (by norm_num : (4 : ℝ≥0∞) < 6) h6_le)

end LemOsci

/-! ### Key Covering Lemma (`lem:tkey-new`) and `etaLimsup` Counterexample -/

section LemKey

private lemma seq_mono_of_step {t : ℕ → ℝ} {K : ℕ} (ht : ∀ k < K, t k ≤ t (k + 1))
    {i j : ℕ} (hij : i ≤ j) (hjK : j ≤ K) : t i ≤ t j := by
  induction j with
  | zero =>
      have hi : i = 0 := Nat.le_zero.mp hij
      subst hi
      exact le_rfl
  | succ j ih =>
      rcases Nat.eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · have hij' : i ≤ j := Nat.lt_succ_iff.mp hlt
        exact (ih hij' (Nat.le_of_succ_le hjK)).trans (ht j (Nat.lt_of_succ_le hjK))

private lemma monotoneOn_clamp {H : ℝ → ℝ} {S : Set ℝ} {y w : ℝ}
    (hmono : MonotoneOn H S) :
    MonotoneOn (fun x ↦ max (y - w) (min (y + w) (H x))) S := by
  intro x hx x' hx' hxx'
  exact max_le_max_left (y - w) (min_le_min_left (y + w) (hmono hx hx' hxx'))

private lemma antitoneOn_clamp {H : ℝ → ℝ} {S : Set ℝ} {y w : ℝ}
    (hanti : AntitoneOn H S) :
    AntitoneOn (fun x ↦ max (y - w) (min (y + w) (H x))) S := by
  intro x hx x' hx' hxx'
  exact max_le_max_left (y - w) (min_le_min_left (y + w) (hanti hx hx' hxx'))

private lemma osc_eq_clamp_inter {H : ℝ → ℝ} {A D : Set ℝ} {y w : ℝ}
    (hD : ∀ x ∈ D, |H x - y| ≤ w) :
    osc H (A ∩ D) = osc (fun x ↦ max (y - w) (min (y + w) (H x))) (A ∩ D) := by
  have hclamp : ∀ x ∈ D, max (y - w) (min (y + w) (H x)) = H x := fun x hx ↦ by
    have hxy := abs_le.mp (hD x hx)
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  simp only [osc_def]
  congr 1
  ext z
  simp only [Set.mem_image]
  constructor <;> rintro ⟨p, hp, rfl⟩ <;> refine ⟨p, hp, ?_⟩
  · rw [hclamp p.1 hp.1.2, hclamp p.2 hp.2.2]
  · rw [hclamp p.1 hp.1.2, hclamp p.2 hp.2.2]

private lemma sum_osc_clamped_monotone {K : ℕ} {t : ℕ → ℝ}
    (ht : ∀ k < K, t k ≤ t (k + 1)) {H : ℝ → ℝ} {D : Set ℝ} {y w : ℝ} (hw : 0 ≤ w)
    (hD : ∀ x ∈ D, |H x - y| ≤ w) (hmono : MonotoneOn H (Set.Icc (t 0) (t K))) :
    ∑ k ∈ Finset.range K, osc H (Set.Icc (t k) (t (k + 1)) ∩ D) ≤ 2 * w := by
  let φ : ℝ → ℝ := fun x ↦ max (y - w) (min (y + w) (H x))
  have hφ_mono : MonotoneOn φ (Set.Icc (t 0) (t K)) := monotoneOn_clamp hmono
  have hφ_rng : ∀ x : ℝ, y - w ≤ φ x ∧ φ x ≤ y + w := fun x ↦
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hterm : ∀ k ∈ Finset.range K,
      osc H (Set.Icc (t k) (t (k + 1)) ∩ D) ≤ φ (t (k + 1)) - φ (t k) := by
    intro k hk
    have hkK : k < K := Finset.mem_range.mp hk
    rw [osc_eq_clamp_inter hD]
    have htk0 : t 0 ≤ t k := seq_mono_of_step ht (Nat.zero_le k) hkK.le
    have htk1 : t (k + 1) ≤ t K := seq_mono_of_step ht hkK le_rfl
    have htk_le : t k ≤ t (k + 1) := ht k hkK
    have htk_mem : t k ∈ Set.Icc (t 0) (t K) := ⟨htk0, htk_le.trans htk1⟩
    have htk1_mem : t (k + 1) ∈ Set.Icc (t 0) (t K) := ⟨htk0.trans htk_le, htk1⟩
    have hnonneg : 0 ≤ φ (t (k + 1)) - φ (t k) :=
      sub_nonneg.mpr (hφ_mono htk_mem htk1_mem htk_le)
    refine osc_le hnonneg fun x hx x' hx' ↦ ?_
    have hx_mem : x ∈ Set.Icc (t 0) (t K) :=
      ⟨htk0.trans hx.1.1, hx.1.2.trans htk1⟩
    have hx'_mem : x' ∈ Set.Icc (t 0) (t K) :=
      ⟨htk0.trans hx'.1.1, hx'.1.2.trans htk1⟩
    have hx_lo : φ (t k) ≤ φ x := hφ_mono htk_mem hx_mem hx.1.1
    have hx_hi : φ x ≤ φ (t (k + 1)) := hφ_mono hx_mem htk1_mem hx.1.2
    have hx'_lo : φ (t k) ≤ φ x' := hφ_mono htk_mem hx'_mem hx'.1.1
    have hx'_hi : φ x' ≤ φ (t (k + 1)) := hφ_mono hx'_mem htk1_mem hx'.1.2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsum : ∑ k ∈ Finset.range K, (φ (t (k + 1)) - φ (t k)) = φ (t K) - φ (t 0) :=
    Finset.sum_range_sub (fun k ↦ φ (t k)) K
  have h0 := hφ_rng (t 0)
  have hK := hφ_rng (t K)
  calc
    ∑ k ∈ Finset.range K, osc H (Set.Icc (t k) (t (k + 1)) ∩ D)
      ≤ ∑ k ∈ Finset.range K, (φ (t (k + 1)) - φ (t k)) := Finset.sum_le_sum hterm
    _ = φ (t K) - φ (t 0) := hsum
    _ ≤ 2 * w := by linarith

private lemma sum_Ico_sub_rev {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Ico a b, (f k - f (k + 1)) = f a - f b := by
  have h := Finset.sum_Ico_sub (f := f) hab
  calc
    ∑ k ∈ Finset.Ico a b, (f k - f (k + 1))
      = -(∑ k ∈ Finset.Ico a b, (f (k + 1) - f k)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = -(f b - f a) := by rw [h]
    _ = f a - f b := by ring

private lemma sum_osc_clamped_peak {K : ℕ} (hK : 1 ≤ K) {t : ℕ → ℝ}
    (ht : ∀ k < K, t k ≤ t (k + 1)) {mid : ℝ} (hmid_lo : t 0 ≤ mid) (hmid_hi : mid ≤ t K)
    {H : ℝ → ℝ} {D : Set ℝ} {y w : ℝ} (hw : 0 ≤ w) (hD : ∀ x ∈ D, |H x - y| ≤ w)
    (hmono : MonotoneOn H (Set.Icc (t 0) mid)) (hanti : AntitoneOn H (Set.Icc mid (t K))) :
    ∑ k ∈ Finset.range K, osc H (Set.Icc (t k) (t (k + 1)) ∩ D) ≤ 4 * w := by
  let S : Finset ℕ := (Finset.range K).filter (fun k ↦ t k ≤ mid)
  have h0_mem : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hK, hmid_lo⟩
  let k₀ : ℕ := S.max' ⟨0, h0_mem⟩
  have hk₀_mem : k₀ ∈ S := S.max'_mem ⟨0, h0_mem⟩
  have hk₀_lt : k₀ < K := (Finset.mem_filter.mp hk₀_mem).1 |> Finset.mem_range.mp
  have hk₀_le : t k₀ ≤ mid := (Finset.mem_filter.mp hk₀_mem).2
  have hk₀1_ge : mid ≤ t (k₀ + 1) := by
    by_cases hlt : k₀ + 1 < K
    · by_contra hnot
      have hmem : k₀ + 1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, (not_le.mp hnot).le⟩
      have hle := S.le_max' (k₀ + 1) hmem
      omega
    · have heq : k₀ + 1 = K := by omega
      rw [heq]
      exact hmid_hi
  let φ : ℝ → ℝ := fun x ↦ max (y - w) (min (y + w) (H x))
  have hφ_mono : MonotoneOn φ (Set.Icc (t 0) mid) := monotoneOn_clamp hmono
  have hφ_anti : AntitoneOn φ (Set.Icc mid (t K)) := antitoneOn_clamp hanti
  have hφ_rng : ∀ x : ℝ, y - w ≤ φ x ∧ φ x ≤ y + w := fun x ↦
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hleft : ∑ k ∈ Finset.range k₀, osc H (Set.Icc (t k) (t (k + 1)) ∩ D) ≤
      φ (t k₀) - φ (t 0) := by
    have hterm : ∀ k ∈ Finset.range k₀,
        osc H (Set.Icc (t k) (t (k + 1)) ∩ D) ≤ φ (t (k + 1)) - φ (t k) := by
      intro k hk
      have hkk₀ : k < k₀ := Finset.mem_range.mp hk
      have hkK : k < K := hkk₀.trans hk₀_lt
      rw [osc_eq_clamp_inter hD]
      have htk0 : t 0 ≤ t k := seq_mono_of_step ht (Nat.zero_le k) hkK.le
      have htk1 : t (k + 1) ≤ t k₀ := seq_mono_of_step ht hkk₀ hk₀_lt.le
      have htk_le : t k ≤ t (k + 1) := ht k hkK
      have htk_mem : t k ∈ Set.Icc (t 0) mid := ⟨htk0, (htk_le.trans htk1).trans hk₀_le⟩
      have htk1_mem : t (k + 1) ∈ Set.Icc (t 0) mid :=
        ⟨htk0.trans htk_le, htk1.trans hk₀_le⟩
      have hnonneg : 0 ≤ φ (t (k + 1)) - φ (t k) :=
        sub_nonneg.mpr (hφ_mono htk_mem htk1_mem htk_le)
      refine osc_le hnonneg fun x hx x' hx' ↦ ?_
      have hx_mem : x ∈ Set.Icc (t 0) mid :=
        ⟨htk0.trans hx.1.1, (hx.1.2.trans htk1).trans hk₀_le⟩
      have hx'_mem : x' ∈ Set.Icc (t 0) mid :=
        ⟨htk0.trans hx'.1.1, (hx'.1.2.trans htk1).trans hk₀_le⟩
      have hx_lo : φ (t k) ≤ φ x := hφ_mono htk_mem hx_mem hx.1.1
      have hx_hi : φ x ≤ φ (t (k + 1)) := hφ_mono hx_mem htk1_mem hx.1.2
      have hx'_lo : φ (t k) ≤ φ x' := hφ_mono htk_mem hx'_mem hx'.1.1
      have hx'_hi : φ x' ≤ φ (t (k + 1)) := hφ_mono hx'_mem htk1_mem hx'.1.2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact (Finset.sum_le_sum hterm).trans_eq (Finset.sum_range_sub (fun k ↦ φ (t k)) k₀)
  have hmid_term : osc H (Set.Icc (t k₀) (t (k₀ + 1)) ∩ D) ≤
      φ mid - min (φ (t k₀)) (φ (t (k₀ + 1))) := by
    rw [osc_eq_clamp_inter hD]
    have htk₀_0 : t 0 ≤ t k₀ := seq_mono_of_step ht (Nat.zero_le k₀) hk₀_lt.le
    have htk₀1_K : t (k₀ + 1) ≤ t K := seq_mono_of_step ht hk₀_lt le_rfl
    have htk₀_mem : t k₀ ∈ Set.Icc (t 0) mid := ⟨htk₀_0, hk₀_le⟩
    have hmid_mem₁ : mid ∈ Set.Icc (t 0) mid := ⟨hmid_lo, le_rfl⟩
    have hmid_mem₂ : mid ∈ Set.Icc mid (t K) := ⟨le_rfl, hmid_hi⟩
    have htk₀1_mem : t (k₀ + 1) ∈ Set.Icc mid (t K) := ⟨hk₀1_ge, htk₀1_K⟩
    have hnonneg : 0 ≤ φ mid - min (φ (t k₀)) (φ (t (k₀ + 1))) := by
      have h1 : φ (t k₀) ≤ φ mid := hφ_mono htk₀_mem hmid_mem₁ hk₀_le
      linarith [min_le_left (φ (t k₀)) (φ (t (k₀ + 1)))]
    refine osc_le hnonneg fun x hx x' hx' ↦ ?_
    have hbound : ∀ z ∈ Set.Icc (t k₀) (t (k₀ + 1)),
        min (φ (t k₀)) (φ (t (k₀ + 1))) ≤ φ z ∧ φ z ≤ φ mid := fun z hz ↦ by
      rcases le_total z mid with hzm | hmz
      · have hz_mem : z ∈ Set.Icc (t 0) mid := ⟨htk₀_0.trans hz.1, hzm⟩
        have h1 : φ (t k₀) ≤ φ z := hφ_mono htk₀_mem hz_mem hz.1
        have h2 : φ z ≤ φ mid := hφ_mono hz_mem hmid_mem₁ hzm
        exact ⟨(min_le_left _ _).trans h1, h2⟩
      · have hz_mem : z ∈ Set.Icc mid (t K) := ⟨hmz, hz.2.trans htk₀1_K⟩
        have h1 : φ (t (k₀ + 1)) ≤ φ z := hφ_anti hz_mem htk₀1_mem hz.2
        have h2 : φ z ≤ φ mid := hφ_anti hmid_mem₂ hz_mem hmz
        exact ⟨(min_le_right _ _).trans h1, h2⟩
    have hx_b := hbound x hx.1
    have hx'_b := hbound x' hx'.1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hright : ∑ k ∈ Finset.Ico (k₀ + 1) K, osc H (Set.Icc (t k) (t (k + 1)) ∩ D) ≤
      φ (t (k₀ + 1)) - φ (t K) := by
    have hterm : ∀ k ∈ Finset.Ico (k₀ + 1) K,
        osc H (Set.Icc (t k) (t (k + 1)) ∩ D) ≤ φ (t k) - φ (t (k + 1)) := by
      intro k hk
      have hk_ge : k₀ + 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hk_lt : k < K := (Finset.mem_Ico.mp hk).2
      rw [osc_eq_clamp_inter hD]
      have htk0 : t (k₀ + 1) ≤ t k := seq_mono_of_step ht hk_ge hk_lt.le
      have htk1 : t (k + 1) ≤ t K := seq_mono_of_step ht hk_lt le_rfl
      have htk_le : t k ≤ t (k + 1) := ht k hk_lt
      have htk_mem : t k ∈ Set.Icc mid (t K) := ⟨hk₀1_ge.trans htk0, htk_le.trans htk1⟩
      have htk1_mem : t (k + 1) ∈ Set.Icc mid (t K) :=
        ⟨hk₀1_ge.trans (htk0.trans htk_le), htk1⟩
      have hnonneg : 0 ≤ φ (t k) - φ (t (k + 1)) :=
        sub_nonneg.mpr (hφ_anti htk_mem htk1_mem htk_le)
      refine osc_le hnonneg fun x hx x' hx' ↦ ?_
      have hx_mem : x ∈ Set.Icc mid (t K) :=
        ⟨hk₀1_ge.trans (htk0.trans hx.1.1), hx.1.2.trans htk1⟩
      have hx'_mem : x' ∈ Set.Icc mid (t K) :=
        ⟨hk₀1_ge.trans (htk0.trans hx'.1.1), hx'.1.2.trans htk1⟩
      have hx_lo : φ (t (k + 1)) ≤ φ x := hφ_anti hx_mem htk1_mem hx.1.2
      have hx_hi : φ x ≤ φ (t k) := hφ_anti htk_mem hx_mem hx.1.1
      have hx'_lo : φ (t (k + 1)) ≤ φ x' := hφ_anti hx'_mem htk1_mem hx'.1.2
      have hx'_hi : φ x' ≤ φ (t k) := hφ_anti htk_mem hx'_mem hx'.1.1
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact (Finset.sum_le_sum hterm).trans_eq (sum_Ico_sub_rev hk₀_lt (fun k ↦ φ (t k)))
  have hsplit : ∑ k ∈ Finset.range K, osc H (Set.Icc (t k) (t (k + 1)) ∩ D) =
      (∑ k ∈ Finset.range k₀, osc H (Set.Icc (t k) (t (k + 1)) ∩ D)) +
        osc H (Set.Icc (t k₀) (t (k₀ + 1)) ∩ D) +
        (∑ k ∈ Finset.Ico (k₀ + 1) K, osc H (Set.Icc (t k) (t (k + 1)) ∩ D)) := by
    rw [← Finset.sum_range_add_sum_Ico _ hk₀_lt.le, add_assoc]
    congr 1
    exact Finset.sum_eq_sum_Ico_succ_bot hk₀_lt _
  have h0 := hφ_rng (t 0)
  have hK' := hφ_rng (t K)
  have hm := hφ_rng mid
  have h1 := hφ_rng (t k₀)
  have h2 := hφ_rng (t (k₀ + 1))
  rw [hsplit]
  rcases le_total (φ (t k₀)) (φ (t (k₀ + 1))) with huv | huv
  · have hmin : min (φ (t k₀)) (φ (t (k₀ + 1))) = φ (t k₀) := min_eq_left huv
    rw [hmin] at hmid_term
    linarith
  · have hmin : min (φ (t k₀)) (φ (t (k₀ + 1))) = φ (t (k₀ + 1)) := min_eq_right huv
    rw [hmin] at hmid_term
    linarith

private lemma monotoneOn_piecewise_affine {a mid b_end α₁ β₁ α₂ β₂ : ℝ} {H : ℝ → ℝ}
    (h1 : ∀ x ∈ Set.Icc a mid, H x = α₁ * x + β₁)
    (h2 : ∀ x ∈ Set.Icc mid b_end, H x = α₂ * x + β₂)
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hmid_lo : a ≤ mid) (hmid_hi : mid ≤ b_end) :
    MonotoneOn H (Set.Icc a b_end) := by
  intro x hx x' hx' hxx'
  rcases le_total x mid with hxm | hmx <;> rcases le_total x' mid with hx'm | hmx'
  · rw [h1 x ⟨hx.1, hxm⟩, h1 x' ⟨hx'.1, hx'm⟩]
    nlinarith
  · have hxm_le : H x ≤ H mid := by
      rw [h1 x ⟨hx.1, hxm⟩, h1 mid ⟨hmid_lo, le_rfl⟩]
      nlinarith
    have hmx'_le : H mid ≤ H x' := by
      rw [h2 mid ⟨le_rfl, hmid_hi⟩, h2 x' ⟨hmx', hx'.2⟩]
      nlinarith
    exact hxm_le.trans hmx'_le
  · have hxeq : x = x' := by linarith
    subst hxeq
    exact le_rfl
  · rw [h2 x ⟨hmx, hx.2⟩, h2 x' ⟨hmx', hx'.2⟩]
    nlinarith

/-- Total oscillation of `partialSum c b n` over subintervals `I_sub k ∩ D` inside `[(i - 1) / b^n,
i / b^n]`, where `D = {x ∈ I | |H_n(x) - y| ≤ 2 * η * b^(-n)}`, is at most `8 * η * b^(-n)`. -/
theorem sum_osc_partialSum_inter_le (c : ℕ → ℝ) {b : ℕ} (hb : 2 ≤ b)
    (n : ℕ) {m : ℕ} (hm : 1 ≤ m) (i : ℤ) (y : ℝ) :
    let η := etaSup c b
    let I := Set.Icc (((i : ℝ) - 1) / (b : ℝ) ^ n) ((i : ℝ) / (b : ℝ) ^ n)
    let D := {x ∈ I | |partialSum c b n x - y| ≤ 2 * η * (b : ℝ) ^ (-(n : ℤ))}
    let I_sub := fun k : ℕ ↦
      Set.Icc (((i : ℝ) - 1) / (b : ℝ) ^ n + (k : ℝ) / (b : ℝ) ^ (n + m))
        (((i : ℝ) - 1) / (b : ℝ) ^ n + ((k : ℝ) + 1) / (b : ℝ) ^ (n + m))
    ∑ k ∈ Finset.range (b ^ m), osc (partialSum c b n) (I_sub k ∩ D) ≤
      8 * η * (b : ℝ) ^ (-(n : ℤ)) := by
  intro η I D I_sub
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hbn_pos : (0 : ℝ) < (b : ℝ) ^ n := pow_pos hb_pos n
  have hbnm_pos : (0 : ℝ) < (b : ℝ) ^ (n + m) := pow_pos hb_pos (n + m)
  have hbm_ge : 1 ≤ b ^ m := (by omega : 1 ≤ b).trans (Nat.le_self_pow (by omega : m ≠ 0) b)
  let t : ℕ → ℝ := fun k ↦ ((i : ℝ) - 1) / (b : ℝ) ^ n + (k : ℝ) / (b : ℝ) ^ (n + m)
  have ht0 : t 0 = ((i : ℝ) - 1) / (b : ℝ) ^ n := by simp [t]
  have htK : t (b ^ m) = (i : ℝ) / (b : ℝ) ^ n := by
    dsimp [t]
    rw [pow_add]
    have hbm0 : (b : ℝ) ^ m ≠ 0 := by positivity
    have hbn0 : (b : ℝ) ^ n ≠ 0 := hbn_pos.ne'
    push_cast
    field_simp [hbm0, hbn0]
    ring
  have ht_step : ∀ k < b ^ m, t k ≤ t (k + 1) := fun k _ ↦ by
    dsimp [t]
    push_cast
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) hbnm_pos.le)
  have hI_sub_eq : ∀ k : ℕ, I_sub k = Set.Icc (t k) (t (k + 1)) := fun k ↦ by
    simp only [I_sub, t, Nat.cast_add, Nat.cast_one]
  simp_rw [hI_sub_eq]
  let mid : ℝ := (2 * (i : ℝ) - 1) / (2 * (b : ℝ) ^ n)
  have hmid_lo : t 0 ≤ mid := by
    rw [ht0]
    dsimp [mid]
    rw [div_le_div_iff₀ hbn_pos (by positivity)]
    nlinarith [hbn_pos]
  have hmid_hi : mid ≤ t (b ^ m) := by
    rw [htK]
    dsimp [mid]
    rw [div_le_div_iff₀ (by positivity) hbn_pos]
    nlinarith [hbn_pos]
  obtain ⟨α₁, β₁, haff₁⟩ := partialSum_affine_on_halfGrid c hb n (2 * i - 1)
  obtain ⟨α₂, β₂, haff₂⟩ := partialSum_affine_on_halfGrid c hb n (2 * i)
  have haff1' : ∀ x ∈ Set.Icc (t 0) mid, partialSum c b n x = α₁ * x + β₁ := fun x hx ↦ by
    refine haff₁ x ⟨?_, ?_⟩
    · have h1 : (((2 * i - 1 : ℤ) : ℝ) - 1) / (2 * (b : ℝ) ^ n) = t 0 := by
        rw [ht0]
        push_cast
        field_simp [hbn_pos.ne']
        ring
      linarith [hx.1]
    · have h2 : ((2 * i - 1 : ℤ) : ℝ) / (2 * (b : ℝ) ^ n) = mid := by
        dsimp [mid]
        push_cast
        rfl
      linarith [hx.2]
  have haff2' : ∀ x ∈ Set.Icc mid (t (b ^ m)), partialSum c b n x = α₂ * x + β₂ :=
    fun x hx ↦ by
    refine haff₂ x ⟨?_, ?_⟩
    · have h1 : (((2 * i : ℤ) : ℝ) - 1) / (2 * (b : ℝ) ^ n) = mid := by
        dsimp [mid]
        push_cast
        rfl
      linarith [hx.1]
    · have h2 : ((2 * i : ℤ) : ℝ) / (2 * (b : ℝ) ^ n) = t (b ^ m) := by
        rw [htK]
        push_cast
        field_simp [hbn_pos.ne']
      linarith [hx.2]
  let w : ℝ := 2 * η * (b : ℝ) ^ (-(n : ℤ))
  have hw : 0 ≤ w :=
    mul_nonneg (mul_nonneg (by norm_num) (le_trans zero_le_one (one_le_etaSup c b)))
      (zpow_nonneg hb_pos.le _)
  have hD_bd : ∀ x ∈ D, |partialSum c b n x - y| ≤ w := fun _ hx ↦ hx.2
  have h8 : 4 * w = 8 * η * (b : ℝ) ^ (-(n : ℤ)) := by dsimp [w]; ring
  rw [← h8]
  rcases le_total 0 α₁ with hα₁ | hα₁ <;> rcases le_total 0 α₂ with hα₂ | hα₂
  · have hmono := monotoneOn_piecewise_affine haff1' haff2' hα₁ hα₂ hmid_lo hmid_hi
    exact (sum_osc_clamped_monotone ht_step hw hD_bd hmono).trans (by linarith)
  · have hmono : MonotoneOn (partialSum c b n) (Set.Icc (t 0) mid) := fun x hx x' hx' hxx' ↦ by
      rw [haff1' x hx, haff1' x' hx']
      nlinarith
    have hanti : AntitoneOn (partialSum c b n) (Set.Icc mid (t (b ^ m))) :=
      fun x hx x' hx' hxx' ↦ by
      rw [haff2' x hx, haff2' x' hx']
      nlinarith
    exact sum_osc_clamped_peak hbm_ge ht_step hmid_lo hmid_hi hw hD_bd hmono hanti
  · have hD_neg : ∀ x ∈ D, |(-partialSum c b n x) - (-y)| ≤ w := fun x hx ↦ by
      rw [show (-partialSum c b n x) - (-y) = -(partialSum c b n x - y) by ring, abs_neg]
      exact hx.2
    have hmono : MonotoneOn (fun x ↦ -partialSum c b n x) (Set.Icc (t 0) mid) :=
      fun x hx x' hx' hxx' ↦ by
      dsimp only
      rw [haff1' x hx, haff1' x' hx']
      nlinarith
    have hanti : AntitoneOn (fun x ↦ -partialSum c b n x) (Set.Icc mid (t (b ^ m))) :=
      fun x hx x' hx' hxx' ↦ by
      dsimp only
      rw [haff2' x hx, haff2' x' hx']
      nlinarith
    have hosc_eq : ∑ k ∈ Finset.range (b ^ m),
        osc (partialSum c b n) (Set.Icc (t k) (t (k + 1)) ∩ D) =
        ∑ k ∈ Finset.range (b ^ m),
          osc (fun x ↦ -partialSum c b n x) (Set.Icc (t k) (t (k + 1)) ∩ D) :=
      Finset.sum_congr rfl fun k _ ↦ (osc_neg (partialSum c b n) _).symm
    rw [hosc_eq]
    exact sum_osc_clamped_peak hbm_ge ht_step hmid_lo hmid_hi hw hD_neg hmono hanti
  · have hD_neg : ∀ x ∈ D, |(-partialSum c b n x) - (-y)| ≤ w := fun x hx ↦ by
      rw [show (-partialSum c b n x) - (-y) = -(partialSum c b n x - y) by ring, abs_neg]
      exact hx.2
    have haff1_neg : ∀ x ∈ Set.Icc (t 0) mid, -partialSum c b n x = (-α₁) * x + (-β₁) :=
      fun x hx ↦ by rw [haff1' x hx]; ring
    have haff2_neg : ∀ x ∈ Set.Icc mid (t (b ^ m)), -partialSum c b n x = (-α₂) * x + (-β₂) :=
      fun x hx ↦ by rw [haff2' x hx]; ring
    have hmono := monotoneOn_piecewise_affine haff1_neg haff2_neg
      (neg_nonneg.mpr hα₁) (neg_nonneg.mpr hα₂) hmid_lo hmid_hi
    have hosc_eq : ∑ k ∈ Finset.range (b ^ m),
        osc (partialSum c b n) (Set.Icc (t k) (t (k + 1)) ∩ D) =
        ∑ k ∈ Finset.range (b ^ m),
          osc (fun x ↦ -partialSum c b n x) (Set.Icc (t k) (t (k + 1)) ∩ D) :=
      Finset.sum_congr rfl fun k _ ↦ (osc_neg (partialSum c b n) _).symm
    rw [hosc_eq]
    exact (sum_osc_clamped_monotone ht_step hw hD_neg hmono).trans (by linarith)

private lemma toENNReal_sum_finset {α : Type*} (s : Finset α) (f : α → ℕ∞) :
    ((∑ k ∈ s, f k : ℕ∞) : ℝ≥0∞) = ∑ k ∈ s, (f k : ℝ≥0∞) := by
  classical
  refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
  simp [Finset.sum_insert ha, ih]

/-- Repaired key covering estimate using `etaSup`: covering the intersection of
`stripSet c b (etaSup c b) (n + m)` with `[(i - 1) / b^n, i / b^n] × [y - η * b^(-n),
y + η * b^(-n)]` at mesh scale `b^(-(n + m))` requires at most `(10 * η + m * η + 4) * b^m`
squares. -/
theorem meshCoverNumber_stripSet_inter_le (c : ℕ → ℝ) {b : ℕ} (hb : 2 ≤ b)
    (hc : HasGrowthBound c b) (n : ℕ) {m : ℕ} (hm : 1 ≤ m) (i : ℤ) (y : ℝ) :
    (meshCoverNumber ((b : ℝ) ^ (-(n + m : ℤ)))
      (stripSet c b (etaSup c b) (n + m) ∩
        {p : EuclideanSpace ℝ (Fin 2) |
          ((i : ℝ) - 1) / (b : ℝ) ^ n ≤ p 0 ∧ p 0 ≤ (i : ℝ) / (b : ℝ) ^ n ∧
          y - etaSup c b * (b : ℝ) ^ (-(n : ℤ)) ≤ p 1 ∧
          p 1 ≤ y + etaSup c b * (b : ℝ) ^ (-(n : ℤ))}) : ℝ≥0∞) ≤
      ENNReal.ofReal ((10 * etaSup c b + (m : ℝ) * etaSup c b + 4) * (b : ℝ) ^ m) := by
  let η : ℝ := etaSup c b
  let δ : ℝ := (b : ℝ) ^ (-(n + m : ℤ))
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hbn_pos : (0 : ℝ) < (b : ℝ) ^ n := pow_pos hb_pos n
  have hbm_pos : (0 : ℝ) < (b : ℝ) ^ m := pow_pos hb_pos m
  have hbnm_pos : (0 : ℝ) < (b : ℝ) ^ (n + m) := pow_pos hb_pos (n + m)
  have hδ_pos : 0 < δ := zpow_pos hb_pos _
  have hδ_nat : (b : ℝ) ^ (-((n + m : ℕ) : ℤ)) = δ := by
    dsimp [δ]
  have hδ_eq : δ = ((b : ℝ) ^ (n + m))⁻¹ := by
    rw [← hδ_nat, zpow_neg, zpow_natCast]
  have hη_nn : 0 ≤ η := le_trans zero_le_one (one_le_etaSup c b)
  have hbm_ge : 1 ≤ b ^ m := (by omega : 1 ≤ b).trans (Nat.le_self_pow (by omega : m ≠ 0) b)
  have hi_add : ((i : ℝ) - 1) / (b : ℝ) ^ n + 1 / (b : ℝ) ^ n = (i : ℝ) / (b : ℝ) ^ n := by ring
  let I : Set ℝ := Set.Icc (((i : ℝ) - 1) / (b : ℝ) ^ n) ((i : ℝ) / (b : ℝ) ^ n)
  let D : Set ℝ := {x ∈ I | |partialSum c b n x - y| ≤ 2 * η * (b : ℝ) ^ (-(n : ℤ))}
  let I_sub : ℕ → Set ℝ := fun k ↦
    Set.Icc (((i : ℝ) - 1) / (b : ℝ) ^ n + (k : ℝ) / (b : ℝ) ^ (n + m))
      (((i : ℝ) - 1) / (b : ℝ) ^ n + ((k : ℝ) + 1) / (b : ℝ) ^ (n + m))
  let R_tilde : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | ((i : ℝ) - 1) / (b : ℝ) ^ n ≤ p 0 ∧ p 0 ≤ (i : ℝ) / (b : ℝ) ^ n ∧
      y - η * (b : ℝ) ^ (-(n : ℤ)) ≤ p 1 ∧ p 1 ≤ y + η * (b : ℝ) ^ (-(n : ℤ))}
  let S_k : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun k ↦
    stripSet c b η (n + m) ∩ {p | p 0 ∈ I_sub k ∧
      y - η * (b : ℝ) ^ (-(n : ℤ)) ≤ p 1 ∧ p 1 ≤ y + η * (b : ℝ) ^ (-(n : ℤ))}
  have hcover_union : stripSet c b η (n + m) ∩ R_tilde ⊆
      ⋃ k ∈ Finset.range (b ^ m), S_k k := by
    intro p ⟨hp_strip, hp_R⟩
    let z : ℝ := (p 0 - ((i : ℝ) - 1) / (b : ℝ) ^ n) * (b : ℝ) ^ (n + m)
    have hz_nn : 0 ≤ z := mul_nonneg (sub_nonneg.mpr hp_R.1) hbnm_pos.le
    have hz_le : z ≤ (b : ℝ) ^ m := by
      dsimp [z]
      rw [pow_add]
      have h1 : p 0 - ((i : ℝ) - 1) / (b : ℝ) ^ n ≤ 1 / (b : ℝ) ^ n := by
        linarith [hp_R.2.1, hi_add]
      have h3 : (1 / (b : ℝ) ^ n) * ((b : ℝ) ^ n * (b : ℝ) ^ m) = (b : ℝ) ^ m := by
        field_simp [hbn_pos.ne']
      exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq h3
    rcases eq_or_lt_of_le hz_le with hz_eq | hz_lt
    · let k : ℕ := b ^ m - 1
      have hk_mem : k ∈ Finset.range (b ^ m) := Finset.mem_range.mpr (by omega)
      refine Set.mem_iUnion₂.mpr ⟨k, hk_mem, hp_strip, ⟨?_, ?_⟩, hp_R.2.2⟩
      · have hk_real : (k : ℝ) = (b : ℝ) ^ m - 1 := by
          dsimp [k]
          rw [Nat.cast_sub hbm_ge]
          push_cast
          rfl
        have hp0_eq : p 0 = (i : ℝ) / (b : ℝ) ^ n := by
          have hz' : p 0 - ((i : ℝ) - 1) / (b : ℝ) ^ n = (b : ℝ) ^ m / (b : ℝ) ^ (n + m) :=
            (eq_div_iff hbnm_pos.ne').mpr hz_eq
          rw [pow_add] at hz'
          have hdiv : (b : ℝ) ^ m / ((b : ℝ) ^ n * (b : ℝ) ^ m) = 1 / (b : ℝ) ^ n := by
            field_simp [hbm_pos.ne', hbn_pos.ne']
          linarith [hi_add]
        rw [hk_real, hp0_eq, pow_add]
        have h1 : ((b : ℝ) ^ m - 1) / ((b : ℝ) ^ n * (b : ℝ) ^ m) ≤
            (b : ℝ) ^ m / ((b : ℝ) ^ n * (b : ℝ) ^ m) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        have h2 : (b : ℝ) ^ m / ((b : ℝ) ^ n * (b : ℝ) ^ m) = 1 / (b : ℝ) ^ n := by
          field_simp [hbm_pos.ne', hbn_pos.ne']
        linarith [hi_add]
      · have hk1_real : (k : ℝ) + 1 = (b : ℝ) ^ m := by
          dsimp [k]
          rw [Nat.cast_sub hbm_ge]
          push_cast
          ring
        rw [hk1_real, pow_add]
        have h2 : (b : ℝ) ^ m / ((b : ℝ) ^ n * (b : ℝ) ^ m) = 1 / (b : ℝ) ^ n := by
          field_simp [hbm_pos.ne', hbn_pos.ne']
        linarith [hp_R.2.1, hi_add]
    · let k : ℕ := ⌊z⌋₊
      have hk_lt : k < b ^ m := by
        exact_mod_cast (Nat.floor_lt hz_nn).mpr (by simpa using hz_lt)
      refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk_lt, hp_strip, ⟨?_, ?_⟩, hp_R.2.2⟩
      · have hk_le : (k : ℝ) ≤ z := Nat.floor_le hz_nn
        have hdiv := div_le_div_of_nonneg_right hk_le hbnm_pos.le
        have hz_div : z / (b : ℝ) ^ (n + m) = p 0 - ((i : ℝ) - 1) / (b : ℝ) ^ n := by
          dsimp [z]
          field_simp [hbnm_pos.ne']
        linarith
      · have hz_lt' : z < (k : ℝ) + 1 := Nat.lt_floor_add_one z
        have hdiv := div_lt_div_of_pos_right hz_lt' hbnm_pos
        have hz_div : z / (b : ℝ) ^ (n + m) = p 0 - ((i : ℝ) - 1) / (b : ℝ) ^ n := by
          dsimp [z]
          field_simp [hbnm_pos.ne']
        linarith
  have hslice_D : ∀ k ∈ Finset.range (b ^ m), ∀ p ∈ S_k k, p 0 ∈ I_sub k ∩ D := by
    intro k hk p hp
    have hk_lt : k < b ^ m := Finset.mem_range.mp hk
    have hp_strip := (mem_stripSet_iff c b η (n + m) p).mp hp.1
    have hp_sub : p 0 ∈ I_sub k := hp.2.1
    have hp0_I : p 0 ∈ I := by
      refine ⟨?_, ?_⟩
      · have h0 : (0 : ℝ) ≤ (k : ℝ) / (b : ℝ) ^ (n + m) := by positivity
        linarith [hp_sub.1]
      · have hk1 : ((k : ℝ) + 1) ≤ (b : ℝ) ^ m := by
          exact_mod_cast Nat.succ_le_of_lt hk_lt
        have h1 : ((k : ℝ) + 1) / (b : ℝ) ^ (n + m) ≤ (b : ℝ) ^ m / (b : ℝ) ^ (n + m) :=
          div_le_div_of_nonneg_right hk1 hbnm_pos.le
        have h2 : (b : ℝ) ^ m / (b : ℝ) ^ (n + m) = 1 / (b : ℝ) ^ n := by
          rw [pow_add]
          field_simp [hbm_pos.ne', hbn_pos.ne']
        linarith [hp_sub.2, hi_add]
    have hp_strip2 : |partialSum c b (n + m) (p 0) - p 1| ≤ η * δ := by
      have h := hp_strip.2
      rwa [hδ_nat] at h
    have hp1_abs : |p 1 - y| ≤ η * (b : ℝ) ^ (-(n : ℤ)) :=
      abs_le.mpr ⟨by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩
    have hbs : |blockSum c b n m (p 0)| ≤ η * ((b : ℝ) ^ (-(n : ℤ)) - δ) := by
      have h := abs_blockSum_le_sub hb hc n m (p 0)
      rwa [hδ_nat] at h
    have hps_diff : |partialSum c b n (p 0) - y| ≤ 2 * η * (b : ℝ) ^ (-(n : ℤ)) := by
      have heq : partialSum c b n (p 0) - y =
          (partialSum c b (n + m) (p 0) - p 1) + (p 1 - y) - blockSum c b n m (p 0) := by
        linarith [partialSum_add_blockSum c b n m (p 0)]
      calc
        |partialSum c b n (p 0) - y|
          = |((partialSum c b (n + m) (p 0) - p 1) + (p 1 - y)) - blockSum c b n m (p 0)| := by
              rw [heq]
        _ ≤ |(partialSum c b (n + m) (p 0) - p 1) + (p 1 - y)| + |blockSum c b n m (p 0)| :=
              abs_sub _ _
        _ ≤ (|partialSum c b (n + m) (p 0) - p 1| + |p 1 - y|) + |blockSum c b n m (p 0)| :=
              add_le_add (abs_add_le _ _) le_rfl
        _ ≤ (η * δ + η * (b : ℝ) ^ (-(n : ℤ))) + η * ((b : ℝ) ^ (-(n : ℤ)) - δ) :=
              add_le_add (add_le_add hp_strip2 hp1_abs) hbs
        _ = 2 * η * (b : ℝ) ^ (-(n : ℤ)) := by ring
    exact ⟨hp_sub, hp0_I, hps_diff⟩
  have hslice_cov : ∀ k ∈ Finset.range (b ^ m),
      (meshCoverNumber δ (S_k k) : ℝ≥0∞) ≤
        ENNReal.ofReal (osc (partialSum c b n) (I_sub k ∩ D) / δ +
          (m : ℝ) * η + 2 * η + 2) := by
    intro k hk
    let E_k : Set ℝ := I_sub k ∩ D
    rcases E_k.eq_empty_or_nonempty with hE_empty | hE_ne
    · have hS_empty : S_k k = ∅ := by
        ext p
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hp
        have hmem : p 0 ∈ E_k := hslice_D k hk p hp
        rw [hE_empty] at hmem
        exact hmem
      rw [hS_empty, meshCoverNumber_empty]
      simp
    · let H : ℝ → ℝ := partialSum c b (n + m)
      have hH_cont : ContinuousOn H (I_sub k) := (continuous_partialSum c b (n + m)).continuousOn
      rcases (isCompact_Icc.image_of_continuousOn hH_cont).isBounded.subset_closedBall_lt 0 0 with
        ⟨R, _, hR⟩
      have hH_bdd : ∀ x ∈ E_k, |H x| ≤ R := fun x hx ↦ by
        have hx' : H x ∈ Metric.closedBall (0 : ℝ) R := hR ⟨x, hx.1, rfl⟩
        simpa [Metric.mem_closedBall, Real.dist_eq] using hx'
      have hup : BddAbove (H '' E_k) :=
        ⟨R, by rintro _ ⟨x, hx, rfl⟩; exact (abs_le.mp (hH_bdd x hx)).2⟩
      have hlo : BddBelow (H '' E_k) :=
        ⟨-R, by rintro _ ⟨x, hx, rfl⟩; exact (abs_le.mp (hH_bdd x hx)).1⟩
      let a_k : ℝ := sInf (H '' E_k) - η * δ
      let b_k : ℝ := sSup (H '' E_k) + η * δ
      have hab_k : a_k ≤ b_k := by
        rcases hE_ne with ⟨x₀, hx₀⟩
        have h1 : sInf (H '' E_k) ≤ H x₀ := csInf_le hlo ⟨x₀, hx₀, rfl⟩
        have h2 : H x₀ ≤ sSup (H '' E_k) := le_csSup hup ⟨x₀, hx₀, rfl⟩
        linarith [mul_nonneg hη_nn hδ_pos.le]
      let q : ℤ := (i - 1) * ((b ^ m : ℕ) : ℤ) + (k : ℤ)
      have hq_lo : (q : ℝ) * δ = ((i : ℝ) - 1) / (b : ℝ) ^ n + (k : ℝ) / (b : ℝ) ^ (n + m) := by
        dsimp [q]
        push_cast
        rw [hδ_eq, pow_add]
        have hbm0 : (b : ℝ) ^ m ≠ 0 := hbm_pos.ne'
        have hbn0 : (b : ℝ) ^ n ≠ 0 := hbn_pos.ne'
        field_simp [hbm0, hbn0]
      have hq_hi : ((q : ℝ) + 1) * δ =
          ((i : ℝ) - 1) / (b : ℝ) ^ n + ((k : ℝ) + 1) / (b : ℝ) ^ (n + m) := by
        rw [add_mul, one_mul, hq_lo, hδ_eq]
        ring
      have hsub_strip : S_k k ⊆ {p : EuclideanSpace ℝ (Fin 2) |
          (q : ℝ) * δ ≤ p 0 ∧ p 0 ≤ ((q : ℝ) + 1) * δ ∧ a_k ≤ p 1 ∧ p 1 ≤ b_k} := by
        intro p hp
        have hp_D := hslice_D k hk p hp
        have hp_strip := (mem_stripSet_iff c b η (n + m) p).mp hp.1
        have hp_sub := hp_D.1
        have hp_H_lo : sInf (H '' E_k) ≤ H (p 0) := csInf_le hlo ⟨p 0, hp_D, rfl⟩
        have hp_H_hi : H (p 0) ≤ sSup (H '' E_k) := le_csSup hup ⟨p 0, hp_D, rfl⟩
        have hp_strip2 : |H (p 0) - p 1| ≤ η * δ := by
          have h := hp_strip.2
          rwa [hδ_nat] at h
        have hp1_abs := abs_le.mp hp_strip2
        refine ⟨?_, ?_, ?_, ?_⟩
        · linarith [hp_sub.1, hq_lo]
        · linarith [hp_sub.2, hq_hi]
        · dsimp [a_k]
          linarith
        · dsimp [b_k]
          linarith
      have hcov_strip := (ENat.toENNReal_mono (meshCoverNumber_mono hsub_strip)).trans
        (meshCoverNumber_aligned_strip_le hδ_pos q hab_k)
      have hH_osc : b_k - a_k ≤ osc H E_k + 2 * η * δ := by
        have hsup := sSup_sub_sInf_le_osc hE_ne hup hlo
        dsimp [a_k, b_k]
        linarith
      have hHn_bdd : BddAbove (Set.image (fun p : ℝ × ℝ ↦
          |partialSum c b n p.1 - partialSum c b n p.2|) (E_k ×ˢ E_k)) :=
        osc_bddAbove_of_compact_continuousOn isCompact_Icc
          (continuous_partialSum c b n).continuousOn |> fun h ↦
          h.mono (Set.image_mono (Set.prod_mono Set.inter_subset_left Set.inter_subset_left))
      have hHnm_bdd : BddAbove (Set.image (fun p : ℝ × ℝ ↦
          |blockSum c b n m p.1 - blockSum c b n m p.2|) (E_k ×ˢ E_k)) :=
        osc_bddAbove_of_compact_continuousOn isCompact_Icc
          (continuous_blockSum c b n m).continuousOn |> fun h ↦
          h.mono (Set.image_mono (Set.prod_mono Set.inter_subset_left Set.inter_subset_left))
      have hH_split : osc H E_k ≤ osc (partialSum c b n) E_k + osc (blockSum c b n m) E_k := by
        have heq : H = fun x ↦ partialSum c b n x + blockSum c b n m x :=
          funext fun x ↦ (partialSum_add_blockSum c b n m x).symm
        rw [heq]
        exact osc_add_le hHn_bdd hHnm_bdd
      have hblk_osc : osc (blockSum c b n m) E_k ≤ (m : ℝ) * η * δ := by
        have hI_le : (q : ℝ) * δ ≤ ((q : ℝ) + 1) * δ := by nlinarith [hδ_pos]
        have hsub_I : E_k ⊆ Set.Icc ((q : ℝ) * δ) (((q : ℝ) + 1) * δ) := fun x hx ↦ by
          rw [hq_lo, hq_hi]
          exact hx.1
        have hdiam := osc_le_mul_diam_of_lipschitz hI_le hsub_I
          (mul_nonneg (Nat.cast_nonneg m) hη_nn)
          fun x _ x' _ ↦ blockSum_lipschitz hb hc n m x x'
        refine hdiam.trans_eq ?_
        ring
      have hbound : (b_k - a_k) / δ + 2 ≤ osc (partialSum c b n) E_k / δ + (m : ℝ) * η +
          2 * η + 2 := by
        have h1 : b_k - a_k ≤ osc (partialSum c b n) E_k + (m : ℝ) * η * δ + 2 * η * δ := by
          linarith
        have h2 : (b_k - a_k) / δ ≤ (osc (partialSum c b n) E_k + (m : ℝ) * η * δ +
            2 * η * δ) / δ :=
          div_le_div_of_nonneg_right h1 hδ_pos.le
        have h3 : (osc (partialSum c b n) E_k + (m : ℝ) * η * δ + 2 * η * δ) / δ =
            osc (partialSum c b n) E_k / δ + (m : ℝ) * η + 2 * η := by
          field_simp [hδ_pos.ne']
        linarith
      exact hcov_strip.trans (ENNReal.ofReal_le_ofReal hbound)
  have hsum_nn : ∀ k ∈ Finset.range (b ^ m),
      0 ≤ osc (partialSum c b n) (I_sub k ∩ D) / δ + (m : ℝ) * η + 2 * η + 2 := fun k _ ↦ by
    have h1 := osc_nonneg (partialSum c b n) (I_sub k ∩ D)
    have h2 : 0 ≤ (m : ℝ) * η := mul_nonneg (Nat.cast_nonneg m) hη_nn
    positivity
  have hosc_sum := sum_osc_partialSum_inter_le c hb n hm i y
  have hfinal_real : ∑ k ∈ Finset.range (b ^ m),
      (osc (partialSum c b n) (I_sub k ∩ D) / δ + (m : ℝ) * η + 2 * η + 2) ≤
      (10 * η + (m : ℝ) * η + 4) * (b : ℝ) ^ m := by
    have hsplit_sum : ∑ k ∈ Finset.range (b ^ m),
        (osc (partialSum c b n) (I_sub k ∩ D) / δ + (m : ℝ) * η + 2 * η + 2) =
        (∑ k ∈ Finset.range (b ^ m), osc (partialSum c b n) (I_sub k ∩ D)) / δ +
          (b : ℝ) ^ m * ((m : ℝ) * η + 2 * η + 2) := by
      rw [Finset.sum_div]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
    have hdiv_osc : (∑ k ∈ Finset.range (b ^ m), osc (partialSum c b n) (I_sub k ∩ D)) / δ ≤
        8 * η * (b : ℝ) ^ m := by
      have h1 : (∑ k ∈ Finset.range (b ^ m), osc (partialSum c b n) (I_sub k ∩ D)) / δ ≤
          (8 * η * (b : ℝ) ^ (-(n : ℤ))) / δ :=
        div_le_div_of_nonneg_right hosc_sum hδ_pos.le
      have h2 : (8 * η * (b : ℝ) ^ (-(n : ℤ))) / δ = 8 * η * (b : ℝ) ^ m := by
        rw [hδ_eq, zpow_neg, zpow_natCast, pow_add]
        field_simp [hbn_pos.ne', hbm_pos.ne']
      exact h1.trans_eq h2
    have h2le4 : (b : ℝ) ^ m * 2 ≤ (b : ℝ) ^ m * 4 :=
      mul_le_mul_of_nonneg_left (by norm_num) hbm_pos.le
    linarith
  calc
    (meshCoverNumber δ (stripSet c b η (n + m) ∩ R_tilde) : ℝ≥0∞)
      ≤ (meshCoverNumber δ (⋃ k ∈ Finset.range (b ^ m), S_k k) : ℝ≥0∞) :=
          ENat.toENNReal_mono (meshCoverNumber_mono hcover_union)
    _ ≤ ((∑ k ∈ Finset.range (b ^ m), meshCoverNumber δ (S_k k) : ℕ∞) : ℝ≥0∞) :=
          ENat.toENNReal_mono (meshCoverNumber_biUnion_le δ (Finset.range (b ^ m)) S_k)
    _ = ∑ k ∈ Finset.range (b ^ m), (meshCoverNumber δ (S_k k) : ℝ≥0∞) :=
          toENNReal_sum_finset _ _
    _ ≤ ∑ k ∈ Finset.range (b ^ m),
          ENNReal.ofReal (osc (partialSum c b n) (I_sub k ∩ D) / δ +
            (m : ℝ) * η + 2 * η + 2) :=
          Finset.sum_le_sum hslice_cov
    _ = ENNReal.ofReal (∑ k ∈ Finset.range (b ^ m),
          (osc (partialSum c b n) (I_sub k ∩ D) / δ + (m : ℝ) * η + 2 * η + 2)) :=
          (ENNReal.ofReal_sum_of_nonneg hsum_nn).symm
    _ ≤ ENNReal.ofReal ((10 * η + (m : ℝ) * η + 4) * (b : ℝ) ^ m) :=
          ENNReal.ofReal_le_ofReal hfinal_real

private def keyCounterexampleSeq (k : ℕ) : ℝ :=
  if k = 4 then 2 else 0

private lemma hasGrowthBound_keyCounterexampleSeq :
    HasGrowthBound keyCounterexampleSeq 2 := by
  rw [hasGrowthBound_iff_exists_bdd (by norm_num)]
  refine ⟨32, by norm_num, fun k ↦ ?_⟩
  dsimp [keyCounterexampleSeq]
  split_ifs with hk
  · subst hk
    norm_num
  · simp

private lemma etaLimsup_keyCounterexampleSeq :
    etaLimsup keyCounterexampleSeq 2 = 1 := by
  rw [etaLimsup_def]
  have hev : ∀ᶠ k : ℕ in Filter.atTop,
      (((2 : ℕ) : ℝ) : EReal) ^ k * ((|keyCounterexampleSeq k| : ℝ) : EReal) = (0 : EReal) := by
    rw [Filter.eventually_atTop]
    refine ⟨5, fun k hk ↦ ?_⟩
    have hne : k ≠ 4 := by omega
    simp [keyCounterexampleSeq, hne]
  have hlim : Filter.limsup
      (fun k : ℕ ↦ (((2 : ℕ) : ℝ) : EReal) ^ k * ((|keyCounterexampleSeq k| : ℝ) : EReal))
      Filter.atTop = 0 := by
    rw [Filter.limsup_congr hev, Filter.limsup_const]
  rw [hlim, EReal.toReal_zero]
  norm_num

private lemma partialSum_keyCounterexampleSeq (x : ℝ) :
    partialSum keyCounterexampleSeq 2 5 x = 2 * Real.distToInt (16 * x) := by
  rw [partialSum_def, Finset.sum_eq_single 4]
  · norm_num [keyCounterexampleSeq]
  · intro k _ hk4
    simp [keyCounterexampleSeq, hk4]
  · intro h4
    exfalso
    exact h4 (by decide)

/-- Counterexample showing that replacing `etaSup` by `etaLimsup` in the key covering estimate
fails: for `c k = if k = 4 then 2 else 0`, `b = 2`, `n = 0`, `m = 5`, `i = 1`, `y = 1 / 2`, we have
`etaLimsup c 2 = 1` and RHS `= 608`, whereas `1024` points of the strip lie strictly inside
distinct `2^(-5)`-mesh squares. -/
theorem counterexample_lem_key_etaLimsup :
    ∃ (c : ℕ → ℝ) (b n m i : ℕ) (y : ℝ),
      2 ≤ b ∧ 1 ≤ m ∧ 1 ≤ i ∧ i ≤ b ^ n ∧ HasGrowthBound c b ∧ etaLimsup c b = 1 ∧
      ENNReal.ofReal ((10 * etaLimsup c b + (m : ℝ) * etaLimsup c b + 4) * (b : ℝ) ^ m) <
        (meshCoverNumber ((b : ℝ) ^ (-(n + m : ℤ)))
          (stripSet c b (etaLimsup c b) (n + m) ∩
            {p : EuclideanSpace ℝ (Fin 2) |
              ((i : ℝ) - 1) / (b : ℝ) ^ n ≤ p 0 ∧ p 0 ≤ (i : ℝ) / (b : ℝ) ^ n ∧
              y - etaLimsup c b * (b : ℝ) ^ (-(n : ℤ)) ≤ p 1 ∧
              p 1 ≤ y + etaLimsup c b * (b : ℝ) ^ (-(n : ℤ))}) : ℝ≥0∞) := by
  refine ⟨keyCounterexampleSeq, 2, 0, 5, 1, 1 / 2,
    by norm_num, by norm_num, le_rfl, by norm_num,
    hasGrowthBound_keyCounterexampleSeq, etaLimsup_keyCounterexampleSeq, ?_⟩
  rw [etaLimsup_keyCounterexampleSeq]
  have hrhs : ENNReal.ofReal ((10 * 1 + ((5 : ℕ) : ℝ) * 1 + 4) * ((2 : ℕ) : ℝ) ^ 5) = 608 := by
    norm_num
  rw [hrhs]
  let δ : ℝ := ((2 : ℕ) : ℝ) ^ (-((0 + 5 : ℕ) : ℤ))
  have hδ_eq : δ = 1 / 32 := by
    dsimp [δ]
    norm_num
  have hδ_pos : 0 < δ := by
    rw [hδ_eq]
    norm_num
  let u : Fin 32 → ℝ := fun j ↦ ((j : ℝ) + 1 / 2) / 32
  let x : Fin 32 → Fin 32 → ℝ := fun k j ↦
    if (k : ℕ) % 2 = 0 then ((k : ℝ) + u j) / 32 else ((k : ℝ) + 1 - u j) / 32
  let pts : Fin 32 × Fin 32 → EuclideanSpace ℝ (Fin 2) := fun p ↦ euclideanPair (x p.1 p.2) (u p.2)
  let idx : Fin 32 × Fin 32 → (Fin 2 → ℤ) := fun p ↦ ![((p.1 : ℕ) : ℤ), ((p.2 : ℕ) : ℤ)]
  have hu_bounds : ∀ j : Fin 32, 0 < u j ∧ u j < 1 := fun j ↦ by
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    have hj31 : (j : ℝ) ≤ 31 := by
      exact_mod_cast Nat.le_pred_of_lt j.isLt
    dsimp [u]
    exact ⟨by linarith, by linarith⟩
  have hx_val : ∀ k j : Fin 32, partialSum keyCounterexampleSeq 2 5 (x k j) = u j := by
    intro k j
    rw [partialSum_keyCounterexampleSeq]
    have hu := hu_bounds j
    have hu_half : 0 < u j / 2 ∧ u j / 2 < 1 / 2 := ⟨by linarith, by linarith⟩
    dsimp [x]
    split_ifs with hk
    · have hk_eq : (k : ℕ) = 2 * ((k : ℕ) / 2) := by
        have hdiv := Nat.div_add_mod (k : ℕ) 2
        omega
      let q : ℤ := (((k : ℕ) / 2 : ℕ) : ℤ)
      have hk_real : (k : ℝ) = 2 * (q : ℝ) := by
        dsimp [q]
        exact_mod_cast hk_eq
      have harg : 16 * (((k : ℝ) + u j) / 32) = u j / 2 + (q : ℝ) := by
        rw [hk_real]
        ring
      rw [harg, Real.distToInt_add_intCast,
        Real.distToInt_eq_of_mem_Icc_zero_half ⟨hu_half.1.le, hu_half.2.le⟩]
      ring
    · have hmod : (k : ℕ) % 2 = 1 := by omega
      have hk_eq : (k : ℕ) = 2 * ((k : ℕ) / 2) + 1 := by
        have hdiv := Nat.div_add_mod (k : ℕ) 2
        omega
      let q : ℤ := (((k : ℕ) / 2 : ℕ) : ℤ)
      have hk_real : (k : ℝ) = 2 * (q : ℝ) + 1 := by
        dsimp [q]
        exact_mod_cast hk_eq
      have harg : 16 * (((k : ℝ) + 1 - u j) / 32) = (1 - u j / 2) + (q : ℝ) := by
        rw [hk_real]
        ring
      rw [harg, Real.distToInt_add_intCast,
        Real.distToInt_eq_of_mem_Icc_half_one ⟨by linarith, by linarith⟩]
      ring
  have hpts : ∀ p : Fin 32 × Fin 32,
      pts p ∈ stripSet keyCounterexampleSeq 2 1 (0 + 5) ∩
        {q : EuclideanSpace ℝ (Fin 2) |
          (((1 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) ^ (0 : ℕ) ≤ q 0 ∧
          q 0 ≤ ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ (0 : ℕ) ∧
          1 / 2 - 1 * ((2 : ℕ) : ℝ) ^ (-(0 : ℤ)) ≤ q 1 ∧
          q 1 ≤ 1 / 2 + 1 * ((2 : ℕ) : ℝ) ^ (-(0 : ℤ))} := by
    intro ⟨k, j⟩
    have hu := hu_bounds j
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
    have hk31 : (k : ℝ) ≤ 31 := by
      exact_mod_cast Nat.le_pred_of_lt k.isLt
    have hx_Icc : x k j ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp [x]
      split_ifs <;> exact ⟨by linarith, by linarith⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [mem_stripSet_iff]
      refine ⟨hx_Icc, ?_⟩
      simp only [pts, euclideanPair_zero, euclideanPair_one, hx_val, sub_self, abs_zero]
      positivity
    · simp only [pts, euclideanPair_zero]
      norm_num
      exact hx_Icc.1
    · simp only [pts, euclideanPair_zero]
      norm_num
      exact hx_Icc.2
    · simp only [pts, euclideanPair_one]
      norm_num
      linarith
    · simp only [pts, euclideanPair_one]
      norm_num
      linarith
  have hint : ∀ p : Fin 32 × Fin 32, ∀ c_idx : Fin 2,
      (idx p c_idx : ℝ) * δ < pts p c_idx ∧ pts p c_idx < ((idx p c_idx : ℝ) + 1) * δ := by
    intro ⟨k, j⟩ c_idx
    have hu := hu_bounds j
    fin_cases c_idx
    · change (idx (k, j) 0 : ℝ) * δ < pts (k, j) 0 ∧
        pts (k, j) 0 < ((idx (k, j) 0 : ℝ) + 1) * δ
      have hpts0 : pts (k, j) 0 = x k j := euclideanPair_zero _ _
      have hidx0 : (idx (k, j) 0 : ℝ) = (k : ℝ) := by
        dsimp [idx]
        push_cast
        rfl
      rw [hpts0, hidx0, hδ_eq]
      dsimp [x]
      split_ifs <;> exact ⟨by linarith, by linarith⟩
    · change (idx (k, j) 1 : ℝ) * δ < pts (k, j) 1 ∧
        pts (k, j) 1 < ((idx (k, j) 1 : ℝ) + 1) * δ
      have hpts1 : pts (k, j) 1 = u j := euclideanPair_one _ _
      have hidx1 : (idx (k, j) 1 : ℝ) = (j : ℝ) := by
        dsimp [idx]
        push_cast
        rfl
      rw [hpts1, hidx1, hδ_eq]
      dsimp [u]
      exact ⟨by linarith, by linarith⟩
  have hinj : Function.Injective idx := by
    intro p q hpq
    have h1 : idx p 0 = idx q 0 := congrArg (fun f ↦ f 0) hpq
    have h2 : idx p 1 = idx q 1 := congrArg (fun f ↦ f 1) hpq
    simp only [idx, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    ext <;> omega
  have h1024 : (1024 : ℝ≥0∞) ≤
      (meshCoverNumber δ
        (stripSet keyCounterexampleSeq 2 1 (0 + 5) ∩
          {q : EuclideanSpace ℝ (Fin 2) |
            (((1 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) ^ (0 : ℕ) ≤ q 0 ∧
            q 0 ≤ ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ (0 : ℕ) ∧
            1 / 2 - 1 * ((2 : ℕ) : ℝ) ^ (-(0 : ℤ)) ≤ q 1 ∧
            q 1 ≤ 1 / 2 + 1 * ((2 : ℕ) : ℝ) ^ (-(0 : ℤ))}) : ℝ≥0∞) := by
    have hcard := card_le_meshCoverNumber_of_open_squares hδ_pos pts idx hpts hint hinj
    simpa [Fintype.card_prod, Fintype.card_fin] using ENat.toENNReal_mono hcard
  exact lt_of_lt_of_le (by norm_num : (608 : ℝ≥0∞) < 1024) h1024

end LemKey

end

end Papers.arxiv_2502_01140
