module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuancheng Luo, Dmitriy Yamkovoy, Guillermo
   Garcia, "Constraint Optimized Multichannel Mixer-limiter Design", arXiv:2507.06769 (v3),
   https://arxiv.org/abs/2507.06769, DOI: https://doi.org/10.1109/ICASSP55912.2026.11462289.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Occlusion Culling Constraint Reduction

Formalizes the second part of Section IV (`\label{SEC:VCR}`, equations
`\eqref{EQ:VCR:HULL}`–`\eqref{EQ:VCR:CONT}` and Figure 3 `\label{FIG:VCR:CONSTRAINTS}`) of
Luo, Yamkovoy, and Garcia (`arXiv:2507.06769v3`): half-space box intersections `H^{m}`, extreme
and active-hyperplane vertices `V^{m}` and `\underline{V}^{m}`, the occlusion indicator `I_o(i, j)`,
half-space inclusion `H^{i} ⊆ H^{j}` under occlusion, strict partial order properties and exact
feasible-polytope preservation of the non-occluded constraint set `Ξ`, and the minimum Euclidean
norm vertex necessary condition and its contrapositive.

## Main declarations

- `halfspaceBox`, `halfspaceBox_eq_halfspacePolyhedron`: half-space box intersection `H^{m}`
  (`\eqref{EQ:VCR:HULL}`) and identification with `Matrix.halfspacePolyhedron`.
- `extremeVertices`, `activeVertices`, `activeVertices_edge_structure`,
  `activeSlice_eq_convexHull_activeVertices`: extreme vertices `V^{m}`, active-hyperplane
  vertices `\underline{V}^{m}` on box edges, and convex-hull representation of the active slice.
- `occludes`, `occlusionIndicator`, `occludes_subset_halfspace`: occlusion relation `I_o(i, j) = 1`
  and half-space inclusion `H^{i} ⊆ H^{j}` (`\eqref{EQ:VCR:OCC_IND}`).
- `occludes_irrefl`, `occludes_trans`, `nonOccludedSet`, `nonOccludedSet_iInter_eq`: strict order
  on active constraints and exact feasible-set preservation `⋂_{j ∈ Ξ} H^{j} = ⋂_j H^{j}`
  (`\eqref{EQ:VCR:MIN_OCC_SET}`).
- `minActiveVertexNorm`, `occludes_minActiveVertexNorm_lt`,
  `minActiveVertexNorm_ge_not_occludes`: minimum Euclidean norm vertex inequality
  and
  contrapositive (`\eqref{EQ:VCR:MIN_DIST}`–
  `\eqref{EQ:VCR:CONT}`).
- `fig3Constraints_occlusion`: concrete 2D instantiation of Figure 3
  (`\label{FIG:VCR:CONSTRAINTS}`).

## Source correspondence

- `\label{EQ:VCR:HULL}`–`\label{EQ:VCR:CONT}` (`flexlim_icassp_v3.tex:594-634`)
- `\label{FIG:VCR:CONSTRAINTS}` (`flexlim_icassp_v3.tex:637-641`, `figs/constraint_set.png`)
-/

public section

namespace Papers.arxiv_2507_06769

open scoped BigOperators Matrix

section HalfspaceBox

/-- Half-space box intersection `H^{m} = {x ∈ ℝ^N : a ⬝ᵥ x ≤ τ ∧ 0 ≤ x ≤ u}`
(`\eqref{EQ:VCR:HULL}`). -/
def halfspaceBox {N : ℕ} (a : Fin N → ℝ) (τ : ℝ) (u : Fin N → ℝ) : Set (Fin N → ℝ) :=
  {x | a ⬝ᵥ x ≤ τ ∧ ∀ n : Fin N, 0 ≤ x n ∧ x n ≤ u n}

/-- Membership characterization for `halfspaceBox`. -/
@[simp]
lemma mem_halfspaceBox_iff {N : ℕ} {a : Fin N → ℝ} {τ : ℝ} {u x : Fin N → ℝ} :
    x ∈ halfspaceBox a τ u ↔ a ⬝ᵥ x ≤ τ ∧ ∀ n : Fin N, 0 ≤ x n ∧ x n ≤ u n :=
  Iff.rfl

/-- `halfspaceBox` is convex. -/
theorem convex_halfspaceBox {N : ℕ} (a : Fin N → ℝ) (τ : ℝ) (u : Fin N → ℝ) :
    Convex ℝ (halfspaceBox a τ u) := by
  intro x hx y hy c₁ c₂ hc₁ hc₂ hsum
  rw [mem_halfspaceBox_iff] at hx hy ⊢
  refine ⟨?_, fun n ↦ ?_⟩
  · have hdot : a ⬝ᵥ (c₁ • x + c₂ • y) = c₁ * (a ⬝ᵥ x) + c₂ * (a ⬝ᵥ y) := by
      simp [dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [hdot]
    calc
      c₁ * (a ⬝ᵥ x) + c₂ * (a ⬝ᵥ y) ≤ c₁ * τ + c₂ * τ :=
        add_le_add (mul_le_mul_of_nonneg_left hx.1 hc₁) (mul_le_mul_of_nonneg_left hy.1 hc₂)
      _ = τ := by
        calc
          c₁ * τ + c₂ * τ = (c₁ + c₂) * τ := by ring
          _ = τ := by rw [hsum, one_mul]
  · dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · calc
        (0 : ℝ) = c₁ * 0 + c₂ * 0 := by ring
        _ ≤ c₁ * x n + c₂ * y n :=
          add_le_add (mul_le_mul_of_nonneg_left (hx.2 n).1 hc₁)
            (mul_le_mul_of_nonneg_left (hy.2 n).1 hc₂)
    · calc
        c₁ * x n + c₂ * y n ≤ c₁ * u n + c₂ * u n :=
          add_le_add (mul_le_mul_of_nonneg_left (hx.2 n).2 hc₁)
            (mul_le_mul_of_nonneg_left (hy.2 n).2 hc₂)
        _ = u n := by
          calc
            c₁ * u n + c₂ * u n = (c₁ + c₂) * u n := by ring
            _ = u n := by rw [hsum, one_mul]

/-- `halfspaceBox` is closed. -/
theorem isClosed_halfspaceBox {N : ℕ} (a : Fin N → ℝ) (τ : ℝ) (u : Fin N → ℝ) :
    IsClosed (halfspaceBox a τ u) := by
  have hcont_sum : Continuous fun x : Fin N → ℝ ↦ ∑ n : Fin N, a n * x n := by
    induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert k s hks ih =>
      simp only [Finset.sum_insert hks]
      exact (continuous_const.mul (continuous_apply k)).add ih
  have heq : halfspaceBox a τ u =
      {x : Fin N → ℝ | ∑ n : Fin N, a n * x n ≤ τ} ∩
      (⋂ n : Fin N, {x : Fin N → ℝ | 0 ≤ x n}) ∩
      (⋂ n : Fin N, {x : Fin N → ℝ | x n ≤ u n}) := by
    ext x
    simp only [mem_halfspaceBox_iff, dotProduct, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_iInter]
    exact ⟨fun ⟨ha, hb⟩ ↦ ⟨⟨ha, fun n ↦ (hb n).1⟩, fun n ↦ (hb n).2⟩,
      fun ⟨⟨ha, hb1⟩, hb2⟩ ↦ ⟨ha, fun n ↦ ⟨hb1 n, hb2 n⟩⟩⟩
  rw [heq]
  refine ((isClosed_le hcont_sum continuous_const).inter (isClosed_iInter fun n ↦ ?_)).inter
    (isClosed_iInter fun n ↦ ?_)
  · exact isClosed_le continuous_const (continuous_apply n)
  · exact isClosed_le (continuous_apply n) continuous_const

/-- `halfspaceBox` is compact. -/
theorem isCompact_halfspaceBox {N : ℕ} (a : Fin N → ℝ) (τ : ℝ) (u : Fin N → ℝ) :
    IsCompact (halfspaceBox a τ u) := by
  have hbox : IsCompact (Set.pi Set.univ fun n : Fin N ↦ Set.Icc (0 : ℝ) (u n)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_halfspaceBox a τ u) fun x hx ↦ ?_
  rw [mem_halfspaceBox_iff] at hx
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
  exact hx.2

/-- Identification of `halfspaceBox a τ u` with the canonical `Matrix.halfspacePolyhedron` on
`Fin 1 ⊕ (Fin N ⊕ Fin N)`. -/
theorem halfspaceBox_eq_halfspacePolyhedron {N : ℕ} (a : Fin N → ℝ) (τ : ℝ) (u : Fin N → ℝ) :
    halfspaceBox a τ u =
      Matrix.halfspacePolyhedron
        (Matrix.of fun (row : Fin 1 ⊕ (Fin N ⊕ Fin N)) (n : Fin N) ↦
          match row with
          | Sum.inl _ => a n
          | Sum.inr (Sum.inl i) => if i = n then -1 else 0
          | Sum.inr (Sum.inr i) => if i = n then 1 else 0)
        (fun row ↦
          match row with
          | Sum.inl _ => τ
          | Sum.inr (Sum.inl _) => 0
          | Sum.inr (Sum.inr i) => u i) := by
  ext x
  rw [mem_halfspaceBox_iff, Matrix.mem_halfspacePolyhedron_iff]
  simp only [Pi.le_def, Sum.forall, Matrix.mulVec, dotProduct, Matrix.of_apply]
  constructor
  · rintro ⟨ha, hbox⟩
    refine ⟨fun _ ↦ ha, ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
    · simp only [ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      linarith [(hbox i).1]
    · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact (hbox i).2
  · rintro ⟨ha, hlo, hhi⟩
    refine ⟨ha 0, fun i ↦ ⟨?_, ?_⟩⟩
    · have h1 := hlo i
      simp only [ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte] at h1
      linarith
    · have h2 := hhi i
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h2
      exact h2

/-- Extreme vertices `V^{m}` of `halfspaceBox a τ u` (`\eqref{EQ:VCR:HULL}`). -/
def extremeVertices {N : ℕ} (a : Fin N → ℝ) (τ : ℝ) (u : Fin N → ℝ) : Set (Fin N → ℝ) :=
  Set.extremePoints ℝ (halfspaceBox a τ u)

/-- Active-hyperplane extreme vertices `\underline{V}^{m} = {x ∈ V^{m} : a ⬝ᵥ x = τ}`
(`\eqref{EQ:VCR:HULL}`). -/
def activeVertices {N : ℕ} (a : Fin N → ℝ) (τ : ℝ) (u : Fin N → ℝ) : Set (Fin N → ℝ) :=
  {x ∈ extremeVertices a τ u | a ⬝ᵥ x = τ}

private def activeSlice {N : ℕ} (a : Fin N → ℝ) (τ : ℝ) (u : Fin N → ℝ) : Set (Fin N → ℝ) :=
  {x | a ⬝ᵥ x = τ ∧ ∀ n : Fin N, 0 ≤ x n ∧ x n ≤ u n}

private lemma extremePoints_activeSlice_eq_activeVertices {N : ℕ} (a : Fin N → ℝ) (τ : ℝ)
    (u : Fin N → ℝ) :
    Set.extremePoints ℝ (activeSlice a τ u) = activeVertices a τ u := by
  ext x
  simp only [Set.extremePoints, activeVertices, extremeVertices, Set.mem_ofPred_eq,
    activeSlice]
  constructor
  · rintro ⟨⟨heq, hbox⟩, hext⟩
    refine ⟨⟨⟨le_of_eq heq, hbox⟩, fun y hy z hz hopen ↦ ?_⟩, heq⟩
    rcases hopen with ⟨c₁, c₂, hc₁, hc₂, hsum, hcomb⟩
    have hdot : a ⬝ᵥ x = c₁ * (a ⬝ᵥ y) + c₂ * (a ⬝ᵥ z) := by
      rw [← hcomb]
      simp [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hτ_comb : c₁ * τ + c₂ * τ = τ := by
      calc
        c₁ * τ + c₂ * τ = (c₁ + c₂) * τ := by ring
        _ = τ := by rw [hsum, one_mul]
    have hy_eq : a ⬝ᵥ y = τ := by nlinarith [hy.1, hz.1]
    have hz_eq : a ⬝ᵥ z = τ := by nlinarith [hy.1, hz.1]
    exact hext ⟨hy_eq, hy.2⟩ ⟨hz_eq, hz.2⟩ ⟨c₁, c₂, hc₁, hc₂, hsum, hcomb⟩
  · rintro ⟨⟨⟨_, hbox⟩, hext⟩, heq⟩
    refine ⟨⟨heq, hbox⟩, fun y hy z hz hopen ↦ ?_⟩
    exact hext ⟨le_of_eq hy.1, hy.2⟩ ⟨le_of_eq hz.1, hz.2⟩ hopen

private lemma activeVertices_zero_coeff_boundary {N : ℕ} {a : Fin N → ℝ} {τ : ℝ}
    {u x : Fin N → ℝ} (hx : x ∈ activeVertices a τ u) {i : Fin N} (hai0 : a i = 0) :
    x i = 0 ∨ x i = u i := by
  by_contra hnot
  push Not at hnot
  rw [← extremePoints_activeSlice_eq_activeVertices, Set.extremePoints, Set.mem_ofPred_eq] at hx
  rcases hx with ⟨⟨heq, hbox⟩, hext⟩
  have hi0 : 0 < x i := lt_of_le_of_ne (hbox i).1 (Ne.symm hnot.1)
  have hiu : x i < u i := lt_of_le_of_ne (hbox i).2 hnot.2
  let δ : ℝ := min (x i) (u i - x i) / 2
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    linarith [lt_min hi0 (sub_pos.mpr hiu)]
  have hδ_le_x : δ ≤ x i := by
    dsimp only [δ]
    linarith [min_le_left (x i) (u i - x i), lt_min hi0 (sub_pos.mpr hiu)]
  have hδ_le_ux : δ ≤ u i - x i := by
    dsimp only [δ]
    linarith [min_le_right (x i) (u i - x i), lt_min hi0 (sub_pos.mpr hiu)]
  have hy_mem : x + δ • Pi.single i 1 ∈ activeSlice a τ u := by
    refine ⟨?_, fun n ↦ ?_⟩
    · rw [dotProduct_add, heq, dotProduct_smul, dotProduct_single, mul_one, hai0,
        smul_eq_mul, mul_zero, add_zero]
    · by_cases hni : n = i
      · subst hni
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        exact ⟨by linarith, by linarith⟩
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hni, smul_eq_mul, mul_zero,
          add_zero]
        exact hbox n
  have hz_mem : x - δ • Pi.single i 1 ∈ activeSlice a τ u := by
    refine ⟨?_, fun n ↦ ?_⟩
    · rw [dotProduct_sub, heq, dotProduct_smul, dotProduct_single, mul_one, hai0,
        smul_eq_mul, mul_zero, sub_zero]
    · by_cases hni : n = i
      · subst hni
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        exact ⟨by linarith, by linarith⟩
      · simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne hni, smul_eq_mul, mul_zero,
          sub_zero]
        exact hbox n
  have hopen : x ∈ openSegment ℝ (x + δ • Pi.single i 1) (x - δ • Pi.single i 1) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext n
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hyx := hext hy_mem hz_mem hopen
  have h_eq_i := congrFun hyx i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, ↓reduceIte, mul_one,
    smul_eq_mul] at h_eq_i
  linarith

/-- Every active-hyperplane extreme vertex `x ∈ \underline{V}^{m}` has at most one coordinate
strictly in the interior `(0, u_n)`, i.e. lies on an edge of the box `[0, u]`
(`\eqref{EQ:VCR:HULL}`). -/
theorem activeVertices_edge_structure {N : ℕ} {a : Fin N → ℝ} {τ : ℝ} {u x : Fin N → ℝ}
    (hx : x ∈ activeVertices a τ u) {i j : Fin N} (hij : i ≠ j)
    (hi0 : 0 < x i) (hiu : x i < u i) (hj0 : 0 < x j) (hju : x j < u j) : False := by
  have hai_ne : a i ≠ 0 := by
    intro hai0
    rcases activeVertices_zero_coeff_boundary hx hai0 with h0 | hu <;> linarith
  have haj_ne : a j ≠ 0 := by
    intro haj0
    rcases activeVertices_zero_coeff_boundary hx haj0 with h0 | hu <;> linarith
  rw [← extremePoints_activeSlice_eq_activeVertices, Set.extremePoints, Set.mem_ofPred_eq] at hx
  rcases hx with ⟨⟨heq, hbox⟩, hext⟩
  let δ : ℝ := min (min (x i) (u i - x i)) (min (x j) (u j - x j)) / (1 + |a i| + |a j|)
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    apply div_pos
    · refine lt_min (lt_min hi0 (sub_pos.mpr hiu)) (lt_min hj0 (sub_pos.mpr hju))
    · have : 0 ≤ |a i| := abs_nonneg _
      have : 0 ≤ |a j| := abs_nonneg _
      linarith
  let d : Fin N → ℝ := fun n ↦
    if n = i then δ * a j else if n = j then -(δ * a i) else 0
  have hd_dot : a ⬝ᵥ d = 0 := by
    dsimp only [dotProduct, d]
    have hsum :
        (∑ n : Fin N, a n * (if n = i then δ * a j else if n = j then -(δ * a i) else 0)) =
          a i * (δ * a j) + a j * (-(δ * a i)) := by
      have hi_mem : i ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ i
      rw [← Finset.add_sum_erase _ _ hi_mem]
      have hj_mem : j ∈ (Finset.univ : Finset (Fin N)).erase i :=
        Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hj_mem]
      have hrest :
          ∑ n ∈ ((Finset.univ : Finset (Fin N)).erase i).erase j,
            a n * (if n = i then δ * a j else if n = j then -(δ * a i) else 0) = 0 := by
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        have hnj : n ≠ j := (Finset.mem_erase.mp hn).1
        have hni : n ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hn)).1
        simp [hni, hnj]
      rw [hrest, add_zero]
      simp [hij.symm]
    rw [hsum]
    ring
  have hd_bound : ∀ n : Fin N, |d n| ≤ x n ∧ |d n| ≤ u n - x n := by
    intro n
    dsimp only [d]
    split_ifs with hni hnj
    · subst hni
      have h_abs : |δ * a j| ≤ min (x n) (u n - x n) := by
        rw [abs_mul, abs_of_pos hδ_pos]
        have h1 : δ * |a j| ≤ δ * (1 + |a n| + |a j|) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hδ_pos)
          have : 0 ≤ |a n| := abs_nonneg _
          linarith
        have h2 : δ * (1 + |a n| + |a j|) =
            min (min (x n) (u n - x n)) (min (x j) (u j - x j)) := by
          dsimp only [δ]
          have hpos : 1 + |a n| + |a j| ≠ 0 := by
            have : 0 ≤ |a n| := abs_nonneg _
            have : 0 ≤ |a j| := abs_nonneg _
            linarith
          field_simp [hpos]
        exact le_trans (le_trans h1 (le_of_eq h2)) (min_le_left _ _)
      exact ⟨le_trans h_abs (min_le_left _ _), le_trans h_abs (min_le_right _ _)⟩
    · subst hnj
      rw [abs_neg, abs_mul, abs_of_pos hδ_pos]
      have h_abs : δ * |a i| ≤ min (x n) (u n - x n) := by
        have h1 : δ * |a i| ≤ δ * (1 + |a i| + |a n|) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hδ_pos)
          have : 0 ≤ |a n| := abs_nonneg _
          linarith
        have h2 : δ * (1 + |a i| + |a n|) =
            min (min (x i) (u i - x i)) (min (x n) (u n - x n)) := by
          dsimp only [δ]
          have hpos : 1 + |a i| + |a n| ≠ 0 := by
            have : 0 ≤ |a i| := abs_nonneg _
            have : 0 ≤ |a n| := abs_nonneg _
            linarith
          field_simp [hpos]
        exact le_trans (le_trans h1 (le_of_eq h2)) (min_le_right _ _)
      exact ⟨le_trans h_abs (min_le_left _ _), le_trans h_abs (min_le_right _ _)⟩
    · rw [abs_zero]
      exact ⟨(hbox n).1, sub_nonneg.mpr (hbox n).2⟩
  have hy_mem : x + d ∈ activeSlice a τ u := by
    refine ⟨?_, fun n ↦ ?_⟩
    · rw [dotProduct_add, heq, hd_dot, add_zero]
    · have hb := abs_le.mp (hd_bound n).1
      have hbu := abs_le.mp (hd_bound n).2
      dsimp only [Pi.add_apply]
      exact ⟨by linarith, by linarith⟩
  have hz_mem : x - d ∈ activeSlice a τ u := by
    refine ⟨?_, fun n ↦ ?_⟩
    · rw [dotProduct_sub, heq, hd_dot, sub_zero]
    · have hb := abs_le.mp (hd_bound n).1
      have hbu := abs_le.mp (hd_bound n).2
      dsimp only [Pi.sub_apply]
      exact ⟨by linarith, by linarith⟩
  have hopen : x ∈ openSegment ℝ (x + d) (x - d) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext n
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hyx := hext hy_mem hz_mem hopen
  have hd0 : d = 0 := by
    ext n
    have h1 := congrFun hyx n
    simp only [Pi.add_apply, Pi.zero_apply] at h1 ⊢
    linarith
  have hd_i := congrFun hd0 i
  dsimp only [d] at hd_i
  simp only [↓reduceIte] at hd_i
  exact haj_ne ((mul_eq_zero.mp hd_i).resolve_left (ne_of_gt hδ_pos))

/-- Finiteness of `activeVertices a τ u`. -/
theorem activeVertices_finite {N : ℕ} (a : Fin N → ℝ) (τ : ℝ) (u : Fin N → ℝ) :
    (activeVertices a τ u).Finite := by
  let cornerSet : Set (Fin N → ℝ) :=
    Set.range fun b : Fin N → Bool ↦ fun n ↦ if b n then u n else 0
  let edgeSet (i0 : {i : Fin N // a i ≠ 0}) (b : Fin N → Bool) : Set (Fin N → ℝ) :=
    {x | (∀ n : Fin N, n ≠ i0.1 → x n = if b n then u n else 0) ∧ a ⬝ᵥ x = τ}
  have hsub : activeVertices a τ u ⊆
      cornerSet ∪ ⋃ (i0 : {i : Fin N // a i ≠ 0}) (b : Fin N → Bool), edgeSet i0 b := by
    intro x hx
    by_cases h_all : ∀ n : Fin N, x n = 0 ∨ x n = u n
    · left
      choose b hb using fun n ↦
        show ∃ bn : Bool, x n = if bn then u n else 0 from by
          rcases h_all n with h0 | hu
          · exact ⟨false, by simpa using h0⟩
          · exact ⟨true, by simpa using hu⟩
      exact ⟨b, funext fun n ↦ (hb n).symm⟩
    · right
      push Not at h_all
      rcases h_all with ⟨i0, hi0_ne0, hi0_neu⟩
      have hbox := hx.1.1.2
      have hi0_gt0 : 0 < x i0 := lt_of_le_of_ne (hbox i0).1 (Ne.symm hi0_ne0)
      have hi0_ltu : x i0 < u i0 := lt_of_le_of_ne (hbox i0).2 hi0_neu
      have hai0_ne : a i0 ≠ 0 := by
        intro hai0
        rcases activeVertices_zero_coeff_boundary hx hai0 with h0 | hu <;> linarith
      have h_other : ∀ j : Fin N, j ≠ i0 → x j = 0 ∨ x j = u j := by
        intro j hji
        by_contra hnot
        push Not at hnot
        have hj_gt0 : 0 < x j := lt_of_le_of_ne (hbox j).1 (Ne.symm hnot.1)
        have hj_ltu : x j < u j := lt_of_le_of_ne (hbox j).2 hnot.2
        exact activeVertices_edge_structure hx hji hj_gt0 hj_ltu hi0_gt0 hi0_ltu
      let b : Fin N → Bool := fun n ↦ if x n = u n then true else false
      simp only [Set.mem_iUnion]
      refine ⟨⟨i0, hai0_ne⟩, b, fun n hni ↦ ?_, hx.2⟩
      rcases h_other n hni with h0 | hu
      · by_cases hxu : x n = u n
        · simp [b, hxu]
        · simp [b, h0]
      · simp [b, hu]
  refine Set.Finite.subset (Set.Finite.union (Set.finite_range _) ?_) hsub
  refine Set.finite_iUnion fun i0 ↦ Set.finite_iUnion fun b ↦ ?_
  by_cases hne : (edgeSet i0 b).Nonempty
  · rcases hne with ⟨x₀, hx₀⟩
    refine Set.Finite.subset (Set.finite_singleton x₀) fun x hx ↦ ?_
    rw [Set.mem_singleton_iff]
    ext n
    by_cases hni : n = i0.1
    · subst hni
      have hdot_eq : a ⬝ᵥ x = a ⬝ᵥ x₀ := hx.2.trans hx₀.2.symm
      dsimp only [dotProduct] at hdot_eq
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0.1),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i0.1)] at hdot_eq
      have hrest :
          ∑ m ∈ (Finset.univ : Finset (Fin N)).erase i0.1, a m * x m =
            ∑ m ∈ (Finset.univ : Finset (Fin N)).erase i0.1, a m * x₀ m := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmn : m ≠ i0.1 := (Finset.mem_erase.mp hm).1
        rw [hx.1 m hmn, hx₀.1 m hmn]
      rw [hrest] at hdot_eq
      have hprod : a i0.1 * x i0.1 = a i0.1 * x₀ i0.1 := add_right_cancel hdot_eq
      exact mul_left_cancel₀ i0.2 hprod
    · rw [hx.1 n hni, hx₀.1 n hni]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    exact Set.finite_empty

/-- The active hyperplane slice `{x ∈ [0, u] : a ⬝ᵥ x = τ}` equals the convex hull of its
active-hyperplane extreme vertices `\underline{V}^{m}` (`\eqref{EQ:VCR:HULL}`). -/
theorem activeSlice_eq_convexHull_activeVertices {N : ℕ} (a : Fin N → ℝ) (τ : ℝ) (u : Fin N → ℝ) :
    {x | a ⬝ᵥ x = τ ∧ ∀ n : Fin N, 0 ≤ x n ∧ x n ≤ u n} =
      convexHull ℝ (activeVertices a τ u) := by
  change activeSlice a τ u = convexHull ℝ (activeVertices a τ u)
  have hconv : Convex ℝ (activeSlice a τ u) := by
    intro x hx y hy c₁ c₂ hc₁ hc₂ hsum
    refine ⟨?_, fun n ↦ ?_⟩
    · have hdot : a ⬝ᵥ (c₁ • x + c₂ • y) = c₁ * (a ⬝ᵥ x) + c₂ * (a ⬝ᵥ y) := by
        simp [dotProduct_add, dotProduct_smul, smul_eq_mul]
      rw [hdot, hx.1, hy.1]
      calc
        c₁ * τ + c₂ * τ = (c₁ + c₂) * τ := by ring
        _ = τ := by rw [hsum, one_mul]
    · have hbox := convex_halfspaceBox 0 0 u
        ⟨by simp, hx.2⟩ ⟨by simp, hy.2⟩ hc₁ hc₂ hsum
      exact (mem_halfspaceBox_iff.mp hbox).2 n
  have hcont_sum : Continuous fun x : Fin N → ℝ ↦ ∑ n : Fin N, a n * x n := by
    induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert k s hks ih =>
      simp only [Finset.sum_insert hks]
      exact (continuous_const.mul (continuous_apply k)).add ih
  have hclosed : IsClosed (activeSlice a τ u) := by
    have heq : activeSlice a τ u =
        {x : Fin N → ℝ | ∑ n : Fin N, a n * x n = τ} ∩ halfspaceBox 0 0 u := by
      ext x
      simp [activeSlice, halfspaceBox, dotProduct]
    rw [heq]
    exact (isClosed_eq hcont_sum continuous_const).inter (isClosed_halfspaceBox 0 0 u)
  have hcomp : IsCompact (activeSlice a τ u) := by
    refine (isCompact_halfspaceBox 0 0 u).of_isClosed_subset hclosed fun x hx ↦ ?_
    simp [halfspaceBox, hx.2]
  have hkm := closure_convexHull_extremePoints hcomp hconv
  rw [extremePoints_activeSlice_eq_activeVertices] at hkm
  have hhull_closed : IsClosed (convexHull ℝ (activeVertices a τ u)) :=
    ((activeVertices_finite a τ u).isCompact_convexHull (𝕜 := ℝ)).isClosed
  rw [hhull_closed.closure_eq] at hkm
  exact hkm.symm

end HalfspaceBox

section OcclusionCulling

/-- Constraint `i` occludes constraint `j` (`I_o(i, j) = 1`) iff `a_i ⬝ᵥ x > τ` for every
active-hyperplane vertex `x ∈ \underline{V}^{j}` (`\eqref{EQ:VCR:OCC_IND}`). -/
def occludes {N : ℕ} (a_i a_j : Fin N → ℝ) (τ : ℝ) (u : Fin N → ℝ) : Prop :=
  ∀ x ∈ activeVertices a_j τ u, τ < a_i ⬝ᵥ x

/-- Occlusion indicator function `I_o(i, j) ∈ {0, 1}` (`\eqref{EQ:VCR:OCC_IND}`). -/
noncomputable def occlusionIndicator {N : ℕ} (a_i a_j : Fin N → ℝ) (τ : ℝ) (u : Fin N → ℝ) : ℝ :=
  by classical exact if occludes a_i a_j τ u then 1 else 0

/-- Half-space inclusion theorem (`\eqref{EQ:VCR:OCC_IND}`): for `τ ≥ 0` and `0 ≤ u`, if
constraint `i` occludes constraint `j`, then `H^{i} ⊆ H^{j}` (with `a_j ⬝ᵥ x < τ` for every
`x ∈ H^{i}`). -/
theorem occludes_subset_halfspace {N : ℕ} {a_i a_j : Fin N → ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    {u : Fin N → ℝ} (_hu : ∀ n, 0 ≤ u n) (hocc : occludes a_i a_j τ u) :
    halfspaceBox a_i τ u ⊆ halfspaceBox a_j τ u := by
  intro x hx
  rw [mem_halfspaceBox_iff] at hx ⊢
  refine ⟨?_, hx.2⟩
  by_contra hgt
  push Not at hgt
  have hpos : 0 < a_j ⬝ᵥ x := lt_of_le_of_lt hτ hgt
  let θ : ℝ := τ / (a_j ⬝ᵥ x)
  have hθ0 : 0 ≤ θ := div_nonneg hτ (le_of_lt hpos)
  have hθ1 : θ < 1 := (div_lt_one hpos).mpr hgt
  let z : Fin N → ℝ := θ • x
  have hz_slice : z ∈ {y | a_j ⬝ᵥ y = τ ∧ ∀ n : Fin N, 0 ≤ y n ∧ y n ≤ u n} := by
    refine ⟨?_, fun n ↦ ?_⟩
    · dsimp only [z]
      rw [dotProduct_smul, smul_eq_mul]
      dsimp only [θ]
      field_simp [ne_of_gt hpos]
    · dsimp only [z, Pi.smul_apply, smul_eq_mul]
      refine ⟨mul_nonneg hθ0 (hx.2 n).1, ?_⟩
      calc
        θ * x n ≤ 1 * u n := mul_le_mul (le_of_lt hθ1) (hx.2 n).2 (hx.2 n).1 zero_le_one
        _ = u n := one_mul _
  rw [activeSlice_eq_convexHull_activeVertices] at hz_slice
  have h_half_conv : Convex ℝ {y : Fin N → ℝ | τ < a_i ⬝ᵥ y} := by
    intro y₁ hy₁ y₂ hy₂ c₁ c₂ hc₁ hc₂ hsum
    simp only [Set.mem_ofPred_eq] at hy₁ hy₂ ⊢
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    rcases eq_or_lt_of_le hc₁ with rfl | hc₁_pos
    · simp only [zero_add] at hsum
      subst hsum
      simpa using hy₂
    · have h1 : c₁ * τ < c₁ * (a_i ⬝ᵥ y₁) := mul_lt_mul_of_pos_left hy₁ hc₁_pos
      have h2 : c₂ * τ ≤ c₂ * (a_i ⬝ᵥ y₂) := mul_le_mul_of_nonneg_left (le_of_lt hy₂) hc₂
      calc
        τ = (c₁ + c₂) * τ := by rw [hsum, one_mul]
        _ = c₁ * τ + c₂ * τ := by ring
        _ < c₁ * (a_i ⬝ᵥ y₁) + c₂ * (a_i ⬝ᵥ y₂) := add_lt_add_of_lt_of_le h1 h2
  have hz_gt : τ < a_i ⬝ᵥ z :=
    convexHull_min hocc h_half_conv hz_slice
  have hz_le : a_i ⬝ᵥ z ≤ τ := by
    dsimp only [z]
    rw [dotProduct_smul, smul_eq_mul]
    calc
      θ * (a_i ⬝ᵥ x) ≤ 1 * τ := by
        by_cases haix : 0 ≤ a_i ⬝ᵥ x
        · exact mul_le_mul (le_of_lt hθ1) hx.1 haix zero_le_one
        · push Not at haix
          have : θ * (a_i ⬝ᵥ x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ0 (le_of_lt haix)
          linarith
      _ = τ := one_mul _
  linarith

/-- Irreflexivity of `occludes` whenever `activeVertices a τ u` is nonempty. -/
theorem occludes_irrefl {N : ℕ} {a : Fin N → ℝ} {τ : ℝ} {u : Fin N → ℝ}
    (hne : (activeVertices a τ u).Nonempty) :
    ¬ occludes a a τ u := by
  intro hocc
  rcases hne with ⟨x, hx⟩
  have hlt := hocc x hx
  have heq := hx.2
  linarith

/-- Transitivity of `occludes` for `τ ≥ 0` and `0 ≤ u`. -/
theorem occludes_trans {N : ℕ} {a_i a_j a_k : Fin N → ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    {u : Fin N → ℝ} (_hu : ∀ n, 0 ≤ u n)
    (hij : occludes a_i a_j τ u) (hjk : occludes a_j a_k τ u) :
    occludes a_i a_k τ u := by
  intro x hx
  have hjx : τ < a_j ⬝ᵥ x := hjk x hx
  have hpos : 0 < a_j ⬝ᵥ x := lt_of_le_of_lt hτ hjx
  let θ : ℝ := τ / (a_j ⬝ᵥ x)
  have hθ0 : 0 ≤ θ := div_nonneg hτ (le_of_lt hpos)
  have hθ1 : θ < 1 := (div_lt_one hpos).mpr hjx
  let z : Fin N → ℝ := θ • x
  have hz_slice : z ∈ {y | a_j ⬝ᵥ y = τ ∧ ∀ n : Fin N, 0 ≤ y n ∧ y n ≤ u n} := by
    refine ⟨?_, fun n ↦ ?_⟩
    · dsimp only [z]
      rw [dotProduct_smul, smul_eq_mul]
      dsimp only [θ]
      field_simp [ne_of_gt hpos]
    · dsimp only [z, Pi.smul_apply, smul_eq_mul]
      refine ⟨mul_nonneg hθ0 (hx.1.1.2 n).1, ?_⟩
      calc
        θ * x n ≤ 1 * u n := mul_le_mul (le_of_lt hθ1) (hx.1.1.2 n).2 (hx.1.1.2 n).1 zero_le_one
        _ = u n := one_mul _
  rw [activeSlice_eq_convexHull_activeVertices] at hz_slice
  have h_half_conv : Convex ℝ {y : Fin N → ℝ | τ < a_i ⬝ᵥ y} := by
    intro y₁ hy₁ y₂ hy₂ c₁ c₂ hc₁ hc₂ hsum
    simp only [Set.mem_ofPred_eq] at hy₁ hy₂ ⊢
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    rcases eq_or_lt_of_le hc₁ with rfl | hc₁_pos
    · simp only [zero_add] at hsum
      subst hsum
      simpa using hy₂
    · have h1 : c₁ * τ < c₁ * (a_i ⬝ᵥ y₁) := mul_lt_mul_of_pos_left hy₁ hc₁_pos
      have h2 : c₂ * τ ≤ c₂ * (a_i ⬝ᵥ y₂) := mul_le_mul_of_nonneg_left (le_of_lt hy₂) hc₂
      calc
        τ = (c₁ + c₂) * τ := by rw [hsum, one_mul]
        _ = c₁ * τ + c₂ * τ := by ring
        _ < c₁ * (a_i ⬝ᵥ y₁) + c₂ * (a_i ⬝ᵥ y₂) := add_lt_add_of_lt_of_le h1 h2
  have hz_gt : τ < a_i ⬝ᵥ z := convexHull_min hij h_half_conv hz_slice
  dsimp only [z, θ] at hz_gt
  rw [dotProduct_smul, smul_eq_mul] at hz_gt
  have hτ_pos : 0 < τ := by
    by_contra hτ0
    have hτ_eq : τ = 0 := le_antisymm (not_lt.mp hτ0) hτ
    rw [hτ_eq] at hz_gt
    simp at hz_gt
  have hmul : τ * (a_j ⬝ᵥ x) < τ * (a_i ⬝ᵥ x) := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hpos] at hz_gt
    linarith
  have hji : a_j ⬝ᵥ x < a_i ⬝ᵥ x := lt_of_mul_lt_mul_left hmul (le_of_lt hτ_pos)
  exact lt_trans hjx hji

/-- Non-occluded constraint index set `Ξ = {j : ∀ i ≠ j, I_o(i, j) = 0}`
(`\eqref{EQ:VCR:MIN_OCC_SET}`). -/
def nonOccludedSet {M N : ℕ} (a : Fin M → Fin N → ℝ) (τ : ℝ) (u : Fin N → ℝ) : Set (Fin M) :=
  {j | ∀ i : Fin M, i ≠ j → ¬ occludes (a i) (a j) τ u}

private lemma exists_nonOccluded_majorant_aux {M N : ℕ} (a : Fin M → Fin N → ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) {u : Fin N → ℝ} (hu : ∀ n, 0 ≤ u n) :
    ∀ (k : ℕ) (j : Fin M), (activeVertices (a j) τ u).Nonempty →
      (by classical exact
        (Finset.univ.filter fun i : Fin M ↦ i ≠ j ∧ occludes (a i) (a j) τ u).card ≤ k) →
      ∃ i ∈ nonOccludedSet a τ u, halfspaceBox (a i) τ u ⊆ halfspaceBox (a j) τ u := by
  classical
  intro k
  induction k with
  | zero =>
    intro j _ hcard0
    refine ⟨j, fun i hij hocc ↦ ?_, Set.Subset.rfl⟩
    have hmem : i ∈ Finset.univ.filter fun m : Fin M ↦ m ≠ j ∧ occludes (a m) (a j) τ u :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij, hocc⟩
    have hpos : 0 < (Finset.univ.filter fun m : Fin M ↦ m ≠ j ∧ occludes (a m) (a j) τ u).card :=
      Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  | succ k ih =>
    intro j hj_ne hcard
    by_cases hj : j ∈ nonOccludedSet a τ u
    · exact ⟨j, hj, Set.Subset.rfl⟩
    · simp only [nonOccludedSet, Set.mem_ofPred_eq, not_forall, Classical.not_not] at hj
      rcases hj with ⟨m, hmj, hm_occ⟩
      have hm_ne : (activeVertices (a m) τ u).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have hj_self : occludes (a j) (a j) τ u :=
          occludes_trans hτ hu (fun x hx ↦ by simp [hempty] at hx) hm_occ
        exact occludes_irrefl hj_ne hj_self
      let S_m := Finset.univ.filter fun r : Fin M ↦ r ≠ m ∧ occludes (a r) (a m) τ u
      let S_j := Finset.univ.filter fun r : Fin M ↦ r ≠ j ∧ occludes (a r) (a j) τ u
      have hsub : S_m ⊂ S_j := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun r hr ↦ ?_, ?_⟩
        · simp only [S_m, S_j, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          have hrj_occ : occludes (a r) (a j) τ u := occludes_trans hτ hu hr.2 hm_occ
          refine ⟨fun hrj ↦ ?_, hrj_occ⟩
          subst hrj
          exact occludes_irrefl hj_ne hrj_occ
        · intro heq
          have hm_mem_j : m ∈ S_j := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmj, hm_occ⟩
          rw [← heq] at hm_mem_j
          exact (Finset.mem_filter.mp hm_mem_j).2.1 rfl
      have hSj_le : S_j.card ≤ k + 1 := hcard
      have hcard_m : S_m.card ≤ k := by
        have hlt := Finset.card_lt_card hsub
        omega
      rcases ih m hm_ne hcard_m with ⟨i, hi_nonocc, hi_sub_m⟩
      exact ⟨i, hi_nonocc, hi_sub_m.trans (occludes_subset_halfspace hτ hu hm_occ)⟩

/-- Exact feasible-set preservation (`\eqref{EQ:VCR:MIN_OCC_SET}`): for `τ ≥ 0`, `0 ≤ u`, and at
least one active constraint `(activeVertices (a i₀) τ u).Nonempty`, intersecting only over the
non-occluded set `Ξ` yields the exact same feasible polytope as intersecting over all `M`
constraints. -/
theorem nonOccludedSet_iInter_eq {M N : ℕ} (a : Fin M → Fin N → ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    {u : Fin N → ℝ} (hu : ∀ n, 0 ≤ u n)
    (hactive : ∃ i₀ : Fin M, (activeVertices (a i₀) τ u).Nonempty) :
    (⋂ j ∈ nonOccludedSet a τ u, halfspaceBox (a j) τ u) =
      ⋂ j : Fin M, halfspaceBox (a j) τ u := by
  classical
  ext x
  simp only [Set.mem_iInter]
  constructor
  · intro hx j
    by_cases hj_ne : (activeVertices (a j) τ u).Nonempty
    · rcases exists_nonOccluded_majorant_aux a hτ hu M j hj_ne
          ((Finset.card_le_univ _).trans_eq (Fintype.card_fin M)) with
        ⟨i, hi_nonocc, hi_sub⟩
      exact hi_sub (hx i hi_nonocc)
    · rw [Set.not_nonempty_iff_eq_empty] at hj_ne
      rcases hactive with ⟨i₀, hi₀_ne⟩
      have hocc_i0_j : occludes (a i₀) (a j) τ u := fun y hy ↦ by simp [hj_ne] at hy
      rcases exists_nonOccluded_majorant_aux a hτ hu M i₀ hi₀_ne
          ((Finset.card_le_univ _).trans_eq (Fintype.card_fin M)) with
        ⟨i, hi_nonocc, hi_sub_i0⟩
      exact (hi_sub_i0.trans (occludes_subset_halfspace hτ hu hocc_i0_j)) (hx i hi_nonocc)
  · intro hx j _
    exact hx j

/-- Minimum Euclidean norm over the active-hyperplane vertices `\underline{V}^{m}`
(`\eqref{EQ:VCR:MIN_DIST}`). -/
noncomputable def minActiveVertexNorm {N : ℕ} (a : Fin N → ℝ) (τ : ℝ) (u : Fin N → ℝ) : ℝ :=
  sInf ((fun x : Fin N → ℝ ↦ ‖(WithLp.equiv 2 (Fin N → ℝ)).symm x‖) '' activeVertices a τ u)

/-- Minimum-norm vertex necessary condition (`\eqref{EQ:VCR:MIN_DIST}`): for `τ > 0`, `0 ≤ u`,
and nonempty `\underline{V}^{j}`, if constraint `i` occludes constraint `j`, then the closest
active vertex to the origin on `i` has strictly smaller Euclidean norm than that on `j`. -/
private lemma mem_activeVertices_of_edge_and_zero_coeff {N : ℕ} {a : Fin N → ℝ} {τ : ℝ}
    {u v : Fin N → ℝ} (heq : a ⬝ᵥ v = τ) (hbox : ∀ n : Fin N, 0 ≤ v n ∧ v n ≤ u n)
    (hedge : ∀ n₁ n₂ : Fin N, n₁ ≠ n₂ → 0 < v n₁ → v n₁ < u n₁ → 0 < v n₂ → v n₂ < u n₂ → False)
    (hzero : ∀ n : Fin N, a n = 0 → v n = 0 ∨ v n = u n) :
    v ∈ activeVertices a τ u := by
  rw [← extremePoints_activeSlice_eq_activeVertices, Set.extremePoints, Set.mem_ofPred_eq]
  refine ⟨⟨heq, hbox⟩, fun y hy z hz hopen ↦ ?_⟩
  rcases hopen with ⟨c₁, c₂, hc₁, hc₂, hsum, hcomb⟩
  have h_bdry_eq : ∀ n : Fin N, v n = 0 ∨ v n = u n → y n = v n := by
    intro n hn
    have hc := congrFun hcomb n
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc
    have hy0 := (hy.2 n).1; have hyu := (hy.2 n).2
    have hz0 := (hz.2 n).1; have hzu := (hz.2 n).2
    rcases hn with h0 | hu
    · nlinarith
    · nlinarith
  by_cases hall : ∀ n : Fin N, v n = 0 ∨ v n = u n
  · ext n; exact h_bdry_eq n (hall n)
  · push Not at hall
    rcases hall with ⟨n₀, hn₀0, hn₀u⟩
    have hn₀_gt : 0 < v n₀ := lt_of_le_of_ne (hbox n₀).1 (Ne.symm hn₀0)
    have hn₀_lt : v n₀ < u n₀ := lt_of_le_of_ne (hbox n₀).2 hn₀u
    have han₀_ne : a n₀ ≠ 0 := by
      intro han₀0
      rcases hzero n₀ han₀0 with h0 | hu <;> contradiction
    have h_other : ∀ n : Fin N, n ≠ n₀ → y n = v n := by
      intro n hnn₀
      refine h_bdry_eq n ?_
      by_contra hnot
      push Not at hnot
      exact hedge n n₀ hnn₀
        (lt_of_le_of_ne (hbox n).1 (Ne.symm hnot.1))
        (lt_of_le_of_ne (hbox n).2 hnot.2)
        hn₀_gt hn₀_lt
    have hdot_eq : a ⬝ᵥ y = a ⬝ᵥ v := hy.1.trans heq.symm
    dsimp only [dotProduct] at hdot_eq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ n₀)] at hdot_eq
    have hrest :
        ∑ n ∈ (Finset.univ : Finset (Fin N)).erase n₀, a n * y n =
          ∑ n ∈ (Finset.univ : Finset (Fin N)).erase n₀, a n * v n := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [h_other n (Finset.mem_erase.mp hn).1]
    rw [hrest] at hdot_eq
    have hyn₀ : y n₀ = v n₀ := mul_left_cancel₀ han₀_ne (add_right_cancel hdot_eq)
    ext n
    by_cases hnn₀ : n = n₀
    · subst hnn₀; exact hyn₀
    · exact h_other n hnn₀

private lemma drop_zero_coeff_to_activeVertex {N : ℕ} {a : Fin N → ℝ} {τ : ℝ}
    {u x w : Fin N → ℝ} (heq : a ⬝ᵥ w = τ) (hwx : ∀ n : Fin N, 0 ≤ w n ∧ w n ≤ x n)
    (hx_le_u : ∀ n : Fin N, x n ≤ u n) (hw_ne_x : w ≠ x)
    (hedge : ∀ n₁ n₂ : Fin N, n₁ ≠ n₂ → 0 < w n₁ → w n₁ < u n₁ → 0 < w n₂ → w n₂ < u n₂ → False) :
    ∃ v ∈ activeVertices a τ u, (∀ n : Fin N, 0 ≤ v n ∧ v n ≤ x n) ∧ v ≠ x := by
  by_cases hzero : ∀ n : Fin N, a n = 0 → w n = 0 ∨ w n = u n
  · exact ⟨w, mem_activeVertices_of_edge_and_zero_coeff heq
      (fun n ↦ ⟨(hwx n).1, le_trans (hwx n).2 (hx_le_u n)⟩) hedge hzero, hwx, hw_ne_x⟩
  · push Not at hzero
    rcases hzero with ⟨p₀, hap₀, hwp₀0, hwp₀u⟩
    let v : Fin N → ℝ := Function.update w p₀ 0
    have hv_eq : a ⬝ᵥ v = τ := by
      rw [← heq]
      dsimp only [dotProduct, v]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]
      simp only [Function.update_self, hap₀, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hn).1]
    have hvx : ∀ n : Fin N, 0 ≤ v n ∧ v n ≤ x n := by
      intro n
      dsimp only [v]
      by_cases hnp : n = p₀
      · subst hnp
        simp only [Function.update_self, le_refl, true_and]
        exact le_trans (hwx n).1 (hwx n).2
      · simp only [Function.update_of_ne hnp]
        exact hwx n
    have hv_ne_x : v ≠ x := by
      intro hv_eq_x
      have hvp := congrFun hv_eq_x p₀
      dsimp only [v] at hvp
      simp only [Function.update_self] at hvp
      have hwp_gt : 0 < w p₀ := lt_of_le_of_ne (hwx p₀).1 (Ne.symm hwp₀0)
      linarith [(hwx p₀).2]
    have hv_all_bdry : ∀ n : Fin N, v n = 0 ∨ v n = u n := by
      intro n
      by_cases hnp : n = p₀
      · left; subst hnp; simp [v]
      · simp only [v, Function.update_of_ne hnp]
        by_contra hnot
        push Not at hnot
        exact hedge n p₀ hnp
          (lt_of_le_of_ne (hwx n).1 (Ne.symm hnot.1))
          (lt_of_le_of_ne (le_trans (hwx n).2 (hx_le_u n)) hnot.2)
          (lt_of_le_of_ne (hwx p₀).1 (Ne.symm hwp₀0))
          (lt_of_le_of_ne (le_trans (hwx p₀).2 (hx_le_u p₀)) hwp₀u)
    refine ⟨v, mem_activeVertices_of_edge_and_zero_coeff hv_eq
      (fun n ↦ ⟨(hvx n).1, le_trans (hvx n).2 (hx_le_u n)⟩) ?_ ?_, hvx, hv_ne_x⟩
    · intro n₁ n₂ _ h1 _ _ _
      rcases hv_all_bdry n₁ with h0 | hu <;> linarith [(hvx n₁).2, hx_le_u n₁]
    · intro n _
      exact hv_all_bdry n

private lemma exists_activeVertex_lt_of_gt_aux {N : ℕ} {a_i a_j : Fin N → ℝ} {τ : ℝ} (hτ : 0 < τ)
    {u x : Fin N → ℝ} (hx : x ∈ activeVertices a_j τ u) :
    ∀ (k : ℕ) (y : Fin N → ℝ),
      (by classical exact (Finset.univ.filter fun n : Fin N ↦ 0 < y n).card ≤ k) →
      (∀ n : Fin N, 0 ≤ y n ∧ y n ≤ x n) →
      (∀ n₁ n₂ : Fin N, n₁ ≠ n₂ → 0 < y n₁ → y n₁ < u n₁ → 0 < y n₂ → y n₂ < u n₂ → False) →
      τ < a_i ⬝ᵥ y →
      ∃ v ∈ activeVertices a_i τ u, (∀ n : Fin N, 0 ≤ v n ∧ v n ≤ x n) ∧ v ≠ x := by
  classical
  have hx_box : ∀ n : Fin N, 0 ≤ x n ∧ x n ≤ u n := hx.1.1.2
  have hx_edge : ∀ n₁ n₂ : Fin N, n₁ ≠ n₂ →
      0 < x n₁ → x n₁ < u n₁ → 0 < x n₂ → x n₂ < u n₂ → False :=
    fun _ _ hne h1 h1u h2 h2u ↦ activeVertices_edge_structure hx hne h1 h1u h2 h2u
  intro k
  induction k with
  | zero =>
    intro y hcard0 hyx _ hy_gt
    have hy0 : y = 0 := by
      ext n
      by_contra hyn0
      have hpos : 0 < y n := lt_of_le_of_ne (hyx n).1 (Ne.symm hyn0)
      have hmem : n ∈ Finset.univ.filter fun m : Fin N ↦ 0 < y m :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ n, hpos⟩
      have hcp : 0 < (Finset.univ.filter fun m : Fin N ↦ 0 < y m).card :=
        Finset.card_pos.mpr ⟨n, hmem⟩
      omega
    rw [hy0, dotProduct_zero] at hy_gt
    linarith
  | succ k ih =>
    intro y hcard hyx hy_edge hy_gt
    have hex_pos_term : ∃ m : Fin N, 0 < a_i m * y m := by
      by_contra hall
      push Not at hall
      have hle : a_i ⬝ᵥ y ≤ 0 := Finset.sum_nonpos fun n _ ↦ hall n
      linarith
    have hex_m : ∃ m : Fin N, 0 < a_i m ∧ 0 < y m ∧
        (∀ n₀ : Fin N, 0 < y n₀ → y n₀ < u n₀ → 0 < a_i n₀ → m = n₀) := by
      by_cases hex_int : ∃ n₀ : Fin N, 0 < y n₀ ∧ y n₀ < u n₀ ∧ 0 < a_i n₀
      · rcases hex_int with ⟨n₀, hyn₀, hyn₀u, hain₀⟩
        refine ⟨n₀, hain₀, hyn₀, fun n₁ hyn₁ hyn₁u _ ↦ ?_⟩
        by_contra hne
        exact hy_edge n₁ n₀ (fun h ↦ hne h.symm) hyn₁ hyn₁u hyn₀ hyn₀u
      · push Not at hex_int
        rcases hex_pos_term with ⟨m, hm_prod⟩
        have hym_ne : y m ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hm_prod; exact lt_irrefl 0 hm_prod
        have hym_pos : 0 < y m := lt_of_le_of_ne (hyx m).1 (Ne.symm hym_ne)
        have haim_pos : 0 < a_i m := pos_of_mul_pos_left hm_prod (le_of_lt hym_pos)
        exact ⟨m, haim_pos, hym_pos, fun n₀ hyn₀ hyn₀u hain₀ ↦
          absurd hain₀ (not_lt.mpr (hex_int n₀ hyn₀ hyn₀u))⟩
    rcases hex_m with ⟨m, haim_pos, hym_pos, hm_pref⟩
    let y' : Fin N → ℝ := Function.update y m 0
    have hdot_split : a_i ⬝ᵥ y = a_i ⬝ᵥ y' + a_i m * y m := by
      dsimp only [dotProduct, y']
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
      simp only [Function.update_self, mul_zero, zero_add]
      have hrest :
          ∑ n ∈ (Finset.univ : Finset (Fin N)).erase m, a_i n * y n =
            ∑ n ∈ (Finset.univ : Finset (Fin N)).erase m,
              a_i n * Function.update y m 0 n := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hn).1]
      rw [hrest]
      ring
    by_cases hgt' : τ < a_i ⬝ᵥ y'
    · have hsub_s : (Finset.univ.filter fun n : Fin N ↦ 0 < y' n) ⊂
          (Finset.univ.filter fun n : Fin N ↦ 0 < y n) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun n hn ↦ ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, y'] at hn ⊢
          by_cases hnm : n = m
          · subst hnm; simp at hn
          · rwa [Function.update_of_ne hnm] at hn
        · intro heq
          have hm_in : m ∈ Finset.univ.filter fun n : Fin N ↦ 0 < y n :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ m, hym_pos⟩
          rw [← heq] at hm_in
          simp [y'] at hm_in
      have hcard' : (Finset.univ.filter fun n : Fin N ↦ 0 < y' n).card ≤ k := by
        have hlt := Finset.card_lt_card hsub_s
        omega
      refine ih y' hcard' (fun n ↦ ?_) (fun n₁ n₂ hne h1 h1u h2 h2u ↦ ?_) hgt'
      · dsimp only [y']
        by_cases hnm : n = m
        · subst hnm
          simp only [Function.update_self, le_refl, true_and]
          exact (hx_box n).1
        · simp only [Function.update_of_ne hnm]
          exact hyx n
      · dsimp only [y'] at h1 h1u h2 h2u
        have h1_ne : n₁ ≠ m := by intro h; subst h; simp at h1
        have h2_ne : n₂ ≠ m := by intro h; subst h; simp at h2
        rw [Function.update_of_ne h1_ne] at h1 h1u
        rw [Function.update_of_ne h2_ne] at h2 h2u
        exact hy_edge n₁ n₂ hne h1 h1u h2 h2u
    · push Not at hgt'
      let t : ℝ := (τ - a_i ⬝ᵥ y') / a_i m
      have ht_nonneg : 0 ≤ t := div_nonneg (sub_nonneg.mpr hgt') (le_of_lt haim_pos)
      have ht_lt_ym : t < y m := by
        rw [div_lt_iff₀ haim_pos]
        linarith
      let w : Fin N → ℝ := Function.update y m t
      have hw_eq : a_i ⬝ᵥ w = τ := by
        dsimp only [dotProduct, w]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
        simp only [Function.update_self]
        have hrest :
            ∑ n ∈ (Finset.univ : Finset (Fin N)).erase m,
              a_i n * Function.update y m t n = a_i ⬝ᵥ y' := by
          dsimp only [dotProduct, y']
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
          simp only [Function.update_self, mul_zero, zero_add]
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hnm := (Finset.mem_erase.mp hn).1
          rw [Function.update_of_ne hnm, Function.update_of_ne hnm]
        rw [hrest]
        dsimp only [t]
        field_simp [ne_of_gt haim_pos]
        ring
      have hwx : ∀ n : Fin N, 0 ≤ w n ∧ w n ≤ x n := by
        intro n
        dsimp only [w]
        by_cases hnm : n = m
        · subst hnm
          simp only [Function.update_self]
          exact ⟨ht_nonneg, le_trans (le_of_lt ht_lt_ym) (hyx n).2⟩
        · simp only [Function.update_of_ne hnm]
          exact hyx n
      have hw_ne_x : w ≠ x := by
        intro hwx_eq
        have hwm := congrFun hwx_eq m
        dsimp only [w] at hwm
        simp only [Function.update_self] at hwm
        linarith [(hyx m).2]
      by_cases hw_edge :
          ∀ n₁ n₂ : Fin N, n₁ ≠ n₂ → 0 < w n₁ → w n₁ < u n₁ → 0 < w n₂ → w n₂ < u n₂ → False
      · exact drop_zero_coeff_to_activeVertex hw_eq hwx (fun n ↦ (hx_box n).2) hw_ne_x hw_edge
      · push Not at hw_edge
        rcases hw_edge with ⟨n₁, n₂, hn₁₂, hw1_pos, hw1_lt, hw2_pos, hw2_lt⟩
        have hex_other : ∃ n₀ : Fin N, n₀ ≠ m ∧ 0 < y n₀ ∧ y n₀ < u n₀ := by
          by_cases hn₁m : n₁ = m
          · subst hn₁m
            refine ⟨n₂, hn₁₂.symm, ?_, ?_⟩
            · simpa [w, Function.update_of_ne hn₁₂.symm] using hw2_pos
            · simpa [w, Function.update_of_ne hn₁₂.symm] using hw2_lt
          · refine ⟨n₁, hn₁m, ?_, ?_⟩
            · simpa [w, Function.update_of_ne hn₁m] using hw1_pos
            · simpa [w, Function.update_of_ne hn₁m] using hw1_lt
        rcases hex_other with ⟨n₀, hn₀m, hyn₀_pos, hyn₀_lt⟩
        have hain₀_le : a_i n₀ ≤ 0 := by
          by_contra hain₀_pos
          push Not at hain₀_pos
          exact hn₀m.symm (hm_pref n₀ hyn₀_pos hyn₀_lt hain₀_pos)
        have h_all_other_bdry : ∀ n : Fin N, n ≠ m → n ≠ n₀ → w n = 0 ∨ w n = u n := by
          intro n hnm hnn₀
          simp only [w, Function.update_of_ne hnm]
          by_contra hnot
          push Not at hnot
          exact hy_edge n n₀ hnn₀
            (lt_of_le_of_ne (hyx n).1 (Ne.symm hnot.1))
            (lt_of_le_of_ne (le_trans (hyx n).2 (hx_box n).2) hnot.2)
            hyn₀_pos hyn₀_lt
        have hwn₀_eq : w n₀ = y n₀ := by simp [w, Function.update_of_ne hn₀m]
        have hwm_eq : w m = t := by simp [w]
        rcases eq_or_lt_of_le hain₀_le with hain₀0 | hain₀_neg
        · let w' : Fin N → ℝ := Function.update w n₀ 0
          have hw'_eq : a_i ⬝ᵥ w' = τ := by
            rw [← hw_eq]
            dsimp only [dotProduct, w']
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n₀),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ n₀)]
            simp only [Function.update_self, hain₀0, zero_mul, zero_add]
            refine Finset.sum_congr rfl fun n hn ↦ ?_
            rw [Function.update_of_ne (Finset.mem_erase.mp hn).1]
          have hw'x : ∀ n : Fin N, 0 ≤ w' n ∧ w' n ≤ x n := by
            intro n
            dsimp only [w']
            by_cases hnn₀ : n = n₀
            · subst hnn₀
              simp only [Function.update_self, le_refl, true_and]
              exact (hx_box n).1
            · simp only [Function.update_of_ne hnn₀]
              exact hwx n
          have hw'_ne_x : w' ≠ x := by
            intro h_eq
            have h0 := congrFun h_eq n₀
            dsimp only [w'] at h0
            simp only [Function.update_self] at h0
            linarith [hyn₀_pos, (hyx n₀).2]
          refine drop_zero_coeff_to_activeVertex hw'_eq hw'x (fun n ↦ (hx_box n).2) hw'_ne_x ?_
          intro p₁ p₂ hp₁₂ hp1 hp1u hp2 hp2u
          have hp₁_ne : p₁ ≠ m ∧ p₁ ≠ n₀ := by
            refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
            · subst h
              have hp₂m : p₂ ≠ p₁ := hp₁₂.symm
              have hp₂n₀ : p₂ ≠ n₀ := by
                intro h2; subst h2; simp [w'] at hp2
              rcases h_all_other_bdry p₂ hp₂m hp₂n₀ with h0 | hu
              · simp [w', Function.update_of_ne hp₂n₀, h0] at hp2
              · simp [w', Function.update_of_ne hp₂n₀, hu] at hp2u
            · subst h; simp [w'] at hp1
          rcases h_all_other_bdry p₁ hp₁_ne.1 hp₁_ne.2 with h0 | hu
          · simp [w', Function.update_of_ne hp₁_ne.2, h0] at hp1
          · simp [w', Function.update_of_ne hp₁_ne.2, hu] at hp1u
        · let δ : ℝ := min (w n₀) (w m * a_i m / (-a_i n₀))
          have hneg_pos : 0 < -a_i n₀ := neg_pos.mpr hain₀_neg
          have hwm_pos : 0 < w m := by
            by_contra hwm0
            have hwm_eq0 : w m = 0 := le_antisymm (not_lt.mp hwm0) (hwx m).1
            by_cases hn₁m : n₁ = m
            · subst hn₁m; rw [hwm_eq0] at hw1_pos; exact lt_irrefl 0 hw1_pos
            · have hn₂m : n₂ = m := by
                by_contra hn₂m
                rcases h_all_other_bdry n₁ hn₁m (by
                  intro h1n₀; subst h1n₀
                  rcases h_all_other_bdry n₂ hn₂m hn₁₂.symm with h0 | hu <;> linarith [(hwx n₂).2])
                  with h0 | hu <;> linarith [(hwx n₁).2]
              subst hn₂m; rw [hwm_eq0] at hw2_pos; exact lt_irrefl 0 hw2_pos
          have hδ_pos : 0 < δ := by
            dsimp only [δ]
            refine lt_min (hwn₀_eq ▸ hyn₀_pos) ?_
            exact div_pos (mul_pos hwm_pos haim_pos) hneg_pos
          have hδ_le_n₀ : δ ≤ w n₀ := min_le_left _ _
          have hδ_le_m : δ * (-a_i n₀) / a_i m ≤ w m := by
            have h1 : δ ≤ w m * a_i m / (-a_i n₀) := min_le_right _ _
            rw [div_le_iff₀ haim_pos]
            rw [le_div_iff₀ hneg_pos] at h1
            linarith
          let w' : Fin N → ℝ :=
            Function.update (Function.update w n₀ (w n₀ - δ)) m (w m - δ * (-a_i n₀) / a_i m)
          have hw'_eq : a_i ⬝ᵥ w' = τ := by
            rw [← hw_eq]
            dsimp only [dotProduct, w']
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
            have hn₀_mem : n₀ ∈ (Finset.univ : Finset (Fin N)).erase m :=
              Finset.mem_erase.mpr ⟨hn₀m, Finset.mem_univ n₀⟩
            rw [← Finset.add_sum_erase _ _ hn₀_mem, ← Finset.add_sum_erase _ _ hn₀_mem]
            simp only [Function.update_self, Function.update_of_ne hn₀m]
            have hrest :
                ∑ n ∈ ((Finset.univ : Finset (Fin N)).erase m).erase n₀,
                  a_i n * Function.update (Function.update w n₀ (w n₀ - δ)) m
                    (w m - δ * (-a_i n₀) / a_i m) n =
                  ∑ n ∈ ((Finset.univ : Finset (Fin N)).erase m).erase n₀, a_i n * w n := by
              refine Finset.sum_congr rfl fun n hn ↦ ?_
              have hnn₀ := (Finset.mem_erase.mp hn).1
              have hnm := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hn)).1
              rw [Function.update_of_ne hnm, Function.update_of_ne hnn₀]
            rw [hrest]
            have haim_ne : a_i m ≠ 0 := ne_of_gt haim_pos
            field_simp [haim_ne]
            ring
          have hw'x : ∀ n : Fin N, 0 ≤ w' n ∧ w' n ≤ x n := by
            intro n
            dsimp only [w']
            by_cases hnm : n = m
            · subst hnm
              simp only [Function.update_self]
              refine ⟨sub_nonneg.mpr hδ_le_m, ?_⟩
              have hnonneg : 0 ≤ δ * (-a_i n₀) / a_i n :=
                div_nonneg (mul_nonneg (le_of_lt hδ_pos) (le_of_lt hneg_pos)) (le_of_lt haim_pos)
              linarith [(hwx n).2]
            · simp only [Function.update_of_ne hnm]
              by_cases hnn₀ : n = n₀
              · subst hnn₀
                simp only [Function.update_self]
                exact ⟨sub_nonneg.mpr hδ_le_n₀, by linarith [(hwx n).2]⟩
              · simp only [Function.update_of_ne hnn₀]
                exact hwx n
          have hw'_ne_x : w' ≠ x := by
            intro h_eq
            have h0 := congrFun h_eq n₀
            dsimp only [w'] at h0
            simp only [Function.update_of_ne hn₀m, Function.update_self] at h0
            linarith [(hwx n₀).2]
          have h_bdry_pair : w' n₀ = 0 ∨ w' m = 0 := by
            dsimp only [w', δ]
            simp only [Function.update_self, Function.update_of_ne hn₀m]
            rcases min_cases (w n₀) (w m * a_i m / (-a_i n₀)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
            · left; linarith
            · right
              rw [hmin]
              have haim_ne : a_i m ≠ 0 := ne_of_gt haim_pos
              have hain₀_ne : a_i n₀ ≠ 0 := ne_of_lt hain₀_neg
              field_simp [haim_ne, hain₀_ne]
              ring
          refine drop_zero_coeff_to_activeVertex hw'_eq hw'x (fun n ↦ (hx_box n).2) hw'_ne_x ?_
          intro p₁ p₂ hp₁₂ hp1 hp1u hp2 hp2u
          have hp_cases : ∀ p : Fin N, 0 < w' p → w' p < u p → p = m ∨ p = n₀ := by
            intro p hp_pos hp_lt
            by_contra hnot
            push Not at hnot
            have hwp_eq : w' p = w p := by
              simp [w', Function.update_of_ne hnot.1, Function.update_of_ne hnot.2]
            rw [hwp_eq] at hp_pos hp_lt
            rcases h_all_other_bdry p hnot.1 hnot.2 with h0 | hu <;> linarith
          rcases hp_cases p₁ hp1 hp1u with rfl | rfl <;>
            rcases hp_cases p₂ hp2 hp2u with rfl | rfl
          · exact hp₁₂ rfl
          · rcases h_bdry_pair with h0 | hu <;> linarith
          · rcases h_bdry_pair with h0 | hu <;> linarith
          · exact hp₁₂ rfl

/-- Minimum-norm vertex necessary condition (`\eqref{EQ:VCR:MIN_DIST}`): for `τ > 0`, `0 ≤ u`,
and nonempty `\underline{V}^{j}`, if constraint `i` occludes constraint `j`, then the closest
active vertex to the origin on `i` has strictly smaller Euclidean norm than that on `j`. -/
theorem occludes_minActiveVertexNorm_lt {N : ℕ} {a_i a_j : Fin N → ℝ} {τ : ℝ} (hτ : 0 < τ)
    {u : Fin N → ℝ} (_hu : ∀ n, 0 ≤ u n) (hj_ne : (activeVertices a_j τ u).Nonempty)
    (hocc : occludes a_i a_j τ u) :
    minActiveVertexNorm a_i τ u < minActiveVertexNorm a_j τ u := by
  let norm2 : (Fin N → ℝ) → ℝ := fun x ↦ ‖(WithLp.equiv 2 (Fin N → ℝ)).symm x‖
  let img_j : Set ℝ := norm2 '' activeVertices a_j τ u
  have himg_j_ne : img_j.Nonempty := hj_ne.image norm2
  have himg_j_fin : img_j.Finite := (activeVertices_finite a_j τ u).image norm2
  have hmin_j_mem : sInf img_j ∈ img_j := himg_j_fin.isCompact.sInf_mem himg_j_ne
  rcases hmin_j_mem with ⟨x_star, hx_star_mem, hx_star_norm⟩
  have hix : τ < a_i ⬝ᵥ x_star := hocc x_star hx_star_mem
  have hex_v : ∃ v ∈ activeVertices a_i τ u,
      (∀ n : Fin N, 0 ≤ v n ∧ v n ≤ x_star n) ∧ v ≠ x_star :=
    exists_activeVertex_lt_of_gt_aux hτ hx_star_mem N x_star
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin N))
      (fun n ↦ ⟨(hx_star_mem.1.1.2 n).1, le_rfl⟩)
      (fun _ _ hne h1 h1u h2 h2u ↦ activeVertices_edge_structure hx_star_mem hne h1 h1u h2 h2u)
      hix
  rcases hex_v with ⟨v, hv_mem, hvx, hv_ne_x⟩
  have hnorm_v_lt : norm2 v < norm2 x_star := by
    have hex_n₀ : ∃ n₀ : Fin N, v n₀ < x_star n₀ := by
      by_contra hall
      push Not at hall
      apply hv_ne_x
      ext n
      exact le_antisymm (hvx n).2 (hall n)
    rcases hex_n₀ with ⟨n₀, hn₀_lt⟩
    have hsq_le : ∀ n : Fin N, v n ^ 2 ≤ x_star n ^ 2 := fun n ↦
      pow_le_pow_left₀ (hvx n).1 (hvx n).2 2
    have hsq_lt : v n₀ ^ 2 < x_star n₀ ^ 2 :=
      pow_lt_pow_left₀ hn₀_lt (hvx n₀).1 (by decide)
    have hsum_lt : ∑ n : Fin N, v n ^ 2 < ∑ n : Fin N, x_star n ^ 2 :=
      Finset.sum_lt_sum (fun n _ ↦ hsq_le n) ⟨n₀, Finset.mem_univ n₀, hsq_lt⟩
    dsimp only [norm2]
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    exact Real.sqrt_lt_sqrt (Finset.sum_nonneg fun n _ ↦ sq_nonneg _) hsum_lt
  have hbdd : BddBelow (norm2 '' activeVertices a_i τ u) :=
    ⟨0, by rintro _ ⟨y, _, rfl⟩; exact norm_nonneg _⟩
  have hsinf_le : minActiveVertexNorm a_i τ u ≤ norm2 v :=
    csInf_le hbdd ⟨v, hv_mem, rfl⟩
  change minActiveVertexNorm a_i τ u < sInf img_j
  linarith

/-- Contrapositive of `\eqref{EQ:VCR:MIN_DIST}` (`\eqref{EQ:VCR:CONT}`): if the minimum-norm
active vertex of constraint `i` is at least as far from the origin as that of constraint `j`,
then constraint `i` does not occlude constraint `j` (`I_o(i, j) = 0`). -/
theorem minActiveVertexNorm_ge_not_occludes {N : ℕ} {a_i a_j : Fin N → ℝ} {τ : ℝ} (hτ : 0 < τ)
    {u : Fin N → ℝ} (hu : ∀ n, 0 ≤ u n) (hj_ne : (activeVertices a_j τ u).Nonempty)
    (hge : minActiveVertexNorm a_j τ u ≤ minActiveVertexNorm a_i τ u) :
    ¬ occludes a_i a_j τ u := by
  intro hocc
  linarith [occludes_minActiveVertexNorm_lt hτ hu hj_ne hocc]

/-- Four linear mixture-constraint rows modeling the 2D geometry of Figure 3
(`figs/constraint_set.png`, `\label{FIG:VCR:CONSTRAINTS}`) on `[0, 1]^2` with
`τ = 1`:
`ξ_1` (`4 x_1 ≤ 1`), `ξ_2` (`(3/2) x_1 + (2/3) x_2 ≤ 1`),
`ξ_3` (`(6/5) x_1 + (3/5) x_2 ≤ 1`),
and `ξ_4` (`(4/3) x_2 ≤ 1`). -/
noncomputable def fig3Row (m : Fin 4) : Fin 2 → ℝ :=
  match m with
  | 0 => ![4, 0]
  | 1 => ![3 / 2, 2 / 3]
  | 2 => ![6 / 5, 3 / 5]
  | 3 => ![0, 4 / 3]

/-- Concrete 2D instantiation of Figure 3
(`figs/constraint_set.png`, `\label{FIG:VCR:CONSTRAINTS}`):
on `[0, 1]^2` with `τ = 1` and four mixture constraints `ξ_1, ξ_2, ξ_3, ξ_4`, both `ξ_1` and `ξ_2`
occlude `ξ_3` (`I_o(1, 3) = I_o(2, 3) = 1`), so `ξ_3` is excluded from the non-occluded set `Ξ`
while `Ξ` preserves the exact feasible polygon. -/
theorem fig3Constraints_occlusion :
    occludes (fig3Row 0) (fig3Row 2) 1 (fun _ ↦ 1) ∧
    occludes (fig3Row 1) (fig3Row 2) 1 (fun _ ↦ 1) ∧
    (2 : Fin 4) ∉ nonOccludedSet fig3Row 1 (fun _ ↦ 1) ∧
    (⋂ j ∈ nonOccludedSet fig3Row 1 (fun _ ↦ 1), halfspaceBox (fig3Row j) 1 (fun _ ↦ 1)) =
      ⋂ j : Fin 4, halfspaceBox (fig3Row j) 1 (fun _ ↦ 1) := by
  have h_act2 : activeVertices (fig3Row 2) 1 (fun _ ↦ 1) ⊆
      {![1 / 3, 1], ![5 / 6, 0]} := by
    intro x hx
    have hdot := hx.2
    have hbox := hx.1.1.2
    simp only [fig3Row, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hdot
    have hx0 := hbox 0
    have hx1 := hbox 1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases h0_eq : x 0 = 0 ∨ x 0 = 1
    · rcases h0_eq with h0 | h1
      · exfalso; linarith
      · exfalso; linarith
    · push Not at h0_eq
      have h0_gt : 0 < x 0 := lt_of_le_of_ne hx0.1 (Ne.symm h0_eq.1)
      have h0_lt : x 0 < 1 := lt_of_le_of_ne hx0.2 h0_eq.2
      have h1_bdry : x 1 = 0 ∨ x 1 = 1 := by
        by_contra h1_not
        push Not at h1_not
        exact activeVertices_edge_structure hx (by decide : (0 : Fin 2) ≠ 1)
          h0_gt h0_lt (lt_of_le_of_ne hx1.1 (Ne.symm h1_not.1))
          (lt_of_le_of_ne hx1.2 h1_not.2)
      rcases h1_bdry with h10 | h11
      · right
        ext i; fin_cases i <;> simp [h10]; linarith
      · left
        ext i; fin_cases i <;> simp [h11]; linarith
  have hocc02 : occludes (fig3Row 0) (fig3Row 2) 1 (fun _ ↦ 1) := by
    intro x hx
    rcases h_act2 hx with hx_eq | hx_eq
    · rw [hx_eq]
      simp [fig3Row, dotProduct, Fin.sum_univ_two]
      norm_num
    · rw [Set.mem_singleton_iff] at hx_eq
      rw [hx_eq]
      simp [fig3Row, dotProduct, Fin.sum_univ_two]
      norm_num
  have hocc12 : occludes (fig3Row 1) (fig3Row 2) 1 (fun _ ↦ 1) := by
    intro x hx
    rcases h_act2 hx with hx_eq | hx_eq
    · rw [hx_eq]
      simp [fig3Row, dotProduct, Fin.sum_univ_two]
      norm_num
    · rw [Set.mem_singleton_iff] at hx_eq
      rw [hx_eq]
      simp [fig3Row, dotProduct, Fin.sum_univ_two]
      norm_num
  have hnot2 : (2 : Fin 4) ∉ nonOccludedSet fig3Row 1 (fun _ ↦ 1) := by
    intro hmem
    exact hmem 0 (by decide) hocc02
  have hact0 : (activeVertices (fig3Row 0) 1 (fun _ ↦ 1)).Nonempty := by
    refine ⟨![1 / 4, 0], ?_⟩
    rw [← extremePoints_activeSlice_eq_activeVertices, Set.extremePoints, Set.mem_ofPred_eq]
    refine ⟨⟨by simp [fig3Row, dotProduct, Fin.sum_univ_two],
      fun i ↦ by fin_cases i <;> norm_num⟩, ?_⟩
    intro y hy z hz hopen
    rcases hopen with ⟨c₁, c₂, hc₁, hc₂, hsum, hcomb⟩
    have hy0 := hy.1; have hz0 := hz.1
    simp only [fig3Row, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hy0 hz0
    have hy1 := (hy.2 1).1; have hz1 := (hz.2 1).1
    have hc1 := congrFun hcomb 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero] at hc1
    have hy1_eq : y 1 = 0 := by nlinarith
    ext i; fin_cases i <;> simp [hy1_eq]; linarith
  have h_inter := nonOccludedSet_iInter_eq fig3Row zero_le_one (fun _ ↦ zero_le_one) ⟨0, hact0⟩
  exact ⟨hocc02, hocc12, hnot2, h_inter⟩

end OcclusionCulling

end Papers.arxiv_2507_06769

end
