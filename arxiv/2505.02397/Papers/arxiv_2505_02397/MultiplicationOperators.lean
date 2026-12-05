module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoni López-Martínez, "Frequently
   hypercyclic composition operators on the little Lipschitz space of a rooted tree",
   arXiv:2505.02397, https://arxiv.org/abs/2505.02397, DOI:
   https://doi.org/10.1007/s00009-026-03075-6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02397.LipschitzPlusNorm
public import Papers.arxiv_2505_02397.LipschitzBasis

import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Multiplication Operators on Rooted-Tree Lipschitz Spaces

Formalizes `arXiv:2505.02397` Section 2.3 (ll. 381–450): `[CoEas2010, Theorem 3.6]` via the
Closed Graph Theorem, conjugations `\widehat{M_ψ} = D ∘ M_ψ ∘ D^{-1}` (Remark 2.5), Corollary
2.6, and the Erratum 1 disproof and sharp
repair for `‖·‖_+` (`L446–450`).
-/

public noncomputable section
namespace Papers.arxiv_2505_02397
open Filter SimpleGraph Topology
open scoped ENNReal ZeroAtInfty

variable {V : Type*} {G : SimpleGraph V}

section MultSymbolAndClosedGraph

/-- Multiplication symbol condition (`[CoEas2010, Theorem 3.6]`, Remark 2.5): `ψ` is bounded on
`V` and `(G.vertexLength o v : ℝ) * ‖ψ v - ψ (hG.treeParent o v)‖` is bounded over `v ≠ o`. -/
def IsMultSymbol (hG : G.IsTree) (o : V) (ψ : V → ℂ) : Prop :=
  BddAbove (Set.range fun v : V ↦ ‖ψ v‖) ∧ BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
    (G.vertexLength o v.1 : ℝ) * ‖ψ v.1 - ψ (hG.treeParent o v.1)‖)
@[simp, grind =] theorem isMultSymbol_iff {hG : G.IsTree} {o : V} {ψ : V → ℂ} :
    IsMultSymbol hG o ψ ↔ BddAbove (Set.range fun v : V ↦ ‖ψ v‖) ∧ BddAbove (Set.range fun
      v : {v : V // v ≠ o} ↦ (G.vertexLength o v.1 : ℝ) * ‖ψ v.1 - ψ (hG.treeParent o v.1)‖) :=
  Iff.rfl
/-- Any constant symbol satisfies `IsMultSymbol`. -/
theorem isMultSymbol_const (hG : G.IsTree) (o : V) (c : ℂ) : IsMultSymbol hG o (fun _ ↦ c) :=
  ⟨⟨‖c‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩, ⟨0, by rintro _ ⟨_, rfl⟩; simp⟩⟩
theorem IsMultSymbol.bddAbove_norm {hG : G.IsTree} {o : V} {ψ : V → ℂ}
    (hψ : IsMultSymbol hG o ψ) : BddAbove (Set.range fun v : V ↦ ‖ψ v‖) := hψ.1
theorem IsMultSymbol.bddAbove_vertexLength_mul_diff {hG : G.IsTree} {o : V} {ψ : V → ℂ}
    (hψ : IsMultSymbol hG o ψ) : BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
      (G.vertexLength o v.1 : ℝ) * ‖ψ v.1 - ψ (hG.treeParent o v.1)‖) := hψ.2
theorem IsMultSymbol.bddAbove_diff {hG : G.IsTree} {o : V} {ψ : V → ℂ}
    (hψ : IsMultSymbol hG o ψ) : BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
      ‖ψ v.1 - ψ (hG.treeParent o v.1)‖) :=
  let ⟨M, hM⟩ := hψ.2; ⟨M, by rintro _ ⟨⟨v, hv⟩, rfl⟩; exact (le_mul_of_one_le_left
    (norm_nonneg _) (by exact_mod_cast hG.vertexLength_pos_of_ne hv)).trans (hM ⟨⟨v, hv⟩, rfl⟩)⟩

private lemma bddAbove_mult_of_exists {hG : G.IsTree} {o : V} {ψ f : V → ℂ}
    (h : ∃ g : LipschitzSpace hG o, ∀ v : V, g v = ψ v * f v) : BddAbove (Set.range fun
      v : {v : V // v ≠ o} ↦ ‖ψ v.1 * f v.1 - ψ (hG.treeParent o v.1) * f (hG.treeParent o v.1)‖) :=
  let ⟨g, hg⟩ := h; let ⟨B, hB⟩ := g.bddAbove_diff
  ⟨B, by rintro _ ⟨⟨v, hv⟩, rfl⟩; simpa only [← hg] using hB ⟨⟨v, hv⟩, rfl⟩⟩

private lemma tendsto_eval_of_tendsto_lip {hG : G.IsTree} {o : V} {u : ℕ → LipschitzSpace hG o}
    {x : LipschitzSpace hG o} (hu : Tendsto u atTop (𝓝 x)) (v : V) :
    Tendsto (fun n ↦ u n v) atTop (𝓝 (x v)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ (u n - x).norm_apply_le_vertexLength_add_one_mul v) (by
      simpa using (tendsto_const_nhds (x := (G.vertexLength o v : ℝ) + 1)).mul
        (tendsto_iff_norm_sub_tendsto_zero.mp hu))

/-- Closed Graph theorem for multiplication on `LipschitzSpace hG o`. -/
def multLipCLMOfMapsTo (hG : G.IsTree) (o : V) (ψ : V → ℂ)
    (hmap : ∀ f : LipschitzSpace hG o, ∃ g : LipschitzSpace hG o, ∀ v : V, g v = ψ v * f v) :
    LipschitzSpace hG o →L[ℂ] LipschitzSpace hG o :=
  ContinuousLinearMap.ofSeqClosedGraph
    (g := { toFun := fun f ↦ ⟨fun v ↦ ψ v * f v, bddAbove_mult_of_exists (hmap f)⟩
            map_add' := fun _ _ ↦ LipschitzSpace.ext fun _ ↦ mul_add _ _ _
            map_smul' := fun c f ↦ LipschitzSpace.ext fun v ↦ mul_left_comm (ψ v) c (f v) })
    fun _ _ _ hux huy ↦ LipschitzSpace.ext fun v ↦ tendsto_nhds_unique
      (tendsto_eval_of_tendsto_lip huy v)
      ((tendsto_const_nhds (x := ψ v)).mul (tendsto_eval_of_tendsto_lip hux v))
@[simp] theorem multLipCLMOfMapsTo_apply {hG : G.IsTree} {o : V} {ψ : V → ℂ}
    (hmap : ∀ f : LipschitzSpace hG o, ∃ g : LipschitzSpace hG o, ∀ v : V, g v = ψ v * f v)
    (f : LipschitzSpace hG o) (v : V) :
    multLipCLMOfMapsTo hG o ψ hmap f v = ψ v * f v := by simp [multLipCLMOfMapsTo]; rfl

/-- Closed Graph theorem for multiplication on `LittleLipschitzSpace hG o`. -/
def multLittleCLMOfMapsTo (hG : G.IsTree) (o : V) (ψ : V → ℂ) (hmap : ∀ f :
      LittleLipschitzSpace hG o, ∃ g : LittleLipschitzSpace hG o, ∀ v, g v = ψ v * f v) :
    LittleLipschitzSpace hG o →L[ℂ] LittleLipschitzSpace hG o :=
  ContinuousLinearMap.ofSeqClosedGraph
    (g := { toFun := fun f ↦ ⟨fun v ↦ ψ v * f v,
              bddAbove_mult_of_exists (let ⟨g, hg⟩ := hmap f; ⟨g.toLipFun, hg⟩),
              let ⟨g, hg⟩ := hmap f; by simpa only [← hg] using g.tendsto_diff⟩
            map_add' := fun _ _ ↦ LittleLipschitzSpace.ext fun _ ↦ mul_add _ _ _
            map_smul' := fun c f ↦ LittleLipschitzSpace.ext fun v ↦ mul_left_comm (ψ v) c (f v) })
    fun _ _ _ hux huy ↦ LittleLipschitzSpace.ext fun v ↦ tendsto_nhds_unique
      (tendsto_eval_of_tendsto_lip
        (((LittleLipschitzSpace.toLip hG o).continuous.tendsto _).comp huy) v)
      ((tendsto_const_nhds (x := ψ v)).mul (tendsto_eval_of_tendsto_lip
        (((LittleLipschitzSpace.toLip hG o).continuous.tendsto _).comp hux) v))
@[simp] theorem multLittleCLMOfMapsTo_apply {hG : G.IsTree} {o : V} {ψ : V → ℂ} (hmap : ∀ f :
      LittleLipschitzSpace hG o, ∃ g : LittleLipschitzSpace hG o, ∀ v, g v = ψ v * f v)
    (f : LittleLipschitzSpace hG o) (v : V) :
    multLittleCLMOfMapsTo hG o ψ hmap f v = ψ v * f v := by simp [multLittleCLMOfMapsTo]; rfl

end MultSymbolAndClosedGraph

section TestVectors

private lemma norm_mul_diff_le (a b x y : ℂ) : ‖a * x - b * y‖ ≤ ‖a‖ * ‖x - y‖ + ‖a - b‖ * ‖y‖ := by
  rw [show a * x - b * y = a * (x - y) + (a - b) * y by ring, ← norm_mul, ← norm_mul]
  exact norm_add_le _ _

private def unitPhase (z : ℂ) : ℂ := if z = 0 then 1 else (starRingEnd ℂ) z / (‖z‖ : ℂ)
private lemma norm_unitPhase (z : ℂ) : ‖unitPhase z‖ = 1 := by
  rw [unitPhase]; split_ifs with hz; · simp
  have hp := norm_pos_iff.mpr hz
  rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hp.le, div_self hp.ne']
private lemma mul_unitPhase (z : ℂ) : z * unitPhase z = (‖z‖ : ℂ) := by
  rw [unitPhase]; split_ifs with hz; · subst hz; simp
  rw [mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq,
    mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hz).ne')]

private def multTestFun (hG : G.IsTree) (o u : V) (c₀ lam mu : ℂ) (w : V) : ℂ := by
  classical exact if w = u then mu else
    if w = o then c₀ else if w ∈ hG.ancestorFinset o (hG.treeParent o u) then lam else 0
private lemma norm_multTestFun_le {hG : G.IsTree} {o u : V} (c₀ lam mu : ℂ) (v : V) :
    ‖multTestFun hG o u c₀ lam mu v‖ ≤ max ‖c₀‖ (max ‖lam‖ ‖mu‖) := by
  classical
  rw [multTestFun]
  split_ifs <;> first | exact le_max_left _ _ | exact le_max_of_le_right (le_max_right _ _) |
    exact le_max_of_le_right (le_max_left _ _) | simp

private def multTestLip (hG : G.IsTree) {o u : V} (hu : u ≠ o) (c₀ lam mu : ℂ) :
    LittleLipschitzSpace hG o where
  toFun := antidiffMap hG o (multTestFun hG o u c₀ lam mu)
  bddAbove_diff' := ⟨max ‖c₀‖ (max ‖lam‖ ‖mu‖), by
    rintro _ ⟨⟨w, hw⟩, rfl⟩
    have hd := congrFun (diffMap_antidiffMap hG o (multTestFun hG o u c₀ lam mu)) w
    rw [diffMap_ne_root hG o _ hw] at hd; simpa [hd] using norm_multTestFun_le c₀ lam mu w⟩
  tendsto_diff' := tendsto_const_nhds.congr' <| Filter.eventually_comap.mpr <|
    Filter.mem_atTop_sets.mpr ⟨G.vertexLength o u + 1, fun _ _ w hmw ↦ by
      classical
      have hw : w ≠ o := by rintro rfl; rw [vertexLength_self] at hmw; omega
      have hwu : w ≠ u := by rintro rfl; omega
      have hnot : w ∉ hG.ancestorFinset o (hG.treeParent o u) := fun h ↦ by
        have := hG.vertexLength_le_of_isAncestor (hG.mem_ancestorFinset_iff.mp h)
        have := hG.vertexLength_treeParent_add_one hu; omega
      have hd := congrFun (diffMap_antidiffMap hG o (multTestFun hG o u c₀ lam mu)) w
      rw [diffMap_ne_root hG o _ hw] at hd; simp [hd, multTestFun, hwu, hw, hnot]⟩
private lemma multTestLip_apply (hG : G.IsTree) {o u : V} (hu : u ≠ o) (c₀ lam mu : ℂ) (v : V) :
    multTestLip hG hu c₀ lam mu v = antidiffMap hG o (multTestFun hG o u c₀ lam mu) v := rfl
private lemma multTestLip_root (hG : G.IsTree) {o u : V} (hu : u ≠ o) (c₀ lam mu : ℂ) :
    multTestLip hG hu c₀ lam mu o = c₀ := by
  classical rw [multTestLip_apply]; simp [antidiffMap_root, multTestFun, hu.symm]
private lemma norm_multTestLip_le_one (hG : G.IsTree) {o u : V} (hu : u ≠ o) {c₀ lam mu : ℂ}
    (hc : ‖c₀‖ ≤ 1) (hl : ‖lam‖ ≤ 1) (hm : ‖mu‖ ≤ 1) : ‖multTestLip hG hu c₀ lam mu‖ ≤ 1 := by
  rw [LittleLipschitzSpace.norm_def]
  refine max_le (by rw [multTestLip_root]; exact hc) (Real.iSup_le (fun ⟨w, hw⟩ ↦ ?_) zero_le_one)
  have hd := congrFun (diffMap_antidiffMap hG o (multTestFun hG o u c₀ lam mu)) w
  rw [diffMap_ne_root hG o _ hw] at hd
  rw [multTestLip_apply, multTestLip_apply, hd]
  exact (norm_multTestFun_le c₀ lam mu w).trans (max_le hc (max_le hl hm))

private lemma mult_diff_multTestLip {hG : G.IsTree} {o u : V} (hu : u ≠ o) (ψ : V → ℂ)
    (c₀ lam mu : ℂ) : ψ u * multTestLip hG hu c₀ lam mu u -
      ψ (hG.treeParent o u) * multTestLip hG hu c₀ lam mu (hG.treeParent o u) = ψ u * mu +
      (ψ u - ψ (hG.treeParent o u)) * (c₀ + ((G.vertexLength o u - 1 : ℕ) : ℂ) * lam) := by
  classical
  let P := hG.ancestorFinset o (hG.treeParent o u)
  have ho : o ∈ P := root_mem_ancestorFinset hG o (hG.treeParent o u)
  rw [multTestLip_apply, multTestLip_apply, antidiffMap_eq_add_treeParent hG o _ hu,
    show multTestFun hG o u c₀ lam mu u = mu by simp [multTestFun], antidiffMap_eq_sum,
    show ∑ w ∈ P, multTestFun hG o u c₀ lam mu w =
        ∑ w ∈ P, (lam + if w = o then c₀ - lam else 0) from Finset.sum_congr rfl fun w hw ↦ by
      have hwu : w ≠ u := fun h ↦ not_mem_ancestorFinset_treeParent hG hu (by subst h; exact hw)
      have hmem : w ∈ hG.ancestorFinset o (hG.treeParent o u) := hw
      simp only [multTestFun, hwu, ↓reduceIte, hmem]; split_ifs <;> ring,
    Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq']
  have := hG.vertexLength_treeParent_add_one hu
  simp only [ho, ↓reduceIte, P, hG.card_ancestorFinset,
    show G.vertexLength o (hG.treeParent o u) = G.vertexLength o u - 1 by omega]; push_cast; ring

private lemma mult_diff_multTestLip_phase (hG : G.IsTree) {o u : V} (hu : u ≠ o) (ψ : V → ℂ)
    (c : ℝ) : let lam := unitPhase (ψ u - ψ (hG.treeParent o u))
    ψ u * multTestLip hG hu ((c : ℂ) * lam) lam (unitPhase (ψ u)) u - ψ (hG.treeParent o u) *
        multTestLip hG hu ((c : ℂ) * lam) lam (unitPhase (ψ u)) (hG.treeParent o u) =
      ((‖ψ u‖ + ((G.vertexLength o u : ℝ) - 1 + c) *
        ‖ψ u - ψ (hG.treeParent o u)‖ : ℝ) : ℂ) := by
  intro lam; rw [mult_diff_multTestLip, Nat.cast_sub (hG.vertexLength_pos_of_ne hu), Nat.cast_one,
    mul_unitPhase, show (ψ u - ψ (hG.treeParent o u)) * ((c : ℂ) * lam +
      ((G.vertexLength o u : ℂ) - 1) * lam) = ((G.vertexLength o u : ℂ) - 1 + c) *
      ((ψ u - ψ (hG.treeParent o u)) * lam) by ring, mul_unitPhase]; push_cast; rfl

private lemma norm_singletonIndicatorLip_le_one (hG : G.IsTree) (o w : V) :
    ‖singletonIndicatorLip hG o w‖ ≤ 1 := by
  classical simp only [LittleLipschitzSpace.norm_def, singletonIndicatorLip_apply,
    singletonIndicatorFun_apply, Set.indicator_apply]
  exact max_le (by split_ifs <;> simp) (Real.iSup_le (fun _ ↦ by split_ifs <;> simp) zero_le_one)

end TestVectors

section CharacterizationTFAE

private lemma norm_mult_diff_parent_le {hG : G.IsTree} {o : V} (ψ : V → ℂ)
    (f : LipschitzSpace hG o) {v : V} (hv : v ≠ o) :
    ‖ψ v * f v - ψ (hG.treeParent o v) * f (hG.treeParent o v)‖ ≤
      (‖ψ v‖ + (G.vertexLength o v : ℝ) * ‖ψ v - ψ (hG.treeParent o v)‖) * ‖f‖ := by
  have hf_par : ‖f (hG.treeParent o v)‖ ≤ (G.vertexLength o v : ℝ) * ‖f‖ := by
    simpa [show (G.vertexLength o (hG.treeParent o v) : ℝ) + 1 = (G.vertexLength o v : ℝ) by
      exact_mod_cast hG.vertexLength_treeParent_add_one hv] using
      f.norm_apply_le_vertexLength_add_one_mul (hG.treeParent o v)
  linarith [norm_mul_diff_le (ψ v) (ψ (hG.treeParent o v)) (f v) (f (hG.treeParent o v)),
    mul_le_mul_of_nonneg_left (f.norm_diff_parent_le hv) (norm_nonneg (ψ v)),
    mul_le_mul_of_nonneg_left hf_par (norm_nonneg (ψ v - ψ (hG.treeParent o v)))]

/-- If `ψ` satisfies `IsMultSymbol hG o ψ`, `f ↦ ψ * f` maps `LipschitzSpace hG o` to itself. -/
theorem mapsTo_lipschitzSpace (hG : G.IsTree) (o : V) {ψ : V → ℂ} (hψ : IsMultSymbol hG o ψ) :
    ∀ f : LipschitzSpace hG o, ∃ g : LipschitzSpace hG o, ∀ v : V, g v = ψ v * f v := by
  intro f; obtain ⟨M₁, hM₁⟩ := hψ.1; obtain ⟨M₂, hM₂⟩ := hψ.2
  refine ⟨LipschitzSpace.ofBddAbove (fun v ↦ ψ v * f v) ⟨(M₁ + M₂) * ‖f‖, ?_⟩, fun _ ↦ rfl⟩
  rintro _ ⟨⟨v, hv⟩, rfl⟩; exact (norm_mult_diff_parent_le ψ f hv).trans
    (mul_le_mul_of_nonneg_right (add_le_add (hM₁ ⟨v, rfl⟩) (hM₂ ⟨⟨v, hv⟩, rfl⟩)) (norm_nonneg f))

private lemma norm_apply_le_of_vertexLength_add {hG : G.IsTree} {o : V} (f : V → ℂ)
    {N : ℕ} {B δ : ℝ} (hB : ∀ u : V, G.vertexLength o u = N → ‖f u‖ ≤ B)
    (hδ : ∀ w : V, N < G.vertexLength o w → ‖f w - f (hG.treeParent o w)‖ ≤ δ) :
    ∀ k : ℕ, ∀ u : V, G.vertexLength o u = N + k → ‖f u‖ ≤ B + (k : ℝ) * δ
  | 0, u, hu => by simpa using hB u hu
  | k + 1, u, hu => by
    have hu_ne : u ≠ o := by rintro rfl; rw [vertexLength_self] at hu; omega
    have hpar : G.vertexLength o (hG.treeParent o u) = N + k := by
      have := hG.vertexLength_treeParent_add_one hu_ne; omega
    have htri := norm_add_le (f (hG.treeParent o u)) (f u - f (hG.treeParent o u))
    rw [add_sub_cancel] at htri
    linarith [norm_apply_le_of_vertexLength_add f hB hδ k (hG.treeParent o u) hpar,
      hδ u (by omega), show ((k + 1 : ℕ) : ℝ) * δ = (k : ℝ) * δ + δ by push_cast; ring]

private lemma tendsto_norm_treeParent_div_vertexLength {hG : G.IsTree} {o : V}
    (f : LittleLipschitzSpace hG o) : Tendsto (fun v : V ↦ ‖f (hG.treeParent o v)‖ /
      (G.vertexLength o v : ℝ)) (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε; have hε4 : 0 < ε / 4 := by linarith
  obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp (Filter.eventually_comap.mp
    (f.tendsto_diff.eventually (Metric.ball_mem_nhds 0 hε4)))
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge (((N : ℝ) + 1) * ‖f‖ / (ε / 4))
  refine Filter.eventually_comap.mpr
    (Filter.mem_atTop_sets.mpr ⟨max K₀ (N + 1), fun m hm v hmv ↦ ?_⟩)
  have hv_ne : v ≠ o := by rintro rfl; rw [vertexLength_self] at hmv; omega
  have hv_pos : (0 : ℝ) < G.vertexLength o v := by exact_mod_cast hG.vertexLength_pos_of_ne hv_ne
  have hsplit := norm_apply_le_of_vertexLength_add f (N := N) (B := ((N : ℝ) + 1) * ‖f‖)
    (δ := ε / 4) (fun u hu ↦ by
      rw [← hu]; simpa [LittleLipschitzSpace.norm_toLipFun] using
        f.toLipFun.norm_apply_le_vertexLength_add_one_mul u)
    (fun w hw ↦ by simpa [Real.dist_eq] using (hN (G.vertexLength o w) hw.le w rfl).le)
    (G.vertexLength o v - 1 - N) (hG.treeParent o v)
    (by have := hG.vertexLength_treeParent_add_one hv_ne; have := le_max_right K₀ (N + 1); omega)
  have hk_le : ((G.vertexLength o v - 1 - N : ℕ) : ℝ) ≤ (G.vertexLength o v : ℝ) := by
    exact_mod_cast (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  have hNf : ((N : ℝ) + 1) * ‖f‖ ≤ (G.vertexLength o v : ℝ) * (ε / 4) :=
    ((div_le_iff₀ hε4).mp hK₀).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (le_max_left K₀ (N + 1)).trans (hmv ▸ hm)) hε4.le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) hv_pos.le)]
  exact (div_lt_iff₀ hv_pos).mpr <| by
    linarith [mul_le_mul_of_nonneg_right hk_le hε4.le, mul_pos hv_pos hε]

/-- If `ψ` satisfies `IsMultSymbol hG o ψ`, `f ↦ ψ * f` maps `LittleLipschitzSpace hG o` to
itself. -/
theorem mapsTo_littleLipschitzSpace (hG : G.IsTree) (o : V) {ψ : V → ℂ} (hψ : IsMultSymbol hG o ψ) :
    ∀ f : LittleLipschitzSpace hG o,
      ∃ g : LittleLipschitzSpace hG o, ∀ v : V, g v = ψ v * f v := by
  intro f; obtain ⟨M₁, hM₁⟩ := hψ.1; obtain ⟨M₂, hM₂⟩ := hψ.2
  refine ⟨⟨fun v ↦ ψ v * f v, bddAbove_mult_of_exists (mapsTo_lipschitzSpace hG o hψ f.toLipFun),
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.eventually_comap.mpr (Filter.mem_atTop_sets.mpr ⟨1, fun m hm v hmv ↦ ?_⟩))
      (by simpa only [mul_zero, add_zero] using ((tendsto_const_nhds (x := max M₁ 0)).mul
        f.tendsto_diff).add ((tendsto_const_nhds (x := max M₂ 0)).mul
        (tendsto_norm_treeParent_div_vertexLength f)))⟩, fun _ ↦ rfl⟩
  have hv_ne : v ≠ o := by rintro rfl; rw [vertexLength_self] at hmv; omega
  have hv_pos : (0 : ℝ) < G.vertexLength o v := by exact_mod_cast hG.vertexLength_pos_of_ne hv_ne
  have htri := norm_mul_diff_le (ψ v) (ψ (hG.treeParent o v)) (f v) (f (hG.treeParent o v))
  rw [show ‖ψ v - ψ (hG.treeParent o v)‖ * ‖f (hG.treeParent o v)‖ = ((G.vertexLength o v : ℝ) *
      ‖ψ v - ψ (hG.treeParent o v)‖) * (‖f (hG.treeParent o v)‖ / (G.vertexLength o v : ℝ)) by
    field_simp [hv_pos.ne']] at htri
  exact htri.trans (add_le_add
    (mul_le_mul_of_nonneg_right ((hM₁ ⟨v, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right ((hM₂ ⟨⟨v, hv_ne⟩, rfl⟩).trans (le_max_left _ _))
      (div_nonneg (norm_nonneg _) hv_pos.le)))

private lemma isMultSymbol_of_map_bound {hG : G.IsTree} {o : V} {ψ : V → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (T : LittleLipschitzSpace hG o → V → ℂ) (hT : ∀ f v, T f v = ψ v * f v)
    (hroot : ∀ f, ‖T f o‖ ≤ C * ‖f‖)
    (hdiff : ∀ f {v : V}, v ≠ o → ‖T f v - T f (hG.treeParent o v)‖ ≤ C * ‖f‖) :
    IsMultSymbol hG o ψ := by
  refine ⟨⟨C, ?_⟩, ⟨C, ?_⟩⟩
  · rintro _ ⟨v, rfl⟩; let f := singletonIndicatorLip hG o v
    have hCf := mul_le_of_le_one_right hC (norm_singletonIndicatorLip_le_one hG o v)
    by_cases hv : v = o
    · subst hv; exact ((by rw [hT]; simp [f] : ‖ψ v‖ = ‖T f v‖).trans_le (hroot f)).trans hCf
    · have hpar : f (hG.treeParent o v) = 0 := by simp [f, (hG.adj_treeParent hv).ne]
      exact ((by rw [hT, hT, hpar]; simp [f] :
        ‖ψ v‖ = ‖T f v - T f (hG.treeParent o v)‖).trans_le (hdiff f hv)).trans hCf
  · rintro _ ⟨⟨v, hv⟩, rfl⟩; let f := multTestLip hG hv 1 1 0
    have h1 : T f v - T f (hG.treeParent o v) =
        ((G.vertexLength o v : ℕ) : ℂ) * (ψ v - ψ (hG.treeParent o v)) := by
      dsimp only [f]; rw [hT, hT, mult_diff_multTestLip,
        Nat.cast_sub (hG.vertexLength_pos_of_ne hv), Nat.cast_one]; ring
    exact (show (G.vertexLength o v : ℝ) * ‖ψ v - ψ (hG.treeParent o v)‖ =
        ‖T f v - T f (hG.treeParent o v)‖ by rw [h1, norm_mul, Complex.norm_natCast]).trans_le
      ((hdiff f hv).trans (mul_le_of_le_one_right hC
        (norm_multTestLip_le_one hG hv (by simp) (by simp) (by simp))))

/-- `[CoEas2010, Theorem 3.6]` (Remark 2.5, ll. 384–387): `M_ψ` maps `LipschitzSpace hG o` into
itself iff it maps `LittleLipschitzSpace hG o` into itself iff `IsMultSymbol hG o ψ`. -/
theorem multOperator_tfae (hG : G.IsTree) (o : V) (ψ : V → ℂ) :
    List.TFAE
      [∀ f : LipschitzSpace hG o, ∃ g : LipschitzSpace hG o, ∀ v : V, g v = ψ v * f v,
       ∀ f : LittleLipschitzSpace hG o, ∃ g : LittleLipschitzSpace hG o, ∀ v : V, g v = ψ v * f v,
       IsMultSymbol hG o ψ] := by
  tfae_have 1 → 3 := fun h ↦
    let M := multLipCLMOfMapsTo hG o ψ h
    isMultSymbol_of_map_bound (norm_nonneg M) (fun f v ↦ M f.toLipFun v) (fun _ _ ↦ rfl)
      (fun f ↦ (M f.toLipFun).norm_root_le.trans (M.le_opNorm _))
      (fun f {_} hv ↦ ((M f.toLipFun).norm_diff_parent_le hv).trans (M.le_opNorm _))
  tfae_have 2 → 3 := fun h ↦
    let M := multLittleCLMOfMapsTo hG o ψ h
    isMultSymbol_of_map_bound (norm_nonneg M) (fun f v ↦ M f v) (fun _ _ ↦ rfl)
      (fun f ↦ (M f).toLipFun.norm_root_le.trans (M.le_opNorm _))
      (fun f {_} hv ↦ ((M f).toLipFun.norm_diff_parent_le hv).trans (M.le_opNorm _))
  tfae_have 3 → 1 := mapsTo_lipschitzSpace hG o
  tfae_have 3 → 2 := mapsTo_littleLipschitzSpace hG o
  tfae_finish

end CharacterizationTFAE

section MultiplicationCLMsAndConjugacy

/-- Multiplication operator `M_ψ : \mathcal{L}(T) →L[ℂ] \mathcal{L}(T)`. -/
def multLipCLM (hG : G.IsTree) (o : V) (ψ : V → ℂ) (hψ : IsMultSymbol hG o ψ) :
    LipschitzSpace hG o →L[ℂ] LipschitzSpace hG o :=
  multLipCLMOfMapsTo hG o ψ (mapsTo_lipschitzSpace hG o hψ)
@[simp] theorem multLipCLM_apply {hG : G.IsTree} {o : V} {ψ : V → ℂ} (hψ : IsMultSymbol hG o ψ)
    (f : LipschitzSpace hG o) (v : V) : multLipCLM hG o ψ hψ f v = ψ v * f v := by simp [multLipCLM]

/-- Multiplication operator `M_ψ` on `LittleLipschitzSpace hG o`. -/
def multLittleCLM (hG : G.IsTree) (o : V) (ψ : V → ℂ) (hψ : IsMultSymbol hG o ψ) :
    LittleLipschitzSpace hG o →L[ℂ] LittleLipschitzSpace hG o :=
  multLittleCLMOfMapsTo hG o ψ (mapsTo_littleLipschitzSpace hG o hψ)
@[simp] theorem multLittleCLM_apply {hG : G.IsTree} {o : V} {ψ : V → ℂ} (hψ : IsMultSymbol hG o ψ)
    (f : LittleLipschitzSpace hG o) (v : V) :
    multLittleCLM hG o ψ hψ f v = ψ v * f v := by simp [multLittleCLM]
theorem toLip_multLittleCLM {hG : G.IsTree} {o : V} {ψ : V → ℂ} (hψ : IsMultSymbol hG o ψ)
    (f : LittleLipschitzSpace hG o) : LittleLipschitzSpace.toLip hG o (multLittleCLM hG o ψ hψ f) =
      multLipCLM hG o ψ hψ (LittleLipschitzSpace.toLip hG o f) := by ext v; simp

private def conjCLM {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℂ E]
    [NormedSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) (T : E →L[ℂ] E) : F →L[ℂ] F :=
  e.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (T.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)
private lemma opNorm_conjCLM {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℂ E] [NormedSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) (T : E →L[ℂ] E) : ‖conjCLM e T‖ = ‖T‖ :=
  le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      simpa only [conjCLM, ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe,
        ContinuousLinearEquiv.coe_coe, e.norm_map, e.symm.norm_map] using T.le_opNorm (e.symm x))
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ by
      simpa only [conjCLM, ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe,
        ContinuousLinearEquiv.coe_coe, e.norm_map, e.symm_apply_apply] using
        (conjCLM e T).le_opNorm (e f))

/-- Conjugated multiplication `\widehat{M_ψ} = D ∘ M_ψ ∘ D⁻¹` on `ℓ^∞(V)`. -/
def multConjLp (hG : G.IsTree) (o : V) (ψ : V → ℂ) (hψ : IsMultSymbol hG o ψ) :
    lp (fun _ : V ↦ ℂ) ∞ →L[ℂ] lp (fun _ : V ↦ ℂ) ∞ :=
  conjCLM (LipschitzSpace.lipschitzEquivLp hG o) (multLipCLM hG o ψ hψ)
theorem multConjLp_comp_lipschitzEquivLp {hG : G.IsTree} {o : V} {ψ : V → ℂ}
    (hψ : IsMultSymbol hG o ψ) (f : LipschitzSpace hG o) :
    multConjLp hG o ψ hψ (LipschitzSpace.lipschitzEquivLp hG o f) =
      LipschitzSpace.lipschitzEquivLp hG o (multLipCLM hG o ψ hψ f) := by simp [multConjLp, conjCLM]
theorem multConjLp_comp_clm {hG : G.IsTree} {o : V} (ψ : V → ℂ) (hψ : IsMultSymbol hG o ψ) :
    (multConjLp hG o ψ hψ).comp (LipschitzSpace.lipschitzEquivLp
        hG o).toContinuousLinearEquiv.toContinuousLinearMap =
      (LipschitzSpace.lipschitzEquivLp hG o).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (multLipCLM hG o ψ hψ) := by ext1 f; simp [multConjLp, conjCLM]
theorem opNorm_multConjLp (hG : G.IsTree) (o : V) (ψ : V → ℂ) (hψ : IsMultSymbol hG o ψ) :
    ‖multConjLp hG o ψ hψ‖ = ‖multLipCLM hG o ψ hψ‖ := opNorm_conjCLM _ _
@[simp] theorem multConjLp_apply_root {hG : G.IsTree} {o : V} {ψ : V → ℂ}
    (hψ : IsMultSymbol hG o ψ) (x : lp (fun _ : V ↦ ℂ) ∞) : multConjLp hG o ψ hψ x o = ψ o * x o :=
  by simp [multConjLp, conjCLM, LipschitzSpace.lipschitzEquivLp_symm_apply_root]
/-- Non-root coordinate formula for `\widehat{M_ψ}` on `ℓ^∞(V, ℂ)`. -/
theorem multConjLp_apply_ne [DecidableEq V] {hG : G.IsTree} {o : V} {ψ : V → ℂ}
    (hψ : IsMultSymbol hG o ψ) (x : lp (fun _ : V ↦ ℂ) ∞) {v : V} (hv : v ≠ o) :
    multConjLp hG o ψ hψ x v = ψ v * x v +
      (ψ v - ψ (hG.treeParent o v)) * ∑ w ∈ hG.ancestorFinset o (hG.treeParent o v), x w := by
  simp only [multConjLp, conjCLM, ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe,
    ContinuousLinearEquiv.coe_coe, LipschitzSpace.lipschitzEquivLp_apply, diffMap_ne_root hG o _ hv,
    multLipCLM_apply, LipschitzSpace.lipschitzEquivLp_symm_apply_ne x hv,
    LipschitzSpace.lipschitzEquivLp_symm_apply x (hG.treeParent o v)]; ring

section C0Conj
variable [TopologicalSpace V] [DiscreteTopology V] [G.LocallyFinite]
/-- Conjugated multiplication `\widehat{M_ψ} = D ∘ M_ψ ∘ D⁻¹` on `C₀(V, ℂ)`. -/
def multConjC0 (hG : G.IsTree) (o : V) (ψ : V → ℂ) (hψ : IsMultSymbol hG o ψ) :
    C₀(V, ℂ) →L[ℂ] C₀(V, ℂ) :=
  conjCLM (LittleLipschitzSpace.littleLipschitzEquivC0 hG o) (multLittleCLM hG o ψ hψ)
theorem multConjC0_comp_littleLipschitzEquivC0 {hG : G.IsTree} {o : V} {ψ : V → ℂ}
    (hψ : IsMultSymbol hG o ψ) (f : LittleLipschitzSpace hG o) :
    multConjC0 hG o ψ hψ (LittleLipschitzSpace.littleLipschitzEquivC0 hG o f) =
      LittleLipschitzSpace.littleLipschitzEquivC0 hG o (multLittleCLM hG o ψ hψ f) := by
  simp [multConjC0, conjCLM]
theorem multConjC0_comp_clm {hG : G.IsTree} {o : V} (ψ : V → ℂ) (hψ : IsMultSymbol hG o ψ) :
    (multConjC0 hG o ψ hψ).comp (LittleLipschitzSpace.littleLipschitzEquivC0
        hG o).toContinuousLinearEquiv.toContinuousLinearMap =
      (LittleLipschitzSpace.littleLipschitzEquivC0 hG
        o).toContinuousLinearEquiv.toContinuousLinearMap.comp (multLittleCLM hG o ψ hψ) := by
  ext1 f; simp [multConjC0, conjCLM]
theorem opNorm_multConjC0 (hG : G.IsTree) (o : V) (ψ : V → ℂ) (hψ : IsMultSymbol hG o ψ) :
    ‖multConjC0 hG o ψ hψ‖ = ‖multLittleCLM hG o ψ hψ‖ := opNorm_conjCLM _ _
@[simp] theorem multConjC0_apply_root {hG : G.IsTree} {o : V} {ψ : V → ℂ}
    (hψ : IsMultSymbol hG o ψ) (x : C₀(V, ℂ)) : multConjC0 hG o ψ hψ x o = ψ o * x o := by
  simp [multConjC0, conjCLM, LittleLipschitzSpace.littleLipschitzEquivC0_symm_apply_root]
/-- Non-root coordinate formula for `\widehat{M_ψ}` on `C₀(V, ℂ)`. -/
theorem multConjC0_apply_ne [DecidableEq V] {hG : G.IsTree} {o : V} {ψ : V → ℂ}
    (hψ : IsMultSymbol hG o ψ) (x : C₀(V, ℂ)) {v : V} (hv : v ≠ o) :
    multConjC0 hG o ψ hψ x v = ψ v * x v +
      (ψ v - ψ (hG.treeParent o v)) * ∑ w ∈ hG.ancestorFinset o (hG.treeParent o v), x w := by
  simp only [multConjC0, conjCLM, ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe,
    ContinuousLinearEquiv.coe_coe, LittleLipschitzSpace.littleLipschitzEquivC0_apply,
    diffMap_ne_root hG o _ hv, multLittleCLM_apply,
    LittleLipschitzSpace.littleLipschitzEquivC0_symm_apply_ne x hv,
    LittleLipschitzSpace.littleLipschitzEquivC0_symm_apply x (hG.treeParent o v)]; ring
end C0Conj

end MultiplicationCLMsAndConjugacy

section OperatorNorms

private lemma norm_multLipCLM_le (hG : G.IsTree) (o : V) (ψ : V → ℂ) (hψ : IsMultSymbol hG o ψ)
    (f : LipschitzSpace hG o) :
    ‖multLipCLM hG o ψ hψ f‖ ≤ max ‖ψ o‖ (⨆ v : {v : V // v ≠ o},
      ‖ψ v.1‖ + (G.vertexLength o v.1 : ℝ) * ‖ψ v.1 - ψ (hG.treeParent o v.1)‖) * ‖f‖ := by
  obtain ⟨M₁, hM₁⟩ := hψ.1; obtain ⟨M₂, hM₂⟩ := hψ.2
  have hbdd : BddAbove (Set.range fun v : {v : V // v ≠ o} ↦ ‖ψ v.1‖ +
      (G.vertexLength o v.1 : ℝ) * ‖ψ v.1 - ψ (hG.treeParent o v.1)‖) := ⟨M₁ + M₂, by
    rintro _ ⟨⟨v, hv⟩, rfl⟩; exact add_le_add (hM₁ ⟨v, rfl⟩) (hM₂ ⟨⟨v, hv⟩, rfl⟩)⟩
  have hR : 0 ≤ max ‖ψ o‖ (⨆ v : {v : V // v ≠ o}, ‖ψ v.1‖ + (G.vertexLength o v.1 : ℝ) *
      ‖ψ v.1 - ψ (hG.treeParent o v.1)‖) := le_max_of_le_left (norm_nonneg _)
  rw [LipschitzSpace.norm_le_iff (mul_nonneg hR (norm_nonneg f))]
  constructor
  · rw [multLipCLM_apply, norm_mul]
    exact mul_le_mul (le_max_left _ _) f.norm_root_le (norm_nonneg _) hR
  · exact fun v hv ↦ (norm_mult_diff_parent_le ψ f hv).trans (mul_le_mul_of_nonneg_right
      ((le_ciSup hbdd ⟨v, hv⟩).trans (le_max_right _ _)) (norm_nonneg f))

/-- Corollary 2.6 (`\label{Cor:norm_mult}`, lines 403–444): exact operator norm of `M_ψ` on
`LittleLipschitzSpace hG o`. -/
theorem opNorm_multLittleCLM (hG : G.IsTree) (o : V) (ψ : V → ℂ) (hψ : IsMultSymbol hG o ψ) :
    ‖multLittleCLM hG o ψ hψ‖ = max ‖ψ o‖ (⨆ v : {v : V // v ≠ o},
      ‖ψ v.1‖ + (G.vertexLength o v.1 : ℝ) * ‖ψ v.1 - ψ (hG.treeParent o v.1)‖) := by
  let M := multLittleCLM hG o ψ hψ
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg _))
    fun f ↦ (show ‖M f‖ = ‖multLipCLM hG o ψ hψ (LittleLipschitzSpace.toLip hG o f)‖ by
      rw [← toLip_multLittleCLM]; rfl).trans_le (norm_multLipCLM_le hG o ψ hψ _))
    (max_le ?_ (Real.iSup_le (fun ⟨u, hu⟩ ↦ ?_) (norm_nonneg _)))
  · let f := singletonIndicatorLip hG o o
    exact ((show ‖ψ o‖ = ‖M f o‖ by simp [M, f]).trans_le (M f).toLipFun.norm_root_le).trans
      ((M.le_opNorm f).trans (mul_le_of_le_one_right (norm_nonneg _)
        (norm_singletonIndicatorLip_le_one hG o o)))
  · let lam := unitPhase (ψ u - ψ (hG.treeParent o u)); let mu := unitPhase (ψ u)
    let f := multTestLip hG hu lam lam mu
    have hval : ‖M f u - M f (hG.treeParent o u)‖ =
        ‖ψ u‖ + (G.vertexLength o u : ℝ) * ‖ψ u - ψ (hG.treeParent o u)‖ := by
      have h := mult_diff_multTestLip_phase hG hu ψ 1
      simp only [Complex.ofReal_one, one_mul, sub_add_cancel] at h
      rw [multLittleCLM_apply, multLittleCLM_apply, h, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    exact hval.symm.trans_le <| ((M f).toLipFun.norm_diff_parent_le hu).trans <|
      (M.le_opNorm f).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_multTestLip_le_one hG hu
        (norm_unitPhase _).le (norm_unitPhase _).le (norm_unitPhase _).le))

/-- Corollary 2.6 (`\label{Cor:norm_mult}`, lines 403–444): exact operator norm of `M_ψ` on
`LipschitzSpace hG o`. -/
theorem opNorm_multLipCLM (hG : G.IsTree) (o : V) (ψ : V → ℂ) (hψ : IsMultSymbol hG o ψ) :
    ‖multLipCLM hG o ψ hψ‖ = max ‖ψ o‖ (⨆ v : {v : V // v ≠ o},
      ‖ψ v.1‖ + (G.vertexLength o v.1 : ℝ) * ‖ψ v.1 - ψ (hG.treeParent o v.1)‖) := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg _))
    (norm_multLipCLM_le hG o ψ hψ)) ?_
  rw [← opNorm_multLittleCLM hG o ψ hψ]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ (show
    ‖multLittleCLM hG o ψ hψ f‖ = ‖multLipCLM hG o ψ hψ (LittleLipschitzSpace.toLip hG o f)‖ by
      rw [← toLip_multLittleCLM]; rfl).trans_le ((multLipCLM hG o ψ hψ).le_opNorm _)

end OperatorNorms

section SumNormOperatorsAndErratum1

/-- Multiplication operator `M_ψ` on `LipschitzPlusSpace hG o` under the sum norm `‖·‖_+`. -/
def multLipPlusCLM (hG : G.IsTree) (o : V) (ψ : V → ℂ) (hψ : IsMultSymbol hG o ψ) :
    LipschitzPlusSpace hG o →L[ℂ] LipschitzPlusSpace hG o :=
  (LipschitzPlusSpace.toLipEquiv hG o).symm.toContinuousLinearMap.comp
    ((multLipCLM hG o ψ hψ).comp (LipschitzPlusSpace.toLipEquiv hG o).toContinuousLinearMap)
@[simp] theorem multLipPlusCLM_apply {hG : G.IsTree} {o : V} {ψ : V → ℂ}
    (hψ : IsMultSymbol hG o ψ) (f : LipschitzPlusSpace hG o) (v : V) :
    multLipPlusCLM hG o ψ hψ f v = ψ v * f v := by simp [multLipPlusCLM]

/-- Multiplication operator `M_ψ` on `LittleLipschitzPlusSpace hG o` under `‖·‖_+`. -/
def multLittlePlusCLM (hG : G.IsTree) (o : V) (ψ : V → ℂ) (hψ : IsMultSymbol hG o ψ) :
    LittleLipschitzPlusSpace hG o →L[ℂ] LittleLipschitzPlusSpace hG o :=
  (LittleLipschitzPlusSpace.toLittleEquiv hG o).symm.toContinuousLinearMap.comp
    ((multLittleCLM hG o ψ hψ).comp (LittleLipschitzPlusSpace.toLittleEquiv
      hG o).toContinuousLinearMap)
@[simp] theorem multLittlePlusCLM_apply {hG : G.IsTree} {o : V} {ψ : V → ℂ}
    (hψ : IsMultSymbol hG o ψ) (f : LittleLipschitzPlusSpace hG o) (v : V) :
    multLittlePlusCLM hG o ψ hψ f v = ψ v * f v := by simp [multLittlePlusCLM]
theorem toLipPlus_multLittlePlusCLM {hG : G.IsTree} {o : V} {ψ : V → ℂ}
    (hψ : IsMultSymbol hG o ψ) (f : LittleLipschitzPlusSpace hG o) :
    LittleLipschitzPlusSpace.toLipPlus hG o (multLittlePlusCLM hG o ψ hψ f) =
      multLipPlusCLM hG o ψ hψ (LittleLipschitzPlusSpace.toLipPlus hG o f) := by ext v; simp

private lemma opNorm_multLipPlusCLM_le (hG : G.IsTree) (o : V) (ψ : V → ℂ)
    (hψ : IsMultSymbol hG o ψ) (f : LipschitzPlusSpace hG o) :
    ‖multLipPlusCLM hG o ψ hψ f‖ ≤
      max (‖ψ o‖ + ⨆ v : {v : V // v ≠ o}, ‖ψ v.1 - ψ (hG.treeParent o v.1)‖)
        (⨆ v : {v : V // v ≠ o}, ‖ψ v.1‖ + ((G.vertexLength o v.1 : ℝ) - 1) *
          ‖ψ v.1 - ψ (hG.treeParent o v.1)‖) * ‖f‖ := by
  obtain ⟨M₁, hM₁⟩ := hψ.1; obtain ⟨M₂, hM₂⟩ := hψ.2
  have hB_bdd : BddAbove (Set.range fun v : {v : V // v ≠ o} ↦ ‖ψ v.1‖ +
      ((G.vertexLength o v.1 : ℝ) - 1) * ‖ψ v.1 - ψ (hG.treeParent o v.1)‖) := ⟨M₁ + M₂, by
    rintro _ ⟨⟨v, hv⟩, rfl⟩; exact add_le_add (hM₁ ⟨v, rfl⟩)
      ((mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (norm_nonneg _)).trans
        (hM₂ ⟨⟨v, hv⟩, rfl⟩))⟩
  have hb_bdd : BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
      ‖f v.1 - f (hG.treeParent o v.1)‖) := f.toLip.bddAbove_diff
  let Sdiff := ⨆ v : {v : V // v ≠ o}, ‖ψ v.1 - ψ (hG.treeParent o v.1)‖
  let B := ⨆ v : {v : V // v ≠ o},
    ‖ψ v.1‖ + ((G.vertexLength o v.1 : ℝ) - 1) * ‖ψ v.1 - ψ (hG.treeParent o v.1)‖
  let a := ‖f o‖; let b := ⨆ v : {v : V // v ≠ o}, ‖f v.1 - f (hG.treeParent o v.1)‖
  have hB : 0 ≤ B := Real.iSup_nonneg fun ⟨v, hv⟩ ↦ add_nonneg (norm_nonneg _)
    (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hG.vertexLength_pos_of_ne hv)) (norm_nonneg _))
  have ha : 0 ≤ a := norm_nonneg _; have hb : 0 ≤ b := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hsup : (⨆ v : {v : V // v ≠ o}, ‖ψ v.1 * f v.1 - ψ (hG.treeParent o v.1) *
      f (hG.treeParent o v.1)‖) ≤ Sdiff * a + B * b := by
    refine Real.iSup_le (fun ⟨v, hv⟩ ↦ ?_)
      (add_nonneg (mul_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _) ha) (mul_nonneg hB hb))
    have hf_par : ‖f (hG.treeParent o v)‖ ≤ a + ((G.vertexLength o v : ℝ) - 1) * b := by
      rw [← show (G.vertexLength o (hG.treeParent o v) : ℝ) + 1 = G.vertexLength o v by
        exact_mod_cast hG.vertexLength_treeParent_add_one hv, add_sub_cancel_right]
      exact norm_apply_le_of_vertexLength_add f (N := 0) (B := a) (δ := b)
        (fun u hu ↦ by rw [hG.vertexLength_eq_zero_iff.mp hu]) (fun w hw ↦ le_ciSup hb_bdd
          ⟨w, by rintro rfl; rw [vertexLength_self] at hw; omega⟩) _ (hG.treeParent o v) (by simp)
    linarith [norm_mul_diff_le (ψ v) (ψ (hG.treeParent o v)) (f v) (f (hG.treeParent o v)),
      mul_le_mul_of_nonneg_left (le_ciSup hb_bdd ⟨v, hv⟩) (norm_nonneg (ψ v)),
      mul_le_mul_of_nonneg_left hf_par (norm_nonneg (ψ v - ψ (hG.treeParent o v))),
      mul_le_mul_of_nonneg_right (le_ciSup hψ.bddAbove_diff ⟨v, hv⟩) ha,
      mul_le_mul_of_nonneg_right (le_ciSup hB_bdd ⟨v, hv⟩) hb]
  simp only [LipschitzPlusSpace.norm_eq_add_iSup, multLipPlusCLM_apply, norm_mul]
  linarith [mul_le_mul_of_nonneg_right (le_max_left (‖ψ o‖ + Sdiff) B) ha,
    mul_le_mul_of_nonneg_right (le_max_right (‖ψ o‖ + Sdiff) B) hb]

private lemma opNorm_multLittlePlusCLM_ge (hG : G.IsTree) (o : V) (ψ : V → ℂ)
    (hψ : IsMultSymbol hG o ψ) :
    max (‖ψ o‖ + ⨆ v : {v : V // v ≠ o}, ‖ψ v.1 - ψ (hG.treeParent o v.1)‖)
      (⨆ v : {v : V // v ≠ o}, ‖ψ v.1‖ + ((G.vertexLength o v.1 : ℝ) - 1) *
        ‖ψ v.1 - ψ (hG.treeParent o v.1)‖) ≤ ‖multLittlePlusCLM hG o ψ hψ‖ := by
  let M := multLittlePlusCLM hG o ψ hψ
  refine max_le ?_ (Real.iSup_le (fun ⟨u, hu⟩ ↦ ?_) (norm_nonneg _))
  · let f₁ : LittleLipschitzPlusSpace hG o := ⟨sectorIndicatorLip hG o o⟩
    have hf₁ : ∀ w : V, f₁ w = 1 := fun _ ↦ by change sectorIndicatorLip hG o o _ = 1; simp
    simpa [M, hf₁, LittleLipschitzPlusSpace.norm_eq_add_iSup] using M.le_opNorm f₁
  · let lam := unitPhase (ψ u - ψ (hG.treeParent o u)); let mu := unitPhase (ψ u)
    let f₂ : LittleLipschitzPlusSpace hG o := ⟨multTestLip hG hu 0 lam mu⟩
    have hf₂_coe : ∀ w, f₂ w = multTestLip hG hu 0 lam mu w := fun _ ↦ rfl
    have hf₂ : ‖f₂‖ ≤ 1 := by
      rw [LittleLipschitzPlusSpace.norm_eq_add_iSup,
        show f₂ o = 0 from multTestLip_root hG hu 0 lam mu, norm_zero, zero_add]
      exact (le_max_right _ _).trans <| (LittleLipschitzSpace.norm_def _).symm.trans_le
        (norm_multTestLip_le_one hG hu (by simp) (norm_unitPhase _).le (norm_unitPhase _).le)
    have hval : ‖M f₂ u - M f₂ (hG.treeParent o u)‖ =
        ‖ψ u‖ + ((G.vertexLength o u : ℝ) - 1) * ‖ψ u - ψ (hG.treeParent o u)‖ := by
      have h := mult_diff_multTestLip_phase hG hu ψ 0
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at h
      rw [multLittlePlusCLM_apply, multLittlePlusCLM_apply, hf₂_coe, hf₂_coe, h, Complex.norm_real,
        Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg
          (sub_nonneg.mpr (by exact_mod_cast hG.vertexLength_pos_of_ne hu)) (norm_nonneg _)))]
    exact hval.symm.trans_le <| (le_ciSup (M f₂).toLittle.bddAbove_diff ⟨u, hu⟩).trans <|
      (le_add_of_nonneg_left (norm_nonneg (M f₂ o))).trans <|
      (LittleLipschitzPlusSpace.norm_eq_add_iSup (M f₂)).symm.trans_le <|
      (M.le_opNorm f₂).trans (mul_le_of_le_one_right (norm_nonneg _) hf₂)

private lemma opNorm_multLittlePlusCLM_le_lipPlus (hG : G.IsTree) (o : V) (ψ : V → ℂ)
    (hψ : IsMultSymbol hG o ψ) : ‖multLittlePlusCLM hG o ψ hψ‖ ≤ ‖multLipPlusCLM hG o ψ hψ‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ by
    rw [show ‖multLittlePlusCLM hG o ψ hψ f‖ = ‖multLipPlusCLM hG o ψ hψ
      (LittleLipschitzPlusSpace.toLipPlus hG o f)‖ by rw [← toLipPlus_multLittlePlusCLM]; rfl]
    exact (multLipPlusCLM hG o ψ hψ).le_opNorm _

/-- Sharp repair for Erratum 1 (`L446–450`): exact operator norm of `M_ψ` on
`LipschitzPlusSpace hG o` under the sum norm `‖·‖_+`. -/
theorem opNorm_multLipPlusCLM (hG : G.IsTree) (o : V) (ψ : V → ℂ) (hψ : IsMultSymbol hG o ψ) :
    ‖multLipPlusCLM hG o ψ hψ‖ =
      max (‖ψ o‖ + ⨆ v : {v : V // v ≠ o}, ‖ψ v.1 - ψ (hG.treeParent o v.1)‖)
        (⨆ v : {v : V // v ≠ o}, ‖ψ v.1‖ + ((G.vertexLength o v.1 : ℝ) - 1) *
          ‖ψ v.1 - ψ (hG.treeParent o v.1)‖) :=
  le_antisymm (ContinuousLinearMap.opNorm_le_bound _
      (le_max_of_le_left (add_nonneg (norm_nonneg _) (Real.iSup_nonneg fun _ ↦ norm_nonneg _)))
      (opNorm_multLipPlusCLM_le hG o ψ hψ))
    ((opNorm_multLittlePlusCLM_ge hG o ψ hψ).trans (opNorm_multLittlePlusCLM_le_lipPlus hG o ψ hψ))

/-- Sharp repair for Erratum 1 (`L446–450`): exact operator norm of `M_ψ` on
`LittleLipschitzPlusSpace hG o` under the sum norm `‖·‖_+`. -/
theorem opNorm_multLittlePlusCLM (hG : G.IsTree) (o : V) (ψ : V → ℂ) (hψ : IsMultSymbol hG o ψ) :
    ‖multLittlePlusCLM hG o ψ hψ‖ =
      max (‖ψ o‖ + ⨆ v : {v : V // v ≠ o}, ‖ψ v.1 - ψ (hG.treeParent o v.1)‖)
        (⨆ v : {v : V // v ≠ o}, ‖ψ v.1‖ + ((G.vertexLength o v.1 : ℝ) - 1) *
          ‖ψ v.1 - ψ (hG.treeParent o v.1)‖) :=
  le_antisymm ((opNorm_multLittlePlusCLM_le_lipPlus hG o ψ hψ).trans_eq
    (opNorm_multLipPlusCLM hG o ψ hψ)) (opNorm_multLittlePlusCLM_ge hG o ψ hψ)

/-- Erratum 1 (`arXiv:2505.02397`, Section 2.3, lines 446–450): for `(SimpleGraph.hasse ℕ, 0)`
and `ψ ≡ 1`, both sum-norm operator norms equal `1`, whereas the paper's display formula evaluates
to `2`, refuting the universal claim. -/
theorem erratum1_multSumNorm_false :
    let ψ : ℕ → ℂ := fun _ ↦ 1
    let hψ : IsMultSymbol isTree_hasse_nat 0 ψ := isMultSymbol_const isTree_hasse_nat 0 1
    IsPaperRootedTree (hasse ℕ) isTree_hasse_nat 0 ∧
      ‖multLipPlusCLM isTree_hasse_nat 0 ψ hψ‖ = 1 ∧
      ‖multLittlePlusCLM isTree_hasse_nat 0 ψ hψ‖ = 1 ∧
      (‖ψ 0‖ + ⨆ v : {v : ℕ // v ≠ 0},
        (‖ψ v.1‖ + ((hasse ℕ).vertexLength 0 v.1 : ℝ) *
          ‖ψ v.1 - ψ (isTree_hasse_nat.treeParent 0 v.1)‖)) = 2 ∧
      ¬ (∀ {V : Type} {G : SimpleGraph V} [G.LocallyFinite] (hG : G.IsTree) (o : V),
          IsPaperRootedTree G hG o → ∀ (φ : V → ℂ) (hφ : IsMultSymbol hG o φ),
            ‖multLipPlusCLM hG o φ hφ‖ = ‖φ o‖ + ⨆ v : {v : V // v ≠ o},
              (‖φ v.1‖ + (G.vertexLength o v.1 : ℝ) * ‖φ v.1 - φ (hG.treeParent o v.1)‖) ∧
            ‖multLittlePlusCLM hG o φ hφ‖ = ‖φ o‖ + ⨆ v : {v : V // v ≠ o},
              (‖φ v.1‖ + (G.vertexLength o v.1 : ℝ) * ‖φ v.1 - φ (hG.treeParent o v.1)‖)) := by
  intro ψ hψ; have _ : Nonempty {v : ℕ // v ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  have hLip : ‖multLipPlusCLM isTree_hasse_nat 0 ψ hψ‖ = 1 := by
    rw [opNorm_multLipPlusCLM]; simp [ψ, ciSup_const]
  have hdisp : (‖ψ 0‖ + ⨆ v : {v : ℕ // v ≠ 0}, (‖ψ v.1‖ + ((hasse ℕ).vertexLength 0 v.1 : ℝ) *
      ‖ψ v.1 - ψ (isTree_hasse_nat.treeParent 0 v.1)‖)) = 2 := by simp [ψ, ciSup_const]; norm_num
  refine ⟨isPaperRootedTree_hasse_nat, hLip,
    by rw [opNorm_multLittlePlusCLM]; simp [ψ, ciSup_const], hdisp, fun hforall ↦ ?_⟩
  have hbad := (hforall isTree_hasse_nat 0 isPaperRootedTree_hasse_nat ψ hψ).1
  rw [hLip, hdisp] at hbad; norm_num at hbad

end SumNormOperatorsAndErratum1

section NonVacuityWitness

/-- Joint non-vacuity witness for multiplication operators on `(SimpleGraph.hasse ℕ, 0)` with
the non-constant symbol `ψ(j) = if j = 0 then 0 else 1`: `IsPaperRootedTree`, `IsMultSymbol`,
`‖multLipCLM‖ = ‖multLittleCLM‖ = 2`, and `‖multLipPlusCLM‖ = ‖multLittlePlusCLM‖ = 1`. -/
theorem exists_nontrivial_multLittleCLM_hasse_nat :
    let ψ : ℕ → ℂ := fun j ↦ if j = 0 then 0 else 1
    ∃ hψ : IsMultSymbol isTree_hasse_nat 0 ψ,
      IsPaperRootedTree (hasse ℕ) isTree_hasse_nat 0 ∧
      ψ 1 ≠ ψ 0 ∧
      ‖multLipCLM isTree_hasse_nat 0 ψ hψ‖ = 2 ∧
      ‖multLittleCLM isTree_hasse_nat 0 ψ hψ‖ = 2 ∧
      ‖multLipPlusCLM isTree_hasse_nat 0 ψ hψ‖ = 1 ∧
      ‖multLittlePlusCLM isTree_hasse_nat 0 ψ hψ‖ = 1 := by
  intro ψ
  have hnorm_le : ∀ v : ℕ, ‖ψ v‖ ≤ 1 := fun v ↦ by dsimp [ψ]; split_ifs <;> simp
  have hdiff_1 : ‖ψ 1 - ψ (isTree_hasse_nat.treeParent 0 1)‖ = 1 := by
    rw [treeParent_hasse_nat one_ne_zero]; simp [ψ]
  have hdiff_gt : ∀ {v : ℕ}, 2 ≤ v → ‖ψ v - ψ (isTree_hasse_nat.treeParent 0 v)‖ = 0 := by
    intro v hv
    rw [treeParent_hasse_nat (by omega)]
    simp [ψ, show v ≠ 0 by omega, show v - 1 ≠ 0 by omega]
  have hterm_le_2 : ∀ v : {v : ℕ // v ≠ 0},
      ‖ψ v.1‖ + ((hasse ℕ).vertexLength 0 v.1 : ℝ) *
        ‖ψ v.1 - ψ (isTree_hasse_nat.treeParent 0 v.1)‖ ≤ 2 := by
    rintro ⟨v, hv⟩
    rw [vertexLength_hasse_nat]
    rcases Nat.lt_trichotomy v 1 with h0 | rfl | h2
    · exact absurd (by omega : v = 0) hv
    · rw [hdiff_1]; simp [ψ]; norm_num
    · rw [hdiff_gt h2]; simpa using (hnorm_le v).trans (by norm_num)
  have hterm_diff_le_1 : ∀ v : {v : ℕ // v ≠ 0},
      ‖ψ v.1 - ψ (isTree_hasse_nat.treeParent 0 v.1)‖ ≤ 1 := by
    rintro ⟨v, hv⟩
    rcases Nat.lt_trichotomy v 1 with h0 | rfl | h2
    · exact absurd (by omega : v = 0) hv
    · rw [hdiff_1]
    · rw [hdiff_gt h2]; norm_num
  have hterm_plus_le_1 : ∀ v : {v : ℕ // v ≠ 0},
      ‖ψ v.1‖ + (((hasse ℕ).vertexLength 0 v.1 : ℝ) - 1) *
        ‖ψ v.1 - ψ (isTree_hasse_nat.treeParent 0 v.1)‖ ≤ 1 := by
    rintro ⟨v, hv⟩
    rw [vertexLength_hasse_nat]
    rcases Nat.lt_trichotomy v 1 with h0 | rfl | h2
    · exact absurd (by omega : v = 0) hv
    · rw [hdiff_1]; simp [ψ]
    · rw [hdiff_gt h2]; simpa using hnorm_le v
  have hψ : IsMultSymbol isTree_hasse_nat 0 ψ := by
    refine ⟨⟨1, by rintro _ ⟨v, rfl⟩; exact hnorm_le v⟩, ⟨1, ?_⟩⟩
    rintro _ ⟨⟨v, hv⟩, rfl⟩
    dsimp only
    rw [vertexLength_hasse_nat]
    rcases Nat.lt_trichotomy v 1 with h0 | rfl | h2
    · exact absurd (by omega : v = 0) hv
    · rw [hdiff_1]; norm_num
    · rw [hdiff_gt h2]; norm_num
  have hbdd2 : BddAbove (Set.range fun v : {v : ℕ // v ≠ 0} ↦
      ‖ψ v.1‖ + ((hasse ℕ).vertexLength 0 v.1 : ℝ) *
        ‖ψ v.1 - ψ (isTree_hasse_nat.treeParent 0 v.1)‖) :=
    ⟨2, by rintro _ ⟨v, rfl⟩; exact hterm_le_2 v⟩
  have hbdd_diff : BddAbove (Set.range fun v : {v : ℕ // v ≠ 0} ↦
      ‖ψ v.1 - ψ (isTree_hasse_nat.treeParent 0 v.1)‖) :=
    ⟨1, by rintro _ ⟨v, rfl⟩; exact hterm_diff_le_1 v⟩
  have hbdd_plus : BddAbove (Set.range fun v : {v : ℕ // v ≠ 0} ↦
      ‖ψ v.1‖ + (((hasse ℕ).vertexLength 0 v.1 : ℝ) - 1) *
        ‖ψ v.1 - ψ (isTree_hasse_nat.treeParent 0 v.1)‖) :=
    ⟨1, by rintro _ ⟨v, rfl⟩; exact hterm_plus_le_1 v⟩
  have hsup2 : (⨆ v : {v : ℕ // v ≠ 0},
      ‖ψ v.1‖ + ((hasse ℕ).vertexLength 0 v.1 : ℝ) *
        ‖ψ v.1 - ψ (isTree_hasse_nat.treeParent 0 v.1)‖) = 2 := by
    refine le_antisymm (Real.iSup_le hterm_le_2 (by norm_num)) ?_
    have h1 := le_ciSup hbdd2 ⟨1, one_ne_zero⟩
    rw [vertexLength_hasse_nat, hdiff_1] at h1
    simp only [ψ, one_ne_zero, ↓reduceIte, norm_one, Nat.cast_one, mul_one,
      one_add_one_eq_two] at h1
    exact h1
  have hsup_diff : (⨆ v : {v : ℕ // v ≠ 0},
      ‖ψ v.1 - ψ (isTree_hasse_nat.treeParent 0 v.1)‖) = 1 := by
    refine le_antisymm (Real.iSup_le hterm_diff_le_1 (by norm_num)) ?_
    have h1 := le_ciSup hbdd_diff ⟨1, one_ne_zero⟩
    rwa [hdiff_1] at h1
  have hsup_plus : (⨆ v : {v : ℕ // v ≠ 0},
      ‖ψ v.1‖ + (((hasse ℕ).vertexLength 0 v.1 : ℝ) - 1) *
        ‖ψ v.1 - ψ (isTree_hasse_nat.treeParent 0 v.1)‖) = 1 := by
    refine le_antisymm (Real.iSup_le hterm_plus_le_1 (by norm_num)) ?_
    have h1 := le_ciSup hbdd_plus ⟨1, one_ne_zero⟩
    rw [vertexLength_hasse_nat, hdiff_1] at h1
    simp only [ψ, one_ne_zero, ↓reduceIte, norm_one, Nat.cast_one, sub_self, zero_mul,
      add_zero] at h1
    exact h1
  refine ⟨hψ, isPaperRootedTree_hasse_nat, by simp [ψ], ?_, ?_, ?_, ?_⟩
  · rw [opNorm_multLipCLM, hsup2]; simp [ψ]
  · rw [opNorm_multLittleCLM, hsup2]; simp [ψ]
  · rw [opNorm_multLipPlusCLM, hsup_diff, hsup_plus]; simp [ψ]
  · rw [opNorm_multLittlePlusCLM, hsup_diff, hsup_plus]; simp [ψ]

end NonVacuityWitness

end Papers.arxiv_2505_02397
