module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Puchert, Marcel Schmidt, "Nonlinear
   resistance forms", arXiv:2507.03426v1, https://arxiv.org/abs/2507.03426. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03426.ResistanceDefs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Papers.arxiv_2507_03426.ConvexAnalysis

/-!
# Nonlinear Graph Resistance Forms and Hypergraph Forms

Formalization of Sections 5.1 and 5.2 of *Nonlinear resistance forms* by Simon Puchert and Marcel
Schmidt (`arXiv:2507.03426v1`), proved under standard Lean axioms (lines 1995--2147 of
`25_nonlinear_resistance_forms_2.tex`):
* Section 5.1 (`\label{example:p energy}`, `\label{proposition:graph resistance forms}`,
  `\label{proposition:finiteness of resistance graph forms}`): edge-potential symmetrization,
  constant- and variable-exponent weighted graph $p$-energies (Example 5.1), convexity, symmetry,
  lower semicontinuity, and normal-contraction compatibility of $\mathcal{E}_w$ (Proposition 5.2),
  connectivity characterization of `IsNonlinearResistanceForm (graphEnergy w)` and
  $\mathcal{F}_c(X) \subseteq M(\mathcal{E}_w)$ with point separation (Proposition 5.3).
* Section 5.2 (`\label{proposition:hypergraph form}`): finite-set oscillation API, convexity,
  $2$-homogeneity, lower semicontinuity, and normal-contraction compatibility of
  $\mathcal{E}_\mu$, connectivity characterization of `IsNonlinearResistanceForm`,
  $\mathcal{F}_c(X) \subseteq D(\mathcal{E}_\mu) = M(\mathcal{E}_\mu)$ with point separation
  (Proposition 5.5), and `PFormSeminorm 2 (hypergraphForm μ)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_03426

open Filter Set Topology
open scoped ENNReal NNReal

/-! ### 1. Shared Helpers: Extended-Real Sums, Graph Walks, and Scalar Potentials -/

section Helpers

private lemma lowerSemicontinuous_tsum_ennreal {V ι : Type*} [TopologicalSpace V]
    {F : ι → V → ℝ≥0∞} (hF : ∀ i, LowerSemicontinuous (F i)) :
    LowerSemicontinuous (fun x ↦ ∑' i, F i x) := by
  classical
  rw [show (fun x ↦ ∑' i, F i x) = fun x ↦ ⨆ s : Finset ι, ∑ i ∈ s, F i x from
    funext fun _ ↦ tsum_eq_iSup_sum]
  refine lowerSemicontinuous_iSup fun s ↦ ?_
  induction s using Finset.induction_on with
  | empty => simpa using lowerSemicontinuous_const
  | insert i s his ih => simp_rw [Finset.sum_insert his]; exact (hF i).add ih

private lemma mul_linearMap_surjective (ℓ : ℝ →L[ℝ] ℝ) :
    ∃ φ : ℝ, ∀ x : ℝ, LinearMap.mul ℝ ℝ φ x = ℓ x :=
  ⟨ℓ 1, fun x ↦ by
    simp only [LinearMap.mul_apply']
    calc ℓ 1 * x = x • ℓ 1 := by simp [smul_eq_mul, mul_comm]
      _ = ℓ (x • (1 : ℝ)) := (ℓ.map_smul x 1).symm
      _ = ℓ x := by simp⟩

private lemma isGroundedConvex_ofReal_mul_abs_rpow {c q : ℝ} (hc : 0 ≤ c) (hq : 1 ≤ q) :
    Convex.IsGroundedConvex (fun t : ℝ ↦ ENNReal.ofReal (c * |t| ^ q)) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  rw [Convex.isGroundedConvex_iff]
  refine ⟨by simp [Real.zero_rpow hq0.ne'], fun x y a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have htri : |a * x + b * y| ≤ a * |x| + b * |y| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  have hpow : |a * x + b * y| ^ q ≤ a * |x| ^ q + b * |y| ^ q :=
    (Real.rpow_le_rpow (abs_nonneg _) htri hq0.le).trans
      ((convexOn_rpow hq).2 (mem_Ici.mpr (abs_nonneg x)) (mem_Ici.mpr (abs_nonneg y)) ha hb hab)
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_left hpow hc])

private lemma continuous_ofReal_mul_abs_rpow {c q : ℝ} (hq : 1 ≤ q) :
    Continuous (fun t : ℝ ↦ ENNReal.ofReal (c * |t| ^ q)) :=
  ENNReal.continuous_ofReal.comp <| continuous_const.mul <|
    continuous_abs.rpow_const fun _ ↦ Or.inr (zero_le_one.trans hq)

private lemma elementaryResistance_lt_top_of_walk {X : Type*} {G : SimpleGraph X}
    {ℰ : (X → ℝ) → ℝ≥0∞}
    (hedge : ∀ ⦃u v : X⦄, G.Adj u v → ∃ C : ℝ, 0 ≤ C ∧ ∀ f : X → ℝ, ℰ f ≤ 1 → |f u - f v| ≤ C)
    {x y : X} (p : G.Walk x y) : elementaryResistance ℰ x y < ⊤ := by
  have hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : X → ℝ, ℰ f ≤ 1 → |f x - f y| ≤ C := by
    induction p with
    | nil => exact ⟨0, le_rfl, fun _ _ ↦ by simp⟩
    | @cons u v w hadj _ ih =>
      obtain ⟨C₁, hC₁, hb₁⟩ := hedge hadj; obtain ⟨C₂, hC₂, hb₂⟩ := ih
      refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun f hf ↦ ?_⟩
      calc |f u - f w| = |(f u - f v) + (f v - f w)| := by ring_nf
        _ ≤ |f u - f v| + |f v - f w| := abs_add_le _ _
        _ ≤ C₁ + C₂ := add_le_add (hb₁ f hf) (hb₂ f hf)
  obtain ⟨C, _, hC⟩ := hbound
  rw [elementaryResistance_apply]
  refine lt_of_le_of_lt (b := ENNReal.ofReal C) (iSup₂_le fun f hf ↦ ?_) ENNReal.ofReal_lt_top
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC f hf))

private lemma connected_of_elementaryResistance_lt_top {X : Type*} [Nonempty X]
    {G : SimpleGraph X} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hR : ∀ x y : X, elementaryResistance ℰ x y < ⊤)
    (hzero : ∀ (x : X) (α : ℝ), 0 ≤ α →
      ℰ ({z | G.Reachable x z}.indicator (fun _ ↦ α)) = 0) : G.Connected :=
  SimpleGraph.Connected.mk fun x y ↦ by_contra fun hnot ↦ (hR x y).ne <| by
    rw [elementaryResistance_apply]
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
    let W : Set X := {z | G.Reachable x z}
    have hle : ℰ (W.indicator (fun _ ↦ (r : ℝ))) ≤ 1 := by
      rw [hzero x (r : ℝ) r.coe_nonneg]; exact zero_le_one
    have hx : x ∈ W := SimpleGraph.Reachable.refl x
    have hy : y ∉ W := hnot
    refine le_trans ?_ (le_iSup₂ (f := fun (f : X → ℝ) (_ : ℰ f ≤ 1) ↦ ENNReal.ofReal (f x - f y))
      (W.indicator (fun _ ↦ (r : ℝ))) hle)
    simp [Set.indicator_of_mem hx, Set.indicator_of_notMem hy]

private lemma indicator_sub_eq_zero_of_iff {X : Type*} {W : Set X} {u v : X} (α : ℝ)
    (h : u ∈ W ↔ v ∈ W) : W.indicator (fun _ ↦ α) u - W.indicator (fun _ ↦ α) v = 0 := by
  by_cases hu : u ∈ W
  · simp [Set.indicator_of_mem hu, Set.indicator_of_mem (h.mp hu)]
  · simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt h.mpr hu)]

private lemma finsupp_eq_sum_indicator {X : Type*} (g : X →₀ ℝ) :
    (g : X → ℝ) = ∑ x ∈ g.support, g x • Set.indicator ({x} : Set X) (1 : X → ℝ) := by
  classical
  ext y
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Set.indicator_apply,
    Set.mem_singleton_iff, Pi.one_apply, mul_ite, mul_one, mul_zero]
  have heq : (∑ x ∈ g.support, if y = x then g x else 0) =
      ∑ x ∈ g.support, if x = y then g x else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ by simp [eq_comm]
  rw [heq, Finset.sum_ite_eq']
  split_ifs with hy
  · rfl
  · exact Finsupp.notMem_support_iff.mp hy

end Helpers

/-! ### 2. Nonlinear Graph Resistance Forms and Weighted $p$-Energies (Section 5.1) -/

section GraphForms

variable {X : Type*}

/-- Vertex-pair symmetrization $\tilde{w}_{xy} = \frac{1}{2}(w_{xy} + w_{yx})$ preserves
$\mathcal{E}_w$ when each $w_{xy}$ is even. -/
theorem graphEnergy_symmetrize_edgeWeight (w : X → X → ℝ → ℝ≥0∞)
    (heven : ∀ (x y : X) (t : ℝ), w x y (-t) = w x y t) (f : X → ℝ) :
    graphEnergy (fun x y t ↦ (1 / 2 : ℝ≥0∞) * (w x y t + w y x t)) f = graphEnergy w f := by
  simp only [graphEnergy_apply]; rw [ENNReal.tsum_mul_left, tsum_add]
  have hswap : (∑' p : X × X, w p.2 p.1 (f p.1 - f p.2)) =
      ∑' p : X × X, w p.1 p.2 (f p.1 - f p.2) := by
    rw [show (fun p : X × X ↦ w p.2 p.1 (f p.1 - f p.2)) =
        fun p : X × X ↦ w p.2 p.1 (f p.2 - f p.1) from
      funext fun p ↦ by rw [← neg_sub (f p.2) (f p.1), heven]]
    exact (Equiv.prodComm X X).tsum_eq fun p : X × X ↦ w p.1 p.2 (f p.1 - f p.2)
  rw [hswap, ← two_mul, ← mul_assoc, one_div,
    ENNReal.inv_mul_cancel (by positivity) ENNReal.ofNat_ne_top, one_mul]

/-- Variable-exponent edge-potential family $w_{xy}(t) = \frac{1}{p(x,y)} b(x,y) |t|^{p(x,y)}$. -/
def weightedGraphVarPEnergy (b : X → X → ℝ≥0) (p : X → X → ℝ) (x y : X) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((b x y : ℝ) / p x y * |t| ^ p x y)

theorem weightedGraphVarPEnergy_def (b : X → X → ℝ≥0) (p : X → X → ℝ) :
    weightedGraphVarPEnergy b p =
      fun x y t ↦ ENNReal.ofReal ((b x y : ℝ) / p x y * |t| ^ p x y) := by rfl

@[simp, grind =]
theorem weightedGraphVarPEnergy_apply (b : X → X → ℝ≥0) (p : X → X → ℝ) (x y : X) (t : ℝ) :
    weightedGraphVarPEnergy b p x y t = ENNReal.ofReal ((b x y : ℝ) / p x y * |t| ^ p x y) := by
  rfl

private lemma weightedGraphPEnergy_eq_var (b : X → X → ℝ≥0) (p : ℝ) :
    weightedGraphPEnergy b p = weightedGraphVarPEnergy b (fun _ _ ↦ p) :=
  funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by
    simp [weightedGraphPEnergy_apply, weightedGraphVarPEnergy_apply]

/-- Symmetric weights $b$ and exponents $p \ge 1$ yield an admissible edge-potential family. -/
theorem isEdgeWeightFamily_weightedGraphVarPEnergy {b : X → X → ℝ≥0} {p : X → X → ℝ}
    (hb : ∀ x y : X, b x y = b y x) (hp_sym : ∀ x y : X, p x y = p y x)
    (hp : ∀ x y : X, 1 ≤ p x y) :
    IsEdgeWeightFamily (weightedGraphVarPEnergy b p) where
  groundedConvex x y := isGroundedConvex_ofReal_mul_abs_rpow
    (div_nonneg (b x y).coe_nonneg (zero_le_one.trans (hp x y))) (hp x y)
  even _ _ _ := by simp
  lowerSemicontinuous x y := (continuous_ofReal_mul_abs_rpow (hp x y)).lowerSemicontinuous
  symm x y := by funext t; simp [hb x y, hp_sym x y]

/-- Symmetric weights $b$ and $p \ge 1$ yield an admissible constant-exponent family. -/
theorem isEdgeWeightFamily_weightedGraphPEnergy {b : X → X → ℝ≥0} {p : ℝ}
    (hb : ∀ x y : X, b x y = b y x) (hp : 1 ≤ p) :
    IsEdgeWeightFamily (weightedGraphPEnergy b p) := by
  rw [weightedGraphPEnergy_eq_var]
  exact isEdgeWeightFamily_weightedGraphVarPEnergy hb (fun _ _ ↦ rfl) (fun _ _ ↦ hp)

/-- The weighted graph $p$-energy is positively $p$-homogeneous for $1 \le p$. -/
theorem isPosHomogeneous_graphEnergy_weightedGraphPEnergy (b : X → X → ℝ≥0) {p : ℝ} (hp : 1 ≤ p) :
    Convex.IsPosHomogeneous p (graphEnergy (weightedGraphPEnergy b p)) := by
  rw [Convex.isPosHomogeneous_iff]; intro f c hc
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp [graphEnergy_apply, weightedGraphPEnergy_apply,
      Real.zero_rpow (zero_lt_one.trans_le hp).ne']
  · simp only [graphEnergy_apply, weightedGraphPEnergy_apply, Pi.smul_apply, smul_eq_mul]
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun q ↦ ?_
    rw [← mul_sub, abs_mul, abs_of_pos hcpos, Real.mul_rpow hcpos.le (abs_nonneg _),
      show (b q.1 q.2 : ℝ) / p * (c ^ p * |f q.1 - f q.2| ^ p) =
        c ^ p * ((b q.1 q.2 : ℝ) / p * |f q.1 - f q.2| ^ p) by ring,
      ENNReal.ofReal_mul (Real.rpow_nonneg hcpos.le p)]

/-- Adjacency in the weight graph of `weightedGraphVarPEnergy b p` equals
$x \ne y \land b(x, y) > 0$. -/
theorem weightGraph_weightedGraphVarPEnergy_adj (b : X → X → ℝ≥0) (p : X → X → ℝ)
    (hp : ∀ x y : X, 1 ≤ p x y)
    (hsym : ∀ x y : X, weightedGraphVarPEnergy b p x y = weightedGraphVarPEnergy b p y x)
    (x y : X) :
    (weightGraph (weightedGraphVarPEnergy b p) hsym).Adj x y ↔ x ≠ y ∧ 0 < b x y := by
  rw [weightGraph_adj]
  refine and_congr_right fun _ ↦ ⟨fun hne ↦ ?_, fun hpos heq ↦ ?_⟩
  · by_contra hle; exact hne (funext fun _ ↦ by simp [nonpos_iff_eq_zero.mp (not_lt.mp hle)])
  · have h1 := congr_fun heq 1
    simp only [weightedGraphVarPEnergy_apply, abs_one, Real.one_rpow, mul_one, Pi.zero_apply,
      ENNReal.ofReal_eq_zero] at h1
    exact not_lt_of_ge h1 (div_pos (NNReal.coe_pos.mpr hpos) (zero_lt_one.trans_le (hp x y)))

/-- Adjacency in the weight graph of `weightedGraphPEnergy b p` equals $x \ne y \land b > 0$. -/
theorem weightGraph_weightedGraphPEnergy_adj (b : X → X → ℝ≥0) {p : ℝ} (hp : 1 ≤ p)
    (hsym : ∀ x y : X, weightedGraphPEnergy b p x y = weightedGraphPEnergy b p y x) (x y : X) :
    (weightGraph (weightedGraphPEnergy b p) hsym).Adj x y ↔ x ≠ y ∧ 0 < b x y := by
  have hsym' : ∀ u v : X, weightedGraphVarPEnergy b (fun _ _ ↦ p) u v =
      weightedGraphVarPEnergy b (fun _ _ ↦ p) v u := by
    simpa only [weightedGraphPEnergy_eq_var] using hsym
  rw [weightGraph_adj, weightedGraphPEnergy_eq_var,
    ← weightGraph_adj (w := weightedGraphVarPEnergy b (fun _ _ ↦ p)) hsym']
  exact weightGraph_weightedGraphVarPEnergy_adj b (fun _ _ ↦ p) (fun _ _ ↦ hp) hsym' x y

/-- Every admissible edge-potential family induces a grounded convex graph energy. -/
theorem isGroundedConvex_graphEnergy {w : X → X → ℝ → ℝ≥0∞} (hw : IsEdgeWeightFamily w) :
    Convex.IsGroundedConvex (graphEnergy w) := by
  rw [Convex.isGroundedConvex_iff]
  refine ⟨by simp [graphEnergy_apply, fun x y ↦ (hw.groundedConvex x y).map_zero],
    fun f g a b ha hb hab ↦ ?_⟩
  simp only [graphEnergy_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun p ↦ ?_
  rw [show a * f p.1 + b * g p.1 - (a * f p.2 + b * g p.2) =
      a • (f p.1 - f p.2) + b • (g p.1 - g p.2) by simp only [smul_eq_mul]; ring]
  exact (hw.groundedConvex p.1 p.2).convex_combo ha hb hab

/-- The graph energy $\mathcal{E}_w$ is even: $\mathcal{E}_w(-f) = \mathcal{E}_w(f)$. -/
theorem graphEnergy_even {w : X → X → ℝ → ℝ≥0∞} (hw : IsEdgeWeightFamily w) (f : X → ℝ) :
    graphEnergy w (-f) = graphEnergy w f := by
  simp only [graphEnergy_apply, Pi.neg_apply]
  exact tsum_congr fun p ↦ by rw [show -f p.1 - -f p.2 = -(f p.1 - f p.2) by ring, hw.even]

/-- The graph energy $\mathcal{E}_w$ vanishes on every constant function. -/
theorem graphEnergy_const_eq_zero {w : X → X → ℝ → ℝ≥0∞} (hw : IsEdgeWeightFamily w) (c : ℝ) :
    graphEnergy w (Function.const X c) = 0 := by
  simp [graphEnergy_apply, fun x y ↦ (hw.groundedConvex x y).map_zero]

/-- The graph energy $\mathcal{E}_w$ is pointwise lower semicontinuous. -/
theorem lowerSemicontinuous_graphEnergy {w : X → X → ℝ → ℝ≥0∞} (hw : IsEdgeWeightFamily w) :
    LowerSemicontinuous (graphEnergy w) := by
  rw [show graphEnergy w = fun f ↦ ∑' p : X × X, w p.1 p.2 (f p.1 - f p.2) from
    funext (graphEnergy_apply w)]
  exact lowerSemicontinuous_tsum_ennreal fun p ↦
    (hw.lowerSemicontinuous p.1 p.2).comp ((continuous_apply p.1).sub (continuous_apply p.2))

/-- Every normal contraction operates on the graph energy $\mathcal{E}_w$. -/
theorem operatesOn_graphEnergy_of_isNormalContraction {w : X → X → ℝ → ℝ≥0∞}
    (hw : IsEdgeWeightFamily w) {C : ℝ → ℝ} (hC : ProbabilityTheory.IsNormalContraction C) :
    Convex.OperatesOn (graphEnergy w) C := by
  rw [Convex.operatesOn_iff]; intro f g
  simp only [graphEnergy_apply, Pi.add_apply, Pi.sub_apply, Function.comp_apply]
  rw [← tsum_add, ← tsum_add]; refine tsum_le_tsum fun p ↦ ?_
  set df := f p.1 - f p.2; set dg := g p.1 - g p.2; set dcg := C (g p.1) - C (g p.2)
  have hlip : |dcg| ≤ |dg| := hC.abs_sub_le (g p.1) (g p.2)
  set lam : ℝ := if dg = 0 then 0 else dcg / dg
  have hlam_abs : |lam| ≤ 1 := by
    by_cases hdg : dg = 0
    · simp [lam, hdg]
    · simp only [lam, hdg, ↓reduceIte, abs_div]; exact (div_le_one (abs_pos.mpr hdg)).mpr hlip
  have hlam_mul : lam • dg = dcg := by
    simp only [smul_eq_mul]
    by_cases hdg : dg = 0
    · simp [lam, hdg, show dcg = 0 by simpa [hdg] using hlip]
    · simp only [lam, hdg, ↓reduceIte]; exact div_mul_cancel₀ dcg hdg
  rw [show f p.1 + C (g p.1) - (f p.2 + C (g p.2)) = df + lam • dg by rw [hlam_mul]; ring,
    show f p.1 - C (g p.1) - (f p.2 - C (g p.2)) = df - lam • dg by rw [hlam_mul]; ring,
    show f p.1 + g p.1 - (f p.2 + g p.2) = df + dg by ring,
    show f p.1 - g p.1 - (f p.2 - g p.2) = df - dg by ring]
  exact (hw.groundedConvex p.1 p.2).add_smul_add_sub_smul_le df dg hlam_abs

/-- A nonzero symmetric LSC grounded convex potential has finite conjugate at some $t > 0$. -/
theorem exists_pos_convexConjugate_lt_top_of_edgeWeight {ρ : ℝ → ℝ≥0∞}
    (hρ : Convex.IsGroundedConvex ρ) (heven : ∀ t : ℝ, ρ (-t) = ρ t)
    (hlsc : LowerSemicontinuous ρ) (hne : ρ ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ Convex.convexConjugate (LinearMap.mul ℝ ℝ) ρ t < ⊤ := by
  by_contra hall; push Not at hall
  have htop : ∀ t : ℝ, t ≠ 0 → Convex.convexConjugate (LinearMap.mul ℝ ℝ) ρ t = ⊤ := fun t ht ↦ by
    rcases lt_or_gt_of_ne ht with hneg | hpos
    · rw [← Convex.convexConjugate_neg_of_symm (LinearMap.mul ℝ ℝ) heven t]
      exact top_le_iff.mp (hall (-t) (neg_pos.mpr hneg))
    · exact top_le_iff.mp (hall t hpos)
  apply hne; funext s
  rw [← hρ.convexConjugate_convexConjugate_apply mul_linearMap_surjective hlsc s,
    Convex.convexConjugate_apply, Pi.zero_apply]
  refine le_antisymm (iSup_le fun t ↦ ?_) bot_le
  by_cases ht : t = 0 <;> simp [ht, htop]

/-- A graph energy $\mathcal{E}_w$ is a nonlinear resistance form iff $G_w$ is connected. -/
theorem isNonlinearResistanceForm_graphEnergy_iff [Nonempty X] {w : X → X → ℝ → ℝ≥0∞}
    (hw : IsEdgeWeightFamily w) :
    IsNonlinearResistanceForm (graphEnergy w) ↔ (weightGraph w hw.symm).Connected := by
  refine ⟨fun hRF ↦ connected_of_elementaryResistance_lt_top hRF.elementaryResistance_lt_top
      fun x α _ ↦ ?_, fun hconn ↦ ?_⟩
  · simp only [graphEnergy_apply]; refine tsum_eq_zero_iff.mpr fun p ↦ ?_
    by_cases hw0 : w p.1 p.2 = 0
    · simp [hw0]
    · have heqW : p.1 ∈ {z | (weightGraph w hw.symm).Reachable x z} ↔
          p.2 ∈ {z | (weightGraph w hw.symm).Reachable x z} := by
        by_cases hp : p.1 = p.2
        · simp [hp]
        · have hadj := (weightGraph_adj w hw.symm p.1 p.2).mpr ⟨hp, hw0⟩
          exact ⟨fun h1 ↦ h1.trans hadj.reachable, fun h2 ↦ h2.trans hadj.symm.reachable⟩
      rw [indicator_sub_eq_zero_of_iff α heqW, (hw.groundedConvex p.1 p.2).map_zero]
  · refine ⟨isGroundedConvex_graphEnergy hw, lowerSemicontinuous_graphEnergy hw, fun x y ↦ ?_,
      fun _ hC ↦ operatesOn_graphEnergy_of_isNormalContraction hw hC⟩
    obtain ⟨p⟩ := hconn x y
    refine elementaryResistance_lt_top_of_walk (fun u v hadj ↦ ?_) p
    obtain ⟨t, ht, hconj⟩ := exists_pos_convexConjugate_lt_top_of_edgeWeight
      (hw.groundedConvex u v) (hw.even u v) (hw.lowerSemicontinuous u v)
      ((weightGraph_adj w hw.symm u v).mp hadj).2
    set M := (Convex.convexConjugate (LinearMap.mul ℝ ℝ) (w u v) t).toReal + 1
    have hM0 : 0 ≤ M := by positivity
    refine ⟨M / t, div_nonneg hM0 ht.le, fun f hf ↦ ?_⟩
    have hwle : w u v (f u - f v) ≤ 1 :=
      (le_tsum (a := (u, v)) (f := fun q : X × X ↦ w q.1 q.2 (f q.1 - f q.2))).trans
        (by simpa [graphEnergy_apply] using hf)
    have hbound : ∀ s : ℝ, w u v s ≤ 1 → s ≤ M / t := fun s hs ↦ by
      have hyoung : ENNReal.ofReal (t * s) - w u v s ≤
          Convex.convexConjugate (LinearMap.mul ℝ ℝ) (w u v) t := by
        rw [Convex.convexConjugate_apply]
        exact le_iSup (fun r : ℝ ↦ ENNReal.ofReal (LinearMap.mul ℝ ℝ t r) - w u v r) s
      have hts : ENNReal.ofReal (t * s) ≤ ENNReal.ofReal M :=
        (tsub_le_iff_right.mp hyoung).trans <| (add_le_add_right hs _).trans_eq <| by
          rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_one,
            ENNReal.ofReal_toReal hconj.ne]
      exact (le_div_iff₀' ht).mpr <| (le_or_gt (t * s) 0).elim (fun h ↦ h.trans hM0) fun _ ↦
        (ENNReal.ofReal_le_ofReal_iff hM0).mp hts
    exact abs_le.mpr ⟨by linarith [hbound (-(f u - f v)) (by rwa [hw.even])],
      hbound (f u - f v) hwle⟩

private lemma graphEnergy_smul_indicator_le {w : X → X → ℝ → ℝ≥0∞} (hw : IsEdgeWeightFamily w)
    (z : X) (t : ℝ) :
    graphEnergy w (t • Set.indicator ({z} : Set X) (1 : X → ℝ)) ≤ 2 * ∑' y : X, w z y t := by
  classical
  simp only [graphEnergy_apply, Pi.smul_apply, smul_eq_mul, Set.indicator_apply,
    Set.mem_singleton_iff, Pi.one_apply]
  have hpoint (p : X × X) :
      w p.1 p.2 (t * (if p.1 = z then (1 : ℝ) else 0) - t * (if p.2 = z then (1 : ℝ) else 0)) ≤
        (if p.1 = z then w z p.2 t else 0) + (if p.2 = z then w z p.1 t else 0) := by
    by_cases h1 : p.1 = z <;> by_cases h2 : p.2 = z
    · simp [h1, h2, (hw.groundedConvex z z).map_zero]
    · simp [h1, h2]
    · simp [h1, h2, show w p.1 z (-t) = w z p.1 t by rw [hw.even, congr_fun (hw.symm p.1 z) t]]
    · simp [h1, h2, (hw.groundedConvex p.1 p.2).map_zero]
  refine (tsum_le_tsum hpoint).trans ?_
  rw [tsum_add, tsum_prod', tsum_prod',
    tsum_congr fun a ↦ show (∑' b : X, if a = z then w z b t else 0) =
      if a = z then ∑' b : X, w z b t else 0 by by_cases ha : a = z <;> simp [ha],
    tsum_ite_eq, tsum_congr fun _ ↦ tsum_ite_eq z _, two_mul]

/-- Under local summability of edge potentials, every vertex indicator lies in
$M(\mathcal{E}_w)$. -/
theorem indicator_mem_modularCone_graphEnergy {w : X → X → ℝ → ℝ≥0∞} (hw : IsEdgeWeightFamily w)
    (hsum : ∀ x : X, ∃ t : ℝ, 0 < t ∧ (∑' y : X, w x y t) < ⊤) (z : X) :
    Set.indicator ({z} : Set X) (1 : X → ℝ) ∈ Convex.modularCone (graphEnergy w) := by
  obtain ⟨t, ht, hlt⟩ := hsum z
  refine ((isGroundedConvex_graphEnergy hw).mem_modularCone_iff _).mpr ⟨t, ht, ?_⟩
  rw [Convex.mem_modularDomain_iff]
  exact (graphEnergy_smul_indicator_le hw z t).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hlt)

/-- Under local summability of edge potentials, every finitely supported function lies in
$M(\mathcal{E}_w)$. -/
theorem finsupp_mem_modularCone_graphEnergy {w : X → X → ℝ → ℝ≥0∞} (hw : IsEdgeWeightFamily w)
    (hsum : ∀ x : X, ∃ t : ℝ, 0 < t ∧ (∑' y : X, w x y t) < ⊤) (g : X →₀ ℝ) :
    (g : X → ℝ) ∈ Convex.modularCone (graphEnergy w) := by
  let M := (isGroundedConvex_graphEnergy hw).modularConeSubmodule (graphEnergy_even hw)
  rw [← (isGroundedConvex_graphEnergy hw).mem_modularConeSubmodule (graphEnergy_even hw),
    finsupp_eq_sum_indicator g]
  exact M.sum_mem fun x _ ↦ M.smul_mem (g x) <|
    ((isGroundedConvex_graphEnergy hw).mem_modularConeSubmodule (graphEnergy_even hw)).mpr
      (indicator_mem_modularCone_graphEnergy hw hsum x)

/-- Under local summability of edge potentials, $D(\mathcal{E}_w)$ separates points of $X$. -/
theorem separatesPoints_modularDomain_graphEnergy {w : X → X → ℝ → ℝ≥0∞}
    (hw : IsEdgeWeightFamily w) (hsum : ∀ x : X, ∃ t : ℝ, 0 < t ∧ (∑' y : X, w x y t) < ⊤) :
    ∀ ⦃x y : X⦄, x ≠ y → ∃ f ∈ Convex.modularDomain (graphEnergy w), f x ≠ f y := by
  intro x y hxy; obtain ⟨t, ht, hlt⟩ := hsum x
  refine ⟨t • Set.indicator ({x} : Set X) (1 : X → ℝ), ?_, ?_⟩
  · rw [Convex.mem_modularDomain_iff]
    exact (graphEnergy_smul_indicator_le hw x t).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hlt)
  · simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hxy.symm), ht.ne']

end GraphForms

/-! ### 3. Finite-Set Oscillation API and Hypergraph Forms (Section 5.2) -/

section HypergraphForms

variable {X : Type*}

private lemma finsetOscillation_of_not_nonempty {K : Finset X} (hK : ¬ K.Nonempty) (f : X → ℝ) :
    finsetOscillation K f = 0 := by
  rw [Finset.not_nonempty_iff_eq_empty.mp hK, finsetOscillation_empty]

/-- The oscillation $\max_{x \in K} f(x) - \min_{x \in K} f(x)$ is nonnegative. -/
theorem finsetOscillation_nonneg (K : Finset X) (f : X → ℝ) : 0 ≤ finsetOscillation K f := by
  by_cases hK : K.Nonempty
  · rw [finsetOscillation_of_nonempty hK]; obtain ⟨_, hx⟩ := hK
    exact sub_nonneg.mpr ((Finset.inf'_le f hx).trans (Finset.le_sup' f hx))
  · rw [finsetOscillation_of_not_nonempty hK]

/-- The oscillation of any constant function vanishes on every finite set. -/
@[simp, grind =]
theorem finsetOscillation_const (K : Finset X) (c : ℝ) :
    finsetOscillation K (Function.const X c) = 0 := by
  by_cases hK : K.Nonempty
  · rw [finsetOscillation_of_nonempty hK]
    have hsup : K.sup' hK (Function.const X c) = c := le_antisymm
      (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
      (let ⟨_, hx⟩ := hK; Finset.le_sup' (Function.const X c) hx)
    have hinf : K.inf' hK (Function.const X c) = c := le_antisymm
      (let ⟨_, hx⟩ := hK; Finset.inf'_le (Function.const X c) hx)
      (Finset.le_inf' _ _ fun _ _ ↦ le_rfl)
    rw [hsup, hinf, sub_self]
  · exact finsetOscillation_of_not_nonempty hK _

/-- The oscillation of the zero function vanishes on every finite set. -/
@[simp, grind =]
theorem finsetOscillation_zero (K : Finset X) : finsetOscillation K (0 : X → ℝ) = 0 :=
  finsetOscillation_const K 0

/-- Negation preserves finite-set oscillation: $\mathrm{osc}_K(-f) = \mathrm{osc}_K(f)$. -/
@[simp, grind =]
theorem finsetOscillation_neg (K : Finset X) (f : X → ℝ) :
    finsetOscillation K (-f) = finsetOscillation K f := by
  by_cases hK : K.Nonempty
  · rw [finsetOscillation_of_nonempty hK, finsetOscillation_of_nonempty hK]
    have hsup : K.sup' hK (-f) = -K.inf' hK f := le_antisymm
      (Finset.sup'_le _ _ fun _ hx ↦ neg_le_neg (Finset.inf'_le f hx))
      (neg_le.mpr (Finset.le_inf' _ _ fun _ hx ↦ neg_le.mp (Finset.le_sup' (-f) hx)))
    have hinf : K.inf' hK (-f) = -K.sup' hK f := le_antisymm
      (le_neg.mpr (Finset.sup'_le _ _ fun _ hx ↦ le_neg.mp (Finset.inf'_le (-f) hx)))
      (Finset.le_inf' _ _ fun _ hx ↦ neg_le_neg (Finset.le_sup' f hx))
    rw [hsup, hinf]; ring
  · rw [finsetOscillation_of_not_nonempty hK, finsetOscillation_of_not_nonempty hK]

/-- Subadditivity of finite-set oscillation. -/
theorem finsetOscillation_add_le (K : Finset X) (f g : X → ℝ) :
    finsetOscillation K (f + g) ≤ finsetOscillation K f + finsetOscillation K g := by
  by_cases hK : K.Nonempty
  · rw [finsetOscillation_of_nonempty hK, finsetOscillation_of_nonempty hK,
      finsetOscillation_of_nonempty hK]
    have hsup : K.sup' hK (f + g) ≤ K.sup' hK f + K.sup' hK g :=
      Finset.sup'_le _ _ fun _ hx ↦ add_le_add (Finset.le_sup' f hx) (Finset.le_sup' g hx)
    have hinf : K.inf' hK f + K.inf' hK g ≤ K.inf' hK (f + g) :=
      Finset.le_inf' _ _ fun _ hx ↦ add_le_add (Finset.inf'_le f hx) (Finset.inf'_le g hx)
    linarith
  · simp [finsetOscillation_of_not_nonempty hK]

private lemma finsetOscillation_smul_of_nonneg (K : Finset X) {c : ℝ} (hc : 0 ≤ c) (f : X → ℝ) :
    finsetOscillation K (c • f) = c * finsetOscillation K f := by
  by_cases hK : K.Nonempty
  · rw [finsetOscillation_of_nonempty hK, finsetOscillation_of_nonempty hK]
    obtain ⟨x, hx, hxmax⟩ := Finset.exists_mem_eq_sup' hK f
    obtain ⟨y, hy, hymin⟩ := Finset.exists_mem_eq_inf' hK f
    have hsup : K.sup' hK (c • f) = c * K.sup' hK f := le_antisymm
      (Finset.sup'_le _ _ fun _ hz ↦ mul_le_mul_of_nonneg_left (Finset.le_sup' f hz) hc)
      (by rw [hxmax]; exact Finset.le_sup' (c • f) hx)
    have hinf : K.inf' hK (c • f) = c * K.inf' hK f := le_antisymm
      (by rw [hymin]; exact Finset.inf'_le (c • f) hy)
      (Finset.le_inf' _ _ fun _ hz ↦ mul_le_mul_of_nonneg_left (Finset.inf'_le f hz) hc)
    rw [hsup, hinf, mul_sub]
  · simp [finsetOscillation_of_not_nonempty hK]

/-- Absolute $1$-homogeneity of finite-set oscillation. -/
theorem finsetOscillation_smul (K : Finset X) (c : ℝ) (f : X → ℝ) :
    finsetOscillation K (c • f) = |c| * finsetOscillation K f := by
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc, finsetOscillation_smul_of_nonneg K hc f]
  · rw [abs_of_nonpos hc, ← finsetOscillation_neg K (c • f), ← neg_smul,
      finsetOscillation_smul_of_nonneg K (neg_nonneg.mpr hc) f]

/-- Any two points $x, y \in K$ satisfy $|f(x) - f(y)| \le \mathrm{osc}_K(f)$. -/
theorem abs_sub_le_finsetOscillation {K : Finset X} {x y : X} (hx : x ∈ K) (hy : y ∈ K)
    (f : X → ℝ) : |f x - f y| ≤ finsetOscillation K f := by
  rw [finsetOscillation_of_nonempty ⟨x, hx⟩, abs_le]
  exact ⟨by linarith [Finset.le_sup' f hy, Finset.inf'_le f hx],
    by linarith [Finset.le_sup' f hx, Finset.inf'_le f hy]⟩

private lemma exists_mem_finsetOscillation_eq {K : Finset X} (hK : K.Nonempty) (f : X → ℝ) :
    ∃ x ∈ K, ∃ y ∈ K, finsetOscillation K f = f x - f y := by
  obtain ⟨x, hx, hxmax⟩ := Finset.exists_mem_eq_sup' hK f
  obtain ⟨y, hy, hymin⟩ := Finset.exists_mem_eq_inf' hK f
  exact ⟨x, hx, y, hy, by rw [finsetOscillation_of_nonempty hK, hxmax, hymin]⟩

private lemma continuous_finset_sup'_inf' (K : Finset X) (hK : K.Nonempty) :
    Continuous (fun f : X → ℝ ↦ K.sup' hK f) ∧ Continuous (fun f : X → ℝ ↦ K.inf' hK f) := by
  induction hK using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨by simpa using continuous_apply a, by simpa using continuous_apply a⟩
  | cons a s has hs ih =>
    refine ⟨?_, ?_⟩
    · rw [show (fun f : X → ℝ ↦ (Finset.cons a s has).sup' (Finset.cons_nonempty has) f) =
          fun f ↦ max (f a) (s.sup' hs f) from funext fun f ↦ Finset.sup'_cons hs f]
      exact (continuous_apply a).max ih.1
    · rw [show (fun f : X → ℝ ↦ (Finset.cons a s has).inf' (Finset.cons_nonempty has) f) =
          fun f ↦ min (f a) (s.inf' hs f) from funext fun f ↦ Finset.inf'_cons hs f]
      exact (continuous_apply a).min ih.2

/-- Pointwise continuity of finite-set oscillation $f \mapsto \mathrm{osc}_K(f)$. -/
theorem continuous_finsetOscillation (K : Finset X) : Continuous (finsetOscillation K) := by
  by_cases hK : K.Nonempty
  · rw [show finsetOscillation K = fun f ↦ K.sup' hK f - K.inf' hK f from
      funext (finsetOscillation_of_nonempty hK)]
    exact (continuous_finset_sup'_inf' K hK).1.sub (continuous_finset_sup'_inf' K hK).2
  · rw [show finsetOscillation K = fun _ ↦ (0 : ℝ) from
      funext (finsetOscillation_of_not_nonempty hK)]
    exact continuous_const

/-- Normal-contraction sum and maximum bounds for finite-set oscillation. -/
theorem finsetOscillation_add_contraction_bounds (K : Finset X) {C : ℝ → ℝ}
    (hC : ProbabilityTheory.IsNormalContraction C) (f g : X → ℝ) :
    finsetOscillation K (f + C ∘ g) + finsetOscillation K (f - C ∘ g) ≤
        finsetOscillation K (f + g) + finsetOscillation K (f - g) ∧
      max (finsetOscillation K (f + C ∘ g)) (finsetOscillation K (f - C ∘ g)) ≤
        max (finsetOscillation K (f + g)) (finsetOscillation K (f - g)) := by
  by_cases hK : K.Nonempty
  · have hpos {a b : X} (ha : a ∈ K) (hb : b ∈ K) :
        (f a + g a) - (f b + g b) ≤ finsetOscillation K (f + g) := by
      simpa [Pi.add_apply] using
        (le_abs_self _).trans (abs_sub_le_finsetOscillation ha hb (f + g))
    have hneg {a b : X} (ha : a ∈ K) (hb : b ∈ K) :
        (f a - g a) - (f b - g b) ≤ finsetOscillation K (f - g) := by
      simpa [Pi.sub_apply] using
        (le_abs_self _).trans (abs_sub_le_finsetOscillation ha hb (f - g))
    have hsingle {D : ℝ → ℝ} (hD : ProbabilityTheory.IsNormalContraction D) :
        finsetOscillation K (f + D ∘ g) ≤
          max (finsetOscillation K (f + g)) (finsetOscillation K (f - g)) := by
      obtain ⟨x, hx, y, hy, heq⟩ := exists_mem_finsetOscillation_eq hK (f + D ∘ g)
      rw [heq]; simp only [Pi.add_apply, Function.comp_apply]
      have hlip := (le_abs_self _).trans (hD.abs_sub_le (g x) (g y))
      rcases le_total (g y) (g x) with hgx | hgx
      · rw [abs_of_nonneg (sub_nonneg.mpr hgx)] at hlip
        exact (by linarith [hpos hx hy] :
          f x + D (g x) - (f y + D (g y)) ≤ finsetOscillation K (f + g)).trans (le_max_left _ _)
      · rw [abs_of_nonpos (sub_nonpos.mpr hgx)] at hlip
        exact (by linarith [hneg hx hy] :
          f x + D (g x) - (f y + D (g y)) ≤ finsetOscillation K (f - g)).trans (le_max_right _ _)
    refine ⟨?_, max_le (hsingle hC) ?_⟩
    · obtain ⟨x₁, hx₁, y₁, hy₁, heq₁⟩ := exists_mem_finsetOscillation_eq hK (f + C ∘ g)
      obtain ⟨x₂, hx₂, y₂, hy₂, heq₂⟩ := exists_mem_finsetOscillation_eq hK (f - C ∘ g)
      rw [heq₁, heq₂]; simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply]
      have hlipx := (le_abs_self _).trans (hC.abs_sub_le (g x₁) (g x₂))
      have hlipy := (le_abs_self _).trans (hC.abs_sub_le (g y₂) (g y₁))
      rcases le_total (g x₂) (g x₁) with hx | hx <;> rcases le_total (g y₁) (g y₂) with hy | hy
      · rw [abs_of_nonneg (sub_nonneg.mpr hx)] at hlipx
        rw [abs_of_nonneg (sub_nonneg.mpr hy)] at hlipy; linarith [hpos hx₁ hy₁, hneg hx₂ hy₂]
      · rw [abs_of_nonneg (sub_nonneg.mpr hx)] at hlipx
        rw [abs_of_nonpos (sub_nonpos.mpr hy)] at hlipy; linarith [hpos hx₁ hy₂, hneg hx₂ hy₁]
      · rw [abs_of_nonpos (sub_nonpos.mpr hx)] at hlipx
        rw [abs_of_nonneg (sub_nonneg.mpr hy)] at hlipy; linarith [hpos hx₂ hy₁, hneg hx₁ hy₂]
      · rw [abs_of_nonpos (sub_nonpos.mpr hx)] at hlipx
        rw [abs_of_nonpos (sub_nonpos.mpr hy)] at hlipy; linarith [hpos hx₂ hy₂, hneg hx₁ hy₁]
    · rw [show f - C ∘ g = f + (-C) ∘ g by ext x; simp [sub_eq_add_neg]]; exact hsingle hC.neg
  · simp [finsetOscillation_of_not_nonempty hK]

private lemma sq_add_sq_le_of_sum_and_max {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hsum : a + b ≤ c + d) (hmax : max a b ≤ max c d) :
    a ^ 2 + b ^ 2 ≤ c ^ 2 + d ^ 2 := by
  have hord {x y u v : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hu : 0 ≤ u) (huv : u ≤ v)
      (hs : x + y ≤ u + v) (hyv : y ≤ v) : x ^ 2 + y ^ 2 ≤ u ^ 2 + v ^ 2 := by
    rcases le_total x u with hxu | hux
    · nlinarith
    · nlinarith [mul_le_mul (by linarith : x - u ≤ v - y) (by linarith : x + u ≤ y + v)
        (by linarith : 0 ≤ x + u) (by linarith : 0 ≤ v - y)]
  rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd
  · rw [max_eq_right hab, max_eq_right hcd] at hmax
    exact hord ha hab hc hcd hsum hmax
  · rw [max_eq_right hab, max_eq_left hcd] at hmax
    linarith [hord ha hab hd hcd (by linarith) hmax]
  · rw [max_eq_left hab, max_eq_right hcd] at hmax
    linarith [hord hb hab hc hcd (by linarith) hmax]
  · rw [max_eq_left hab, max_eq_left hcd] at hmax
    linarith [hord hb hab hd hcd (by linarith) hmax]

/-- Every hypergraph form $\mathcal{E}_\mu$ is grounded convex. -/
theorem isGroundedConvex_hypergraphForm (μ : Finset X → ℝ≥0) :
    Convex.IsGroundedConvex (hypergraphForm μ) := by
  rw [Convex.isGroundedConvex_iff]
  refine ⟨by simp [hypergraphForm_apply], fun f g a b ha hb hab ↦ ?_⟩
  simp only [hypergraphForm_apply]
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun K ↦ ?_
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hosc : finsetOscillation K (a • f + b • g) ≤
      a * finsetOscillation K f + b * finsetOscillation K g :=
    (finsetOscillation_add_le K (a • f) (b • g)).trans_eq
      (by rw [finsetOscillation_smul_of_nonneg K ha f, finsetOscillation_smul_of_nonneg K hb g])
  have hsq : (finsetOscillation K (a • f + b • g)) ^ 2 ≤
      a * (finsetOscillation K f) ^ 2 + b * (finsetOscillation K g) ^ 2 := by
    have hnn : 0 ≤ a * b * (finsetOscillation K f - finsetOscillation K g) ^ 2 := by positivity
    nlinarith [finsetOscillation_nonneg K (a • f + b • g), finsetOscillation_nonneg K f,
      finsetOscillation_nonneg K g]
  nlinarith [mul_le_mul_of_nonneg_left hsq (μ K).coe_nonneg]

/-- Every hypergraph form $\mathcal{E}_\mu$ is even. -/
theorem hypergraphForm_even (μ : Finset X → ℝ≥0) (f : X → ℝ) :
    hypergraphForm μ (-f) = hypergraphForm μ f := by simp [hypergraphForm_apply]

/-- Every hypergraph form $\mathcal{E}_\mu$ is positively $2$-homogeneous. -/
theorem isPosHomogeneous_hypergraphForm (μ : Finset X → ℝ≥0) :
    Convex.IsPosHomogeneous 2 (hypergraphForm μ) := by
  rw [Convex.isPosHomogeneous_iff]; intro f c hc
  simp only [hypergraphForm_apply, Real.rpow_two]; rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun K ↦ ?_
  rw [finsetOscillation_smul_of_nonneg K hc f, mul_pow,
    show (μ K : ℝ) * (c ^ 2 * (finsetOscillation K f) ^ 2) =
      c ^ 2 * ((μ K : ℝ) * (finsetOscillation K f) ^ 2) by ring,
    ENNReal.ofReal_mul (sq_nonneg c)]

/-- Every hypergraph form $\mathcal{E}_\mu$ vanishes on constant functions. -/
theorem hypergraphForm_const_eq_zero (μ : Finset X → ℝ≥0) (c : ℝ) :
    hypergraphForm μ (Function.const X c) = 0 := by simp [hypergraphForm_apply]

/-- Every hypergraph form $\mathcal{E}_\mu$ is pointwise lower semicontinuous. -/
theorem lowerSemicontinuous_hypergraphForm (μ : Finset X → ℝ≥0) :
    LowerSemicontinuous (hypergraphForm μ) := by
  rw [show hypergraphForm μ = fun f ↦
      ∑' K : Finset X, ENNReal.ofReal ((μ K : ℝ) * (finsetOscillation K f) ^ 2) from
    funext (hypergraphForm_apply μ)]
  exact lowerSemicontinuous_tsum_ennreal fun K ↦
    (ENNReal.continuous_ofReal.comp
      (continuous_const.mul ((continuous_finsetOscillation K).pow 2))).lowerSemicontinuous

/-- Every normal contraction operates on every hypergraph form $\mathcal{E}_\mu$. -/
theorem operatesOn_hypergraphForm_of_isNormalContraction (μ : Finset X → ℝ≥0) {C : ℝ → ℝ}
    (hC : ProbabilityTheory.IsNormalContraction C) : Convex.OperatesOn (hypergraphForm μ) C := by
  rw [Convex.operatesOn_iff]; intro f g
  simp only [hypergraphForm_apply]; rw [← tsum_add, ← tsum_add]
  refine tsum_le_tsum fun K ↦ ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨hsum, hmax⟩ := finsetOscillation_add_contraction_bounds K hC f g
  have hsq := sq_add_sq_le_of_sum_and_max (finsetOscillation_nonneg K _)
    (finsetOscillation_nonneg K _) (finsetOscillation_nonneg K _)
    (finsetOscillation_nonneg K _) hsum hmax
  nlinarith [mul_le_mul_of_nonneg_left hsq (μ K).coe_nonneg]

/-- A hypergraph form $\mathcal{E}_\mu$ is a nonlinear resistance form iff
$G_\mu$ is connected. -/
theorem isNonlinearResistanceForm_hypergraphForm_iff [Nonempty X] (μ : Finset X → ℝ≥0) :
    IsNonlinearResistanceForm (hypergraphForm μ) ↔ (hypergraphSimpleGraph μ).Connected := by
  refine ⟨fun hRF ↦ connected_of_elementaryResistance_lt_top hRF.elementaryResistance_lt_top
      fun x α _ ↦ ?_, fun hconn ↦ ?_⟩
  · simp only [hypergraphForm_apply]; refine tsum_eq_zero_iff.mpr fun K ↦ ?_
    by_cases hμ0 : μ K = 0
    · simp [hμ0]
    · have hosc0 : finsetOscillation K
          ({z | (hypergraphSimpleGraph μ).Reachable x z}.indicator (fun _ ↦ α)) = 0 := by
        by_cases hK : K.Nonempty
        · obtain ⟨u, hu, v, hv, heq⟩ := exists_mem_finsetOscillation_eq hK _
          rw [heq]; refine indicator_sub_eq_zero_of_iff α ?_
          by_cases huv : u = v
          · simp [huv]
          · have hadj := (hypergraphSimpleGraph_adj μ u v).mpr
              ⟨huv, K, pos_iff_ne_zero.mpr hμ0, hu, hv⟩
            exact ⟨fun h1 ↦ h1.trans hadj.reachable, fun h2 ↦ h2.trans hadj.symm.reachable⟩
        · exact finsetOscillation_of_not_nonempty hK _
      simp [hosc0]
  · refine ⟨isGroundedConvex_hypergraphForm μ, lowerSemicontinuous_hypergraphForm μ, fun x y ↦ ?_,
      fun _ hC ↦ operatesOn_hypergraphForm_of_isNormalContraction μ hC⟩
    obtain ⟨p⟩ := hconn x y
    refine elementaryResistance_lt_top_of_walk (fun u v hadj ↦ ?_) p
    obtain ⟨_, K, hμpos, hu, hv⟩ := (hypergraphSimpleGraph_adj μ u v).mp hadj
    have hμr : (0 : ℝ) < (μ K : ℝ) := NNReal.coe_pos.mpr hμpos
    refine ⟨Real.sqrt (μ K : ℝ)⁻¹, Real.sqrt_nonneg _, fun f hf ↦ ?_⟩
    have hmul : (μ K : ℝ) * (finsetOscillation K f) ^ 2 ≤ 1 := ENNReal.ofReal_le_one.mp <|
      (le_tsum (a := K) (f := fun L : Finset X ↦
        ENNReal.ofReal ((μ L : ℝ) * (finsetOscillation L f) ^ 2))).trans
          (by simpa [hypergraphForm_apply] using hf)
    have hsq_osc : |f u - f v| ^ 2 ≤ (finsetOscillation K f) ^ 2 := by
      nlinarith [abs_sub_le_finsetOscillation hu hv f, abs_nonneg (f u - f v)]
    have hsq : |f u - f v| ^ 2 ≤ (μ K : ℝ)⁻¹ := by
      rw [← one_div, le_div_iff₀' hμr]
      exact (mul_le_mul_of_nonneg_left hsq_osc hμr.le).trans hmul
    exact (Real.le_sqrt (abs_nonneg _) (inv_nonneg.mpr hμr.le)).mpr hsq

private lemma hypergraphForm_indicator_le (μ : Finset X → ℝ≥0) (x : X) :
    hypergraphForm μ (Set.indicator ({x} : Set X) (1 : X → ℝ)) ≤
      ∑' K : {K : Finset X // x ∈ K}, (μ K.1 : ℝ≥0∞) := by
  classical
  simp only [hypergraphForm_apply]
  have hpoint (K : Finset X) :
      ENNReal.ofReal
          ((μ K : ℝ) * (finsetOscillation K (Set.indicator ({x} : Set X) (1 : X → ℝ))) ^ 2) ≤
        if x ∈ K then (μ K : ℝ≥0∞) else 0 := by
    by_cases hxK : x ∈ K
    · simp only [hxK, ↓reduceIte]
      have hosc : finsetOscillation K (Set.indicator ({x} : Set X) (1 : X → ℝ)) ≤ 1 := by
        rw [finsetOscillation_of_nonempty ⟨x, hxK⟩]
        have hsup : K.sup' ⟨x, hxK⟩ (Set.indicator ({x} : Set X) (1 : X → ℝ)) ≤ 1 :=
          Finset.sup'_le _ _ fun u _ ↦ by by_cases h : u = x <;> simp [h]
        have hinf : 0 ≤ K.inf' ⟨x, hxK⟩ (Set.indicator ({x} : Set X) (1 : X → ℝ)) :=
          Finset.le_inf' _ _ fun v _ ↦ by by_cases h : v = x <;> simp [h]
        linarith
      have hsq : (finsetOscillation K (Set.indicator ({x} : Set X) (1 : X → ℝ))) ^ 2 ≤ 1 := by
        nlinarith [finsetOscillation_nonneg K (Set.indicator ({x} : Set X) (1 : X → ℝ))]
      exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsq (μ K).coe_nonneg)).trans_eq
        (by simp)
    · simp only [hxK, ↓reduceIte]
      have hosc0 : finsetOscillation K (Set.indicator ({x} : Set X) (1 : X → ℝ)) = 0 := by
        by_cases hK : K.Nonempty
        · obtain ⟨u, hu, v, hv, heq⟩ := exists_mem_finsetOscillation_eq hK
            (Set.indicator ({x} : Set X) (1 : X → ℝ))
          have hux : u ≠ x := fun h ↦ hxK (h ▸ hu)
          have hvx : v ≠ x := fun h ↦ hxK (h ▸ hv)
          rw [heq, Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hux),
            Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hvx), sub_self]
        · exact finsetOscillation_of_not_nonempty hK _
      rw [hosc0]; simp
  refine (tsum_le_tsum hpoint).trans_eq ?_
  rw [show (fun K : Finset X ↦ if x ∈ K then (μ K : ℝ≥0∞) else 0) =
      Set.indicator {K : Finset X | x ∈ K} (fun K ↦ (μ K : ℝ≥0∞)) from
    funext fun K ↦ by simp [Set.indicator],
    ← tsum_subtype {K : Finset X | x ∈ K} (fun K ↦ (μ K : ℝ≥0∞))]
  rfl

/-- Under local hyperedge summability, $\mathcal{F}_c(X) \subseteq D(\mathcal{E}_\mu) =
M(\mathcal{E}_\mu)$ and $D(\mathcal{E}_\mu)$ separates points of $X$. -/
theorem finsupp_mem_modularDomain_hypergraphForm_and_separatesPoints (μ : Finset X → ℝ≥0)
    (hsum : ∀ x : X, (∑' K : {K : Finset X // x ∈ K}, (μ K.1 : ℝ≥0∞)) < ⊤) :
    (∀ g : X →₀ ℝ, (g : X → ℝ) ∈ Convex.modularDomain (hypergraphForm μ)) ∧
      Convex.modularDomain (hypergraphForm μ) = Convex.modularCone (hypergraphForm μ) ∧
      (∀ ⦃x y : X⦄, x ≠ y → ∃ f ∈ Convex.modularDomain (hypergraphForm μ), f x ≠ f y) := by
  have hconv := isGroundedConvex_hypergraphForm μ; have heven := hypergraphForm_even μ
  have hdom_eq :
      Convex.modularDomain (hypergraphForm μ) = Convex.modularCone (hypergraphForm μ) :=
    (modularCone_eq_modularDomain_of_isPosHomogeneous hconv
      (isPosHomogeneous_hypergraphForm μ)).symm
  have hind : ∀ x : X,
      Set.indicator ({x} : Set X) (1 : X → ℝ) ∈ Convex.modularDomain (hypergraphForm μ) := fun x ↦
    (Convex.mem_modularDomain_iff _ _).mpr ((hypergraphForm_indicator_le μ x).trans_lt (hsum x))
  refine ⟨fun g ↦ ?_, hdom_eq, fun x y hxy ↦ ?_⟩
  · let M := hconv.modularConeSubmodule heven
    rw [hdom_eq, ← hconv.mem_modularConeSubmodule heven, finsupp_eq_sum_indicator g]
    exact M.sum_mem fun x _ ↦ M.smul_mem (g x) <|
      (hconv.mem_modularConeSubmodule heven).mpr (hdom_eq ▸ hind x)
  · exact ⟨Set.indicator ({x} : Set X) (1 : X → ℝ), hind x, by
      simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hxy.symm)]⟩

/-- When $G_\mu$ is connected, $\mathcal{E}_\mu$ satisfies the $2$-seminorm axiom
$(\mathrm{RF1})_2$. -/
theorem pFormSeminorm_hypergraphForm {μ : Finset X → ℝ≥0}
    (hconn : (hypergraphSimpleGraph μ).Connected) : PFormSeminorm 2 (hypergraphForm μ) := by
  have hconv := isGroundedConvex_hypergraphForm μ; have heven := hypergraphForm_even μ
  have hhom := isPosHomogeneous_hypergraphForm μ
  have hdom_eq :
      Convex.modularDomain (hypergraphForm μ) = Convex.modularCone (hypergraphForm μ) :=
    (modularCone_eq_modularDomain_of_isPosHomogeneous hconv hhom).symm
  have hlux (f : X → ℝ) :
      Convex.luxemburgFunctional (hypergraphForm μ) f = hypergraphForm μ f ^ (1 / (2 : ℝ)) :=
    luxemburgFunctional_eq_rpow zero_lt_two hhom f
  refine ⟨Set.ext fun f ↦ ⟨fun hf0 ↦ ?_, fun hf ↦ ?_⟩, fun _ _ hf hg ↦ ?_, fun c _ hf ↦ ?_,
    fun f g hf hg ↦ ?_, fun c f _ ↦ ?_⟩
  · change hypergraphForm μ f = 0 at hf0
    rw [SetLike.mem_coe, mem_constSubmodule_iff]
    obtain ⟨x₀⟩ := hconn.nonempty
    refine ⟨f x₀, funext fun y ↦ ?_⟩
    obtain ⟨p⟩ := hconn x₀ y
    induction p with
    | nil => rfl
    | @cons u v _ hadj _ ih =>
      obtain ⟨_, K, hμpos, hu, hv⟩ := (hypergraphSimpleGraph_adj μ u v).mp hadj
      have hK0 : ENNReal.ofReal ((μ K : ℝ) * (finsetOscillation K f) ^ 2) = 0 :=
        le_antisymm ((le_tsum (a := K) (f := fun L : Finset X ↦
          ENNReal.ofReal ((μ L : ℝ) * (finsetOscillation L f) ^ 2))).trans
            (by simpa [hypergraphForm_apply] using hf0.le)) bot_le
      have hmul0 : (μ K : ℝ) * (finsetOscillation K f) ^ 2 = 0 :=
        le_antisymm (ENNReal.ofReal_eq_zero.mp hK0) (by positivity)
      have hosc0 : finsetOscillation K f = 0 := (mul_eq_zero.mp hmul0).elim
        (fun hμ0 ↦ absurd hμ0 (NNReal.coe_pos.mpr hμpos).ne') sq_eq_zero_iff.mp
      exact ih.trans (sub_eq_zero.mp (abs_nonpos_iff.mp
        (hosc0 ▸ abs_sub_le_finsetOscillation hu hv f))).symm
  · rw [SetLike.mem_coe, mem_constSubmodule_iff] at hf
    rcases hf with ⟨c, rfl⟩; exact hypergraphForm_const_eq_zero μ c
  · rw [hdom_eq, ← hconv.mem_modularConeSubmodule heven] at hf hg ⊢
    exact (hconv.modularConeSubmodule heven).add_mem hf hg
  · rw [hdom_eq, ← hconv.mem_modularConeSubmodule heven] at hf ⊢
    exact (hconv.modularConeSubmodule heven).smul_mem c hf
  · have hf' : hypergraphForm μ f ^ (1 / (2 : ℝ)) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg
      (by positivity) ((Convex.mem_modularDomain_iff_ne_top _ f).mp hf)
    have hg' : hypergraphForm μ g ^ (1 / (2 : ℝ)) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg
      (by positivity) ((Convex.mem_modularDomain_iff_ne_top _ g).mp hg)
    have htri := hconv.luxemburgFunctional_add_le f g
    rw [hlux, hlux, hlux] at htri
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf', hg'⟩) htri
    rwa [ENNReal.toReal_add hf' hg', ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
      ← ENNReal.toReal_rpow] at h1
  · have hsc := hconv.luxemburgFunctional_smul_of_symm heven c f
    rw [hlux, hlux] at hsc
    have h1 := congrArg ENNReal.toReal hsc
    rwa [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg c),
      ← ENNReal.toReal_rpow] at h1

end HypergraphForms

end Papers.arxiv_2507_03426
