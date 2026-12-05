module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Białożyt, "Medial Axis in
   Pseudo-Euclidean Spaces", arXiv:2502.06746, https://arxiv.org/abs/2502.06746. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06746.Defs
public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Basic
public import Mathlib.Analysis.Calculus.TangentCone.Defs

import Mathlib.Analysis.Calculus.TangentCone.Basic

/-!
# Normal Sets, Definability, Continuity of Closest Points, and Example 3.6

Formalizes Section 3 (`L111-196`) of Adam Białożyt, *Medial Axis in Pseudo-Euclidean Spaces*
(`arXiv:2502.06746v1`): `normalSet`, `strictNormalSet`, `pseudoNormalCone`, `IsDefinableSet`,
Proposition 3.2 (`properties_of_normalSet`), Proposition 3.3
(`closure_strictNormalSet_eq_normalSet`), Theorem 3.4 (`medialAxis_eq_*`), Theorem 3.5
(`continuity_of_closestPoints`, `closestPoint`, `closestPoints_eq_limsup_dense`), and Example 3.6
(`example1_pseudoLipschitz_curve`).

## Formalization Notes

- `main.tex:115`: prints $m(a) = \{a\}$ instead of $m(x) = \{a\}$ in $\mathcal{N}'(a)$.
- `main.tex:161`: missing parens around $\bigcup \mathcal{N}'(a) \cup W_X$.
- `main.tex:170`: tacitly assumes $X \ne \emptyset$ in Theorem 3.5.
- `main.tex:195`: on $V$, $Q(x(t) - (v, w, v)) = (t^2 / (1 + t^2) - w)^2$ can give
  $m(v, w, v) = \emptyset$ ($w = 1$) or $\rho(v, w, v) > 0$ ($w < 0$).
-/

public section

namespace Papers.arxiv_2502_06746

open Filter Set
open scoped BigOperators NNReal Topology

/-! ### Normal Sets, Pseudo-Normal Cones, and Definability (`L113-122`) -/

section NormalSetDefinitions

/-- Normal set $\mathcal{N}(a) = \{x \in \mathbb{R}_{(l,p)} \mid a \in m(x)\}$. -/
def normalSet {l p : ℕ} (X : Set (PseudoEuclid l p)) (a : PseudoEuclid l p) :
    Set (PseudoEuclid l p) := {x | a ∈ closestPoints X x}

lemma normalSet_def {l p : ℕ} (X : Set (PseudoEuclid l p)) (a : PseudoEuclid l p) :
    normalSet X a = {x | a ∈ closestPoints X x} := by rfl

@[simp] lemma mem_normalSet_iff {l p : ℕ} {X : Set (PseudoEuclid l p)}
    {a x : PseudoEuclid l p} : x ∈ normalSet X a ↔ a ∈ closestPoints X x := by exact Iff.rfl

lemma mem_normalSet_iff_pseudoDistSqEReal {l p : ℕ} {X : Set (PseudoEuclid l p)}
    {a x : PseudoEuclid l p} :
    x ∈ normalSet X a ↔ a ∈ X ∧ (pseudoQuad l p (x - a) : EReal) = pseudoDistSqEReal X x := by
  rw [mem_normalSet_iff, mem_closestPoints_iff_pseudoDistSqEReal, pseudoQuad_sub_comm]

lemma normalSet_eq_of_notMem {l p : ℕ} {X : Set (PseudoEuclid l p)}
    {a : PseudoEuclid l p} (ha : a ∉ X) : normalSet X a = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ hx ↦ ha (mem_closestPoints_iff.mp hx).1

/-- Strict normal set $\mathcal{N}'(a) = \{x \in \mathbb{R}_{(l,p)} \mid m(x) = \{a\}\}$.
Note: `main.tex:115` prints $m(a) = \{a\}$ instead of $m(x) = \{a\}$. -/
def strictNormalSet {l p : ℕ} (X : Set (PseudoEuclid l p)) (a : PseudoEuclid l p) :
    Set (PseudoEuclid l p) := {x | closestPoints X x = {a}}

lemma strictNormalSet_def {l p : ℕ} (X : Set (PseudoEuclid l p)) (a : PseudoEuclid l p) :
    strictNormalSet X a = {x | closestPoints X x = {a}} := by rfl

@[simp] lemma mem_strictNormalSet_iff {l p : ℕ} {X : Set (PseudoEuclid l p)}
    {a x : PseudoEuclid l p} :
    x ∈ strictNormalSet X a ↔ closestPoints X x = {a} := by exact Iff.rfl

lemma strictNormalSet_eq_of_notMem {l p : ℕ} {X : Set (PseudoEuclid l p)}
    {a : PseudoEuclid l p} (ha : a ∉ X) : strictNormalSet X a = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun x hx ↦
    ha (closestPoints_subset X x ((mem_strictNormalSet_iff.mp hx) ▸ mem_singleton a))

lemma mem_strictNormalSet_iff_lt {l p : ℕ} {X : Set (PseudoEuclid l p)}
    {a x : PseudoEuclid l p} (ha : a ∈ X) :
    x ∈ strictNormalSet X a ↔
      ∀ b ∈ X, b ≠ a → pseudoQuad l p (x - a) < pseudoQuad l p (x - b) := by
  rw [mem_strictNormalSet_iff]
  refine ⟨fun h b hb hba ↦ by_contra fun hle ↦ ?_, fun hlt ↦ ext fun b ↦ ?_⟩
  · have hq : pseudoQuad l p (b - x) ≤ pseudoQuad l p (a - x) := by
      rw [pseudoQuad_sub_comm l p b x, pseudoQuad_sub_comm l p a x]; exact not_lt.mp hle
    exact hba (mem_singleton_iff.mp (h ▸ mem_closestPoints_iff.mpr
      ⟨hb, fun q hqX ↦ hq.trans ((mem_closestPoints_iff.mp (h ▸ mem_singleton a)).2 q hqX)⟩))
  · rw [mem_closestPoints_iff, mem_singleton_iff]
    refine ⟨fun ⟨hb, hmin⟩ ↦ by_contra fun hba ↦ ?_, fun hba ↦ hba ▸ ⟨ha, fun q hq ↦ ?_⟩⟩
    · have := hlt b hb hba; have := hmin a ha
      rw [pseudoQuad_sub_comm l p b x, pseudoQuad_sub_comm l p a x] at this; linarith
    · by_cases hqb : q = a
      · exact hqb ▸ le_rfl
      · rw [pseudoQuad_sub_comm l p a x, pseudoQuad_sub_comm l p q x]; exact (hlt q hq hqb).le

/-- Pseudo-normal cone $\mathcal{N}_a X = \{w \in \mathbb{R}_{(l,p)} \mid
\forall v \in C_a X,\; \langle\langle w, v \rangle\rangle \le 0\}$ (`tangentConeAt ℝ≥0 X a`). -/
def pseudoNormalCone {l p : ℕ} (X : Set (PseudoEuclid l p)) (a : PseudoEuclid l p) :
    Set (PseudoEuclid l p) := {w | ∀ v ∈ tangentConeAt ℝ≥0 X a, pseudoInner l p w v ≤ 0}

lemma pseudoNormalCone_def {l p : ℕ} (X : Set (PseudoEuclid l p)) (a : PseudoEuclid l p) :
    pseudoNormalCone X a = {w | ∀ v ∈ tangentConeAt ℝ≥0 X a, pseudoInner l p w v ≤ 0} := by rfl

@[simp] lemma mem_pseudoNormalCone_iff {l p : ℕ} {X : Set (PseudoEuclid l p)}
    {a w : PseudoEuclid l p} :
    w ∈ pseudoNormalCone X a ↔ ∀ v ∈ tangentConeAt ℝ≥0 X a, pseudoInner l p w v ≤ 0 := by
  exact Iff.rfl

/-- A subset of `PseudoEuclid l p` is definable in `D` if its coordinate pullback is in `D`. -/
def IsDefinableSet (D : Real.OMinimalStructure) {l p : ℕ} (A : Set (PseudoEuclid l p)) : Prop :=
  D.IsDefinable ((EuclideanSpace.equiv (Fin (l + p)) ℝ).symm ⁻¹' A)

lemma isDefinableSet_def (D : Real.OMinimalStructure) {l p : ℕ} (A : Set (PseudoEuclid l p)) :
    IsDefinableSet D A = D.IsDefinable ((EuclideanSpace.equiv (Fin (l + p)) ℝ).symm ⁻¹' A) := by
  rfl

@[simp] lemma isDefinableSet_iff {D : Real.OMinimalStructure} {l p : ℕ}
    {A : Set (PseudoEuclid l p)} :
    IsDefinableSet D A ↔ D.IsDefinable ((EuclideanSpace.equiv (Fin (l + p)) ℝ).symm ⁻¹' A) := by
  exact Iff.rfl

end NormalSetDefinitions

/-! ### Proposition 3.2 and Proposition 3.3: Properties of Normal Sets (`L117-158`) -/

section NormalSetProperties

private lemma pseudoQuad_sub_le_iff_pseudoInner {l p : ℕ} (a b x : PseudoEuclid l p) :
    pseudoQuad l p (x - a) ≤ pseudoQuad l p (x - b) ↔
      2 * pseudoInner l p x (b - a) ≤ pseudoQuad l p b - pseudoQuad l p a := by
  rw [pseudoQuad_sub, pseudoQuad_sub, pseudoInner_sub_right]
  exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

private lemma pseudoQuad_sub_lt_iff_pseudoInner {l p : ℕ} (a b x : PseudoEuclid l p) :
    pseudoQuad l p (x - a) < pseudoQuad l p (x - b) ↔
      2 * pseudoInner l p x (b - a) < pseudoQuad l p b - pseudoQuad l p a := by
  rw [pseudoQuad_sub, pseudoQuad_sub, pseudoInner_sub_right]
  exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

private lemma pseudoQuad_lineMap_diff {l p : ℕ} (a b x : PseudoEuclid l p) (t : ℝ) :
    pseudoQuad l p (((1 - t) • a + t • x) - b) - pseudoQuad l p (((1 - t) • a + t • x) - a) =
      (1 - t) * pseudoQuad l p (a - b) +
        t * (pseudoQuad l p (x - b) - pseudoQuad l p (x - a)) := by
  rw [show ((1 - t) • a + t • x) - a = t • (x - a) by rw [sub_smul, one_smul, smul_sub]; abel,
    show ((1 - t) • a + t • x) - b = (a - b) + t • (x - a) by
      rw [sub_smul, one_smul, smul_sub]; abel, pseudoQuad_add, pseudoInner_smul_right]
  conv_rhs => rw [show x - b = (a - b) + (x - a) by abel, pseudoQuad_add]
  ring

private lemma isDefinable_forall_append {D : Real.OMinimalStructure} {n m : ℕ}
    {A : Set (Fin (n + m) → ℝ)} (hA : D.IsDefinable A) :
    D.IsDefinable {x : Fin n → ℝ | ∀ y : Fin m → ℝ, Fin.append x y ∈ A} :=
  (hA.compl.exists_append.compl).of_eq (by ext x; simp)

private noncomputable def pseudoQuadCenterPoly (l p : ℕ) (a' : Fin (l + p) → ℝ) :
    MvPolynomial (Fin ((l + p) + (l + p))) ℝ :=
  ∑ i : Fin (l + p), MvPolynomial.C (signatureSign l p i) *
    (MvPolynomial.X (Fin.castAdd (l + p) i) - MvPolynomial.C (a' i)) ^ 2

private noncomputable def pseudoQuadDiffPoly (l p : ℕ) :
    MvPolynomial (Fin ((l + p) + (l + p))) ℝ :=
  ∑ i : Fin (l + p), MvPolynomial.C (signatureSign l p i) *
    (MvPolynomial.X (Fin.castAdd (l + p) i) - MvPolynomial.X (Fin.natAdd (l + p) i)) ^ 2

private lemma eval_pseudoQuadCenterPoly {l p : ℕ} (a : PseudoEuclid l p) (x y : Fin (l + p) → ℝ) :
    MvPolynomial.eval (Fin.append x y)
        (pseudoQuadCenterPoly l p (EuclideanSpace.equiv (Fin (l + p)) ℝ a)) =
      pseudoQuad l p ((EuclideanSpace.equiv (Fin (l + p)) ℝ).symm x - a) := by
  rw [pseudoQuad_eq_sum]
  simp [pseudoQuadCenterPoly, Fin.append_left, PiLp.sub_apply]

private lemma eval_pseudoQuadDiffPoly {l p : ℕ} (x y : Fin (l + p) → ℝ) :
    MvPolynomial.eval (Fin.append x y) (pseudoQuadDiffPoly l p) =
      pseudoQuad l p ((EuclideanSpace.equiv (Fin (l + p)) ℝ).symm x -
        (EuclideanSpace.equiv (Fin (l + p)) ℝ).symm y) := by
  rw [pseudoQuad_eq_sum]
  simp only [pseudoQuadDiffPoly, map_sum, map_mul, MvPolynomial.eval_C, map_pow, map_sub,
    MvPolynomial.eval_X, Fin.append_left, Fin.append_right]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [PiLp.sub_apply]

private lemma isDefinableSet_forall_mem {D : Real.OMinimalStructure} {l p : ℕ}
    {X S : Set (PseudoEuclid l p)} (hXdef : IsDefinableSet D X)
    {A : Set (Fin ((l + p) + (l + p)) → ℝ)} (hA : D.IsDefinable A)
    (hS : ∀ x : Fin (l + p) → ℝ, (EuclideanSpace.equiv (Fin (l + p)) ℝ).symm x ∈ S ↔
      ∀ y : Fin (l + p) → ℝ,
        (EuclideanSpace.equiv (Fin (l + p)) ℝ).symm y ∈ X → Fin.append x y ∈ A) :
    IsDefinableSet D S := by
  have hAX : D.IsDefinable {z : Fin ((l + p) + (l + p)) → ℝ |
      z ∘ Fin.natAdd (l + p) ∈ (EuclideanSpace.equiv (Fin (l + p)) ℝ).symm ⁻¹' X} :=
    (isDefinableSet_iff.mp hXdef).preimage_coord (Fin.natAdd (l + p))
  refine isDefinableSet_iff.mpr ((isDefinable_forall_append (hAX.compl.union hA)).of_eq ?_)
  ext x
  simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage, hS x, Function.comp_def,
    Fin.append_right]
  exact ⟨fun h y hy ↦ (h y).resolve_left (not_not.mpr hy),
    fun h y ↦ or_iff_not_imp_left.mpr fun hy ↦ h y (not_not.mp hy)⟩

/-- Proposition 3.2(1): $a \in \mathcal{N}'(a)$ for $a \in X$ when $X$ is acausal. -/
theorem mem_strictNormalSet_of_isAcausal {l p : ℕ} {X : Set (PseudoEuclid l p)}
    (hX : IsAcausal X) {a : PseudoEuclid l p} (ha : a ∈ X) : a ∈ strictNormalSet X a :=
  mem_strictNormalSet_iff.mpr (closestPoints_eq_singleton_of_mem hX ha)

/-- Proposition 3.2(1): $\mathcal{N}'(a) \subseteq \mathcal{N}(a)$ for all $X, a$. -/
theorem strictNormalSet_subset_normalSet {l p : ℕ} (X : Set (PseudoEuclid l p))
    (a : PseudoEuclid l p) : strictNormalSet X a ⊆ normalSet X a := fun _ hx ↦
  mem_normalSet_iff.mpr ((mem_strictNormalSet_iff.mp hx) ▸ mem_singleton a)

/-- Corollary of Proposition 3.2(1): $a \in \mathcal{N}(a)$ for $a \in X$ with $X$ acausal. -/
theorem mem_normalSet_of_isAcausal {l p : ℕ} {X : Set (PseudoEuclid l p)}
    (hX : IsAcausal X) {a : PseudoEuclid l p} (ha : a ∈ X) : a ∈ normalSet X a :=
  strictNormalSet_subset_normalSet X a (mem_strictNormalSet_of_isAcausal hX ha)

/-- Proposition 3.2(2): $\mathcal{N}(a)$ is closed in the Euclidean topology. -/
theorem isClosed_normalSet {l p : ℕ} (X : Set (PseudoEuclid l p)) (a : PseudoEuclid l p) :
    IsClosed (normalSet X a) := by
  by_cases ha : a ∈ X
  · have hEq : normalSet X a =
        ⋂ b ∈ X, {x : PseudoEuclid l p | pseudoQuad l p (x - a) ≤ pseudoQuad l p (x - b)} := by
      ext x; simp only [mem_normalSet_iff, mem_closestPoints_iff, mem_iInter, mem_ofPred_eq, ha,
        true_and]
      exact forall₂_congr fun b _ ↦ by
        rw [pseudoQuad_sub_comm l p a x, pseudoQuad_sub_comm l p b x]
    exact hEq ▸ isClosed_biInter fun _ _ ↦ isClosed_le
      ((continuous_pseudoQuad l p).comp (continuous_id.sub continuous_const))
      ((continuous_pseudoQuad l p).comp (continuous_id.sub continuous_const))
  · exact normalSet_eq_of_notMem ha ▸ isClosed_empty

/-- Proposition 3.2(2): $\mathcal{N}(a)$ is convex. -/
theorem convex_normalSet {l p : ℕ} (X : Set (PseudoEuclid l p)) (a : PseudoEuclid l p) :
    Convex ℝ (normalSet X a) := by
  by_cases ha : a ∈ X
  · have hEq : normalSet X a = ⋂ b ∈ X, {x : PseudoEuclid l p |
        2 * pseudoInner l p x (b - a) ≤ pseudoQuad l p b - pseudoQuad l p a} := by
      ext x; simp only [mem_normalSet_iff, mem_closestPoints_iff, mem_iInter, mem_ofPred_eq, ha,
        true_and]
      exact forall₂_congr fun b _ ↦ by
        rw [pseudoQuad_sub_comm l p a x, pseudoQuad_sub_comm l p b x,
          pseudoQuad_sub_le_iff_pseudoInner]
    exact hEq ▸ convex_iInter fun _ ↦ convex_iInter fun _ ↦ convex_halfSpace_le
      { map_add := fun u v ↦ by simp only [pseudoInner_add_left]; ring
        map_smul := fun c u ↦ by simp only [pseudoInner_smul_left, smul_eq_mul]; ring } _
  · exact normalSet_eq_of_notMem ha ▸ convex_empty

/-- Proposition 3.2(2): $\mathcal{N}(a)$ is definable whenever $X$ is definable in `D`. -/
theorem isDefinableSet_normalSet {D : Real.OMinimalStructure} {l p : ℕ}
    {X : Set (PseudoEuclid l p)} (hXdef : IsDefinableSet D X) (a : PseudoEuclid l p) :
    IsDefinableSet D (normalSet X a) := by
  by_cases ha : a ∈ X
  · refine isDefinableSet_forall_mem hXdef (Real.OMinimalStructure.IsDefinable.poly_le D
      (pseudoQuadCenterPoly l p (EuclideanSpace.equiv (Fin (l + p)) ℝ a))
      (pseudoQuadDiffPoly l p)) fun x ↦ ?_
    simp only [mem_normalSet_iff, mem_closestPoints_iff, ha, true_and, mem_ofPred_eq,
      eval_pseudoQuadCenterPoly, eval_pseudoQuadDiffPoly]
    refine ⟨fun h y hy ↦ ?_, fun h q hq ↦ ?_⟩
    · rw [pseudoQuad_sub_comm l p _ a,
        pseudoQuad_sub_comm l p _ ((EuclideanSpace.equiv (Fin (l + p)) ℝ).symm y)]
      exact h _ hy
    · have hq' := h (EuclideanSpace.equiv (Fin (l + p)) ℝ q) (by simpa using hq)
      rw [pseudoQuad_sub_comm l p a _, pseudoQuad_sub_comm l p q _]; simpa using hq'
  · rw [normalSet_eq_of_notMem ha, isDefinableSet_iff, preimage_empty]
    exact .empty D _

/-- Proposition 3.2(3): $\mathcal{N}(a) - a \subseteq \mathcal{N}_a X$. -/
theorem normalSet_sub_subset_pseudoNormalCone {l p : ℕ} (X : Set (PseudoEuclid l p))
    (a : PseudoEuclid l p) : (fun x ↦ x - a) '' normalSet X a ⊆ pseudoNormalCone X a := by
  rintro _ ⟨x, hx, rfl⟩ v hv
  rw [mem_normalSet_iff, mem_closestPoints_iff] at hx
  obtain ⟨_, F, _, c, d, hd, hmem, hcd⟩ := exists_fun_of_mem_tangentConeAt hv
  have hcd' : Tendsto (fun n ↦ (c n : ℝ) • d n) F (𝓝 v) := hcd
  have hle : ∀ᶠ n in F, 2 * pseudoInner l p (x - a) ((c n : ℝ) • d n) ≤
      pseudoInner l p ((c n : ℝ) • d n) (d n) := hmem.mono fun n hn ↦ by
    have hq := hx.2 (a + d n) hn
    conv_lhs at hq => rw [show a - x = -(x - a) by abel, pseudoQuad_neg]
    conv_rhs at hq => rw [show a + d n - x = d n - (x - a) by abel, pseudoQuad_sub]
    rw [pseudoInner_comm l p (d n) (x - a)] at hq
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
      2 * pseudoInner l p (x - a) (d n) ≤ pseudoQuad l p (d n)) (c n).coe_nonneg
    rw [pseudoInner_smul_right, pseudoInner_smul_left, ← pseudoQuad_apply]; linarith
  have h1 := (((pseudoInnerCLM l p (x - a)).continuous.const_mul 2).tendsto v).comp hcd'
  have h0 := ((pseudoInnerCLM l p).isBoundedBilinearMap.continuous.tendsto (v, 0)).comp
    (hcd'.prodMk_nhds hd)
  simp only [Function.comp_def, pseudoInnerCLM_apply, pseudoInner_zero_right] at h1 h0
  linarith [le_of_tendsto_of_tendsto h1 h0 hle]

/-- Proposition 3.2(4a): If $x \in \mathcal{N}'(a)$ and $a \in X$ with $X$ acausal, then
$[a, x] \subseteq \mathcal{N}'(a)$. -/
theorem segment_subset_strictNormalSet {l p : ℕ} {X : Set (PseudoEuclid l p)}
    (hX : IsAcausal X) {a x : PseudoEuclid l p} (ha : a ∈ X) (hx : x ∈ strictNormalSet X a) :
    segment ℝ a x ⊆ strictNormalSet X a := by
  intro y hy; rw [segment_eq_image_lineMap] at hy; obtain ⟨t, ht, rfl⟩ := hy
  rw [mem_strictNormalSet_iff_lt ha] at hx ⊢; intro b hb hba
  have hpos1 := isAcausal_iff.mp hX ha hb hba.symm; have hpos2 := sub_pos.mpr (hx b hb hba)
  rw [AffineMap.lineMap_apply_module]
  rcases eq_or_lt_of_le ht.1 with rfl | htpos
  · linarith [pseudoQuad_lineMap_diff a b x 0]
  · linarith [pseudoQuad_lineMap_diff a b x t, mul_nonneg (sub_nonneg.mpr ht.2) hpos1.le,
      mul_pos htpos hpos2]

/-- Proposition 3.2(4b): If $x \in \mathcal{N}(a)$ and $a \in X$ with $X$ acausal, then
$(1 - t) a + t x \in \mathcal{N}'(a)$ for all $t \in [0, 1)$. -/
theorem Ico_segment_subset_strictNormalSet {l p : ℕ} {X : Set (PseudoEuclid l p)}
    (hX : IsAcausal X) {a x : PseudoEuclid l p} (ha : a ∈ X) (hx : x ∈ normalSet X a)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) : (1 - t) • a + t • x ∈ strictNormalSet X a := by
  rw [mem_normalSet_iff, mem_closestPoints_iff] at hx; rw [mem_strictNormalSet_iff_lt ha]
  intro b hb hba
  have hq := hx.2 b hb; rw [pseudoQuad_sub_comm l p a x, pseudoQuad_sub_comm l p b x] at hq
  linarith [pseudoQuad_lineMap_diff a b x t,
    mul_pos (sub_pos.mpr ht.2) (isAcausal_iff.mp hX ha hb hba.symm),
    mul_nonneg ht.1 (sub_nonneg.mpr hq)]

/-- General filter form of Proposition 3.2(5). -/
theorem mem_normalSet_of_tendsto' {l p : ℕ} {X : Set (PseudoEuclid l p)} {a y : PseudoEuclid l p}
    (ha : a ∈ X) {α : Type*} {F : Filter α} [F.NeBot] {b x : α → PseudoEuclid l p}
    (hb : Tendsto b F (𝓝 a)) (hx_mem : ∀ᶠ n in F, x n ∈ normalSet X (b n))
    (hx : Tendsto x F (𝓝 y)) : y ∈ normalSet X a :=
  (mem_normalSet_iff.trans mem_closestPoints_iff).mpr ⟨ha, fun q hq ↦ le_of_tendsto_of_tendsto
    (((continuous_pseudoQuad l p).tendsto _).comp (hb.sub hx))
    (((continuous_pseudoQuad l p).tendsto _).comp (tendsto_const_nhds.sub hx))
    (hx_mem.mono fun _ hn ↦ (mem_closestPoints_iff.mp (mem_normalSet_iff.mp hn)).2 q hq)⟩

/-- Sequential form of Proposition 3.2(5). -/
theorem mem_normalSet_of_tendsto {l p : ℕ} {X : Set (PseudoEuclid l p)} {a y : PseudoEuclid l p}
    (ha : a ∈ X) {b x : ℕ → PseudoEuclid l p} (hb : Tendsto b atTop (𝓝 a))
    (hx_mem : ∀ n, x n ∈ normalSet X (b n)) (hx : Tendsto x atTop (𝓝 y)) : y ∈ normalSet X a :=
  mem_normalSet_of_tendsto' ha hb (Eventually.of_forall hx_mem) hx

/-- Proposition 3.2(5): $\limsup_{X \ni b \to a} \mathcal{N}(b) \subseteq \mathcal{N}(a)$. -/
theorem limsup_normalSet_subset {l p : ℕ} {X : Set (PseudoEuclid l p)} {a : PseudoEuclid l p}
    (ha : a ∈ X) :
    {y | ∃ b x : ℕ → PseudoEuclid l p, (∀ n, b n ∈ X) ∧ Tendsto b atTop (𝓝 a) ∧
      (∀ n, x n ∈ normalSet X (b n)) ∧ Tendsto x atTop (𝓝 y)} ⊆ normalSet X a :=
  fun _ ⟨_, _, _, hb, hx_mem, hx⟩ ↦ mem_normalSet_of_tendsto ha hb hx_mem hx

/-- Proposition 3.2(6): $\mathcal{N}'(a)$ is convex. -/
theorem convex_strictNormalSet {l p : ℕ} (X : Set (PseudoEuclid l p)) (a : PseudoEuclid l p) :
    Convex ℝ (strictNormalSet X a) := by
  by_cases ha : a ∈ X
  · have hEq : strictNormalSet X a = ⋂ b ∈ {b ∈ X | b ≠ a}, {x : PseudoEuclid l p |
        2 * pseudoInner l p x (b - a) < pseudoQuad l p b - pseudoQuad l p a} := by
      ext x; simp only [mem_strictNormalSet_iff_lt ha, mem_iInter, mem_ofPred_eq, and_imp]
      exact forall₂_congr fun b _ ↦ forall_congr' fun _ ↦ pseudoQuad_sub_lt_iff_pseudoInner a b x
    exact hEq ▸ convex_iInter fun _ ↦ convex_iInter fun _ ↦ convex_halfSpace_lt
      { map_add := fun u v ↦ by simp only [pseudoInner_add_left]; ring
        map_smul := fun c u ↦ by simp only [pseudoInner_smul_left, smul_eq_mul]; ring } _
  · exact strictNormalSet_eq_of_notMem ha ▸ convex_empty

/-- Proposition 3.2(6): $\mathcal{N}'(a)$ is definable whenever $X$ is definable in `D`. -/
theorem isDefinableSet_strictNormalSet {D : Real.OMinimalStructure} {l p : ℕ}
    {X : Set (PseudoEuclid l p)} (hXdef : IsDefinableSet D X) (a : PseudoEuclid l p) :
    IsDefinableSet D (strictNormalSet X a) := by
  by_cases ha : a ∈ X
  · let R : MvPolynomial (Fin ((l + p) + (l + p))) ℝ := ∑ i : Fin (l + p),
      (MvPolynomial.X (Fin.natAdd (l + p) i) -
        MvPolynomial.C (EuclideanSpace.equiv (Fin (l + p)) ℝ a i)) ^ 2
    have hA : D.IsDefinable ({z | MvPolynomial.eval z R = 0} ∪ {z |
        MvPolynomial.eval z (pseudoQuadDiffPoly l p) ≤
          MvPolynomial.eval z (pseudoQuadCenterPoly l p (EuclideanSpace.equiv _ ℝ a))}ᶜ) :=
      (Real.OMinimalStructure.IsDefinable.poly_zero D R).union
        (Real.OMinimalStructure.IsDefinable.poly_le D _ _).compl
    have hevalR : ∀ x y : Fin (l + p) → ℝ, MvPolynomial.eval (Fin.append x y) R = 0 ↔
        (EuclideanSpace.equiv (Fin (l + p)) ℝ).symm y = a := fun x y ↦ by
      simp only [R, map_sum, map_pow, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
        Fin.append_right, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _),
        Finset.mem_univ, forall_true_left, sq_eq_zero_iff, sub_eq_zero]
      exact ⟨fun hi ↦ by ext i; exact hi i, fun hy i ↦ congrArg (fun v ↦ v i) hy⟩
    refine isDefinableSet_forall_mem hXdef hA fun x ↦ ?_
    simp only [mem_strictNormalSet_iff_lt ha, mem_union, mem_compl_iff, mem_ofPred_eq, not_le,
      hevalR, eval_pseudoQuadCenterPoly, eval_pseudoQuadDiffPoly]
    refine ⟨fun h y hy ↦ by
        by_cases hya : (EuclideanSpace.equiv (Fin (l + p)) ℝ).symm y = a <;>
          [exact Or.inl hya; exact Or.inr (h _ hy hya)],
      fun h b hb hba ↦ (h (EuclideanSpace.equiv (Fin (l + p)) ℝ b) (by simpa using hb)).elim
        (fun heq ↦ absurd (by simpa using heq) hba) (fun hlt ↦ by simpa using hlt)⟩
  · rw [strictNormalSet_eq_of_notMem ha, isDefinableSet_iff, preimage_empty]
    exact .empty D _

/-- Combined statement of Proposition 3.2. -/
theorem properties_of_normalSet {D : Real.OMinimalStructure} {l p : ℕ}
    {X : Set (PseudoEuclid l p)} (hX : IsAcausal X) (hXdef : IsDefinableSet D X)
    {a : PseudoEuclid l p} (ha : a ∈ X) :
    (a ∈ strictNormalSet X a ∧ strictNormalSet X a ⊆ normalSet X a) ∧
    (IsClosed (normalSet X a) ∧ Convex ℝ (normalSet X a) ∧ IsDefinableSet D (normalSet X a)) ∧
    ((fun x ↦ x - a) '' normalSet X a ⊆ pseudoNormalCone X a) ∧
    ((∀ x ∈ strictNormalSet X a, segment ℝ a x ⊆ strictNormalSet X a) ∧
      (∀ x ∈ normalSet X a, ∀ t ∈ Set.Ico (0 : ℝ) 1,
        (1 - t) • a + t • x ∈ strictNormalSet X a)) ∧
    ({y | ∃ b x : ℕ → PseudoEuclid l p, (∀ n, b n ∈ X) ∧ Tendsto b atTop (𝓝 a) ∧
      (∀ n, x n ∈ normalSet X (b n)) ∧ Tendsto x atTop (𝓝 y)} ⊆ normalSet X a) ∧
    (Convex ℝ (strictNormalSet X a) ∧ IsDefinableSet D (strictNormalSet X a)) :=
  ⟨⟨mem_strictNormalSet_of_isAcausal hX ha, strictNormalSet_subset_normalSet X a⟩,
    ⟨isClosed_normalSet X a, convex_normalSet X a, isDefinableSet_normalSet hXdef a⟩,
    normalSet_sub_subset_pseudoNormalCone X a,
    ⟨fun _ hx ↦ segment_subset_strictNormalSet hX ha hx,
      fun _ hx _ ht ↦ Ico_segment_subset_strictNormalSet hX ha hx ht⟩,
    limsup_normalSet_subset ha,
    ⟨convex_strictNormalSet X a, isDefinableSet_strictNormalSet hXdef a⟩⟩

private lemma exists_seq_Ico_tendsto {l p : ℕ} (u v : PseudoEuclid l p) (m : ℕ) :
    ∃ t : ℕ → ℝ, (∀ k, t k ∈ Set.Ico (0 : ℝ) 1) ∧
      Tendsto (fun k ↦ (1 - t k) • u + t k • v) atTop (𝓝 v) := by
  refine ⟨fun k ↦ 1 - 1 / ((k : ℝ) + m + 1), fun k ↦
    ⟨sub_nonneg.mpr (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
        (by positivity)), sub_lt_self 1 (one_div_pos.mpr (by positivity))⟩, ?_⟩
  have ht : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + m + 1)) atTop (𝓝 (1 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat m)).congr fun k ↦ by
        dsimp; push_cast; ring)
  simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub ht).smul
    (tendsto_const_nhds (x := u))).add (ht.smul (tendsto_const_nhds (x := v)))

/-- Proposition 3.3 (`L150-158`): For $a \in X$ with $X$ acausal,
$\overline{\mathcal{N}'(a)} = \mathcal{N}(a)$. -/
theorem closure_strictNormalSet_eq_normalSet {l p : ℕ} {X : Set (PseudoEuclid l p)}
    (hX : IsAcausal X) {a : PseudoEuclid l p} (ha : a ∈ X) :
    closure (strictNormalSet X a) = normalSet X a :=
  Subset.antisymm
    (closure_minimal (strictNormalSet_subset_normalSet X a) (isClosed_normalSet X a))
    fun x hx ↦ let ⟨_, ht_Ico, hy_lim⟩ := exists_seq_Ico_tendsto a x 0
      mem_closure_of_tendsto hy_lim
        (Eventually.of_forall fun n ↦ Ico_segment_subset_strictNormalSet hX ha hx (ht_Ico n))

end NormalSetProperties

/-! ### Theorem 3.4: Decompositions of the Medial Axis (`L160-165`) -/

section MedialAxisDecompositions

/-- Theorem 3.4(a): $M_X = \bigcup_{a \in X} (\mathcal{N}(a) \setminus \mathcal{N}'(a))$. -/
theorem medialAxis_eq_biUnion_sdiff {l p : ℕ} (X : Set (PseudoEuclid l p)) :
    medialAxis X = ⋃ a ∈ X, normalSet X a \ strictNormalSet X a := by
  ext x; simp only [mem_medialAxis_iff, Set.mem_iUnion₂, Set.mem_sdiff, mem_normalSet_iff,
    mem_strictNormalSet_iff]
  refine ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨a, closestPoints_subset X x ha, ha, fun h ↦
      hab (mem_singleton_iff.mp (h ▸ hb)).symm⟩, fun ⟨a, _, ha, hne⟩ ↦ ?_⟩
  obtain ⟨b, hb, hba⟩ := exists_of_ssubset
    (ssubset_of_subset_of_ne (singleton_subset_iff.mpr ha) (Ne.symm hne))
  exact ⟨a, ha, b, hb, fun hab ↦ hba (mem_singleton_iff.mpr hab.symm)⟩

/-- Theorem 3.4(b): $M_X = (\bigcup_{a \in X} \mathcal{N}(a)) \setminus
(\bigcup_{a \in X} \mathcal{N}'(a))$. -/
theorem medialAxis_eq_biUnion_sdiff_biUnion {l p : ℕ} (X : Set (PseudoEuclid l p)) :
    medialAxis X = (⋃ a ∈ X, normalSet X a) \ (⋃ a ∈ X, strictNormalSet X a) := by
  rw [medialAxis_eq_biUnion_sdiff]; ext x
  simp only [Set.mem_iUnion₂, Set.mem_sdiff, mem_normalSet_iff, mem_strictNormalSet_iff,
    not_exists]
  exact ⟨fun ⟨a, haX, ha, hne⟩ ↦ ⟨⟨a, haX, ha⟩, fun b _ hb ↦ by
      rw [hb, mem_singleton_iff] at ha; subst ha; exact hne hb⟩,
    fun ⟨⟨a, haX, ha⟩, hnot⟩ ↦ ⟨a, haX, ha, fun h ↦ hnot a haX h⟩⟩

/-- Theorem 3.4(c) (repaired grouping):
$M_X = ((\bigcup_{a \in X} \mathcal{N}'(a)) \cup W_X)^c$. -/
theorem medialAxis_eq_compl_biUnion_union_vacantAxis {l p : ℕ} (X : Set (PseudoEuclid l p)) :
    medialAxis X = ((⋃ a ∈ X, strictNormalSet X a) ∪ vacantAxis X)ᶜ := by
  ext x; simp only [mem_medialAxis_iff, mem_compl_iff, mem_union, Set.mem_iUnion₂,
    mem_strictNormalSet_iff, mem_vacantAxis_iff, not_or, not_exists]
  refine ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨fun c _ hc ↦ ?_, fun h0 ↦ by rw [h0] at ha; exact ha⟩,
    fun ⟨hnsing, hne⟩ ↦ ?_⟩
  · rw [hc, mem_singleton_iff] at ha hb; exact hab (ha.trans hb.symm)
  · obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr hne
    obtain ⟨b, hb, hba⟩ := exists_of_ssubset (ssubset_of_subset_of_ne
      (singleton_subset_iff.mpr ha) (Ne.symm (hnsing a (closestPoints_subset X x ha))))
    exact ⟨a, ha, b, hb, fun hab ↦ hba (mem_singleton_iff.mpr hab.symm)⟩

end MedialAxisDecompositions

/-! ### Theorem 3.5: Continuity and Upper-Semicontinuity of `m` (`L169-190`) -/

section ContinuityOfClosestPoints

private lemma tendsto_of_dist_lt_one_div {α : Type*} [PseudoMetricSpace α]
    {f g : ℕ → α} {a : α} (hg : Tendsto g atTop (𝓝 a))
    (hfg : ∀ n, dist (f n) (g n) < 1 / ((n : ℝ) + 1)) : Tendsto f atTop (𝓝 a) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
  refine (((Metric.tendsto_nhds.mp hg) (ε / 2) (half_pos hε)).and
    (eventually_ge_atTop N)).mono fun k ⟨_, hkN⟩ ↦ ?_
  have h2 := one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hkN 1 : (N : ℝ) + 1 ≤ k + 1)
  linarith [hfg k, dist_triangle (f k) (g k) a]

private lemma norm_le_leftNorm_add_rightNorm {l p : ℕ} (v : PseudoEuclid l p) :
    ‖v‖ ≤ leftNorm l p v + rightNorm l p v := by
  have hsq : ‖v‖ ^ 2 ≤ (leftNorm l p v + rightNorm l p v) ^ 2 := by
    rw [norm_sq_eq_leftNorm_sq_add_rightNorm_sq]
    nlinarith [leftNorm_nonneg l p v, rightNorm_nonneg l p v]
  nlinarith [norm_nonneg v, leftNorm_nonneg l p v, rightNorm_nonneg l p v]

/-- For an $L$-pseudo-Lipschitz set $X$, $\|x - y\| \le (1 + L)\|x - y\|_l$. -/
lemma norm_sub_le_one_add_mul_leftNorm {l p : ℕ} {L : ℝ} {X : Set (PseudoEuclid l p)}
    (hLip : IsPseudoLipschitz L X) {x y : PseudoEuclid l p} (hx : x ∈ X) (hy : y ∈ X) :
    ‖x - y‖ ≤ (1 + L) * leftNorm l p (x - y) := by
  linarith [norm_le_leftNorm_add_rightNorm (x - y), (isPseudoLipschitz_iff.mp hLip).2 hx hy]

/-- Uniform quadratic coercivity of $Q(x - a)$ on an $L$-pseudo-Lipschitz set for
$a \in \overline{B}(a_0, r)$. -/
theorem coercive_pseudoQuad_of_isPseudoLipschitz {l p : ℕ} {L : ℝ} {X : Set (PseudoEuclid l p)}
    (hLip : IsPseudoLipschitz L X) {b : PseudoEuclid l p} (hb : b ∈ X)
    (a₀ : PseudoEuclid l p) (r : ℝ) :
    ∀ ⦃a x : PseudoEuclid l p⦄, a ∈ Metric.closedBall a₀ r → x ∈ X →
      (1 - L ^ 2) * leftNorm l p (x - b) ^ 2 -
          2 * (1 + L) * (r + ‖a₀ - b‖) * leftNorm l p (x - b) -
          (r + ‖a₀ - b‖) ^ 2 ≤ pseudoQuad l p (x - a) := by
  intro a x ha hx
  have hL0 : 0 ≤ L := (isPseudoLipschitz_iff.mp hLip).1
  rw [show x - a = (x - b) - (a - b) by abel, pseudoQuad_sub]
  have hab : ‖a - b‖ ≤ r + ‖a₀ - b‖ := by
    have hdist : ‖a - a₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using ha
    simpa [sub_add_sub_cancel] using (norm_add_le (a - a₀) (a₀ - b)).trans (by linarith)
  have hmul := mul_le_mul (norm_sub_le_one_add_mul_leftNorm hLip hx hb) hab
    (norm_nonneg _) (mul_nonneg (by linarith) (leftNorm_nonneg l p _))
  linarith [hLip.quad_lower_bound hx hb,
    (le_abs_self _).trans (abs_pseudoInner_le_norm l p (x - b) (a - b)),
    neg_le_of_abs_le (abs_pseudoQuad_le_norm_sq l p (a - b)),
    pow_le_pow_left₀ (norm_nonneg _) hab 2]

/-- Uniform boundedness of sublevel sets $\{x \in X \mid Q(x - a) \le C\}$ for
$a \in \overline{B}(a_0, r)$. -/
lemma exists_bounded_sublevel_of_isPseudoLipschitz {l p : ℕ} {L : ℝ}
    {X : Set (PseudoEuclid l p)} (hLip : IsPseudoLipschitz L X) (hL : L < 1)
    {b : PseudoEuclid l p} (hb : b ∈ X) (a₀ : PseudoEuclid l p) (r C : ℝ) :
    ∃ R : ℝ, ∀ ⦃a x : PseudoEuclid l p⦄, a ∈ Metric.closedBall a₀ r → x ∈ X →
      pseudoQuad l p (x - a) ≤ C → ‖x‖ ≤ R := by
  have hL0 : 0 ≤ L := (isPseudoLipschitz_iff.mp hLip).1
  let c₁ := 1 - L ^ 2; let c₂ := 2 * (1 + L) * (r + ‖a₀ - b‖); let c₃ := (r + ‖a₀ - b‖) ^ 2 + C
  have hc₁ : 0 < c₁ := by dsimp [c₁]; nlinarith
  let T := max 1 ((c₂ + max c₃ 0) / c₁ + 1)
  refine ⟨(1 + L) * T + ‖b‖, fun a x ha hx hC ↦ ?_⟩
  have hquad : c₁ * leftNorm l p (x - b) ^ 2 - c₂ * leftNorm l p (x - b) ≤ c₃ := by
    have := coercive_pseudoQuad_of_isPseudoLipschitz hLip hb a₀ r ha hx
    dsimp [c₁, c₂, c₃]; linarith
  have ht_le : leftNorm l p (x - b) ≤ T := by
    by_contra hlt; have hT := not_le.mp hlt
    have h1 := lt_of_le_of_lt (le_max_left _ _) hT
    have h3 := (div_lt_iff₀ hc₁).mp (lt_sub_iff_add_lt.mpr (lt_of_le_of_lt (le_max_right _ _) hT))
    nlinarith [lt_mul_left (by linarith [le_max_right c₃ 0] :
      0 < c₁ * leftNorm l p (x - b) - c₂) h1, le_max_left c₃ 0]
  linarith [(norm_sub_le_one_add_mul_leftNorm hLip hx hb).trans
      (mul_le_mul_of_nonneg_left ht_le (by linarith)),
    show ‖x‖ ≤ ‖x - b‖ + ‖b‖ by simpa [sub_add_cancel] using norm_add_le (x - b) b]

/-- Every point admits a closest point in a nonempty closed $L$-pseudo-Lipschitz set ($L < 1$).
-/
theorem nonempty_closestPoints_of_isPseudoLipschitz {l p : ℕ} {L : ℝ}
    {X : Set (PseudoEuclid l p)} (hXc : IsClosed X) (hXne : X.Nonempty)
    (hLip : IsPseudoLipschitz L X) (hL : L < 1) (a : PseudoEuclid l p) :
    (closestPoints X a).Nonempty := by
  obtain ⟨b, hb⟩ := hXne
  let K : Set (PseudoEuclid l p) := {x ∈ X | pseudoQuad l p (x - a) ≤ pseudoQuad l p (b - a)}
  have hK_closed : IsClosed K := hXc.inter (isClosed_le
    ((continuous_pseudoQuad l p).comp (continuous_id.sub continuous_const)) continuous_const)
  obtain ⟨R, hR⟩ :=
    exists_bounded_sublevel_of_isPseudoLipschitz hLip hL hb a 0 (pseudoQuad l p (b - a))
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : PseudoEuclid l p) R).of_isClosed_subset hK_closed
      fun x ⟨hx, hq⟩ ↦ Metric.mem_closedBall.mpr
        ((dist_zero_right x).symm ▸ hR (Metric.mem_closedBall_self le_rfl) hx hq)
  obtain ⟨x₀, hx₀K, hx₀min⟩ := hK_compact.exists_isMinOn ⟨b, hb, le_rfl⟩
    ((continuous_pseudoQuad l p).comp (continuous_id.sub continuous_const)).continuousOn
  refine ⟨x₀, mem_closestPoints_iff.mpr ⟨hx₀K.1, fun q hq ↦ ?_⟩⟩
  by_cases hqK : q ∈ K <;>
    [exact hx₀min hqK; exact hx₀K.2.trans (not_le.mp fun hle ↦ hqK ⟨hq, hle⟩).le]

/-- Theorem 3.5(1): $W_X = \emptyset$ for nonempty closed $L$-pseudo-Lipschitz $X$ ($L < 1$). -/
theorem vacantAxis_eq_empty_of_isPseudoLipschitz {l p : ℕ} {L : ℝ}
    {X : Set (PseudoEuclid l p)} (hXc : IsClosed X) (hXne : X.Nonempty)
    (hLip : IsPseudoLipschitz L X) (hL : L < 1) : vacantAxis X = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun a ha ↦
    (nonempty_closestPoints_of_isPseudoLipschitz hXc hXne hLip hL a).ne_empty
      (mem_vacantAxis_iff.mp ha)

/-- Theorem 3.5(2): $m(a)$ is compact for every $a \in \mathbb{R}_{(l,p)}$. -/
theorem isCompact_closestPoints {l p : ℕ} {L : ℝ} {X : Set (PseudoEuclid l p)}
    (hXc : IsClosed X) (hXne : X.Nonempty) (hLip : IsPseudoLipschitz L X) (hL : L < 1)
    (a : PseudoEuclid l p) : IsCompact (closestPoints X a) := by
  obtain ⟨b, hb⟩ := hXne
  obtain ⟨R, hR⟩ :=
    exists_bounded_sublevel_of_isPseudoLipschitz hLip hL hb a 0 (pseudoQuad l p (b - a))
  have hclosed : IsClosed (closestPoints X a) := by
    have hEq : closestPoints X a = X ∩ ⋂ q ∈ X,
        {x : PseudoEuclid l p | pseudoQuad l p (x - a) ≤ pseudoQuad l p (q - a)} := by
      ext x; simp only [mem_closestPoints_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact hEq ▸ hXc.inter (isClosed_biInter fun _ _ ↦ isClosed_le
      ((continuous_pseudoQuad l p).comp (continuous_id.sub continuous_const)) continuous_const)
  exact (isCompact_closedBall (0 : PseudoEuclid l p) R).of_isClosed_subset hclosed fun x hx ↦
    Metric.mem_closedBall.mpr ((dist_zero_right x).symm ▸
      hR (Metric.mem_closedBall_self le_rfl) (mem_closestPoints_iff.mp hx).1
        ((mem_closestPoints_iff.mp hx).2 b hb))

/-- Theorem 3.5(3): $m$ is locally bounded. -/
theorem exists_nhds_ball_closestPoints {l p : ℕ} {L : ℝ} {X : Set (PseudoEuclid l p)}
    (hXne : X.Nonempty) (hLip : IsPseudoLipschitz L X) (hL : L < 1) (a₀ : PseudoEuclid l p) :
    ∃ U ∈ 𝓝 a₀, ∃ R : ℝ, ∀ a ∈ U, ∀ y ∈ closestPoints X a, ‖y‖ ≤ R := by
  obtain ⟨b, hb⟩ := hXne
  obtain ⟨R, hR⟩ :=
    exists_bounded_sublevel_of_isPseudoLipschitz hLip hL hb a₀ 1 ((1 + ‖b - a₀‖) ^ 2)
  refine ⟨Metric.closedBall a₀ 1, Metric.closedBall_mem_nhds a₀ zero_lt_one, R,
    fun a ha y hy ↦ ?_⟩
  rw [mem_closestPoints_iff] at hy
  have h2 : ‖b - a‖ ≤ 1 + ‖b - a₀‖ := by
    have : ‖a₀ - a‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_comm, dist_eq_norm] using ha
    simpa [sub_add_sub_cancel] using (norm_add_le (b - a₀) (a₀ - a)).trans (by linarith)
  exact hR ha hy.1 ((hy.2 b hb).trans (((le_abs_self _).trans
    (abs_pseudoQuad_le_norm_sq l p (b - a))).trans (pow_le_pow_left₀ (norm_nonneg _) h2 2)))

/-- General filter closed-graph property for `closestPoints`. -/
theorem mem_closestPoints_of_tendsto' {l p : ℕ} {X : Set (PseudoEuclid l p)}
    (hXc : IsClosed X) {a y : PseudoEuclid l p} {α : Type*} {F : Filter α} [F.NeBot]
    {u v : α → PseudoEuclid l p} (hu : Tendsto u F (𝓝 a))
    (hmem : ∀ᶠ n in F, v n ∈ closestPoints X (u n)) (hv : Tendsto v F (𝓝 y)) :
    y ∈ closestPoints X a :=
  mem_closestPoints_iff.mpr
    ⟨hXc.mem_of_tendsto hv (hmem.mono fun n hn ↦ closestPoints_subset X (u n) hn),
      fun q hq ↦ le_of_tendsto_of_tendsto
        (((continuous_pseudoQuad l p).tendsto _).comp (hv.sub hu))
        (((continuous_pseudoQuad l p).tendsto _).comp (tendsto_const_nhds.sub hu))
        (hmem.mono fun _ hn ↦ (mem_closestPoints_iff.mp hn).2 q hq)⟩

/-- Closed graph property of `closestPoints` along sequences. -/
theorem mem_closestPoints_of_tendsto {l p : ℕ} {X : Set (PseudoEuclid l p)}
    (hXc : IsClosed X) {a y : PseudoEuclid l p} {u v : ℕ → PseudoEuclid l p}
    (hu : Tendsto u atTop (𝓝 a)) (hmem : ∀ n, v n ∈ closestPoints X (u n))
    (hv : Tendsto v atTop (𝓝 y)) : y ∈ closestPoints X a :=
  mem_closestPoints_of_tendsto' hXc hu (Eventually.of_forall hmem) hv

/-- Topological upper-semicontinuity of `closestPoints`: for open $V \supseteq m(a)$,
$m(x) \subseteq V$ near $a$. -/
theorem eventually_closestPoints_subset_of_isOpen {l p : ℕ} {L : ℝ}
    {X : Set (PseudoEuclid l p)} (hXc : IsClosed X) (hXne : X.Nonempty)
    (hLip : IsPseudoLipschitz L X) (hL : L < 1) {a : PseudoEuclid l p}
    {V : Set (PseudoEuclid l p)} (hVo : IsOpen V) (hsub : closestPoints X a ⊆ V) :
    ∀ᶠ x in 𝓝 a, closestPoints X x ⊆ V := by
  by_contra hnot; obtain ⟨U₀, hU₀, R, hR⟩ := exists_nhds_ball_closestPoints hXne hLip hL a
  have hfreq : ∀ n : ℕ, ∃ x ∈ Metric.ball a (1 / ((n : ℝ) + 1)) ∩ U₀,
      ∃ y ∈ closestPoints X x, y ∉ V := fun n ↦ by
    by_contra hnone; push Not at hnone
    exact hnot (eventually_of_mem (inter_mem (Metric.ball_mem_nhds a (by positivity)) hU₀)
      fun x hx y hy ↦ hnone x hx y hy)
  choose u hu_mem v hv_mem hv_notV using hfreq
  have hu_lim := tendsto_of_dist_lt_one_div tendsto_const_nhds fun n ↦ (hu_mem n).1
  obtain ⟨y, _, φ, hφ_mono, hy_lim⟩ :=
    (isCompact_closedBall (0 : PseudoEuclid l p) R).tendsto_subseq fun n ↦
      Metric.mem_closedBall.mpr ((dist_zero_right (v n)).symm ▸
        hR (u n) (hu_mem n).2 (v n) (hv_mem n))
  have hy_mem := mem_closestPoints_of_tendsto hXc
    (hu_lim.comp hφ_mono.tendsto_atTop) (fun n ↦ hv_mem (φ n)) hy_lim
  obtain ⟨n, hn⟩ := (hy_lim.eventually (hVo.mem_nhds (hsub hy_mem))).exists
  exact hv_notV (φ n) hn

/-- Canonical single-valued closest-point selector $a \mapsto \varepsilon (y \in m(a))$. -/
noncomputable def closestPoint {l p : ℕ} (X : Set (PseudoEuclid l p))
    (a : PseudoEuclid l p) : PseudoEuclid l p :=
  Classical.epsilon (fun y ↦ y ∈ closestPoints X a)

lemma closestPoint_def {l p : ℕ} (X : Set (PseudoEuclid l p)) (a : PseudoEuclid l p) :
    closestPoint X a = Classical.epsilon (fun y ↦ y ∈ closestPoints X a) := by rfl

lemma closestPoint_mem {l p : ℕ} {X : Set (PseudoEuclid l p)} {a : PseudoEuclid l p}
    (hne : (closestPoints X a).Nonempty) : closestPoint X a ∈ closestPoints X a :=
  closestPoint_def X a ▸ Classical.epsilon_spec hne

lemma closestPoints_eq_singleton_closestPoint {l p : ℕ} {X : Set (PseudoEuclid l p)}
    {a : PseudoEuclid l p} (ha : a ∉ medialAxis X) (hne : (closestPoints X a).Nonempty) :
    closestPoints X a = {closestPoint X a} := by
  ext y; rw [mem_singleton_iff]
  exact ⟨fun hy ↦ by_contra fun hne_pt ↦
    ha (mem_medialAxis_iff.mpr ⟨y, hy, closestPoint X a, closestPoint_mem hne, hne_pt⟩),
    fun hy ↦ hy ▸ closestPoint_mem hne⟩

/-- Upper-semicontinuity of `closestPoints` at $a \notin M_X$. -/
theorem eventually_closestPoints_subset_of_notMem_medialAxis {l p : ℕ} {L : ℝ}
    {X : Set (PseudoEuclid l p)} (hXc : IsClosed X) (hXne : X.Nonempty)
    (hLip : IsPseudoLipschitz L X) (hL : L < 1) {a : PseudoEuclid l p}
    (ha : a ∉ medialAxis X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 a, closestPoints X x ⊆ Metric.ball (closestPoint X a) ε :=
  eventually_closestPoints_subset_of_isOpen hXc hXne hLip hL Metric.isOpen_ball (by
    rw [closestPoints_eq_singleton_closestPoint ha
      (nonempty_closestPoints_of_isPseudoLipschitz hXc hXne hLip hL a), singleton_subset_iff]
    exact Metric.mem_ball_self hε)

/-- Continuity of the canonical selector `closestPoint X` outside $M_X$. -/
theorem continuousAt_closestPoint_of_notMem_medialAxis {l p : ℕ} {L : ℝ}
    {X : Set (PseudoEuclid l p)} (hXc : IsClosed X) (hXne : X.Nonempty)
    (hLip : IsPseudoLipschitz L X) (hL : L < 1) {a : PseudoEuclid l p}
    (ha : a ∉ medialAxis X) : ContinuousAt (closestPoint X) a := by
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.mp
    (eventually_closestPoints_subset_of_notMem_medialAxis hXc hXne hLip hL ha hε)
  exact ⟨δ, hδ, fun x hx ↦ hsub hx
    (closestPoint_mem (nonempty_closestPoints_of_isPseudoLipschitz hXc hXne hLip hL x))⟩

/-- Theorem 3.5(4): For any dense $D \subseteq \mathbb{R}_{(l,p)}$ and any $a$,
$\limsup_{D \ni x \to a} m(x) = m(a)$. -/
theorem closestPoints_eq_limsup_dense {l p : ℕ} {L : ℝ} {X : Set (PseudoEuclid l p)}
    (hXc : IsClosed X) (hXne : X.Nonempty) (hLip : IsPseudoLipschitz L X) (hL : L < 1)
    {D : Set (PseudoEuclid l p)} (hD : Dense D) (a : PseudoEuclid l p) :
    closestPoints X a = {y | ∃ u v : ℕ → PseudoEuclid l p,
      (∀ n, u n ∈ D) ∧ Tendsto u atTop (𝓝 a) ∧
      (∀ n, v n ∈ closestPoints X (u n)) ∧ Tendsto v atTop (𝓝 y)} := by
  ext y
  refine ⟨fun hy ↦ ?_, fun ⟨_, _, _, hu, hv_mem, hv⟩ ↦
    mem_closestPoints_of_tendsto hXc hu hv_mem hv⟩
  obtain ⟨s, hs_Ico, hb_lim⟩ := exists_seq_Ico_tendsto y a 1
  have hstep : ∀ k : ℕ, ∃ u ∈ D, dist u ((1 - s k) • y + s k • a) < 1 / ((k : ℝ) + 1) ∧
      ∀ z ∈ closestPoints X u, dist z y < 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hkpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hbk := mem_strictNormalSet_iff.mp (Ico_segment_subset_strictNormalSet
      (hLip.isAcausal hL) (closestPoints_subset X a hy) (mem_normalSet_iff.mpr hy) (hs_Ico k))
    obtain ⟨δ, hδ, hU⟩ := Metric.eventually_nhds_iff.mp
      (eventually_closestPoints_subset_of_isOpen hXc hXne hLip hL Metric.isOpen_ball
        (by rw [hbk, singleton_subset_iff]; exact Metric.mem_ball_self hkpos))
    obtain ⟨u, hu_ball, huD⟩ := hD.inter_open_nonempty (Metric.ball ((1 - s k) • y + s k • a)
      (min δ (1 / ((k : ℝ) + 1)))) Metric.isOpen_ball ⟨_, Metric.mem_ball_self (lt_min hδ hkpos)⟩
    exact ⟨u, huD, (Metric.mem_ball.mp hu_ball).trans_le (min_le_right _ _), fun z hz ↦
      Metric.mem_ball.mp (hU ((Metric.mem_ball.mp hu_ball).trans_le (min_le_left _ _)) hz)⟩
  choose u huD hu_dist hv_dist using hstep
  choose v hv_mem using
    fun k ↦ nonempty_closestPoints_of_isPseudoLipschitz hXc hXne hLip hL (u k)
  exact ⟨u, v, huD, tendsto_of_dist_lt_one_div hb_lim hu_dist, hv_mem,
    tendsto_of_dist_lt_one_div tendsto_const_nhds fun k ↦ hv_dist k (v k) (hv_mem k)⟩

/-- Combined statement of Theorem 3.5. -/
theorem continuity_of_closestPoints {l p : ℕ} {L : ℝ} {X : Set (PseudoEuclid l p)}
    (hXc : IsClosed X) (hXne : X.Nonempty) (hLip : IsPseudoLipschitz L X) (hL : L < 1) :
    vacantAxis X = ∅ ∧ (∀ a, IsCompact (closestPoints X a)) ∧
    (∀ a₀, ∃ U ∈ 𝓝 a₀, ∃ R : ℝ, ∀ a ∈ U, ∀ y ∈ closestPoints X a, ‖y‖ ≤ R) ∧
    (∀ D : Set (PseudoEuclid l p), Dense D → ∀ a, closestPoints X a =
      {y | ∃ u v : ℕ → PseudoEuclid l p, (∀ n, u n ∈ D) ∧ Tendsto u atTop (𝓝 a) ∧
        (∀ n, v n ∈ closestPoints X (u n)) ∧ Tendsto v atTop (𝓝 y)}) :=
  ⟨vacantAxis_eq_empty_of_isPseudoLipschitz hXc hXne hLip hL,
    isCompact_closestPoints hXc hXne hLip hL, exists_nhds_ball_closestPoints hXne hLip hL,
    fun _ hD a ↦ closestPoints_eq_limsup_dense hXc hXne hLip hL hD a⟩

end ContinuityOfClosestPoints

/-! ### Example 3.6: Optimality of `L < 1` (`L194-196`) -/

section OptimalityExample

/-- Example 3.6 (`main.tex:194-196`): The curve $X = \{(t, t^2/(1 + t^2), t) \in
\mathbb{R}_{(2,1)} \mid t \in \mathbb{R}\}$ is closed and $1$-pseudo-Lipschitz, yet off
$V = \{x \mid x_0 = x_2\}$ the squared distance infimum is $-\infty$ (`⊥`) and $m(a) = \emptyset$.
-/
theorem example1_pseudoLipschitz_curve :
    let X : Set (PseudoEuclid 2 1) := {x | x 1 = x 0 ^ 2 / (1 + x 0 ^ 2) ∧ x 2 = x 0}
    let V : Set (PseudoEuclid 2 1) := {x | x 0 = x 2}
    IsClosed X ∧ IsPseudoLipschitz 1 X ∧
      ∀ a ∉ V, pseudoDistSqEReal X a = ⊥ ∧ closestPoints X a = ∅ := by
  intro X V; refine ⟨?_, ?_, fun a haV ↦ ?_⟩
  · have hcont : ∀ i : Fin 3, Continuous (fun x : PseudoEuclid 2 1 ↦ x i) :=
      fun i ↦ (EuclideanSpace.proj i).continuous
    exact (isClosed_eq (hcont 1) (((hcont 0).pow 2).div (((hcont 0).pow 2).const_add 1) fun _ ↦
      ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)))).inter
      (isClosed_eq (hcont 2) (hcont 0))
  · refine isPseudoLipschitz_iff.mpr ⟨zero_le_one, fun x y hx hy ↦ ?_⟩
    have hsq : rightNorm 2 1 (x - y) ^ 2 ≤ leftNorm 2 1 (x - y) ^ 2 := by
      rw [rightNorm_sq, leftNorm_sq]; simp only [Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue]
      rw [show (x - y) (Fin.natAdd 2 0) = (x - y) (Fin.castAdd 1 0) by
        simp [PiLp.sub_apply, hx.2, hy.2]]
      nlinarith [sq_nonneg ((x - y) (Fin.castAdd 1 1))]
    nlinarith [rightNorm_nonneg 2 1 (x - y), leftNorm_nonneg 2 1 (x - y)]
  · have hne : a 2 - a 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm (by simpa [V] using haV))
    have hbot : pseudoDistSqEReal X a = ⊥ := by
      have hle : ∀ M : ℝ, pseudoDistSqEReal X a ≤ (M : EReal) := fun M ↦ by
        let K := a 0 ^ 2 - a 2 ^ 2 + (1 + |a 1|) ^ 2
        let t := (M - 1 - K) / (2 * (a 2 - a 0))
        let x : PseudoEuclid 2 1 :=
          (EuclideanSpace.equiv (Fin 3) ℝ).symm ![t, t ^ 2 / (1 + t ^ 2), t]
        have hQ : pseudoQuad 2 1 (x - a) =
            (t - a 0) ^ 2 + (t ^ 2 / (1 + t ^ 2) - a 1) ^ 2 - (t - a 2) ^ 2 := by
          rw [pseudoQuad_eq_leftNorm_sq_sub_rightNorm_sq, leftNorm_sq, rightNorm_sq]
          simp only [Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, PiLp.sub_apply]; rfl
        have hmid : (t ^ 2 / (1 + t ^ 2) - a 1) ^ 2 ≤ (1 + |a 1|) ^ 2 := by
          have hdiv : t ^ 2 / (1 + t ^ 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
            ((abs_sub (t ^ 2 / (1 + t ^ 2)) (a 1)).trans (by
              rw [abs_of_nonneg (by positivity)]; linarith)) 2
        have hc : 2 * (a 2 - a 0) * t = M - 1 - K := by
          dsimp [t]; have := mul_ne_zero two_ne_zero hne; field_simp
        exact (pseudoDistSqEReal_le_of_mem (⟨rfl, rfl⟩ : x ∈ X)).trans
          (EReal.coe_le_coe_iff.mpr (by dsimp [K] at hc; linarith))
      cases hval : pseudoDistSqEReal X a with
      | bot => rfl
      | top => exact absurd (hval ▸ hle 0) (not_le_of_gt (EReal.coe_lt_top 0))
      | coe r => exact absurd (EReal.coe_le_coe_iff.mp (hval ▸ hle (r - 1))) (by linarith)
    exact ⟨hbot, eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
      rw [mem_closestPoints_iff_pseudoDistSqEReal, hbot] at hy; exact EReal.coe_ne_bot _ hy.2⟩

end OptimalityExample

end Papers.arxiv_2502_06746
