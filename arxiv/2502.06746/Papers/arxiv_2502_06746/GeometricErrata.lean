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

public import Papers.arxiv_2502_06746.CentralSet
public import Papers.arxiv_2502_06746.RegularityAndNash

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Geometric Errata: Central Set Containment and Hypersurface Homeomorphism

Formalizes counterexamples establishing the sharpness and necessary repairs of Theorems 4.1 and
6.3 in Adam Białożyt, *Medial Axis in Pseudo-Euclidean Spaces* (`arXiv:2502.06746v1`,
`main.tex`), proved under standard Lean axioms:

1. **Erratum 5 (`main.tex:279-282`, Theorem 4.1)**:
   - `erratum_centralSet_without_acausality`: without acausality ($L = 1$), the two-point set
     $X = \{(0, 0), (1, 1)\} \subset \mathbb{R}_{(1,1)}$ is closed, nonempty, and
     $1$-pseudo-Lipschitz with $(0, 0) \in M_X$, yet $C_X = \emptyset$.
   - `erratum_centralSet_L_eq_one`: even for a closed, nonempty, definable, acausal,
     $1$-pseudo-Lipschitz curve
     $X = \{(t, \sqrt{t^2 + (1 + t^2)^{-1}}) \mid t \in \mathbb{R}\} \subset \mathbb{R}_{(1,1)}$,
     $0 \in C_X$ holds while $0 \notin \overline{M_X}$, showing $L < 1$ is essential for
     $C_X \subseteq \overline{M_X}$.
2. **Erratum 6 (`main.tex:381-386`, Theorem 6.3)**:
   - `erratum_hypersurface_not_in_closure_medialAxis`: in $\mathbb{R}_{(2,0)}$ ($L = 0 < 1$), a
     $C^1$ hypersurface graph `x 1 = dipFn (x 0)` with accumulating symmetric dips around
     $(1/4)^{k+1}$ satisfies $a = (0, 1) \in \overline{M_X} \setminus M_X$,
     $m(a) = \{0\} \subset Reg_1^1 X$, and transversality to $\Gamma = \{x_1 = 1\}$, yet every
     ball around $a$ meets $M_X$, $m$ is discontinuous at $(c_k, 1)$ with non-open image in $X$
     and $Reg_1^1 X$, and no homeomorphism $S \simeq_t m(S)$ exists.
   - `erratum_hypersurface_L_eq_one`: at $L = 1$ in $\mathbb{R}_{(1,1)}$, the acausal
     $1$-pseudo-Lipschitz curve $X = \{(t, \sqrt{t^2 + (1 + t^2)^{-1}})\}$ with
     $a = (0, 0) \notin \overline{M_X}$, $m(a) = (0, 1) \in Reg_1^1 X$, and $\Gamma = \{x_1 = 0\}$
     has $m(x) = \emptyset$ on $S \setminus \{0\}$, so `closestPoint X` is non-injective on $S$,
     its image is finite and non-open in $X$ and $Reg_1^1 X$, and no homeomorphism
     $S \simeq_t m(S)$ exists.
-/

public section

namespace Papers.arxiv_2502_06746

open Filter Manifold Metric Set Topology
open scoped BigOperators ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

/-! ### Private Coordinate, Calculus, and Submanifold Helpers -/

section Helpers

private lemma pseudoQuad_11_sub (x y : PseudoEuclid 1 1) :
    pseudoQuad 1 1 (x - y) = (x 0 - y 0) ^ 2 - (x 1 - y 1) ^ 2 := by
  rw [pseudoQuad_eq_leftNorm_sq_sub_rightNorm_sq, leftNorm_sq, rightNorm_sq]
  simp [PiLp.sub_apply]

private lemma pseudoQuad_20_sub (x y : PseudoEuclid 2 0) :
    pseudoQuad 2 0 (x - y) = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [pseudoQuad_eq_leftNorm_sq_sub_rightNorm_sq, leftNorm_sq, rightNorm_sq]
  simp [Fin.sum_univ_two, PiLp.sub_apply]

private lemma coord_abs_sub_lt_of_mem_ball {l p : ℕ} {a b : PseudoEuclid l p} {r : ℝ}
    (h : a ∈ Metric.ball b r) (i : Fin (l + p)) : |a i - b i| < r := by
  have h1 : |a i - b i| ≤ ‖a - b‖ := by
    simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (a - b) i
  exact h1.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using h)

private lemma atMost_one_minOn_of_strictConvexOn {s : Set ℝ} {g : ℝ → ℝ}
    (hconv : StrictConvexOn ℝ s g) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s)
    (hxmin : IsMinOn g s x) (hymin : IsMinOn g s y) : x = y := by
  by_contra hne
  have h1 : (0 : ℝ) < 1 / 2 := by norm_num
  have h2 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hmid_lt := hconv.2 hx hy hne h1 h1 h2
  have hle := hxmin (hconv.1 hx hy h1.le h1.le h2)
  change g x ≤ g ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) at hle
  have hxy : g x = g y := le_antisymm (hxmin hy) (hymin hx)
  simp only [smul_eq_mul] at hmid_lt hle
  linarith

private lemma isEmbeddedSubmanifold_graph_one {l p : ℕ} (hlp : l + p = 2)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    let i₀ : Fin (l + p) := ⟨0, by omega⟩
    let i₁ : Fin (l + p) := ⟨1, by omega⟩
    IsEmbeddedSubmanifold 𝓘(ℝ, PseudoEuclid l p) 1 1
      {x : PseudoEuclid l p | x i₁ = f (x i₀)} := by
  intro i₀ i₁
  let φ : PseudoEuclid l p → ℝ := fun x ↦ x i₁ - f (x i₀)
  have hφ_pre : {x : PseudoEuclid l p | x i₁ = f (x i₀)} = φ ⁻¹' {0} := by
    ext x; simp [φ, sub_eq_zero]
  have hφ_md : ContMDiff 𝓘(ℝ, PseudoEuclid l p) 𝓘(ℝ) 1 φ :=
    contMDiff_iff_contDiff.mpr
      ((EuclideanSpace.proj i₁).contDiff.sub (hf.comp (EuclideanSpace.proj i₀).contDiff))
  let e₁ : PseudoEuclid l p :=
    (EuclideanSpace.equiv (Fin (l + p)) ℝ).symm (fun j ↦ if j = i₁ then 1 else 0)
  have hi_ne : i₀ ≠ i₁ := Fin.ne_of_val_ne Nat.zero_ne_one
  have he₁_0 : e₁ i₀ = 0 := by change (if i₀ = i₁ then (1 : ℝ) else 0) = 0; simp [hi_ne]
  have he₁_1 : e₁ i₁ = 1 := by change (if i₁ = i₁ then (1 : ℝ) else 0) = 1; simp
  have hf_diff : ∀ t : ℝ, DifferentiableAt ℝ f t :=
    fun t ↦ (hf.differentiable (by decide)).differentiableAt
  have hφ_deriv : ∀ x : PseudoEuclid l p,
      HasFDerivAt φ ((EuclideanSpace.proj i₁ : PseudoEuclid l p →L[ℝ] ℝ) -
        deriv f (x i₀) • (EuclideanSpace.proj i₀ : PseudoEuclid l p →L[ℝ] ℝ)) x := fun x ↦
    (EuclideanSpace.proj i₁ : PseudoEuclid l p →L[ℝ] ℝ).hasFDerivAt.fun_sub
      ((hf_diff (x i₀)).hasDerivAt.comp_hasFDerivAt x
        (EuclideanSpace.proj i₀ : PseudoEuclid l p →L[ℝ] ℝ).hasFDerivAt)
  have hreg : TauCeti.IsRegularValue 𝓘(ℝ, PseudoEuclid l p) 𝓘(ℝ) φ 0 := by
    rw [TauCeti.isRegularValue_iff]
    intro x _
    rw [TauCeti.isRegularPoint_iff_surjective_fderiv, (hφ_deriv x).fderiv]
    exact fun c ↦ ⟨c • e₁, by simp [he₁_0, he₁_1]⟩
  have hdim : Module.finrank ℝ ℝ ≤ Module.finrank ℝ (PseudoEuclid l p) := by
    rw [Module.finrank_self, finrank_euclideanSpace_fin, hlp]; decide
  have hsub := isEmbeddedSubmanifold_preimage_regularValue (r := 1) le_rfl hφ_md
    (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ)) (x := (0 : ℝ))) hreg hdim
  have hd_eq : Module.finrank ℝ (PseudoEuclid l p) - Module.finrank ℝ ℝ = 1 := by
    rw [Module.finrank_self, finrank_euclideanSpace_fin, hlp]
  rwa [hd_eq, ← hφ_pre] at hsub

private lemma regSet_graph_one {l p : ℕ} (hlp : l + p = 2) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    let i₀ : Fin (l + p) := ⟨0, by omega⟩
    let i₁ : Fin (l + p) := ⟨1, by omega⟩
    ∀ x ∈ ({x : PseudoEuclid l p | x i₁ = f (x i₀)} : Set (PseudoEuclid l p)),
      x ∈ regSet 1 1 {x : PseudoEuclid l p | x i₁ = f (x i₀)} := by
  intro i₀ i₁ x hx
  exact mem_regSet_iff.mpr ⟨hx, Set.univ, isOpen_univ, Set.mem_univ x, by
    simpa using isEmbeddedSubmanifold_graph_one hlp hf⟩

private lemma notMem_tangentSubspace_horiz_of_coord_ne {l p : ℕ} (hlp : l + p = 2)
    (c : ℝ) (a v : PseudoEuclid l p)
    (ha : a (⟨1, by omega⟩ : Fin (l + p)) = c)
    (hv : v (⟨1, by omega⟩ : Fin (l + p)) ≠ 0) :
    v ∉ submanifoldTangentSubspace 𝓘(ℝ, PseudoEuclid l p)
      {x : PseudoEuclid l p | x (⟨1, by omega⟩ : Fin (l + p)) = c} a := by
  let i₁ : Fin (l + p) := ⟨1, by omega⟩
  let φ : PseudoEuclid l p → ℝ := fun x ↦ x i₁ - c
  have hφ_pre : {x : PseudoEuclid l p | x i₁ = c} = φ ⁻¹' {0} := by
    ext x; simp [φ, sub_eq_zero]
  have hφ_md : ContMDiff 𝓘(ℝ, PseudoEuclid l p) 𝓘(ℝ) 1 φ :=
    contMDiff_iff_contDiff.mpr
      ((EuclideanSpace.proj i₁ : PseudoEuclid l p →L[ℝ] ℝ).contDiff.sub contDiff_const)
  let e₁ : PseudoEuclid l p :=
    (EuclideanSpace.equiv (Fin (l + p)) ℝ).symm (fun j ↦ if j = i₁ then 1 else 0)
  have he₁_1 : e₁ i₁ = 1 := by change (if i₁ = i₁ then (1 : ℝ) else 0) = 1; simp
  have hφ_deriv : ∀ x : PseudoEuclid l p,
      HasFDerivAt φ (EuclideanSpace.proj i₁ : PseudoEuclid l p →L[ℝ] ℝ) x := fun x ↦
    (EuclideanSpace.proj i₁ : PseudoEuclid l p →L[ℝ] ℝ).hasFDerivAt.sub_const c
  have hreg : TauCeti.IsRegularValue 𝓘(ℝ, PseudoEuclid l p) 𝓘(ℝ) φ 0 := by
    rw [TauCeti.isRegularValue_iff]
    intro x _
    rw [TauCeti.isRegularPoint_iff_surjective_fderiv, (hφ_deriv x).fderiv]
    exact fun r ↦ ⟨r • e₁, by simp [he₁_1]⟩
  have htan : submanifoldTangentSubspace 𝓘(ℝ, PseudoEuclid l p)
        {x : PseudoEuclid l p | x i₁ = c} a =
      LinearMap.ker (mfderiv 𝓘(ℝ, PseudoEuclid l p) 𝓘(ℝ) φ a).toLinearMap := by
    rw [hφ_pre]
    exact submanifoldTangentSubspace_preimage_regularValue (r := 1) le_rfl hφ_md
      (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ)) (x := (0 : ℝ))) hreg
      (by simpa [φ, sub_eq_zero] using ha)
  intro hmem
  have h0 : (mfderiv 𝓘(ℝ, PseudoEuclid l p) 𝓘(ℝ) φ a) v = 0 :=
    LinearMap.mem_ker.mp (htan ▸ hmem)
  rw [mfderiv_eq_fderiv, (hφ_deriv a).fderiv] at h0
  exact hv h0

private lemma not_isOpen_preimage_of_tendsto {E : Type*} [TopologicalSpace E]
    {S U : Set E} {q : ℕ → E} {p : E} (hqS : ∀ k, q k ∈ S) (hpS : p ∈ S)
    (hpU : p ∈ U) (hlim : Tendsto q atTop (𝓝 p)) (hqU : ∀ᶠ k in atTop, q k ∉ U) :
    ¬ IsOpen (Subtype.val ⁻¹' U : Set S) := fun hopen ↦ by
  have hlimS : Tendsto (fun k ↦ (⟨q k, hqS k⟩ : S)) atTop (𝓝 ⟨p, hpS⟩) :=
    tendsto_subtype_rng.mpr hlim
  obtain ⟨k, hk1, hk2⟩ := ((hlimS.eventually (hopen.mem_nhds hpU)).and hqU).exists
  exact hk2 hk1

end Helpers

/-! ### Erratum 5: Central Set Containment (`main.tex:279-282`, Theorem 4.1) -/

section Erratum5

/-- **Erratum 5a (`main.tex:279-282`)**: Without acausality, $M_X \subseteq C_X$ fails: for
$X = \{(0, 0), (1, 1)\} \subset \mathbb{R}_{(1,1)}$, $X$ is closed, nonempty, and
$1$-pseudo-Lipschitz, $(0, 0) \in M_X$, yet $C_X = \emptyset$. -/
theorem erratum_centralSet_without_acausality :
    let p₀ : PseudoEuclid 1 1 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0]
    let p₁ : PseudoEuclid 1 1 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
    let X : Set (PseudoEuclid 1 1) := {p₀, p₁}
    IsClosed X ∧ X.Nonempty ∧ IsPseudoLipschitz 1 X ∧
      p₀ ∈ medialAxis X ∧ centralSet X = ∅ ∧ ¬ (medialAxis X ⊆ centralSet X) := by
  intro p₀ p₁ X
  have hXc : IsClosed X := (Set.finite_singleton p₁ |>.insert p₀).isClosed
  have hLip : IsPseudoLipschitz 1 X := by
    refine isPseudoLipschitz_iff.mpr ⟨zero_le_one, fun x y hx hy ↦ ?_⟩
    rw [rightNorm_def, leftNorm_def]
    have hnormR : ‖(EuclideanSpace.equiv (Fin 1) ℝ).symm
        (fun j ↦ (x - y) (Fin.natAdd 1 j))‖ = |x 1 - y 1| := by
      rw [PiLp.norm_eq_of_L2]; simp [Real.norm_eq_abs, PiLp.sub_apply, Real.sqrt_sq_eq_abs]
    have hnormL : ‖(EuclideanSpace.equiv (Fin 1) ℝ).symm
        (fun i ↦ (x - y) (Fin.castAdd 1 i))‖ = |x 0 - y 0| := by
      rw [PiLp.norm_eq_of_L2]; simp [Real.norm_eq_abs, PiLp.sub_apply, Real.sqrt_sq_eq_abs]
    rw [hnormR, hnormL, one_mul]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [p₀, p₁]
  have hp₀_ne_p₁ : p₀ ≠ p₁ := fun h ↦ by
    have := congrArg (fun v : PseudoEuclid 1 1 ↦ v 0) h; simp [p₀, p₁] at this
  have hQp₀p₁ : pseudoQuad 1 1 (p₁ - p₀) = 0 := by rw [pseudoQuad_11_sub]; simp [p₀, p₁]
  have hp₀_med : p₀ ∈ medialAxis X := by
    refine mem_medialAxis_iff.mpr ⟨p₀, ?_, p₁, ?_, hp₀_ne_p₁⟩
    · refine mem_closestPoints_iff.mpr ⟨Or.inl rfl, fun q hq ↦ ?_⟩
      rcases hq with rfl | rfl
      · exact le_rfl
      · rw [sub_self, map_zero, hQp₀p₁]
    · refine mem_closestPoints_iff.mpr ⟨Or.inr rfl, fun q hq ↦ ?_⟩
      rcases hq with rfl | rfl
      · rw [hQp₀p₁, sub_self, map_zero]
      · exact le_rfl
  have hC_empty : centralSet X = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro a ha
    rcases mem_centralSet_iff.mp ha with ⟨x, hxX, v, _, hbdd, hpos, _⟩
    have hr_mem := (mem_centralRaySet_iff.mp (centralRayRadius_mem_centralRaySet hbdd hpos)).2
    have h_other : ∃ y ∈ X, (∀ q ∈ X, q = x ∨ q = y) ∧ pseudoQuad 1 1 (y - x) = 0 := by
      rcases hxX with rfl | rfl
      · exact ⟨p₁, Or.inr rfl, fun q hq ↦ by simpa [X] using hq, hQp₀p₁⟩
      · exact ⟨p₀, Or.inl rfl, fun q hq ↦ by
          rcases hq with rfl | rfl <;> [exact Or.inr rfl; exact Or.inl rfl],
          by rw [← neg_sub, pseudoQuad_neg, hQp₀p₁]⟩
    rcases h_other with ⟨y, hyX, hq_cases, hQxy⟩
    have hle_r := (mem_closestPoints_iff.mp hr_mem).2 y hyX
    let r := centralRayRadius X x v
    have hdiff_r : pseudoQuad 1 1 (y - (x + r • v)) - pseudoQuad 1 1 (x - (x + r • v)) =
        -2 * r * pseudoInner 1 1 (y - x) v := by
      rw [show y - (x + r • v) = (y - x) - r • v by abel,
        show x - (x + r • v) = -(r • v) by abel, pseudoQuad_sub, pseudoQuad_neg,
        hQxy, pseudoInner_smul_right]
      ring
    have hin_le : pseudoInner 1 1 (y - x) v ≤ 0 := by nlinarith [hpos]
    have hall : Set.Ici (0 : ℝ) ⊆ centralRaySet X x v := fun t ht ↦ by
      refine mem_centralRaySet_iff.mpr ⟨ht, mem_closestPoints_iff.mpr ⟨hxX, fun q hq ↦ ?_⟩⟩
      rcases hq_cases q hq with rfl | rfl
      · exact le_rfl
      · have hin_t : 0 ≤ -2 * (t * pseudoInner 1 1 (q - x) v) :=
          by nlinarith [mul_nonpos_of_nonneg_of_nonpos ht hin_le]
        rw [show q - (x + t • v) = (q - x) - t • v by abel,
          show x - (x + t • v) = -(t • v) by abel, pseudoQuad_sub, pseudoQuad_neg,
          hQxy, pseudoInner_smul_right]
        linarith
    exact not_bddAbove_Ici (0 : ℝ) (hbdd.mono hall)
  refine ⟨hXc, ⟨p₀, Or.inl rfl⟩, hLip, hp₀_med, hC_empty, fun hsub ↦ ?_⟩
  have hmem := hsub hp₀_med; rw [hC_empty] at hmem; exact hmem

private noncomputable def acausalL1Fn (t : ℝ) : ℝ := Real.sqrt (t ^ 2 + (1 + t ^ 2)⁻¹)

private lemma acausalL1Fn_sq (t : ℝ) : acausalL1Fn t ^ 2 = t ^ 2 + (1 + t ^ 2)⁻¹ :=
  Real.sq_sqrt (by positivity)

private lemma abs_lt_acausalL1Fn (t : ℝ) : |t| < acausalL1Fn t := by
  have h1 : |t| ^ 2 < acausalL1Fn t ^ 2 := by
    rw [sq_abs, acausalL1Fn_sq]; linarith [show 0 < (1 + t ^ 2)⁻¹ by positivity]
  nlinarith [abs_nonneg t, show 0 ≤ acausalL1Fn t from Real.sqrt_nonneg _]

private lemma one_le_acausalL1Fn (t : ℝ) : 1 ≤ acausalL1Fn t := by
  have h1 : (1 : ℝ) ≤ t ^ 2 + (1 + t ^ 2)⁻¹ := by
    have hpos : 0 < 1 + t ^ 2 := by positivity
    by_cases ht : t = 0
    · subst ht; norm_num
    · have : (1 + t ^ 2) * (t ^ 2 + (1 + t ^ 2)⁻¹) - (1 + t ^ 2) = t ^ 4 := by field_simp; ring
      have hpow : 0 < t ^ 4 := by
        rw [show t ^ 4 = (t ^ 2) ^ 2 by ring]; exact pow_pos (sq_pos_of_ne_zero ht) 2
      nlinarith
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ acausalL1Fn t := Real.sqrt_le_sqrt h1

private lemma acausalL1Fn_le_sqrt_one_add_sq (t : ℝ) :
    acausalL1Fn t ≤ Real.sqrt (1 + t ^ 2) :=
  Real.sqrt_le_sqrt (by
    linarith [inv_le_one_of_one_le₀ (by linarith [sq_nonneg t] : (1 : ℝ) ≤ 1 + t ^ 2)])

private lemma acausalL1Fn_contDiff : ContDiff ℝ 1 acausalL1Fn :=
  ((contDiff_id.pow 2).add
    ((contDiff_const.add (contDiff_id.pow 2)).inv fun _ ↦ by positivity)).sqrt
    fun x ↦ ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg x) (inv_pos.mpr (by positivity)))

/-- **Erratum 5b (`main.tex:279-282`)**: For $L = 1$, $C_X \subseteq \overline{M_X}$ fails even
for a closed, definable, acausal, $1$-pseudo-Lipschitz curve
$X = \{(t, \sqrt{t^2 + (1 + t^2)^{-1}}) \mid t \in \mathbb{R}\} \subset \mathbb{R}_{(1,1)}$:
$0 \in C_X$ yet $0 \notin \overline{M_X}$. -/
theorem erratum_centralSet_L_eq_one :
    let X : Set (PseudoEuclid 1 1) := {x | x 1 = Real.sqrt (x 0 ^ 2 + (1 + x 0 ^ 2)⁻¹)}
    IsClosed X ∧ X.Nonempty ∧ (∀ D : Real.OMinimalStructure, IsDefinableSet D X) ∧
      IsAcausal X ∧ IsPseudoLipschitz 1 X ∧
      (0 : PseudoEuclid 1 1) ∈ centralSet X ∧
      (0 : PseudoEuclid 1 1) ∉ closure (medialAxis X) := by
  intro X
  have hXc : IsClosed X := isClosed_eq (EuclideanSpace.proj 1).continuous
    (acausalL1Fn_contDiff.continuous.comp (EuclideanSpace.proj 0).continuous)
  have hp₀ : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1] : PseudoEuclid 1 1) ∈ X := by
    change (1 : ℝ) = acausalL1Fn 0; simp [acausalL1Fn]
  have hdef : ∀ D : Real.OMinimalStructure, IsDefinableSet D X := fun D ↦ by
    let P0 : MvPolynomial (Fin 2) ℝ := 0
    let P1 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
    let Q : MvPolynomial (Fin 2) ℝ :=
      (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 2) * (1 + MvPolynomial.X 0 ^ 2) - 1
    refine isDefinableSet_iff.mpr (((Real.OMinimalStructure.IsDefinable.poly_le D P0 P1).inter
      (Real.OMinimalStructure.IsDefinable.poly_zero D Q)).of_eq ?_)
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, map_zero, MvPolynomial.eval_X, map_sub,
      map_mul, map_add, map_one, map_pow, mem_preimage, P0, P1, Q]
    change 0 ≤ z 1 ∧ (z 1 ^ 2 - z 0 ^ 2) * (1 + z 0 ^ 2) - 1 = 0 ↔
      z 1 = Real.sqrt (z 0 ^ 2 + (1 + z 0 ^ 2)⁻¹)
    constructor
    · rintro ⟨hz1, hq⟩
      have hpos : (1 + z 0 ^ 2) ≠ 0 := by positivity
      have hsq : z 1 ^ 2 = z 0 ^ 2 + (1 + z 0 ^ 2)⁻¹ := by field_simp [hpos]; linarith
      exact (Real.sqrt_sq hz1).symm.trans (congrArg Real.sqrt hsq)
    · rintro hsq
      refine ⟨hsq ▸ Real.sqrt_nonneg _, ?_⟩
      have hsq2 : z 1 ^ 2 = z 0 ^ 2 + (1 + z 0 ^ 2)⁻¹ := by
        rw [hsq]; exact Real.sq_sqrt (by positivity)
      have hpos : (1 + z 0 ^ 2) ≠ 0 := by positivity
      rw [hsq2]; field_simp; ring
  have hAcausal : IsAcausal X := by
    rw [isAcausal_iff]
    intro x y hx hy hne
    have hs_ne : x 0 ≠ y 0 := fun heq ↦ hne <| by
      ext i; fin_cases i; exacts [heq, hx.trans (by rw [heq]; exact hy.symm)]
    rw [pseudoQuad_11_sub, hx, hy]
    set s := x 0; set t := y 0
    have hsum_pos : 0 < acausalL1Fn s + acausalL1Fn t := by
      linarith [one_le_acausalL1Fn s, one_le_acausalL1Fn t]
    have hsum_gt : |s + t| < acausalL1Fn s + acausalL1Fn t :=
      (abs_add_le s t).trans_lt (add_lt_add (abs_lt_acausalL1Fn s) (abs_lt_acausalL1Fn t))
    have hdiff_sq : acausalL1Fn s ^ 2 - acausalL1Fn t ^ 2 =
        (s - t) * (s + t) * (1 - ((1 + s ^ 2) * (1 + t ^ 2))⁻¹) := by
      rw [acausalL1Fn_sq, acausalL1Fn_sq]
      have h1 : 0 < 1 + s ^ 2 := by positivity
      have h2 : 0 < 1 + t ^ 2 := by positivity
      field_simp; ring
    have hfac_le : |1 - ((1 + s ^ 2) * (1 + t ^ 2))⁻¹| ≤ 1 := by
      have hge1 : 1 ≤ (1 + s ^ 2) * (1 + t ^ 2) := by nlinarith [sq_nonneg s, sq_nonneg t]
      have hinv0 : 0 ≤ ((1 + s ^ 2) * (1 + t ^ 2))⁻¹ := by positivity
      have hinv1 : ((1 + s ^ 2) * (1 + t ^ 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
      rw [abs_of_nonneg (by linarith)]; linarith
    have habs_diff : |acausalL1Fn s - acausalL1Fn t| < |s - t| := by
      have hmul : |acausalL1Fn s - acausalL1Fn t| * (acausalL1Fn s + acausalL1Fn t) <
          |s - t| * (acausalL1Fn s + acausalL1Fn t) := by
        calc |acausalL1Fn s - acausalL1Fn t| * (acausalL1Fn s + acausalL1Fn t)
            = |acausalL1Fn s ^ 2 - acausalL1Fn t ^ 2| := by
              rw [← abs_of_pos hsum_pos, ← abs_mul]; congr 1; ring
          _ = |s - t| * |s + t| * |1 - ((1 + s ^ 2) * (1 + t ^ 2))⁻¹| := by
              rw [hdiff_sq, abs_mul, abs_mul]
          _ ≤ |s - t| * |s + t| * 1 := by gcongr
          _ < |s - t| * (acausalL1Fn s + acausalL1Fn t) := by
              rw [mul_one]
              exact mul_lt_mul_of_pos_left hsum_gt (abs_pos.mpr (sub_ne_zero.mpr hs_ne))
      exact lt_of_mul_lt_mul_right hmul hsum_pos.le
    have hsq : |acausalL1Fn s - acausalL1Fn t| ^ 2 < |s - t| ^ 2 :=
      by nlinarith [abs_nonneg (acausalL1Fn s - acausalL1Fn t), abs_nonneg (s - t)]
    dsimp [acausalL1Fn] at hsq
    simpa [sq_abs] using sub_pos.mpr hsq
  have hLip : IsPseudoLipschitz 1 X := (IsAcausal.isPseudoLipschitz_one hAcausal).2
  let p : PseudoEuclid 1 1 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
  let v : PseudoEuclid 1 1 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, -1]
  have hpv_eq :
      ∀ s : ℝ, p + s • v = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1 - s] := fun s ↦ by
    ext i; (fin_cases i <;> simp [p, v]); ring
  have hray_eq : centralRaySet X p v = Set.Icc 0 1 := by
    ext s; simp only [mem_centralRaySet_iff, mem_Icc, hpv_eq s]
    constructor
    · rintro ⟨hs0, hcp⟩
      refine ⟨hs0, ?_⟩
      by_contra hlt
      have hs1 : 1 < s := not_le.mp hlt
      let t : ℝ := s / (s - 1)
      have ht0 : 0 < t := div_pos (by linarith) (sub_pos.mpr hs1)
      let q : PseudoEuclid 1 1 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![t, acausalL1Fn t]
      have hle := (mem_closestPoints_iff.mp hcp).2 q rfl
      rw [pseudoQuad_11_sub, pseudoQuad_11_sub] at hle
      change (0 - 0) ^ 2 - (1 - (1 - s)) ^ 2 ≤ (t - 0) ^ 2 - (acausalL1Fn t - (1 - s)) ^ 2 at hle
      have hft_gt : t + (s - 1) < acausalL1Fn t - (1 - s) := by
        linarith [(abs_lt_acausalL1Fn t).trans_eq' (abs_of_pos ht0)]
      have hpow : (t + (s - 1)) ^ 2 < (acausalL1Fn t - (1 - s)) ^ 2 :=
        by nlinarith [show 0 < t + (s - 1) by linarith]
      have hprod : (s - 1) * t = s := by
        dsimp [t]; have : s - 1 ≠ 0 := sub_ne_zero.mpr hs1.ne'; field_simp
      nlinarith [show (t + (s - 1)) ^ 2 = t ^ 2 + 2 * ((s - 1) * t) + (s - 1) ^ 2 by ring]
    · rintro ⟨hs0, hs1⟩
      refine ⟨hs0, mem_closestPoints_iff.mpr ⟨hp₀, fun q hq ↦ ?_⟩⟩
      change q 1 = acausalL1Fn (q 0) at hq
      rw [pseudoQuad_11_sub, pseudoQuad_11_sub, hq]
      change (0 - 0) ^ 2 - (1 - (1 - s)) ^ 2 ≤ (q 0 - 0) ^ 2 - (acausalL1Fn (q 0) - (1 - s)) ^ 2
      set t := q 0
      have h1 : 0 ≤ acausalL1Fn t - (1 - s) := by linarith [one_le_acausalL1Fn t]
      have h2 : acausalL1Fn t - (1 - s) ≤ Real.sqrt (1 + t ^ 2) - (1 - s) := by
        linarith [acausalL1Fn_le_sqrt_one_add_sq t]
      have hsq_le : (acausalL1Fn t - (1 - s)) ^ 2 ≤ (Real.sqrt (1 + t ^ 2) - (1 - s)) ^ 2 :=
        by nlinarith
      have hsqrt_ge : 1 ≤ Real.sqrt (1 + t ^ 2) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (1 + t ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg t])
      have hsq_rt : (Real.sqrt (1 + t ^ 2) - (1 - s)) ^ 2 ≤ t ^ 2 + s ^ 2 := by
        have hrt2 : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
        nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr hsqrt_ge)]
      linarith
  have h0_central : (0 : PseudoEuclid 1 1) ∈ centralSet X := by
    have hbdd : BddAbove (centralRaySet X p v) := ⟨1, fun s hs ↦ (hray_eq ▸ hs).2⟩
    have hrad : centralRayRadius X p v = 1 := by
      rw [centralRayRadius_eq_sSup_centralRaySet, hray_eq, csSup_Icc zero_le_one]
    have h1_mem : (1 : ℝ) ∈ centralRaySet X p v := by rw [hray_eq]; exact ⟨zero_le_one, le_rfl⟩
    have hpv_0 : p + (1 : ℝ) • v = 0 := by ext i; fin_cases i <;> simp [p, v]
    have hnorm0 : 0 ∈ normalSet X p := by
      rw [mem_normalSet_iff, ← hpv_0]; exact (mem_centralRaySet_iff.mp h1_mem).2
    have hv_cone : v ∈ pseudoNormalCone X p := by
      have hv_eq : 0 - p = v := by ext i; fin_cases i <;> simp [p, v]
      rw [← hv_eq]; exact normalSet_sub_subset_pseudoNormalCone X p ⟨0, hnorm0, rfl⟩
    refine mem_centralSet_iff.mpr ⟨p, hp₀, v, hv_cone, hbdd, hrad.symm ▸ zero_lt_one, ?_⟩
    rw [hrad, hpv_0]
  have h0_not_cl : (0 : PseudoEuclid 1 1) ∉ closure (medialAxis X) := by
    intro hcl
    obtain ⟨a, ha_med, ha_ball⟩ := Metric.mem_closure_iff.mp hcl (1 / 32) (by norm_num)
    have ha_ball' : a ∈ Metric.ball (0 : PseudoEuclid 1 1) (1 / 32) := by
      simpa [Metric.mem_ball, dist_comm] using ha_ball
    let u : ℝ := a 0; let w : ℝ := a 1
    have hu_abs : |u| < 1 / 32 := by simpa [u] using coord_abs_sub_lt_of_mem_ball ha_ball' 0
    have hw_abs : |w| < 1 / 32 := by simpa [w] using coord_abs_sub_lt_of_mem_ball ha_ball' 1
    let g : ℝ → ℝ := fun t ↦ (t - u) ^ 2 - (acausalL1Fn t - w) ^ 2
    have hg_eq : ∀ t : ℝ, g t = pseudoQuad 1 1
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![t, acausalL1Fn t] - a) := fun t ↦ by
      rw [pseudoQuad_11_sub]; rfl
    by_cases hcase : w < |u|
    · obtain ⟨y, hy, -⟩ := mem_medialAxis_iff.mp ha_med
      let sgn : ℝ := if 0 ≤ u then 1 else -1
      have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
      have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
      have husgn : u * sgn = |u| := by
        dsimp [sgn]; split_ifs with h
        · rw [mul_one, abs_of_nonneg h]
        · rw [mul_neg_one, abs_of_neg (not_le.mp h)]
      let R : ℝ := max 1 ((|u ^ 2 - w ^ 2| + |g (y 0)| + 1) / (2 * (|u| - w)))
      have hR1 : 1 ≤ R := le_max_left _ _
      let t := sgn * R
      have hy_eq : y = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![y 0, acausalL1Fn (y 0)] := by
        ext i; fin_cases i; exacts [rfl, (mem_closestPoints_iff.mp hy).1]
      have hle' : g (y 0) ≤ g t := by
        rw [hg_eq (y 0), ← hy_eq, hg_eq t]
        exact (mem_closestPoints_iff.mp hy).2 _ (rfl : _ ∈ X)
      have hft_gt : R - w < acausalL1Fn t - w := by
        have : |t| = R := by
          dsimp [t]; rw [abs_mul, hsgn_abs, one_mul, abs_of_pos (by linarith)]
        linarith [abs_lt_acausalL1Fn t]
      have hRw : 0 < R - w := by linarith [(abs_lt.mp hw_abs).2]
      have hpow : (R - w) ^ 2 < (acausalL1Fn t - w) ^ 2 := by nlinarith
      have htu_sq : (t - u) ^ 2 = R ^ 2 - 2 * |u| * R + u ^ 2 := by
        calc (sgn * R - u) ^ 2 = sgn ^ 2 * R ^ 2 - 2 * (u * sgn) * R + u ^ 2 := by ring
          _ = R ^ 2 - 2 * |u| * R + u ^ 2 := by rw [hsgn_sq, one_mul, husgn]
      have hg_lt : g t < -2 * (|u| - w) * R + (u ^ 2 - w ^ 2) := by
        dsimp [g]; rw [htu_sq]; linarith
      have hmul : |u ^ 2 - w ^ 2| + |g (y 0)| + 1 ≤ 2 * (|u| - w) * R :=
        (div_le_iff₀' (by linarith)).mp (le_max_right _ _)
      linarith [le_abs_self (u ^ 2 - w ^ 2), neg_le_abs (g (y 0))]
    · have huw : |u| ≤ w := not_lt.mp hcase
      have hw0 : 0 ≤ w := (abs_nonneg u).trans huw
      have hw_lt : w < 1 / 32 := (abs_lt.mp hw_abs).2
      have hphi_id : ∀ t : ℝ, t ^ 2 - acausalL1Fn t ^ 2 = -(1 + t ^ 2)⁻¹ := fun t ↦ by
        rw [acausalL1Fn_sq]; ring
      have hg_decomp : ∀ t : ℝ, g t =
          -(1 + t ^ 2)⁻¹ + 2 * w * acausalL1Fn t - 2 * u * t + (u ^ 2 - w ^ 2) := fun t ↦ by
        dsimp [g]; linear_combination hphi_id t
      have hfar : ∀ t : ℝ, 1 / 3 ≤ |t| → g 0 < g t := fun t ht ↦ by
        have hcross : 0 ≤ w * acausalL1Fn t - u * t := by
          have : |u| * |t| ≤ w * acausalL1Fn t :=
            mul_le_mul huw (abs_lt_acausalL1Fn t).le (abs_nonneg t) hw0
          linarith [(le_abs_self _).trans_eq (abs_mul u t)]
        have hinv_le : (1 + t ^ 2)⁻¹ ≤ 9 / 10 :=
          (inv_le_iff_one_le_mul₀ (by positivity)).mpr (by nlinarith [sq_abs t])
        have hg0 : g 0 = -1 + 2 * w + (u ^ 2 - w ^ 2) := by
          dsimp [g]; rw [show acausalL1Fn 0 = 1 by simp [acausalL1Fn]]; ring
        linarith [hg_decomp t]
      let φ : ℝ → ℝ := fun t ↦ -(1 + t ^ 2)⁻¹
      let φ' : ℝ → ℝ := fun t ↦ 2 * t / (1 + t ^ 2) ^ 2
      let φ'' : ℝ → ℝ := fun t ↦ 2 * (1 - 3 * t ^ 2) / (1 + t ^ 2) ^ 3
      let h_fn : ℝ → ℝ := fun t ↦ t ^ 2 + (1 + t ^ 2)⁻¹
      let h' : ℝ → ℝ := fun t ↦ 2 * t - φ' t
      let h'' : ℝ → ℝ := fun t ↦ 2 - φ'' t
      let f' : ℝ → ℝ := fun t ↦ h' t / (2 * acausalL1Fn t)
      let f'' : ℝ → ℝ := fun t ↦
        (h'' t * (2 * acausalL1Fn t) - h' t * (2 * f' t)) / (2 * acausalL1Fn t) ^ 2
      let g' : ℝ → ℝ := fun t ↦ φ' t + 2 * w * f' t - 2 * u
      let g'' : ℝ → ℝ := fun t ↦ φ'' t + 2 * w * f'' t
      have hφ'_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
        have hd : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
          simpa using ((hasDerivAt_pow 2 t).const_add 1)
        refine (hd.fun_inv (by positivity)).fun_neg.congr_deriv ?_
        dsimp [φ']; field_simp
      have hφ''_deriv : ∀ t : ℝ, HasDerivAt φ' (φ'' t) t := fun t ↦ by
        have hnum : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
          simpa using (hasDerivAt_id t).const_mul 2
        have hden : HasDerivAt (fun s : ℝ ↦ (1 + s ^ 2) ^ 2)
            (2 * (1 + t ^ 2) * (2 * t)) t := by
          simpa using (((hasDerivAt_pow 2 t).const_add 1).fun_pow 2)
        refine (hnum.div hden (by positivity)).congr_deriv ?_
        have hp : 1 + t ^ 2 ≠ 0 := by positivity
        dsimp [φ'']; field_simp; ring
      have hh'_deriv : ∀ t : ℝ, HasDerivAt h_fn (h' t) t := fun t ↦ by
        have heq : (fun s ↦ s ^ 2 + -φ s) = h_fn := by ext s; simp [φ, h_fn]
        rw [← heq]
        refine ((hasDerivAt_pow 2 t).add (hφ'_deriv t).fun_neg).congr_deriv ?_
        dsimp [h']; ring
      have hh''_deriv : ∀ t : ℝ, HasDerivAt h' (h'' t) t := fun t ↦
        (by simpa using (hasDerivAt_id t).const_mul 2 :
          HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t).sub (hφ''_deriv t)
      have hf'_deriv : ∀ t : ℝ, HasDerivAt acausalL1Fn (f' t) t := fun t ↦ by
        have heq : (fun s ↦ Real.sqrt (h_fn s)) = acausalL1Fn := rfl
        rw [← heq]
        refine ((hh'_deriv t).sqrt (by positivity)).congr_deriv ?_
        dsimp [f', acausalL1Fn, h_fn]
      have hf''_deriv : ∀ t : ℝ, HasDerivAt f' (f'' t) t := fun t ↦
        (hh''_deriv t).div ((hf'_deriv t).const_mul 2) (by linarith [one_le_acausalL1Fn t])
      have hg'_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
        have heq : g = fun s ↦ φ s + 2 * w * acausalL1Fn s - 2 * u * s + (u ^ 2 - w ^ 2) :=
          funext fun s ↦ by simpa [φ] using hg_decomp s
        rw [heq]
        exact (((hφ'_deriv t).add ((hf'_deriv t).const_mul (2 * w))).sub
          (by simpa using (hasDerivAt_id t).const_mul (2 * u))).add_const (u ^ 2 - w ^ 2)
      have hg''_deriv : ∀ t : ℝ, HasDerivAt g' (g'' t) t := fun t ↦ by
        simpa [g', g''] using ((hφ''_deriv t).add ((hf''_deriv t).const_mul (2 * w))).sub_const
          (2 * u)
      have hconv : StrictConvexOn ℝ (Icc (-(1 / 3) : ℝ) (1 / 3)) g := by
        refine strictConvexOn_of_deriv2_pos (convex_Icc _ _)
          (fun t _ ↦ (hg'_deriv t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
        have hdg : deriv g = g' := funext fun s ↦ (hg'_deriv s).deriv
        change 0 < deriv (deriv g) t
        rw [hdg, (hg''_deriv t).deriv]
        rw [interior_Icc] at ht
        have ht2 : t ^ 2 < 1 / 9 := by nlinarith [ht.1, ht.2]
        have h3 : (1 + t ^ 2) ^ 3 = 1 + 3 * t ^ 2 + 3 * t ^ 4 + t ^ 6 := by ring
        have ht4 : t ^ 4 < 1 / 81 := by nlinarith [ht2, sq_nonneg t]
        have ht6 : t ^ 6 < 1 / 729 := by nlinarith [ht2, ht4, sq_nonneg (t ^ 2)]
        have hden_ge : 1 ≤ (1 + t ^ 2) ^ 3 := by
          rw [h3]; nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
        have hden_le : (1 + t ^ 2) ^ 3 < 3 / 2 := by rw [h3]; linarith
        have hφ''_ge : 8 / 9 ≤ φ'' t := by
          dsimp [φ'']; rw [le_div_iff₀ (by positivity)]; nlinarith
        have hφ''_le : φ'' t ≤ 2 := by
          dsimp [φ'']; rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg t]
        have hh''_nonneg : 0 ≤ h'' t := by dsimp [h'']; linarith
        have hh''_le : h'' t ≤ 2 := by dsimp [h'']; linarith [show 0 ≤ φ'' t by linarith]
        have hh'_abs : |h' t| ≤ 1 := by
          have h1 : h' t = 2 * t * (1 - ((1 + t ^ 2) ^ 2)⁻¹) := by dsimp [h', φ']; ring
          have hfac0 : 0 ≤ 1 - ((1 + t ^ 2) ^ 2)⁻¹ :=
            sub_nonneg.mpr (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t]))
          have hfac1 : 1 - ((1 + t ^ 2) ^ 2)⁻¹ ≤ 1 := sub_le_self _ (by positivity)
          have ht_abs : |t| ≤ 1 / 3 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
          rw [h1, abs_mul, abs_mul, abs_of_nonneg hfac0]; nlinarith [abs_nonneg t]
        have hf1 : 1 ≤ acausalL1Fn t := one_le_acausalL1Fn t
        have h2f_pos : 0 < 2 * acausalL1Fn t := by linarith
        have hf'_abs : |f' t| ≤ 1 / 2 := by
          dsimp [f']; rw [abs_div, abs_of_pos h2f_pos, div_le_iff₀ h2f_pos]; linarith
        have h2f2_pos : 0 < (2 * acausalL1Fn t) ^ 2 := by positivity
        have hf''_abs : |f'' t| ≤ 5 / 4 := by
          dsimp [f'']
          rw [abs_div, abs_of_pos h2f2_pos, div_le_iff₀ h2f2_pos]
          have htri : |h'' t * (2 * acausalL1Fn t) - h' t * (2 * f' t)| ≤
              |h'' t| * (2 * acausalL1Fn t) + |h' t| * (2 * |f' t|) := by
            refine (abs_sub _ _).trans ?_
            rw [abs_mul, abs_of_pos h2f_pos, abs_mul, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hmul1 : |h'' t| * (2 * acausalL1Fn t) ≤ 2 * (2 * acausalL1Fn t) := by
            rw [abs_of_nonneg hh''_nonneg]; nlinarith
          have hmul2 : |h' t| * (2 * |f' t|) ≤ 1 := by
            nlinarith [abs_nonneg (h' t), abs_nonneg (f' t)]
          nlinarith
        have hterm : |2 * w * f'' t| ≤ 5 / 64 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hw0]
          nlinarith
        have hlt_neg := neg_le_of_abs_le hterm
        dsimp [g'']; linarith
      obtain ⟨y₁, hy₁, y₂, hy₂, hy_ne⟩ := mem_medialAxis_iff.mp ha_med
      have hmin_y : ∀ y ∈ closestPoints X a,
          y 0 ∈ Icc (-(1 / 3) : ℝ) (1 / 3) ∧
            IsMinOn g (Icc (-(1 / 3) : ℝ) (1 / 3)) (y 0) := fun y hy ↦ by
        have hy_eq : y = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![y 0, acausalL1Fn (y 0)] := by
          ext i; fin_cases i; exacts [rfl, (mem_closestPoints_iff.mp hy).1]
        have hle0 := (mem_closestPoints_iff.mp hy).2
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, acausalL1Fn 0]) rfl
        rw [hy_eq, ← hg_eq (y 0), ← hg_eq 0] at hle0
        have hy_in : y 0 ∈ Icc (-(1 / 3) : ℝ) (1 / 3) := by
          by_contra hnot
          have hge : 1 / 3 ≤ |y 0| := by
            rcases not_and_or.mp hnot with h1 | h2
            · have := lt_of_not_ge h1; rw [abs_of_neg (by linarith)]; linarith
            · have := lt_of_not_ge h2; rw [abs_of_nonneg (by linarith)]; linarith
          linarith [hfar (y 0) hge]
        refine ⟨hy_in, fun t _ ↦ ?_⟩
        have hlet := (mem_closestPoints_iff.mp hy).2
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![t, acausalL1Fn t]) rfl
        rwa [hy_eq, ← hg_eq (y 0), ← hg_eq t] at hlet
      have h0_eq := atMost_one_minOn_of_strictConvexOn hconv (hmin_y y₁ hy₁).1 (hmin_y y₂ hy₂).1
        (hmin_y y₁ hy₁).2 (hmin_y y₂ hy₂).2
      apply hy_ne
      ext i; fin_cases i
      · exact h0_eq
      · exact ((mem_closestPoints_iff.mp hy₁).1).trans
          (by rw [h0_eq]; exact ((mem_closestPoints_iff.mp hy₂).1).symm)
  exact ⟨hXc, ⟨_, hp₀⟩, hdef, hAcausal, hLip, h0_central, h0_not_cl⟩

end Erratum5

/-! ### Erratum 6: Theorem 6.3 Counterexamples (`main.tex:381-386`) -/

section Erratum6

/-! #### Part 6a: `L = 0` Hypersurface with `a ∈ closure (medialAxis X) \ medialAxis X` -/

/-- Center $c_k = (1/4)^{k+1}$ of the $k$-th dip in `dipFn`. -/
noncomputable def dipCenter (k : ℕ) : ℝ := (1 / 4 : ℝ) ^ (k + 1)

lemma dipCenter_def (k : ℕ) : dipCenter k = (1 / 4 : ℝ) ^ (k + 1) := by rfl

/-- Radius $\delta_k = (1/4)^{k+2}$ of the $k$-th dip in `dipFn`. -/
noncomputable def dipRadius (k : ℕ) : ℝ := (1 / 4 : ℝ) ^ (k + 2)

lemma dipRadius_def (k : ℕ) : dipRadius k = (1 / 4 : ℝ) ^ (k + 2) := by rfl

/-- Depth $h_k = \delta_k^2$ of the $k$-th dip in `dipFn`. -/
noncomputable def dipHeight (k : ℕ) : ℝ := dipRadius k ^ 2

lemma dipHeight_def (k : ℕ) : dipHeight k = dipRadius k ^ 2 := by rfl

/-- $k$-th symmetric $C^1$ dip summand supported on $(c_k - \delta_k, c_k + \delta_k)$. -/
noncomputable def dipTerm (k : ℕ) (x : ℝ) : ℝ :=
  if |x - dipCenter k| < dipRadius k then
    -dipHeight k * (1 - ((x - dipCenter k) / dipRadius k) ^ 2) ^ 2
  else 0

lemma dipTerm_def (k : ℕ) (x : ℝ) :
    dipTerm k x = if |x - dipCenter k| < dipRadius k then
      -dipHeight k * (1 - ((x - dipCenter k) / dipRadius k) ^ 2) ^ 2
    else 0 := by rfl

/-- $C^1$ profile with accumulating symmetric dips around $c_k = (1/4)^{k+1}$ and
$f(0) = f'(0) = 0$. -/
noncomputable def dipFn (x : ℝ) : ℝ := ∑' k : ℕ, dipTerm k x

lemma dipFn_def (x : ℝ) : dipFn x = ∑' k : ℕ, dipTerm k x := by rfl

private noncomputable def dipBump (u : ℝ) : ℝ := -(max 0 (1 - u ^ 2)) ^ 2

private noncomputable def dipBumpDeriv (u : ℝ) : ℝ := 4 * u * max 0 (1 - u ^ 2)

private lemma dipBump_eq_ite (u : ℝ) :
    dipBump u = if |u| < 1 then -(1 - u ^ 2) ^ 2 else 0 := by
  dsimp [dipBump]
  split_ifs with hu
  · rw [max_eq_right (by nlinarith [abs_lt.mp hu])]
  · rw [max_eq_left (by have := not_lt.mp hu; nlinarith [sq_abs u])]; norm_num

private lemma hasDerivAt_dipBump (u : ℝ) : HasDerivAt dipBump (dipBumpDeriv u) u := by
  rcases lt_trichotomy |u| 1 with hu | hu | hu
  · have hu_mem : u ∈ Metric.ball (0 : ℝ) 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hu
    have hev : dipBump =ᶠ[𝓝 u] fun v ↦ -(1 - v ^ 2) ^ 2 :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hu_mem) fun v hv ↦ by
        rw [dipBump_eq_ite]; split_ifs with hv'
        · rfl
        · exact absurd (by simpa [Metric.mem_ball, dist_zero_right] using hv) hv'
    have hd : HasDerivAt (fun v : ℝ ↦ -(1 - v ^ 2) ^ 2) (4 * u * (1 - u ^ 2)) u :=
      (((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_pow 2 u)).fun_pow 2).fun_neg.congr_deriv
        (by ring)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp [dipBumpDeriv]; rw [max_eq_right (by nlinarith [abs_lt.mp hu])]
  · have hle : ∀ v : ℝ, |dipBump v| ≤ 4 * (v - u) ^ 2 := fun v ↦ by
      rw [dipBump_eq_ite]; split_ifs with hv
      · rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
        rcases eq_or_eq_neg_of_abs_eq hu with rfl | rfl
        · have : (1 + v) ^ 2 ≤ 4 := by nlinarith [abs_lt.mp hv]
          nlinarith [sq_nonneg (1 - v)]
        · have : (1 - v) ^ 2 ≤ 4 := by nlinarith [abs_lt.mp hv]
          nlinarith [sq_nonneg (1 + v)]
      · rw [abs_zero]; positivity
    have h0 : dipBump u = 0 := by
      rw [dipBump_eq_ite]; split_ifs with h <;> [exact absurd h hu.not_lt; rfl]
    have hD0 : dipBumpDeriv u = 0 := by
      dsimp [dipBumpDeriv]
      rw [show 1 - u ^ 2 = 0 by nlinarith [sq_abs u, hu], max_self, mul_zero]
    rw [hD0, hasDerivAt_iff_tendsto_slope]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (g := fun v ↦ 4 * |v - u|) (fun _ ↦ norm_nonneg _) (fun v ↦ ?_) ?_)
    · change ‖(v - u)⁻¹ * (dipBump v - dipBump u)‖ ≤ 4 * |v - u|
      rw [h0, sub_zero, norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hvu : v = u
      · subst hvu; simp
      · rw [inv_mul_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hvu))]
        calc |dipBump v| ≤ 4 * (v - u) ^ 2 := hle v
          _ = |v - u| * (4 * |v - u|) := by rw [← sq_abs (v - u)]; ring
    · have hc : Continuous (fun v : ℝ ↦ 4 * |v - u|) := by fun_prop
      simpa using (hc.tendsto u).mono_left nhdsWithin_le_nhds
  · have hev : dipBump =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_abs).mem_nhds hu)
        fun v hv ↦ by
          change 1 < |v| at hv
          rw [dipBump_eq_ite]; split_ifs with h <;> [exact absurd (hv.trans h) (lt_irrefl _); rfl]
    have hD0 : dipBumpDeriv u = 0 := by
      dsimp [dipBumpDeriv]; rw [max_eq_left (by nlinarith [sq_abs u, hu]), mul_zero]
    rw [hD0]; exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev

private lemma dipRadius_pos (k : ℕ) : 0 < dipRadius k := by rw [dipRadius_def]; positivity

private lemma dipCenter_eq_four_mul (k : ℕ) : dipCenter k = 4 * dipRadius k := by
  rw [dipCenter_def, dipRadius_def, pow_succ' (1 / 4 : ℝ) (k + 1)]; ring

private lemma dipTerm_eq_bump (k : ℕ) (x : ℝ) :
    dipTerm k x = dipHeight k * dipBump ((x - dipCenter k) / dipRadius k) := by
  rw [dipTerm_def, dipBump_eq_ite]
  simp only [abs_div, abs_of_pos (dipRadius_pos k), div_lt_one (dipRadius_pos k)]
  split_ifs <;> ring

private noncomputable def dipTermDeriv (k : ℕ) (x : ℝ) : ℝ :=
  dipRadius k * dipBumpDeriv ((x - dipCenter k) / dipRadius k)

private noncomputable def dipFnDeriv (x : ℝ) : ℝ := ∑' k : ℕ, dipTermDeriv k x

private lemma hasDerivAt_dipTerm (k : ℕ) (x : ℝ) :
    HasDerivAt (dipTerm k) (dipTermDeriv k x) x := by
  rw [show dipTerm k = fun y ↦ dipHeight k * dipBump ((y - dipCenter k) / dipRadius k) from
    funext (dipTerm_eq_bump k)]
  have hlin : HasDerivAt (fun y : ℝ ↦ (y - dipCenter k) / dipRadius k) (dipRadius k)⁻¹ x := by
    simpa [div_eq_mul_inv] using
      ((hasDerivAt_id x).sub_const (dipCenter k)).div_const (dipRadius k)
  refine (((hasDerivAt_dipBump _).comp x hlin).const_mul (dipHeight k)).congr_deriv ?_
  dsimp [dipTermDeriv]; rw [dipHeight_def]
  have hr : dipRadius k ≠ 0 := (dipRadius_pos k).ne'
  field_simp

private lemma dipCenter_add_dipRadius_lt (k : ℕ) :
    dipCenter (k + 1) + dipRadius (k + 1) < dipCenter k - dipRadius k := by
  rw [dipCenter_def, dipCenter_def, dipRadius_def, dipRadius_def]
  have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ (k + 2) := by positivity
  have h1 : (1 / 4 : ℝ) ^ (k + 1) = 4 * (1 / 4 : ℝ) ^ (k + 2) := by
    rw [pow_succ' (1 / 4 : ℝ) (k + 1)]; ring
  have h2 : (1 / 4 : ℝ) ^ (k + 3) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (k + 2) := by
    rw [pow_succ' (1 / 4 : ℝ) (k + 2)]
  linarith

private lemma dipCenter_add_dipRadius_antitone :
    Antitone (fun k : ℕ ↦ dipCenter k + dipRadius k) :=
  antitone_nat_of_succ_le fun k ↦
    (dipCenter_add_dipRadius_lt k).le.trans (by linarith [dipRadius_pos k])

private lemma dipCenter_sub_dipRadius_pos (k : ℕ) : 0 < dipCenter k - dipRadius k := by
  rw [dipCenter_eq_four_mul]; linarith [dipRadius_pos k]

private lemma dipTerm_eq_zero_of_abs_ge {k : ℕ} {x : ℝ}
    (hx : dipRadius k ≤ |x - dipCenter k|) : dipTerm k x = 0 := by
  rw [dipTerm_def]; split_ifs with h <;> [exact absurd hx h.not_ge; rfl]

private lemma dipTermDeriv_eq_zero_of_abs_ge {k : ℕ} {x : ℝ}
    (hx : dipRadius k ≤ |x - dipCenter k|) : dipTermDeriv k x = 0 := by
  dsimp [dipTermDeriv, dipBumpDeriv]
  have h1 : 1 ≤ |(x - dipCenter k) / dipRadius k| := by
    rw [abs_div, abs_of_pos (dipRadius_pos k), le_div_iff₀ (dipRadius_pos k), one_mul]; exact hx
  rw [max_eq_left (by nlinarith [sq_abs ((x - dipCenter k) / dipRadius k)]), mul_zero, mul_zero]

private lemma dipTerm_eq_zero_of_mem_other {j k : ℕ} (hjk : j ≠ k) {x : ℝ}
    (hx : |x - dipCenter k| ≤ dipRadius k) : dipTerm j x = 0 ∧ dipTermDeriv j x = 0 := by
  have hx' := abs_le.mp hx
  have hj := dipRadius_pos j
  have hdisj : dipRadius j < |x - dipCenter j| := by
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have h1 := dipCenter_add_dipRadius_antitone hlt
      have h2 := dipCenter_add_dipRadius_lt j
      rw [abs_of_neg (by linarith)]; linarith
    · have h1 := dipCenter_add_dipRadius_antitone hgt
      have h2 := dipCenter_add_dipRadius_lt k
      rw [abs_of_pos (by linarith)]; linarith
  exact ⟨dipTerm_eq_zero_of_abs_ge hdisj.le, dipTermDeriv_eq_zero_of_abs_ge hdisj.le⟩

private lemma dipFn_eq_dipTerm_of_abs_le {k : ℕ} {x : ℝ}
    (hx : |x - dipCenter k| ≤ dipRadius k) : dipFn x = dipTerm k x :=
  (dipFn_def x).trans (tsum_eq_single k fun _ hj ↦ (dipTerm_eq_zero_of_mem_other hj hx).1)

private lemma dipFnDeriv_eq_dipTermDeriv_of_abs_le {k : ℕ} {x : ℝ}
    (hx : |x - dipCenter k| ≤ dipRadius k) : dipFnDeriv x = dipTermDeriv k x :=
  tsum_eq_single k fun _ hj ↦ (dipTerm_eq_zero_of_mem_other hj hx).2

private lemma dipFn_eq_zero_of_forall_ge {x : ℝ}
    (hx : ∀ k : ℕ, dipRadius k ≤ |x - dipCenter k|) : dipFn x = 0 := by
  rw [dipFn_def]; simp [dipTerm_eq_zero_of_abs_ge (hx _)]

private lemma dipFnDeriv_eq_zero_of_forall_ge {x : ℝ}
    (hx : ∀ k : ℕ, dipRadius k ≤ |x - dipCenter k|) : dipFnDeriv x = 0 := by
  dsimp [dipFnDeriv]; simp [dipTermDeriv_eq_zero_of_abs_ge (hx _)]

private lemma dipFn_nonpos (x : ℝ) : dipFn x ≤ 0 := by
  by_cases hex : ∃ k : ℕ, |x - dipCenter k| ≤ dipRadius k
  · obtain ⟨k, hk⟩ := hex
    rw [dipFn_eq_dipTerm_of_abs_le hk, dipTerm_def]
    split_ifs
    · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _)
    · exact le_rfl
  · push Not at hex; rw [dipFn_eq_zero_of_forall_ge fun k ↦ (hex k).le]

private lemma dipFn_eq_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) : dipFn x = 0 := by
  refine dipFn_eq_zero_of_forall_ge fun k ↦ ?_
  have hpos := dipCenter_sub_dipRadius_pos k; have hr := dipRadius_pos k
  rw [abs_of_neg (by linarith)]; linarith

private lemma abs_dipFn_le (x : ℝ) : |dipFn x| ≤ x ^ 2 / 9 := by
  by_cases hex : ∃ k : ℕ, |x - dipCenter k| ≤ dipRadius k
  · obtain ⟨k, hk⟩ := hex
    rw [dipFn_eq_dipTerm_of_abs_le hk, dipTerm_def]
    split_ifs
    · have hsq1 : ((x - dipCenter k) / dipRadius k) ^ 2 ≤ 1 := by
        rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_pos (dipRadius_pos k),
          div_le_one (dipRadius_pos k)]
        exact hk
      have hfac : (1 - ((x - dipCenter k) / dipRadius k) ^ 2) ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg ((x - dipCenter k) / dipRadius k)]
      have hdh : 0 ≤ dipHeight k := by rw [dipHeight_def]; positivity
      have habs : |-dipHeight k * (1 - ((x - dipCenter k) / dipRadius k) ^ 2) ^ 2| ≤
          dipHeight k := by
        rw [abs_mul, abs_neg, abs_of_nonneg hdh, abs_of_nonneg (sq_nonneg _)]
        exact (mul_le_mul_of_nonneg_left hfac hdh).trans (mul_one _).le
      have h3 : 3 * dipRadius k ≤ x := by
        have := (abs_le.mp hk).1; rw [dipCenter_eq_four_mul] at this; linarith
      have h9 : dipHeight k ≤ x ^ 2 / 9 := by rw [dipHeight_def]; nlinarith [dipRadius_pos k]
      exact habs.trans h9
    · rw [abs_zero]; positivity
  · push Not at hex; rw [dipFn_eq_zero_of_forall_ge fun k ↦ (hex k).le, abs_zero]; positivity

private lemma abs_dipFnDeriv_le (x : ℝ) : |dipFnDeriv x| ≤ 4 / 3 * |x| := by
  by_cases hex : ∃ k : ℕ, |x - dipCenter k| ≤ dipRadius k
  · obtain ⟨k, hk⟩ := hex
    rw [dipFnDeriv_eq_dipTermDeriv_of_abs_le hk]
    dsimp [dipTermDeriv, dipBumpDeriv]
    set u := (x - dipCenter k) / dipRadius k
    have hu : |u| ≤ 1 := by
      dsimp [u]
      rw [abs_div, abs_of_pos (dipRadius_pos k), div_le_one (dipRadius_pos k)]
      exact hk
    have hmax : 0 ≤ max 0 (1 - u ^ 2) ∧ max 0 (1 - u ^ 2) ≤ 1 :=
      ⟨le_max_left _ _, max_le (by norm_num) (by linarith [sq_nonneg u])⟩
    have hbd : |4 * u * max 0 (1 - u ^ 2)| ≤ 4 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg hmax.1]
      nlinarith [abs_nonneg u, abs_le.mp hu]
    have hx3 : 3 * dipRadius k ≤ |x| := by
      have : 3 * dipRadius k ≤ x := by
        have := (abs_le.mp hk).1; rw [dipCenter_eq_four_mul] at this; linarith
      exact this.trans (le_abs_self x)
    rw [abs_mul, abs_of_pos (dipRadius_pos k)]
    calc dipRadius k * |4 * u * max 0 (1 - u ^ 2)|
        ≤ dipRadius k * 4 := mul_le_mul_of_nonneg_left hbd (dipRadius_pos k).le
      _ ≤ (|x| / 3) * 4 := by linarith
      _ = 4 / 3 * |x| := by ring
  · push Not at hex; rw [dipFnDeriv_eq_zero_of_forall_ge fun k ↦ (hex k).le, abs_zero]; positivity

private lemma dipFn_eq_sum_of_gt {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ N : ℕ, ∀ x > x₀ / 2,
      dipFn x = ∑ k ∈ Finset.range N, dipTerm k x ∧
      dipFnDeriv x = ∑ k ∈ Finset.range N, dipTermDeriv k x := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < x₀ / 10)
    (by norm_num : (1 / 4 : ℝ) < 1)
  refine ⟨N, fun x hx ↦ ?_⟩
  have hvanish : ∀ k ∉ Finset.range N, dipTerm k x = 0 ∧ dipTermDeriv k x = 0 := fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    have hpow : (1 / 4 : ℝ) ^ k ≤ (1 / 4 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    have hsum_lt : dipCenter k + dipRadius k < x₀ / 2 := by
      rw [dipCenter_def, dipRadius_def]
      have h1 : (1 / 4 : ℝ) ^ (k + 1) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by
        rw [pow_succ' (1 / 4 : ℝ) k]
      have h2 : (1 / 4 : ℝ) ^ (k + 2) = (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ k := by
        rw [pow_succ' (1 / 4 : ℝ) (k + 1), h1]; ring
      linarith
    have hr := dipRadius_pos k
    have hge : dipRadius k ≤ |x - dipCenter k| := by rw [abs_of_pos (by linarith)]; linarith
    exact ⟨dipTerm_eq_zero_of_abs_ge hge, dipTermDeriv_eq_zero_of_abs_ge hge⟩
  exact ⟨(dipFn_def x).trans (tsum_eq_sum fun k hk ↦ (hvanish k hk).1),
    tsum_eq_sum fun k hk ↦ (hvanish k hk).2⟩

private lemma hasDerivAt_dipFn (x : ℝ) : HasDerivAt dipFn (dipFnDeriv x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : dipFn =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds hx) fun y hy ↦ dipFn_eq_zero_of_nonpos hy.le
    have hD0 : dipFnDeriv x = 0 := dipFnDeriv_eq_zero_of_forall_ge fun k ↦ by
      have hpos := dipCenter_sub_dipRadius_pos k; have hr := dipRadius_pos k
      rw [abs_of_neg (by linarith)]; linarith
    rw [hD0]; exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · have hD0 : dipFnDeriv 0 = 0 := by
      have h := abs_dipFnDeriv_le 0; rw [abs_zero, mul_zero, abs_nonpos_iff] at h; exact h
    have h0 : dipFn 0 = 0 := dipFn_eq_zero_of_nonpos le_rfl
    rw [hD0, hasDerivAt_iff_tendsto_slope]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (g := fun y ↦ |y| / 9) (fun _ ↦ norm_nonneg _) (fun y ↦ ?_) ?_)
    · change ‖(y - 0)⁻¹ * (dipFn y - dipFn 0)‖ ≤ |y| / 9
      rw [h0, sub_zero, sub_zero, norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hy : y = 0
      · subst hy; simp
      · rw [inv_mul_le_iff₀ (abs_pos.mpr hy)]
        calc |dipFn y| ≤ y ^ 2 / 9 := abs_dipFn_le y
          _ = |y| * (|y| / 9) := by rw [← sq_abs y]; ring
    · have hc : Continuous (fun y : ℝ ↦ |y| / 9) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · obtain ⟨N, hN⟩ := dipFn_eq_sum_of_gt hx
    have hev : dipFn =ᶠ[𝓝 x] fun y ↦ ∑ k ∈ Finset.range N, dipTerm k y :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (by linarith : x / 2 < x)) fun y hy ↦
        (hN y hy).1
    rw [(hN x (by linarith)).2]
    exact (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range N) ↦
      hasDerivAt_dipTerm k x).congr_of_eventuallyEq hev

private lemma contDiff_dipFn : ContDiff ℝ 1 dipFn := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_dipFn x).differentiableAt, ?_⟩
  rw [show deriv dipFn = dipFnDeriv from funext fun x ↦ (hasDerivAt_dipFn x).deriv,
    continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : dipFnDeriv =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds hx) fun y hy ↦
        dipFnDeriv_eq_zero_of_forall_ge fun k ↦ by
          change y < 0 at hy
          have hpos := dipCenter_sub_dipRadius_pos k; have hr := dipRadius_pos k
          rw [abs_of_neg (by linarith)]; linarith
    exact continuousAt_const.congr hev.symm
  · have hD0 : dipFnDeriv 0 = 0 := by
      have h := abs_dipFnDeriv_le 0; rw [abs_zero, mul_zero, abs_nonpos_iff] at h; exact h
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨3 * ε / 4, by linarith, fun y hy ↦ ?_⟩
    rw [Real.dist_eq, hD0, sub_zero]; rw [Real.dist_eq, sub_zero] at hy
    calc |dipFnDeriv y| ≤ 4 / 3 * |y| := abs_dipFnDeriv_le y
      _ < 4 / 3 * (3 * ε / 4) := by linarith
      _ = ε := by ring
  · obtain ⟨N, hN⟩ := dipFn_eq_sum_of_gt hx
    have hev : dipFnDeriv =ᶠ[𝓝 x] fun y ↦ ∑ k ∈ Finset.range N, dipTermDeriv k y :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (by linarith : x / 2 < x)) fun y hy ↦
        (hN y hy).2
    have hcont_term : ∀ k : ℕ, Continuous (dipTermDeriv k) := fun k ↦ by
      change Continuous (fun t ↦ dipRadius k * dipBumpDeriv ((t - dipCenter k) / dipRadius k))
      dsimp [dipBumpDeriv]; fun_prop
    have hcont_sum : Continuous (fun y ↦ ∑ k ∈ Finset.range N, dipTermDeriv k y) := by fun_prop
    exact hcont_sum.continuousAt.congr hev.symm

private lemma dipFn_at_dipCenter (k : ℕ) : dipFn (dipCenter k) = -dipHeight k := by
  rw [dipFn_eq_dipTerm_of_abs_le (by rw [sub_self, abs_zero]; exact (dipRadius_pos k).le),
    dipTerm_def, sub_self, abs_zero]
  split_ifs with h <;> [simp [zero_div]; exact absurd (dipRadius_pos k) h]

private lemma dipFn_at_dipEdge_add (k : ℕ) : dipFn (dipCenter k + dipRadius k) = 0 := by
  rw [dipFn_eq_dipTerm_of_abs_le (by rw [add_sub_cancel_left, abs_of_pos (dipRadius_pos k)]),
    dipTerm_def, add_sub_cancel_left, abs_of_pos (dipRadius_pos k)]
  split_ifs with h <;> [exact absurd h (lt_irrefl _); rfl]

private lemma dipFn_at_dipEdge_sub (k : ℕ) : dipFn (dipCenter k - dipRadius k) = 0 := by
  rw [dipFn_eq_dipTerm_of_abs_le (by
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos (dipRadius_pos k)]), dipTerm_def,
    sub_sub_cancel_left, abs_neg, abs_of_pos (dipRadius_pos k)]
  split_ifs with h <;> [exact absurd h (lt_irrefl _); rfl]

private lemma dipFn_symm_on_dip (k : ℕ) {t : ℝ} (ht : |t - dipCenter k| ≤ dipRadius k) :
    dipFn (2 * dipCenter k - t) = dipFn t := by
  have ht' : |(2 * dipCenter k - t) - dipCenter k| ≤ dipRadius k := by
    rw [show (2 * dipCenter k - t) - dipCenter k = -(t - dipCenter k) by ring, abs_neg]; exact ht
  rw [dipFn_eq_dipTerm_of_abs_le ht', dipFn_eq_dipTerm_of_abs_le ht, dipTerm_def, dipTerm_def]
  rw [show (2 * dipCenter k - t) - dipCenter k = -(t - dipCenter k) by ring, abs_neg]
  split_ifs <;> ring_nf

private lemma dipFnDeriv_at_dipCenter (k : ℕ) : dipFnDeriv (dipCenter k) = 0 := by
  rw [dipFnDeriv_eq_dipTermDeriv_of_abs_le
    (by rw [sub_self, abs_zero]; exact (dipRadius_pos k).le)]
  dsimp [dipTermDeriv, dipBumpDeriv]; simp

private lemma dip_closest_side_bound {k : ℕ} {u s : ℝ} (hs : s = -1 ∨ s = 1)
    (hu_pos : 0 < s * (u - dipCenter k)) (hu_lt : |u - dipCenter k| < dipRadius k) :
    let X : Set (PseudoEuclid 2 0) := {x | x 1 = dipFn (x 0)}
    let x := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![u, 1]
    dipRadius k / 2 < s * (closestPoint X x 0 - dipCenter k) := by
  intro X x
  have hδ : 0 < dipRadius k := dipRadius_pos k
  let e : PseudoEuclid 2 0 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![dipCenter k + s * dipRadius k, 0]
  have heX : e ∈ X := by
    change (0 : ℝ) = dipFn (dipCenter k + s * dipRadius k)
    rcases hs with rfl | rfl
    · simpa [sub_eq_add_neg] using (dipFn_at_dipEdge_sub k).symm
    · simpa using (dipFn_at_dipEdge_add k).symm
  have hXc : IsClosed X := isClosed_eq (EuclideanSpace.proj 1).continuous
    (contDiff_dipFn.continuous.comp (EuclideanSpace.proj 0).continuous)
  have h0X : (0 : PseudoEuclid 2 0) ∈ X := by
    change (0 : ℝ) = dipFn 0; exact (dipFn_eq_zero_of_nonpos le_rfl).symm
  have hLip : IsPseudoLipschitz 0 X := by
    refine isPseudoLipschitz_iff.mpr ⟨le_rfl, fun a b _ _ ↦ ?_⟩
    rw [rightNorm_def]
    have h0 : (EuclideanSpace.equiv (Fin 0) ℝ).symm
        (fun j ↦ (a - b) (Fin.natAdd 2 j)) = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero, zero_mul]
  have hy := closestPoint_mem
    (nonempty_closestPoints_of_isPseudoLipschitz hXc ⟨0, h0X⟩ hLip zero_lt_one x)
  set t := closestPoint X x 0
  have hy1 : closestPoint X x 1 = dipFn t := (mem_closestPoints_iff.mp hy).1
  have hle_e := (mem_closestPoints_iff.mp hy).2 e heX
  rw [pseudoQuad_20_sub, pseudoQuad_20_sub, hy1] at hle_e
  change (t - u) ^ 2 + (dipFn t - 1) ^ 2 ≤ (dipCenter k + s * dipRadius k - u) ^ 2 + (0 - 1) ^ 2
    at hle_e
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have he_lt : (dipCenter k + s * dipRadius k - u) ^ 2 + (0 - 1) ^ 2 < dipRadius k ^ 2 + 1 := by
    have h1 : (dipCenter k + s * dipRadius k - u) ^ 2 =
        (dipRadius k - s * (u - dipCenter k)) ^ 2 := by
      have : s * (dipCenter k + s * dipRadius k - u) = dipRadius k - s * (u - dipCenter k) := by
        calc s * (dipCenter k + s * dipRadius k - u)
            = s ^ 2 * dipRadius k - s * (u - dipCenter k) := by ring
          _ = dipRadius k - s * (u - dipCenter k) := by rw [hs2, one_mul]
      calc (dipCenter k + s * dipRadius k - u) ^ 2
          = s ^ 2 * (dipCenter k + s * dipRadius k - u) ^ 2 := by rw [hs2, one_mul]
        _ = (s * (dipCenter k + s * dipRadius k - u)) ^ 2 := by ring
        _ = (dipRadius k - s * (u - dipCenter k)) ^ 2 := by rw [this]
    have h2 : s * (u - dipCenter k) < dipRadius k := by
      have : s * (u - dipCenter k) ≤ |u - dipCenter k| := by
        rcases hs with rfl | rfl
        · simpa using neg_le_abs (u - dipCenter k)
        · simpa using le_abs_self (u - dipCenter k)
      exact this.trans_lt hu_lt
    rw [h1]; nlinarith
  have hs_nonneg : 0 ≤ s * (t - dipCenter k) := by
    by_contra hneg
    have htu_neg : (t - dipCenter k) * (u - dipCenter k) < 0 := by
      have hmul : (s * (t - dipCenter k)) * (s * (u - dipCenter k)) < 0 :=
        mul_neg_of_neg_of_pos (not_le.mp hneg) hu_pos
      have : (s * (t - dipCenter k)) * (s * (u - dipCenter k)) =
          s ^ 2 * ((t - dipCenter k) * (u - dipCenter k)) := by ring
      rw [this, hs2, one_mul] at hmul; exact hmul
    by_cases htc_rad : |t - dipCenter k| ≤ dipRadius k
    · let t' := 2 * dipCenter k - t
      have hle_q' := (mem_closestPoints_iff.mp hy).2
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![t', dipFn t']) rfl
      rw [pseudoQuad_20_sub, pseudoQuad_20_sub, hy1] at hle_q'
      change (t - u) ^ 2 + (dipFn t - 1) ^ 2 ≤ (t' - u) ^ 2 + (dipFn t' - 1) ^ 2 at hle_q'
      rw [dipFn_symm_on_dip k htc_rad] at hle_q'
      have : (t - u) ^ 2 - (t' - u) ^ 2 = -4 * ((t - dipCenter k) * (u - dipCenter k)) := by
        dsimp [t']; ring
      linarith
    · have hgt_rad : dipRadius k < |t - dipCenter k| := not_le.mp htc_rad
      have hsq : |t - u| ^ 2 =
          |t - dipCenter k| ^ 2 + |u - dipCenter k| ^ 2 -
            2 * ((t - dipCenter k) * (u - dipCenter k)) := by
        rw [sq_abs, sq_abs, sq_abs]; ring
      have h1 : dipRadius k ^ 2 < (t - u) ^ 2 := by
        rw [← sq_abs (t - u), hsq]; nlinarith [sq_nonneg |u - dipCenter k|]
      have h2 : 1 ≤ (dipFn t - 1) ^ 2 := by nlinarith [dipFn_nonpos t, sq_nonneg (dipFn t)]
      linarith
  have ht_not_mid : ¬ |t - dipCenter k| ≤ dipRadius k / 2 := fun hmid ↦ by
    have ht_rad : |t - dipCenter k| ≤ dipRadius k := hmid.trans (by linarith)
    have ht_lt : |t - dipCenter k| < dipRadius k := hmid.trans_lt (by linarith)
    have hterm_t : dipTerm k t =
        -dipHeight k * (1 - ((t - dipCenter k) / dipRadius k) ^ 2) ^ 2 := by
      rw [dipTerm_def]; split_ifs; rfl
    rw [dipFn_eq_dipTerm_of_abs_le ht_rad, hterm_t] at hle_e
    have hquot_abs : |(t - dipCenter k) / dipRadius k| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hδ, div_le_iff₀ hδ]; linarith
    have hquot : ((t - dipCenter k) / dipRadius k) ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs ((t - dipCenter k) / dipRadius k)]
      nlinarith [abs_nonneg ((t - dipCenter k) / dipRadius k)]
    have hfac : 9 / 16 ≤ (1 - ((t - dipCenter k) / dipRadius k) ^ 2) ^ 2 := by nlinarith
    set A := -dipHeight k * (1 - ((t - dipCenter k) / dipRadius k) ^ 2) ^ 2
    have hdip : dipRadius k ^ 2 * (9 / 16) ≤ -A := by
      have : 0 ≤ dipHeight k := sq_nonneg (dipRadius k)
      have : dipHeight k * (9 / 16) ≤ -A := by dsimp [A]; nlinarith
      rwa [dipHeight_def] at this
    have hA_sq : (1 + dipRadius k ^ 2 * (9 / 16)) ^ 2 ≤ (A - 1) ^ 2 := by
      rw [show (A - 1) ^ 2 = (1 - A) ^ 2 by ring]; nlinarith [sq_nonneg (dipRadius k)]
    have hD4 : 0 < dipRadius k ^ 4 := pow_pos hδ 4
    have hD_sq : dipRadius k ^ 2 + 1 < (1 + dipRadius k ^ 2 * (9 / 16)) ^ 2 := by
      nlinarith [sq_pos_of_pos hδ]
    linarith [sq_nonneg (t - u)]
  have hgt_half : dipRadius k / 2 < |t - dipCenter k| := not_le.mp ht_not_mid
  have hsame : |s * (t - dipCenter k)| = s * (t - dipCenter k) := abs_of_nonneg hs_nonneg
  have habs_s : |s * (t - dipCenter k)| = |t - dipCenter k| := by
    rw [abs_mul]; rcases hs with rfl | rfl <;> simp
  linarith

/-- **Erratum 6a (`main.tex:381-386`, Theorem 6.3, $L = 0$)**: Even for a $C^1$ hypersurface
graph $X = \{(x, \mathrm{dipFn}(x))\} \subset \mathbb{R}_{(2,0)}$ ($L = 0 < 1$) and
$a = (0, 1) \in \overline{M_X} \setminus M_X$ with $m(a) = (0, 0) \in Reg_1^1 X$ and
transversal hypersurface $\Gamma = \{x_1 = 1\}$, every neighborhood $S = B(a, r) \cap \Gamma$
meets $M_X$, `closestPoint X '' S` fails to be open in $X$ and in $Reg_1^1 X$, `closestPoint X` is
discontinuous on $S$, and no homeomorphism $S \simeq_t m(S)$ exists. -/
theorem erratum_hypersurface_not_in_closure_medialAxis :
    let X : Set (PseudoEuclid 2 0) := {x | x 1 = dipFn (x 0)}
    let a : PseudoEuclid 2 0 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
    let Γ : Set (PseudoEuclid 2 0) := {x | x 1 = 1}
    IsClosed X ∧ X.Nonempty ∧ IsPseudoLipschitz 0 X ∧ (0 : ℝ) < 1 ∧
      closestPoints X a = {0} ∧ a ∉ medialAxis X ∧ closestPoint X a = 0 ∧
      a ∈ closure (medialAxis X) ∧
      (0 : PseudoEuclid 2 0) ∈ regSet 1 1 X ∧
      a ∈ regSet 1 1 Γ ∧
      a - closestPoint X a ∉ submanifoldTangentSubspace 𝓘(ℝ, PseudoEuclid 2 0) Γ a ∧
      ∀ r > 0, let S := Metric.ball a r ∩ Γ
        (S ∩ medialAxis X).Nonempty ∧
        ¬ IsOpen (Subtype.val ⁻¹' (closestPoint X '' S) : Set X) ∧
        ¬ IsOpen (Subtype.val ⁻¹' (closestPoint X '' S) : Set (regSet 1 1 X)) ∧
        ¬ ContinuousOn (closestPoint X) S ∧
        ¬ ∃ e : S ≃ₜ (closestPoint X '' S),
          ∀ x : S, (e x : PseudoEuclid 2 0) = closestPoint X x := by
  intro X a Γ
  have hXc : IsClosed X := isClosed_eq (EuclideanSpace.proj 1).continuous
    (contDiff_dipFn.continuous.comp (EuclideanSpace.proj 0).continuous)
  have h0X : (0 : PseudoEuclid 2 0) ∈ X := by
    change (0 : ℝ) = dipFn 0; exact (dipFn_eq_zero_of_nonpos le_rfl).symm
  have hLip : IsPseudoLipschitz 0 X := by
    refine isPseudoLipschitz_iff.mpr ⟨le_rfl, fun x y _ _ ↦ ?_⟩
    rw [rightNorm_def]
    have h0 : (EuclideanSpace.equiv (Fin 0) ℝ).symm
        (fun j ↦ (x - y) (Fin.natAdd 2 j)) = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero, zero_mul]
  have hcp_a : closestPoints X a = {0} := by
    ext x
    simp only [mem_closestPoints_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hxX, hmin⟩
      have hle := hmin 0 h0X
      rw [pseudoQuad_20_sub, pseudoQuad_20_sub] at hle
      have hx1 : x 1 = dipFn (x 0) := hxX
      change (x 0 - 0) ^ 2 + (x 1 - 1) ^ 2 ≤ (0 - 0) ^ 2 + (0 - 1) ^ 2 at hle
      rw [hx1] at hle
      have hx0_zero : x 0 = 0 := by
        nlinarith [dipFn_nonpos (x 0), sq_nonneg (x 0), sq_nonneg (dipFn (x 0))]
      ext i; fin_cases i
      · exact hx0_zero
      · exact hx1.trans (hx0_zero ▸ dipFn_eq_zero_of_nonpos le_rfl)
    · rintro rfl
      refine ⟨h0X, fun q hq ↦ ?_⟩
      rw [pseudoQuad_20_sub, pseudoQuad_20_sub]
      have hq1 : q 1 = dipFn (q 0) := hq
      change (0 - 0) ^ 2 + (0 - 1) ^ 2 ≤ (q 0 - 0) ^ 2 + (q 1 - 1) ^ 2
      rw [hq1]
      nlinarith [dipFn_nonpos (q 0), sq_nonneg (q 0), sq_nonneg (dipFn (q 0))]
  have ha_not_M : a ∉ medialAxis X := fun hM ↦ by
    rcases mem_medialAxis_iff.mp hM with ⟨x, hx, y, hy, hxy⟩
    rw [hcp_a, mem_singleton_iff] at hx hy; exact hxy (hx.trans hy.symm)
  have hcp_pt_a : closestPoint X a = 0 := by
    have hmem := closestPoint_mem (by rw [hcp_a]; exact singleton_nonempty 0)
    rwa [hcp_a, mem_singleton_iff] at hmem
  let pk : ℕ → PseudoEuclid 2 0 := fun k ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![dipCenter k, 1]
  have hpk_med : ∀ k : ℕ, pk k ∈ medialAxis X := fun k ↦ by
    obtain ⟨y, hy⟩ :=
      nonempty_closestPoints_of_isPseudoLipschitz hXc ⟨0, h0X⟩ hLip zero_lt_one (pk k)
    have hy_dip : y 1 = dipFn (y 0) := (mem_closestPoints_iff.mp hy).1
    let edge : PseudoEuclid 2 0 :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![dipCenter k + dipRadius k, 0]
    have hle_edge := (mem_closestPoints_iff.mp hy).2 edge (by
      change (0 : ℝ) = dipFn (dipCenter k + dipRadius k); exact (dipFn_at_dipEdge_add k).symm)
    rw [pseudoQuad_20_sub, pseudoQuad_20_sub, hy_dip] at hle_edge
    change (y 0 - dipCenter k) ^ 2 + (dipFn (y 0) - 1) ^ 2 ≤
      (dipCenter k + dipRadius k - dipCenter k) ^ 2 + (0 - 1) ^ 2 at hle_edge
    have hle_sum : (y 0 - dipCenter k) ^ 2 + (dipFn (y 0) - 1) ^ 2 ≤ dipRadius k ^ 2 + 1 := by
      linarith
    have hy_in : |y 0 - dipCenter k| ≤ dipRadius k := by
      have h1 : 1 ≤ (dipFn (y 0) - 1) ^ 2 := by
        nlinarith [dipFn_nonpos (y 0), sq_nonneg (dipFn (y 0))]
      have hsq : (y 0 - dipCenter k) ^ 2 ≤ dipRadius k ^ 2 := by linarith
      nlinarith [abs_nonneg (y 0 - dipCenter k), dipRadius_pos k, sq_abs (y 0 - dipCenter k)]
    have hy_ne_c : y 0 ≠ dipCenter k := fun hceq ↦ by
      rw [hceq, sub_self, zero_pow two_ne_zero, zero_add, dipFn_at_dipCenter] at hle_sum
      have hdpos : 0 < dipHeight k := sq_pos_of_pos (dipRadius_pos k)
      rw [dipHeight_def] at hle_sum hdpos; nlinarith
    let y' : PseudoEuclid 2 0 := (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![2 * dipCenter k - y 0, dipFn (2 * dipCenter k - y 0)]
    have hy'_symm : dipFn (2 * dipCenter k - y 0) = dipFn (y 0) := dipFn_symm_on_dip k hy_in
    have hy'_eqQ : pseudoQuad 2 0 (y' - pk k) = pseudoQuad 2 0 (y - pk k) := by
      rw [pseudoQuad_20_sub, pseudoQuad_20_sub]
      change ((2 * dipCenter k - y 0) - dipCenter k) ^ 2 +
          (dipFn (2 * dipCenter k - y 0) - 1) ^ 2 = (y 0 - dipCenter k) ^ 2 + (y 1 - 1) ^ 2
      rw [hy'_symm, hy_dip]; ring
    have hy'_cp : y' ∈ closestPoints X (pk k) :=
      mem_closestPoints_iff.mpr ⟨rfl, fun q hq ↦ hy'_eqQ ▸ (mem_closestPoints_iff.mp hy).2 q hq⟩
    have hy'_ne : y ≠ y' := fun h ↦ by
      have := congrArg (fun v : PseudoEuclid 2 0 ↦ v 0) h
      change y 0 = 2 * dipCenter k - y 0 at this; exact hy_ne_c (by linarith)
    exact mem_medialAxis_iff.mpr ⟨y, hy, y', hy'_cp, hy'_ne⟩
  have hc_lim : Tendsto dipCenter atTop (𝓝 (0 : ℝ)) := by
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    rw [show dipCenter = fun k ↦ (1 / 4 : ℝ) ^ (k + 1) from funext dipCenter_def]
    exact hpow.comp (tendsto_add_atTop_nat 1)
  have hpk_lim : Tendsto pk atTop (𝓝 a) := by
    have hvec : Tendsto (fun k ↦ ![dipCenter k, (1 : ℝ)]) atTop (𝓝 ![0, 1]) := by
      rw [tendsto_pi_nhds]; intro i; fin_cases i <;> [exact hc_lim; exact tendsto_const_nhds]
    exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.tendsto _).comp hvec
  have ha_cl : a ∈ closure (medialAxis X) :=
    mem_closure_of_tendsto hpk_lim (Eventually.of_forall hpk_med)
  have hX_reg := regSet_graph_one (l := 2) (p := 0) rfl contDiff_dipFn
  have h0_reg : (0 : PseudoEuclid 2 0) ∈ regSet 1 1 X := hX_reg 0 h0X
  have ha_Γ_reg : a ∈ regSet 1 1 Γ := regSet_graph_one (l := 2) (p := 0) rfl contDiff_const a rfl
  have htransv :
      a - closestPoint X a ∉ submanifoldTangentSubspace 𝓘(ℝ, PseudoEuclid 2 0) Γ a := by
    rw [hcp_pt_a, sub_zero]
    exact notMem_tangentSubspace_horiz_of_coord_ne rfl 1 a a rfl
      (by change (1 : ℝ) ≠ 0; exact one_ne_zero)
  refine ⟨hXc, ⟨0, h0X⟩, hLip, zero_lt_one, hcp_a, ha_not_M, hcp_pt_a, ha_cl, h0_reg,
    ha_Γ_reg, htransv, fun r hr ↦ ?_⟩
  let S : Set (PseudoEuclid 2 0) := Metric.ball a r ∩ Γ
  obtain ⟨k₀, hk₀⟩ := (hpk_lim.eventually (Metric.ball_mem_nhds a hr)).exists
  have hpk₀_S : pk k₀ ∈ S := ⟨hk₀, rfl⟩
  let qk : ℕ → PseudoEuclid 2 0 := fun k ↦
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![dipCenter k, dipFn (dipCenter k)]
  have hqk_X : ∀ k : ℕ, qk k ∈ X := fun _ ↦ rfl
  have hqk_reg : ∀ k : ℕ, qk k ∈ regSet 1 1 X := fun k ↦ hX_reg (qk k) (hqk_X k)
  have hqk_not_cp : ∀ k : ℕ, qk k ∉ closestPoint X '' S := by
    rintro k ⟨x, hxS, hxq⟩
    have hx_mem := closestPoint_mem
      (nonempty_closestPoints_of_isPseudoLipschitz hXc ⟨0, h0X⟩ hLip zero_lt_one x)
    rw [hxq] at hx_mem
    let φ : ℝ → ℝ := fun t ↦ (t - x 0) ^ 2 + (dipFn t - 1) ^ 2
    have hφ_min : IsMinOn φ Set.univ (dipCenter k) := fun t _ ↦ by
      have hle := (mem_closestPoints_iff.mp hx_mem).2
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![t, dipFn t]) rfl
      rw [pseudoQuad_20_sub, pseudoQuad_20_sub] at hle
      have hx1 : x 1 = 1 := hxS.2
      dsimp [φ]; simpa [qk, hx1] using hle
    have hφ_deriv : HasDerivAt φ (2 * (dipCenter k - x 0)) (dipCenter k) := by
      have h1 :
          HasDerivAt (fun t : ℝ ↦ (t - x 0) ^ 2) (2 * (dipCenter k - x 0)) (dipCenter k) := by
        simpa using ((hasDerivAt_id (dipCenter k)).sub_const (x 0)).fun_pow 2
      have h2 : HasDerivAt (fun t : ℝ ↦ (dipFn t - 1) ^ 2) 0 (dipCenter k) := by
        have hd := ((hasDerivAt_dipFn (dipCenter k)).sub_const 1).fun_pow 2
        rw [dipFnDeriv_at_dipCenter k] at hd; simpa using hd
      simpa using h1.fun_add h2
    have hx0_eq : x 0 = dipCenter k := by
      linarith [(hφ_min.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero hφ_deriv]
    have hx_eq : x = pk k := by ext i; fin_cases i; exacts [hx0_eq, hxS.2]
    rw [hx_eq] at hx_mem
    have hle_edge := (mem_closestPoints_iff.mp hx_mem).2
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![dipCenter k + dipRadius k, 0]) (by
        change (0 : ℝ) = dipFn (dipCenter k + dipRadius k); exact (dipFn_at_dipEdge_add k).symm)
    rw [pseudoQuad_20_sub, pseudoQuad_20_sub] at hle_edge
    change (dipCenter k - dipCenter k) ^ 2 + (dipFn (dipCenter k) - 1) ^ 2 ≤
      (dipCenter k + dipRadius k - dipCenter k) ^ 2 + (0 - 1) ^ 2 at hle_edge
    rw [dipFn_at_dipCenter k, dipHeight_def] at hle_edge
    nlinarith [sq_pos_of_pos (dipRadius_pos k)]
  have hqk_lim : Tendsto qk atTop (𝓝 (0 : PseudoEuclid 2 0)) := by
    have hh_lim : Tendsto (fun k ↦ -dipHeight k) atTop (𝓝 (0 : ℝ)) := by
      have hpow : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hr : Tendsto dipRadius atTop (𝓝 (0 : ℝ)) := by
        rw [show dipRadius = fun k ↦ (1 / 4 : ℝ) ^ (k + 2) from funext dipRadius_def]
        exact hpow.comp (tendsto_add_atTop_nat 2)
      rw [show (fun k ↦ -dipHeight k) = fun k ↦ -(dipRadius k ^ 2) from
        funext fun k ↦ by rw [dipHeight_def]]
      simpa using (hr.pow 2).neg
    have hvec : Tendsto (fun k ↦ ![dipCenter k, -dipHeight k]) atTop (𝓝 ![0, 0]) := by
      rw [tendsto_pi_nhds]; intro i; fin_cases i <;> [exact hc_lim; exact hh_lim]
    have hsymm := ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.tendsto _).comp hvec
    rw [show (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0] = (0 : PseudoEuclid 2 0) from by
      ext i; fin_cases i <;> rfl] at hsymm
    refine hsymm.congr fun k ↦ ?_
    ext i; fin_cases i <;> [rfl; exact (dipFn_at_dipCenter k).symm]
  have h0_im : (0 : PseudoEuclid 2 0) ∈ closestPoint X '' S :=
    ⟨a, ⟨Metric.mem_ball_self hr, rfl⟩, hcp_pt_a⟩
  have hnot_open_X : ¬ IsOpen (Subtype.val ⁻¹' (closestPoint X '' S) : Set X) :=
    not_isOpen_preimage_of_tendsto hqk_X h0X h0_im hqk_lim (Eventually.of_forall hqk_not_cp)
  have hnot_open_reg : ¬ IsOpen (Subtype.val ⁻¹' (closestPoint X '' S) : Set (regSet 1 1 X)) :=
    not_isOpen_preimage_of_tendsto hqk_reg h0_reg h0_im hqk_lim (Eventually.of_forall hqk_not_cp)
  have hnot_cont : ¬ ContinuousOn (closestPoint X) S := by
    intro hcont_S
    have hdist_pk : dist (pk k₀) a < r := Metric.mem_ball.mp hpk₀_S.1
    obtain ⟨η, hη, hball_η⟩ :=
      Metric.continuousWithinAt_iff.mp (hcont_S (pk k₀) hpk₀_S)
        (dipRadius k₀ / 2) (half_pos (dipRadius_pos k₀))
    let m₀ : ℝ := min (r - dist (pk k₀) a) (min (dipRadius k₀) η)
    have hm₀ : 0 < m₀ := lt_min (sub_pos.mpr hdist_pk) (lt_min (dipRadius_pos k₀) hη)
    let δ' : ℝ := m₀ / 2
    have hδ'_pos : 0 < δ' := half_pos hm₀
    have hδ'_rad : δ' < dipRadius k₀ :=
      (half_lt_self hm₀).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hδ'_η : δ' < η :=
      (half_lt_self hm₀).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hδ'_r : δ' < r - dist (pk k₀) a := (half_lt_self hm₀).trans_le (min_le_left _ _)
    let xs : ℝ → PseudoEuclid 2 0 := fun s ↦
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![dipCenter k₀ + s * δ', 1]
    have hpt : ∀ s : ℝ, s = -1 ∨ s = 1 →
        xs s ∈ S ∧ dist (xs s) (pk k₀) < η ∧
          dipRadius k₀ / 2 < s * (closestPoint X (xs s) 0 - dipCenter k₀) := fun s hs ↦ by
      have hdist : dist (xs s) (pk k₀) = δ' := by
        rw [dist_eq_norm, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
        have h0 : xs s 0 - pk k₀ 0 = s * δ' := by
          change (dipCenter k₀ + s * δ') - dipCenter k₀ = s * δ'; ring
        have h1 : xs s 1 - pk k₀ 1 = 0 := by change (1 : ℝ) - 1 = 0; ring
        have hs_abs : |s * δ'| = δ' := by
          rw [abs_mul, abs_of_pos hδ'_pos]; rcases hs with rfl | rfl <;> simp
        simp only [Real.norm_eq_abs, PiLp.sub_apply, h0, h1, hs_abs, abs_zero,
          zero_pow two_ne_zero, add_zero, Real.sqrt_sq hδ'_pos.le]
      have hxS : xs s ∈ S :=
        ⟨Metric.mem_ball.mpr (by linarith [dist_triangle (xs s) (pk k₀) a]), rfl⟩
      have hside := dip_closest_side_bound (k := k₀) (u := dipCenter k₀ + s * δ') (s := s) hs
        (by
          have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
          calc 0 < δ' := hδ'_pos
            _ = s ^ 2 * δ' := by rw [hs2, one_mul]
            _ = s * ((dipCenter k₀ + s * δ') - dipCenter k₀) := by ring)
        (by
          rw [add_sub_cancel_left, abs_mul, abs_of_pos hδ'_pos]
          rcases hs with rfl | rfl <;> simpa using hδ'_rad)
      exact ⟨hxS, hdist.symm ▸ hδ'_η, hside⟩
    obtain ⟨hxL_S, hdistL, hyL⟩ := hpt (-1) (Or.inl rfl)
    obtain ⟨hxR_S, hdistR, hyR⟩ := hpt 1 (Or.inr rfl)
    have hL1 := (abs_lt.mp (coord_abs_sub_lt_of_mem_ball (hball_η hxL_S hdistL) 0)).1
    have hR2 := (abs_lt.mp (coord_abs_sub_lt_of_mem_ball (hball_η hxR_S hdistR) 0)).2
    dsimp [xs] at hyL hyR; linarith
  refine ⟨⟨pk k₀, hpk₀_S, hpk_med k₀⟩, hnot_open_X, hnot_open_reg, hnot_cont,
    fun ⟨e, he⟩ ↦ hnot_cont ?_⟩
  rw [continuousOn_iff_continuous_domRestrict,
    show S.domRestrict (closestPoint X) = fun x : S ↦ (e x : PseudoEuclid 2 0) from
      funext fun x ↦ (he x).symm]
  exact continuous_subtype_val.comp e.continuous

/-! #### Part 6b: `L = 1` Hypersurface with `a ∉ closure (medialAxis X)` -/

/-- **Erratum 6b (`main.tex:381-386`, Theorem 6.3, $L = 1$)**: For the closed, acausal,
$1$-pseudo-Lipschitz curve
$X = \{(t, \sqrt{t^2 + (1 + t^2)^{-1}}) \mid t \in \mathbb{R}\} \subset \mathbb{R}_{(1,1)}$,
$a = (0, 0) \notin \overline{M_X}$, $m(a) = (0, 1) \in Reg_1^1 X$, and $\Gamma = \{x_1 = 0\}$ is
transversal to $a - m(a)$, yet for every $r > 0$ and $S = B(a, r) \cap \Gamma$, $m(x) = \emptyset$
on $S \setminus \{0\}$, `closestPoint X` is non-injective on $S$, its image fails to be open in
$X$ and $Reg_1^1 X$, and no homeomorphism $S \simeq_t m(S)$ exists. -/
theorem erratum_hypersurface_L_eq_one :
    let X : Set (PseudoEuclid 1 1) := {x | x 1 = Real.sqrt (x 0 ^ 2 + (1 + x 0 ^ 2)⁻¹)}
    let a : PseudoEuclid 1 1 := 0
    let Γ : Set (PseudoEuclid 1 1) := {x | x 1 = 0}
    IsClosed X ∧ X.Nonempty ∧ IsAcausal X ∧ IsPseudoLipschitz 1 X ∧
      a ∉ closure (medialAxis X) ∧
      closestPoints X a = {(EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]} ∧
      closestPoint X a = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1] ∧
      closestPoint X a ∈ regSet 1 1 X ∧
      a ∈ regSet 1 1 Γ ∧
      a - closestPoint X a ∉ submanifoldTangentSubspace 𝓘(ℝ, PseudoEuclid 1 1) Γ a ∧
      ∀ r > 0, let S := Metric.ball a r ∩ Γ
        (∀ x ∈ S, x ≠ a → closestPoints X x = ∅) ∧
        ¬ InjOn (closestPoint X) S ∧
        ¬ IsOpen (Subtype.val ⁻¹' (closestPoint X '' S) : Set X) ∧
        ¬ IsOpen (Subtype.val ⁻¹' (closestPoint X '' S) : Set (regSet 1 1 X)) ∧
        ¬ ∃ e : S ≃ₜ (closestPoint X '' S),
          ∀ x : S, (e x : PseudoEuclid 1 1) = closestPoint X x := by
  intro X a Γ
  obtain ⟨hXc, hXne, _, hAcausal, hLip, _, ha_not_cl⟩ := erratum_centralSet_L_eq_one
  let p₀ : PseudoEuclid 1 1 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
  have hp₀X : p₀ ∈ X := by change (1 : ℝ) = acausalL1Fn 0; simp [acausalL1Fn]
  have hcp_0 : closestPoints X a = {p₀} := by
    ext q
    simp only [mem_closestPoints_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hqX, hmin⟩
      have hle := hmin p₀ hp₀X
      rw [pseudoQuad_11_sub, pseudoQuad_11_sub] at hle
      have hq1 : q 1 = acausalL1Fn (q 0) := hqX
      change (q 0 - 0) ^ 2 - (q 1 - 0) ^ 2 ≤ (0 - 0) ^ 2 - (1 - 0) ^ 2 at hle
      rw [hq1, sub_zero, sub_zero, sub_zero, sub_zero, acausalL1Fn_sq] at hle
      have hinv : 1 ≤ (1 + q 0 ^ 2)⁻¹ := by linarith
      have hle1 : 1 + q 0 ^ 2 ≤ 1 := by
        rwa [le_inv_comm₀ zero_lt_one (by positivity), inv_one] at hinv
      have hq0 : q 0 = 0 := by nlinarith [sq_nonneg (q 0)]
      ext i; fin_cases i
      · exact hq0
      · exact hq1.trans (hq0 ▸ by simp [acausalL1Fn, p₀])
    · rintro rfl
      refine ⟨hp₀X, fun q hq ↦ ?_⟩
      rw [pseudoQuad_11_sub, pseudoQuad_11_sub]
      have hq1 : q 1 = acausalL1Fn (q 0) := hq
      change (0 - 0) ^ 2 - (1 - 0) ^ 2 ≤ (q 0 - 0) ^ 2 - (q 1 - 0) ^ 2
      rw [hq1, sub_zero, sub_zero, sub_zero, sub_zero, acausalL1Fn_sq]
      linarith [inv_le_one_of_one_le₀ (by linarith [sq_nonneg (q 0)] : (1 : ℝ) ≤ 1 + q 0 ^ 2)]
  have hcp_pt_0 : closestPoint X a = p₀ := by
    have hmem := closestPoint_mem (by rw [hcp_0]; exact singleton_nonempty p₀)
    rwa [hcp_0, mem_singleton_iff] at hmem
  have hX_reg := regSet_graph_one (l := 1) (p := 1) rfl acausalL1Fn_contDiff
  have hcp_reg : closestPoint X a ∈ regSet 1 1 X := hcp_pt_0 ▸ hX_reg p₀ hp₀X
  have ha_Γ_reg : a ∈ regSet 1 1 Γ := regSet_graph_one (l := 1) (p := 1) rfl contDiff_const a rfl
  have htransv :
      a - closestPoint X a ∉ submanifoldTangentSubspace 𝓘(ℝ, PseudoEuclid 1 1) Γ a := by
    rw [hcp_pt_0]
    exact notMem_tangentSubspace_horiz_of_coord_ne rfl 0 a (a - p₀) rfl
      (by change (0 : ℝ) - 1 ≠ 0; norm_num)
  refine ⟨hXc, hXne, hAcausal, hLip, ha_not_cl, hcp_0, hcp_pt_0, hcp_reg, ha_Γ_reg, htransv,
    fun r hr ↦ ?_⟩
  let S : Set (PseudoEuclid 1 1) := Metric.ball a r ∩ Γ
  have h_empty_off : ∀ x ∈ S, x ≠ a → closestPoints X x = ∅ := fun x hx hxa ↦ by
    rw [eq_empty_iff_forall_notMem]
    intro y hy
    have hx1 : x 1 = 0 := hx.2
    have hx0_ne : x 0 ≠ 0 := fun h0 ↦ hxa <| by ext i; fin_cases i; exacts [h0, hx1]
    let c := pseudoQuad 1 1 (y - x)
    let t := (x 0 ^ 2 - c + 1) / (2 * x 0)
    let q : PseudoEuclid 1 1 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![t, acausalL1Fn t]
    have hle := (mem_closestPoints_iff.mp hy).2 q rfl
    rw [pseudoQuad_11_sub, pseudoQuad_11_sub] at hle
    have hc_eq : c = (y 0 - x 0) ^ 2 - (y 1 - x 1) ^ 2 := pseudoQuad_11_sub y x
    have hq0 : q 0 = t := rfl; have hq1 : q 1 = acausalL1Fn t := rfl
    rw [← hc_eq, hq0, hq1, hx1, sub_zero, acausalL1Fn_sq] at hle
    have hprod : 2 * x 0 * t = x 0 ^ 2 - c + 1 := by
      dsimp [t]; have := mul_ne_zero two_ne_zero hx0_ne; field_simp
    have hinv : 0 < (1 + t ^ 2)⁻¹ := by positivity
    nlinarith [show (t - x 0) ^ 2 - (t ^ 2 + (1 + t ^ 2)⁻¹) =
      x 0 ^ 2 - 2 * x 0 * t - (1 + t ^ 2)⁻¹ by ring]
  have hx_S : ∀ t : ℝ, |t| < r →
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![t, 0] : PseudoEuclid 1 1) ∈ S := fun t ht ↦ ⟨by
    rw [Metric.mem_ball, dist_zero_right, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    change √(|t| ^ 2 + |(0 : ℝ)| ^ 2) < r
    rw [abs_zero, zero_pow two_ne_zero, add_zero, sq_abs, Real.sqrt_sq_eq_abs]
    exact ht, rfl⟩
  let x₁ : PseudoEuclid 1 1 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![r / 2, 0]
  let x₂ : PseudoEuclid 1 1 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-(r / 2), 0]
  have hx₁_S : x₁ ∈ S := hx_S (r / 2) (by rw [abs_of_pos (half_pos hr)]; linarith)
  have hx₂_S : x₂ ∈ S := hx_S (-(r / 2)) (by rw [abs_neg, abs_of_pos (half_pos hr)]; linarith)
  have hx₁_ne_a : x₁ ≠ a := fun h ↦ by
    have := congrArg (fun v : PseudoEuclid 1 1 ↦ v 0) h; change r / 2 = 0 at this; linarith
  have hx₂_ne_a : x₂ ≠ a := fun h ↦ by
    have := congrArg (fun v : PseudoEuclid 1 1 ↦ v 0) h; change -(r / 2) = 0 at this; linarith
  have hx₁_ne_x₂ : x₁ ≠ x₂ := fun h ↦ by
    have := congrArg (fun v : PseudoEuclid 1 1 ↦ v 0) h; change r / 2 = -(r / 2) at this; linarith
  have hnot_inj : ¬ InjOn (closestPoint X) S := fun hinj ↦
    hx₁_ne_x₂ (hinj hx₁_S hx₂_S (by
      rw [closestPoint_def, closestPoint_def, h_empty_off x₁ hx₁_S hx₁_ne_a,
        h_empty_off x₂ hx₂_S hx₂_ne_a]))
  let c₀ : PseudoEuclid 1 1 := Classical.epsilon (fun y ↦ y ∈ (∅ : Set (PseudoEuclid 1 1)))
  have him_sub : closestPoint X '' S ⊆ {p₀, c₀} := by
    rintro _ ⟨x, hxS, rfl⟩
    by_cases hxa : x = a
    · left; rw [hxa, hcp_pt_0]
    · right; rw [closestPoint_def, h_empty_off x hxS hxa]; rfl
  let qk : ℕ → PseudoEuclid 1 1 := fun k ↦
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / ((k : ℝ) + 1), acausalL1Fn (1 / ((k : ℝ) + 1))]
  have hqk_X : ∀ k : ℕ, qk k ∈ X := fun _ ↦ rfl
  have hqk_reg : ∀ k : ℕ, qk k ∈ regSet 1 1 X := fun k ↦ hX_reg (qk k) (hqk_X k)
  have hqk_lim : Tendsto qk atTop (𝓝 p₀) := by
    have hcont_map : Continuous (fun t : ℝ ↦
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![t, acausalL1Fn t] : PseudoEuclid 1 1)) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (by
        rw [continuous_pi_iff]; intro i; fin_cases i
        · exact continuous_id
        · exact acausalL1Fn_contDiff.continuous)
    have hp₀_eq : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, acausalL1Fn 0] :
        PseudoEuclid 1 1) = p₀ := by ext i; fin_cases i <;> simp [p₀, acausalL1Fn]
    rw [← hp₀_eq]
    exact (hcont_map.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hqk_not_cp : ∀ᶠ k : ℕ in atTop, qk k ∉ closestPoint X '' S := by
    have hne_p₀ : ∀ k : ℕ, qk k ≠ p₀ := fun k h ↦ by
      have := congrArg (fun v : PseudoEuclid 1 1 ↦ v 0) h
      change 1 / ((k : ℝ) + 1) = 0 at this
      exact one_div_ne_zero (by positivity) this
    have hne_c₀ : ∀ᶠ k : ℕ in atTop, qk k ≠ c₀ := by
      by_cases hc : c₀ = p₀
      · exact Eventually.of_forall fun k ↦ hc ▸ hne_p₀ k
      · exact hqk_lim.eventually (isOpen_ne.mem_nhds (Ne.symm hc))
    exact hne_c₀.mono fun k hk hmem ↦ (him_sub hmem).elim (hne_p₀ k) hk
  have hp₀_im : p₀ ∈ closestPoint X '' S := ⟨a, ⟨Metric.mem_ball_self hr, rfl⟩, hcp_pt_0⟩
  have hnot_open_X : ¬ IsOpen (Subtype.val ⁻¹' (closestPoint X '' S) : Set X) :=
    not_isOpen_preimage_of_tendsto hqk_X hp₀X hp₀_im hqk_lim hqk_not_cp
  have hnot_open_reg : ¬ IsOpen (Subtype.val ⁻¹' (closestPoint X '' S) : Set (regSet 1 1 X)) :=
    not_isOpen_preimage_of_tendsto hqk_reg (hX_reg p₀ hp₀X) hp₀_im hqk_lim hqk_not_cp
  refine ⟨h_empty_off, hnot_inj, hnot_open_X, hnot_open_reg, fun ⟨e, he⟩ ↦ hnot_inj ?_⟩
  intro x hx y hy hxy
  exact congrArg Subtype.val (e.injective (Subtype.ext ((he ⟨x, hx⟩).trans
    (hxy.trans (he ⟨y, hy⟩).symm))))

end Erratum6

end Papers.arxiv_2502_06746
